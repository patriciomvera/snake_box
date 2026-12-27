import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2401217 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1425571) (lf 90119) (lf 90119)) (lf 8486322021408760414342) (lf 6241787981) (lf 139104933028053)) (node (node (lf 96216999387271) (lf 128656685744206) (lf 96216999387271) (lf 96216999387271)) (lf 32439150206995) (lf 6241853525) (lf 3326245)) (node (lf 84122774184073) (lf 136901614297269) (lf 12986944728738600517664) (lf 3178845)) (node (lf 10671546511) (lf 811075) (lf 129758144512202) (lf 9663963152))) (node (node (node (lf 4764917767) (lf 16241680498) (lf 4764917767) (lf 4764917767)) (lf 15637881001) (lf 12322848423038629232654) (lf 136905574121656)) (node (node (lf 7674638247921714299016) (lf 138553498501216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3825639475) (lf 53332287332377) (lf 3473719)) (node (lf 50029859659795) (lf 1414163272302936090) (lf 133056343859362) (lf 3457383)) (node (lf 2214830097) (lf 15503794375) (lf 130307900154029) (lf 86871619387416))) (node (node (node (lf 2885804043) (lf 16912859260) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 6510223437) (lf 3187075)) (node (lf 12013756563) (lf 1499191) (lf 12765570287405265141786) (lf 3522881)) (node (lf 120409073901723) (lf 68723570860077) (lf 127558852821190) (lf 3506545)) (node (lf 123705863905425) (lf 13490512009) (lf 64329148555315) (lf 86871887822876))) (node (node (node (lf 112709673787531) (lf 12483076154) (lf 112709673787531) (lf 112709673787531)) (lf 11745452175) (lf 12470404363979179180050) (lf 3326223)) (node (lf 10256524826167014998022) (lf 100617327796375) (lf 68725987057741) (lf 3359055)) (node (lf 846764701413228692) (lf 1532063) (lf 136904835670185) (lf 3187075)) (node (lf 1417385) (lf 129206509478091) (lf 68727597867123) (lf 10603487262)))) (node (node (node (node (lf 1138823) (lf 12483584058) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 14027432139) (lf 1135043461982617780)) (node (node (lf 113811198713999) (lf 123159932829786) (lf 113811198713999) (lf 113811198713999)) (lf 63225610002451) (lf 16443416787) (lf 3162411)) (node (lf 720660063086346376) (lf 136901614280857) (lf 15101198496) (lf 3375457)) (node (lf 18144022470673) (lf 1679561) (lf 129207784521898) (lf 102264245534736))) (node (node (node (lf 13355835527) (lf 16912769148) (lf 13355835527) (lf 13355835527)) (lf 58827831861259) (lf 114363102478534) (lf 1711436585663037532)) (node (node (lf 1204243) (lf 16643981413) (lf 1204243) (lf 1204243)) (lf 3825639445) (lf 66526963769369) (lf 3359035)) (node (lf 50031738707987) (lf 12685107355) (lf 893029) (lf 3359083)) (node (lf 53328528744465) (lf 127007486173319) (lf 130307833036972) (lf 100065759117336))) (node (node (node (lf 5033517067) (lf 119858981978166) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 114912858316945) (lf 3260675)) (node (lf 86321931657363) (lf 30239992635415) (lf 14698561690) (lf 3227973)) (node (lf 8043618172539944263826) (lf 8389107757) (lf 127008761233574) (lf 3424627)) (node (lf 352291) (lf 1044949476249747592) (lf 1666395641519816754) (lf 100066027552796))) (node (node (node (lf 918828891648401546) (lf 136351925076026) (lf 918828891648401546) (lf 918828891648401546)) (lf 401453) (lf 14295916691) (lf 3490077)) (node (lf 87421443301511) (lf 3825655861) (lf 105181121517887267174711324) (lf 3539279)) (node (lf 1302559) (lf 102266796621982) (lf 136355079848104) (lf 3416479)) (node (lf 1368103) (lf 129206375243915) (lf 68727329415221) (lf 102265185058846)))) (node (node (node (node (lf 1335435) (lf 14631067738) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 14027432077) (lf 66527500640313)) (node (node (lf 113811198697607) (lf 133055537627226) (lf 113811198697607) (lf 113811198697607)) (lf 92487031319405306755432466) (lf 14161600663) (lf 3326251)) (node (lf 828750302635262088) (lf 1116994424628740248) (lf 15101198496) (lf 3490145)) (node (lf 2214846489) (lf 1630279) (lf 7315742765) (lf 123154966773776))) (node (node (node (lf 84122371432583) (lf 13825851470) (lf 84122371432583) (lf 84122371432583)) (lf 129205167038635) (lf 113813011087502) (lf 16980541676)) (node (node (lf 3422773267) (lf 136354877866086) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 1794139) (lf 3522875)) (node (lf 120407194837147) (lf 102816351084699) (lf 57731273482279) (lf 3244397)) (node (lf 88521357631633) (lf 5436416071) (lf 7315529777) (lf 119856968712216))) (node (node (node (lf 10403045515) (lf 128655075131446) (lf 10403045515) (lf 10403045515)) (lf 11611234445) (lf 123709085556881) (lf 3350935)) (node (lf 954862087250813074) (lf 1396146124410372118) (lf 53332555817045) (lf 3162439)) (node (lf 85837127663781805736280084) (lf 139100906021037) (lf 7047274537) (lf 3309941)) (node (lf 1400995) (lf 58829979639883) (lf 134706483716275) (lf 119857237147676))) (node (node (node (lf 43432789811215) (lf 15704342595) (lf 43432789811215) (lf 43432789811215)) (lf 401425) (lf 14698569875) (lf 3473695)) (node (lf 12282175639) (lf 8120639543) (lf 6376087631) (lf 3342675)) (node (lf 10551960966121102983190) (lf 3825606689) (lf 58830516477995) (lf 3408255)) (node (lf 10847144904496058220550) (lf 129207314768011) (lf 112434528969722038816768052) (lf 123155906297886)))) (node (node (node (node (lf 1543626759) (lf 15436374118) (lf 1543626759) (lf 1543626759)) (lf 12416589993) (lf 44535523139599) (lf 1693419987324829752)) (node (node (lf 97316510998665) (lf 126458870415456) (lf 97316510998665) (lf 97316510998665)) (lf 133603213598867) (lf 14094483606) (lf 3391797)) (node (lf 32437673631771) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 6509830175) (lf 12027628456416746422278) (lf 8389500973) (lf 133050571571216))) (node (node (node (lf 110511187435657) (lf 15436464230) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 53331750412361) (lf 139104597409980)) (node (node (lf 12013707411) (lf 138554169589866) (lf 12013707411) (lf 12013707411)) (lf 12416622741) (lf 50033349713947) (lf 3408193)) (node (lf 120407060603019) (lf 4094124077) (lf 1612345298024710182) (lf 3408241)) (node (lf 123705863954577) (lf 7047094345) (lf 202317387923504) (lf 128653061865496))) (node (node (node (lf 13624369291) (lf 12482797626) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 1008921229187940496) (lf 3547567)) (node (lf 17044108140551) (lf 12416639143) (lf 68725718605909) (lf 3162443)) (node (lf 103914386186389) (lf 851282596235411612) (lf 8121032745) (lf 3424633)) (node (lf 10773348927599370633250) (lf 99739700883462732043010058) (lf 134156727763122) (lf 128653330300956))) (node (node (node (lf 87420906365067) (lf 119860592590926) (lf 87420906365067) (lf 87420906365067)) (lf 97318323159184) (lf 1744981) (lf 3195173)) (node (lf 12282224791) (lf 8120639541) (lf 53332555800657) (lf 3359067)) (node (lf 88521357615255) (lf 175925618933792) (lf 1630361895557480490) (lf 3539327)) (node (lf 127005875364007) (lf 1679437) (lf 136905641320661) (lf 133051511095326))))) (node (node (node (node (node (lf 155655) (lf 12214255651) (lf 155655) (lf 155655)) (lf 8486322024707295297670) (lf 7315529805) (lf 139104933028021)) (node (node (lf 113809185431687) (lf 133054732320846) (lf 113809185431687) (lf 113809185431687)) (lf 63225878454323) (lf 7852466261) (lf 3162407)) (node (lf 101715094462613) (lf 101717107875993) (lf 12986944728738600452128) (lf 3244381)) (node (lf 720663361889681550) (lf 630857) (lf 129758144512170) (lf 10939924496))) (node (node (node (lf 4765048839) (lf 16643981347) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123400) (lf 114912858300615) (lf 16712007864)) (node (node (lf 7674638256168252850316) (lf 15435874405) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094074931) (lf 66526426865689) (lf 3506487)) (node (lf 32437673615371) (lf 1414162721943142426) (lf 133056612294818) (lf 3211625)) (node (lf 53328528777233) (lf 13490512007) (lf 139104127393965) (lf 10200834072))) (node (node (node (lf 5033287691) (lf 102266795671606) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 6510223433) (lf 3195139)) (node (lf 14161240211) (lf 31339772796967) (lf 120410684874907) (lf 3547567)) (node (lf 120409073868947) (lf 68723570860061) (lf 127558852821158) (lf 3539313)) (node (lf 725166411895472272) (lf 15638077641) (lf 64329148424243) (lf 10469269532))) (node (node (node (lf 95118293049483) (lf 126456320278586) (lf 95118293049483) (lf 95118293049483)) (lf 792729753094504590) (lf 12470512450370236071954) (lf 3211543)) (node (lf 10256632912558071889926) (lf 12282290327) (lf 53332555702301) (lf 3408207)) (node (lf 846764701413228684) (lf 1499311) (lf 136355080093896) (lf 3219847)) (node (lf 1482921) (lf 113813212455051) (lf 66528306159701) (lf 10940039198)))) (node (node (node (node (lf 1204359) (lf 13825064995) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 15906480331) (lf 2039929)) (node (node (lf 113810124955787) (lf 14630559834) (lf 113810124955787) (lf 113810124955787)) (lf 63225878437907) (lf 14295916693) (lf 3195179)) (node (lf 828750302635278484) (lf 136901614182553) (lf 1843360) (lf 3408225)) (node (lf 2214846493) (lf 1745097) (lf 1941613) (lf 9664225296))) (node (node (node (lf 11208417415) (lf 12215238710) (lf 11208417415) (lf 11208417415)) (lf 10994520700901422022666) (lf 936862535504150670) (lf 1711436585663037500)) (node (node (lf 1812127763) (lf 16912449637) (lf 1812127763) (lf 1812127763)) (lf 7852204085) (lf 66526426767385) (lf 3391803)) (node (lf 85232590957988797898440714) (lf 103916399648939) (lf 958565) (lf 3391851)) (node (lf 6509830169) (lf 15503777927) (lf 138554371571884) (lf 102264782405656))) (node (node (node (lf 9597722763) (lf 123157516910646) (lf 9597722763) (lf 9597722763)) (lf 7315365933) (lf 123709085573321) (lf 3285391)) (node (lf 117108525670547) (lf 1396146674501828646) (lf 14698496154) (lf 3260741)) (node (lf 8043618172539944263818) (lf 8389107741) (lf 1908841) (lf 3506547)) (node (lf 417827) (lf 1663051) (lf 1666395641519685682) (lf 102265050841116))) (node (node (node (lf 1171471) (lf 138550948364346) (lf 1171471) (lf 1171471)) (lf 3288702993) (lf 133605361361107) (lf 3359007)) (node (lf 100615985504407) (lf 66524279136309) (lf 6510338139) (lf 3162451)) (node (lf 18144022454295) (lf 4094107697) (lf 1925227) (lf 3473789)) (node (lf 56628540153895) (lf 129207314800843) (lf 68727597867093) (lf 10603749406)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 15906480269) (lf 1693419988130267224)) (node (node (lf 113811198828687) (lf 136354072559706) (lf 113811198828687) (lf 113811198828687)) (lf 133602945179827) (lf 1720518) (lf 3162419)) (node (lf 1269787) (lf 1116994424628641944) (lf 1859683) (lf 3514795)) (node (lf 53328528793625) (lf 56630151028807) (lf 68726792478765) (lf 9664503824))) (node (node (node (lf 92918464454791) (lf 14631157850) (lf 92918464454791) (lf 92918464454791)) (lf 129204227498123) (lf 1712209) (lf 139104597409980)) (node (node (lf 5570256915) (lf 138553901154406) (lf 5570256915) (lf 5570256915)) (lf 12685058227) (lf 51133398278219) (lf 3277117)) (node (lf 102814874558611) (lf 846779546229620890) (lf 1612345848116297798) (lf 3309933)) (node (lf 123705863954589) (lf 5973286983) (lf 7047094321) (lf 123155503644696))) (node (node (node (lf 11476787339) (lf 133053121708086) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 123709085524113) (lf 3449251)) (node (lf 954862087519248530) (lf 12416639155) (lf 53332555817037) (lf 3211591)) (node (lf 85837127663781805736280076) (lf 139100906021021) (lf 66527500755017) (lf 3342709)) (node (lf 1466531) (lf 50033081278475) (lf 134706483585203) (lf 123155772080156))) (node (node (node (lf 43432789794827) (lf 16241279043) (lf 43432789794827) (lf 43432789794827)) (lf 97318524526737) (lf 16309182611) (lf 3490079)) (node (lf 10671546515) (lf 66524279136297) (lf 6376087583) (lf 3178841)) (node (lf 10551960966121102983182) (lf 175925887434800) (lf 1630362445917470794) (lf 3441023)) (node (lf 127005338443943) (lf 981897982156300426) (lf 112434676543674628493180980) (lf 10604027934)))) (node (node (node (node (lf 2617368583) (lf 15704342563) (lf 2617368583) (lf 2617368583)) (lf 11879653513) (lf 12322848423588720623686) (lf 16712106216)) (node (node (lf 114910844559497) (lf 128657893703776) (lf 114910844559497) (lf 114910844559497)) (lf 6863008549520194945170) (lf 1622166) (lf 3359031)) (node (lf 50029859676187) (lf 11584825526706189451290) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 18143888220177) (lf 12027736542807803314182) (lf 110016824868412175078228012) (lf 136349106503696))) (node (node (node (lf 900812294115631238) (lf 15704899690) (lf 900812294115631238) (lf 900812294115631238)) (lf 6862972516324592599178) (lf 5436465225) (lf 139104597409980)) (node (node (lf 10403111059) (lf 136355683172466) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 12765570287955625001034) (lf 3440961)) (node (lf 120409073885339) (lf 4094124061) (lf 128108608643271) (lf 3441009)) (node (lf 88521223381137) (lf 7047159881) (lf 202317119488048) (lf 133051108442136))) (node (node (node (lf 13624500363) (lf 113262180548666) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 1728595) (lf 3383707)) (node (lf 30238650343447) (lf 12416639127) (lf 68725718605853) (lf 3195211)) (node (lf 103914386186381) (lf 1135011022429913260) (lf 108807751456828358694338600) (lf 3449251)) (node (lf 1384611) (lf 99740291179273090748661770) (lf 1099011914909499570) (lf 133051376877596))) (node (node (node (lf 96216999387275) (lf 123159127523406) (lf 96216999387275) (lf 96216999387275)) (lf 1466419) (lf 5973385299) (lf 3227941)) (node (lf 12282159239) (lf 8120639529) (lf 53332555800609) (lf 3391835)) (node (lf 10805829787) (lf 581699) (lf 130307900334283) (lf 83572547584016)) (node (lf 127005338427527) (lf 5436448843) (lf 136905641320629) (lf 136350046027806))))) (node (node (node (node (node (lf 286739) (lf 12215148598) (lf 286739) (lf 286739)) (lf 1384489) (lf 5436448781) (lf 1117027414004367540)) (node (node (lf 96217938927759) (lf 136353267253326) (lf 96217938927759) (lf 96217938927759)) (lf 32439284424723) (lf 5973385237) (lf 3211559)) (node (lf 101715631349911) (lf 136901614297257) (lf 12986944728738332016672) (lf 3342685)) (node (lf 1318945) (lf 696393) (lf 129758144315562) (lf 11678122000))) (node (node (node (lf 10134560903) (lf 16644333688) (lf 10134560903) (lf 10134560903)) (lf 1400875) (lf 114912858300559) (lf 2072701)) (node (node (lf 7674638256168252850312) (lf 15704342629) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852171315) (lf 66526963769417) (lf 3522871)) (node (lf 50029859659787) (lf 12685107379) (lf 827491) (lf 3309929)) (node (lf 6509830173) (lf 15503843527) (lf 138554371817676) (lf 10939990040))) (node (node (node (lf 2885902347) (lf 12214362166) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 6510223377) (lf 3219847)) (node (lf 14161436819) (lf 31339772796951) (lf 14698561738) (lf 3178821)) (node (lf 120409073868939) (lf 4094074909) (lf 1044962122311188646) (lf 3359091)) (node (lf 1335331) (lf 14027399305) (lf 63228563054643) (lf 10940022812))) (node (node (node (lf 95118293082253) (lf 128655343566906) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 14698586323) (lf 3277079)) (node (lf 87421443301523) (lf 828762948696850582) (lf 68725987057693) (lf 3457359)) (node (lf 846763051944411276) (lf 1499295) (lf 136355080093864) (lf 3375485)) (node (lf 1482925) (lf 129207314784459) (lf 66528306159669) (lf 11678236702)))) (node (node (node (node (lf 1335431) (lf 13825761358) (lf 1335431) (lf 1335431)) (lf 3825606697) (lf 13758980237) (lf 66528306077785)) (node (node (lf 113811198697611) (lf 126458467762266) (lf 113811198697611) (lf 113811198697611)) (lf 92484965266054652776169490) (lf 16443416725) (lf 3244331)) (node (lf 828746454143238280) (lf 833265998702641304) (lf 15101198496) (lf 3440993)) (node (lf 53328528793629) (lf 1745101) (lf 8389501035) (lf 113259361976336))) (node (node (node (lf 13355901063) (lf 12483674170) (lf 13355901063) (lf 13355901063)) (lf 10994736873683535806474) (lf 114363102478478) (lf 1711436585662906428)) (node (node (lf 3422740499) (lf 128658296356966) (lf 3422740499) (lf 3422740499)) (lf 7852236853) (lf 12691792317210304249880) (lf 3440955)) (node (lf 87421711769747) (lf 12550824107) (lf 1892455) (lf 3457387)) (node (lf 6509830161) (lf 1035941177416278150) (lf 7315726417) (lf 10201096216))) (node (node (node (lf 10403029131) (lf 12214640694) (lf 10403029131) (lf 10403029131)) (lf 11879686315) (lf 114912858284177) (lf 3293443)) (node (lf 99516339658901) (lf 1396146674501828630) (lf 120410617757850) (lf 3293509)) (node (lf 8043618172539877081226) (lf 95509714816837451367415836) (lf 8121032807) (lf 3539315)) (node (lf 811043) (lf 50033081294923) (lf 1666395090623021106) (lf 10469531676))) (node (node (node (lf 17043571204107) (lf 14630469699) (lf 17043571204107) (lf 17043571204107)) (lf 3288670225) (lf 133604958691475) (lf 3408159)) (node (lf 10671562903) (lf 3825655849) (lf 6510338127) (lf 3277139)) (node (lf 18144022454287) (lf 4094107681) (lf 59930565173323) (lf 3359103)) (node (lf 56628540137479) (lf 120410416439435) (lf 68727597867061) (lf 113260301500446)))) (node (node (node (node (lf 89070240874630) (lf 15033720928) (lf 89070240874630) (lf 89070240874630)) (lf 12416524455) (lf 1062963875027697804) (lf 1693419988130267192)) (node (node (lf 6420178585566483398790) (lf 138553095848026) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 133602810945683) (lf 14094483606) (lf 3277107)) (node (lf 17044376608787) (lf 33539064487979) (lf 63229100089443) (lf 3539297)) (node (lf 2214846481) (lf 56629748359175) (lf 59930564993069) (lf 126453501706256))) (node (node (node (lf 92919001325703) (lf 15033811040) (lf 92919001325703) (lf 92919001325703)) (lf 129205167055019) (lf 53331750412365) (lf 16980541628)) (node (node (lf 5570453523) (lf 133056611369066) (lf 5570453523) (lf 5570453523)) (lf 16443154611) (lf 51133398278171) (lf 3350935)) (node (lf 120407060603027) (lf 1548349) (lf 1612345848116297766) (lf 3285391)) (node (lf 88521357598865) (lf 7047028807) (lf 202317388120144) (lf 10201374744))) (node (node (node (lf 13624270987) (lf 136351656640566) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 1008921229322191048) (lf 3482023)) (node (lf 1237015) (lf 101717107957927) (lf 68725987057755) (lf 3293511)) (node (lf 103914654638235) (lf 139100905971869) (lf 66527500754985) (lf 3252619)) (node (lf 1859747) (lf 58829174300683) (lf 134156727894226) (lf 10469810204))) (node (node (node (lf 43432789794823) (lf 16643981379) (lf 43432789794823) (lf 43432789794823)) (lf 97318524493969) (lf 133605361344659) (lf 3522847)) (node (lf 12282159251) (lf 66524279136281) (lf 6375989279) (lf 3211609)) (node (lf 10551960966121102950414) (lf 175925887434784) (lf 1630362445917470762) (lf 3473791)) (node (lf 127005875314855) (lf 1053955576194228362) (lf 112434676557187076642734132) (lf 126454441230366)))) (node (node (node (node (lf 4764852231) (lf 15704809578) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 12322848423588720623630) (lf 136905574121656)) (node (node (lf 6493974569610265067656) (lf 133055940280416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8929061900174174208146) (lf 14094483606) (lf 3408183)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 133606435250403) (lf 3359079)) (node (lf 2214830105) (lf 13893181639) (lf 139104127639757) (lf 138548129792016))) (node (node (node (lf 1138699) (lf 16241770610) (lf 1138699) (lf 1138699)) (lf 8633913990596238000266) (lf 6510223439) (lf 3129438)) (node (node (lf 12013723795) (lf 138554706460786) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 12765570287955625000986) (lf 3473729)) (node (lf 120407194820755) (lf 8389107771) (lf 128108608643239) (lf 3457393)) (node (lf 123705863938201) (lf 14027399367) (lf 1990771) (lf 136349643374616))) (node (node (node (lf 7453250302387237781643) (lf 119859250413626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879702699) (lf 63228026200147) (lf 3211535)) (node (lf 30238650327059) (lf 101717107859607) (lf 68725987057749) (lf 3244363)) (node (lf 6936696433977169445004) (lf 1532087) (lf 136904835915977) (lf 3473785)) (node (lf 1417379) (lf 99740291233316286277107722) (lf 133605831098546) (lf 136349911810076))) (node (node (node (lf 113809185431691) (lf 13825253454) (lf 113809185431691) (lf 113809185431691)) (lf 32439284441139) (lf 6241820755) (lf 3260709)) (node (lf 6715326495144419672198) (lf 8120639513) (lf 53332287299617) (lf 3490139)) (node (lf 10805829783) (lf 614467) (lf 130307900137643) (lf 85771570872336)) (node (lf 127005875298439) (lf 6241755211) (lf 139104664576213) (lf 138549069316126))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12482723875) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670247) (lf 7315628109) (lf 1135041812513849524)) (node (node (lf 113810124972175) (lf 138552290541646) (lf 113810124972175) (lf 113810124972175)) (lf 63225878470707) (lf 7852499029) (lf 3309863)) (node (lf 101715094462601) (lf 136901614297241) (lf 1843408) (lf 3318163)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 100065222246416))) (node (node (node (lf 10134610055) (lf 16912449571) (lf 10134610055) (lf 10134610055)) (lf 58827831877675) (lf 113813078204559) (lf 68727329366109)) (node (node (lf 7674638256168252833928) (lf 16241279077) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094107701) (lf 53332287234073) (lf 3211577)) (node (lf 50031738740763) (lf 12685107371) (lf 860261) (lf 3342697)) (node (lf 2214797329) (lf 13893165191) (lf 138554371817644) (lf 11678187544))) (node (node (node (lf 5033385995) (lf 113261912113206) (lf 5033385995) (lf 5033385995)) (lf 3288702989) (lf 123709085573325) (lf 3227907)) (node (lf 46732801122323) (lf 31339772698647) (lf 120410617757850) (lf 3195205)) (node (lf 6862900449933387776138) (lf 8389107765) (lf 127558852591782) (lf 3391859)) (node (lf 319523) (lf 15638012041) (lf 1666395641519816786) (lf 11678220316))) (node (node (node (lf 112710479126669) (lf 133053390143546) (lf 112710479126669) (lf 112710479126669)) (lf 3288702993) (lf 16309199059) (lf 3244315)) (node (lf 10268893331) (lf 1515577) (lf 105180088500219139439820828) (lf 3490127)) (node (lf 846764701413179532) (lf 1433759) (lf 128108541313192) (lf 3391869)) (node (lf 98967590600866) (lf 120410282221707) (lf 68727329415253) (lf 100066161770526)))) (node (node (node (node (lf 1204363) (lf 14630469667) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 15906513101) (lf 66528305946681)) (node (node (lf 113810124955783) (lf 128657491050586) (lf 113810124955783) (lf 113810124955783)) (lf 92487031301390908245950482) (lf 134154714497172) (lf 3309867)) (node (lf 828750302635278472) (lf 1116994424628740264) (lf 15101198496) (lf 3473761)) (node (lf 18144022437905) (lf 14228750536) (lf 7315742797) (lf 119856431841296))) (node (node (node (lf 13356032135) (lf 1425475) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 114363102445710) (lf 1711436585126035516)) (node (node (lf 5570224147) (lf 133056342933606) (lf 5570224147) (lf 5570224147)) (lf 93091568025198314593337364) (lf 12691900403601361141784) (lf 3506491)) (node (lf 87421711769739) (lf 12550758555) (lf 57731273482311) (lf 3178861)) (node (lf 88521357631641) (lf 1646665) (lf 7315726385) (lf 113259898847256))) (node (node (node (lf 13624254603) (lf 126456051843126) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 123709085573265) (lf 3326211)) (node (lf 117108525703317) (lf 1396146674501730326) (lf 120410617757850) (lf 3342661)) (node (lf 1286173) (lf 139100906021045) (lf 7047274569) (lf 3277173)) (node (lf 1368227) (lf 58829174317131) (lf 134706483716307) (lf 113260167282716))) (node (node (node (lf 17043571204103) (lf 15033172035) (lf 17043571204103) (lf 17043571204103)) (lf 401449) (lf 16309248211) (lf 3440927)) (node (lf 10268893319) (lf 3825655833) (lf 6510338079) (lf 3293523)) (node (lf 17044242358287) (lf 4094042145) (lf 59930565173291) (lf 3383707)) (node (lf 10846928731713944436742) (lf 129206509461643) (lf 66528305913909) (lf 119857371365406)))) (node (node (node (node (lf 1105927) (lf 15435874339) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 1695823) (lf 1693419988130136120)) (node (node (lf 114908697059469) (lf 15033213024) (lf 114908697059469) (lf 114908697059469)) (lf 133602945163411) (lf 1720470) (lf 3309875)) (node (lf 17044376608779) (lf 33539064487963) (lf 106993846205060452603936802) (lf 3162467)) (node (lf 53328528793617) (lf 56630151012359) (lf 8389501005) (lf 128652524994576))) (node (node (node (lf 92919001391241) (lf 1425509) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 5436465229) (lf 16980476092)) (node (node (lf 10403094675) (lf 136355146301546) (lf 10403094675) (lf 10403094675)) (lf 12685090997) (lf 51133398212635) (lf 3375425)) (node (lf 102814874558603) (lf 4094124085) (lf 1612345848116068390) (lf 3375473)) (node (lf 123705863954585) (lf 5973352521) (lf 202317388120112) (lf 126454038577176))) (node (node (node (lf 11476885643) (lf 138550679928886) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 941365585509941392) (lf 3514795)) (node (lf 17044108140563) (lf 101717107957911) (lf 53332555816989) (lf 3342663)) (node (lf 86322065875085) (lf 139100905906333) (lf 8121032777) (lf 3375481)) (node (lf 368681) (lf 58829979607051) (lf 134156727894194) (lf 126454307012636))) (node (node (node (lf 9961593089371192508422) (lf 16912449603) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 97318457409704) (lf 1089990970819895442) (lf 3178789)) (node (lf 10671546503) (lf 3825639449) (lf 1843297) (lf 3342681)) (node (lf 10551960965571011592206) (lf 175925887369248) (lf 1630362445917274154) (lf 3506559)) (node (lf 127004935774343) (lf 1053962173263995018) (lf 139104933028083) (lf 128653464518686)))) (node (node (node (node (lf 2617434119) (lf 16241279011) (lf 2617434119) (lf 2617434119)) (lf 12416524425) (lf 12322848423588720590862) (lf 16712106168)) (node (node (lf 7674566190327676371080) (lf 136354475212896) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482805) (lf 66526963769429) (lf 3424567)) (node (lf 32437673615379) (lf 1414163272303001626) (lf 128658297348258) (lf 3424615)) (node (lf 53328528777241) (lf 127007486189767) (lf 139104127639725) (lf 85772107743256))) (node (node (node (lf 1812062219) (lf 16644423800) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 5436465169) (lf 3162371)) (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (lf 16443154581) (lf 12765570287955624935450) (lf 3506497)) (node (lf 120407194820747) (lf 68723570860085) (lf 128108608413863) (lf 3482023)) (node (lf 123705863938193) (lf 15638012103) (lf 64329148555347) (lf 138548666662936))) (node (node (node (lf 86321394720907) (lf 123157785346106) (lf 86321394720907) (lf 86321394720907)) (lf 11745452199) (lf 63228026183699) (lf 3244303)) (node (lf 30238650327047) (lf 12282388631) (lf 53332555767837) (lf 3342667)) (node (lf 720662262378037388) (lf 1532079) (lf 136904835915945) (lf 3539321)) (node (lf 1482915) (lf 120410416455883) (lf 2007157) (lf 138548935098396))) (node (node (node (lf 87420906365063) (lf 126457662455886) (lf 87420906365063) (lf 87420906365063)) (lf 63225610018867) (lf 7852433491) (lf 3309861)) (node (lf 1253401) (lf 94300641405253634983526424) (lf 12986944728738600517712) (lf 3539291)) (node (lf 10671579287) (lf 680003) (lf 129207851638955) (lf 86871082516496)) (node (lf 6715398561535624495238) (lf 7315497035) (lf 139104664576181) (lf 1425443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166a460c46f0925 0x9c43c248c38a52 0x10f4276841a918b 0x71c0e68534918f) (w 0x10c41de842c9193 0x23361c884929197 0x1c72467c8c50b75 0x1dbc33548d18ede)) (q (w 0x227a469c6b70cd7 0x1ada46ac8990a9a 0x234c1bb48d78ede 0x236e093817091b3) (w 0x1fec43484eb0332 0x112421648dd9126 0x1b02470c08911bf 0x195c35f46c18cb2))) (q (q (w 0x1d62471c67306f2 0x1aee35d88e58eb6 0x217a473c27106f1 0x14742a048e9824e) (w 0x1d643ad870c91d7 0x184a3acc5050e1b 0x49c43148ed8a9a 0x19ac38448ef911a)) (q (w 0x18f2479c17511e3 0x1db247ac65b0eda 0x23e638488f78ede 0x23f628288fb8c7a) (w 0x19fa47fc76f0d51 0x24060ec86cd0e0e 0x19543904903870e 0x1d5a483c539120b)))) (q (q (q (w 0x242631e88f791ee 0x15a2485c3eb0989 0x11bc262490d842e 0x2446013842e921f) (w 0xe3a489c76f0e6d 0x177248ac449089a 0x196433a49178182 0x246e3aa87309233)) (q (w 0x1b2248ec59b0cf6 0x166e1c3859b1236 0x1de23bbc7770c79 0x19d633a863d0cb2) (w 0x246e1ba833b0fa1 0x5ca48fc0ef0935 0x248e0cc8921824e 0x1fba492c54d119d))) (q (q (w 0x1fc2493c4eb09de 0x249e493888909e6 0x24a60cc81950f21 0x1414495c6110b75) (w 0x1adc384873706f2 0x74c14c8014925b 0x24c6227842e925f 0xb2a349c7610d25)) (q (w 0xcf41b9493385e2 0x24de15d8608926b 0x1c7249cc3bd0935 0x5d2489c5b51226) (w 0xa6a49dc19301b6 0x94c319493d8562 0x23fc35b493f849e 0x1d9c3b4870a9283))))) (q (q (q (q (w 0x191437a84ae9287 0x251638987108c8b 0x1cfc37246bf8d7e 0x1b9a4a4c775128f) (w 0x194c34f46e78e26 0x1a7e47885028ca7 0x252e3b387690d71 0x4e400a494d86ee)) (q (w 0x1dbc37c494f826a 0x1aaa4a9c70912a3 0x255633686ab8ed2 0x253e404894f10b9) (w 0x4dc408c8110029 0x4de4a7813b0266 0x52414c8290029 0x202400a494f902a))) (q (q (w 0x255e1d284289013 0x132a4acc7730c79 0x3c0a4495b87be 0x111c1c741498296) (w 0x1a6e3b7869a8297 0x9ec18f495d8d6e 0xb3c32b86a292bf 0x194c33746a38ce6)) (q (w 0x201640280148cdf 0x1d9a4b0c73f0ee9 0x195c33949638ed2 0x212c178889e8caf) (w 0xa4432586948ce7 0x1b141c3464b8cfa 0x764328868092cb 0xe1c15489008ca3)))) (q (q (q (w 0x1a0605f84c88553 0x125a480c5f70c3d 0x24740ec496788e2 0x25a62fb85d6923b) (w 0x1b824b5c51d0b05 0x25b638486e18ede 0x10ba4b7c7690df5 0x17dc30d4971873a)) (q (w 0x19c64a3867092e7 0x19161c386450d8d 0x10bc21480550129 0x20c427a87e492eb) (w 0x25e61f684c492ef 0x25ee19e833b0fbd 0x18f41bb88d70ed9 0x1f5a4bec34b11af))) (q (q (w 0x219a4bfc8630676 0x21024c0c7db0676 0x224a4c1c7c70696 0x14da4c2c7fb09e6) (w 0x13d444249878a9a 0x238c0ba49898ff6 0x263640080149317 0x1fd2406c80d0029)) (q (w 0x1fda4c7c89909de 0x264e3fc89918a2a 0x22744cac5151135 0x1f8a4cbc99309de) (w 0x125a40ac81509de 0x4643eb499988d2 0x5d24cdc8630fea 0x195439e499d8cea)))))) (q (q (q (q (q (w 0x1642c28522933f 0x93c12c85849343 0x269620785aa9347 0x269e1c5838d08b1) (w 0xc42394c76f0e51 0x1d22188c31303c6 0x1ab635683138eb6 0x10ba3a2c76f0e89)) (q (w 0x252c1ba4749874e 0x1d1439b494b8c5a 0x26ae232838e9353 0x26b63a387690d39) (w 0x524d7c2210791 0x10ba4d8c0f701e6 0x250418f49b38866 0x1d8431f49b586ea))) (q (q (w 0x7640038677136f 0x26ee2f186169373 0x1d1a4dec5e10ff5 0x26b416647478ed2) (w 0xbc445b49bf8b92 0x26f64de87fc9383 0x18fe320863f000d 0x10ba320c9630e71)) (q (w 0x17842e549c3805a 0x271e09e894e938b 0x272617782f10f79 0x12524e5c2f11055) (w 0x196435849cd8722 0x14860ea85208cb3 0x1ac602b80590b11 0x10c24e7c5310595)))) (q (q (q (w 0x26b42e549d187d6 0x14c02a858893a7 0x275e178837893ab 0x1af24ecc54d0c31) (w 0x13bc3f646558caa 0x13d43f849db89da 0xfac4edc9db10f6 0x177c31849dd924e)) (q (w 0x26d619d89b493bf 0xde432ac6550e79 0x177c19a863493c3 0x26d614389b493c7) (w 0x27963d084ef0f65 0x279e42584ef0fcd 0x524f4c2870b99 0x152c1e44815902a))) (q (q (w 0x171c2c589de93d7 0x20d427787e493db 0x27c62ef863493df 0x1fda4f9c1430991) (w 0x1cb24fac89b09de 0xaf4318472d8e7e 0xa1c18f49f78c6e 0x1cae3b4872a93f3)) (q (w 0x1baa4fdc6590639 0x27f636286eb8ec2 0x1b1436cc7610db1 0x26321ecc38707b2) (w 0x133a047c08f0126 0x180431a49ff87d6 0x280e2c6862e9403 0x126a502c39d0935))))) (q (q (q (q (w 0x133a503c5070846 0x16342dc4a0988de 0x28363ad871e9417 0x10b2507c3a50861) (w 0xe741c74a1180a2 0x285607a84969427 0x124a50bc0bb092d 0xf0c2834a1988e2)) (q (w 0x28760f282789437 0xe3a50fc3a70939 0x141c24d8409077a 0x188c15d86069443) (w 0x108c24942bb8c36 0x27b64f685729447 0x186a512c17d0a15 0x28a62a58a278bbe))) (q (q (w 0x28ae173854b0c45 0x186c30f82210acd 0x28be0ff8542945b 0x26920a5c44b0295) (w 0x28c62c0858904a6 0x18ba3d2c7a50029 0x1b1232dc65b0eca 0x1b161c38007136e)) (q (w 0x26de13e82851371 0x18da0edc1db0029 0xbbc3d34a33866a 0x136c3174a359056) (w 0x11142824a378b1a 0x1d0638987409473 0x132a51dc46f092d 0x11ac2644a3d87ca)))) (q (q (q (w 0x29061f58428947f 0x88630d82210c3d 0x2576166895d06f1 0x762521c6351081) (w 0xc9c319464b8c96 0x9642bd85a8948b 0x18d431885d50816 0x29263b4866c948f)) (q (w 0x23de31e88f70c2d 0x23ec2804a4b8bc2 0x293e4b78770949b 0x1354528c63d0976) (w 0xf4c3624a5389d6 0xef42a346c5879a 0x9643184a558786 0x131402c83f494af))) (q (q (w 0x9640f34a598992 0x187c1108631056e 0x29761a5837494b7 0x141c28581bf08ad) (w 0x173252fc38d0716 0x1be2530c5790632 0x298e25d86f98cb6 0x13fa532c491091d)) (q (w 0x25b621e841d12da 0x1bea533c58d0ae5 0x12fc46d86fb9492 0x46c25f4a49824e) (w 0x23c42824a6987a2 0x29b608c817094d7 0x153425487590c31 0xe3c23283f28eb3))))))) (q (q (q (q (q (q (w 0x29c61d2849c94df 0x2842539c4d5097d 0x1c4c3a54a1180b2 0xde23a5c6fd0b8e) (w 0x16742c04a75918a 0x1c4253cc3e114ef 0x9bc2db47118e82 0x1c1c33f81d90aa2)) (q (w 0xab41a483870d9a 0x1d94314862f0906 0x110c2da47418e6e 0x11bc4194a7b8a9e) (w 0x29fe2fc856894fb 0x16d2535ca6b02e1 0x10e42824a81887a 0x2a160c987a69507))) (q (q (w 0x18f2543c67511b5 0xd4c3e34a898ee2 0x135426b88411517 0x290e26a8a43151b) (w 0x1dc2547c4d51499 0x18f43b8c7670ed2 0x1354549c6291523 0x2a562ef85fd1082)) (q (w 0x1e9a367c6cf070d 0x1d943154a978216 0x150401785429533 0x17f42d581e114fe) (w 0x2a6e1c6851d0baa 0x1dda54ec67502e1 0x1c8254fc6fd0e26 0x1534299863d12c2)))) (q (q (q (w 0x2a8607887a692c3 0x28b2551c93d0c3d 0x13ac54a4aa58bf2 0x10cc2834a958b16) (w 0x1dbc39b85b5154f 0x162428985330e3a 0x20d42d5854d04a6 0x17f42498391152a)) (q (w 0x1c7641c838d0b16 0x18f254ac4330a05 0x2aae39f8aa98eea 0x13cc556c9611071) (w 0x244c2994aaf8fca 0x10b4219854d1227 0xe4400a8aaf0116 0x144c24b8493017a))) (q (q (w 0x20fc38e85d50bb2 0x20e42c58801154a 0xcf4416471d9066 0x153421e8912955f) (w 0x1db419e865a9563 0x1f941b0863d105a 0x18f43b8862e8cb7 0x2ace11c892e8ee3)) (q (w 0x8ea55ac4db0f8d 0x106a55bc29b001e 0x19643bc4ab98866 0x2af631e83231577) (w 0x1c7c314860d0a65 0x1dcc3b7875b0eca 0xeb42494abf8eda 0x1c76262871d1583))))) (q (q (q (q (w 0xeb405e83ef0029 0x1774561c493092e 0x1c7638e857b1002 0x1de4352c6c30d49) (w 0x125a361c63d059a 0x10a2562c493005a 0x18f2563c42d0052 0x2b1438e4abf957e)) (q (w 0x2b2601384308e3b 0x2aba565ca1f074e 0xc7a566c7e506c2 0x1c4427f4acf8686) (w 0xcc411d47118b6a 0x2b4612985aa8663 0x29fc2a182e103fd 0x7842d54a7f8a3a))) (q (q (w 0x2a6c1c6849714fe 0x17542fe85dd1002 0x2b0238ec71d0a3a 0x177c5494a7f958a) (w 0x2b0642085d51537 0x2b4e3c280870fc9 0xe445168961107d 0x2ac24b0c8390852)) (q (w 0x20c4516883f119a 0x5ca4b0c83912c2 0x11140cb850311e2 0x1f43f28785024e) (w 0x2b1c03580150116 0x20b42758801085a 0x13ac2e8896091e3 0xc1431149618a26)))) (q (q (q (w 0x258454d85d89563 0x103c205858b1582 0x167442084d509d6 0x20d24b0c71d071e) (w 0xe3c20789610a0e 0x242447649618e3a 0x2b5620785069583 0x15c1984ad7871e)) (q (w 0x2b6626288328663 0x1c741c7840b12c2 0x7d45598ab692c3 0x157c2a08543005e) (w 0x162415a81e70c12 0x258428e85d50bba 0xe3c205859d0b42 0x28b238ec8010e3a))) (q (q (w 0x140a4b0c58b1536 0x49c0cc84bd12a6 0xd741b2882d0fca 0x13544b04a9b89d6) (w 0x2586275859d1082 0x258455bc467071d 0x2afc38849618e3a 0x16243c28513088a)) (q (w 0x23c400a823900fa 0x10b4563839108e6 0x13ac2c588010852 0x167442084d5081e) (w 0x1c4638e88390a9a 0x16d439ecaab0e79 0x1c44418843d1557 0x20fc2a684eb0b16)))))) (q (q (q (q (q (w 0x2adc41a89611072 0x102c55b47118e3a 0x1c7453e871d0e22 0x25862338ad68e23) (w 0x1e9a388c71d0e22 0x15342994abf8382 0x150c10a862295b7 0xcb449e4add8abe)) (q (w 0x79c2fd85d70c3e 0x10f44008a9b15ba 0x16842c489571062 0x2b7e1c7840b081e) (w 0x17ec1c785a103cd 0xb4c2eb4ae18912 0x2b964b0883495c7 0x2b9e2af81f50a85))) (q (q (w 0x2ba62fd82930bad 0x296e2fb8a5b0c69 0x16842c483310995 0x1474235838f0816) (w 0x1b2636483868663 0x1c4428e8add15c1 0x2b7a575c8010e3a 0x1354388851d08b6)) (q (w 0x3144008a5b1082 0x2bac2eb84670e3a 0x2b9438e87110a3a 0x7dc00a4a5b8e3a) (w 0x132c2af80570a86 0x175c2058ae10b12 0x11ac23a8331071e 0x1c744008a5b1066)))) (q (q (q (w 0x13fa198c7110a3a 0x2b7e21e8a5b91f6 0x135427589571062 0x6140854ae19082) (w 0x150438584910a06 0x78c3b385690ed2 0x24dc30482bf0c52 0x190431447678bbe)) (q (w 0xeac0ff46418b6a 0x79c2a085430526 0xcb414d49378ad2 0x24dc0f188011536) (w 0x20c421e87670bae 0x12a423989570f4e 0x162442084d515c2 0x102c2ce840f0b42))) (q (q (w 0x116c2c58801071e 0x20fc388851d0e3a 0x1c7423384eb0662 0x150448685488663) (w 0x1c741988a7c8e23 0x20d44b0871c8663 0x49c56643318662 0x16041f08a7e8e3b)) (q (w 0x17dc31847678662 0x210426a8a5a921b 0x14c2168433121a 0x24de1f0858509d6) (w 0x152c2d68a270c51 0x10cc21483910a66 0x1c243b2871f09fe 0x1db43b9876f0eb6))))) (q (q (q (q (w 0x13ac41c84d50c7a 0x291449f823a92c3 0x24dc4b088410bee 0x24de1f085851002) (w 0x21c4b0c99d0fc9 0x13f4216878500d6 0x1f92522c433088a 0x26c40738a85950a)) (q (w 0x1e1254dc801002a 0x23c42248ae1835a 0x140c54d800f0472 0x1db43b78709148a) (w 0xf8427584d50c7a 0x17dc516476d81aa 0x24dc24b876d1082 0xcc41f085851596))) (q (q (w 0xe3c53f87670a26 0x1db61f284c48ecf 0x1d9e1c787671066 0x29fc478c14b0a0d) (w 0xc8a3b3c767106a 0x27a49bc82d024e 0x6cc4c14a458062 0x49c25f4ae58a16)) (q (w 0x1c7c466853295d7 0x144c31e87730eb6 0xcc41c783e10b02 0x20fc2a6871f89d6) (w 0x794304475b906a 0x50c060823b0bb2 0x20cc2648057002a 0xf8456585850eb6)))) (q (q (q (w 0x18941c783311002 0x1b3636683868287 0x1d9c41c814314fd 0x1f944d884968287) (w 0x13cc31e475b9002 0x1dd43ad8ad90ee7 0x14c29987210e7e 0x10a421685130722)) (q (w 0xf8422385810b0a 0x1752390c8390a9a 0x26c62ef875b8a26 0x17542ee82b50c11) (w 0x2426484861895b3 0xcc40a1872114fd 0x50e3b3883f071e 0x153453f871f1069))) (q (q (w 0x1c7e41c8767107e 0x10b4193804b0475 0x111c2c289a3082a 0x6741ba432787c2) (w 0xc9c53f472185fa 0xcc4400871f0c6e 0x20cc0a18841071e 0x166a0a1c38f0eda)) (q (w 0x1c3430943278492 0x1c7e4e583748e1b 0x1d9e0cc81ad15a5 0x12a424b80e70f4d) (w 0x46c545882c95a7 0x27f41c34a8b824e 0x8e416f8aa293fb 0x2f456180150b0a)))))))) (q (q (q (q (q (q (q (w 0x2a8e4008497158a 0x2a8a576c7130df9 0x50c2fc85d90662 0x20b41b087e48287) (w 0x2aee55d863c9547 0x1602577c54b0a65 0x20042e88ac51586 0xe4455645d18662)) (q (w 0x20e2561c83f0926 0x50c5614af19582 0x17442ee81438a26 0x20cc0bf84c88ba3) (w 0x2b0e27b84eb13de 0x1f9426284f31065 0x20d42838a250846 0x125c2498a7f1586))) (q (q (w 0x24da2e8c5d11587 0x24de13d8225065a 0x24dc4168acd0639 0x24de13d8225065a) (w 0x2a8e08d811d1545 0x1752579c0cf091d 0x50e56185d10286 0x160c2c0805b07e5)) (q (w 0x2aee55d831e8ba3 0x2a864e582fd1541 0x1354561c6311081 0x1dcc47c850295eb) (w 0x293c25e477389aa 0x2b1400a48f98c7a 0xfcc2648a4f8182 0x15a45174af780b6)))) (q (q (q (w 0x5411d829703c2 0x1c4457b83a9125e 0x17742ea838d0bf2 0x93c11d4a2f80b6) (w 0x2004517432b8656 0x2bde2048506945f 0x14742c08a2f071e 0x28be198814312d6)) (q (w 0x17744008a4f147d 0x293e1c6805b07e6 0x1bf4316871d14e5 0x1abc3b787130eca) (w 0xcb449b882d0d52 0x124a354c4d509d6 0x25ac52786af874a 0x50c198851d0b02))) (q (q (w 0x18dc35488408dfb 0x1bf41c783e51066 0x17542ef8a2f106a 0x160402d832b0796) (w 0x50c4b5851d0bba 0x18f20a1c8010662 0x1c40b9432b9292 0x1b941c8841e8d53)) (q (w 0x1dd406a873f0936 0x1b96038863d133a 0xd940c2871f107d 0x1f94285861b159a) (w 0x10cc22789248dfb 0x147e0ea851e8e3b 0x7fa14ec1d30539 0x73c10141ff839e))))) (q (q (q (q (w 0x148e0ea85228407 0x8f211dc1d10475 0x73c100423d83a2 0xa6e0e9829a8403) (w 0x23a38fc1d31279 0x724116408b8116 0x8b629585f2811f 0xf721cdc37b0735)) (q (w 0xdf41ed43dd86fa 0x156e293855a87b7 0x17c22f9c52b0be9 0x72c14845f18a56) (w 0xa3e0e5828e8523 0x7ba146c1cb0519 0xdfc23041ef838e 0x118e1bf846288c3))) (q (q (w 0x7c2115c1c90455 0xdec1cc41f1838e 0x14660e685188733 0x146a28bc1cd0a2d) (w 0x13bc49d451b839a 0x1cfe07389988beb 0x29ca3b7c4f311b5 0x13bc491477589d6)) (q (w 0x236e0ea89a09003 0x2a3a362c37d0d89 0x13bc535492389d6 0x1dce2778772926f) (w 0x1a326c64d000d 0x190c003464f8c9e 0x191e32380068c87 0x762003c649000d)))) (q (q (q (w 0x19e40ec46498cee 0x19e633d81d88cef 0x76233dc67d03b1 0x1a6415741d98cfe) (w 0x19f63638386855f 0x18f21c3c6cb070d 0x1da4157463d8ef2 0x19a63898668855f)) (q (w 0x1b4233fc7610e2d 0x1d8434146998ec2 0x1a263b086888d07 0x1b6a345c7630d15) (w 0x1d8c32146c78ec6 0x19de3b186768c87 0x191a33ec7630cf9 0x1d5433c46478eaa))) (q (q (w 0x1b263aa86c88cf3 0x19ea003c735000d 0x1cd41c3467b8e6a 0x1b2e38386d4870f) (w 0x1932368c7070ddd 0x1c1c366464d8e0e 0x198635a86608d9b 0x193a348c6b50d21)) (q (w 0x73c00a464f8d6a 0x77e0ef8014839f 0x520eac1d50029 0x74400a41c5838a) (w 0x74e0e9801483a3 0x520eec1dd0029 0x206400a46b58fc6 0x1b6e41080148dab)))))) (q (q (q (q (q (w 0x52377c7c50029 0x207400a4707904a 0x563c180148e27 0x79a006c00d03cd) (w 0x4c0f340118022 0x79e1c085188027 0x146a28bc3810a2d 0x14940f345198702)) (q (w 0x145e292851683cf 0x25b228cc5250a31 0x13cc524451b89da 0x1cd602b88da8e2f) (w 0x1bf23aacab70285 0x158c372863d0d82 0x11440c28785145a 0x158e283850b0866))) (q (q (w 0x1bf628384471061 0xcc431888410ac6 0x2bdc2c045638eaa 0x50c3aa83310b9e) (w 0x22c21645638ac6 0x20c43f2844707c2 0x11cc2b184f109e6 0x11bc41987550286)) (q (w 0xcb438f45638286 0x1c442a4861f03fa 0xfcc0e885d70752 0xe3c235846d0912) (w 0x50c4b58af700b6 0x158c198851d0b02 0x162c2c68ac283fb 0x7f441d854d0b6a)))) (q (q (q (w 0x11b608e8ace8753 0x125a2b1c2d70e3d 0x147c2ea4755817a 0x3e44e5476183fa) (w 0x239427986150fca 0x16d439b873b11ea 0x10cc24b854d0b1a 0x17e4420883f0a0e)) (q (w 0x20e43b085df0bfa 0x7f441d8833071e 0x1d8e1b586148ec3 0x258c3ab85b70c56) (w 0x2aa454488f5133e 0xe3c23387608ed3 0xfb456281d28ec3 0x177406084c514b2))) (q (q (w 0xe3c3b0846b147e 0x74a3b0c1fd0a3e 0xea23bcc011001a 0x2aa44cf85070866) (w 0xea427886fc8753 0x1e0e19d83748753 0x20e441983a90ec1 0x1f1608e87c68753)) (q (w 0xea651683a9107d 0xde23f1c3b71205 0x23d435b481985fa 0x23d439b8924903b) (w 0x1144223883109e2 0x20e441f85070866 0x16e2410c7611066 0x2096462873d8e7a))))) (q (q (q (q (w 0x236e1bb86550b71 0x20c42c684f11049 0x141c2198451088e 0x1d8441085f71082) (w 0xea40fe883b1066 0x20861b287e48753 0x263234bc64d0d2d 0x2bdc262493b87c6)) (q (w 0x25261f384ca927b 0xea449ec46f1279 0x1a9416643a98ec2 0x175c24485dc8ec3) (w 0x26660b987e492db 0x10a44d0c05507ed 0x1cb45544a2f885e 0x106a51fc83b14ce))) (q (q (w 0xf4424983910656 0x10cc4188a591066 0x1abc0fe883b0a0e 0x9642d44a498752) (w 0x18c4535c635149f 0xe3c2338a4894e7 0x119c52c88329493 0x1aba547c83109e2)) (q (w 0x29245478ab788ce 0x29261c783a903fa 0x1942547c8c50b71 0x260c1bb4acf8692) (w 0xe443884af9918a 0xcf432a837695f7 0x1d6e22d875a95fb 0x1dac21f899f0b71)))) (q (q (q (w 0x6e43178785118a 0x2ad4285862515ca 0x16e23b5c50b0366 0x1b8439b8ab584e2) (w 0x1dac3f28071083a 0x10cc22887850b1a 0x29a23b5c3d10a0e 0x1f1c4c184db0df2)) (q (w 0x1dac52446f98c4a 0x29c20fec1fd1076 0x7f437e476b88b6 0x6fc28641fd9492) (w 0x1be637c87e48dfb 0xde2538c35d155d 0x255c4184aaf903a 0x1bc2572c3cb07a2))) (q (q (w 0x344c64aff8c9e 0x1762580c0110026 0x231446b4b0388b6 0x18dc19a850b030a) (w 0x7f44208451081e 0x240a0fec5071492 0x16343b84b05844e 0x102448747719076)) (q (w 0x1cf62c6873c960f 0x29240fe8b071065 0x2c1e205863683fb 0x141a584c3ab1319) (w 0x116c26441fd83fa 0x10242624b0b8226 0x3cc239849c961b 0x111c1d2842f0116))))))) (q (q (q (q (q (q (w 0x13c427988310fca 0xeac24e4b0f9066 0x25dc09e898d01ee 0x132426283e707be) (w 0x29240fe8b0f08de 0x2a4431641fd8752 0x125c06a8a9c8753 0x2c3e36083749493)) (q (w 0x185240ec81d06e9 0x170c25e4b1185ea 0x1aac4b7862d08da 0xd0c47a8a890eca) (w 0x6e437c4b13823a 0x2c562e1862c8df3 0x18d258bc58b0c81 0xcd44c18b198912))) (q (q (w 0x1adc06a8375092e 0x46c47a82fd153a 0x6e40e087e50f4e 0xe3c52f84570f8e) (w 0x2c6e28581850a0e 0x136c1a5894d0c59 0x28943f24b1d8bc2 0x1f92524c4971492)) (q (w 0xcd446b4b1f82e2 0x210452484890c6a 0x61455188c5163a 0x2926283844f0a16) (w 0x23143d382fd155d 0x113c52487c7037a 0x141c28581851636 0x7f441e883f071e)))) (q (q (q (w 0x2a8e56885889493 0xbf454b4ad18b02 0x126a54bc2e71542 0x177c2e34b1b81aa) (w 0x2c863668724963b 0x20aa399c6cd0e65 0x2632591c35d01b6 0x2ec4c64b2580aa)) (q (w 0x164593c497158a 0x1194594c4c50992 0x2632596c38f1657 0x2cbe2618a11158e) (w 0x29265248b2d1065 0x2cc6416835d1055 0x1c7446282fd13c1 0x6140db81b90f4e))) (q (q (w 0x13cc3f2850b0a0e 0x126a38ec4f11062 0x1c7441c83a5144a 0x13cc3f284f11062) (w 0xe3c5248b2b1066 0x165c481471d907e 0x4f44c649e18b32 0x16342da4a25827e)) (q (w 0x2a74591882c9493 0x2c4e08d84db1626 0x1e9a591c65908d9 0x7043e387e51626) (w 0x61422b8a5f0372 0x141c0fe883d0a16 0x1b943f24b13871e 0x2c4e58988329667))))) (q (q (q (q (w 0xa1c35b88ff08d9 0x20b44158a3506ea 0xd841b28acd0f8e 0x6140b481b3036e) (w 0x2cd615b8b0088db 0x187c31886350b3e 0x210259bc6010442 0xe3c38e8b371626)) (q (w 0x297c2c686f89627 0xe3c283883108ae 0x180453946f98a16 0x1be459dc8411673) (w 0x2c4c41d838f0e3a 0x28ac2dd46f99066 0x1cdc46283791627 0x10cc0c288f50d6e))) (q (q (w 0x1be42858507089e 0x180431846f98e3a 0xe3c59586f8967b 0x2cfe1e584c48df3) (w 0x125a568c3eb15a1 0x177c30f4b4188b6 0x19542dd4b4385ce 0x2cac4194b4586f2)) (q (w 0x2d1e1c7883109e2 0x11b659b846d1081 0x2cec1a5894d146d 0x1f1c0c2846d1076) (w 0x13cc3f288c50366 0x141c227850b1066 0x1c7437c8b47165a 0x11b60fe883d071e)))) (q (q (q (w 0x1be62ef85e11585 0x6f446288190f4d 0xaf4302471d830a 0x1c760df871c9033) (w 0x18da3a5c74b0975 0x293a40cc6311032 0x17f457a86350662 0x20f452d894d871e)) (q (w 0x1b4c1cd4a37887a 0x10742ab801d0cfa 0x23943738613118e 0x134421e89590eee) (w 0x14b41fc882f106e 0x20cc1e8883f15e2 0xe6c1c28462949f 0x2cc32786d70de2))) (q (q (w 0x12ec25f801d007e 0x1c243708951118e 0xf4452784ff0a36 0x28dc21e87ff105e) (w 0x20fc578852d1066 0x1c441f48b088a37 0x50c28e84730b02 0x2bc428d883b0662)) (q (w 0x20cc51b883d107e 0x1ac20e451b9062 0x99446283d10146 0x167420785b91076) (w 0x13fc57a858b0826 0x23d437389450e6e 0x124a209c43d0eee 0x12ec1c88a4f88b6)))))) (q (q (q (q (q (w 0x177c2094a5b918e 0x20cc4188a370a36 0xd5c11d85828827 0x18dc3e385cf151a) (w 0x118a28dc4d715ea 0xfa42c049fd93fa 0x146e57a851b0b9e 0x18da209c4131081)) (q (w 0xf445284a37951a 0x2a3600e839a94a3 0x2b0e21e841d118e 0x20b419a823f0641) (w 0x1794521863503b2 0x290e3ff88370bbe 0x145c52184b30b8d 0x1c6456183d1096e))) (q (q (w 0x155c33e86cd0da6 0x16d42dc854d0ab2 0x1344269882f106e 0xc4c31e8659087a) (w 0x1cdc3bb86e712b2 0x2a5c47b4a4391ea 0x2bd440c86f9091a 0x20fc2de8a430b16)) (q (w 0x20aa584c831106a 0x2cee1b2882d050e 0x20c441a8b0915bd 0x20cc41a84131082) (w 0xcd454b83748827 0x2bd440c8637091a 0x162c5214a97907e 0x18f43608a971487)))) (q (q (q (w 0x2a5e27d883f0b7a 0x2c2600e864f0dad 0x1074561845f008a 0x29442bb84bf118e) (w 0x2a24395896f07a2 0x2d1e21e87770dce 0x2b0c22f803f1611 0x12ec25f88c7083a)) (q (w 0x3b424b4b09887a 0x107c01081769693 0x1b145a487e500ea 0x171c22d845f0972) (w 0xf3436687190a2e 0x18342a68b471612 0x1ffc41788370b6a 0x12a43d3849f094a))) (q (q (w 0x2564189863d1232 0x1ddc3738a8912de 0x8621e88f50e6e 0x107c089806b0305) (w 0x126c22d8391097a 0x6643f280ed1692 0x1e9c21e8503168f 0x1b9c544896f0952)) (q (w 0x2d1a5a5c777128a 0x2d2c4184b4789fa 0x2d3654586369697 0x2d2a5a7c5130b99) (w 0x20fc4198831152e 0x2d240b687e4952f 0x116c25f841d0a06 0x29444b786e7128a))))) (q (q (q (q (w 0x5b61e88a890eee 0x12a43d383311076 0x2d1c2814b4b887a 0x1ddc4b786e7128a) (w 0xf2c25d4b479512 0x147422d8b518b02 0x10f45a34b538286 0x20c425487a71066)) (q (w 0x14bc2da4b55907e 0x1cdc2b98ac3118e 0x1ddc47a872b0dce 0x20ec1e88ac39512) (w 0x2d5e252858b0662 0x20f44a6851b0285 0xdd417c81d88a37 0x18f456186c10b22))) (q (q (w 0x81428d883b07a2 0x17fc19a83571602 0x1ffc5ab8af50c6e 0x1f1c27c84fb107a) (w 0x1b3433e86d309ae 0x127c417883709a6 0x119c579451b894a 0x146c5aa494d8bfa)) (q (w 0x20fc41a8413152e 0x104e42088331062 0x130228dc45b0939 0x1b4c5464a9794c2) (w 0x13e433e841d0836 0x6ac3d34ac3894a 0x2d560d5837495eb 0xcc441e85e11525)))) (q (q (q (w 0x83430a4b598b16 0x145a5adc5590b76 0xa9c2e486150a9a 0x1c645ad81d90546) (w 0x18b42cc85970d9a 0x267c252849f0c52 0x2b7c18988e512c6 0x17844ac8a891552)) (q (w 0xbac1664b5d887a 0x1b140ec80ab0162 0x16641cb820703de 0x16d42dd8aad0a6a) (w 0x1a1438c854d0a32 0x12f433e86cd1072 0x129424f83cd16a6 0x1a94506896f133e))) (q (q (w 0x2a245548adf14a6 0x2d6421e863d12b2 0x2d7441e814308b6 0x20dc41787ff09aa) (w 0x18a2055c83f1076 0x17845ae8b5f8b1a 0x2d86544896309aa 0x12c427b84170825)) (q (w 0x20bc3ff883f16c2 0x23144964b63906e 0x12a43e387a70376 0x614281850509ae) (w 0xe8452785c696cb 0x153430688390a2e 0x1c6446182490b76 0x20dc36486cd0e62))))))))) (q (q (q (q (q (q (q (q (w 0x296a398c3af105e 0x127c21e8731079a 0x2bb4373816d107e 0x1ffc5b089590626) (w 0x2d945b18837105e 0x10f43bb894511ea 0x2b7c01084a90f4e 0x8641f8aa9133e)) (q (w 0xe2c2de8a431031 0x1ddc4a28b6516c6 0x2104010843d11ea 0x20bc3ff883f16c2) (w 0x81c0ec4021906e 0x124c05f8476879b 0x290e1d087318936 0x2d8631681991599))) (q (q (w 0x7fa521c38b1485 0x15025b1c02b01e2 0x2da628e8b678742 0x16d42a5854d1072) (w 0x2aa40b6899f1076 0x3c424d4b6b887a 0x162c5b58b4a96db 0x1f925a5c4a90f4e)) (q (w 0x3b425e86331516 0x124c24d845b0b9e 0x144c28e8aad0722 0x20ec544896f1082) (w 0xe242e8843d02da 0x25145b2883b0826 0x105c3bb88f502da 0x12a43d384b109ee)))) (q (q (q (w 0x8441e8b4b087a 0xe8424d4b4b907e 0x17b4175861496df 0x16ec10381ef03b2) (w 0x2ab42a683970a6a 0x28343ff88371072 0x2aa44cf895911ca 0xbac28e85d085d7)) (q (w 0x1b3434287190a32 0x162c2cc85970cfa 0x20ec055838916d6 0x105c417883702da) (w 0x20f424f84a50962 0x20fc25487a70042 0x1742055cb4b087a 0xf4441d416d8712))) (q (q (w 0x2d2e376846285d7 0x1f945b5c0ed0935 0x119c24b4b718332 0x1074546841a96e7) (w 0x2dd61d5891e951b 0x2b62055c0ab15bd 0x6644104b778a3a 0x2a8655083789043)) (q (w 0xe841e888eb1075 0x152c2a688391586 0x2aa4373899f0b6a 0x1b4c27c8b570eee) (w 0x20bc41b84a50cfa 0x2d5e2c584d109a6 0x16025bcc0ed0305 0x4a41474b7b8a3a))))) (q (q (q (q (w 0x76411f8321063a 0xdd41bb82f905e2 0x81431e86c10cb2 0xd5c1aa882d1602) (w 0x2d5c31b8a37066a 0x210426b87c70ffe 0x8441e84fb09aa 0x12941c386950d9a)) (q (w 0x134c4178837107e 0xcc2147c0ab09a2 0x2a341e8883b16d2 0x152c2ab867d0da6) (w 0x20bc41b858b0b6a 0x2bec4634b579072 0x16042e883cb0712 0x2a3417584170a3a))) (q (q (w 0x12c441f883916ae 0x20dc33e86d3087a 0xaac11642eb905e 0x15344768afb8c32) (w 0xebc1c3874f05d6 0x25144cf8b650826 0x2aa447a88e50dce 0x20dc21e89590eee)) (q (w 0x13dc41f8417105e 0x135426884d30962 0xa3c010883d0156 0x17f423385d48043) (w 0xa3e57d86128157 0x175a175c3a10a8d 0xff420d43878bfe 0x6432744138802)))) (q (q (q (w 0x2bee20f841b0086 0x18aa5abc0bf1319 0x7642cc85b9048a 0x1c6428b85c90542) (w 0x2d6c30985570d9a 0x239418985e11496 0x267c544896312b2 0xdc45254b5b9552)) (q (w 0x2da61aa8b0096cb 0x1c0e364870309d1 0x17242e380b508c1 0x13241f88b2696fb) (w 0x4e44c64b7f898a 0x2e0626284cb08e2 0x131426483e7164d 0x106c02183dc9707))) (q (q (w 0x103404f4b85883e 0x2ca62378b28970f 0x2d6c2c68b650b71 0x178421e850511da) (w 0x138426e8b29107a 0x20fc3ff882f106e 0x256447280211066 0x2aa44cf8777128a)) (q (w 0x2d6e1b885b891db 0x155c0d28703080e 0x20bc41b88f70c26 0x2aa44cf895911ca) (w 0x23de3bb89450a0a 0x7642a686cb1519 0x69438183fd04d2 0x16d42dc85590aae)))))) (q (q (q (q (q (w 0x23dc2f286f90b16 0x1b9c3ff882f106e 0x10f42828aa9133e 0x2d6a47bc777128a) (w 0x11e44dd88190b16 0x16f421e850511ee 0x25144ac88e5107e 0x2104554899f0eee)) (q (w 0x20f2476c02111da 0x2a1247bc8331652 0x26ee54d80f701de 0x23b601088ed11ed) (w 0xe3c4c683a1123d 0x2e0247bc3e507e2 0x20e456183cb16ea 0x1e9c24f882f106e))) (q (q (w 0x11c44c64a858952 0xfc45bf891f1537 0x2d6c0778b8096b7 0x20ec5c283910936) (w 0x1b7427c8a850a2a 0x127c41788370d92 0x20cc25487a7094a 0x2df427287c709c2)) (q (w 0x25643bb83130dce 0x13842f089650dd6 0x127c252882f106e 0x2e14000839a950b) (w 0x2b0c36986dd07ba 0x127c252867d0d92 0x247c5c0400189f2 0x138c20987c70722)))) (q (q (q (w 0x2dfc23888f70002 0x1e9c41788370ad6 0x20cc41c8b2b0952 0x3540768b1e8003) (w 0x17342b88abc87bb 0x20b454e8afb0516 0x263451281450fca 0xf7424d83910756)) (q (w 0x132c22d84710226 0x1b3c56183cb098a 0x12943ff882f106e 0x1e9c27c84fb093e) (w 0xc4c31e89190952 0x20e43bb86e712b2 0x764141822a87bb 0x10411f85cb0d16))) (q (q (w 0x18342ac86d30d96 0x1074546857708b6 0xff452c85b50b72 0x20ec1ee83f9080e) (w 0x105c3ff88370002 0x256418984f9094a 0x1ddc3738a890e56 0x20fc4768aa9133e)) (q (w 0xc9a000c0211066 0xc9e2da85bb080e 0x20dc2b583dd8a9a 0x126a2bbc83f105e) (w 0xff42b9468b8722 0x16441e646cb880e 0x183429a85b50b76 0x25943758b7d0bca))))) (q (q (q (q (w 0x20ec28a86cb0d9a 0x1cac4cf80010aee 0x2a245548a0d0626 0x20bc41b8a8512b2) (w 0x127c25280210ffe 0x20f441f88ed09f2 0x601088331652 0x124a1e6c6510e4d)) (q (w 0x6943e345778a76 0x2a161d0849291db 0x50a561c00115bd 0x2d457f4afb950a) (w 0x7b42e385c916fa 0x14cc29c803d0c1a 0x3c41c8898d1056 0x2b4c24b8493158a))) (q (q (w 0x1e9c24f87ff105e 0x16542b94aff8952 0x18fc3678649079e 0xa240f5803d0c9e) (w 0x3c4077882b131a 0x14d41c883970936 0x173430685e50a66 0x2bfc22d84710b8e)) (q (w 0x12943ff882f106e 0x12a43d38833093e 0x2d9a2cac8390a2a 0x16742da838f0a96) (w 0x20625b2c5810b16 0x171c30685b50b16 0x119447b8b650a26 0x1e9c5bf845b08e2)))) (q (q (q (w 0x23de41e883f0952 0xfc446389bb0d15 0x16d42c585810796 0x23dc41c85210a9a) (w 0x20dc2b58b5d1082 0x8441987ff105e 0x2564189883f1586 0x140c554899f0dce)) (q (w 0x10f40008777128a 0x2cfc46348f7907a 0x1f9259fc4930722 0x2e260768b5d8332) (w 0x231c1e58b8111d9 0x20cc5b883910756 0x2b0c25487a70042 0x1ddc4a285030dce))) (q (q (w 0x165441f8001087a 0x8441e88f71076 0xc4c506883f1586 0x1656544872b12b2) (w 0xf2c3e381391411 0xe443f288c7031a 0x125c2498b491376 0x2514281859508de)) (q (w 0x421e87770dce 0x12a43d380211066 0x60a000c83f1586 0x1e14074813100fe) (w 0x6940d687a70f8e 0x863f281850356 0x16562a483bf0a85 0x126a194c3290c6d))))))) (q (q (q (q (q (q (w 0x1a7c0b848f78756 0x2b0e35b83788d3f 0x2dc607780e71319 0x2e2e13782fb1269) (w 0x235a5c6c56f0639 0x183c3164b8f867a 0x1f1c4c187209723 0x1f1c0d08af88e43)) (q (w 0x1c8455f49838f0a 0x9bc1b947219306 0x17b42f589e105f6 0x1c822f6c62f0c5a) (w 0x165c2da471d8e3a 0x1c742854721886e 0x441a863d0d82 0xef4398471d907e))) (q (q (w 0x3545a049838716 0x2be622d85ca957f 0x20625c9c3cb0995 0x20d25cac40f071a) (w 0x20625cbc0010a16 0x20d438e8b9995aa 0x20d4236838d0002 0x162c4124b9b8002)) (q (w 0x114c219838b1032 0x20d45cd871d0a0e 0x9c42dd471d8002 0xdd25cdc43f104b) (w 0x23145504b9d93c6 0x1b0428384531272 0x1c740fe883f0c7a 0x2e5c0c28001106a)))) (q (q (q (w 0x1c7655f84bc8003 0x1ac0c180e916ad 0x132c1e583f1083a 0x1f1c3d381310992) (w 0x2a860c281a50356 0x187c56682e706e9 0x160c112831c96af 0x20b4415858b050e)) (q (w 0x2b341b083650cb6 0x196e54486ab0fca 0xb9c5cbc5df0c39 0x19e4346808e973f) (w 0x834174823f0cf3 0xc7c1ba8377008a 0x18f435586c1063a 0x20b441582871512))) (q (q (w 0x20dc566836106ca 0x15ac3f2883d0ffe 0x3dc47b4ba19082 0xe8c07b849a9747) (w 0x2e961f88a6f131a 0xfc453783bf0575 0x132c595849b07ca 0x1e9c51280ed16fe)) (q (w 0x2e843f281ab0042 0x140a5bfc001082e 0x2dfc41a4ba191f6 0x172c2ae8a2696ff) (w 0x132451e845b071e 0xc7c19d87c6944f 0x2cdc51381130262 0x256454483130d56))))) (q (q (q (q (w 0xd94416882b050e 0x289e00087e506c2 0x132c51e84711749 0xcec18f4ba58992) (w 0xd94416882b050e 0xa2c2e54ba786c2 0x1b742ef86471753 0x107c5c28a2d0086)) (q (w 0x116c1c883a3118e 0x2b14271882d0936 0x5c3e3814101ee 0x140c5d28a250262) (w 0xc4c4a38945087a 0x289c4ac8aa90eee 0x20f420b87ff105e 0x42b588330fca))) (q (q (w 0x10f41958aa08dbb 0xcae41987e50dba 0x2dfa36ec1a50a05 0xcae41988350656) (w 0x1384513cb210ab5 0x141410783bb09ba 0x25142da85b90a06 0x2a865548777133e)) (q (w 0x20dc296843d0b1a 0x20ec000860b105e 0x2c2c2e64b219082 0x20b44158287063e) (w 0x1f94566836106ca 0x2a2418986ab16ff 0x2eae41c851512b2 0x210441d88331642)))) (q (q (q (w 0x140c4a1862e9643 0x20f24a1c4e50686 0x2c8619588351642 0x17040f483710595) (w 0x2dfc2a1862b1056 0x152c3f28acd06ca 0x258c4cf85b50b72 0x2aa432983130d56)) (q (w 0x20ec2c689591512 0x20ec5d5843d1082 0x20cc41e8b211082 0x2c861958523106a) (w 0x2cea5bfc02f03fd 0xf2c4f64b3b86c2 0x27b626484cb08b6 0x2dfe2a18b7f0a81))) (q (q (w 0x177c19a8b8d0b91 0x16d42c586310c6e 0x2b744168b7f0a96 0x2eae1b083651676) (w 0x2eaa481c3bb1205 0x2aa418986ab133e 0x441e89591512 0x4c45d387c69757)) (q (w 0x1aac39589ed0226 0x14544ac8a890626 0x20f421e8bab1072 0x2c84419883b0a46) (w 0xcae19587e5106a 0x177c31e86c116ad 0x2a244b18acd0c5a 0x2c8656e8b7e959b)))))) (q (q (q (q (q (w 0x10f43bb89450db9 0x2d5e173861e8dbb 0x2b7431182d916fd 0xf9459642d98a86) (w 0x15742da858b0b02 0x2e9e21e82d90a96 0x189c5d5c1990a05 0x16d4249845b0b8e)) (q (w 0x2564189854b0a76 0x1ddc4a28aa9133e 0xaea5d6c513087a 0x45d38bad1656) (w 0x2aa44cf8841107a 0xa2431f4ba7906a 0x189c41589650b96 0x141428180fb0942))) (q (q (w 0x116c23889bb131a 0x2d6c249849b0f4e 0xe441cb839300e6 0xf2c1f888c7083a) (w 0x16d4390858b0b02 0x20dc59582bb0a96 0x210441e87ff105e 0x2e9c41c8521087a)) (q (w 0xc4c4a3899f128a 0x44ac8aa90eee 0x189e419832b106a 0x16845d3c0570475) (w 0x2d9a2d0c5810b12 0xe8450c4b678aba 0xf941f8838f131a 0x2e9e1978ba69433)))) (q (q (q (w 0x2eaa5d6c1190641 0x151a5d7c777128a 0x23dc1d5855d0056 0x28661f28a19071e) (w 0x187c11089a31669 0x144c2e385df0c6a 0x2cfc22d8a1916ca 0x286621e8b37107a)) (q (w 0x2d962cf89a30c6d 0xc4c4a3899f1431 0x286600089591552 0x186a5d8c59d071d) (w 0xc9c2a5852f163a 0x26ec28285030942 0x124c24d87a708b6 0x106c1c8839316b6))) (q (q (w 0x20bc41b83cb07e2 0x16225adc43d0ad6 0x2e9e2658b65174e 0x2564189862516b6) (w 0x2514554899f128e 0x148400088330eee 0x20d441e8a191072 0x2a82313c6271066)) (q (w 0x182c41788370332 0x2a6c24949478a5a 0x2a6e19e83749433 0x251a513c20f144d) (w 0x251e0008841087a 0x11c4550c1350991 0x2e041f3898d16b7 0x21042c689469767))))) (q (q (q (q (w 0x2ed619e8376928f 0x29624a3c9471075 0xa0c2e44bb78912 0x1a44328822b0bd2) (w 0x18a22f4c7ff106e 0x17a436784dd0bce 0x16d42dc823f0aa2 0xf541e78a7b0aea)) (q (w 0x20dc51f843d0b1a 0x1d9439b8515105e 0x1cac4ac831311ea 0x251c41c883b1512) (w 0xcac41a883d1082 0x28a429945e98c4e 0x126c22d83910b8e 0x44c54e80d5092e))) (q (q (w 0xc4c506800113da 0x1454544872b12b2 0xdd2348c8390332 0x2eb441649479466) (w 0x15bc1ab83510f8e 0x180c19a85c71602 0x162c31886370bbe 0x15be2a5855f0b6a)) (q (w 0xac10a82dd03fd 0xb62514c49b0a8a 0x1cdc59f845b0ade 0xc4c3bb86e711ea) (w 0x10f454486ab12b2 0x189c41d85230bd2 0x20d441e88330656 0x20d441e86910002)))) (q (q (q (w 0x17a4313883b0656 0x9ec17242d99066 0x180c180861c8657 0x17a61f28a768adf) (w 0xd3e301834f0c69 0x25f230ec54b0b69 0x6cc0dc87c7118a 0xf0c15d4627830a)) (q (w 0x1b943c246918716 0x614348846d08a2 0x189c3f285070866 0x416c88410a16) (w 0x1924344822a8c4f 0x93c29085868dcb 0x28940bc835911ee 0x2ccc0aa83e50282))) (q (q (w 0x18c431b87850c06 0x6142ce8451147a 0x428384330a16 0x50616c88330c4e) (w 0x24e459981791749 0x50423684530f0a 0x10cc2858185082e 0x50616c88330a0e)) (q (w 0x1e14265817b1665 0x142c0c284510812 0xb6441985070866 0x256418985c68b0f) (w 0x28a441c85150c4f 0x116c30d86230bbe 0x11b452c83c3077a 0x50441d85230b0e)))))))) (q (q (q (q (q (q (q (w 0x441e84170a0e 0x262a0a0c83305b2 0x152c2a042d980e2 0x1e9c22d8b488b0f) (w 0x2b3428981ab0b9a 0xc4c3f2865b1676 0x135441e897d92b2 0x210441a80010282)) (q (w 0x262c21e8baa9317 0x210426a88f50e12 0x5c24c5c141106a 0xd5c31b471d8e3a) (w 0x8845b44a258b3e 0x16744a34b338c6a 0xe8447a838f0d6e 0x8543d385470356))) (q (q (w 0x157c31182e70616 0x289459986031602 0x251e26b8b370f8e 0x2b7c0d58b470f4d) (w 0x23d43848503030a 0x10f40008141128e 0x2c024a3c8351316 0x152c311856f060a)) (q (w 0xc162c5859f0b6a 0x76415189cf0b91 0x1e9c0d5826906ea 0x152c31182e70616) (w 0x16e42da882b0d9a 0x20dc2c5830514f6 0xc1610287ff105e 0x12dc344808f0641)))) (q (q (q (w 0x230c463872f07a6 0x152c19385b50726 0xddc17382690c46 0x134c417883706ea) (w 0x43a193c43d09a2 0x3b418583d3806e 0x6b43f287a70f0a 0xc9c0c281990356)) (q (w 0x28dc31b882d066a 0x180c580843d060a 0x1f1c5128b330bbe 0x15ac26984d109ae) (w 0x262c0008625106a 0x1b9c47a87370d6e 0x256418986530eee 0x20f40a08a890d56))) (q (q (w 0x2bd2182c9471072 0x1a2658083278616 0x152c30d86230c06 0x1cbe2c5859f0b6a) (w 0x230c25084a70e65 0xe3c12487a707f2 0x15842dd85b5168e 0x189441788370a96)) (q (w 0x61456f80010e6e 0x23d4384843d0a06 0xc9c31147338282 0x10f42818b010e66) (w 0x180c30088f50e12 0x5b42b343278002 0x28943e3416d8a42 0xc142b583270dba))))) (q (q (q (q (w 0x5b2193c8351316 0x1cbc193861b0442 0x1cdc182843d0a06 0x262c4a388f50e12) (w 0x12c40008417106a 0xe34236416d8282 0x2bf42dd43058716 0x2bdc29d8580864f)) (q (w 0x1cc41df846d15aa 0xc1415d81410962 0x181a36ec16d0002 0x159e516856703c6) (w 0xaec39883bf0dba 0xc1400081410962 0x1cdc412460782da 0x10cc228878511ea))) (q (q (w 0x152c1df846d0a0e 0xc140a084b10e62 0xcd41ba46dd82da 0x16742858637030a) (w 0x141a397c2e708da 0x23d435b872f1306 0x431181410962 0x5b60b686070dba)) (q (w 0x10f42c685bf0c81 0x135452883d1147e 0x152c41d883d0282 0x186c2ef8b5e8b7f) (w 0x447a87650c0f 0x16fc0a084d51076 0x16fe0b688351082 0x19061aa83571601)))) (q (q (q (w 0x1b7626b87c70c6e 0x1b7456f83b31611 0x10f446385b50b16 0x1ffc417852d0abe) (w 0x16fc41a83d10002 0x1b9c47a87370a96 0x5b441d877715da 0x193a397c83d0282)) (q (w 0x20b454b822908be 0x134c2688a370d9e 0x15e43ff882f106e 0x2942399c5730b16) (w 0xe5c1c98733149e 0x20e428a85330722 0x2834189872b0e5e 0x1ddc4ac8a8915da))) (q (q (w 0x5b441d83d1107a 0x152c2df88350282 0x16d41da8a268e5f 0x162c21e88c70b72) (w 0x14b4305882f106e 0x1b7410a8544904b 0x188c41288c70722 0x1e9a2a2c4d109a6)) (q (w 0xa1c415830716aa 0x177c17385c9062a 0x28dc416861b0c46 0x14542b985790b16) (w 0xc4c39585451072 0x2a2435b87370dce 0x20f447a877712b2 0x5b441d83d10a46)))))) (q (q (q (q (q (w 0x42df88350282 0x2bb452d45458e5e 0x20ec1e887770dce 0x151441a814102da) (w 0x16fe1c887308a8b 0x106c3708737119d 0x1cc421984510722 0x152c2ae846d0a0e)) (q (w 0x5b441d83d10962 0x42a283050282 0xe4455c85068dbb 0x148c3bb86e71452) (w 0x5040b6883b07a2 0x42a286dd0c46 0x14cc2d685728dbb 0x1b9c506872b0836))) (q (q (w 0x16fc3bb89591512 0xc1436e88390a2a 0x5b441d83d10a8a 0x50641e81410962) (w 0x5b606a80f9163d 0x135c3e386410c69 0x50c1df84988a8b 0x6ac538894a8933)) (q (w 0x16fe17383070f4e 0x23b236ec58b0c65 0xe142ad472f8c82 0x36c0b843858be2) (w 0x230e20584c4904b 0x20aa467c43d1491 0x9ec06a82d70d86 0x50417385d90932)))) (q (q (q (w 0x2c041848af485af 0x20b40b187c48933 0x16144d1823104a2 0xf2c24c82518226) (w 0xb5c22d84bd0976 0x140c41d858b030a 0x135421e88cf0c3a 0x23d439b8709106a)) (q (w 0x152c420877715da 0xb5e00082210c3e 0x10f42dd836f0a05 0x116c2e78b508c3b) (w 0x177c30e862c8f8b 0x1c2441a84d505ae 0x152c47a87650e6e 0x2bb43e242d79082))) (q (q (w 0x163441d858b0eee 0x23d43b285df0c52 0x18760a0883509aa 0x27f405a80af0d85) (w 0x94434440b588f6 0x2d425e84bb0796 0x20ac30e8143075e 0x140c41d81850b7e)) (q (w 0x10f456f858d0b2e 0x2bb42de882f106e 0x188c17385fb0eee 0x186c2ef86290b16) (w 0x4384814105ae 0x23d43b2883509aa 0x2ca441940b59082 0x1b7205ac141016a))))) (q (q (q (q (w 0x1cdc28185b50e5e 0x96459a42518e12 0x88430f890d0c6a 0x40a080b50bee) (w 0x2d450d81fc816b 0x14745b342d78282 0x114c0c28a748b7f 0x23d435b85070a16)) (q (w 0x7f416b862305ce 0x60008141016a 0xf6205ac3a50a81 0x22c4cc41418092) (w 0x94c11d41fd80d6 0xf663b3842c85af 0xfbc52989bb1681 0x14ca30ec3d90796))) (q (q (w 0x1a261c888390a2a 0x124a36ec42912ae 0x1a2622d86af0d12 0x1f1636e83cb14a6) (w 0x2564506861d1076 0x20f400088311246 0x8e439f898c91db 0xe3c2fa85890f4e)) (q (w 0x255c1ce806b0a42 0x8e6214842d158e 0x1d02476c54b11d9 0x14841fc85810b16) (w 0x20dc4ab82391072 0x1b0a11cc7ff105e 0x2dc42998a350b8a 0x125c41c839101aa)))) (q (q (q (w 0x294c22d86af0926 0x20ac11c83cb07de 0xedc093882d06ba 0x187456685030e3a) (w 0x441887c51076 0x23d438488ed0a96 0x28343bb8aed0cae 0x126a11cc83d12b2)) (q (w 0x210238ec3a71222 0x171429942398472 0x20ac2d68a530d86 0x187416d87730796) (w 0x163441d865b0b02 0x148441c862305ce 0xe4400088310d5e 0x122424b80d50926))) (q (q (w 0x162c4ac8a0d0576 0x20f447a87650c52 0x210411c861b0bbe 0x18763008a2c8473) (w 0x16042ce865b871e 0x10a44ab839d0a42 0xe7459b838e8e83 0xf8425d845b0926)) (q (w 0x12ea3e2c7410796 0x1a2636e83cb0d12 0xde452682451205 0x20ac13f819906ea) (w 0x125c59d82db0fca 0x82c22d845d07f2 0x14e42e385c9071e 0x1cc428a8391073a))))))) (q (q (q (q (w 0x177c30082e71072 0x152c30d8623016a 0x1f1441d85230d12 0x20c43ff882f106e) (w 0x1adc11c84b10002 0x28343bb8aed11ea 0x82e41e89590626 0x20aa11cc38b0c39)) (q (w 0x1f4218461d83da 0x294c5b883cb0f8b 0x116c398849b134e 0x12c441a86af074a) (w 0x140c0cc897c91db 0x10cc41e88f50e12 0x240e42088350416 0x11e434c86f3095d))) (q (q (w 0xe441d987310732 0x1bce29a85330046 0x152c47688390a2a 0x12c4305883d1062) (w 0x177c5b048ed8f4e 0x23b441d49118c36 0x13fc4ac8a0d1206 0x140c0d588411222)) (q (w 0x1d9410584330e12 0x23b641a800111ea 0x240e1d28b370e61 0x1cc41c7842314ed) (w 0x148411c89119306 0x2d8c2a449479206 0xe9405a855f0936 0x66459d87e49297)))) (q (w 0x152c30d85df0b92 0x252c41c85150de6 0x20f44a3883b0a46 0x20c40d587a70c16) (w 0xc4c27f850311da 0x23d44ac8709141a 0x4258820b0866 0x20b906a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712463),(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(16,8080457604843490779166),(69,113810124980367),(71,1342130966025822218),(85,139104530219221),(90,127558852821199),(155,707150362641645626),(160,2028463814962558657141726528421931),(161,1094503916161794222),(164,981886983952629915),(165,123709286916303),(182,86444948394486318286241818),(226,80273610948643),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(243,194621209362531),(247,1324087979945549830),(248,1324114368224616454),(254,708164270802527116120000036890),(255,819750800968704134),(256,1035927981128999046),(257,1035927981531652230),(261,75264561504044321900036187),(272,16712106153),(277,1342104577746755594),(278,13724936101522781667380),(284,139104932905173),(285,837765199746654346),(286,1053944578930204810),(296,68460373836720224970156569239164256336),(326,11289668611578937106450),(327,931043344219167655751412547668),(328,11289920815357093109778),(333,837769598330101906),(334,1089973376486105234),(340,16617053857906804222971012032785301525),(343,126034796609696959604080660),(349,1135044011537268948),(363,1067455377946534026),(364,232756605736840407239085965329),(373,127558852616358),(386,15101239470),(392,136351858475160),(393,3449203),(403,4612154436773059362848),(404,139104060137627),(405,828762947891413043),(408,1094505017351143598),(423,139104932552885),(450,7545947725658798511526516850327592),(451,1139544311555596466),(460,1468216364308684806),(461,1468229558448218118),(468,563013731404709948),(486,13318999609771288756258),(489,6789163015433339715729),(492,7674777890848391307297),(493,12175328513094859710474),(494,500916249595990120877827675837286534676546),(521,12322848430735546228806),(560,1522266157712302098),(561,1522279351851835410),(566,123708749971630),(588,75262458350038843097096225),(651,194620672491619),(652,194621209395299),(653,13288783955),(655,15705358563),(656,16242229475),(657,16242262243),(674,76473560885451966210875483),(685,13282196222757367775272),(689,837771247530205330),(691,76171514204269563728265416),(695,1139547610493149365),(699,128108608643282),(707,127008761233513),(714,127008761258150),(717,2515288693821595292415957181939756),(720,71032730754029767500349595),(735,1121529913650503881),(744,8707921672962785788108),(756,1139539913509396685),(758,63144820480378256014618095235520495650),(760,13724918087124272185396),(761,13724936103172250435636),(762,10551974489564368805902),(771,14020647019878212788316),(782,819750796605579271),(787,522480785271013458),(798,3539038),(799,14351864145614343323654),(800,1139514621251879069),(801,14499438098204019736582),(802,297135835857880420980431011864),(803,14647012050793696149510),(804,14315123789751604543522),(805,2312442300355490579888528234397714),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3449143),(810,3023169),(811,3514655),(812,3547451),(813,1139547610359103688),(816,3350799),(820,3514653),(821,3383583),(823,2547999),(824,2744607),(825,1117015865104793657),(826,2351198),(827,14499591230488700059682),(828,262473513392650549699564290058),(829,14794739135668052885538),(830,14499591248083033849922),(831,3187043),(832,120406859243667),(833,3186983),(836,487341842760855334619383509428149047492699),(837,1228871),(840,1135044011537080521),(841,3186995),(843,11326598117525976858630),(844,3187015),(845,3383607),(847,240188780772685932243049463830),(849,1292563883072208918),(850,3547447),(852,86441664446133808216096785),(853,3416379),(854,3039547),(855,15503868111),(856,129207784136843),(858,711649014735487006),(861,3088705),(863,2892097),(864,3547457),(865,423369154989801494),(866,2028466290842674116885172300431366),(867,3219787),(868,14647165200672710262850),(869,1630361895557636173),(870,14942313105852063088706),(871,15052993570294320398402),(872,3318099),(874,1035908187906162790),(876,3187019),(877,1089951383434608754),(878,886427939908814106850570887272),(880,3383631),(882,247605539200120032794440384522),(883,3514703),(885,3187027),(887,702641815480746012),(892,1062945177692184691),(893,2842911),(894,123709018054801),(897,2515266406971510306941989988876316),(899,1116972981198831736),(902,1589837196700745816),(904,1117019716349132998),(905,1053922586415644778),(907,27808651491856696322809878),(910,13960339591),(911,837771247731761298),(912,1657393389329047629),(916,3383659),(917,3416427),(918,3481963),(919,9334903777295392841761),(920,133055538430150),(921,2268364312648779157644852073799253228896760648434318901254),(922,1090000867430719627),(926,563008783602286640),(927,14295441555),(928,76473745659174319057133770),(930,3383667),(931,3416435),(932,114363101986951),(933,287236849347507371761057022026),(938,14094327955),(940,299612622926008835875686055961),(941,134156726853715),(944,1950089428668399638),(945,13872496542763148877873),(947,932340789974671393),(948,4612231017761222754398),(949,127007485771859),(950,129207314825421),(951,10551947470165694996502),(952,8633859921557018345532),(953,4612122917624390877215),(954,12765709902292852490266),(955,3506270),(956,810746350761476242),(961,1441184320109936669),(978,684627416971264024),(994,932356186828841099),(1009,16617155289764583561958767352223170594),(1024,10551974509357457203214),(1026,819735405792378934),(1028,837749804301860922),(1030,927821796849270862),(1032,981864992377716826),(1034,8264852994036614611039),(1036,1139547061408858324),(1038,51681073496096),(1040,100616991678497),(1042,86441664338047417159204889),(1044,1134987379708313724),(1120,16309248198),(1121,130306826453197),(1122,11678122033),(1123,1504255607157899334),(1124,196819561537571),(1125,113813011112078),(1126,1720391),(1127,13577366647034503503951),(1128,3383655),(1129,2629919),(1130,1117019166458323040),(1131,51681073430560),(1132,157783945510944),(1133,486432744248049696),(1134,708176663915671796788658708502),(1135,932357836364718222),(1136,932357836364963985),(1137,157783677075488),(1138,3449209),(1139,175925618802705),(1140,8264979067335235330075),(1141,1094503917638443206),(1143,8486484160886587252763),(1144,15101231311),(1145,13023824671998182866958),(1146,3383390),(1147,15503376519),(1148,423388948615282714),(1149,2891870),(1150,436900846807679008),(1151,3383611),(1152,139104933011640),(1153,626472924439956034361161801902),(1154,3481959),(1155,1914086473058533414),(1156,544992735825428536),(1157,129207314825423),(1158,139104933011692),(1159,16309248202),(1160,626470808561476752184297791695),(1161,3984965150913935835206),(1162,116562259992721),(1163,1094498968359100563),(1164,3547423),(1165,96722109052197495193927712),(1166,2515288693821595256373964144181282),(1167,13288808583),(1168,86441664500191847218667534),(1169,563003285842886688),(1170,13577587343758350671952),(1171,123159933337695),(1172,123154966257695),(1173,13577348622738778431536),(1174,124523823969273488976773152),(1175,1094477525801844870),(1176,1013423728900579470),(1177,1396182408629731366),(1178,1441220604195176496),(1179,29319698112917294823981078),(1180,14027399318),(1181,7637875396051473678470),(1182,133605764063437),(1183,139104596893867),(1184,2629947),(1185,309517654397566396361548759069),(1186,3514721),(1188,120410281820299),(1189,9187519004479986188441),(1190,1139544310682984601),(1191,1008886590141939808),(1192,3383643),(1193,2892123),(1194,2580767),(1195,127007553347786),(1196,3440734),(1197,120410416455834),(1198,2066283061725987340310),(1199,1414228693312036890),(1200,6420178558071242670094),(1201,3416445),(1202,14315123807345938333762),(1203,14698070163),(1204,1139547611231699122),(1205,1094504467595583658),(1206,133605831123122),(1207,3416411),(1208,114363102470286),(1209,139104933011688),(1210,62871780463815627174445190),(1211,113261375897695),(1212,120410617798795),(1213,138548934582331),(1215,1035930179346415677),(1216,1089973374874959933),(1218,1117012564959494239),(1219,1612355193964904486),(1220,1117005967889727583),(1222,95667310641286),(1223,1035951070201561183),(1224,8633787858466026315806),(1225,8929278060856559296542),(1226,8634085096041432768608),(1227,73148646171804746002489439),(1229,8486340030308973068315),(1230,423355959239426062),(1231,3481969),(1232,1053962173263995023),(1234,138554371612844),(1235,123159598211216),(1236,3039601),(1237,120410684883144),(1238,3039543),(1239,7674750867052342616200),(1240,133604756594787),(1241,113812742193233),(1242,34758794281953104350126106),(1243,16616688732438838669006218255830958086),(1244,2028404384168011861222355525255174),(1245,783709357552181281),(1246,9298275992726473170974),(1247,35063091961344752762634262),(1248,1117021357562339383),(1249,936862532081139847),(1250,13651153631026661179442),(1251,67707926288481080732336224),(1252,136349642858551),(1253,100067236061241),(1254,14094090311),(1256,1058466322848465038),(1257,1400683263504826418),(1258,129207784038539),(1259,1441218404903419936),(1260,1693419987257720888),(1261,123159128031327),(1262,1058469071358771295),(1263,16980476021),(1264,2535571101611267883558907536539682),(1265,16979501117),(1266,1008893188150911000),(1267,1008906382693097526),(1268,13651108582383788974135),(1269,936859236700323945),(1270,916185046192895401651203825762),(1271,123156980547679),(1272,16980082805),(1273,120410617634963),(1274,1053965468711075935),(1275,16980476085),(1276,11585073225236054728730),(1277,1950091627960090666),(1278,282280555201983913344918634514),(1279,1058466323049865370),(1280,139104932765884),(1281,1711436585058926652),(1282,13893181590),(1283,123708951322774),(1284,133605361270938),(1285,1657393389530382384),(1286,3449191),(1287,127007486197902),(1288,114363102093451),(1289,116562125750471),(1290,14094360723),(1291,14094131347),(1292,986397181723361414),(1293,15638208713),(1294,99517681959056),(1295,115462613680263),(1296,123709286867094),(1297,115462748365003),(1298,139103992914077),(1301,16710967353),(1302,136905574105288),(1303,8634058125577939419334),(1304,1135036313881944266),(1305,16980475965),(1308,12986944728738331623441),(1309,16309248150),(1310,129207314784410),(1311,8633859921557286797386),(1312,1058466322915647686),(1313,133056410894537),(1314,62870046267194771252543623),(1315,1139544862452498635),(1316,1657393389530579024),(1317,4612231017210527285304),(1318,436900847076180000),(1319,1622099),(1321,563003285842837578),(1322,127007620407462),(1323,139104597024941),(1324,1053962723422486732),(1326,1441220603993653277),(1327,123709354000541),(1328,7505387856700126030729720984199195),(1329,309517654286876930768894509116),(1330,1098995420422660244),(1331,1630371791766306890),(1332,856686849419560108616812060701),(1333,1139544862050042060),(1334,86441664356061815668711446),(1335,7785453852792479875210),(1337,139104597393612),(1340,1139539913509298381),(1341,1657384043413250121),(1342,133604824170586),(1343,126457931743432),(1344,1657384043480358991),(1345,106389051217824415813804064),(1346,15503868105),(1347,3468397745861227175958),(1348,3407966),(1349,9334903777290224918555),(1350,827042477460491789297842208840),(1351,1657420330048520272),(1352,3121246),(1353,563013732344250460),(1354,12987449133546267705376),(1356,1855551773738893372),(1357,1441220604195176480),(1358,423355959239458838),(1359,2842718),(1360,120410617389203),(1361,9298226495469085360330),(1362,1121529913314812104),(1363,1843281),(1364,3473502),(1365,59380607991888),(1366,8486285966768587128902),(1367,51680804995104),(1368,136904768413865),(1369,8966176068551625236614),(1370,202317387923473),(1371,133606166667471),(1373,423371354281492506),(1374,423370803921633306),(1375,679959),(1376,544999333499224152),(1377,226503153811488),(1378,1720455),(1379,114363102478471),(1380,932356186828890247),(1381,115462614106247),(1383,123617277192007761833295906),(1384,9298217483321558556876),(1385,7748416218115399753817),(1386,15906644173),(1387,130307229122760),(1388,9298276039463033012434),(1389,1612355193965133894),(1390,136904701657257),(1392,95667176087585),(1393,1099011914909294775),(1394,8523332606440998920267),(1395,1121523315976364201),(1396,1121529913046130869),(1397,104575551798932479471476767),(1398,3514715),(1399,1612416766616289350),(1400,8486285966769795088472),(1401,1098995421160906905),(1403,15101173963),(1404,1666447868389384242),(1405,1094503917571162286),(1407,503677390255537157385878224133682094620761),(1409,134156727500883),(1410,145657470096019569166547312004427082432546),(1411,139101979893948),(1413,14697521179),(1414,120410617815245),(1415,238048294404128),(1416,13872496542763148828697),(1417,1657461557439176752),(1418,114852565067372739238002739),(1419,8744319704670403264592),(1420,139102516830396),(1421,1622039),(1422,1666466560019808338),(1424,9187523510829667762350),(1425,15975443367817631907869),(1426,914326391666892934),(1427,115460399128714),(1428,16309248174),(1429,14698586286),(1430,120410215088302),(1431,66196474086762586370695314),(1432,11677417526),(1435,1139547610694721710),(1436,1139547610627612876),(1438,139104932954325),(1440,1228883),(1441,16711065657),(1442,468418345470132256),(1444,14094164121),(1445,1801502528748806162),(1446,9335115446472711331867),(1447,1666456664415027250),(1449,57494040027610030316901101398695575643),(1451,16712106041),(1452,586854610392653934312779661404),(1453,14698127507),(1454,95668115611681),(1458,139103993151661),(1459,136904701657289),(1461,13288857753),(1462,13289054361),(1463,15503794326),(1464,95667780509834),(1465,16309198998),(1466,15503401095),(1467,76171477315286115515269330),(1468,720663361889706126),(1469,1094504467595583690),(1470,111838108835827811588194388),(1471,8560329705972183711912),(1472,986399380746772614),(1473,120410617782446),(1474,6775141880085588885621298107613254),(1475,62871706699349633019265160),(1476,783710457936224289),(1477,1441220608355950633),(1478,94904698711896048877920306),(1479,563001634427633696),(1480,114852565094394337404878905),(1481,14698102859),(1482,1139547061408637133),(1483,136904768422005),(1484,9335169527060629192909),(1485,202317119479825),(1486,1441290976831668256),(1487,136904767873081),(1488,436900847076114464),(1489,15503450247),(1491,9335110971468977619118),(1492,13651113095329265180691),(1495,436900847076114463),(1496,1139541013624946888),(1497,986401030014214278),(1498,1441220604195110944),(1499,9039958558841304105164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401217,get4 s2401217 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401217 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bce041807d1319 0x1b664b286d907b5 0x171c2e682a50be5 0x1cbc2cf863291db) (w 0x23cc28149478932 0x6043c287e5032e 0x10c4219806b0de6 0x441883eb0852)) (q (w 0x2a5436e48f381aa 0x1c2450681ab07be 0x25643d3838f0a96 0x252c5b380b511ea) (w 0x126c479883b0a46 0x1abc1d2847108ca 0x252e0008831107a 0x20d24becb39071d))) (q (q (w 0x252e10588331296 0x8ec238832f099d 0x1c742168053131a 0x103c3488b2c9307) (w 0x16241298983174e 0x20ea4c1c3eb0b02 0x2862303c8410c0e 0x1b7429983ed0722)) (q (w 0xe3a36ec71d0a2a 0x116c249839d1706 0x181c2ef86010b8e 0x145436e854b0c36) (w 0x193a303c83d1076 0x1734415803d0512 0x116c07889bb0dae 0x8c249849b0732)))) (q (q (q (w 0x14cc29a83910766 0x2d024c5c7ff105e 0x186c2ef85c71712 0x6ac3d3898b0a96) (w 0x29324ccc50309fe 0x10cc30349a39376 0x1d9450683131332 0x145447a89590e12)) (q (w 0x441889831076 0xe3a303c83d1066 0x14843034983967a 0x20d4105894b1072) (w 0x1c74592842e8417 0x1b62303c3a512ae 0xb9c31046d9808e 0x1abc23886068c43))) (q (q (w 0x26660ba87e49297 0xe9430380bf0935 0x441886078d5e 0x3540c08998939f) (w 0x167440c499980d6 0x1be43a54a19871e 0x1bcc21883cb0af6 0x1c444d384690a26)) (q (w 0xe94521845b0e62 0x20cc41e883f0d5e 0x82c0008831139e 0x21042348bb08df3) (w 0x26645ac898d092e 0x16241ec839d00a6 0x1c74214842d0b02 0x268a1ecc0011062))))) (q (q (q (q (w 0x263422d849715a6 0xf641e583ef0976 0x195c00088310e3a 0x126a1ecc77715da) (w 0x108c1f7874b9376 0x140c2da858b0b02 0x441883d90866 0x2aa44cf8777128a)) (q (w 0x1be441c85210a9a 0x20cc105883f106a 0xe2c1ce873087b3 0x268e029842c8df3) (w 0x1602513c3ef0b12 0x10a4290839d16b2 0x441883eb1296 0x126c23888f29297))) (q (q (w 0x441883a50d5e 0x153458b858091e7 0x10cc47988390a42 0x20fc41e85e11296) (w 0x252e000883107d6 0x21044798521174d 0x441883eb1296 0xf661ec820b106a)) (q (w 0x1cc423486f3134d 0x1e9a479c3a50d5e 0x252e254849b16e2 0x28a6513871d1319) (w 0x1c4251ac0c3165d 0x273c1e1820b074a 0x20c41ec8523016a 0x119435749cf8002)))) (q (q (q (w 0x29462f0862c946f 0x19f401186d30731 0x110c22085e30a6a 0x20dc5568af10a9a) (w 0x283441c8001105e 0x26ec28d4a5b92b2 0x10bc1e580550976 0x296c27f49bb8852)) (q (w 0x20e447a87090a2a 0x15343444a71907e 0x1ddc57680011062 0x20f441c8959141a) (w 0x1d2a344c83f1066 0x1b723a5c42907da 0x2bfc22d85c70c1a 0x20c434484b114e2))) (q (q (w 0xc4c50685150002 0x20f441f883912b2 0x1e9c2a6898a8d13 0x10cc27f85030952) (w 0x1c2428a80010d12 0x25641898a0d11ea 0x1a2641e883f1072 0x16442db823f0ae9)) (q (w 0x14d4366820903b2 0x11042f185e50c32 0x20dc578854d0886 0x1cdc28a87ff105e) (w 0x256450688f50eae 0x1b7641c8a890e56 0x1b4a344c6891075 0x273c344498b8cfa)))))) (q (q (q (q (q (w 0x82e105883507b2 0xf66134826f0ca1 0x15562aa81eb0a69 0x5ca344c2c30c29) (w 0x2d4a4e7c7e50226 0x2bec53e85bf0662 0x29d61e5842c94e3 0x11cc5298a778de6)) (q (w 0x26ec1ce814308b6 0x50e1ce81429377 0x26ec419874b08de 0x2104105877715da) (w 0x10cc28080011062 0x23ec27f84450f0a 0x1d6c25d474b906a 0x1d4c1c2475b94ce))) (q (q (w 0x83c12286510e4e 0xe1615685b50b72 0xe14393c4330c0d 0x16f43ff88370a5a) (w 0x18a4317870f133e 0xe162c6870b12c6 0x2a5636687510be1 0x20cc3798a750eb5)) (q (w 0x177c2ea846f08e6 0x1d94576872b0c52 0x147c47a87771512 0x163400088310c0e) (w 0x10cc22287851076 0x21043a588fb09fe 0x2dea3a5c20b106a 0x2ac198838f07c2)))) (q (q (q (w 0x251a198c51d0b7e 0x23ec280861f0442 0x1dac25d45bf8bee 0x24642178ae51332) (w 0xe9438489510e2a 0x1f942078b4c8eb7 0x1bcc045893908b2 0x12f41e584311332)) (q (w 0x1c5448c875b0976 0x29f41d2870912a2 0x1166357845b08e6 0x11242268ab7071d) (w 0x1d6e0d686070f0a 0x27a22cc83508b2 0x11cc31986f304b6 0x175424c872f078e))) (q (q (w 0x187c30d8221145a 0x111430387850a3e 0x140427f81850866 0x17dc000883111f6) (w 0x82c41f874b0b7e 0xd845ae4499906a 0xf7c535890c8b7f 0x1c9c27f472f8bee)) (q (w 0x20d4000883111f6 0x1dae237890a8e97 0x1c4423983c31451 0xe9428e8afb11d6) (w 0x1d5c4e58618928f 0x23ec280882111ea 0x2ab24ccc8390a9a 0x26624d8caf11362))))) (q (q (q (q (w 0x126641a84990e96 0x20fc1c28a711075 0x20c4420870912a2 0x1d6c28143858002) (w 0xe143a5c6070866 0x2a521c2c0011062 0x10b23adc2ad0906 0x1bcc4c6899987de)) (q (w 0x28562398a149453 0x111438e8a290f09 0x1752538c43314d7 0x18a253ec4670bf2) (w 0x124a3adc62f0eb6 0x24544dd41438286 0x119c538850315c2 0x1ddc576814308e6))) (q (q (w 0x4418876b1066 0x23ec420820b106a 0x1544122867a8ed7 0x17c42da85b90e9e) (w 0x1d6c24182ad0882 0x1cdc3b28a7b0c52 0x20ec2c688f50ee2 0x21041c288390ed6)) (q (w 0x20d43ff882f106e 0xe1624c820b0b7a 0x1764497829706d1 0x116c3798083010e) (w 0x2bb422284bb0f0a 0x20c447a877704a2 0xfac1f788330002 0xf0c214842f0796)))) (q (q (q (w 0x20c41988a2d077e 0x152c11088350002 0x82c1c285f70c36 0x11643a54551907e) (w 0xe1441a80011062 0x11662a8883b0416 0xf2c39784bb1065 0x11143c286f30856)) (q (w 0x23d43bb825115da 0x116c2fb80011062 0xf0c2ea85d7018a 0x1164516851f077e) (w 0x186c110854b0aa2 0x20d441f83850bee 0x2ebc3f242518416 0x181c24d843301da))) (q (q (w 0x20c425487a7074a 0xffc36c43858002 0x2bb42da84bd0976 0xffe47a87770e6e) (w 0xffa22cc3e111bd 0x11bc239883314e2 0x20dc2b5814308b6 0x15340008831105e)) (q (w 0x15465a48b5c87ff 0x1b6629a80230731 0x116c25d856d155a 0x163c33e86d30aa2) (w 0x20bc41b85030b6a 0x1cdc38488390a9a 0x28343bb8aed11ea 0x1da2a8c00112b2))))))) (q (q (q (q (q (q (w 0xf429b817503da 0x2dc41c887e51056 0x124c5a480d501e2 0x29dc25d456d892e) (w 0x19842b6845b08e6 0x111422087850d9e 0x20dc2a8843309fa 0xffc41d854d105e)) (q (w 0x195c252849f1072 0x2564506877715da 0x441884a90f4e 0x9445948833070a) (w 0x82e10588350932 0x125a128c3e10851 0x2684217438588e6 0x28ba1ffc3a512ae))) (q (q (w 0xacc14d4499873a 0x15461e5843089fb 0x1d42146c6950519 0x29ec0a0456d8d9a) (w 0x28fc395899f0aea 0x20dc28a8a891552 0x20ec2c68001105e 0x19861dc85328283)) (q (w 0x23dc29085a115a1 0x4ec1d38431004e 0x4ee1f584cb1702 0xf0c0158bb3071d) (w 0x2cac303849b0a92 0x50441c83a5016a 0x138426e813b0a46 0x135441984e50f8e)))) (q (q (q (w 0x20c441a820b1082 0x15e209dc83d0002 0x2ca409d41418452 0x82c42084d51066) (w 0x11d4550413b906a 0xfbc47984308b43 0x18e234ac607074a 0x12242bd81711516)) (q (w 0x2b14398871101aa 0x240c21886f90936 0x20cc1d287151232 0x1cbe00088310276) (w 0x10944d384771595 0x1a544c6872f0de6 0x1a5600088310c0e 0x10c41f78ba31319))) (q (q (w 0xe9434a87e50116 0x2cc234ac0011062 0x1aba2fac9210bea 0x1cbe1d2849b017e) (w 0x1a5600088310d2a 0x20c434a87270a09 0xffa34ac8350002 0x14142198957160e)) (q (w 0x23d410b87090c82 0x1a5429185490a82 0x20d441984d70f8e 0x20c41d2820b0276) (w 0x84c2a343ff8002 0x1a5622d86ae8427 0x1c9e51486f30e91 0x2a2c06481bb02c1))))) (q (q (q (q (w 0x1f942fa81730f4e 0x123a2fac06b010e 0x2cdc41f8af10bbe 0xe741c784690196) (w 0x17d4216842f07c2 0x135c3e3813b0e4e 0x195c00088310416 0x1e1428284330eee)) (q (w 0x20d447a87091472 0x14d401185328197 0x12cc2b987330b5a 0x189428a86dd11da) (w 0x1cac3bb8aed1072 0x25645068a890e8e 0x20dc22186cd0ea2 0x20d426984d1105e))) (q (q (w 0x296c41f44698416 0xe3c1918b370b8a 0xf841ce80410982 0x10b4217864f0796) (w 0x5cc3b7806b0032 0x4b4089882d0fca 0x1c9c06580a90266 0x1e1436784691076)) (q (w 0x141451c84330886 0x1c2432b8aed0d56 0x20dc47a87771512 0x134c09d87ff105e) (w 0x82c26b87c709a2 0xffc0008831106a 0x252a065c833107a 0x2cdc218883f07de)))) (q (q (q (w 0xe94303873111e6 0x12941ee4133906a 0xf843a043ff89f2 0x2cdc37c838f1222) (w 0x23d439b83ff107e 0x15ac09988390a42 0x1344312882f106e 0x20c410588351066)) (q (w 0xb7430f41338002 0x1c4410b802b03fe 0x1504398849b0912 0xe943578a430a92) (w 0x1ccc0b6861c85bb 0x116c25984b5092e 0xeec30d85df0b8e 0x14cc29c883f0a96))) (q (q (w 0x4ec1058835155a 0x1ddc57686570a2a 0x283454487470e56 0x23b20b6c83912b2) (w 0x8c29a854d149e 0x1b3434c87510732 0x5b41c883b312ca 0x4ec312882f106e)) (q (w 0x20d410584d109a6 0x2a243a385150002 0xb7441c8959141a 0x32c099883b0a46) (w 0x20f409d80011062 0x1d5c30940cb9066 0x5b638685048267 0x1bcc04389cf0be9)))))) (q (q (q (q (q (w 0xcd41bb42dd80d6 0x157c185862288d3 0x263401388f6896b 0x11c4265843100a2) (w 0x20c41d2890b07d6 0x14421845f58002 0xac1ef895b131a 0x2cac397849b071e)) (q (w 0x2d42a486070786 0x32c1d285f50a46 0x1f922fac0011062 0x44c0fe8173027a) (w 0xfac5d341fd80d6 0x4ec06580011062 0x2c9a30ec5f50a42 0x2c9a36eca351422))) (q (q (w 0x103c1c746f392f2 0x177c1de86310e1b 0x116c26185c70862 0x7f436e8b2b0de6) (w 0x4ec28a872b13da 0x1ddc32b8a890e8e 0x17d441c861d1076 0x441880cb107a)) (q (w 0x7f619889468197 0x10cc0a1847314d5 0x17dc4d8883e8287 0x10b42178a470722) (w 0x20c451c878505ba 0x1f1c09d80cb0002 0x1414219820b09ae 0x50c2824331906a)))) (q (q (q (w 0x441888f50e12 0x18da0a1c0cb106a 0x15cc2c585b108d2 0x19fc21681e70796) (w 0x110c3c2896505ba 0x1cac2828a390866 0x2a2432b89450d6e 0x20bc41b877711ea)) (q (w 0x32c2de80011062 0x1f1c26884d30276 0x20ec41a820b09ae 0x79e41981430a5a) (w 0xe741d3893b071d 0x10bc21680ab08e6 0xcc451c878505ba 0x4ec06584d70f8e))) (q (q (w 0x10cc00088310416 0x195c4a288350a0a 0x50c0f3851f0eee 0x7842d441439066) (w 0xb8c2e781ff0c62 0x241e18a55016a 0x119c20483f7071e 0x1ac0c0896083cf)) (q (w 0x126c06a81e70862 0x7f41d286070d5e 0x4418813b0196 0x17dc110854483cf) (w 0x234436c853283fb 0x12941ff85190e6e 0xbe432842dd8a9a 0x19042ef82050c2a))))) (q (q (q (q (w 0x162c2c886370c62 0x23d447287370b6a 0x1ffc2a682dd12b2 0x32c2de86250002) (w 0x13e426b87c70276 0x1a6433f88390d9e 0x20dc41784a512ca 0x82c41a84d309a2)) (q (w 0x4ec0fe883f03ce 0x20d410588330196 0x16cc1bc41438286 0x239435b85050c32) (w 0x1ddc4ac88f5128a 0x50c59480ca83cf 0x1f941d28b6a8197 0x32c0d587a70332))) (q (q (w 0x50e0008831106a 0x28c04f821b0c81 0x284402f816303fb 0x10340fe86368437) (w 0x263439f838f0816 0x10bc10d839d074e 0x6ac3d38767085a 0x82c26b87c7030a)) (q (w 0x20c441a80cb0276 0x272c4ec41fd8002 0x208441c8239107e 0x256447280cb09f6) (w 0x7f4224844d071e 0x82c09d88350286 0x2b8400088311066 0x263209dc8350196)))) (q (q (q (w 0x132c072814387da 0x66409881830042 0x16fc410818506d2 0x441881ab0f4e) (w 0x1d9c41a80cb0276 0x441888350196 0x20d406581a50f8e 0x32e07381088043)) (q (w 0x23c209dc5bd0df1 0x840008831060a 0x8634982908003 0x18ca0fec6030c3d) (w 0x1964190420b8bfe 0xb7608e84bc8437 0x1852182c51d0e21 0x2fc0e743318ce6))) (q (q (w 0xe9c24d43ff8056 0x1f24272885688d3 0x101424282a88a8b 0x54c0a8820d048e) (w 0x4b6096880482a3 0x133a0a9c58d10a1 0x4f4238849d084e 0xaa617e8854848f)) (q (w 0x10c2202c51d0b11 0x109e50f83a70986 0x12162ab855913c1 0x282a096c12f0259) (w 0x48c327449d8caa 0xd1c1ba45bf823e 0xaac31645f585f2 0x1932303c34706ea)))))))) (q (q (q (q (q (q (q (w 0x238230ec121024a 0x44402464187c2 0x1f9a36cc00d0026 0x23421846dd86ce) (w 0x1c9e15986348de7 0x1cce26580c30989 0xa3a3a0c40907ed 0x113c286428f8ada)) (q (w 0x58c05b81668a1b 0x95412b86368adb 0x2dec28e8aa28e93 0xe7e1cf838e8e97) (w 0x1d823a8c471142d 0x24e4386476181aa 0x276a3b3ca410b02 0x994131476b88d2))) (q (q (w 0xe3c23284c48ee3 0x11944ed8a23124e 0x11242268927071e 0x1f4216444993b6) (w 0x10aa3c2c44913b6 0x249a3ffc3a70106 0x249c2388a17099e 0x20843c288149043)) (q (w 0x1e1622489db0ffe 0x1ffe1d38083085d 0x11243ff87511029 0x276c493878507da) (w 0x1ffc40a84710992 0x276c3c283ed0892 0x3ec40a4449924e 0x1d1c4f6478581ea)))) (q (q (q (w 0x1d4426448218e56 0x133a416c4710ea3 0x249c40a84970176 0x25e44ed8493074e) (w 0x2052267c92713b6 0x249c26783ed0ea2 0x133e4ed8493074e 0x16d22b3c5670575)) (q (w 0x26f42a685c71352 0x2344f747518ff6 0x20e6348838e906f 0x159a3b5c0270ed5) (w 0x11bc23288390712 0xf7c2144839924e 0x10a241dc92713b6 0x1cdc3948a670796))) (q (q (w 0x1dfc22289db0b6a 0x21062c687f10892 0x9421483ed1029 0xe3c24d884113d6) (w 0x14b44ed88391076 0x11143a8846508e2 0x16343f884490efe 0x1fe44cb89f50ffa)) (q (w 0x133c22d892708de 0x20e41ce85669073 0x265c222858d0ea2 0x116c23784650ff2) (w 0x249c4ed89f5099e 0x14b4224877f0fe2 0x103c51347518ffa 0xe9c1ce8815071e))))) (q (q (q (q (w 0x20e64ee89db0b02 0x94c41c89a51481 0x119429085810b12 0x249c4ed847108de) (w 0x242c4ed483b93ba 0x14b43a8883b124e 0x9c02988148ea3 0x162441c87670862)) (q (w 0x11c423784650a42 0x249c4ed89dd098a 0x1dac41b88148ecf 0x11c44ed876b8862) (w 0x26b41674837924e 0x188c2ef82e70b8e 0x804131483b8c36 0x21061ac81e104aa))) (q (q (w 0x206431b83630c06 0x27bc508840f0c62 0x15c02881450272 0xe7440a838f0996) (w 0x14b44ed8837074e 0x119423784710ea2 0xbbc4734837924e 0x1e144f388210d72)) (q (w 0x27d4048842f1272 0x1d9c23789970ff2 0x6a4261852d0ea2 0xfb440a891f13ca) (w 0x11941c7839d08e2 0x249c4ed883707be 0x27bc3f884490efe 0x1abc3fa4449899e)))) (q (q (q (w 0x1daa35cc9db0892 0x276c22487f5074a 0x1d4649386b908e2 0x148c1c783ff0b29) (w 0x1d444ee83df07da 0x1ae423784650936 0x11243fa83a5124e 0xffc24d444993b6)) (q (w 0xf7c26246b98926 0x1d9e1af89ee8ea3 0x1dae40a80510995 0x208624d8431004e) (w 0x276c49384cf08e2 0x152c15d88d4906f 0x1194312858d1226 0x13bc49384cf08de))) (q (q (w 0x279a46fc98f0892 0xc7c14389ef06c6 0xcd42e3874d0cb2 0x116c31886370bbe) (w 0x249c267846f113a 0x237c450844909de 0x132c089814510be 0x205441c89f5132e)) (q (w 0xe941d3898f0a42 0x10cc20788370722 0xe3c237847113b6 0x13bc49384cf08ca) (w 0x1dac21648378892 0x11c44ed88370e3a 0x20823b5c927099e 0x11c44ed876b073a)))))) (q (q (q (q (q (w 0x227a3b5c927099e 0xb3417382f50c46 0xa1c2e6874d0d4a 0x227422d876710be) (w 0x11c440a891f13ca 0x126c3c289e701aa 0x29544c789970786 0xf7c1c7839d0d72)) (q (w 0x13bc4ed83ed08ca 0x249c267846f0892 0x2282224c76b13ba 0x112438e476794ce) (w 0x276c3b583ed102a 0x112649384cf08e2 0x74a267c2ef12b9 0xad414d476b817a))) (q (q (w 0x20562ee85d50f0b 0x10ba410c473122d 0x164c31547418e82 0x20de23785dc8b27) (w 0x11bc2ea82b50bb9 0x20e414d85dc9073 0x12745da483988de 0xfd4263449d84e2)) (q (w 0x23861b3844891bf 0x15042a4821703fd 0x23ce1d2849a91db 0x42a47dc8e11065) (w 0x13ac41a49038192 0x271a47dc8e111f6 0x238441a4911827e 0x249e1e18622922f)))) (q (q (q (w 0xb5e2c482d70b01 0x245c27688e11061 0x24ee07987a4925f 0x11224a3c3a50a91) (w 0x604224408b8116 0x91c045892e8303 0x604224892f11f6 0x42c23280d28117)) (q (w 0xb9c17787a51692 0x6040d289b48303 0x7540ef88390db6 0x60640288090dde) (w 0x23840c084271061 0xd841b2891709da 0x60c09f81310226 0x606224808b11f6))) (q (q (w 0x132a123c3910a71 0x3dc4c683ed027e 0x14e61d0838e884f 0x11240c084271061) (w 0x245c27688fb11c2 0x4f407981828303 0x23ec224808b0302 0x4f61d288ec8117)) (q (w 0x172a0c0c5150b8d 0x5ec22444278d5a 0x5f422447a58116 0x262c1cc408b8116) (w 0x1d1c2e5437b86f6 0x23ee14382ca8893 0x125c26584710285 0x20d427584691066))))) (q (q (q (q (w 0x22e3d288e10116 0xb9c17a86231161 0x1e961df849a8287 0x1262045c08b125d) (w 0x29d224cc3891272 0xcfc18e48358866 0x14542e4433f84fa 0x167c1a8863291c3)) (q (w 0x88438f82b10ef2 0x175c2ea80c50c3e 0x102c2c446338bee 0x29f41c749178b06) (w 0x1c7c1188917125f 0x88430f82b10ef2 0x252e2eb85d5018a 0x414287808b0001))) (q (q (w 0xf0c1af87a5061a 0x187c158871f1296 0x1754062861b0442 0x10f420e42b18bae) (w 0xcf44fd863c8e3f 0x8ac326868e9297 0x44006880892bb 0x4435a49618026)) (q (w 0x15224c5c013001a 0x14742a1498d8a3a 0x8bc2cf8582931f 0x135426b87de932f) (w 0x224c25487b09343 0x217c26b87ca934b 0x26c61e8841a9353 0x2c0a4ddc515109d)))) (q (q (q (w 0x16343fb49c78bbe 0x1144229838e9397 0xa9c20087e288a3 0x18a42da8245041a) (w 0x132a229c5b70c56 0x273e1f887e38272 0x20e03e80830d69 0x16da4ecc43d0a05)) (q (w 0xe408449db8a9a 0x279634c864893bb 0x13142648059028d 0x27ae18985cc93cf) (w 0x18d24f6c6010441 0x180c30f8603056e 0x27d61e887ee93df 0xeb24fdc3d1097d))) (q (q (w 0x282e23b87310016 0x18d250fc58d1555 0xb4c30f4a2786aa 0xb4e2bd82b10bae) (w 0x28a628e8ae30561 0x1fba51ac3630fc9 0x3c16b4a3989aa 0x262c0fa81f30536)) (q (w 0x17542ee85fb1566 0x157c2a141f58a3a 0x1f0419a8164947f 0x293e0628754948f) (w 0x293c52dc3ab0d69 0x11cc35a4a4f80b6 0x293c2ee8a6b8756 0x1ad2527c51d00b6))))))) (q (q (q (q (q (q (w 0x296a23ac47507e2 0x25b41f8846b0eaa 0x293c48b83a1071e 0x136c52347558a3a) (w 0x23d43b286290c56 0x17543fe85df091a 0x13c02c84670156 0x1d543f783f309e2)) (q (w 0x245c2c583a1071e 0x1fb428e8a4f0b06 0x2ac3a54629874a 0x1f923aac51d071a) (w 0x14743148589046e 0x1d545d88ad8948f 0x18a45bd851d14d6 0x7d2314c3a1148e))) (q (q (w 0x262c2af8543005e 0x18a428e8b7b04a6 0x7cc559823a83eb 0x262c2af8543005e) (w 0x1ba2017c6290a3a 0x59446387c11646 0x141c06080b90fe2 0x9ec3f683910d6a)) (q (w 0x2c51a829a8173 0x93c11887e90172 0x102420687ef005e 0x245c0fa83cb07ca) (w 0x17ec2fc83a5071e 0xe8428e85dd0c52 0x1752005c7fd14d6 0x2e28e800b14d6)))) (q (q (q (w 0x262c2cf893f12d5 0x18cc2eb829315ce 0x1622017c51d0bee 0x2c119858305a6) (w 0x2e628e8629005e 0x15742ca82d50c45 0x245c05c85f9071e 0xa4c573898b0466)) (q (w 0x1474314802f0016 0x15741af8b208173 0xa6c5598917071e 0x2428e85f90bf6) (w 0x18a4017800b001e 0x147405c82b10172 0x245c29c40b98c52 0x147405c896d0183))) (q (q (w 0x8c6283808a83eb 0x7d41198add1315 0x2c05c85d70bf6 0x2e28e8629005e) (w 0x17fc2b483890e95 0x262c14985d70bf6 0x16c11b823311da 0x14742a482170012)) (q (w 0x152435c800b11d6 0x177205cc00b0a3a 0x1d4c11641f588e6 0x10fc050877e8467) (w 0x1cdc2db85b504ca 0x1fbc3f684f111ea 0x11d44ea83ef009e 0x17543f281fb0d6a))))) (q (q (q (q (w 0x262c1e183c70bfe 0x152c017859f0ad2 0x2c4758549042e 0x2e42c1858b0b12) (w 0xd7c14d402f8a3a 0x175c3f281e503f2 0x85c2b4838b0c12 0x79400588eb0a92)) (q (w 0x160c01789170b56 0x24ba017c51d0172 0x2c475802f0aba 0xbe28e80b9122e) (w 0x2861c585f90609 0x2b640fcc55d071d 0x17544c5859f0142 0x152410b80c5052a))) (q (q (w 0x245c2c1800b11d6 0xbe017851d0172 0x2864c5859f0c11 0x2840f285ff0b55) (w 0x175c4b6838f0aba 0x2e42c18917005e 0x2c4758549042e 0x1640a6400b8a3a)) (q (w 0x286171849a805f 0x10b205cc3eb0859 0x1fea149c44f0112 0x241c55442d38c46) (w 0xf0c2b442d58a2a 0xf1e25487a0860b 0xad42e980c50539 0x124c1df8a7e818b)))) (q (q (q (w 0x2f416f8784853b 0x25b423384970baa 0x11d600587f8877f 0x1fa22e9c1871049) (w 0x1fc22ffc35d06ca 0x1826494877f035a 0x211a314c59d0c6d 0x8942c24633887a)) (q (w 0x1d5608c87c88e97 0x1e16204840f0b09 0x212a412c0cd0221 0x5fc0ae49078a16) (w 0x3344128109056e 0x394074880482ff 0x20e043808281cb 0x2baa072c0eb01c9))) (q (q (w 0x4c3bc40eb89e6 0x24a62788a688ef3 0x2482354c4f50d51 0x13bc3bb492189e6) (w 0x24fe1bf89fc925f 0x25724eac52b1529 0x6bc0bf495d8392 0x6be29489e082ff)) (q (w 0x1c7a242c5270909 0x13b44ec471f89da 0x278619d88d693b3 0x197e323865f00ed) (w 0x14d24fec4510a11 0xfac2654a358a2a 0x16c129823c948f 0x10241f9423d8afa)))))) (q (q (q (q (q (w 0x293e1d6849a8afb 0x150e2a185950ad1 0x1656459854d117d 0x156a52dc68503dd) (w 0x10fc43d43cd879a 0x23435a4a698f22 0x245c2d54a6b8122 0x153445d4a718b06)) (q (w 0x4c3834a75915e 0x15e253bc00d0022 0x119452c4a7d87a2 0x4400981d49517) (w 0x4c0e74a95801a 0x1e6421f8882839f 0x2a8612086e4952f 0x1852359c67b0d65))) (q (q (w 0x11bc5624aa38a9a 0x45c08a864e9557 0x36606c864e822b 0x187a08bc3d90d9d) (w 0x95c2c14aad8c02 0x19dc52d4ab394e2 0x29465488a509573 0x271e25e89c70c59)) (q (w 0x1ddc47a8aed0eca 0x1fe400587f69523 0x2b2e14382cc8017 0x24ea566c3670f4d) (w 0x295c31a493b81ee 0x116c213832294af 0x109e26584c50226 0x2b4e009800d03a1)))) (q (q (q (w 0x4c008800d1019 0x2b7e08c87d095b3 0x2e5a570c1731242 0xf444444ae38a96) (w 0x49c56f4ae590f6 0x4c006894e95bf 0x49c3e04ae78022 0x13cc3f64aeb823a)) (q (w 0x46c3e54af189e2 0x63c0c9879095eb 0x4c00686d4831f 0x11bc2644afb8022) (w 0x2bfe3b5849695fb 0x2c06177819106e9 0x2c0e07380ef03a1 0x24184830101f9))) (q (q (w 0x86413b4301801e 0xa6e007829a84ef 0x28a557c2f1155d 0x1b3212dc25b04ae) (w 0xd1c5674b0789ba 0x2c261ec8752959f 0x2c5e27084dd0d9d 0x2c261558b090be1)) (q (w 0x2a0a58fc3f10b11 0x13845834a83894a 0x2c8600f81f0960f 0x10ba591c0890171) (w 0x1a0c0f84b2580d6 0x101c2cd4b278c92 0x2ca639685748b37 0x1cca595c4d50a05))))) (q (q (q (q (w 0x12940d74b2d87d6 0xfb41ff4b2f893e 0x2b1e1f58ac69663 0x18fa231c47b08c5) (w 0x7cc51f4b338246 0x16345948aa8947f 0x86e10d863c966b 0x2cde27781991039)) (q (w 0x271a59dc3e10b09 0x2caa4e3c96312de 0x37c31f4b2b888a 0x2cfe1128262967b) (w 0x13bc09384d50d3d 0x2d1e22081169683 0xb725a4c06b167d 0x11fc2f942dd89ae))) (q (q (w 0x2d463418648969b 0x18d257cc5df15f1 0x19d43544b538bee 0x2d5626b8ba08ceb) (w 0x1924599c11f1665 0x2cf606e8b3c96b3 0x145a5aec5190a69 0x11825afc6490cfe)) (q (w 0x2d342e64b618da2 0x1d4c28b8b4d8b92 0x2d8e32486510cfe 0x76428b85e50b91) (w 0xee42ad4b698e32 0x91412585b90b6e 0x1944241823296e3 0x135409389c68467)))) (q (q (q (w 0x162402b84ca938f 0x49c4af89c69703 0x93412b858492bf 0x1864241822c938f) (w 0x1d8c4ed422d8c2a 0x70428546198a9a 0x2e0e17887c88ec7 0x224a34bc6970521)) (q (w 0x4aa5c4c8bf09aa 0x1a5a095c6470cce 0xde2323c1cb0162 0x1a5e176866784da) (w 0xa8c1a6c6b30699 0x18b626a862c8d67 0x4aa5cbc2e90c91 0x188a5d1c07300ea))) (q (q (w 0x1e322b0c38f0ac2 0xea25d2c445087a 0xaa43d443a989aa 0x4456942a99392) (w 0x180c184861e9393 0x2cee2ce8b3a95a7 0x2e9e3cd82f10f0d 0x34a5d5c3f10b09)) (q (w 0x1dd205bc0b7091a 0x13543c740d387a2 0x28e43fe448d8f3a 0x28e644587028eeb) (w 0x137e27184df0d9d 0x2aea271c6a705fd 0xbc440e4bad84f6 0x12fa5d7c7fb0fce))))))))) (q (q (q (q (q (q (q (q (w 0x2a245d0896f07f6 0x1940b14bb189a6 0x2ee65678b169767 0x57a5ddc1271085) (w 0xd5c5d94bbd80ce 0x10542b6802e9767 0x3341aa81608adb 0x4e409a880c977f)) (q (w 0xc0e18183d29783 0x2752071c66301c5 0x17c04f43d38772 0x15b62b681628cc7) (w 0x1df25e1c2871575 0x187a5e2c1a5035a 0x2202184c3090bf6 0x2e0c3ee4bc78b1a))) (q (q (w 0x211c17888849707 0x1b641788a769793 0xd5c1aa896094ef 0x27860d289e09797) (w 0x2f3645c84d5111d 0x161e1c885871501 0x13322b0c2390ac1 0x135c49444cd88b6)) (q (w 0x4941eb84c09253 0x93612689c887af 0x24a643289290f95 0x2f3e4318aa310d1) (w 0x26604d80990829 0x2f4643589210ff9 0x1e825e9c18d14d9 0x21a25eac1990356)))) (q (q (q (w 0x1e825ebc7ab0952 0x1dea0d4c1970352 0x64e0d4877f0326 0x25a20d4c3eb05ad) (w 0x121c14742d78ef2 0x1de621e88fc851f 0x22525e8cbd11129 0x5925ecc86b024e)) (q (w 0xfbc3e2406380c6 0x290c59889568f8b 0x2d438883050d5e 0x1cc2598c543074a) (w 0x2f6e1d286af0912 0x73e008800d039d 0x2eda5eec54d1211 0x18d431b86050b46))) (q (q (w 0x1104221828e8c0b 0x23f45268ac10eae 0x2172147c54d11ea 0x2f7e3e58bb78236) (w 0x2f86536876f0fa1 0x16225f1c58d1525 0x103c12d4be583a2 0x2da12dc5a70b4a)) (q (w 0x24c53540b7857e 0xafe076893a8127 0x26c22d2c3531795 0x13ac16e45a789e2) (w 0x24ee2778bd285bb 0x2a0a1ebc4f307ad 0x13ac59544ed89da 0xf3629383cc9363))))) (q (q (q (q (w 0x2a82372c1c90dc9 0x14a42cd4a6b8392 0x2a0e0dd850a8b37 0x1a7a51cc86d1471) (w 0x75c5b844ef89de 0x1a7e0e589b683af 0x257a33ac4f50ce9 0x13c44fd495f89d6)) (q (w 0x27ee2fe8a72936f 0x27221d4c4eb0751 0x163444d425384a6 0x2424525859489d7) (w 0xa36003828c9543 0x29d64848aa114e9 0xdea2f5c5eb0d9d 0x2c6a550c5350046))) (q (q (w 0x6bc2294b1b8722 0x23cc10b8b3088a7 0xc7a10bc0b5128e 0x2cc61a18b2b8232) (w 0x1fba542ca85071d 0x29c25b8caeb15be 0x3d44b34a7183a2 0x2f2e0d587aa81eb)) (q (w 0xf625e9c3630001 0x21c40d74be78bea 0x1f44cc4be99036 0x5841aa80129333) (w 0x4e06480371766 0x57258fc237163d 0x6643e0415d8376 0x6643f64beb834a)))) (q (q (q (w 0x2fbe49c83ac97db 0x1ad25f8c1990fe9 0xe404f4bf38332 0x11ec150811697eb) (w 0x29345d88abb0886 0x4745aa82dd06ea 0x1adc19d84d713c2 0x45e3bb8aed11ea)) (q (w 0xb7623b838b149d 0x27860e581cd0b99 0x125a4d1c05b1345 0xbec33342dd85ba) (w 0x7d614b81f48ccf 0x1c9a14bc39116d5 0xadc1ac42b5856a 0x6b40d5877a8e4f))) (q (q (w 0x1bbe0d286ee949f 0xe3c2b38ad50c6d 0x13d443c4b558116 0xd94578caf10fde) (w 0x3ee07d846896d7 0x2fde3fa84f510fd 0x3ec5fcc36312ed 0x13d43d740fb86ca)) (q (w 0x13cc3fa4bfb8f42 0x13cc3fe4bfd911a 0xb7c2ee4bff912a 0xb7e237849708de) (w 0x300635a84f51019 0x300e3fe84f5110d 0x754602c3f10989 0x11bc16f851f142a)))))) (q (q (q (q (q (w 0x13cc40842df81f6 0x13cc3f24c078d6a 0x13cc3d047e59066 0xbf45a24c098f62) (w 0xd8c3f24c0b8a9a 0x3e616f80f9181b 0x1f92607c4f310b9 0xe3c1f1842d011a)) (q (w 0x3ec50a8c0708ce 0x125c16f80f9140a 0x2dcc0a54a0581f2 0x22c07c8a05142b) (w 0x3e616f8b6b06ca 0x131216fc23911e1 0x52c2328a059446 0x3ec600808b0a0e))) (q (q (w 0x13cc3fb40f581ea 0x3d46064a23911e 0x1440a5842c81eb 0xfb44bc84cb08ca) (w 0x9643024b6b8116 0x119440c85a903ca 0x141c5ca81e594b2 0xd5c03145a98116)) (q (w 0x70c06880110272 0x18e007856f1562 0xf9c26581390385 0x114403183c312fa) (w 0x16a411c85070a16 0x3d45b5808b01e2 0x2e640f2406381f2 0x141c5f7849a81a3)))) (q (q (q (w 0x3ec0458b6b00c6 0x2dac07a406381ea 0x7961f384c481f7 0x14542b7c4f51105) (w 0x1cdc3948a671326 0x22022d4c58d0b6a 0x1fe2302c7f709ea 0x116c0c0456f8ade)) (q (w 0xf2c39b84c50e8a 0x15342f085a90b6a 0x16a62b786050b1a 0x159c394c46514fd) (w 0x10cc2d489890d22 0x300c5fb808b0a0e 0x3ec07c80630b53 0x3e42908b8080c7))) (q (q (w 0x18e07a806307e2 0xddc24b83351631 0x1d0c60486c101e2 0x52c46289251816) (w 0x141c0c28433089e 0x2bc41b18bfd0a16 0x3ee03189850116 0x6f43e884f30f81)) (q (w 0x302c1bb8c090696 0x16d43a186c1118a 0x142c219844f030a 0x2bc404583630a0e) (w 0x2ff44c2858d0a9a 0x18c51180fb17fe 0x224427987f881f7 0x8e40a58230924b))))) (q (q (q (q (w 0xb6c31149938116 0x10cc1c889130a96 0x122428384970926 0x264c5ff85670b1a) (w 0x288c28a80fb145a 0x22c57886f917fa 0x3ee07c8063124a 0xfbc2c482370fc9)) (q (w 0x3d40318af101f6 0x115a031c0f90a42 0xd9403140f58d22 0xd7460785fe80c7) (w 0xf9c0a284ca81f3 0x1ae40ea894681f7 0x1540a2c3a50e5e 0x11c44f942db885e))) (q (q (w 0x1fa207dc0fb1802 0x296222bc85b09ea 0x13c441941e583ca 0x13d43bf44f19062) (w 0x301452c45ff8f1a 0x20c6232814a8df3 0x22c1188a370295 0x152c193483380c6)) (q (w 0xb8c46281850a8e 0x126c1b1850b01f2 0x10cc1d2883317fe 0x8c45fc844f00c6) (w 0x20cc5fc40f98116 0x162c19a88da85c7 0xd8c3188635118a 0xb8c2858bdb030a)))) (q (q (q (w 0x2fe4227843300c6 0x3e604580f90462 0x2fe40318ab70295 0xd9407c808b0462) (w 0x1f9c27a884680c7 0x2ec46f40f980c6 0xeac38842e3801e 0x296227ac38901f6)) (q (w 0x10cc24e4711961a 0x119422885ff0c0a 0x20ce0c2808b0e22 0x27e2068c0d10115) (w 0x177c19a85cb0d5a 0x132c31886370226 0x2d9c1c7840915aa 0x27e2356c2870116))) (q (q (w 0x2d5426583350226 0x2b2a46dc3890812 0x24e449380d505ce 0x1a9432c88db071e) (w 0x2fdc28a85cd0e9a 0x20cc60180d10d5a 0x3e42b782870a16 0x119422d85230c0a)) (q (w 0x1ab6118808b0e22 0xe3c1d083c30a81 0xac2a444f589ea 0x3ec419c8f70756) (w 0x18942d484f501ea 0x1c4423284510a46 0x1ab422b808b0462 0x2b5419484ca89eb))))))) (q (q (q (q (q (q (w 0x22c5b3838f0812 0xc2c01a810c8653 0x2dc0e1800d01de 0x28b4265835306a2) (w 0xe2420480fb16aa 0x22c118850b08a2 0x1b044734035869e 0xb9c2ef81810e9a)) (q (w 0xe3c1e189270c36 0x6141948bf7006a 0x13d4601850b01a2 0x18142b786ad08ae) (w 0x11442ff845b0a46 0x22c118871108ca 0x1be405d8c00806b 0x2b1424b876d0992))) (q (q (w 0x2b543a58426816f 0x3e2068c08b0812 0x1d8449c40fb85e2 0x3444e2838f0e9a) (w 0x25da086c5e1050e 0x4340c0c45706be 0x3e42b7898901f6 0xd405b846508b6)) (q (w 0x9c4267410d8462 0x6f406a828717f6 0xcbc0a388f708ae 0x159c2c2805703a2) (w 0x1a442048ad5147a 0x11442ff810d01ea 0x61405b847108ca 0x3e42b7808b0a16)))) (q (q (q (w 0x3d631280350462 0x15342f281cd16bd 0x1734107826b0a4e 0x1d1c2dc85b50b96) (w 0x2b2c350869d133e 0x3ec2c5893901aa 0x10cc4c488191432 0x22c22885ff0ad6)) (q (w 0x3ee2b780f9050e 0x22c56a89df01a1 0x2b2c2ef89d281a3 0x249c06a861b05ce) (w 0x3441c789390786 0x3e42b7828701f6 0x300c05b846508b6 0x60401a823101ea))) (q (q (w 0x23945ce8614806b 0x3463a1873b0d82 0x20c401a8a050461 0xd601a808b0462) (w 0x212207ac2711689 0x3e603187e709e6 0x239429a868911c1 0x1cdc39d88d10e8a)) (q (w 0x2ff42a685150b6a 0x8c421982170b1a 0x3e45788a230a46 0xd449289850bc2) (w 0x436473878881f7 0x60642e84f30fd1 0x51404688c513ad 0xe9424d80f9004e))))) (q (q (q (q (w 0x2c42135c18515e2 0x247c2a38c090a96 0xe9407c8c070d72 0x142a194caf10e5e) (w 0xca41f78a0f04d6 0x1d343a286c10eae 0x1abc289845b0b8e 0x2614492808b042e)) (q (w 0x3e2194c03515e2 0x2b2c086432f85e2 0x8d40458a0701aa 0x162c3f285810b06) (w 0x1b04352899f0b6a 0xcbc30a875f0eba 0x148407c850b030a 0x113c1948bfd0a9a))) (q (q (w 0x2ffc2f080fb0866 0x22c1188985124a 0x1dfa07dc03515e2 0x3f2086c78f09e6) (w 0x126c30f802b020a 0xe945ed872f128e 0x602194caf100c6 0x26fc14387e506be)) (q (w 0x244c2a5862305ce 0x125c24980d50722 0x28b428a85df0912 0x148c2c6832917fa) (w 0x2ffc07c89251446 0x22c0a584330d22 0x1dc446240f995e2 0x9c507857f168a)))) (q (q (q (w 0x4142a5853d01fa 0x126c30f861b05ce 0xe945ed872f0652 0x18e578818500c6) (w 0x122424984231461 0x3e40318521145a 0x142c219844f0296 0x22c07d85070d22)) (q (w 0x2b6a07cc03515e2 0x18543ab88d1119a 0x52c53985df0912 0x145407c8447065e) (w 0x2ff42a689251446 0x8c44c28523042e 0x3ee01a8af10116 0x142c07d83291325))) (q (q (w 0x22c07c8af10a46 0x1bcc54740fb806a 0x9c35e8145133e 0x162c2bd8a0f04d6) (w 0xe945ed849b0c62 0x142c2278433042e 0x22c07c80fb0462 0x60601a898515e2)) (q (w 0x16042c580d10b69 0x142c19781850866 0x6045fe854d0a42 0x3e407d8231130a) (w 0x1d0a068c0350116 0x162c19a85b5161e 0x124c24486310c6a 0x15340688423030a)))))) (q (q (q (q (q (w 0x2614197818117fa 0x8c4285814b0866 0xd4578808b01f2 0x344031899281a3) (w 0x8c4219844f0a16 0xd457880f901f6 0x281438840358116 0x18e01a846f0462)) (q (w 0xd4237890b016d 0xcbc4c2406380c6 0x52c23386af154a 0xd457882310896) (w 0x43205bc0630116 0x2bc40458231089e 0x61407a40d180c6 0x2dc068808b0a16))) (q (q (w 0x2ff455289850a9a 0x112c0a584670d5e 0x18c57882310866 0x13c201ac08b006a) (w 0x16345f4406386ce 0x3460bc84c8816f 0x125a07cc1850a1d 0x29c2068c03501a2)) (q (w 0x18c01a40fb83ba 0x3ee0ea80fa80c7 0x1e1a086c5391181 0x22a0bcc8471736) (w 0x6dc28541818a16 0xca61b3846c84d7 0x142a197c65506e5 0xc9c421434f8366)))) (q (q (q (w 0x103c2c0435190ae 0x132c2328a2086a7 0x6040bd817d01a2 0x18e031808b006a) (w 0x112c22383290069 0xd6118808b00c6 0x22e444389b71129 0x22e54f89b680c7)) (q (w 0x126a068c035175d 0x1df2014c029004e 0x12f20bdc1950316 0xb620bec035024e) (w 0x1e2413880db05de 0x6140de81bf0f56 0x1bec0be4181806a 0x63c3f842318ede))) (q (q (w 0x21ea0c7c1930f66 0x66444d419397da 0xca60cc87ee85b3 0x1f4216cc2d90fed) (w 0x1e7a213c7ef0316 0xd452644478322 0xd45d68a9088af 0xd9c000446d823a)) (q (w 0xd45c744cf806a 0x1ecc0d3879089e3 0xd45e944f3949e 0x2cdc4b18b9089eb) (w 0x15be01a8a89149a 0x226a194c3291111 0x22e01a887b0116 0x1e5a29cc5390935))))) (q (q (q (q (w 0xd0c23645a984e2 0xbcc0f582ce88db 0x158e05e85628b8f 0x19b42ffc6ab12bd) (w 0x186c29d85d48c0b 0x1a260148a448cab 0x21e2223c18b088d 0xf445334691887a)) (q (w 0x1ab61d1891e8d43 0x1fc235ec03511e9 0x1c465f587d30316 0x125c40a80bd0bb9) (w 0xd435181708e5f 0x32e06480ca8d47 0x192239dc43d0fd9 0x2bac18f474585f2))) (q (q (w 0x1d3615483788e97 0x20723aec03511ad 0x6743e0475f806a 0x1f7a223c4470f42) (w 0x116c4e647618316 0x601a80008ee3 0x7ec2a447e586be 0x13ac45041fb8756)) (q (w 0xeac0fb854689d7 0x207601a895883ef 0x1dfa460c035155d 0x1fea466c7c10342) (w 0x1f9a468c89f0332 0x23e246bc84b0332 0x27d43fb48db806a 0x23862fb822091bf)))) (q (q (q (w 0x233216bca9505ad 0x7a4131417b82f6 0xb3c132806b119b 0x2464352837902ea) (w 0x5c2472c0350d82 0xd40ba4171806a 0x141601a850482eb 0x5ca280c0350a01)) (q (w 0xd40bb4173806a 0x12fe01a84be82ef 0x12ea25ec0350979 0xd428144bb806a) (w 0x13fe01a84fe8a07 0x24b2260c0350981 0xd420e48e7806a 0x107e01a841e883b))) (q (q (w 0x108220dc0350835 0xd44ce4421806a 0x23e601a8a6291eb 0x29b2485c0351495) (w 0xd43ac4913806a 0x1b0e01a86c28eb3 0x18f23b4c0350ed1 0xd4544463d806a)) (q (w 0x1dde01a8776923f 0x2e12492c0351551 0xd45464927806a 0x24e601a8abc925b) (w 0x104a4acc0351539 0xd44a14413806a 0x23f601a88fc9287 0x287a4a5c0351295)))))))) (q (q (q (q (q (q (q (w 0xd416a495f806a 0x189e01a862685ab 0x2e820b6c03502d9 0xd45604977806a) (w 0x174e01a85d2930b 0x2b824c4c0351525 0xd45284993806a 0x26fe01a8aba933b)) (q (w 0x1cf24e6c0351669 0xd45d8473d806a 0x86e01a821a93a7 0xa3a4efc0351785) (w 0xd453a428f806a 0x27d601a8bdc93e7 0x2f82503c03517c5 0xd44844a1f806a))) (q (q (w 0x1de601a87789213 0x2a1a0f3c03503cd 0xd408b4a23806a 0x19b44b784bc806b) (w 0x5c43b78af4822f 0x28de03881749463 0xfac29186b9128d 0x98c0004a45874a)) (q (w 0x29161f68a449497 0x107a526c0290289 0x17c0af4a4f9636 0x296655f84c094a3) (w 0x128625084a70d9d 0x1282253c391083d 0x234c54d4a638b7e 0x1f42174a6d9242)))) (q (q (q (w 0xb941ae80c494e3 0x134c28140c58c3e 0x4640b942e5886a 0x2a1e06b864e94eb) (w 0xf32544c36310a5 0xd9c41e4a8d8422 0x2a460cc8a8f8ff2 0x5dc549c9190c79)) (q (w 0x2a76093889082ef 0x17b254fc1850a15 0x18f435e86c10eca 0x1f433145ed867a) (w 0x2aa64b1891e8cc7 0x2a465488a9f1139 0x1942557c70509cd 0x1d042184ab1848a))) (q (q (w 0x1bee37d84c08e83 0x1ba6374891902e5 0x142a55bc1bf0a15 0xa7430d4abb8372) (w 0x107433886a8957b 0x1ba6374841c8ce3 0x131426483cb0226 0x2b8655f85ca9583)) (q (w 0x2bc609386fb1241 0xc82561c6bd1585 0x1e0c3e94af592aa 0x28c442e4b0d90be) (w 0x10242e84a1f943e 0x267c4924b0f8b02 0x2b0c4cf892a9623 0x136c236492b924a))))) (q (q (q (q (w 0x1126224891e88db 0x136e0e481cd0af1 0x186a58cc0c902bd 0x1cb44924b358a76) (w 0x163435e8a9896ab 0x10bc1ef839e9533 0x140a1cfc915085a 0x2b43254b5f888a)) (q (w 0xdd416582cf0546 0x9bc13486c10d4a 0x192a5b5cac30c7a 0x10f4282464b8546) (w 0x2e3e3018634970b 0x18662ef858b0c31 0x1dda5c8c1bd0a15 0xf442604b958dce))) (q (q (w 0x2e6e554862e9733 0x10400c82271371 0x195c4ac81730642 0x26e648f86ab0eee) (w 0x1c7c01f801d0c99 0x1c4338471f918e 0x10ec21b86ce8ce3 0x2e862728976973b)) (q (w 0x2e6a5d6c33b0eb9 0x17844c44b9b867a 0x99c13687449313 0x1082133c37706ea) (w 0x19ac3708a371636 0x62e0c587828e8b 0x21a25aacb550af1 0x109c48d4baf85e2)))) (q (q (q (w 0xcf454c442790ba 0x2ec614389389237 0xdf41c0857310e1 0x7b427a88529787) (w 0xcdc1ec4bd3915e 0xbc44608b3717b7 0xd9c3fc835f10ce 0x229c43984410d9e)) (q (w 0x12944298a91103e 0x22f25eec8bb093e 0x102c45a881912be 0x1b6c39f838f08b2) (w 0x10b421789a3073a 0x132c54e893897c3 0xf402d80570d3e 0x2f8448a873f0db6))) (q (q (w 0x9a43dd8263044a 0x21cc5a2875904ca 0x219c0448a91114e 0xbc41b387f906be) (w 0x2f4c0f488bb0a9a 0xd8c42981eb0a5a 0x2a445ee81e6953b 0x2a7442988bb05e2)) (q (w 0x1d643dd4a9d86c6 0x1ffc234843301de 0xfb42654bd39522 0x288c35188910226) (w 0x192419b8b368d47 0x1b6c01e86a3167a 0x229c43989150e7e 0xd8c4298a91103e)))))) (q (q (q (q (q (w 0xd9c3fc835f10ce 0x261c48289248d47 0x1a8c36dc42f0722 0x22454e87590f76) (w 0xbc45a2826f04d2 0x1534548836310a6 0x113c28346a39176 0x1a8c21986da8eb3)) (q (w 0x1d6444e8089153a 0x1d6444e8bd31176 0xd8c42988bb05e2 0x49c34a84c08d47) (w 0xfac47288910dfe 0x148c1e5857f01aa 0x22bc10b8a0f11e6 0x2a4445d82f10d46))) (q (q (w 0x219c1b188530112 0x1a561b387f906be 0x1abc4b7845b0981 0x22443b781270cda) (w 0x23cc1e58a4501aa 0x219c0448a91141e 0x19b61b387f906be 0x12243b98a051121)) (q (w 0x227411c8a2d117a 0x10cc226844f122a 0x49c52c46a39522 0x246c45e46db8ede) (w 0xf7c45a838f0472 0x177c36d88910172 0x10b41e58a91145a 0x246405cc42f073a)))) (q (q (q (w 0x1a8c48f863d12de 0x219c04486950cda 0x19b61b387f906be 0x2e454746958002) (w 0x247c31e896f1232 0x2e621783a510ce 0x9c441e88c11511 0x1a543cc80b91176)) (q (w 0x121c2f840b99522 0x1d9419e8b9b0c56 0x93c2c146958d7a 0x1bf444e424f8c6e) (w 0x16e4219843d152e 0xcd44c086370b16 0x1af43ae88bd0e6e 0x219c548888309e2))) (q (q (w 0xd8c59e88528d47 0x23d40b9883d0246 0x84405c864900d6 0x162c2dc85b70866) (w 0xcd419c83370c6e 0x1d7445e87371232 0x13c435e863d1586 0x2a4440f88a710e6)) (q (w 0x1a8c43384cf0ff2 0x2a0c38f889c8173 0xbbc17487bb03b2 0x1a8e40f88a710e6) (w 0xc5c3248b3d0d85 0xf2c3518375066e 0x48c08f84cb0fb6 0x229c43981130232))))) (q (q (q (q (w 0x133c3fc8a91103e 0x1ddc37386bd0d6e 0x1b6e19b81d88d47 0x1cc34f864d063e) (w 0x25640b980dd01be 0x1bf631e86591232 0x1bf409386a31121 0x229c439866d1106)) (q (w 0x133c3fc8a91103e 0x20f43cc836310a6 0x2e4137827104d2 0x2a4c49040b990ce) (w 0xce45ac81728cdb 0x246406f82e905da 0x18f447a8ac30eba 0xc7c19b86488d47))) (q (q (w 0x2e5a37ec16f167a 0x1bf44ac86c31666 0x1bf631e86590d3e 0xce4176807300ea) (w 0x1adc1bb83790d46 0xc541ba46a38d7a 0x1bfe103820d0596 0x2e1a38fc3eb1701)) (q (w 0x2ec34047598812 0x129e253849a8d03 0x27723b9c0db1445 0x297c22a47998376) (w 0x1f6e1f588ca8f77 0x1aa23fccbd71709 0x1fc240fc27111b2 0x214e5ea87b30322)))) (q (q (q (w 0x1ff2433c9951131 0x21ce3fb87ed119e 0x187c441c48908ed 0x22763ba87f09123) (w 0x1822453cba514d1 0x148a457c185013a 0x22d64a38a0f07de 0x143211ac2350b05)) (q (w 0xed42da41bf837e 0x102421743b18762 0x44c0af44098862 0x2366044842e9177) (w 0x2a2a4c0c4650991 0x17524cac451089e 0xe344fd45d58bee 0x7964bc81e493bb))) (q (q (w 0x143237cc9790df1 0xe2c552450d8382 0xb8e05f82e292f3 0x1eea33cc1c90cf1) (w 0x1c43a247bb8716 0xd60d280348e8b 0x27ca3ddc38d0f75 0xbc43f349f38c16)) (q (w 0x281648a87fe93f7 0x1c36465870d0859 0x2eda1a0c3410b25 0x16344a1459395be) (w 0x2b9409386709197 0x1f2a338c4171112 0x12c427284cb026e 0x19c633887909287))))))) (q (q (q (q (q (w 0x1952522cbcb10bd 0x116c25e46558bf2 0xcf43028800897b 0x1ec406d88488c0b) (w 0x1ff45ec806294b3 0x524026816680c7 0xbf4434404d829a 0x49c42d41498f56)) (q (w 0x2e62534c7ed10f2 0x1dcc42f4a89824e 0x1fc4444884b0f66 0x8ee14d823a9517) (w 0xa6e4c98bdf02e5 0xa6623982990bb9 0x217a4c9c0510299 0x1fc443d889b0ce2))) (q (q (w 0x2a3e44e89768ce3 0x2a460c281630e21 0xcc2549c2711255 0x1fea198c89f11aa) (w 0x2ebc4214a9793f6 0x1fd455187fa953b 0x2d4c12c890c954b 0x2e061788a9a96b3)) (q (w 0x1dcc3d74b879126 0x1fb443c884710b6 0x2e96138877e972f 0x1d725d7ca8f0fe1) (w 0x13544434bb784e2 0x1f2c1a5886a9797 0x1340b0434b92f6 0x5865e58878809b)))) (q (q (q (w 0x94e2c082530b11 0xc8c19e82871179 0x6843c843238642 0x94a45ecbc50fa6) (w 0xac24bdc51d15ba 0x1772158c5fb15d2 0x13243b580bb03aa 0x11bc56283f1092e)) (q (w 0x6d408445fb921e 0x10e458b4ae98062 0x1922280c5010a0a 0x83431786070492) (w 0x19e2317c37706ea 0xc740228bc5847e 0xcec3a54bcb863e 0xedc0a8474b8f82))) (q (q (w 0x2f4e049800082a3 0x126c24b853f0189 0x28b2062c0f1060e 0x1f943f44bdd8bbe) (w 0x21444eb88b697bf 0x43c15c810893af 0x46c57587ca8573 0x5c208dcadf10ba)) (q (w 0xcec3e74117822e 0x2f8602a841495d7 0x1e1a40fc195103d 0x2eec4244be3832a) (w 0x1f744c287d69777 0xcbe19785b897d3 0x255a5f5c43f1569 0x14ca16dc71d05b6))))) (q (q (q (q (w 0x1de444f49579542 0xbf43cf4aa1910a 0xfec201857297db 0x844104853487f7) (w 0x93e2cf824e97df 0x240447082b705ad 0x2bfc4b648e196a6 0x6943d94aff88ce)) (q (w 0x6743e94bf78f3e 0x218a5fbcbf70356 0x21425fcc8650a2a 0x2d6447049bb9376) (w 0x2d665f187e691c3 0x60a5f1c3ef0de5 0x1302074c07f01d2 0x2c442dd4bfb824e))) (q (q (w 0x226c433876697fb 0x2ffe1328ac28ecf 0x1c424e1c0271385 0x268c02e4c01953e) (w 0x1f450883e300c2 0x25dc2d88b9a80bb 0x78c50e406189e2 0x115c30783a883c7)) (q (w 0xd2c3af4a118ebe 0xbec3088452943b 0x16b44c4445385f2 0x13fe35e870909fe) (w 0x1f542d68acf0c55 0x2ac22d6c2110f86 0x2ac631585b9054e 0x166424282a116d1)))) (q (q (w 0x2c1c2d68ab10b1a 0x184c1088557162e 0x1f343e187d5130a 0x1d5c39b84dd0bc2) (w 0x207418986bd0eca 0x16b425284528b5b 0x1f5435e87370eca 0x13742f087cd0f86)) (w 0xb5b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(3,14794586003383372562438),(5,1040418382992457758),(6,98967590600839),(8,98967590600843),(9,626446022704158281875865084041),(10,657604719695413264),(16,14352080331592878678034),(20,1171591),(23,8043694749126906568850),(26,30226724568579882954801181),(38,539798683504857145659517730962),(46,936862535705043083),(48,563003285909757984),(49,7018337715373481954060030612308060),(65,932325396946477086),(69,70730425516595134570651674),(71,1342130966025822218),(73,932341339932188702),(76,8707786551777073176713),(80,13289054375),(85,139104530219221),(90,127558852821199),(91,70726772624412777812230184),(92,16241868914),(96,8671010170416454492330),(98,1121524415823536281),(101,720662262310920328),(104,9150404802557564420126),(105,104576695564622343550132250),(108,1012654900665982928595003260938),(113,14462490561363849658374),(114,716156463526002742),(116,5903674260600472608903),(117,12765561280205473407007),(122,468418345470001169),(124,15101198369),(125,1135036308512653446),(134,1094501717742616780),(138,123615100178952994481725446),(139,27808651527870649867649046),(141,8043618172539943247899),(149,1825580289944514897476308764278790),(150,6715331001493094449206),(153,1855549574715605080),(155,707150362641645626),(157,119860660609139),(158,8523413689381267292294),(160,13355924648406880313355),(161,8560325134194445836313),(162,127007485673606),(164,1116994972370288697),(165,123709286916303),(168,25942769225122153660669548427196984680334556897306),(169,1053942376752324662),(174,56825306493165181198278796),(176,9298140911124588765262),(182,36574286156395326617550880),(184,1288047087694594070),(185,1288047087694594062),(186,1288047087694561294),(187,17044175241230),(188,13577731479838690967606),(189,86871888756769),(190,12765561280206010277919),(191,6678437513345541177480),(192,557129238669591904271804588063),(197,1441184320109928477),(199,1008893188151312417),(201,1008919576832491553),(212,71032730817082911062605962),(215,309517956149306867213540851746),(223,123708950945937),(226,80273610948643),(231,98967590600871),(232,94018043199622),(233,98416089710726),(234,124804368777350),(235,13578425000093626638381),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(241,12148154512),(242,128657559011467),(243,544988887131815968),(247,1324087979945549830),(248,1324114368224616454),(250,133605830877331),(251,127558852354183),(252,1121524415823773900),(253,127008761045127),(254,139104932528309),(255,819750800968704134),(256,1035927981128999046),(257,1035927981531652230),(261,1139544312226742453),(265,1044962120431968425),(267,1117025763998843087),(269,32989308600346),(272,16712106153),(277,1342104577746755594),(278,931043344219167655751412285492),(280,27808651527885493341773846),(281,2515308503280075520234416035397666),(282,1062978719843836079),(284,139104932905173),(285,56221766037669437796352171),(286,130305752514731),(291,1612398074918617126),(294,98967926169768),(295,139103993348269),(296,1058460275534569670),(297,1058470170803470504),(301,9298226494914899878030),(307,960738189015586722443776229393),(309,15100797081),(315,101716705263788),(326,1338782651207984607975840436797446),(327,2515318406800500533305395351404576),(328,11289920815357093109778),(329,1013423729169260689),(331,10671562823),(332,133605830910099),(333,86446239720617418101612558),(334,128108541395150),(340,136351656902713),(343,126034796609696959604080660),(344,1121529913650462901),(346,16980025523),(348,815239503753166984),(349,1135044011537268948),(351,87421308977176),(361,1044936279223894046),(362,517972787932479526),(363,9335174031206992150696),(364,1053965468711075873),(365,127007553347782),(366,73148498570856949995421830),(367,1139547610359275727),(369,8634062628077853401235),(370,12986944727088460570656),(373,127558852616358),(384,9187311814154826997899),(385,6752269527285920612497),(386,136355079921832),(388,136905506594969),(392,136351858475160),(393,3449203),(401,94909975088665088936460314),(403,4612154436773059362848),(404,1008926173902356513),(405,828762947891413043),(407,486432744248115248),(408,113648177664786774172270688),(415,11585118260682304167978),(416,14020088509751536082989),(421,138550948626493),(422,2515266397298923014271456770277404),(423,15100797085),(424,623978001565526999981395148832),(425,1058470171273437386),(445,30226244894692669781499910),(450,16308682899),(451,1139544311555596466),(460,1468216364308684806),(461,1468229558448218118),(463,8523382166934332252302),(468,563013731606028348),(472,202317387866183),(479,133605831123130),(483,5829855740962542395422),(486,297137347494716228791800496162),(489,2434178864865653283477311055216692),(491,12765628834200420605963),(492,1842027226665984034),(493,12175328513094859710474),(494,500916249595990120877827675837286534676546),(509,1630361895557537869),(511,116009685147786),(514,1094503917571096746),(516,113813212414094),(521,1504253408134668358),(525,1504246261309063238),(526,1504246261309063182),(527,1504246261309030414),(528,1504245711217672206),(531,96722109187342873920225336),(547,86871888822305),(548,63779392602162),(552,123709286916241),(553,4237642504136567911243672469065987765041569826),(555,53332488683552),(556,1058459725644046478),(560,1522266157712302098),(561,1522279352187379730),(564,13892763783),(566,1094443435035156509),(570,1058472916629209118),(578,309521583849251543470790049826),(582,9298140877039728304144),(588,1053962173465305238),(590,4612167947571941343249),(592,123314123386405014953541657),(595,1504284744283185166),(602,136904701190297),(605,1558296054712647754),(606,1558361475721682970),(607,1558296054712582170),(608,1558295504352788506),(614,120410080493651),(615,159),(621,199018785882147),(623,123314123386407213708361757),(625,118479157797546218477649944),(629,1135035763991093344),(630,12987052816778052313120),(631,29319845686869884500394006),(632,68723436552224),(633,123155504037921),(634,183),(638,851282596369686674),(639,37783396492994687439437912),(640,8276094665860160089353458796740640),(641,1585320401323032608),(642,1585320401054597152),(646,123708950913169),(651,194620672491619),(652,194621209395299),(653,13288783955),(655,15705358563),(656,16242229475),(657,16242262243),(668,127007821758614),(673,1117019716348870822),(674,9297978754050212732982),(680,113812742193227),(682,13208413748962376736809),(685,13282196222757367775272),(688,9335174024061777281193),(689,102266997989527),(691,9298280542513173004488),(694,39216647955993635042601702099306913932),(695,37783396411922744837668895),(699,128108608643282),(702,981899631557959818),(707,111229698818180833809653831),(713,8043618171432042995739),(714,1135043460975263849),(717,307042076882487431396084695084),(720,133605360902291),(722,1139514620849135674),(723,12322906976431257542726),(724,128652524994609),(726,386275075653531636057650962460),(735,123615100291544634567647238),(739,11437526317883373985814),(744,8707921672962785788108),(745,10551785325185745502233),(746,1139547611231699154),(756,1139539913509396685),(757,1010196855453372303454191026242),(758,309521583517151596751792594978),(760,13724918087124272185396),(761,13724936103172250435636),(762,1441220608355901472),(765,16309379291),(767,1032515439619671655611281924127),(770,73446855664506345344983054),(771,14020966716625668972576),(772,123155906691105),(780,113652604950925601607049277),(782,122407096840658888262115334),(784,136905574121529),(787,63779392733266),(788,139103993176252),(790,14020088509750865256508),(791,7870515857365382719099762496520224),(793,927841585306673206),(798,432),(799,14351864145614343323654),(800,1058459725644292241),(801,14499438098204019736582),(802,297135835857880420980431011864),(803,282270278373146871828672757766),(804,14315123789751604543522),(805,2312442301262406305528384630046738),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3449143),(810,9187573050424696651975),(811,3514655),(812,3547451),(813,1139547610359103688),(815,193138594659002634868287946758),(816,13208332681419164295238),(817,62871780292669494613074056),(819,1441218403963764753),(820,3514653),(821,3383583),(822,409860003831472142),(823,2547999),(824,38884462676264130927647717288361721888),(825,1117015865104793657),(826,355801964828901393),(827,14499591230488700059682),(828,32040223802813787805122570),(829,14794739135668052885538),(830,14499591248083033849922),(831,3187043),(832,14698078355),(833,3186983),(836,7674566194725924208775),(837,1228871),(840,981897974974726225),(841,3186995),(842,112434713450673575331061812),(843,1441182120080048145),(844,3187015),(845,3383607),(847,2028404386284037923462673126735878),(848,13356005718149586182223),(849,2028436574840827119644608366379039),(850,3547447),(852,10551893412126692425745),(853,3416379),(854,13490135175),(855,15503868111),(856,129207784136843),(857,2515266397298923009767857142906908),(858,711649014735487006),(860,13288923274),(861,3088705),(862,413),(863,2892097),(864,3547457),(865,30790016974870),(866,2028466290842674116885172300431366),(867,3219787),(868,14647165200672710262850),(869,1630361895557636173),(870,14942313105852063088706),(871,15052993570294320398402),(872,3318099),(874,1035908187906162790),(876,819754099772031030),(877,122105197404644304371384354),(878,100067302621214),(880,3383631),(882,30225285546889652440727562),(883,3514703),(884,24181431311140196295327758),(885,3187027),(887,5756041752418271895585),(889,932356186829086859),(892,120410617774219),(893,1292583126337929242),(894,1115127104275570395223909618900013957127421958),(895,792375319070627035314632597536),(897,2515266406971510306941989988876316),(899,1116972981198831736),(902,1067469673812541582),(904,123155906789409),(905,1053922586415644778),(907,27808651491856696322809878),(910,13960339591),(911,1058470171944542347),(912,1657393389329047629),(915,851282596570955932),(916,1035948325114331336),(917,3416427),(918,3481963),(919,1094498968359354550),(920,133055538430150),(921,14698496147),(922,1090000867430719627),(925,927828391167139870),(926,68726658039856),(927,14295441555),(928,8634058125027579117706),(930,15237366429938729869329),(931,3416435),(932,16979992749),(933,94906506713487256041439262),(934,11807033199947459985440),(936,120410617798861),(938,6715317436811363737627),(940,7564079388915934544008),(941,517249969341432039186687935647780430217282),(942,4026925088),(943,4026990624),(944,1134992876326101023),(945,15100747921),(947,896344759403363218228358414410),(948,563016481660305512),(949,98416425255046),(950,129207314825421),(951,10551947470165694996502),(952,10067009607),(953,3357573164031870754841),(954,9298140884736309698590),(955,428),(956,53332220174368),(961,1441184320109936669),(962,129206643695786),(972,7416298266895443984529),(978,15638012054),(989,117112015798429),(994,1058459725174284427),(1005,1058466322848489614),(1009,120410080518283),(1010,187),(1020,871584747920597216432744775712),(1023,114363102011527),(1024,10551974509357457203214),(1026,819735405792378934),(1028,837749804301860922),(1030,927821796849270862),(1032,981864992377716826),(1034,8966135548799832473746),(1036,1139547061408858324),(1038,420),(1039,355817357991690257),(1040,133605830647955),(1042,6789217058629136621704),(1044,1134987379708313724),(1046,1794195),(1048,1013430326843285711),(1049,15503999111),(1050,113808983597131),(1051,133605831172274),(1052,8966135553747634798738),(1053,616564261504849560192244039702),(1056,38219138714800128892264596842663231622),(1065,123155906756641),(1075,8634112177563386011744),(1081,911200039874679658851469107230),(1089,1103514964244193426),(1096,9187568539678109270162),(1102,9298167939323516395550),(1107,123159127916625),(1111,67706339863979995392180257),(1114,8929264576999940276363),(1117,720662261975318555),(1118,123155772473377),(1120,66524144861216),(1121,130306826453197),(1122,11678122033),(1123,1504255607157899334),(1124,196819561537571),(1125,37782879903082083833348125),(1126,792729753094307879),(1127,13577366647034503503951),(1128,1117015863494377505),(1129,2629919),(1130,1117019166458323040),(1131,1008906382692761633),(1132,936862535235526801),(1133,50583642456090),(1134,708176663915671796788658708502),(1135,8634058098081557733406),(1136,16980582643),(1137,157783677075488),(1138,1072108970797892674968132771862),(1139,15200662105623265411104),(1140,8264979067335235330075),(1141,1094503917638443206),(1142,8523413684433464967302),(1143,8486484160886587252763),(1144,15101231311),(1145,15503843478),(1146,17594266599438),(1147,15503376519),(1148,37782916774058281973399612),(1149,11437499272096421175334),(1150,53332220182560),(1151,3383611),(1152,139104933011640),(1153,6789122481387425939603),(1154,3481959),(1155,100066296332342),(1156,66527433523256),(1157,563016481593032760),(1158,139104933011692),(1159,16309248202),(1160,8265127720761850642528),(1161,10551803340134145040406),(1162,116562259992721),(1163,129207784546474),(1164,3547423),(1165,68727262240827),(1166,2515288693821595256373964144181282),(1167,416),(1168,10551947470165694996494),(1169,563003285842886688),(1170,424),(1171,827043686533867342118183862342),(1172,7018293135022669957784852675117087),(1173,544984488548368416),(1174,100957333674368742474727496),(1175,28723388447),(1176,1013423728900579470),(1177,1396182408629731366),(1178,1441220604195176496),(1179,29319698112917294823981078),(1180,32438948806682),(1181,10551974491763392094230),(1182,133605764063437),(1183,34458075586179676921987090),(1184,2629947),(1185,542278794823679445675146977338),(1186,3514721),(1187,127008761307302),(1188,120410281820299),(1189,68723436568618),(1190,1139544310682984601),(1191,1008886590141939808),(1192,3383643),(1193,2892123),(1194,2580767),(1195,7261360160768999016160686343028808),(1196,17594266632214),(1197,120410416455834),(1198,19949416044135956002979846),(1199,68726658236496),(1200,837768498281513018),(1201,3416445),(1202,14315123807345938333762),(1203,14698070163),(1204,1139547611231699122),(1205,1094504467595583658),(1206,133605831123122),(1207,3416411),(1208,114363102470286),(1209,139104933011688),(1210,62871780463815627174445190),(1211,53332488618016),(1212,136905506996437),(1213,9187573052624927801524),(1214,1139547610627539144),(1215,1035930179346415677),(1216,14698586266),(1217,1139547610761756872),(1218,66528238952536),(1219,1612355193964904486),(1220,563016481593196636),(1221,810742502202261534),(1222,1094503917571063974),(1223,1094503917638443174),(1224,8633787858466026315806),(1225,8043618172539877081231),(1226,8634089656822779183249),(1227,1139539913509036205),(1228,1058460275534078091),(1229,8486340030308973068315),(1230,563016481593065532),(1231,3481969),(1232,1134992874514653275),(1233,114363102224523),(1234,9150566928848098377817),(1235,123159598211216),(1236,8264979100320718872634),(1237,120410684883144),(1238,3039543),(1239,7674750867052342616200),(1240,12987070831177366765585),(1241,113812742193233),(1242,34758794281953104350126106),(1243,12765628834750780792858),(1244,1193225992035504769351963476334033625973735442),(1245,8634112154473641828406),(1246,9298275992726473170974),(1247,32989308665882),(1248,1117021357562339383),(1249,114363102060679),(1250,13651153631026661179442),(1251,129206173704365),(1252,98967590625448),(1253,1053929182612791326),(1254,68726658187306),(1255,129207314391179),(1256,1058466322848465038),(1257,436899196801646618),(1258,297140974714950986839901093940),(1259,96723216208173269390852128),(1260,1585320401323024416),(1261,1657391190574424112),(1262,139104530284757),(1263,517946946456313882),(1264,203417369329699),(1265,16979501117),(1266,12064621012759039246370),(1267,8080619762471717273746),(1268,13651108582383788974135),(1269,1896078671618916402),(1270,139104932765865),(1271,16980582581),(1272,16980082805),(1273,9298249010711395762232),(1274,66527366414392),(1275,16980476085),(1276,11585073225236054728730),(1277,819742001720664094),(1278,123709286514833),(1279,1058466323049865370),(1280,139104932765884),(1281,1711436585058926652),(1282,116562125267079),(1283,68727262240860),(1284,133605361270938),(1285,73148498570860252624437448),(1286,3449191),(1287,127007486197902),(1288,37783396411922746918273056),(1289,116562125750471),(1290,1094498418536603798),(1291,14094131347),(1292,9335169527061300281544),(1293,15638208713),(1294,1135009371148189728),(1295,86446239720617418101612566),(1296,123709286867094),(1297,409860003831472150),(1298,139103992914077),(1299,139104596959389),(1300,9187577560622870356153),(1301,16710967353),(1302,136905574105288),(1303,8634058125577939419334),(1304,86445058993852977741291542),(1305,16980475965),(1306,13208386729564038815782),(1307,10551893412126692392977),(1308,539779337260333621221463228444),(1309,16309248150),(1310,129207314784410),(1311,1121523315976298665),(1312,1058466322915647686),(1313,133056410894537),(1314,1008908581313396769),(1315,129207314800794),(1316,1657393389530579024),(1317,96768433111182),(1318,127007485714570),(1319,1504246261308645390),(1320,5903665253400882323595),(1321,563003285842837578),(1322,127007620407462),(1323,16980541613),(1324,8043600154838469697559),(1325,1765440743427858438),(1326,1441220603993653277),(1327,123709354000541),(1328,7505387856700126030729720984199195),(1329,136129065463146919050731739747913897811974),(1330,1098995420422660244),(1331,1630371791766306890),(1332,8043708259925788049435),(1333,30225396254380090508771338),(1334,37782289436121743336136718),(1335,7785453852792479875210),(1336,936862535235281035),(1337,139104597393612),(1338,10551803340134145040398),(1339,9150404814659709632569),(1340,1139539913509298381),(1341,1657384043413250121),(1342,13355924648408021327914),(1343,126457931743432),(1344,1657384043480358991),(1345,123705595469969),(1346,127007821807820),(1347,1012654900665982928595003195398),(1348,104576031409769848825667615),(1349,554663030920027897868583698464),(1350,297137347494716231541116469282),(1351,623989487689222115993114116126),(1352,8264988108623579283489),(1353,544984488548237329),(1354,124806650757288),(1355,1116992773749678110),(1356,68727262240828),(1357,1441220604195176480),(1358,1116994974383554617),(1359,1843233),(1360,9150593980134220038176),(1361,1693419988130259000),(1362,113648177664750485858877470),(1363,1843281),(1364,381),(1365,16309248135),(1366,139104932765880),(1367,123313975794438577060413468),(1369,1135036313881682090),(1370,202317387923473),(1371,15100780689),(1372,247604330274300416515931127814),(1373,15100797073),(1374,1121530463070601422),(1375,679959),(1376,66196436616743308373516302),(1377,3758489632),(1378,1720455),(1379,1058466322915647623),(1380,932356186828890247),(1381,11437499272096421175318),(1382,10671554584),(1383,15089999657227509891106),(1384,9298217483321558556876),(1385,139104932503705),(1386,15906644173),(1387,130307229122760),(1388,927840490828922958),(1389,1612355193965133894),(1390,136904701657257),(1391,981870484633411611),(1392,1666395641519423511),(1393,136901546647657),(1394,8265123242997524987979),(1395,1008905284121591904),(1396,5866753748655930482823),(1397,927827290380279867),(1398,3514715),(1399,1612416766616289350),(1400,27506087995559712257204238),(1401,1098995421160906905),(1402,1292566082363932698),(1403,15101173963),(1404,1666466566462398514),(1405,1035926881885814886),(1406,16309248154),(1407,1094498968560287878),(1408,1441184869798633497),(1409,94018513068170),(1410,145657470096019569166547312004427082432546),(1411,122408351372412926619615298),(1412,297140974715023048830978760738),(1413,14697521179),(1414,96722330548270654896406560),(1415,8707921672962785812686),(1416,369),(1417,1657461557439176752),(1418,114852565067372739238002739),(1419,123315045737123898500644930),(1420,5903665253401217884300),(1421,581655),(1422,1666466560019808338),(1423,1058470171944280203),(1424,1324114368224616471),(1425,8670956117324985655441),(1426,114363102445583),(1427,252569993078367505851036745734),(1428,1914089222441812010),(1429,11584825526706189361181),(1430,129207314800787),(1431,2535600814892773518725530872250402),(1432,11585118260681968443421),(1433,117570471193471488694116358),(1434,1121530463137849543),(1435,53330340937759),(1436,1139547610627612876),(1437,1139539912234213546),(1438,117570471175457090184601610),(1439,792729752825872427),(1440,309514329630138465305336471574),(1441,16711065657),(1442,468418345470132256),(1443,2028481146123219314910669719347234),(1444,792729752825061391),(1445,1801502528748806162),(1446,921139219441970303187357696050),(1447,1666456664415027250),(1448,10884029392041627942946),(1449,139104933011644),(1450,58830449360938),(1451,16712106041),(1452,819742003264143393),(1453,14698127507),(1454,108211921663782136115421222),(1455,1585320401322639377),(1456,1824007332746125330),(1457,4125806661722910743014263376384913609589063714),(1458,139103993151661),(1459,136904701657289),(1460,549957784193497929607120731413282958934050),(1461,282280554242631612774928891936),(1462,13289054361),(1463,15503794326),(1464,981871590654828571),(1465,16309198998),(1466,15503401095),(1467,76171477315286115515269330),(1468,720663361889706126),(1469,1094504467595583690),(1470,111838108835827811588194388),(1471,8560329705972183711912),(1472,11806479223651947700256),(1473,1116992773615460380),(1474,1585320401054588960),(1475,792356586586802898517040226336),(1476,9298276025712023183453),(1477,1441220608355950633),(1478,94904698711896048877920306),(1479,139104932561077),(1480,15100780697),(1481,14698102859),(1482,335),(1483,539804123671144490682269941792),(1484,12765628834200420999194),(1485,68726725247035),(1486,15052993570294656000066),(1487,136904767873081),(1488,563003285104230429),(1489,14955417426364607916704153666395979791),(1490,86871082672158),(1491,1116992772810154000),(1492,13651113095329265180691),(1493,1062978719373934731),(1494,32438814507037),(1495,76170591758938245439946782),(1496,517946396431958042),(1497,9334831712004035788945),(1498,1441220604195110944),(1499,4026794001),(1500,2535548817784198423396314847182882),(1501,8043618185727237677083),(1502,7563885732483294199953),(1503,9334867740801054752921),(1504,8080601732130087682126),(1505,199027308986435),(1506,32040223802816536584192010),(1507,1053955570891857998),(1508,1117005969499996217),(1509,6368939089060312379133258705018920),(1510,9298212975316300472413),(1511,113648177664765879021682744),(1512,708177872841491411418101317646),(1513,113809252540446),(1514,86871619936289),(1515,9150422813660022513722),(1516,9298140900131283918875),(1517,15089887045796214743074),(1518,136904634335349),(1519,10603675678),(1520,8707800064222940987531),(1521,1058459725174530187),(1522,8670987639219748421766),(1523,1012731670813241244162629845024),(1524,9150620974243925131292),(1525,202317387915281),(1526,702645112874147868),(1527,1612345298024603689),(1528,1035914782559707169),(1529,5829828728713110102049),(1530,62871558931738411075223692),(1531,123155772538913),(1532,8634112156672665083962),(1533,12765556771658043711519),(1534,6979977264),(1535,11878727712),(1536,10604478497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2401217 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a62558c90b0fb9 0xc4c5be8517159e 0x18545518559103a 0x1c6437586bd0eae) (w 0x129458b8b0712ca 0x137427085ad1562 0x1f343e187d51342 0x1f4c3ee85e10c4a)) (q (w 0x12141518b688b5b 0x178430a8aa30ab2 0x165c36684530b32 0x262439b87650626) (w 0x1f5435e881d133a 0x178450387cd0f86 0x129435e87570ab3 0x16b43e987dd093e))) (q (q (w 0x1af427f81328b2f 0x17843e985ad0b2e 0x1db454241338fba 0x189c22d845d0fa2) (w 0x194423c871b0a2e 0x26241538599090a 0x1f343e187d5133a 0x8442f08a070fb2)) (q (w 0x17844c286170c26 0x84435e87568423 0x8463ee85e117d2 0xedc30a836b0b75) (w 0x8d43e343b78aae 0x11ec31385130696 0x1d5c2c583b70ab2 0x1af44ce89890e6e)))) (q (q (q (w 0x189450387d90422 0x1f22108c7dd0bc2 0x13c446087cb06ba 0x6140e0877d04e2) (w 0x8d63ee81330a16 0x113c1fe892d0f9d 0xf643be86d70d9e 0xb043a68a930bea)) (q (w 0x1adc3e687c30faa 0x12ac25187770dce 0x178435e87571546 0x141c219850b030a) (w 0x2fb448582110f3e 0x84609987dd046a 0x8443e4835d1439 0x8d45f6850b030a))) (q (q (w 0x4ce09987dd0c4a 0x26e2108c95f0ff9 0xb1411ac84d108a 0x9b415081c9015a) (w 0x1d7c10d89bf12b2 0x60a136c33d09e2 0xe3a1aec12f00f2 0xe9416d43b78812)) (q (w 0x187c2b185da890b 0x128e23385f9092e 0x17542eb847309f9 0x4fc0ea44ab8bee) (w 0x28ec26480f701e6 0x6c41ae40f788de 0x127624e877a8363 0xeda255c4ab16a5))))) (q (q (q (q (w 0x254c25d43a5874a 0x1abc23383a4876f 0x13fe59a849289fb 0x128e23385770945) (w 0x11bc41c80f713cd 0xe3c32a849281ef 0x124c29d872e8aaf 0x156429d82988ab3)) (q (w 0x29f440d45598926 0x1a522b1c1c9039a 0xf642e085778ea6 0x163419f85751296) (w 0x18f432c89250e5a 0x15da2cbc33d1532 0x5ac166457787b2 0xba413e8a9b137e))) (q (q (w 0xcf431e86a50d82 0x2cc409384e682d7 0x1b3c14389f90886 0x19641ec85770e0a) (w 0x2e6c200833d0c7a 0xf4c2db427d82d6 0x15d44a585970b82 0x2494396899f067e)) (q (w 0x2a64243863d0cb2 0x16345cd8401067a 0xcfc1dc8b04867f 0x1cf42db82ed0802) (w 0x1b04492899f126a 0xcf454c84870c7a 0x221219fc58d1736 0x1b9c2b8841b042e)))) (q (q (q (w 0x2cc23043b98b7a 0xee42e68a670966 0x1b3c1da854f1162 0x1cb43bb88a910ea) (w 0x121c48f8747124a 0x16345cd833d1532 0xf32059c6f110d2 0x2cc1c186cb0a2a)) (q (w 0x2e6c492872d0b66 0x21a42c6857707b2 0x22a4137882304d2 0xed61b387fa8167) (w 0x148c059895f04fa 0x42de828713f2 0x208c19f85970aee 0x18f432c88a910ea))) (q (q (w 0x2e6c19e8a99090e 0x2ce43488b70b1a 0x5ac13ec3b5107d 0x2cca059c8690166) (w 0x1be0ba817100de 0x16bc2d88b2f02d9 0x2e61af80b882d7 0x13020b6c71f0351)) (q (w 0x2bb40908959015e 0x2e441e41a98eee 0xcfe201891c8173 0x36c4ac83170599) (w 0x2e821dac63d0d4a 0x16c3a043b9887a 0x2a1c25043cd8862 0x2a64155875e87a7)))))) (q (q (q (q (q (w 0x10c2201c3d9159e 0x2461f583a70122 0x84a259c07114d9 0xc5c3614213843a) (w 0x298210ec9590ebe 0x132422d84cb0796 0x15c655b877a89cf 0x169a2cbc5e11531)) (q (w 0x278c5514599972a 0x4643cf45ad8ebe 0x2a9c2dd45c1956e 0x13d415445d586d6) (w 0x16b63de85ad0bb7 0x1ea43bd85c113bd 0x17541bb84f504e2 0x1e8417386230a96))) (q (q (w 0x1af439b86b7099e 0x1e7c13885708b83 0x133c3d0818b1586 0x17542e085da8bab) (w 0x2e454f86bd0d6e 0x9c40ca84f08b83 0x18541b885ba8bab 0x17062e087aa8bb7)) (q (w 0x1e8422381950ae1 0x28243d84571899e 0x207c25983cb0226 0x1ebc3bd86b70e8a) (w 0xb9c478845106ea 0x1e8430d86230bf2 0xcf42e08571099e 0x1dea259c5070f56)))) (q (q (q (w 0x128c193845104e2 0x141c21984b30a96 0x15c43d588e10f7e 0xaa43af43278b82) (w 0x12ce19e83630947 0x17de4ee851d0155 0x11443bd82711181 0x141c1b187a90bee)) (q (w 0xc9c3de85c10ae2 0xcf427a84a28bef 0x15c43d585f70f7e 0x16b2193c7a7064e) (w 0xc9c3db87570ae2 0x128c25987be8947 0x12ce00085710f56 0x1704259897911e1))) (q (q (w 0x114424e44b3864e 0x238428387bf0866 0x15c42e087ab12f2 0xf642f5449d864e) (w 0xcf42fa843b1532 0x1efc2788a490e42 0x12743de84a30a9a 0x1eac3da87ad0f46)) (q (w 0x1adc19387b70ae2 0x1af425987af0e6e 0x1cc33c8320893b 0x17d45c586ab04d2) (w 0x247c278866d067a 0x1ed43de84a30f7e 0x12cc3d786b70ae2 0x17ec3d881270d7a))))) (q (q (q (q (w 0x1e842e0849d0f72 0x1dea190c7ab099e 0x1efc228833d103e 0xc844bc88e10a0e) (w 0x1ee42fd87b1024e 0x1eac26787a1093a 0x12cc3d783270b82 0x1a82190c7e50d7a)) (q (w 0x293c51b43278a2a 0x263405c449d80e2 0x134426989648947 0x1ecc5668bd48967) (w 0x16b641b80b88ae3 0xa1c5d88b0b0891 0x17ae2ff80b88b83 0x17de3c38071108d))) (q (q (w 0x1c63cd80711109 0xc822ffc9010171 0x177405c461781b6 0x195634f831c8bbb) (w 0xe5c36486610b31 0x2d54115895d0d1a 0x8ae40e8a0d07a2 0x2e2330cb910c2d)) (q (w 0x2e945614385870a 0x2c5234aca970d1b 0x1af44df88db0eca 0x1dfc0c8877a8d3f) (w 0x69c0ca87a08d43 0xcf418f41a78d42 0x2b6c43146a1824e 0xa1c1748bca8d93)))) (q (q (q (w 0x63446546d7841a 0x1c864b580b8831b 0x2e21e3c3c70ff5 0xa5405c446f88de) (w 0x175e2eb80b8852b 0x2e22ecc5d90171 0x16f4291451d8a3a 0x173e2e780b88a47)) (q (w 0x2e223bc5bd08ed 0x119c05c45fd8bfa 0x11ae23580b888cf 0x2e2239c4730171) (w 0x16f439a45f98bf2 0x1d1650480b88e6b 0xaea290c5bd0a41 0x243405c42bb8b7a))) (q (q (w 0x1db64ee80b88e9b 0x2e23bfc93d0171 0x16f440c479f96ee 0x1cc62de87308f4f) (w 0x2e2055c0ab0171 0x253405c47c791d6 0x20664b680b88f9b 0x290a41bcb7b0171)) (q (w 0x16f450c483d8b7a 0x16862d080b8907f 0x159a41cc8390171 0x28a405c45678b7a) (w 0x23ae4b480b89197 0x2e2478caab0171 0xe1c05c43bf877e 0x205640a80b8870f))))))) (q (q (q (q (q (q (w 0x2e2480cafd0171 0x101405c490b9476 0x24362de89f2880b 0x2e210bc5bd042d) (w 0x285405c41f583ea 0xb762de82dc923b 0x2e2410c8210171 0x243c05c472f8e5e)) (q (w 0x43608680b8921f 0x282a236c46d0171 0x25cc05c49358b7a 0x252e4c780b8927b) (w 0x22d2448c5bd1121 0x16f444148b58b7a 0xb5e16b80b89107 0x2e22fdc5fb0171))) (q (q (w 0xac405c494d92f6 0xc8e2de83228563 0x2e214cc2990171 0x12ac05c45bd8c0a) (w 0x3de07b80b88957 0x2e22abc5570171 0x238405c44fd89fa 0x238657f80b88c0b)) (q (w 0x2e24a9cb730171 0x82c05c45598ab2 0x2e618480b88417 0xce418d823f06ed) (w 0xbb417482c50c92 0x188a184c6590d82 0x145453e40c5818a 0x25a6177875e8637)))) (q (q (q (w 0x9ce13a82730021 0x2ca213ac2a91585 0x2a224b5c9250a2a 0xb54431496d88b6) (w 0x153451a497390ca 0x25ee2218b4692f3 0x262642f877910b5 0xbbc4c6c2870d85)) (q (w 0x26863b18786931f 0x212a019c0330139 0x26860d281a11342 0x60c04f805f01c9) (w 0x278e3b188d693bb 0x1fc0968b191009 0x2de404bc09700f2 0x1d2413b810e93e7))) (q (q (w 0x27cc09780e506ce 0x2ba213bc097013a 0x3940c1812d02ae 0x25e04b827700be) (w 0x4b40ab80e515d1 0x25c04f89dd00be 0x20140648108812f 0x25c03c807f01ca)) (q (w 0x2ecc5df86d8812f 0x25c0188037025a 0x1f2204bc18513c6 0x212a04bc0971342) (w 0x61c0cf87e71576 0x61e04b87a90f92 0x1ea40d58ab71095 0x2d6404bc187012e))))) (q (q (q (q (w 0x6b41a7884a830f 0x61e04b8787030e 0x1ea43f3826b1095 0x1f240cd81890346) (w 0x25e04b8787030e 0x1e1c0ce87630f51 0x1f240d2884b0342 0x6260c28b78830f)) (q (w 0x62409780e5021d 0x61c0c28a8311ae 0x1e403f88048313 0x62406488d700ff) (w 0x61408881871506 0x55c07488048223 0x61407281090192 0x27f2074c18700be))) (q (q (w 0x39c4024157819e 0x55c084805f01de 0x3a446b8185030e 0x55e12a835a81d3) (w 0x2741b0817f02ba 0x235c0728079025e 0x61c04b8185153e 0x396088810301d2)) (q (w 0x54a081c50b11ad 0xcf42be832f138e 0xd740c188430262 0x114436c88d706c2) (w 0x99410c8433122a 0x25c42b809d013e 0xae4074811105ce 0x6140728109019e)))) (q (q (q (w 0x1fc0814097830e 0x39408480c9012e 0x20aa03fc187030a 0x61c54188d7010a) (w 0x25e15b830e810b 0x2de2072ca83030d 0x61c0c288d7025a 0x394042807f0062)) (q (w 0x6140d6890680ff 0x212a03fc07f0f0e 0x1fc3d48a9f0356 0x215c19e875e810b) (w 0x2b0a072c843010a 0x1b7441540e984e2 0x2b0c39b8b128207 0x10cc13886bd04ea))) (q (q (w 0x142c2838787037a 0x1272088c085156e 0x5e2096c66b0dc2 0xd7c5bf412f8a96) (w 0x57626a897682a7 0x1f64432811d1369 0xcd43af411d911e 0x5fe3398b0c82f3)) (q (w 0xbc430a86bb06e9 0x626132875c830f 0x66e1668b210595 0x210c424866d0fcd) (w 0x253c0cb8014833f 0x16b405e890a832f 0x2ec48540bd9072 0x132402c88f1100a)))))) (q (q (q (q (q (w 0x20120d0c46f121e 0x212a0d1c1350272 0x69604288470ef2 0x247a135c3131039) (w 0x2e2444f427592de 0xc3e178837484ef 0xcbe31e86c106e5 0x25aa1adcaa91405)) (q (w 0x10cc2da435d8b1a 0xdce35f837886c3 0x2ad22bec97b12ed 0x2fcc4a7466b888a) (w 0x1afe304807d0d77 0x10aa1dbc3b70a05 0x5ea215c07d122a 0x1bea36ec18502be))) (q (q (w 0x295427e46e1824e 0x1b843b744fd916a 0x1bee59288f48dc3 0x12e028804b0db9) (w 0x146027805902bd 0x1b7644486e110bd 0x29423a4c1bd00a1 0xf2c1db47a98376)) (q (w 0xb44e184310866 0xb5c2b2402d804e 0x294c01c83c91052 0x7740ef83cb071e) (w 0x3f44a7881103b6 0x1214538842904a2 0x2fc22d8915140a 0x946233849109ea)))) (q (q (q (w 0x65c1af8a231011 0x354049808d1022 0x3bc1288001017e 0xede046800085af) (w 0x65c51187e51011 0x10c41f786b51022 0x2fc06a80ef05ae 0xb216bc2510922)) (q (w 0x15ec31843c989aa 0x98a242c5cf07df 0x82a2b2c2a917fe 0x88c4e483870566) (w 0x265c2b2823d04ba 0x82e49e8311090a 0x222c42e806f12c9 0x1354270886d101e))) (q (q (w 0x1204246865717b2 0x25dc3bb895911fa 0x2a2c1058baf00df 0x94128818f01aa) (w 0xebc21984310056 0x9c204838f0786 0xd7c38e84670922 0x13d416b80fd0002)) (q (w 0x1dd40164025817e 0x1c72016c7f10fde 0x2fc27a80fd134e 0x82e24880250e62) (w 0x25d403588f50125 0x3bc30489a7085e 0x1cc405f80d50416 0x16d2105c491004a))))) (q (q (q (q (w 0x153439b806b1366 0x1c1c35e88f50b16 0x88e0ea82390b06 0x162c1e5833511f1) (w 0x20242c185890666 0x135408b82310226 0x204457d82231052 0x7740ef8145129e)) (q (w 0x1ad40ed81d50ed6 0x116c06a80ef1606 0x12440128731017e 0x1ec4531885c822f) (w 0x1384436880f1116 0x25dc47e8bd90792 0x1b7400b80d512b2 0x1ffc21987e501aa))) (q (q (w 0x9c21883cb0416 0x45c07e802d0922 0xb622d80bf09ea 0x251a111c7e50db9) (w 0x23f2118c23907de 0x1f9a11ec889134a 0x2f5c1548a231596 0x1a9400080d506be)) (q (w 0x8f611e88fd0c7a 0x8c411e82230fe1 0x10cc21883cb005a 0x45c07e87ff004e) (w 0x220c27a845b01aa 0x12440128731017e 0x1aea012c3ff0416 0x214c05f802501de)))) (q (q (q (w 0x124410587c5004a 0xb65f18000804b 0xb40e881d50b11 0x944e883eb004e) (w 0x5d2012c491017e 0x9c35a894f17e6 0xb605f80d500d6 0x12443bb86570862)) (q (w 0x45c3798000822f 0x2c414641178922 0x1734530803f054a 0x5c47a89590c4e) (w 0x201404288511376 0x20741898803108a 0x2162105c91f0e56 0x15cc121895d06be))) (q (q (w 0x137c5af42238af2 0x1e5c44d812b0c9e 0xa24143822310e2 0x189c2e6852b0396) (w 0x207418986bd0e12 0x872095c91f0e56 0xd7c311886505ce 0x88e3dc84a9116e)) (q (w 0xd7c5fc81431595 0x141411185150f6e 0x256401f812b10ce 0x5c077818f11ea) (w 0x1a9435e870901aa 0x5e29189470c7a 0x76c0ee827904c5 0xf0c105801703a2)))))))) (q (q (q (q (q (q (q (w 0xb4000842f0866 0x116c06a87770cae 0xf2c2588491017e 0x11941ef838f075e) (w 0x45c1f683ff128e 0x11bc27a80250a46 0x195c016842e802f 0x124400b89150eee)) (q (w 0x5e08b83ed08ca 0x177c4e58a730ff9 0x264439586270ae6 0x5c3fb87f5123e) (w 0xf7c1f683ff128e 0x11bc29181170796 0x1ff200bc02508b6 0x1d02016c775140e))) (q (q (w 0x124405f86b5004e 0x2a9208bc025002e 0x147c47587fb13f6 0x1fdc01686bd0eae) (w 0xb9c2ff8a968257 0x4ac0a1c27b059a 0x1fc43fb80d5005a 0x5c3f3863d0d4a)) (q (w 0x175a016c4f5004a 0x4ae3f380d50286 0x4ac3ba85510975 0x124422d802d0bbe) (w 0x2bb428f87ef0fe2 0x13d431e86a50eee 0x2f7a016c025002e 0xb44c885cd050e)))) (q (q (q (w 0xc4c22d8117076e 0x13d43f387f5103a 0x29541d2402d804a 0x124416d83ff149a) (w 0xa8418c8020822f 0xb3c16880b10966 0x2bb435284c10976 0x144c3bb863d16aa)) (q (w 0xf2c1d783c3016a 0x13f450783a503d2 0x1fc43f587f308b6 0x45c5e984670fde) (w 0x5c05f80d508ce 0x943fb84f50fce 0x86016849105b6 0x1fdc10b897d0421))) (q (q (w 0xe34291813b0866 0x1cc429185410a96 0x124401682db0042 0x210a010c017004a) (w 0x872016c8490dc2 0x2d6370889305e2 0x2d454e88e50c79 0x46c4ac402d805a)) (q (w 0xd7c09e8202816b 0x1c4405a41178056 0x10c402c87a9022e 0x3f451789a700fa) (w 0x13d406a86b90056 0x9429180bf0042 0x1244398848b071a 0x1443884059802e))))) (q (q (q (q (w 0x28b401640b5830a 0x1bcc1e683cb016a 0x116c06a8001011a 0x2fc441813b0042) (w 0x5c24887310916 0x942918059128e 0xa1c4f5411789ea 0x1b544048515103a)) (q (w 0x2b24402812b8e26 0x2fc22d811707ee 0x5c2488731071a 0x942918059128e) (w 0x1bea02cc7e509ea 0x1814037411781aa 0xe3c36e802d075e 0x1bcc1e684090796))) (q (q (w 0x116c47a806b0002 0x45c2338433122a 0x9400b80d50fca 0x13d424880590042) (w 0x119c48a860880df 0xe3a09ec06f00b2 0x10ac1f1804f17ea 0x119c09e860900fa)) (q (w 0x2407e849100b2 0x13d40378185017e 0x65c077818e809f 0x23d4035874080df) (w 0x124405f80d500de 0x13c0108025002e 0x842488116802f 0x1642338017122a)))) (q (q (q (w 0x2454248842e8043 0x5e02c8467002e 0x2fc00b80270d7d 0x65447a40178042) (w 0x9c0448093002a 0x8605f80d500d6 0x1d04012c831085d 0x5c2488021009f)) (q (w 0x3f428680948043 0x2fc010804f004e 0x8600b849109ea 0x2bc404a835f1011) (w 0xf2c28781850382 0x116c52084291022 0x13d407e806b0922 0x5c01080270d6a))) (q (q (w 0x10942c4404f817e 0x9c0e881d5009e 0x2392013c021017e 0x18f40008a77030a) (w 0x5144028a2d0a16 0x7440ed81dd03be 0x13d405f80d50d6a 0x10bc0a584890896)) (q (w 0x13e2488027002e 0x18d402cc3350eb9 0x98c1328ab3153e 0x5e40b2406f8a42) (w 0x142c0c281c30552 0x28b4037822f00d2 0x1224245844b089e 0xc12034c14b08ce)))))) (q (q (q (q (q (w 0x78c109830d0c3e 0x151c4a3857f04c6 0x27441af814d00d2 0x122422784090862) (w 0x3bc000842f0296 0xffc0108027009e 0x5c24884f5017e 0x5ec3a484308043)) (q (w 0xd7c01640278096 0x142c082861f0d2a 0x52c2458489004e 0x10bc1e5805b089e) (w 0x404686f3004a 0x5c010800901fa 0x116c06a84f50922 0x124c00bc4cf017e))) (q (q (w 0x1d742438b088043 0x9654c835b0ebe 0x23ca013cba506ed 0x1faa016c6af002e) (w 0x1b5c5da404b86ce 0x27a2027c33d1536 0x2fea02dc37f0702 0x16a034c37f06fa)) (q (w 0x1a4025405b84d6 0x16e02d885880df 0x1e2c43787630f59 0x1f60ca81990322) (w 0x1a2049c0d51215 0x17ec034c86d04ea 0x256417835f10b2 0x1a2082c35f105d)))) (q (q (q (w 0x147c0828859017a 0x20bc02582c1012a 0x16e082805a8097 0x2f4436404b8096) (w 0x1f4519830e80d3 0x1f641783670fd6 0x162c03e874d10e9 0x2494360872d1786)) (q (w 0x1bc034407d8c7a 0x216428e877715da 0x20bc025805b06be 0x1f443b404b8582) (w 0x21c4492872d14ce 0xe041be805b0096 0x12c1b188448097 0xcec595404b905e))) (q (q (w 0xf9453784c880b7 0x128c01588f680d3 0x245c50d838e8057 0x128c1af825f077e) (w 0xac28e88ed0f8e 0xac05084a28057 0xac28e80c08057 0x17e4465861e80df)) (q (w 0x119c037407d80de 0xb840a98814812b 0x78424b85430ad2 0xe2c48b87210b56) (w 0x1f428e806f1032 0x108c283407d812a 0x3c050c3f3012b 0xac48b840500fa))))) (q (q (q (q (w 0x297c1ac407d8a3a 0xad428383250846 0x1f42cf85fd0c6a 0x1c84202806f1032) (w 0x2c3a037c02b0a3a 0x1f628e85070296 0x1f41c680950ba1 0x1f6015851d106e)) (q (w 0x147440c832d077d 0x2b5c03e406f80de 0xe84015406f80de 0x4940b9402b80de) (w 0x35c06c406f80e6 0x1144283407d8096 0x5c44698374812b 0x9c40ca8ac28183))) (q (q (w 0x14cc3b885cc81af 0x416471817281b3 0x2b441f58353158d 0x4f621a8502822f) (w 0x50e2658733028d 0x141c4f3846508a1 0x2ac1c74145801e 0x53623981d08297)) (q (w 0x69a0a9c3eb0e89 0x5964298447156e 0x2d7a0c7caf502e1 0x15f20c8c1ad06e6) (w 0x135c0cbc04b06de 0x70e134826f069a 0x1e0a0edcab70f39 0x23dc0a6419d833a)))) (q (q (q (w 0x167441b83e9092e 0x14740558539122e 0x11cc470879e829b 0x14e2007c51d001e) (w 0x8dc00041df92a6 0x245c47b800f03a2 0x2532007c51d03be 0x14740ef83e90562)) (q (w 0x8ea007c14d001e 0xa5412f81ff03c2 0x7d42ac85dd1296 0x3c0e884730532) (w 0x14740ef891711ee 0x14cc1d98612801f 0x2cf4259414d8aa6 0x115c32b843900de))) (q (q (w 0x746025877711fa 0x13e425983b30b31 0x19bc0b841df8096 0x1e9417541e1859a) (w 0x7d623d84ba83c7 0x6f4065821f0215 0x157c0fb41ff8192 0x80e073849683ef)) (q (w 0x82e49d895500b5 0x21e0da80870305 0xe120cec2ef0339 0xf1428741b581ce) (w 0xee06581ff0076 0x1932003c04b000d 0x12c32741ff8096 0x84e02583dc8423))))))) (q (q (q (q (q (q (w 0x1b3210bc04b0e05 0x12c4b2421f8096 0x8c602586ce8447 0x18fa11dc04b0cf9) (w 0x12c321423d8096 0x946025875a8487 0x6ba12fc04b13a9 0x12c30e41af8096)) (q (w 0x9d602585be84d7 0x2c1a08ac04b0229 0x12c58b42798096 0xa560258b3c851b) (w 0x166a14cc04b1665 0x12c26f42b18096 0xad602586468567 0xa3a16bc04b1745))) (q (q (w 0x12c01a428f8096 0xb6e02584a0806b 0x26e2170c04b0bd9 0x12c37e42eb8096) (w 0xc3602586a2860b 0x2e72188c04b0c89 0x12c32f43258096 0xcce025897a865b)) (q (w 0x14020a8c04b02a1 0x12c22943538096 0x5ae025816a86cf 0x2ee2115c04b0455) (w 0x12c32a43738096 0xdfe02584b286fb 0x164a025c04b07a5 0x5a408d4381829e)))) (q (q (q (w 0x5ec28684468237 0x46410d43878e22 0x27dc4208636874b 0xd7c26284650e1a) (w 0x283c27a80570272 0xede046800907da 0x1f9c42880850469 0x277c0e582830516)) (q (w 0x8044b98205137e 0x261c8800903d2 0x1c7c004818904c5 0xd2c08986f30a42) (w 0x15c1c3835f076e 0x2341f68a0f09ea 0xfb44878139027e 0xdd41388ba68013))) (q (q (w 0x18f4360808d8eba 0xfb400484ca8313 0x215c0c6884a8013 0x63642888430f92) (w 0x8164258b5f0f0d 0x21444328b81116d 0x2400042359172 0x245968be48013)) (q (w 0xd7e399800903aa 0xe1e3fe81991141 0x1d840cc8ab71141 0x6543ce43b78ffa) (w 0x5020cac7fd076e 0xa04157414187aa 0xcdc17c85ef018e 0x1a14121823b0cee))))) (q (q (q (q (w 0x11418f40c783de 0xb144ac41ef863a 0x10433c4281937e 0x2ec43368339055f) (w 0xba41768287137e 0xc7e11e8648863b 0xede56383eb06bd 0x1fa21e1c51d1029)) (q (w 0xc1c08543c58332 0x10f456043c981e2 0x8de11b8baa879b 0xb4a079c0f312cd) (w 0x2ff447382e70a96 0x2a32169c6bd1586 0xde45c282a70776 0xa9e35b870906ee))) (q (q (w 0xbd617a80db03c1 0xbd21e9c0410659 0x250418742f5850e 0xa541bf43d593f2) (w 0x251403784ed07bb 0x135441388ab0cae 0x1d74334815087c7 0x24bc22b8977166e)) (q (w 0xfb61ec823082a3 0x10d420e83fd12ed 0xa9a1f7c7770dce 0xfce2dd85b90496) (w 0x17cc17b82ad06e9 0xecc11e837e86eb 0x12dc20d841d003a 0x38a1bfc06f0242)))) (q (q (q (w 0x1dbc03a80e38486 0x88a1fbc06f1242 0x1bc14a81d1093e 0xae21fec7770cae) (w 0x27fa204c0ef0062 0x18aa211c471026a 0x4cc3ef44258bbe 0x242c07389e68267)) (q (w 0x1994070442988de 0x104404e40e1800e 0xe8c4d7442b814a 0x19c032838f001a) (w 0xe8e0c2868880cb 0xe8c225c50f0c11 0x214a1d1c4cf030a 0x6141d184538a1e))) (q (q (w 0x61422943a3899e 0x33c0324453899e 0xc4204810f0212 0x114c07785090c12) (w 0x19626781850746 0x614032850f0e21 0x2fc444c4065899e 0xf161e2885e8747)) (q (w 0x133c0c2850b0c11 0x214c55b844688a7 0x133c2298031088f 0x1cf42c282d88063) (w 0x1d642198637032a 0x9541268265081e 0x10240878219001a 0xa4356838f0856)))))) (q (q (q (q (q (w 0xc40778109019e 0x1824032871110a6 0x362678a9f030a 0xa62388135098d) (w 0x3401487e30d75 0x2d6c38840318e22 0x3be139800080cb 0x33c1c78039013a)) (q (w 0x2d402a83e7019a 0x61403286bb00be 0x18243888853001a 0x3340ab40318062) (w 0x19602f87a902c6 0x132a018ca9f0061 0x156076818300aa 0x1b9c5c982970841))) (q (q (w 0x60c406806b0eee 0x542b882bf010e 0x344a781ad0356 0xc454f818501e6) (w 0x1560c28054802b 0x13cc0d880d5131d 0xd9404289010ae2 0x2a7c00a8055148a)) (q (w 0x1bbc4a740158062 0x22f4076818300f2 0x3cc006801517ee 0x560188a9f030a) (w 0x4fc09886ef1221 0xc40798a9f002a 0x24542164015801a 0x42401b80968063)))) (q (q (q (w 0x2dc44ef40558216 0x21e05988be80f3 0x25e4ef836d1319 0x25bc544889d0975) (w 0x2ce2d383d10dc6 0xe342088b1908ed 0x32c061801281db 0xd5c1aa801081e7)) (q (w 0x4d620784548213 0x22ba09fc0cf0f51 0x1ea403280530202 0x2c3c39a84550f0a) (w 0x1c4402f8853030a 0x124435d83c30c12 0x5427a813501ce 0x214c1de800d075a))) (q (q (w 0x11da029c4cf153e 0x11541c680ed0186 0x6140298497001e 0x341d6871110a6) (w 0x133c54f8015077a 0x14c2cc82d880a7 0x64c00a83290866 0x14e1c884cf153e)) (q (w 0x289425a8a95161d 0x1e9a076cad3026a 0x3b4587851d0f76 0x10cc1c8859905b2) (w 0x341d683290326 0x2a7c4298711077a 0x14c09a8015099e 0x124a029ca9f077a))))) (q (q (q (q (w 0x22ec04b40ed88ce 0x3b40c2849b01aa 0x9945254135819e 0xcd44c98057065e) (w 0xda20c1c04d02be 0x404077809d00f6 0x214c0c28183019a 0x7a4304871100be)) (q (w 0x35446882f1059e 0x60e31e86a5010a 0x9cc04d83011049 0x80439082d88137) (w 0x15c260826307a2 0x11540af840f0226 0x27401b80390202 0x214c0c2807b0136))) (q (q (w 0x1824388805f0326 0x1ddc57681830002 0x1aec4298b6d0652 0x1cc422d849b001a) (w 0x14c2678a9f0926 0x9bc324407b802a 0x17c09a807a8137 0x1824388800d0d76)) (q (w 0x14c5b68085078a 0x1ee2678a9f10a6 0x14c03d80e70935 0x14e2678a9f10a6) (w 0x18ec579801700a9 0xb842c585df070e 0x13ec25285b51546 0x1af448487370eae)))) (q (q (q (w 0x234427a8a970a9a 0x214c0678609030a 0x6643f087f30e22 0x2f741d440178746) (w 0x5c11c8387067a 0x176200bc02d0652 0x1fa02ac4670bf2 0x9ec02a89df0792)) (q (w 0x8e41c3833d0d42 0x49c38880cf030a 0x214c016891f0d56 0x12b41d9898680ab) (w 0xf6413186f703d2 0x86c48482a5044a 0x9941b78371137e 0x42dd85db0112))) (q (q (w 0x283402a88d111aa 0x1af440e87370eae 0x204c44b87f1024e 0x11e401683a3002e) (w 0xca407f844d122a 0x544298609078a 0x5e0298433099e 0x113c0d38b9102f5)) (q (w 0x5e2678053002e 0x3e2029c1850895 0x2240004055802e 0x1cfc033838e80f7) (w 0x268c12e86bb0146 0x224388800d030a 0x17435d407f80a6 0xefc397838f08e6))))))))) (q (q (q (q (q (q (q (q (w 0x162c2c182d90a2a 0x1fc13182650b6e 0x2b6c0f4851306c6 0x10bc1c8854d130e) (w 0x1af439b800d0112 0x5c029881d141a 0x133c02a83a311a2 0x133c27a836880ff)) (q (w 0x32c35d407f80fe 0x1c4403f80390cc6 0x14c006818500aa 0x14c22384cf002e) (w 0x592029c017099e 0x17843b4407f899e 0x1aec5818902813b 0x16042e8858307d2))) (q (q (w 0x2a8c173809d0b16 0x1fc00681850a9a 0x1af43ab87110a42 0x178402983a3002a) (w 0xe1c267805511a2 0x21204ec055099e 0x1724143800106c6 0x247c3a382d90a2a)) (q (w 0xe1c04e88d10bc2 0x133c02a83c50746 0x32e3288230813b 0x15542e485e50bc6) (w 0xe4c5b68085050e 0x163c2c88adb0722 0x28342a688c90a2a 0x125207cc529103a)))) (q (q (q (w 0x1aec58183ad01e6 0x17442c183e90712 0x1c4400681850b02 0x3e42b940f38c12) (w 0x1bd207cc51507a2 0x185424184ad0476 0xdc421b843b13ea 0x2a044ed85b5112e)) (q (w 0x3e416c80f30b16 0xca429080ff0a9a 0x1af43ab873711a2 0xe8c48f87470e56) (w 0x1541e2809d0326 0x54267805300fe 0x445d98064813b 0x27c15c82191326))) (q (q (w 0xeb41e0810f014e 0x5400b81850936 0x1fc0da86bb00be 0x274600800d00a6) (w 0x29a079c4cf0c12 0x334077c10101de 0x10642da40f980be 0x13540bb858b11aa)) (q (w 0x236c1c7889d082a 0xca422d84670982 0x1af439b877715da 0xe40848a7f070e) (w 0x44c4c9809f006e 0x3e40af816700a2 0x1aec02f80f301aa 0x340c286090326))))) (q (q (q (q (w 0x542678c01002e 0x14c03f809d036a 0x14600b81850a22 0xb9c448829d0c45) (w 0x3540788085131a 0x24d2029c00d05ba 0x32439f84970f32 0x1824388805301ce)) (q (w 0x30c5de405390a6 0x32439f8497071e 0x2bbc30d407f81ce 0x125c24d88830722) (w 0xaf40848156813b 0x41c080861f009a 0x145440e8a0d013a 0x198c05182d9006e))) (q (q (w 0x1aec35f805f1332 0x34029813b00fe 0x214c1d186090e22 0x1440c2850f078a) (w 0x14e00a84cf002e 0x95c0678099071d 0x1940088167005e 0x28c01b803902ae)) (q (w 0x1aec35f805f0cc6 0x18243888853030a 0x55c4c980a2805f 0x26602f804d0f52) (w 0x19204ec18501f1 0x196053809f1326 0x27424d83ad0782 0x1aec017805f0132)))) (q (q (q (w 0x14c30280b9036a 0x18243888015001a 0x61400b850f10a6 0x192017c051099e) (w 0x1e6403f405180be 0x14e06480e7030a 0x614029803b0c11 0x300407384cf001a)) (q (w 0xc1c062403b899e 0x125c067847680a7 0x25c19a80d502ce 0x125a032c18513be) (w 0x42423b80510202 0x44c3d48163019e 0x12d4029808500ca 0xf1400b8015030a))) (q (q (w 0x3401d86bb00be 0xbc02a86090e22 0x7c0704051899e 0x2b2c0938129038e) (w 0xa1c17880651266 0xf41e280ff010a 0x3401d86bb00be 0x18f435286090e22)) (q (w 0x133c02a80150652 0xadc084809880a7 0x11dc067810b009a 0x6140788303092e) (w 0x18243888017002a 0x133c01d80550d76 0x14c4684065801a 0x19402a84cf00a2)))))) (q (q (q (q (q (w 0x14e53280ec80a3 0x14c1c7825b0829 0x4415e82b70216 0xdc01c82550212) (w 0x15c04f80a3080a 0x57c05a804d1326 0xbc00a8017030a 0x3401d86bb00be)) (q (w 0x133c02a86090e22 0x614077405180a2 0xec35d805f002e 0x1440668609001a) (w 0x14e26780550e22 0xdc0538219021d 0x9645f080a280cb 0x194084801102ae))) (q (q (w 0x14c24d83a1071e 0x17c0178017030a 0x1824006803b0d76 0x1c4402880cf019a) (w 0x15b2017c4cf00aa 0xe4008838f04ae 0x264c04f80a3006e 0x334067802f1522)) (q (w 0x182435d805f00a2 0x340c280550e22 0xec00b84cf002a 0x363f284cf02ca) (w 0x97a00ac2e70c45 0x284430384390906 0x574491862d0d3e 0x258c4e9833d09aa)))) (q (q (q (w 0x5e35e86b7123e 0xbe4ac8abf11b5 0x1c2451182e507f9 0xff44ac40378d7a) (w 0x195c37384d306fe 0x10f43bb84a512ee 0x229440d88810ef2 0x1d413a403b801a)) (q (w 0x155c1c5810c80a3 0x178431a88b880a7 0x14c428b40558bbe 0x134c1a68b7d11f6) (w 0x1b4410f871b0566 0xb32032c1d90ca2 0xdcc032827f15c2 0x206c02a8615041e))) (q (q (w 0x1d1c35e8757114a 0x129431e86a5123e 0x2161228335093e 0x25dc02a85b30c29) (w 0x275c3af8335010a 0x1af43ab86b70582 0x7416a40558c16 0x11c5aa40858036)) (q (w 0xcf44b44045808a 0x25e19c8376808f 0x1a1a04cc37312d1 0x27e0f8809d83fe) (w 0x1b5a053c8e91111 0x2e656580b586d6 0x90c039812302ed 0xb4417981f10d0a))))) (q (q (q (q (w 0x18f435282871596 0x1fec54b81e68187 0x3262ef8626818b 0x13a066c44311f9) (w 0x247c35586bd0d6e 0x33e19e8024809f 0x18201ac0350f81 0x33c42840e1913a)) (q (w 0x39e42688031086 0x12fa076cb510335 0x3a077c9770832 0x13b41fe40f381aa) (w 0xb9443088691086 0x77a07cc777128a 0x22dc080c1d1052a 0x195c03788a910aa))) (q (q (w 0x25b424b41078eee 0xf8c42b410990a2 0x2564077827709aa 0x42e3bb865702e6) (w 0x34e42f80d310c9 0x8f207cc0f910bd 0x214411183d10352 0x1ddc32b806f109a)) (q (w 0x4a63b18788821f 0x1c409ac7630c2d 0xcf44fc407190aa 0x2f120abc855117e) (w 0xaa40c5415f909a 0x5962fb87c90ec6 0x11f40b3c0071695 0xf4454489b70352)))) (q (q (q (w 0x5ee5c887b082ef 0xce410382290609 0x23045d888fb01be 0x2f24511866d07aa) (w 0x29a44428881108e 0x5a443e880b10b6 0x221a0c1c63d0d4a 0x216c44288471702)) (q (w 0x199c19c86da830b 0x64e11e81ff04ce 0x1b0c0ae827f0385 0x10f446080f90ebe) (w 0x210c54e885f093e 0x201c4c4885b10d2 0xa54324419590c2 0xcdc020826f0333))) (q (q (w 0xc343368a230672 0x215414389bf1272 0x69e09388a91046 0xde01b84a503a1) (w 0x1fc23b848b0099 0x1360dd8497107a 0x149c3068ba90d89 0x231c4f082b11502)) (q (w 0x125c1c8845b0b32 0x1d406a82690936 0x24ac37387370e8e 0x288c4bb84a5093e) (w 0x1ddc35e891f0cda 0x69c312843d0ef2 0x1ddc576810a8357 0xf72085c1270356))))))) (q (q (q (q (q (q (w 0x9c4082819100da 0x129406a804d0f1a 0x7843d7833515d6 0xa1c17a83d503ce) (w 0x202c44288471792 0x49c0b4810b10fa 0xc12082c4f5032a 0x2304039810b84de)) (q (w 0x78419c80df0cda 0x225c44f828707aa 0x21ec42586731026 0x13d40ca8127020a) (w 0x64619a804c820b 0x1d7c213878f01aa 0x1b0413889a50d86 0x23043bc828705e2))) (q (q (w 0x224c44488490c7a 0x13d4082887910ba 0x2adc518410582d2 0x195c3c487630c2e) (w 0x210c54e877701ae 0x230419c810a832b 0x17dc0c487810f26 0x6ae08881648217)) (q (w 0x1d408587630c2e 0x19b451186c100e6 0x49c0d386750c7a 0x6b608284f5032a) (w 0xbd45758b910f5d 0x6b4442884707aa 0x41427a8195024e 0x29643b1878e832b)))) (q (q (q (w 0x21241788acb01ae 0x224c31e86a509ea 0x416082819510ba 0x656138844511cd) (w 0x217a082c02d0209 0x6b64348a9d03ce 0x288a082c00d0209 0xa9c2dd4037806e)) (q (w 0x2f6c11841b1887a 0x127c15181c2836b 0x3e4460875f0d86 0x21a440388610ef2) (w 0x217c21e815d1086 0x3cc08341d1953a 0x2a2401d41079046 0x125c2b1845b021e))) (q (q (w 0x120408384ed001e 0x49c3bc89d313b2 0x288c06a866d00ea 0x1ddc57686bd0e12) (w 0xce419b809a801f 0x212c3af8ac3052a 0x3c40988970ce6 0x288c48f80730e56)) (q (w 0x41427a81d10cda 0x22041eb832c801f 0x3cc06e893f15da 0x274c3bb80d70032) (w 0x202c43e866d1446 0x79c252849f10b6 0x221443d88471792 0x13d40b4800f14d2))))) (q (q (q (q (w 0xe44209400f820a 0xcf419d849b1472 0x1b9c252849f01aa 0x1de44bb821d0ebe) (w 0xee178885d0eee 0x224c44488490d22 0x3e27a800f10f2 0x27204dcab70f1d)) (q (w 0x192c361819b01be 0xf44134826f0352 0x2a7443288c1061e 0x1b0443088691086) (w 0x18f448c806f0d4a 0x27648f872b0ac6 0x42c0bb813510a1 0x288c33a807500e2))) (q (q (w 0x158c04e81270cda 0x2bb431e891900de 0x1c648f872b0eee 0xbc406b809b084d) (w 0x1b040b488931092 0x26e00784f50c7a 0x2e5c06b87630f19 0x13d404d80711792)) (q (w 0x14b40b4800f0056 0x3e006802d020a 0x1c621a84e10a05 0xbdc32882db06a5) (w 0x13944ce409b80e2 0x27643587cb0696 0x41627888c110ad 0x23e04781ff0d1d)))) (q (q (q (w 0x1ddc48c86e70939 0x26b40cd41078c7a 0x2012085c68716d2 0x23dc24b8471139e) (w 0x5de0278886821f 0x132a0e8c87d108e 0x2d82034c9cf00d2 0x172c166810b015e)) (q (w 0x2a0430680650546 0x1d1c134826f0562 0x129424f87370d4a 0x247c4bb88c10ebe) (w 0x21840d686bd0c7a 0x217c21e8869100e 0x189427a8a9d1086 0x15ac00784b10a5a))) (q (q (w 0x2f9c146406590b6 0x25dc252892b0d6e 0x19443587790d7a 0x216c434885f087a) (w 0x6c2032c861100e 0xcdc3af410b8e6e 0x19643a380b516c6 0x18f448f826904de)) (q (w 0x208c42a8287061a 0x200c33b41b19152 0xe6c33c86d30b82 0xfbc209807300ea) (w 0x1d7c0c58337042e 0x2a0429386110c1a 0x1b9c134826f0562 0x127c49586b70e6e)))))) (q (q (q (q (q (w 0x25dc35e8777094a 0x13d40d8843d0ef2 0x3c2b584b10a5a 0x1a20f0c62500ca) (w 0x1f3c47b81e31782 0x2b2c02d81e901aa 0xa1c34d88ff11f6 0x1d1c4f88b7c83c7)) (q (w 0x1bac28b819b0d3a 0xcdc324867f0d06 0xc3c134826f066a 0x127c0f186b706f2) (w 0x211c5e4828703ce 0x202c442800106c6 0x12c429681e110fa 0x786032800f0ad6))) (q (q (w 0x22a442a804f117d 0x200c1b3885683c7 0x806178860f109a 0x209c455833701d9) (w 0x39454d875f050e 0x1a94134826f0402 0x127c35b87370eca 0x1af431e8105094a)) (q (w 0x14b427a81e30ef2 0x83e0f080650ad6 0x41b1804f108d 0x784107887d110e) (w 0x3b20f0c0650ad6 0x83e19c833704de 0x19cc143830f061a 0x1adc35284f51096)))) (q (q (q (w 0x227c43d86bd0c7a 0x1940f08813112e 0x2ac08640658a5a 0x436007851d0bd2) (w 0x147423783bf0f3d 0x194086c00f021a 0x1cc03a830480cb 0xc3447a826904de)) (q (w 0x1adc04b810a83c3 0x1960168064812f 0x21a40d8862503c5 0xffc52a410b910a) (w 0x1324510883f07e2 0x6c628389810996 0x5a40a286750f11 0x130c50b41458226))) (q (q (w 0x6c40a28143028e 0x5160b4850b0302 0x145c5be847908a1 0x60438d86f10a12) (w 0xd1c1a583d90f12 0x2b0c06b85e10626 0x514435881d0ebe 0x201c42d8843153a)) (q (w 0x3c03284b110c2 0x14b42b584f50216 0x1d7c3b182a8828b 0x78e3e4833b0312) (w 0x19d410cc7630ef9 0xf5417a833b0642 0xbd4190424d83c6 0xf5212ac111037a))))) (q (q (q (q (w 0x954126884715d6 0x6c60d8850b0226 0x195c33c807314e9 0x86c134826f05f2) (w 0x213408280e50eee 0x4cc1a5811907aa 0x125c23880fa849b 0x263406a849b0756)) (q (w 0x93408889cf05e2 0x74400780650ad6 0x3c03281450362 0x14b42b584f50216) (w 0x42e14482d680cb 0x19601680650219 0x30e08f80750185 0x25da032c00d00c9))) (q (q (w 0x43642d885f087a 0x27e40ab899d10ad 0x1d7c32c8b830232 0x30c3e441458c7a) (w 0x23d44f087dd0f9e 0x35422d893b12b2 0x1ddc32b849b0926 0x26aa061c81d0626)) (q (w 0x4e609c84c91292 0xa1c02d41578e0e 0x6c643488550fba 0x2740a2830f0a89) (w 0x6c435e86b70696 0x55a04ec63d0cb2 0x125c24d84710742 0x6c40f080d503f6)))) (q (q (q (w 0x221443488550002 0x196429188a91046 0xd141ec41458c7a 0x17c1fa41578566) (w 0x4dc1fc81630996 0x55c3e582170376 0x9bc19a837303f6 0xc3c24080010f12)) (q (w 0x13b43fc81951182 0x217c4218989021a 0x12c4430880710b6 0x1af438486b70a46) (w 0xa7c29383ec80bf 0x162c2d180111502 0x27841c787a703e6 0x15c22d846504c6))) (q (q (w 0x1ac0a184cb098a 0x231c20f84130796 0x5a406183910742 0x1ddc37387370a5a) (w 0x120421e881d0626 0x99435e870913b2 0x161c20940578ef2 0x14a454040c3880e)) (q (w 0x53c10b41638a4e 0x1204258862500ae 0x58c3bc870913b2 0x85a02bc6bd0e6e) (w 0x274100814f1536 0x4061816300ae 0x1de421e848111ce 0x3c25884ed13b2)))))))) (q (q (q (q (q (q (w 0x1cdc38486b70a46 0x1ddc37386bd0eca 0xa1c107405780ca 0x2f244238b3706f2) (w 0x1adc02b887d1016 0x14b440e86530d7a 0x276107830e80af 0x212c33988c1050e)) (q (w 0x17c02b8813112e 0x207435b8653028a 0x3c29684f50d7a 0x15e016800d00ca) (w 0x46419d82810315 0x78202fc6bd0d6e 0x15c00788850126 0x5a446888231152))) (q (q (w 0xb427a885510d2 0x74c0ea85ac8187 0x51623785a103ca 0xbc40c5c0930439) (w 0x5d20e9c1a103a3 0x514214417581be 0x6b44788bd7028b 0x15c032800f02d2)) (q (w 0x15c00781d309ea 0x502061c4f50186 0x76405e81ff0a26 0x37c06e872b066e) (w 0x247c3af826904de 0x212c339830d03c2 0x217c409889710f6 0x19400780c31136)))) (q (q (q (w 0xb400684f500ae 0x23d4028895880af 0x37c06e821080a3 0x17c2fb40c380a2) (w 0xaa45c18a750ec6 0x1ddc3af8657153a 0x216a0e9c4f500ae 0x23d44ac88070216)) (q (w 0x42e0a7898d0d86 0x26520f2c2a90c2e 0x2fac3c4850715aa 0x162c35e873710b6) (w 0x1940e983350c6e 0x1df20f9c00f00ae 0x1f540f08135826a 0xcec0f18beb0f86))) (q (q (w 0x18dc2c581f315d6 0x1af439b81d3066a 0x7920e9c05709ea 0x142c0e98111037a) (w 0x13d402b800f0962 0xc3c2cb885683a7 0x42a0f1c34b0362 0x44404382f10cc2)) (q (w 0x19640e9823503c6 0x12c435e863d0d6e 0x13d402b8065001e 0x1f240b28a748217) (w 0x25604a878882cb 0x15c27a8a9d01ae 0x35c09a821c83a7 0x1adc0b2805f1706))))) (q (q (q (q (w 0x4d63bb86570d7a 0x208c0c4836b0619 0xaa417887631152 0x4d4088818b1792) (w 0x13d402b876d03a6 0x4d6032800f0216 0x66c0f880030521 0x9bc32486830d26)) (q (w 0xc3c5b585f50692 0x210c54e886b1182 0x14b4430880710d2 0x1adc40e86530216) (w 0xe09a84f50d7a 0x59615080ad05d5 0x16c489884d1006 0x2e0c106811900be))) (q (q (w 0x195c1a5875f0eba 0x62631e86590eee 0x62408881d1010d 0x1af435b82350006) (w 0x194007810b026a 0xe7a001c4f500ae 0xbc4043400f8112 0x34016800280af)) (q (w 0x216c494885e8007 0x22c444408790ba 0x22e19d83a48113 0x7243e887d5006d) (w 0x27e45d8805f15d6 0x46c043817f0362 0x2bb435e86b70582 0x21e31e86590eee)))) (q (q (q (w 0x1554361823f0d65 0x3e4460830f0636 0x219454e886317f2 0x2184403885b10d2) (w 0x1af435b82c110ba 0x247c395881d141a 0x21e043814f0006 0x4f2085c18310f1)) (q (w 0x764328821f0566 0x2cfc0004135868a 0x132a09ecbb100d6 0x44c273414f8226) (w 0x127c2f281c282ff 0x6b4460830f179e 0x13d40c1c843153a 0x217435e86b70eae))) (q (q (w 0x2184403886910be 0x21520c4c6250006 0x10f4109418b89ea 0x6944ec84ed093e) (w 0xd8c4278847109a 0x1c24312818b0002 0x6c600186bd0e6e 0x69e44981a71109)) (q (w 0x29a414c81630c91 0x2d245d841d182d2 0x7c10381d102e6 0xcdc19c81e9038e) (w 0xc3c4998265043a 0x40d388c105e2 0x1adc0d882c1050e 0x1ddc32b86bd0e6e)))))) (q (q (q (q (w 0x19e20d8c81d0ca6 0x23042f2823f0dfe 0xd8c42583311762 0x227c43d806f0002) (w 0x6c444480a7112e 0x195c35e87570d6e 0xc40e86530eee 0x10419c808e8363)) (q (w 0x21545d889df01ba 0x49c336801909ea 0x5a4411889311ba 0x255a0e8c7770cae) (w 0x13442e285c3029a 0x10407584c11272 0x2bb435e87570086 0x3ae40e8a0d0eee))) (q (q (w 0x6a432e86c707b5 0x3ac0e9c32d00ee 0x288c4e981950032 0x21245dd854d0cda) (w 0x1af4427884d1006 0x222c32440eb8006 0x5ca0f1c1270532 0x7c10381e3027a)) (q (w 0xcdc19c81e9038e 0xc3c4998265043a 0x3ac14388c105e2 0x1af435b81d109ea) (w 0x207432987770cae 0x9bc157401f882e 0x23045d885e504d2 0x19b427a884b0662)))) (w 0x22240538897113e 0x1af43ab81b1003e 0x7e0c4856b0006 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(1,136354945515551),(3,1805962143481282566),(4,14698537099),(5,1040418382992457758),(6,33),(7,8523382166934332498065),(8,98967590600843),(9,626446022704158281875865084041),(10,16712007737),(11,37782510941178462122278938),(15,5132063719016015191466471500021791),(16,13893157015),(18,309521281802273096545536852000),(19,11806627855084101566494),(20,120410080518291),(21,1058472921126355058),(22,1892559),(23,414381195644887066),(24,954876934013198478),(25,53198971783196262018416775),(26,391236204210930851343440822302),(27,20106601917395091343323788918999220255),(29,36225235712936046026289542536762753055),(34,58830448975883),(35,562982392705581081),(37,16617317561419300461217300369379508230),(38,38385880409104717546043189541492367475),(39,37783175091530654948974624),(40,123615579906890551083130902),(41,9187519000631897063538),(42,4746383463504526401792493467656224),(43,9298276034512545062967),(44,12683968544),(45,1414162721943052317),(46,936862535705043083),(47,265742616732360733),(48,563003285909757984),(49,7018337715373481954060030612308060),(50,1117021915707818015),(52,8670956116225004118170),(55,10551947481160811274251),(56,12987070831176561827872),(60,65892287042749350055206967),(61,13892722831),(62,15089589791725851959306),(63,7379418291746131566737),(65,932325396946477086),(66,517972787932028935),(67,2765610946136041225310987101399200792125374495),(68,70730425570698803507068954),(69,32438411845661),(70,11807033199946923212832),(71,32038157726939636452900870),(72,1058466322848276615),(73,14697775127),(74,1013426476873629712),(75,8356649893145104130272396304465952),(76,20771215915288153484413060086946332697),(77,479138343840596640478122039811007288967193),(78,3568541202006524155972676135388710126116683808),(79,30829084315358019092299782),(80,8302016730051875758218),(83,8265123232001669980187),(85,139103389261938),(89,343041848662144463806124594928179883851835),(90,777461105199692869254003482673),(91,70726772624412777812230184),(92,6369444173131509922946491580030998),(94,1017933924792713330),(96,2213861508018545573910),(97,1012658830597341971164761939978),(98,74960116142571912452898846),(99,38091735754146744303198525659444054403482143244294),(100,134697892724818),(101,247613398103517349159771635746),(102,53332220125216),(103,309521281802273096545469743136),(104,9150404802557564420126),(105,7018293146508572174869041974296602),(107,3758350353),(108,916183833466578105988018880562),(112,5111721883150107700325728066469918),(113,16321753051493542756696070),(114,1135009372893020214),(115,579412160151347907671460593696),(116,3758358545),(118,51509653890049997393332488773183012898),(119,856683827031219585549185794063),(121,129208119345175),(122,468418345470001169),(123,8080511673881502826610),(124,337597330142431757359596737468186002448407),(125,1135036308512653446),(128,1193225997186932651771756305909334795612250122),(129,12214255646),(130,9297978734806208741408),(131,360331403046674449),(132,7018293133813522750213142809591839),(133,41210814492983770222041689563295121439),(134,8265069188805873319968),(135,71032915284509902316421174),(136,123707273224246),(138,15089589791726120427526),(139,9298217483321558556807),(141,981886983817388059),(142,4746623645332425819207001845456928),(148,1013412181007876112),(149,4746653355892999837050313785360439),(150,15237370936287136309265),(151,13577853090225319968822),(153,1135043456009134108),(154,3925067284006751415210772587647460635234795549),(155,707150362641645626),(156,120409946300555),(157,119860660609139),(159,7859020125214430339211),(160,13355924648407215857675),(161,8080583733674698309770),(162,70730240959116493882179698),(164,1116994972370288697),(165,1139534964230520946),(166,113652235457531251960594505),(167,14698496027),(168,2028481148540296019733353320390682),(169,1058466322848104562),(171,247617327739620400158852005917),(174,563003285842821152),(175,450642212826580781818586660874),(176,9298140911124588765262),(177,202316918300751),(178,1193225991038563485151610531389329626622017559),(179,34457485285838776661262342),(181,20771641892936388287938569776889348128),(182,8670987648569691291822),(184,1288047087694594070),(185,1288047087694594062),(186,10551785325735635435527),(187,5111677286176934997575028611407904),(188,12684034080),(189,1013429773462618136),(190,12765561280206010277919),(191,916185044938048404438043287579),(192,557129238669591904271804588063),(193,18883483799932087561058776499354868846599893535650311987019808),(194,792357796619792001923417751584),(195,4464634540573118095392),(197,16643981366),(198,5111746643765315411758913308508191),(199,18136064199188913963876374),(200,38385880404144494871252861842141110333),(201,53171574250564517535711672885842100230),(202,1855549573439946769),(203,247617327702780955207162798114),(204,2028377149487147582856308617043978),(205,93702598165047054264844328),(206,1441184320042803225),(207,65893320177534707198853134),(208,120408737988662),(209,8080493645739030790198),(210,1008919578443186230),(211,5030577385829137556430188273991711),(212,409868250168680467),(213,6490985159437698315848301188210703),(214,74961665795221622866001952),(215,37782953631507184999530530),(216,344406965935658612758640138424916101038111),(218,247613398103517354108580667426),(223,123708950945937),(225,20605062415814434980139166153430147106),(226,80273610948643),(231,98967590600871),(233,144294845125146088174376983191501622296582),(234,124804368777350),(235,13578425000093626638381),(236,14905419600110310195234),(237,1135030811692597264),(238,95117554827398),(239,960673812940915499691307376719),(240,247611886318976961277103169558),(241,4421711386238358975924283461820422),(243,544988887131815968),(247,1414163272303001611),(250,12765561280206480253002),(251,136904701190279),(252,1121524415823773900),(253,127008761045127),(254,139104932528309),(255,1823976541990764550),(257,14094114963),(258,106393737087166692446355488),(261,3578934090167539179542),(265,61147003124510512802469198710606266440),(267,307039356319764441765379637276),(268,1013395688333213712),(269,32989308600346),(270,2176968032515577339926),(271,1824012830304206920),(272,16712106153),(273,1747451636638908488),(277,1193230081073897613502191620003070664092303370),(278,931043344219167655751412285492),(280,1837523629186318408),(281,2515308503280075520234416035397666),(282,792357796619918102712984354848),(283,1062978719373975691),(284,139104932905173),(285,1769969634775760968),(286,1751918947952836614),(289,1769933346462318598),(291,1612398074918617126),(295,139103993348269),(296,63140865398124028221031242144504447048),(297,1058470170803470504),(309,14942272545964605792262),(310,450647957179610338971116322833),(314,15089702383366206349318),(316,14942425704640249831496),(318,16643981342),(320,18136064266755552825303066),(326,15053106169082507141192),(327,307045703955139225257006268448),(329,1013423729169260689),(330,14351814606019314769930),(332,14351832620417824284678),(333,86446239720617418101612558),(334,128108541395150),(340,136351656902713),(343,32040223802813787805122575),(344,37480722275694266527842348),(346,34456525915544701768908806),(349,1135044010866016371),(361,5829608020439759847454),(362,517972787932479526),(363,1825612476385536330874805383479311),(365,15052993577442018426905),(367,1139547610359275727),(369,8634062628077853401235),(370,12986944727088460570656),(373,145657469609199642671983077534381105168402),(386,136122750940485778154724214206602305159174),(388,71952335094390630085134960507564015639),(390,247611886318976968973818789919),(391,1441218405239021600),(392,36271464338120168576712728),(393,3449203),(397,109412029908202684592807978),(398,19109802622441665846501988808920391706),(399,247603725516224686323537100806),(400,15100739608),(401,94909974516707936260407322),(402,1837523629186359375),(403,109412398879115155631464527),(405,828762947891413043),(406,23575307942155871548686342),(408,113648177664786774172270688),(409,30226724537062931430776866),(415,2515288693821595278891962281033762),(416,14020088509751536082989),(421,138550948626493),(423,15100797085),(424,623978001565526999981395148832),(429,68726658138172),(430,563013182521401386),(431,1058466322848497798),(432,202324166148200),(435,517290344743233387602987361946531709526050),(441,309515236545922659105659748386),(442,921124107869225121421245808665),(445,30226244894692669781499910),(446,52174227224088951577941800193437548550),(447,30512035821975053840924863109280808301809214152731),(448,981886975428763675),(450,10067533938),(460,1468216364308684806),(472,202317387866183),(474,18438295717155610491609113),(475,129207314809039),(476,563003285037121565),(482,1008908581716049953),(483,9150296712870456139806),(486,66196436693304502038814734),(489,23575640055607891937320966),(491,12765628834200420605963),(492,1842027226665984034),(503,436892599731879950),(505,560846487607654415443412557146536387297312),(507,47521746744197034613650580761506676754),(509,1630361895557537869),(513,1012672735015357640706493792288),(521,1504253408134668358),(525,1504246261309063238),(526,1504246261309063182),(529,1058466322848129171),(530,1711502556964683836),(548,63779392602162),(555,53332488683552),(556,1058459725644046478),(560,1522266157712302098),(561,1522279352187379730),(564,13892763783),(565,120410819158130),(566,563012631691485213),(567,14698569842),(569,14161174642),(570,1058472916629209118),(571,981901281160478835),(582,9298140877039728304144),(588,1053962173465305238),(590,100955857835763100998164497),(595,1504284744283185166),(597,9335174021861546049650),(606,1558361475721682970),(608,1558295504352788506),(614,120410080493651),(615,159),(621,199018785882147),(625,118479157797546218477649944),(629,1135035763991093344),(630,12987052816778052313120),(631,29319845686869884500394006),(632,68723436552224),(634,183),(639,1121530463137849554),(641,1585320401323032608),(651,194620672491619),(652,194621209395299),(653,13288783955),(654,129208120270962),(655,15705358563),(656,15436898419),(657,15705333875),(682,13208413748962376736809),(685,13282196222757367775272),(688,9335174024061777281193),(689,1630431714076123171),(691,9298280535914895179891),(694,39216647955993635042601702099306913932),(695,37783396411922744837668895),(699,2535598340524258100388636762972194),(714,1135043460975263849),(715,563016481593188412),(716,481935193277063238),(722,1139514620849135674),(723,12322906976431257542726),(724,128652524994609),(734,37783138157505163081015310),(739,11437526317883373985814),(745,10551785325185745502233),(746,68723436412945),(756,1139539913509396685),(757,1032479775902164654429017956383),(760,13724918087124272185396),(762,1441220608355901472),(764,136905641074802),(765,15772377202),(770,16980582514),(771,14020966716625668972576),(779,1013393482733314071),(780,113652604950925601607049277),(784,136905574121529),(787,63779392733266),(788,139103993176252),(791,7870515857365382719099762496520224),(793,927841585306673206),(798,432),(800,1058459725644292241),(804,14315123789751604543522),(805,2312442301262406305528384630046738),(808,15089887040847405711394),(809,3449143),(811,3514655),(812,3547451),(813,1139547610359103688),(821,202317388062737),(822,409860003831472142),(824,38884462676264130927647717288361721888),(825,1117015865104793657),(827,14499591230488700059682),(828,32040223802813787805122570),(829,14794739135668052885538),(832,14698078355),(837,1228871),(838,711647909720096798),(840,981897974974726225),(842,9150404802563201564702),(843,1441182120080048145),(844,3187015),(848,11585118278274758623263),(850,3547447),(852,10551893412126692425745),(853,3416379),(854,13490135175),(856,129207784136843),(858,711649014735487006),(862,413),(864,3547457),(865,30790016974870),(866,2028466290842674116885172300431366),(867,3219787),(868,108207347195519275251580986),(869,1630361895557636173),(874,1035908187906162790),(876,819754099772031030),(882,30225285546889652440727562),(883,3514703),(884,24181431311140196295327758),(885,3187027),(892,120410617774219),(895,792375319070627035314632597536),(899,1116972981198831736),(905,1053922586415644778),(907,27808651491856696322809878),(915,851282596570955932),(916,1035948325114331336),(917,3416427),(918,3481963),(920,119860996128883),(921,14698496147),(925,927828391167139870),(928,8634058125027579117706),(931,3416435),(933,94906506713487256041439262),(936,120410617798861),(938,6715317436811363737627),(940,7564079388915934544008),(942,4026925088),(943,4026990624),(945,15100747921),(947,896344759403363218228358414410),(951,10551947470165694996502),(953,3357573164031870754841),(955,428),(956,53332220174368),(959,123709756645490),(961,1441184320109936669),(978,15638012054),(998,1139527814250438770),(1005,1058466322848489614),(1010,187),(1024,10551974509357457203214),(1026,819735405792378934),(1028,837749804301860922),(1032,981864992377716826),(1034,8338874179505261527154),(1038,420),(1039,355817357991690257),(1040,124255217016946),(1044,1134987379708313724),(1046,1794195),(1049,15503999111),(1050,113808983597131),(1053,616564261504849560192244039702),(1054,127008224387187),(1075,8634112177563386011744),(1081,911200039874679658851469107230),(1089,1103501769634365555),(1107,123159127916625),(1120,66524144861216),(1121,130306826453197),(1122,11678122033),(1124,196819561537571),(1126,792729753094307879),(1127,13577366647034503503951),(1132,936862535235526801),(1134,708176663915671796788658708502),(1135,8634058098081557733406),(1143,8486484160886587252763),(1144,14697947250),(1146,17594266599438),(1147,15503376519),(1149,11437499272096421175334),(1150,53332220182560),(1152,14698102898),(1154,3481959),(1157,14698070130),(1158,9298194907592080949304),(1161,10551803340134145040406),(1162,116562259992721),(1163,129207784546474),(1164,3547423),(1165,68727262240827),(1166,1013424829016227954),(1167,416),(1169,563003285842886688),(1170,424),(1171,827043686533867342118183862342),(1173,544984488548368416),(1174,100957333674368742474727496),(1176,1013423728900579470),(1177,1396182408629731366),(1178,69521278363136448215449715),(1179,29319698112917294823981078),(1180,32438948806682),(1185,542278794823679445675146977338),(1186,3514721),(1191,1008886590141939808),(1192,3383643),(1193,14295416946),(1196,17594266632214),(1197,120410416455834),(1199,68726658236496),(1200,837768498281513018),(1201,3416445),(1204,32989040082969),(1208,114363102470286),(1209,70730646787462470421659686),(1211,53332488618016),(1212,13208413755560050876454),(1214,1139547610627539144),(1215,1035930179346415677),(1216,14698586266),(1217,1139547610761756872),(1218,66528238952536),(1219,1612355193964904486),(1220,8265069188805604884512),(1221,810742502202261534),(1224,8633787858466026315806),(1227,1139539913509036205),(1229,8486340030308973068315),(1230,563016481593065532),(1231,3481969),(1236,8264979100320718872634),(1240,12987070831177366765585),(1243,12765628834750780792858),(1245,8634112154473641828406),(1246,9298275992726473170974),(1247,32989308665882),(1248,1117021357562339383),(1250,13651153631026661179442),(1252,98967590625448),(1254,68726658187306),(1255,129207314391179),(1256,1058466322848465038),(1257,436899196801646618),(1259,96723216208173269390852128),(1260,1585320401323024416),(1261,1657391190574424112),(1263,517946946456313882),(1264,203417369329699),(1266,12064621012759039246370),(1270,139104932765865),(1271,16980582581),(1272,16980082805),(1274,66527366414392),(1275,16980476085),(1276,11585073225236054728730),(1277,819742001720664094),(1280,139104932765884),(1281,1711436585058926652),(1282,116562125267079),(1283,68727262240860),(1286,3449191),(1289,116562125750471),(1295,86446239720617418101612566),(1297,409860003831472150),(1298,139103992914077),(1299,139104596959389),(1301,16710967353),(1302,136905574105288),(1304,86445058993852977741291542),(1310,129207314784410),(1311,1121523315976298665),(1315,129207314800794),(1316,1657393389530579024),(1321,563003285842837578),(1322,127007620407462),(1323,16980541613),(1324,8043600154838469697559),(1325,1765440743427858438),(1326,1441220603993653277),(1328,7505387856700126030729720984199195),(1331,1630371791766306890),(1332,8043708259925788049435),(1333,30225396254380090508771338),(1337,139104597393612),(1338,10551803340134145040398),(1340,1139539913509298381),(1341,1657384043413250121),(1343,126457931743432),(1344,1657384043480358991),(1345,123705595469969),(1348,104576031409769848825667615),(1351,623989487689222115993114116126),(1354,124806650757288),(1355,1116992773749678110),(1356,68727262240828),(1357,1441220604195176480),(1358,1116994974383554617),(1360,9150593980134220038176),(1361,1693419988130259000),(1363,1843281),(1366,139104932765880),(1367,123313975794438577060413468),(1371,15100780689),(1372,247604330274300416515931127814),(1374,1121530463070601422),(1377,3758489632),(1378,1720455),(1381,11437499272096421175318),(1383,15089999657227509891106),(1385,139104932503705),(1388,927840490828922958),(1389,1612355193965133894),(1390,136904701657257),(1391,981870484633411611),(1393,136901546647657),(1394,8265123242997524987979),(1395,1008905284121591904),(1398,3514715),(1401,1098995421160906905),(1403,15101173963),(1404,1666466566462398514),(1408,1441184869798633497),(1416,369),(1421,581655),(1422,1666466560019808338),(1423,1058470171944280203),(1425,8670956117324985655441),(1427,252569993078367505851036745734),(1430,129207314800787),(1435,53330340937759),(1436,1139547610627612876),(1437,1139539912234213546),(1439,792729752825872427),(1440,309514329630138465305336471574),(1441,16711065657),(1442,468418345470132256),(1446,921139219441970303187357696050),(1447,1666456664415027250),(1450,58830449360938),(1451,16712106041),(1454,108211921663782136115421222),(1458,139103993151661),(1459,136904701657289),(1461,282280554242631612774928891936),(1462,13289054361),(1463,15503794326),(1466,15503401095),(1470,111838108835827811588194388),(1472,11806479223651947700256),(1475,792356586586802898517040226336),(1478,94904698711896048877920306),(1479,139104932561077),(1480,15100780697),(1484,12765628834200420999194),(1485,68726725247035),(1487,136904767873081),(1494,32438814507037),(1496,517946396431958042),(1499,4026794001),(1501,8043618185727237677083),(1507,1053955570891857998),(1508,1117005969499996217),(1509,6368939089060312379133258705018920),(1510,9298212975316300472413),(1511,113648177664765879021682744),(1512,708177872841491411418101317646),(1516,9298140900131283918875),(1518,136904634335349),(1526,702645112874147868),(1527,1612345298024603689),(1532,8634112156672665083962),(1534,6979977264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2401217 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5414c807302e5 0x37c3af83370c92 0x78405a826904de 0x41b18855061a) (w 0x21a441188a9110a 0x18f432c87770cae 0x4f61b1885481d7 0x16240a782251762)) (q (w 0x21a4075816d07d6 0x84a075c56b0a42 0x62639b849f094a 0x218435e810d0ef2) (w 0x15ac312885b087a 0xc431801f01d6 0x1e242198b2283a3 0x1af439b81950b6a))) (q (q (w 0x5b41f585810b16 0x1484431854d03a2 0x746001801f01d6 0x9bc06f8337164d) (w 0x784187893304d2 0x205c42782871182 0x1af435b887f1146 0x84a0f2c81d0ca6)) (q (w 0x1de44ec84ed093e 0x84a0f8c163087a 0x127c25281970666 0x230418781e7066e) (w 0x7c443e88471792 0xd8c0f2854d1192 0x3ac2b586250002 0x1cdc38486b7003e)))) (q (q (q (w 0x74440e8a0d0d7a 0xd8c0b641f38006 0x44c52342018a42 0x8464278bb1041f) (w 0x9362da8433076d 0x89410082110a9a 0xfac2c085890b16 0x74435e873703e6)) (q (w 0xc00f80eb0a42 0x162c19285b483a3 0x178c19a863907b2 0x230418785df0bca) (w 0x41b1884b0662 0x153444b881310f6 0x1adc00f80eb1132 0x74435e87570e6e))) (q (q (w 0x162c12641f38006 0x1cdc0f983eb0b02 0x74444c86bd0a9a 0x7c001852101d6) (w 0x3ae0d38868803f 0x7c31280871085 0x31c14a8050810f 0x1b2c1cb82230462)) (q (w 0x9a413781410a66 0x127c2a68515038e 0x27640f289791256 0x6c40b1843d0ef2) (w 0x42c07584ed010e 0x1af439b870909ea 0x247c395881d141a 0x2172043c003003e))))) (q (q (q (q (w 0x218440388690306 0x3ae35e87570d6e 0x8a419686970609 0x37c06e8bb1044e) (w 0x237442a81270cda 0x22a44118893116e 0x195c35e86b702d2 0x6a4196410b8eee)) (q (w 0x1d04218803d0796 0xe440c1c06b082e 0x26ec0cf8adb010a 0x214442788031092) (w 0x65440e8a0d02d2 0x13d431280eb0216 0x7c35e8087082e 0x8a419640858006))) (q (q (w 0x1540f18bb102e6 0xcdc0e380df01ba 0xb34134826f03ce 0x2304178830f1266) (w 0x42c0ca8085050e 0x21c20b84f501d6 0x195c35e86b70c4a 0x7c40e86530eee)) (q (w 0x117411140858006 0xe4c36581a9047a 0x22457281411512 0x22243bb8aed10f6) (w 0x21e44b88131136 0x60c1b1867301ad 0xe4401180870002 0x226456d866d12f2)))) (q (q (q (w 0x226c42f8813113e 0x2144338889014e 0x247c395881d141a 0x85a042c003003e) (w 0x155424f8269026a 0x13b436588c1061e 0x216c08688431312 0x21a4432886317f2)) (q (w 0x1c2435b8861100e 0x21e40e8a0d0d7a 0x1b2c27480c30e09 0x2764240805f0282) (w 0x221455088550a2a 0x1c2441188b1116e 0x8c06340898d7a 0x504365826904de))) (q (q (w 0x10f44ec8bfd15b6 0x21344dd897909da 0x1af43848851108e 0x28342a688c90e56) (w 0x145406c40c7903a 0x1560f380d500aa 0x31c14382f1059a 0x21c04481e50a9a)) (q (w 0x2834329862509ea 0x247c395881d0626 0x2142588003003e 0xab44f28398810f) (w 0x2f3c252802304d2 0x25e42aa88c1061e 0x210c54e81ad0d92 0x21a4432886317f2)))))) (q (q (q (q (q (w 0x1d5c35b8861100e 0x22640e8a0d0d7a 0x116c26283df14e5 0xa1c2e485cd0bbe) (w 0x22c445b88550a2a 0x272063c81d0626 0x213c14388c105e2 0x1af435b88a3102e)) (q (w 0xdea04ec81d0ca6 0x25dc23c84a50d96 0x105c219891511fa 0x3ac46c800081d7) (w 0x25e456d83910046 0x214442687871376 0x1af40ca891f0e56 0xc40e8a0d013a))) (q (q (w 0xbc402a821c81d7 0x2742a680eb050e 0x105c27a8089018e 0x20741898a0d010e) (w 0x1560428003003e 0x5fc56d8b1b12b1 0x226c42f889f1132 0x1cac042805510ce)) (q (w 0x207448f8a0d0626 0x4f200fc003003e 0x1bfc0cc4055809e 0xc8c19b83390082) (w 0x13d40828857061e 0x22ac4138bd11446 0x1adc0b4889517b2 0x194c3bb86570d7a)))) (q (q (q (w 0x21631e8659103a 0x2421180911011 0x2261b1884a810f 0x127c25283670c29) (w 0x261439b87570eca 0x218c2a685e10d7a 0x2184403886910d6 0x2404880fa818f)) (q (w 0x221c0428b2d02da 0x1af4384873703e2 0x15ac29088b3117e 0x13c0c54085818e) (w 0x13c42440eb9152 0x12941b3410b9116 0xbc44c2884d1006 0x27439b876509ba))) (q (q (w 0xcf435e856f0ebe 0x21407584f50bc2 0x15ac00f8003018e 0x40c38088810b) (w 0x22842f0854d067a 0x21442f889f1132 0x146a042c01f0006 0xbc436185cd01aa)) (q (w 0xe4427a8857050e 0x22fc45c851515b6 0x20741898a0d1166 0x163453d828c8113) (w 0x22dc50180eb8806 0x1cdc45488231162 0x5aa086c6bd0eca 0x17d431585971036))))) (q (q (q (q (w 0x2a6c106810d0bc2 0x1d94044833d09e2 0xc06386bd0d6e 0x32a044c085003e) (w 0xd0410686cb08fa 0x1d7c4ce85f5029a 0x1d5c3b28a0d0e56 0xcf427886270d6e)) (q (w 0x178435e881d123e 0x225c44f88991142 0x219c44d885f1026 0xc00f80850112) (w 0x49c2648892803f 0xa2c14182eb0226 0x22a431385c908b6 0x21640e83131046))) (q (q (w 0x22611382490ae9 0x18dc2c58aa70b71 0x62a063c33506d6 0x22a4063875d016a) (w 0x196435e873710d2 0x1f72063c56b0c7a 0x35c3c1879b156e 0x1af435b8869018e)) (q (w 0x6402181fe818f 0xc544ac817316aa 0x1d4c5a6828b062e 0xcdc19c865103b2) (w 0x207418987770cae 0xf2c0a788928087 0x121c1758a6102fa 0x2d341ba828b0b86)))) (q (q (q (w 0xf643b187530f7a 0x21413882ab0f36 0x22a45f780430eba 0x2bb435e86b71046) (w 0x20741898a0d0eee 0x9bc02140858a2a 0x1454042875f1586 0x247c39580c7116e)) (q (w 0x208c4588869117e 0x21600f80031152 0x31e3eb8b910f6d 0xcfa065c6171595) (w 0xdac4ed85bb0496 0x4362a682f905f6 0x43409ac9f1179d 0x1af43ab8737066a))) (q (q (w 0x218c042880710c2 0x4a209ec56b0006 0x1d7c3ae814904e2 0x276c2c88ab88253) (w 0xbc417c82fb06d6 0x201c43086bd0e6e 0x1b2401181350252 0x4f44328bf912f2)) (q (w 0x7c4318129066a 0x283435e8757010a 0x1eda09ac003103a 0xbf43da87a3021a) (w 0x5365c887d6827b 0x2e443e187d50219 0x4f62b5813d029a 0x35c0a6cab70f29))))))) (q (q (q (q (q (q (w 0x177c551414f8fae 0x1af43ab814f0c6a 0x8620a7c33b066a 0x53a0b5cb9101ae) (w 0x1af439b833b027a 0x22c1578a74827b 0xd820a7c7770cae 0x2adc5f6416d8b16)) (q (w 0x9c4134877b029e 0xbec17e82f90f6a 0x5fe138821882fb 0x10400c828b011d) (w 0x29d402d81c9047e 0x1ddc32b808b1226 0x5fa0c1c63d0cb2 0x1d740be81831722))) (q (q (w 0x2142b5813d0ebe 0x4f609a801f0006 0x2b6c0bec02314b5 0x14544bc81878cee) (w 0x25fc3ec87c30faa 0xbec178881d141a 0xcec17e83211722 0x14ca0c5c339066e)) (q (w 0x25e428a867702fa 0x1f0c3ea854d04de 0x18ea0bec97f0fb2 0x2a8c2ef850702da) (w 0x5f406b814d0a9a 0x1af43ab87370196 0xcd440e8a0d0ca6 0x2b0c19c83370676)))) (q (q (q (w 0xcec0c5816b0316 0x25e404481868197 0x1ed43d187b70a2a 0x25e445140898f72) (w 0x413182eb03d2 0x724112806b0516 0x22c53a805b0306 0x1ddc32b817f0232)) (q (w 0x18f432c881d141a 0x9943af82fb05f2 0xbec0448b910eba 0x1d7418782f905fa) (w 0x4d409e80cb0ebe 0x1af435b8085003e 0x247c395881d141a 0x35c0ed405b8006))) (q (q (w 0x1af439b834b021a 0x15ac41388ab1166 0xc3c27a88568113 0x1adc042801f0112) (w 0x22602d80030d7a 0x22ac17882fb1571 0xce419b8023104e 0x163c2da40cb90d6)) (q (w 0xecc118410d87f6 0x243455183d90906 0x1d5c19b80cb1586 0x209c455886b0d7a) (w 0x22e428a8adb12f2 0x32e40e8a0d1166 0xbe417d82691571 0x32c3af875d061e))))) (q (q (q (q (w 0x25e456d8023021a 0x165404488b90a2a 0x16c45988ab104e 0x1adc39b8a0d0e56) (w 0xc35e881d123e 0x15ac02a4023810a 0x15643480011152 0x8c42a783b10a65)) (q (w 0x2a6420186cb0bce 0x22dc2c6851506b6 0x2414396820d00aa 0x2494278875f133e) (w 0x208c4588869067a 0x7a419540559152 0xe4422d8987138a 0x5240788b6d092e))) (q (q (w 0xc4c30a82e7153a 0x20742a68757141a 0x16e2f088630d7a 0x60c09984f50221) (w 0xcf43af82f10c4a 0x18ac2c684f100aa 0xcf42f086bd0eca 0xc00f805500b6)) (q (w 0xa0c175401f8046 0x8e4ac89bf015a 0x15621e837f13b1 0xc3c5e782ad0385) (w 0x13d44218a9d1182 0x201c430828f093e 0x1adc42e886310d2 0xc00f86bd0eae)))) (q (q (q (w 0x18dc30c863480b7 0x217c0948085866a 0x1af439b875700b6 0x2f64001886910c6) (w 0x22627a8bba80b7 0x78c065c1eb1265 0x91419b831701be 0x2304178830f043a)) (q (w 0x1af435b8127101e 0x2234044881d0ca6 0xc02d81271126 0x44c00f890080b7) (w 0xab4119405b80b6 0x27d45e7826f04d2 0x210c54e88c10ebe 0x7c35e875709ea))) (q (q (w 0x218c434880710c2 0x111407a40898006 0x24544b8838e81e3 0x19443a9822c81eb) (w 0x9bc1348304821b 0x35a094c30d00e6 0x8943cd8939058a 0xe741c78b3b08b2)) (q (w 0xc22099c0d50936 0x18f406b806d052a 0x2084009413592b2 0xc401e87590e0e) (w 0x208c234832d01ea 0x6ec44287cd00d6 0x4cc28f81350f36 0x1ef43e68129110a)))))) (q (q (q (q (q (w 0x37406f806b0fba 0x19b402f877301aa 0x224c27a885512b2 0xc4548823117e) (w 0x4e044805b003e 0x22643db87630f29 0x21445cc88468267 0x254c1c7413d9092)) (q (w 0x1b40c94149873a 0x213c01b888c80db 0x1c240f88163102e 0x6d20a6c6bd0e6e) (w 0x1d7c561849f094a 0x21f4405828f13a6 0x53443f88791792 0x5ae0d5884a829b))) (q (q (w 0x1cdc35480850265 0x36c3bb86570eae 0x1af435b830f12b2 0x5b4042887e82db) (w 0x1cdc35b816b061e 0x195c0b986bd0eae 0x10f401d40858eee 0xee3bb8aed1512)) (q (w 0x202c13783d70609 0x91401d887910fa 0x116c09e88c1061e 0x1af435b8385102a) (w 0x5cc00c80d515da 0x147c4ac87770cae 0x13d4042814d0ad6 0x224009801f0006)))) (q (q (q (w 0x2474283403b80b6 0x11644a980f4810b 0x53606a8795027b 0x2b6c2898a790295) (w 0xe441ce8195029a 0x207450686bd0936 0x1ddc32b817300d6 0x15b20a5c95901aa)) (q (w 0xcd4205840d0376 0x245401887d70f6e 0x1e5402f80db061e 0x1af435b8169109e) (w 0xf41eb8810829b 0x1c6432e851900ee 0x87c11d845b08e6 0xa3c24f84a5092e))) (q (q (w 0xfe40a68adb0a4a 0x126424d838f0722 0x1ddc576841708d2 0x64035881d141a) (w 0x2ac35e819501aa 0x4c00f814b0a3e 0x5cc4ac803b0112 0xc27a87770cae)) (q (w 0x4d4099403d80b6 0x228c40b884f01b6 0x1ddc32b817312b2 0x216042884a80ef) (w 0xb2419680411271 0x149404280dd026a 0x126c1c8898715b6 0x232400c80d5082e))))) (q (q (q (q (w 0x1ddc32b81730a9a 0x1dc40e8a0d12b2 0xc01d84f5007a 0x4c044805b003e) (w 0xdc28588a08077 0x225441388ab110e 0x19c01c838e806f 0xdc48a80a3014a)) (q (w 0x1efc3ce89530376 0x36c13287df00da 0x215c082805f01ba 0x6435b80d509ea) (w 0x19b435e895900d6 0xec4558827112a 0x22402d801f0026 0x7c04989588027))) (q (q (w 0x1d7a009c01300b6 0x49c27a88550502 0x4c434833d1126 0x7640f6826a806f) (w 0x21741a4826f16d6 0xc3c430880710c6 0x2eec4608b8105e2 0xe635e86b70bea)) (q (w 0xc3c30b8b910695 0x201c42e884301f2 0x4c31286bd0d6e 0x86c17d815e8077) (w 0xcf40828a9b1702 0x17d42b580730076 0x5cc4ac86bd0d6e 0x195c00f80370072)))) (q (q (q (w 0x189400184f50eee 0x57442f403b8026 0xf842168433123a 0xe7442e8953071e) (w 0x38a01ec0d50936 0xbf440180ad0082 0x2a6c5c089bf0436 0xec0c2803d067a)) (q (w 0x25640b9806b0032 0x1ddc35b86570072 0x189400184f50d7a 0xde01b801f0026) (w 0x6a426084d902cd 0x2bb403983d1136e 0x1ddc32b81730032 0x192c166403992b2))) (q (q (w 0x32c324403b8b8e 0xec06f8295056a 0xba01dc1250242 0x2474284405b89aa) (w 0x1eac02d885f037a 0xe406a80db030a 0xd2c1a4803b12b2 0x210c54e85f5061e)) (q (w 0x201c434886310ba 0x8d440e865310c2 0x189400186bd0d6e 0x7c27a80370026) (w 0x2eec0938b868073 0xcb41fb88488077 0x72c05680410032 0x26fc10d81730502)))))))) (q (q (q (q (q (q (q (w 0x3fc01d826d12b2 0xe419e8a9b0552 0x1adc11a87770cae 0xdc00986250d7a) (w 0x14a4315401389ea 0x2c416b40378a56 0x4a01cc6c311ea 0x2564089801f1202)) (q (w 0x4e009801f0126 0x35400fc1490935 0x1c5a01dcbd902e2 0x19e26a8b41106a) (w 0x1af43bc818912ed 0xe0c200821280db 0x4e0068012810b 0x187c17381790c69))) (q (q (w 0x93c4e440898026 0x1cc42ce853b0b06 0x2243018601071e 0x226009855f0aba) (w 0x1d7c051c3350c51 0x188c41e838f05ce 0x4c044861b0c02 0x211c09687368113)) (q (w 0x1e32052c12f0f0e 0x9c42d4878f0b32 0xe4435e87370b76 0x18042a587310157) (w 0x292056c0130c3e 0x1cc03a8363060a 0x1e041e881270dd2 0x1e243c7878d0f26)))) (q (q (q (w 0x231413782690b52 0x2b41738b4501e2 0x169c3c640a58a96 0x35c37385a90f1e) (w 0x1cc41c887771586 0x188c30d860105ce 0x5a40448671014a 0x207a044c013114e)) (q (w 0x29c3c888a1067a 0x1232052c85f10f6 0x195c3738161093a 0x224052877712ee) (w 0x6443d74089914e 0x1dcc4ef80d50f9e 0x29a4052ca2300be 0x1a440b4843d10b6))) (q (q (w 0x29c27a8632814f 0x6409440a78112 0x212c0f080ad8cda 0x21ec44484f50163) (w 0x29c42f8813112e 0x32e03a8128814f 0x225c43d80b11111 0x1eaa058c85f1026)) (q (w 0x169406a80db009a 0x1b9c4d4837f02e2 0x26243bb89770cae 0x2184403885d1086) (w 0xfbc27440f182d2 0x12040b780f98e0a 0x23f44bb81e10186 0x48c093880f1116))))) (q (q (q (q (w 0x2722061c3811776 0x4a442889f7045e 0x14fc4f08a8904c6 0x125c24d858b08b6) (w 0x1d406a82650b6a 0x1cdc576831300d6 0x20743368a2317fa 0x157c2a586bd0eee)) (q (w 0x416588816281ff 0x13452c40ff81fe 0x7843e8833501aa 0x203c424805f13be) (w 0x3c4061810501fe 0x13d431281690abe 0x1d7c051852281ff 0x28e27a80f1147e))) (q (q (w 0x38c24b80a91105 0x2784094804b01aa 0x125c039807508b6 0x195c18980d502e6) (w 0x1ddc40e88fd12b2 0xfe405180c3020a 0x186c1738601071e 0x20f431280ff0c46)) (q (w 0x4c04480a709ea 0x29a405288468097 0x5a4025887910b6 0x2c41b4808909ea) (w 0xde2025c4f502d2 0xa1c350408984de 0x10f432c885b110e 0x28e31986910c7a)))) (q (q (q (w 0x29642e815d10d5 0x215c5ec80ad12b1 0x12f2053c895104e 0x354384849712a2) (w 0x49c26a8b410a06 0x37c17481e2815b 0x7843af826f04d2 0x203c42489df061a)) (q (w 0x414053833d015a 0x2b444340a7814a 0x28c05280a710f2 0x28e02584f50162) (w 0x249a053c43d10b5 0x8ec1d983bb1492 0x58403040ad8d8e 0x38e053843d110e))) (q (q (w 0x18ba044c2ed0111 0x8f439281d903ae 0x3c6090860704d6 0x13ba03ac07502e9) (w 0x1d407880d301e6 0x267c4b1806f0112 0x1c2c360891912a2 0x140c38a87090e1e)) (q (w 0x21ac42d884309aa 0x34e2968861100e 0x126c22d83910165 0x35407988b9092e) (w 0x221c0ae81691446 0x38c30580d302ba 0x203c0f040b38c0a 0x223a069c85d1116)))))) (q (q (q (q (q (w 0x182c06980f3019e 0x2124445880f0026 0x2cc43c889510ba 0x13d400980a30c0a) (w 0x3cc067889a8167 0x225c44488a11446 0x1814059885f1026 0x2ce009860b0146)) (q (w 0x2e7a021c5150085 0x257c54c8a9b0a96 0x89446640d3867a 0xc3419182cb04ca) (w 0x209c0008287063a 0x16c42b88871156 0x194c336812700d6 0x38e31e8659103a))) (q (q (w 0xc4411c83af1269 0x256406a80db092e 0xb944ec8481014a 0x210c4c480a700aa) (w 0x2184403885d10b6 0x195c35e87090c16 0x1b1202ac7770dce 0x106c4f080a9075e)) (q (w 0xe4422d8477126a 0x41411c849b092e 0x1b9c07784d1087a 0x2074189877715da) (w 0x4c2b580e3024e 0x288c336801901aa 0xce4020831e8153 0x27e45d880dd066e)))) (q (q (q (w 0x21f440588470112 0x19b409380190152 0x196435e86b71446 0x30c0b940a98c7a) (w 0x21e442480750252 0x42c407888b0d22 0x2a4061c7770cae 0x13d4059801300aa)) (q (w 0x16c44340a98ad6 0x574302886a81c7 0x4a2077c85d014e 0x6442b88ab104e) (w 0x49c511866d002e 0x3bc093860501c6 0x35409484a6802f 0x1ddc0f080df0dce))) (q (q (w 0x222c34888791092 0x2a40778017101e 0x4a200bc4f50026 0x2bb40848563020a) (w 0x288c00c80d50eee 0x10c4fc40a98cda 0x202c42388810112 0x16c054887f10fa)) (q (w 0x1af435b860b024e 0x362021c63d0cb2 0x1b2c06a83110a9e 0x78406d85150902) (w 0x30c47e8977050e 0x222c34888791092 0x154021888d101e 0x247c50683130e56))))) (q (q (q (q (w 0x2cc009860b103a 0x294a021c01709ea 0x1814435892308c6 0x1bc03a80070dda) (w 0x1ddc1e886570352 0x201c42d884310ca 0x18c0378100800f 0x215c44388ab104e)) (q (w 0x16c32b8aed1172 0x5a425587771446 0x1e00381270a3e 0x223c06784ab1129) (w 0x3bc003880f1116 0x182c00b851f0086 0x2c427a80b30026 0x168c56c400789ea))) (q (q (w 0x228200bcb8f0c6e 0xe44ac4043819e 0x229402788b88073 0x1cdc1f9875c80ab) (w 0x116c41d405b8d7a 0x151c24980d503d2 0x18e2ae83a116de 0x187c11085a50e4d)) (q (w 0x260c3008a010b3e 0xcc4e4406f871e 0x56c0aa880904c2 0x16143998b65028e) (w 0x28f4314823713ee 0x18c037859d07ca 0x1ba019c5130a46 0xf9c404406f8bd2)))) (q (q (q (w 0x2a626484cb08e2 0x1a1413f82e90335 0x37414a82430c92 0x44c0b9895900e6) (w 0x2d9c037897d0152 0x994134803303f6 0x4044807500b6 0x1e2435b86570ca6)) (q (w 0x41c35e8777103a 0x201c42d8843014e 0x1c27a860b10c2 0xce009852d02d2) (w 0x16e138812d012d 0x167c30f81590e4d 0x28044c08465091e 0x1ce1c789830c02))) (q (q (w 0x138a054c5e916ce 0xa0c1ec867705b6 0x46410580c1126e 0x7dc54a40b184de) (w 0x289434080b383aa 0x60c3e4810f139e 0x3064f785230ad6 0xcd41ab87550045)) (q (w 0x1b644be85a30c6e 0x2a451f8b6710a2 0x9bc00089ef0182 0x211c4268803012e) (w 0x4c35e852d0c16 0x177c22d84fe8183 0x30e28985c90b9a 0x1d4094827502e5))))))) (q (q (q (q (q (q (w 0x2782071c7770cae 0x38c375800508c2 0x120427487010e0a 0xfe4082877913b2) (w 0x18942588b6712fa 0x30c02f86bd0e12 0x1640e8313050e 0x2b644be8357002d)) (q (w 0x289a00bca3f16ce 0x1f3c00080170c06 0xa1c06180a9000a 0x207418980c100be) (w 0x4c00384f50066 0x2a042978b7c800b 0xf6415884130de2 0x1e0c19b8339042e))) (q (q (w 0xb9c2ef875f1586 0xe3c2b08221075e 0x15ac4cb85e90db2 0x1adc29086250962) (w 0xc4c3bb86e70e6e 0x200c426884f103a 0x1c244ec89ef0472 0x116c58e40178d7a)) (q (w 0x30653f8033945a 0x8c4188807d00a1 0x1b2c0a080c1075e 0x120400b88511376) (w 0x200c0d289d90002 0x182c423884d1086 0x207418986bd0e12 0x55c06d8038802f)))) (q (q (q (w 0xc2c3af8ac30f56 0xebc4b0856105ce 0x12c403789970bd2 0x27644f7880710c2) (w 0xe600986bd0e12 0x85c18881150ba5 0x1b2c06083af0462 0x120401c886517f2)) (q (w 0x262403a89d90002 0x182c430880710b6 0x1af438486250962 0x207418987770cae) (w 0x148448f872b002e 0x4c00384f5000a 0x23ec51585348073 0x194c0e381cd102e))) (q (q (w 0x3e2028c81d141a 0x276409480e30902 0x1af438481050ef2 0x1ddc32b807500be) (w 0x1f631284b100df 0xc2c3af83b50f5d 0x27bc56c856105ce 0x17c3e78a250bd2)) (q (w 0x29cc46186308183 0x17242e685df08b6 0x30444085150187 0xa1c028807d10fe) (w 0x207418980170072 0x13d4003891f0e56 0x1600980050a42 0x2b1434086f903a9))))) (q (q (q (q (w 0xaea00bc465092e 0x63a00bc01703f2 0x7540898081167e 0x2c43e481390996) (w 0x99413480d5017e 0x14ec1a8849b0926 0xf9415d854b0a7a 0x5c1c4838d07f2)) (q (w 0xcf4401884d0c16 0x1e1c291884310ae 0x211c401863300b6 0x5e305852d1086) (w 0xe658f882d01f5 0xb8c07e813f07e9 0xe3c2328497098e 0x2a6c5a1862a80fb))) (q (q (w 0x1d0c39c86c112c6 0xcf415d854b119e 0x11c440240818b1a 0x1f41c680808163) (w 0xe4428818d0346 0x400b8b6703f6 0x215c319805b0f0e 0x182c42388431006)) (q (w 0x13d42968005000e 0x23da00bc1690026 0x44c09b895901aa 0xee43e5806300d2) (w 0x148c28984b110d6 0x14ec310821c80b7 0x116c24b849301aa 0xa1c2e485cd0bbe)))) (q (q (q (w 0x1f6289881d0626 0x16e03e805b10b5 0x21944af83bb0ab5 0x7ec05687230072) (w 0x2244ec800109ba 0x21ac4c480a700e2 0x14b4258860b10c2 0x1af439b87090d6e)) (q (w 0x1402d87770dce 0xe600b8013000e 0x13c02dc82700dd 0x1f6258856b020a) (w 0x1adc03780d300a9 0x209a037c43d0d7a 0x7240e6881b139a 0xe403e806f0103))) (q (q (w 0x1c00280170962 0xccc06940398026 0x13c454d84dd05d2 0x202c443804f00c2) (w 0x1adc01c887d10b6 0x4c00280170d7a 0x26fc0898068802f 0xbfc2578283075e)) (q (w 0x1a9c37a809b10a2 0x83406987c904d2 0x13c403884dd015a 0x18cc19e83b900c2) (w 0x200c42b81a501ca 0x182c423884d1086 0x1cdc38486b70962 0xe63bb86e70d7a)))))) (q (q (q (q (q (w 0x1a624080990621 0x1a41d787290acd 0x2624038808913b2 0x182c430880710d6) (w 0xe435e87090d6e 0x1adc069804e80df 0x10f4082805b0d7a 0x16e01c84b100de)) (q (w 0x184278808901d5 0x202c443804f00df 0x16c43f887d10b6 0x1af439b86b70072) (w 0x4c00280170073 0x3da00bc4f5000e 0x23c426481370176 0x16e23784b11216))) (q (q (w 0xf3404081630251 0x1ddc39b865700ea 0x1474302846f0d7a 0x221c067888080fb) (w 0x16c03e887d1016 0x68405e86050a3a 0x5c27a80070c16 0x71c04f405b8026)) (q (w 0x1dfc029407d8412 0x1f4168405388de 0x1f61438acb023e 0x173204cc06b0535) (w 0x299c18c83cb099a 0x44c42789bb06ba 0x110404289768137 0x104120808e810b)))) (q (q (q (w 0x277c5d880dd0392 0x129406640198032 0x27e19a821a811f 0x212053c68b12e5) (w 0x20a042c6bd0e6e 0x21aa041c9d1165a 0x2b642e87891362 0x80a05dc73b151d)) (q (w 0x2d3c35840bf88e2 0xfc426284cb08b6 0x115a066c0bf0d6a 0x1c6413c821f08f6) (w 0x26f44e285c90a2e 0xc4c3f987fb09da 0x25143fe8071103a 0x116c55e40d38eee))) (q (q (w 0x3ae2e485cd0bbe 0x1fa43fa82871322 0x24b2078c81d0626 0x1fbc46f81df0d32) (w 0x3de3f987770dce 0x1de41e388f10289 0x177c4c885c881f3 0x4ec0168a2d0fea)) (q (w 0x33207dc81d0626 0x1fec03687f516ea 0x207418987ed0fe6 0x1b6312856b0e76) (w 0xa1c56580d501b1 0x283431e86a51322 0x11b2066c81d0626 0x1f041a187ef00f2))))) (q (q (q (q (w 0x366130800080f3 0x207ec6410001 0x2c7c00040ff8526 0x24604880008203) (w 0x2082c2370001 0x21c000400f801e 0x9a415681d88003 0x18541878085043e)) (q (w 0x127c25283790112 0x27d435b8757001a 0x15343f987e10d7a 0x1fd41608a970c4a) (w 0x15ac00987f10ff6 0xcf4006875e810b 0x1fa454b80850ffa 0x21626780130582))) (q (q (w 0x9bc13483370219 0x1af4460875f0eae 0x2adc3e0408785e2 0x1d7c083c68d0676) (w 0x2141608109952e 0x133c00680130fd2 0x42e00c8172810b 0x188c30f8af90539)) (q (w 0x1f6c06c8588821b 0x8e41c7813b07d6 0x21406cc52114f2 0x4560428605021f) (w 0x47e3f4800510bd 0x36c4a786ad0f65 0x225c03981e1105a 0x142f481010182)))) (q (q (q (w 0x2140288521000e 0x125c57c822080a3 0x2e44f780d51316 0x1fcc3f8873b05a6) (w 0x1d1c355856b00a2 0x21431e86a5123e 0x47c1438521049e 0x340428605022a)) (q (w 0x4ec32d4051899e 0x306173810c8173 0x36e29585250b91 0x1fa404a843f0939) (w 0x1e9430d409590b6 0x116c22485df145a 0xb9c56580d5092e 0x8e404a8287021a))) (q (q (w 0x1a9448c8051099e 0xc4c3bb86e70c7a 0x340878085103a 0xcca028c0850c0a) (w 0x1ec05280f508f2 0xd1c3c4800101fa 0x2cdc56180d70f96 0x21ac430880714ba)) (q (w 0x74a080c6bd0d6e 0x29442e84450882 0x2564089803f148e 0x15ac16381ed11ea) (w 0x43e20b8863100e 0x116c29b8ae30891 0x35424d84970722 0x283431e86a505a2))))))))) (q (q (q (q (q (q (q (w 0x11e41884115903a 0x110407e80f51246 0x294056885d0886 0x25640358113148e) (w 0x43c08a82c511ea 0x5c08082e705de 0x217c430860b0fd2 0x1444358777128a)) (q (w 0x3d62678863010a 0x37c32482990215 0x2b0c10e8245066e 0x36c31e8919166e) (w 0x406143881d0626 0xb1c0f6829912b1 0x1d7419c81150c92 0x40417382e9016a))) (q (q (w 0x209c45088b30112 0xc4c06d804f0ffa 0x18f440e86b70cb2 0x144042856b0d7a) (w 0xd7a07ac0f5050e 0x3d2085c3eb022e 0xc8207ac00d099e 0x28c406b81bd05de)) (q (w 0x125c22780d50f12 0x159c244850b0a0e 0x1ddc32b813b145a 0xbbc06b410f90ba) (w 0x6fc5c887890f56 0x1484085810e822b 0x43e028808501ea 0x1eac13881c10f11)))) (q (q (q (w 0x6041a589690eba 0x47e42d81178a16 0x3d402887e9021e 0x2f6400c8958821f) (w 0x36c02787fd17a2 0x18f440e89190626 0x1442b5810b050e 0x76a00cc10f0a42)) (q (w 0x17c18687df04e2 0x13c3fe8827110e 0x6440e831301b6 0x1442b5810f050e) (w 0xc8200cc4cf01ea 0x6cc0db834b12d2 0x3400c40f58a16 0x44c4a181508033))) (q (q (w 0x54c048834b0f96 0x21ac43088070002 0x6028801907d6 0x9440d783cb03e9) (w 0x110c2208607085a 0x57449184d50866 0x4056885d00f6 0x218440380190c16)) (q (w 0x21ac3bb894515da 0x1adc044876500a2 0x3ba000c0850d7a 0x217c3f480010bf6) (w 0x20a2000c019010a 0x1f7c00484230122 0xa02048c7fd00be 0x91c04140ef841e))))) (q (q (q (q (w 0xb0c07787f5004e 0xdc10682e91796 0x24419e84f11536 0x1adc2b5810b0a26) (w 0x18f432c86bd0eca 0x1e72041c81d141a 0x256409a80d5027a 0x22ac5e88bd900d6)) (q (w 0x6402887fd104e 0x14da087c63d1232 0xcb42d7801d803a 0xfc4778bb70aee) (w 0x207450688f50502 0x1d9419e803709e2 0x1af435b8a9b05d2 0xfc07087f0807f))) (q (q (w 0x72c16182c5050a 0xdc10682e91796 0x43c19e84f11536 0x182c2b584170106) (w 0x1adc000801900a2 0x18f432c86bd0eca 0x7443f4001810a 0x15dc0f0832d0b5e)) (q (w 0x13c440e8a0d0baa 0x23d41748765006e 0x1adc54d82810246 0xb0c0e5833d0d7a) (w 0xba45e58285058a 0x13c4106863d0cb2 0x1d9401b86b71536 0x1fc200ec33d0d7a)))) (q (q (q (w 0x42fd80070176 0x17ea000c01900a2 0x26401e403f8032 0x287a01ec6171722) (w 0x246400c803d022a 0x47c028886b0c7a 0x402887e9007e 0xcf40778a9a807b)) (q (w 0x1af435b80510122 0x784443403f807a 0x24c00e88271156 0x214305856b007e) (w 0xfe01e801900a2 0x11c01387630f41 0x14401f87fd067a 0xf435e86b70002))) (q (q (w 0x49c0bd8ade807f 0xcf40238a9b0502 0x435e86b7021e 0x221c03a81288107) (w 0x7441388ab17a2 0x144305856b0106 0x21431e89190032 0x1e8200cc03f007a)) (q (w 0xcf402380271506 0xfc00c87fd00f2 0x14435e86b7007a 0x600684cf0002) (w 0x662de806b00cd 0x207418980db02ed 0xed4580401d850e 0x1adc3fe87bf05de)))))) (q (q (q (q (q (w 0x133c3f440278d7a 0x1fc201fc065007b 0xb40004051818a 0x1f04036804c80cf) (w 0xcd419d83c701aa 0x14434686c301a6 0x27ec3f887ed01a2 0x14b42b582c10ff6)) (q (w 0x133c143800100ca 0xfe0008067007e 0x27ec3f4810701a1 0x403282c10ff6) (w 0x3b201fc03f099e 0xce419b8207038e 0x1a943af8ac311f6 0x207418980db0c7a))) (q (q (w 0x3401f404d850e 0x1942678474807f 0x201fc03f0002 0x12032c03f0152) (w 0x1fa2002c001005a 0x42968005009a 0x140fe898a80d7 0x2b74127806b05ce)) (q (w 0x1ca002c03f0002 0x18e000803f00c6 0x50c0148b650165 0x16741f2810513ee) (w 0x144c01f800100c6 0x28a035c0050053 0x295a036c001005a 0x1ce41e838f0c02)))) (q (q (q (w 0x1b203ac9ed071d 0xbbc026407980d6 0x14b456987a10107 0x157c00a804c810b) (w 0x289401a40918a5a 0x1f840428091152a 0x1e43f487ef0fe6 0xfc000800500d6)) (q (w 0x1b40148064800b 0x18a002c0050fe2 0x401f80a90a26 0x18e41e8074806b) (w 0x1600684cf0009 0x73c12980a10a91 0x4656e89ef0022 0x245c4fb8add1391))) (q (q (w 0x93c05480110b3a 0x180452a838e8023 0x188c1108507042a 0x4c41ac40658abe) (w 0x19451e86290052 0x144f78011152a 0xd2014c03f0002 0xa60148b6507ca)) (q (w 0x18a01ac9ef1529 0x18e000803f0052 0x157c31182e70ebd 0xd40318629066a) (w 0x401f80050022 0x1cc01f4011801a 0xa600880290002 0x440148af716c9))))) (q (q (q (q (w 0x5c3f44005800a 0xa61e2801190be 0x228201ac4cf0021 0x13c05a8827012e) (w 0x13432c831301b6 0x1af431e881d003a 0xecc493401d850e 0x72027c6df0462)) (q (w 0x14b430580350ad6 0x401f800500ce 0x45c3f4401d801a 0x20c190403590b6) (w 0x18e28581bd0a5a 0x196418980db0169 0x18f440e804d0eba 0xd4031834b050e))) (q (q (w 0x14000852d0ad6 0x342678067003a 0x7602d885e800b 0x204c44b80cb10f5) (w 0x74079805b11ea 0x142b5800b00ce 0xaa005c4cf0002 0x401f800b00a6)) (q (w 0x332000c00d000a 0x1fd43f48a970a9a 0x416080130ff6 0x1400080f0800b) (w 0x11a41d380208017 0x2ce45098492803b 0x20b440440218ea2 0x4aa015c01d0012)))) (q (q (q (w 0xd6000845b08e2 0x1b540e2806f0e25 0x1cdc35b8829129e 0x84416803f8d7a) (w 0xac14380db006a 0x440e8313003a 0x30a015c009000a 0xc4c005801710ce)) (q (w 0x40148287103a 0xf3c23e8aae806b 0x1d9c5cd80e30b9a 0x13ac450887b10ce) (w 0xb0401c805f1026 0x36c258891f0e56 0x440e8313050e 0x1c42a780688073))) (q (q (w 0x21cc03087790112 0x1fc43f087ed0ffa 0x1c2435b80390fea 0x1430586bd0e6e) (w 0xc4c14380db006a 0x1540008029103a 0x40158029006a 0x1d7c0e18ac28053)) (q (w 0x189c161827f08ba 0xe442ef82d50b92 0x4ec1c68731145a 0x201c40e83130172) (w 0x21945fc886310c2 0xae312885d0002 0x294533807b1069 0x217c015886b015a))))))) (q (q (q (q (q (q (w 0x1af43848bf910ca 0x14000891f0e56 0x49c18e402b8052 0x36c40d8101111e) (w 0xd640e8313050e 0xa1c28a8bdd0b91 0xf4a01cc81d0626 0x2ec409a80dd01be)) (q (w 0x2234477876f1002 0x36c31e89190072 0xd440e8313050e 0x435e86b70112) (w 0x203c25c8bb080a7 0x14c0e489e109b6 0x1af435b8089006a 0x247c395881d0626))) (q (q (w 0xe444d40358002 0x105c09d80351132 0xa400280fb0002 0x16000802b050e) (w 0xa400280070015 0x22c2002c4cf001a 0xcdc18f400b813a 0x71c0f680af04d2)) (q (w 0x23ec5658ac30ebe 0xa1c06d863d0d4a 0x1adc044881d0626 0x32453940298d7a) (w 0xae264895b08b6 0x256406a82c9014d 0x44c01e80358002 0xc4c5fc80c30056)))) (q (q (q (w 0x252015c001103a 0x24643f480130472 0xe63bb86e70c7a 0x1eac3c482ef01d1) (w 0xac01c81b70372 0x29aa015c0050a16 0x9a43724039868e 0xe43af875d05d2)) (q (w 0x21ac1ae8a670092 0x2fe443280890056 0x1af435b886110c6 0xae000891f0e56) (w 0x43fb82df0025 0x266a029c4cf000a 0xbbc3db80771722 0x14c28a804d0fea))) (q (q (w 0x1427b82c1099e 0x16a4541861680c7 0x17c18681e10fb2 0x1eda032c7f71102) (w 0x1dc4cd82ef037a 0x19428a804d0fea 0xa1c06d84f70582 0x40e6881d0626)) (q (w 0x1ee40ce87d880cf 0x13417787b680d3 0x6dc0d980690a2a 0x142c061806300ce) (w 0x207418986bd0d6e 0xac14380050002 0xbbc02f80c680c7 0xc82033c04d0fea))))) (q (q (q (q (w 0x232034c027008e 0x1d8c1a5875f16ae 0x1af435b82c11722 0x1b600989bc80d7) (w 0x17242ef806b00d1 0xa1c40e83130a2a 0x18c02a800500ce 0xae267802b0002)) (q (w 0x145402680c10015 0x207418982870582 0x28b2034c0eb00c7 0x1ae2e485df0276) (w 0x1ac01a81150235 0x2fe440e83130026 0x14015803d0002 0x16c402c863a806b))) (q (q (w 0x177c1158041083a 0x17342e4847f08be 0x207418987770dce 0x163c2c8858b0636) (w 0x247c39583d10ae6 0x107423e832480b3 0x11402089b70982 0x16413f86e50ca2)) (q (w 0xc6c1e885730b22 0x2bb4373803510b6 0x201c48f872b0eee 0x21945fc886310c2) (w 0x1adc044802b10ba 0x1e2201ac0010d7a 0x216c07f8039176e 0x299c19383cb0092)))) (q (q (q (w 0x22401a886b06ba 0x218c5fc886510ba 0x1cac35e86b710c2 0xac0028001123e) (w 0x1fbc0df874a806b 0x1ac16080130d2a 0x133c03380530a2a 0x2074189863d0cb2)) (q (w 0xd4143802b000a 0x1724035806c8073 0x207418980670a2a 0x14015828700aa) (w 0x133c01a80010072 0x10640d80648073 0x2af416080130211 0x17342e4845b0bbe))) (q (q (w 0xa1c06d804100c6 0xd401c881d0626 0x16a2020c001000a 0x27044eb811d156e) (w 0x435e86b70582 0xd3c173811c808b 0xa1c0228001021a 0xe62022c81d0626)) (q (w 0xa40f683b30282 0xbc44bc8adb13ea 0x19ec34c874f169a 0x247c3958a0d0c92) (w 0x1af435b808901b6 0x207418985150b9a 0xa619c8337050e 0x724407831b1015)))))) (q (q (q (q (q (w 0x1adc187827c8093 0x2c02480290d7a 0x1a448f872b0582 0xa1c40e8313008a) (w 0xac01a80390c4a 0x2e0208169000a 0x2c00280f50081 0x6c03e4005801a)) (q (w 0xc01e400b8246 0xb4008401b800a 0xa62678011800a 0x404a838d12f9) (w 0x148c5b3802d099e 0x1ddc373863d1232 0xa400d80050002 0xc2678a968037))) (q (q (w 0xe296804d0582 0x2fc09c81dd15cd 0x17c3d987d313de 0xa6177804b002e) (w 0x2a0404b836b1719 0x187c2ef85c90e6e 0x1f843f687f70fe2 0xb400a854b0052)) (q (w 0x196435e8b671066 0xa1c40e83130c7a 0x14b402682f105ce 0xc000852315ba) (w 0x5626780050036 0x116c26280ab0925 0x10cc2ef854b0892 0x187c311876315ee)))) (q (q (q (w 0x2d9c190838f0a0e 0xb455682870a46 0xc00a82ef0002 0x14b400d804d05ce) (w 0x47a00ac00d000a 0xd2c212401b805a 0xbbc3d58b910c3e 0x42014c86b05ce)) (q (w 0x5400287e90036 0x23d400589588023 0x18f4352828705a2 0x2c48d87fc8017) (w 0x112422d849701aa 0xb9c143861f0bbe 0x4402a8003009a 0x400a80050a5a))) (q (q (w 0xf2001c00d099e 0xc30280058026 0x115c24185f08017 0xeec4af4011940e) (w 0x441b9844311fa 0x941a38acf0ea6 0x201c42f80050c16 0xa406b401190c2)) (q (w 0x21942c68ab70f12 0x435e876510d6 0x1af435b80890022 0x1430580250696) (w 0x21940018861100e 0x1fa4005886b0002 0x182c012834b069e 0x1adc0448011000a))))) (q (q (q (q (w 0x218440380030d7a 0x4432800b10d6 0x15340434005801a 0x1fd43fd87e10fe6) (w 0x143128013099e 0x3da005c00d0006 0x1fb439d819701f2 0xb424f83371586)) (q (w 0x1fec3f087f3011e 0x1fdc02880d1152e 0x4c00280010fe2 0xc160800b0a5a) (w 0x1812005c00d099e 0x16a005c00b0006 0x133c3fe4011805a 0x1adc02b8a9b002b))) (q (q (w 0x400580050d7a 0x2bca00dc00d0026 0x3e00785f908d6 0x6ec02e807f007d) (w 0xe342468915140a 0xec09a802f0712 0x2f45ec889517a2 0x246428f80030582)) (q (w 0x1f7c45588270c7a 0x140b4802700be 0x1a012c0010016 0xc1608025017a) (w 0x14da012c0010a3e 0x16bc45681ed072a 0x137433c837d016e 0x1841348577019e)))) (q (q (q (w 0x283431e86590102 0xcf401b84f1103a 0x2a6c17682e90eca 0x48c014c6bd0d6e) (w 0x9419e8a9b0502 0x6c30580050006 0x400586bd0d6e 0x2d72012c00b002a)) (q (w 0x16bc38d88ad0586 0x15dc1ec80cf03de 0x18f432c80810052 0xdc278881d141a) (w 0x2a6c1748765067a 0x182c01286bd0d6e 0xc002800b0036 0x5400880258002))) (q (q (w 0x13c5e340118016 0x1ee43cb88fd001e 0x13842d88bcd0fb2 0x33c27284dd09aa) (w 0x1845db857707b2 0x1b9c278860b0102 0x1af43b280370eee 0x11c3af82e9067a)) (w 0x6c000800b0006 0x14008833d004a 0x1f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15772106807),(1,12483190839),(2,12482723895),(3,8265123243002826063903),(4,14698537099),(5,139103254822967),(6,33),(7,1008908577622384672),(9,16644522015),(11,67707446794710361238143007),(12,4198768307423682060053040760872982),(13,136354475753527),(14,1695879),(15,113813144911986),(16,9335174026261807382735),(17,19109822904841900322993826641530314778),(19,76168156491464247265910816),(22,1892559),(24,954876934013198478),(25,111834825828845832211685474),(27,208915598712892),(33,41875225424116135733048814007486791712),(35,562982392705581081),(47,265742616732360733),(48,563003285909757984),(61,13892722831),(69,32438411845661),(77,4126130629480051173269579957498389705605431323),(79,103907808591898),(88,8080624263870979031094),(103,309521281802273096545469743136),(108,9335174026812301369459),(114,1135009372893020214),(115,579412160151347907671460593696),(126,129206509478033),(127,123708951314577),(129,12214255646),(132,74961702670682175689719838),(133,1135036313882026191),(136,123707273224246),(157,119860660609139),(167,2150183023828508639873210566041629),(178,1193225991038563485151610531389329626622017559),(208,120408737988662),(258,106393737087166692446355488),(393,3449203),(597,9335174021861546049650),(615,159),(634,183),(655,15705358563),(656,15436898419),(757,1032479775902164654429017956383),(770,16980582514),(821,202317388062737),(862,413),(917,3416427),(942,4026925088),(943,4026990624),(1010,187),(1038,420),(1167,416),(1176,1013423728900579470),(1196,17594266632214),(1245,8634112154473641828406),(1247,32989308665882),(1280,139104932765884),(1286,3449191),(1297,409860003831472150),(1315,129207314800794),(1480,15100780697),(1494,32438814507037),(1527,1612345298024603689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2401217 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x204c44b80431135 0x2c0028003001e 0x3400d860b0002 0x4c26781088017) (w 0x3e00582c1000a 0x33a008c0030c0a 0x1f7c3ec87d50f86 0x14001805f1722)) (q (w 0x44007860b0016 0x1fcc067400b8002 0x563fe87f70fc2 0xdc3dc87a3019d) (w 0x2c013833d008e 0x182c00a86bd0eca 0xc0028011001e 0x600684cf0002))) (q (q (w 0x4c00084f50fcd 0x13540304003899e 0x210c42588571092 0x44c04f40058002) (w 0x1ec0188a471402 0x162c112866b0f0e 0x42c1f585810b12 0x2c06c80048017)) (q (w 0x210c42586bd0e6e 0x13d429080030002 0x7405880208017 0xc00580010012) (w 0x4ec01984968013 0x244248a2301aa 0x207418989bb1086 0x43f3800b0006)))) (q (q (q (w 0x26c5f780228013 0x215c00280e5067a 0x213440187e70012 0x210c42789bb10a2) (w 0x20741898a0d0002 0x133c005891f0e56 0xc302800589ea 0x81407e801e8013)) (q (w 0x13542f580d50e16 0x140d088490032 0x215c19e87e71096 0x39c00088430012) (w 0x215c00280030c16 0x133c27a80010012 0x53a001c00d005a 0x1d7c11f826f0542))) (q (q (w 0xcec045875d137e 0x210c2b580058232 0xc08887c9109a 0x13d400081030002) (w 0x16bc2994009801a 0x24c41e583910ae6 0x9c43c380ff00f6 0x247c5d68a0d0e56)) (q (w 0x1f244278515103a 0x39c42b400b8222 0x147c009860b0956 0x2442188510016) (w 0x408180010006 0xe016800d09ea 0x1e3f381a1000d 0x43f380171095))))) (q (q (w 0x1a004c4f50006 0x2427a80030002 0x9bc0b24003899e 0x2eb44ac89bf0ebe) (w 0x1f2400281190676 0x200c42681110fce 0x13d400180011086 0x3f2800d099e)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h55 h56 h59 h61 h95 h96 h97 h107 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2401217 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3982 u23 23),(R u1 Z8 1),(R u1 Z8 1)⟩,Z967,(R u34 Z1916 34),Z3003⟩,⟨⟨Z332,Z4109,Z332,Z332⟩,Z1241,(R u34 Z2128 34),Z3496⟩,⟨Z593,Z1424,(R Z2458 u64 64),Z3742⟩,⟨(R u95 Z767 95),(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3898⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4012,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1011 82),(R Z1984 u55 55),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z402,Z4140,Z402,Z402⟩,(R u18 Z1290 18),Z2236,Z3577⟩,⟨Z631,(R (R Z1471 u31 31) u61 61),(R (R Z2538 u97 97) u114 114),Z3789⟩,⟨(R u32 Z791 32),(R u107 Z1780 107),Z2789,Z3919⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4033 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R u56 Z2025 56),Z3318⟩,⟨(R u65 Z449 65),Z1341,(R Z2302 u61 61),Z3619⟩,⟨Z660,Z1509,(R (R Z2641 u119 119) u123 123),Z3831⟩,⟨Z821,(R u98 Z1829 98),Z2921,Z3940⟩⟩,⟨⟨⟨Z277,Z4057,Z277,Z277⟩,(R u95 Z1169 95),(R Z2086 u43 43),Z3390⟩,⟨(R Z534 u43 43),Z1381,Z2343,Z3680⟩,⟨(R Z720 u110 110),(R u127 (R u95 Z1595 95) 127),Z2693,Z3866⟩,⟨(R u82 Z906 82),Z1881,Z2966,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3986,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),(R u98 Z1932 98),(R Z3017 u114 114)⟩,⟨⟨Z336,Z4124,Z336,Z336⟩,Z1251,(R u98 Z2151 98),Z3517⟩,⟨(R Z613 u108 108),Z1436,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3758⟩,⟨Z779,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1043,(R (R Z2005 u111 111) u119 119),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,(R u18 Z1302 18),Z2242,Z3589⟩,⟨Z637,(R u95 Z1476 95),(R u34 (R u18 Z2560 18) 34),Z3801⟩,⟨Z795,Z1791,(R (R Z2802 u114 114) u120 120),Z3923⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4040,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),Z2041,Z3323⟩,⟨Z486,Z1355,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3635⟩,⟨Z667,(R u32 Z1515 32),(R (R Z2646 u119 119) u123 123),Z3837⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1850 u108 108),(R (R Z2934 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4063,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u56 (R u32 Z1197 32) 56),(R u107 Z2094 107),Z3456⟩,⟨Z543,(R u32 Z1395 32),Z2354,Z3688⟩,⟨Z724,(R (R u95 Z1600 95) u96 96),(R (R Z2699 u114 114) u120 120),Z3875⟩,⟨Z917,Z1888,Z2972,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R u98 Z1944 98),Z3091⟩,⟨⟨Z345,Z4130,Z345,Z345⟩,Z1260,(R u107 Z2211 107),Z3525⟩,⟨(R Z617 u108 108),(R Z1443 u96 96),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3762⟩,⟨(R u32 Z783 32),Z1746,(R u56 Z2757 56),Z3909⟩⟩,⟨⟨⟨Z172,(R Z4022 u23 23),Z172,Z172⟩,Z1058,(R (R Z2010 u111 111) u119 119),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4156,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),Z2276,Z3596⟩,⟨Z648,Z1490,Z2598,Z3813⟩,⟨Z805,(R u34 Z1800 34),(R u56 Z2875 56),Z3930⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4045,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1108 82),Z2052,Z3328⟩,⟨(R Z509 u66 66),(R (R Z1367 u31 31) u59 59),Z2330,Z3642⟩,⟨Z694,Z1535,(R u56 Z2654 56),Z3848⟩,⟨(R u82 (R u65 Z862 65) 82),Z1866,Z2947,Z3951⟩⟩,⟨⟨⟨Z309,Z4093,Z309,Z309⟩,(R u56 (R u32 Z1202 32) 56),(R u107 Z2103 107),Z3464⟩,⟨(R u107 Z548 107),(R u32 Z1401 32),(R u63 Z2396 63),Z3706⟩,⟨(R Z747 u31 31),(R u32 Z1623 32),Z2719,Z3882⟩,⟨(R Z940 u23 23),Z1898,Z2989,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4006,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1007 82),Z1962,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z391,Z4135,Z391,Z391⟩,Z1280,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3564⟩,⟨Z621,Z1464,Z2512,Z3773⟩,⟨(R u32 Z787 32),(R Z1768 u43 43),(R u56 Z2768 56),Z3915⟩⟩,⟨⟨⟨Z185,(R Z4028 u23 23),Z185,Z185⟩,Z1069,Z2016,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4161,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1328 82),Z2294,Z3615⟩,⟨Z653,(R u32 Z1502 32),(R (R Z2620 u55 55) u59 59),Z3827⟩,⟨Z812,(R u34 Z1811 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3935⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4051,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),(R Z2063 u120 120),Z3339⟩,⟨Z517,(R u95 Z1372 95),Z2335,Z3661⟩,⟨Z703,(R Z1547 u96 96),(R u56 Z2665 56),Z3860⟩,⟨(R u18 (R Z900 u2 2) 18),Z1874,(R (R Z2961 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨Z328,Z4104,Z328,Z328⟩,(R (R Z1234 u96 96) u120 120),Z2117,Z3489⟩,⟨(R u107 Z557 107),(R u32 Z1407 32),Z2446,Z3733⟩,⟨Z751,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨Z961,Z1905,Z2994,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3983,(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,(R u34 Z1917 34),Z3004⟩,⟨⟨Z333,Z4111,Z333,Z333⟩,Z1242,(R u34 Z2131 34),Z3498⟩,⟨Z594,Z1428,(R Z2459 u64 64),Z3745⟩,⟨(R Z772 u111 111),(R u34 Z1719 34),(R (R Z2748 u119 119) u125 125),Z3899⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4013,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1021,Z1985,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z403,Z4141,Z403,Z403⟩,(R u18 Z1293 18),Z2239,Z3578⟩,⟨Z632,(R (R Z1473 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3794⟩,⟨Z792,(R u107 Z1781 107),Z2799,Z3920⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4034,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),(R u56 Z2028 56),Z3319⟩,⟨(R u65 Z450 65),Z1343,Z2320,Z3620⟩,⟨Z663,Z1510,(R (R Z2642 u119 119) u123 123),Z3832⟩,⟨(R Z824 u96 96),(R u98 Z1837 98),Z2922,Z3941⟩⟩,⟨⟨⟨Z281,Z4059,Z281,Z281⟩,(R Z1178 u119 119),(R Z2088 u43 43),Z3424⟩,⟨(R Z536 u43 43),(R u95 Z1384 95),Z2344,Z3682⟩,⟨(R Z721 u110 110),(R u127 (R u95 Z1597 95) 127),(R (R Z2694 u114 114) u120 120),Z3868⟩,⟨(R u82 Z907 82),Z1882,Z2968,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),(R u98 Z1937 98),Z3071⟩,⟨⟨Z341,Z4125,Z341,Z341⟩,Z1254,(R u98 Z2152 98),Z3519⟩,⟨(R Z614 u108 108),Z1440,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3759⟩,⟨(R u32 Z780 32),(R u98 Z1736 98),Z2753,Z3904⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4017 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1044 u23 23),(R Z2006 u111 111),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4151,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1303 18),Z2243,Z3591⟩,⟨Z643,Z1478,(R u34 (R u18 Z2561 18) 34),Z3803⟩,⟨(R u32 Z796 32),(R u107 Z1792 107),(R (R Z2805 u114 114) u120 120),Z3924⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4041,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1094 18),Z2042,Z3324⟩,⟨Z492,(R (R Z1363 u31 31) u59 59),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3637⟩,⟨Z668,(R u32 Z1516 32),Z2647,Z3840⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R (R Z2935 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨Z300,Z4064,Z300,Z300⟩,(R u56 Z1198 56),Z2096,Z3460⟩,⟨Z544,Z1398,(R u63 Z2385 63),Z3697⟩,⟨Z725,(R u32 Z1617 32),Z2700,Z3877⟩,⟨Z926,Z1892,Z2977,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),(R u98 Z1950 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z346,Z4131,Z346,Z346⟩,Z1265,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3553⟩,⟨Z618,(R Z1445 u96 96),Z2488,Z3763⟩,⟨Z784,Z1752,Z2762,Z3910⟩⟩,⟨⟨⟨Z173,(R Z4024 u23 23),Z173,Z173⟩,Z1059,Z2011,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4157,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1319 82),Z2281,Z3602⟩,⟨Z650,(R Z1498 u125 125),(R (R Z2615 u55 55) u59 59),Z3816⟩,⟨Z807,(R u34 Z1801 34),(R u56 Z2878 56),Z3931⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4047,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z2055,Z3333⟩,⟨(R Z510 u66 66),(R u95 Z1368 95),Z2331,Z3644⟩,⟨Z695,Z1536,Z2655,Z3849⟩,⟨(R u82 (R u65 Z864 65) 82),Z1867,Z2948,Z3952⟩⟩,⟨⟨⟨Z315,Z4097,Z315,Z315⟩,Z1211,(R u107 Z2106 107),Z3465⟩,⟨(R u107 Z551 107),Z1403,(R u63 Z2398 63),Z3725⟩,⟨(R Z748 u31 31),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨Z950,(R Z1900 u97 97),Z2990,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1008 82),(R Z1979 u55 55),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z398,Z4136,Z398,Z398⟩,Z1282,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3572⟩,⟨Z622,(R Z1468 u31 31),Z2513,Z3774⟩,⟨Z788,(R Z1770 u43 43),Z2778,Z3916⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4029 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1070,(R u56 Z2017 56),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4165,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),(R Z2297 u61 61),Z3616⟩,⟨Z654,(R u32 Z1503 32),Z2623,Z3828⟩,⟨Z814,(R u34 Z1813 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3937⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4053,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),Z2064,Z3341⟩,⟨Z518,(R u95 Z1373 95),Z2339,Z3663⟩,⟨Z705,(R Z1548 u96 96),Z2671,Z3861⟩,⟨(R u82 Z901 82),Z1875,(R Z2962 u123 123),Z3958⟩⟩,⟨⟨⟨Z329,Z4105,Z329,Z329⟩,Z1235,(R u34 Z2119 34),Z3491⟩,⟨(R u107 Z558 107),(R u32 Z1412 32),Z2448,Z3735⟩,⟨(R u95 Z753 95),(R u34 (R u1 Z1663 1) 34),Z2732,Z3895⟩,⟨Z962,(R u34 Z1906 34),Z2995,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3984,(R u1 Z15 1),(R u1 Z15 1)⟩,Z970,(R u34 Z1918 34),(R Z3015 u114 114)⟩,⟨⟨Z334,Z4112,Z334,Z334⟩,Z1247,(R u34 Z2132 34),Z3500⟩,⟨Z597,Z1429,(R Z2460 u64 64),Z3749⟩,⟨Z777,(R u34 Z1720 34),(R (R Z2750 u119 119) u125 125),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4014,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1023,Z1988,Z3177⟩,⟨⟨Z404,Z4143,Z404,Z404⟩,(R u18 Z1297 18),Z2240,Z3579⟩,⟨Z633,(R u95 Z1474 95),(R u34 (R u18 Z2551 18) 34),Z3799⟩,⟨(R u32 Z793 32),(R u107 Z1789 107),(R (R Z2800 u114 114) u120 120),Z3921⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4036,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),(R u56 Z2031 56),Z3320⟩,⟨(R u65 Z452 65),Z1344,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3632⟩,⟨Z664,(R u32 Z1512 32),(R Z2644 u123 123),Z3833⟩,⟨Z830,(R u98 Z1838 98),Z2932,Z3942⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,Z1182,(R u107 Z2091 107),Z3427⟩,⟨Z539,(R Z1391 u123 123),Z2345,Z3684⟩,⟨(R Z722 u110 110),(R u127 (R u95 Z1598 95) 127),(R (R Z2695 u114 114) u120 120),Z3873⟩,⟨(R u82 Z910 82),Z1886,Z2969,(R Z3963 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z981 18),(R u98 Z1938 98),Z3085⟩,⟨⟨Z342,Z4127,Z342,Z342⟩,Z1256,(R u98 Z2163 98),Z3521⟩,⟨(R Z615 u108 108),(R Z1441 u96 96),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3760⟩,⟨Z781,(R u98 Z1739 98),(R u56 Z2755 56),Z3906⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4018 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1046 u23 23),(R (R Z2008 u111 111) u119 119),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4153,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1306 18),(R Z2245 u43 43),Z3593⟩,⟨Z645,(R u95 Z1484 95),Z2594,Z3806⟩,⟨(R u32 Z797 32),(R Z1795 u97 97),(R u56 Z2871 56),Z3926⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4042,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1103 82),Z2044,Z3325⟩,⟨Z497,(R (R Z1364 u31 31) u59 59),(R (R Z2327 u110 110) u125 125),Z3639⟩,⟨Z670,Z1525,(R u56 Z2652 56),Z3841⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,(R (R Z2938 u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨Z302,Z4083,Z302,Z302⟩,(R u32 Z1199 32),Z2100,Z3462⟩,⟨(R u107 Z545 107),(R u32 Z1399 32),(R u63 Z2390 63),Z3703⟩,⟨Z726,(R u32 Z1618 32),Z2706,Z3880⟩,⟨Z937,Z1893,Z2978,Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4000,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z998 82),(R Z1955 u110 110),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z347,Z4132,Z347,Z347⟩,Z1271,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3559⟩,⟨Z619,Z1452,Z2499,Z3764⟩,⟨(R u32 Z785 32),Z1756,Z2763,Z3912⟩⟩,⟨⟨⟨Z175,(R Z4025 u23 23),Z175,Z175⟩,Z1064,Z2013,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4159,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1323 82),Z2283,Z3613⟩,⟨Z651,Z1500,(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨Z808,(R u34 Z1802 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3932⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4048,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),(R Z2058 u120 120),Z3335⟩,⟨Z512,Z1369,Z2332,Z3649⟩,⟨Z700,Z1545,Z2656,Z3854⟩,⟨(R u82 (R u65 Z866 65) 82),Z1868,(R (R Z2959 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨Z318,Z4099,Z318,Z318⟩,Z1214,Z2109,Z3467⟩,⟨(R u107 Z554 107),Z1404,(R u63 Z2402 63),Z3726⟩,⟨(R Z749 u31 31),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨Z952,(R Z1901 u97 97),Z2991,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4008,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1009 82),(R Z1982 u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z400,Z4138,Z400,Z400⟩,Z1286,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3574⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),Z2525,Z3784⟩,⟨(R u32 Z789 32),(R u107 Z1777 107),Z2787,Z3917⟩⟩,⟨⟨⟨Z194,(R Z4031 u23 23),Z194,Z194⟩,Z1074,(R u56 Z2019 56),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4166,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),(R Z2299 u61 61),Z3617⟩,⟨Z657,(R u32 Z1504 32),Z2624,Z3829⟩,⟨Z816,(R u98 Z1826 98),Z2912,Z3938⟩⟩,⟨⟨⟨Z244,Z4055,Z244,Z244⟩,(R u95 Z1157 95),Z2070,Z3384⟩,⟨Z524,Z1375,Z2341,Z3665⟩,⟨Z718,(R u127 (R u95 Z1592 95) 127),Z2681,Z3862⟩,⟨(R u82 Z902 82),Z1877,(R (R Z2964 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨Z330,Z4106,Z330,Z330⟩,Z1236,(R u34 Z2122 34),Z3493⟩,⟨Z559,(R u32 Z1413 32),Z2453,Z3739⟩,⟨(R u95 Z756 95),(R u34 (R u1 Z1666 1) 34),Z2736,Z3896⟩,⟨Z963,(R u34 Z1910 34),Z2997,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3985,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z971 18),(R u34 Z1922 34),(R Z3016 u114 114)⟩,⟨⟨Z335,Z4113,Z335,Z335⟩,Z1248,(R u34 Z2134 34),Z3505⟩,⟨Z599,Z1430,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3756⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),(R Z2751 u125 125),Z3901⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4015,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1032,Z1997,Z3194⟩,⟨⟨Z405,Z4147,Z405,Z405⟩,(R u18 Z1299 18),Z2241,Z3582⟩,⟨Z634,(R u95 Z1475 95),(R u34 (R u18 Z2557 18) 34),Z3800⟩,⟨(R u32 Z794 32),(R u107 Z1790 107),(R (R Z2801 u114 114) u120 120),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4038,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1088 18),Z2039,Z3321⟩,⟨Z469,Z1349,(R (R Z2324 u110 110) u111 111),Z3633⟩,⟨Z665,(R u32 Z1513 32),(R (R Z2645 u119 119) u123 123),Z3835⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),(R (R Z2933 u59 59) u61 61),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z288,Z4062,Z288,Z288⟩,(R u32 Z1196 32),(R u107 Z2093 107),Z3445⟩,⟨(R u107 Z542 107),Z1394,Z2351,Z3686⟩,⟨(R Z723 u110 110),(R u127 (R u95 Z1599 95) 127),(R (R Z2696 u114 114) u120 120),Z3874⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1887,Z2971,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3997,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),(R u98 Z1943 98),Z3087⟩,⟨⟨Z344,Z4128,Z344,Z344⟩,Z1259,(R (R Z2166 u108 108) u110 110),Z3524⟩,⟨(R Z616 u108 108),(R Z1442 u96 96),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3761⟩,⟨Z782,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u56 Z2756 56),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4020 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,(R (R Z2009 u111 111) u119 119),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4155,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1311,(R Z2247 u43 43),Z3595⟩,⟨Z646,(R u95 Z1487 95),Z2597,Z3810⟩,⟨Z804,Z1799,(R u56 Z2872 56),Z3928⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4044,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),Z2046,Z3327⟩,⟨Z498,(R (R Z1366 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨Z671,Z1533,(R u56 Z2653 56),Z3847⟩,⟨(R u82 (R u65 Z859 65) 82),Z1855,Z2946,Z3949⟩⟩,⟨⟨⟨Z305,Z4085,Z305,Z305⟩,(R u56 (R u32 Z1200 32) 56),(R u107 Z2102 107),Z3463⟩,⟨(R u107 Z547 107),(R u32 Z1400 32),(R u63 Z2392 63),Z3704⟩,⟨Z735,(R u32 Z1620 32),Z2707,Z3881⟩,⟨(R Z938 u23 23),Z1894,Z2981,Z3971⟩⟩⟩,⟨⟨⟨⟨Z88,Z4005,Z88,Z88⟩,(R u82 Z1000 82),Z1958,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z383,Z4133,Z383,Z383⟩,Z1277,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3560⟩,⟨Z620,Z1453,Z2511,Z3765⟩,⟨Z786,Z1765,(R u56 Z2767 56),Z3913⟩⟩,⟨⟨⟨Z184,(R Z4026 u23 23),Z184,Z184⟩,Z1065,(R u56 Z2014 56),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4160,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1325 82),Z2285,Z3614⟩,⟨Z652,(R u32 Z1501 32),(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨Z810,(R u34 Z1810 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3934⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4049,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),(R Z2060 u120 120),Z3337⟩,⟨Z513,Z1370,Z2333,Z3651⟩,⟨Z702,Z1546,(R u56 Z2664 56),Z3858⟩,⟨(R u18 Z890 18),Z1872,(R (R Z2960 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4101,(R Z323 u23 23),(R Z323 u23 23)⟩,(R (R Z1230 u96 96) u120 120),(R Z2115 u97 97),Z3488⟩,⟨(R u107 Z556 107),(R u32 Z1406 32),Z2435,Z3732⟩,⟨(R Z750 u31 31),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2724 u55 55) u61 61),Z3885⟩,⟨Z953,(R Z1903 u97 97),Z2992,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4011,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1010 82),(R Z1983 u55 55),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z401,Z4139,Z401,Z401⟩,Z1288,Z2235,Z3575⟩,⟨Z630,(R (R Z1470 u31 31) u61 61),(R (R Z2537 u97 97) u114 114),Z3787⟩,⟨Z790,Z1778,Z2788,Z3918⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4032 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),(R u56 Z2021 56),Z3317⟩,⟨⟨(R u65 Z447 65),Z4167,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1334 82),(R Z2300 u61 61),Z3618⟩,⟨Z659,Z1507,Z2630,Z3830⟩,⟨Z818,(R u98 Z1828 98),Z2920,Z3939⟩⟩,⟨⟨⟨Z275,Z4056,Z275,Z275⟩,(R u95 Z1166 95),Z2083,Z3385⟩,⟨Z529,(R u95 Z1379 95),Z2342,Z3670⟩,⟨(R Z719 u110 110),(R u127 (R u95 Z1594 95) 127),Z2682,Z3864⟩,⟨(R u82 Z903 82),Z1880,Z2965,Z3960⟩⟩,⟨⟨⟨Z331,Z4108,Z331,Z331⟩,Z1239,(R u34 Z2125 34),Z3495⟩,⟨Z565,Z1418,(R Z2456 u64 64),Z3741⟩,⟨(R u95 Z762 95),(R u34 (R u1 Z1668 1) 34),Z2745,Z3897⟩,⟨Z964,(R u34 Z1911 34),Z2998,(R Z3981 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
