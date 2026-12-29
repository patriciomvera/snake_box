import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 16107724912) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 8855301943827497320592) (lf 118761685926086) (lf 3522863)) (node (lf 936845490254913678) (lf 9150418326558640242840) (lf 12987084340327049003040) (lf 3506539)) (node (lf 119309428007061) (lf 1646665) (lf 16175177933) (lf 136349643374616)) (node (lf 100616656707719) (lf 62127843434513) (lf 136905641107641) (lf 100067235512366))) (node (node (node (lf 2617434119) (lf 15369683030) (lf 2617434119) (lf 2617434119)) (lf 8929061901273753084066) (lf 8120901657) (lf 3506497)) (node (lf 1220629) (lf 4362543153) (lf 1941733) (lf 3424633)) (node (lf 14765260957) (lf 8560262142083443769480) (lf 1974385) (lf 16107405424)) (node (lf 8560118009301034123400) (lf 63228026200147) (lf 1056889) (lf 13087719478))) (node (node (node (lf 84122371432583) (lf 15705350250) (lf 84122371432583) (lf 84122371432583)) (lf 101717107957927) (lf 6107586635) (lf 3457359)) (node (lf 47830836371475) (lf 1728707) (lf 136904835915977) (lf 10939924496)) (node (lf 4362346521) (lf 8634058123378647646346) (lf 1666395641519816754) (lf 1884190)) (node (lf 129754184655018) (lf 8043744303020015894674) (lf 3514795) (lf 12483076154))) (node (node (node (lf 43433863553039) (lf 136355683172466) (lf 43433863553039) (lf 43433863553039)) (lf 101717107974297) (lf 14832853149) (lf 3342685)) (node (lf 963870386017198226) (lf 47834058006599) (lf 15906726091) (lf 10200793112)) (node (lf 1859747) (lf 44535523139655) (lf 136905641320629) (lf 13825761358)) (node (lf 106114751783085) (lf 14564368533) (lf 3522847) (lf 131954281152576)))) (node (node (node (node (lf 1597575) (lf 16644595832) (lf 1597575) (lf 1597575)) (lf 63225878470707) (lf 118211594469526) (lf 3408183)) (node (lf 188435) (lf 483379) (lf 13060772240729089523746) (lf 3285391)) (node (lf 7969822190145161576596) (lf 7047094345) (lf 8855504637150434525356) (lf 11678220334)) (node (lf 127005875298439) (lf 101553901283135817486237712) (lf 136905573990584) (lf 113261375242286))) (node (node (node (lf 11208302727) (lf 133055269191766) (lf 11208302727) (lf 11208302727)) (lf 12148170901) (lf 136903762043081) (lf 3195205)) (node (lf 99516339658901) (lf 11806492703664302850080) (lf 15638257863) (lf 3416479)) (node (lf 2214846479) (lf 58829979639883) (lf 13577380161132188794928) (lf 1335326)) (node (lf 102816082665643) (lf 63228026183699) (lf 1056833) (lf 12214640694))) (node (node (node (lf 110512261243017) (lf 16242221170) (lf 110512261243017) (lf 110512261243017)) (lf 101167352135846) (lf 14765744338) (lf 3162451)) (node (lf 47832447049751) (lf 11953940565911115726914) (lf 136904835670185) (lf 105562780467216)) (node (lf 106113677893777) (lf 630859) (lf 134706483585203) (lf 16643981342)) (node (lf 1360113478899417126) (lf 1744981) (lf 3178765) (lf 131953878499386))) (node (node (lf 9961593097067841052678) (lf 136902151184567) (lf 778319) (lf 3473761)) (node (lf 48932092846103) (lf 118211393167559) (lf 130307900137643) (lf 102264782405656)) (node (lf 1417385) (lf 12322848423588720590862) (lf 16712114357) (lf 14631067738)) (node (lf 132503030849705) (lf 9003002018649834406036) (lf 3260709) (lf 13826023502)))) (node (node (node (node (lf 1335443) (lf 15369617486) (lf 1335443) (lf 1335443)) (lf 133602945179827) (lf 5973401673) (lf 3178809)) (node (lf 5570453523) (lf 12550815914) (lf 8929260084949279064226) (lf 3506545)) (node (lf 3959676947) (lf 14564270279) (lf 1974447) (lf 1597596)) (node (lf 12416524455) (lf 132505178595473) (lf 16376496348) (lf 15369355310))) (node (node (node (lf 13355835527) (lf 15436824666) (lf 13355835527) (lf 13355835527)) (lf 1098979476296319124) (lf 136903761928345) (lf 3342661)) (node (lf 954862087519248530) (lf 106115221553312) (lf 15504007335) (lf 3441023)) (node (lf 1318945) (lf 129207314784459) (lf 16175177905) (lf 12885426206)) (node (lf 102816082649227) (lf 120410953392339) (lf 3219847) (lf 131953610063926))) (node (node (node (lf 11476787339) (lf 16108011632) (lf 11476787339) (lf 11476787339)) (lf 1515577) (lf 1810525) (lf 3424599)) (node (lf 118207768879251) (lf 1679561) (lf 9150666052578913616040) (lf 119856431841296)) (node (lf 1335331) (lf 14027432139) (lf 134156727763122) (lf 12215148598)) (node (lf 11745452175) (lf 6241853525) (lf 3424537) (lf 13087801408))) (node (node (lf 113811198713999) (lf 106115288703129) (lf 6376087583) (lf 3162467)) (node (lf 84122774184073) (lf 127008023109831) (lf 1062978719843958954) (lf 113259898847256)) (node (lf 1876141) (lf 936862535504150670) (lf 66527500640313) (lf 15704342563)) (node (lf 132504104607917) (lf 12617996333166656897094) (lf 3211559) (lf 14631329882)))) (node (node (node (node (lf 4764803079) (lf 133054732320846) (lf 4764803079) (lf 4764803079)) (lf 133603213631667) (lf 8120901717) (lf 3309885)) (node (lf 12013723795) (lf 12550815914) (lf 893029) (lf 3277173)) (node (lf 155037179789330) (lf 15638077641) (lf 1892559) (lf 1278053)) (node (lf 15637815465) (lf 941365585509941392) (lf 16376496348) (lf 133052584837166))) (node (node (node (lf 7305658333200028598407) (lf 136354072559706) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1396146674501828646) (lf 1794139) (lf 3342663)) (node (lf 30238650343447) (lf 680003) (lf 66528037642313) (lf 83572547584016)) (node (lf 35736342749201) (lf 129206509461643) (lf 1085497268139327664) (lf 14362001438)) (node (lf 8633913991695749628042) (lf 133605361377491) (lf 3326211) (lf 13087752250))) (node (node (node (lf 2195532) (lf 133056611369066) (lf 2195532) (lf 2195532)) (lf 66524816023577) (lf 14832853205) (lf 3391835)) (node (lf 118209782145171) (lf 1876173) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 811043) (lf 15906513101) (lf 1675403390463279188) (lf 12886237248)) (node (lf 62126769446959) (lf 16443416787) (lf 3408159) (lf 12885729344))) (node (node (lf 1187857) (lf 136902151184553) (lf 6241853521) (lf 3309929)) (node (lf 119307817394327) (lf 8486466157489772093634) (lf 1639371844329701452) (lf 15436283928)) (node (lf 30239724199943) (lf 5436465225) (lf 13872528070709319761976) (lf 16241279011)) (node (lf 132503030800529) (lf 12617996332616565440534) (lf 3408175) (lf 1884355))))) (node (node (node (node (node (lf 1138823) (lf 16241279043) (lf 1138823) (lf 1138823)) (lf 8855301943827497287824) (lf 118761685926038) (lf 3178801)) (node (lf 7674638256168252850312) (lf 9150449853405299277976) (lf 12987084340327048937504) (lf 3539307)) (node (lf 119309428072601) (lf 5436416071) (lf 16175177901) (lf 1277982)) (node (lf 127005875314855) (lf 7583965261) (lf 136904835801273) (lf 105564793733166))) (node (node (node (lf 4764917767) (lf 15436791894) (lf 4764917767) (lf 4764917767)) (lf 8929043885775664726162) (lf 103972048106303450790821912) (lf 3522881)) (node (lf 151738241949714) (lf 4362543137) (lf 2007269) (lf 3449251)) (node (lf 14765236372) (lf 1663051) (lf 62129454063665) (lf 16241623154)) (node (lf 1400875) (lf 63228026216531) (lf 8658034753) (lf 113261912113206))) (node (node (node (lf 92918464454791) (lf 16107044965) (lf 92918464454791) (lf 92918464454791)) (lf 101717107957911) (lf 12765570287955625001034) (lf 3490127)) (node (lf 47832446984211) (lf 1859779) (lf 136904835915945) (lf 95667175669776)) (node (lf 4362346513) (lf 1679437) (lf 1666395641519685682) (lf 15704342558)) (node (lf 1433647) (lf 8929188018558074372242) (lf 3547567) (lf 15369453626))) (node (node (lf 25840603750407) (lf 136901614297269) (lf 14832803997) (lf 3318163)) (node (lf 963870386017198214) (lf 47834057990151) (lf 15906726059) (lf 10939990040)) (node (lf 19596607522) (lf 44535523106831) (lf 16443662549) (lf 14362001443)) (node (lf 97318524526737) (lf 16443482325) (lf 3178789) (lf 133053792796736)))) (node (node (node (node (lf 1204363) (lf 117661569302606) (lf 1204363) (lf 1204363)) (lf 63225610002451) (lf 1777753) (lf 3424567)) (node (lf 5570224147) (lf 483371) (lf 13060808269526108487714) (lf 3375473)) (node (lf 7969822186296669536392) (lf 5436416009) (lf 1974507) (lf 12215091254)) (node (lf 6715398561535624495238) (lf 114912858316945) (lf 1121530463204868280) (lf 117659421818926))) (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (lf 16443154611) (lf 119311441666201) (lf 3227973)) (node (lf 117108525703317) (lf 12953518256) (lf 15638257831) (lf 3359103)) (node (lf 18144022421519) (lf 12175328519691929477186) (lf 13577380161131920359472) (lf 11677319198)) (node (lf 129204361732267) (lf 102157552558725185994768402) (lf 3162371) (lf 15369420854))) (node (node (node (lf 900803498022609030) (lf 16643981413) (lf 900803498022609030) (lf 900803498022609030)) (lf 101167352135830) (lf 14765744330) (lf 3277139)) (node (lf 47832446984199) (lf 1646787) (lf 9150666052579048063144) (lf 13087408144)) (node (lf 106113677861009) (lf 6241787981) (lf 133605898215603) (lf 11677319203)) (node (lf 1360113478899417102) (lf 6241820755) (lf 3211535) (lf 133053390143546))) (node (node (lf 113809185431691) (lf 101717107875993) (lf 778271) (lf 3490145)) (node (lf 84628054252200188107210772) (lf 113812943986823) (lf 15772442827) (lf 105563317338136)) (node (lf 1482921) (lf 12322848423038629232654) (lf 9150688575524852891828) (lf 1335397)) (node (lf 106114751783057) (lf 1761367) (lf 3309861) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 15436726350) (lf 1597587) (lf 1597587)) (lf 102816485367955) (lf 8120901719) (lf 3211577)) (node (lf 10134659219) (lf 1532082) (lf 8929278099347788546210) (lf 3539313)) (node (lf 6107160595) (lf 15638012103) (lf 1925351) (lf 13825704014)) (node (lf 15637749927) (lf 132505178579089) (lf 1999084) (lf 15436464174))) (node (node (node (lf 11208417415) (lf 128657491050586) (lf 11208417415) (lf 11208417415)) (lf 1499191) (lf 1117012018962530504) (lf 3162439)) (node (lf 1237015) (lf 106115221553312) (lf 15503777959) (lf 3473791)) (node (lf 18144022437905) (lf 120410282221707) (lf 16175145137) (lf 548894)) (node (lf 129205167055019) (lf 133605092925651) (lf 3252619) (lf 133053121708086))) (node (node (node (lf 13624270987) (lf 16242229362) (lf 13624270987) (lf 13624270987)) (lf 35737953558553) (lf 6241869909) (lf 3490135)) (node (lf 100615582834823) (lf 1745097) (lf 1925227) (lf 15369109520)) (node (lf 319523) (lf 14832738507) (lf 133605831098546) (lf 12482723875)) (node (lf 792729753094504590) (lf 7852499029) (lf 3490073) (lf 113262583201856))) (node (node (lf 113811198697611) (lf 136902151184565) (lf 6376054863) (lf 3309923)) (node (lf 101715094462613) (lf 118211393151111) (lf 1941613) (lf 117657945423896)) (node (lf 1876149) (lf 1712209) (lf 13872528070710125199448) (lf 15704809578)) (node (lf 132503030833297) (lf 103366625961301253300994070) (lf 3309863) (lf 1597541)))) (node (node (node (node (lf 1543626759) (lf 136353267253326) (lf 1543626759) (lf 1543626759)) (lf 133602945163411) (lf 5973385241) (lf 3350935)) (node (lf 14161207443) (lf 2588730) (lf 958565) (lf 3342709)) (node (lf 10738704532) (lf 15638143177) (lf 1892527) (lf 1876124)) (node (lf 12416524425) (lf 1080978823225868432) (lf 16376496348) (lf 136351119769646))) (node (node (node (lf 1122313) (lf 1884261) (lf 1122313) (lf 1122313)) (lf 1396146674501828630) (lf 51133398278219) (lf 3342667)) (node (lf 47830836387863) (lf 811075) (lf 1621357445551784008) (lf 10470162448)) (node (lf 2214846481) (lf 129207314768011) (lf 1990771) (lf 14630469662)) (node (lf 11879686315) (lf 120410953375891) (lf 3350935) (lf 113262180548666))) (node (node (node (lf 1171471) (lf 136355146301546) (lf 1171471) (lf 1171471)) (lf 1405189058262908952) (lf 121510733455517) (lf 3473755)) (node (lf 118209782145159) (lf 1876181) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 1368227) (lf 15906611405) (lf 1675405039932047444) (lf 1597475)) (node (lf 62125695688721) (lf 14295916693) (lf 3440927) (lf 15369502784))) (node (node (lf 792721505079378056) (lf 136902151184537) (lf 5973352481) (lf 3342697)) (node (lf 119307280507017) (lf 7896134315035445444742) (lf 16175177963) (lf 128653061865496)) (node (lf 1324083581831888902) (lf 62127843434569) (lf 113643749955257345633878072) (lf 16241680498)) (node (lf 132504104607889) (lf 119311441748119) (lf 3440943) (lf 15704342595))))) (node (node (node (node (node (lf 1204359) (lf 16241942642) (lf 1204359) (lf 1204359)) (lf 1466419) (lf 972895731106496662) (lf 3309875)) (node (lf 936845490254913672) (lf 1531963) (lf 12987084340326780502048) (lf 3244397)) (node (lf 6789122479188201341064) (lf 5973286983) (lf 132507057627309) (lf 1277987)) (node (lf 100617059360903) (lf 7583965257) (lf 136905574121688) (lf 11677491246))) (node (node (node (lf 9597689991) (lf 128657222615126) (lf 9597689991) (lf 9597689991)) (lf 8929061900174174208146) (lf 136903762043093) (lf 3547567)) (node (lf 86321931657363) (lf 4362477601) (lf 15638257891) (lf 3187075)) (node (lf 120957017759892) (lf 50033081294923) (lf 13577380161132188991568) (lf 16644276344)) (node (lf 58827831894059) (lf 50033618214931) (lf 1056881) (lf 117659958689846))) (node (node (node (lf 92919001391241) (lf 16108003440) (lf 92919001391241) (lf 92919001391241)) (lf 101717107859607) (lf 121510733439179) (lf 3539279)) (node (lf 30238650327047) (lf 696393) (lf 136905372803273) (lf 100065222246416)) (node (lf 88521223381137) (lf 6241755211) (lf 1666395090623021106) (lf 16107044894)) (node (lf 26941189349415) (lf 8929206032956583854226) (lf 3383707) (lf 15436562490))) (node (node (lf 43432789794823) (lf 106115288719529) (lf 14832738461) (lf 3375457)) (node (lf 963870385950048390) (lf 12027628456416746422278) (lf 130307900334283) (lf 95667712540696)) (node (lf 1384611) (lf 12322848423588720623686) (lf 16443662517) (lf 14362632278)) (node (lf 106114751783081) (lf 14832803989) (lf 3195173) (lf 136352327729216)))) (node (node (node (node (lf 1335435) (lf 119860592590926) (lf 1335435) (lf 1335435)) (lf 11289920815357025861650) (lf 5973401685) (lf 3506487)) (node (lf 417811) (lf 3959840811) (lf 133606435250403) (lf 3457393)) (node (lf 7969822190145161576584) (lf 7047159881) (lf 1974503) (lf 12483526714)) (node (lf 8486285992611741450374) (lf 132505178595529) (lf 136904768684216) (lf 119858445107246))) (node (node (node (lf 10134610055) (lf 14630559834) (lf 10134610055) (lf 10134610055)) (lf 12416622741) (lf 136903762043033) (lf 3260741)) (node (lf 954848893111279762) (lf 12953518240) (lf 128108608413863) (lf 3383707)) (node (lf 2080563215) (lf 120410416455883) (lf 16175177961) (lf 12214255646)) (node (lf 102815948431499) (lf 102158438002440724053245970) (lf 3187075) (lf 15436529718))) (node (node (node (lf 900812294115631238) (lf 16644874360) (lf 900812294115631238) (lf 900812294115631238)) (lf 101167352037526) (lf 120960977617098) (lf 3342675)) (node (lf 84023517546404981246148614) (lf 1679555) (lf 8855486620552901755048) (lf 113259361976336)) (node (lf 88521156264080) (lf 7315628109) (lf 134156727894226) (lf 11678277678)) (node (lf 1360113478899384334) (lf 7852433491) (lf 3178773) (lf 136351925076026))) (node (node (lf 96216999387271) (lf 136901614297257) (lf 6376087639) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 127008023060679) (lf 15772442795) (lf 10201096216)) (node (lf 1876137) (lf 14027448523) (lf 2039929) (lf 1884195)) (node (lf 132504104607919) (lf 48934106587207) (lf 3326245) (lf 14362894422)))) (node (node (node (node (lf 873787397950750854) (lf 128656685744206) (lf 873787397950750854) (lf 873787397950750854)) (lf 133603213615283) (lf 5973401625) (lf 3244349)) (node (lf 12013707411) (lf 1532074) (lf 827491) (lf 3391859)) (node (lf 6107389983) (lf 13490512009) (lf 1925327) (lf 14362574934)) (node (lf 12416589993) (lf 132505178546321) (lf 1999068) (lf 128654538260526))) (node (node (node (lf 13355901063) (lf 131956025983066) (lf 13355901063) (lf 13355901063)) (lf 31339772796967) (lf 977398781112287384) (lf 3211591)) (node (lf 17044108140563) (lf 581699) (lf 1044962122311188646) (lf 3506559)) (node (lf 35736342749209) (lf 129207314800843) (lf 132507057856689) (lf 1597470)) (node (lf 129205167022219) (lf 133605361361107) (lf 3260675) (lf 136351656640566))) (node (node (node (lf 13624500363) (lf 16644882552) (lf 13624500363) (lf 13624500363)) (lf 66524816023607) (lf 6241869901) (lf 3211609)) (node (lf 118207768879239) (lf 1876169) (lf 59930564976683) (lf 15436218384)) (node (lf 352291) (lf 15906480331) (lf 2007157) (lf 12483584058)) (node (lf 1450033) (lf 14564368595) (lf 3277083) (lf 117660629778496))) (node (node (lf 113811198697607) (lf 136901614280857) (lf 6376054815) (lf 3342691)) (node (lf 119307280507029) (lf 127007486173319) (lf 62129722712141) (lf 119856968712216)) (node (lf 1026919682631073954) (lf 5436465229) (lf 13872528070710125199416) (lf 16107044899)) (node (lf 106114751733905) (lf 12617996333166656897046) (lf 3309867) (lf 1876163)))) (node (node (node (node (lf 2617368583) (lf 119861129461846) (lf 2617368583) (lf 2617368583)) (lf 133603213598867) (lf 8120901705) (lf 3375425)) (node (lf 14161436819) (lf 2588736) (lf 1876195) (lf 3252619)) (node (lf 120957017759892) (lf 14564270217) (lf 1695919) (lf 1884316)) (node (lf 15637881001) (lf 1728595) (lf 25636634718) (lf 102266795671606))) (node (node (node (lf 40133852274697) (lf 1884389) (lf 40133852274697) (lf 40133852274697)) (lf 1396146674501730326) (lf 6241869907) (lf 3359055)) (node (lf 47832447000599) (lf 1630403) (lf 1621361843598295112) (lf 9663922192)) (node (lf 4362346527) (lf 8043708269824413548682) (lf 64329148555347) (lf 827422)) (node (lf 15906218155) (lf 133605092909203) (lf 3449251) (lf 117660227125306))) (node (node (node (lf 25840603766799) (lf 133057014022256) (lf 25840603766799) (lf 25840603766799)) (lf 1405189058732695576) (lf 14832853197) (lf 3490139)) (node (lf 819738705199775878) (lf 1026937276964864194) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 1400995) (lf 1062970472298815690) (lf 16712114419) (lf 1597603)) (node (lf 62126769446929) (lf 14832836821) (lf 3473695) (lf 15436611648))) (node (node (lf 936836693155233928) (lf 136901614182553) (lf 12987084340327049003088) (lf 3391851)) (node (lf 119309428007063) (lf 8486430125394151096454) (lf 15906726093) (lf 131951596797976)) (node (lf 1324087979878400006) (lf 7583965263) (lf 136905641238745) (lf 16643981347)) (node (lf 8855301943827497320616) (lf 119311441649815) (lf 3457327) (lf 15705071722))))) (node (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (lf 32439284424723) (lf 118761685827734) (lf 3359031)) (node (lf 1204243) (lf 3959840811) (lf 1859683) (lf 3342701)) (node (lf 7969714099905612644488) (lf 7047028807) (lf 15906480301) (lf 1335452)) (node (lf 127005875364007) (lf 7583965201) (lf 136905574121656) (lf 13087653934))) (node (node (node (lf 10134560903) (lf 131955757547606) (lf 10134560903) (lf 10134560903)) (lf 12416622771) (lf 119311441764505) (lf 3178821)) (node (lf 117108257235091) (lf 35737953509409) (lf 128108608643271) (lf 3219847)) (node (lf 2214846487) (lf 58829174317131) (lf 13577380161132188991536) (lf 286750)) (node (lf 1342104577880973346) (lf 63227757748243) (lf 8657969217) (lf 119858981978166))) (node (node (node (lf 110511187435657) (lf 16241279077) (lf 110511187435657) (lf 110511187435657)) (lf 100617327796375) (lf 120960977617098) (lf 3244369)) (node (lf 47830836371463) (lf 827477) (lf 136905372803241) (lf 102264245534736)) (node (lf 106113677893785) (lf 7315497035) (lf 134706483716275) (lf 16241279006)) (node (lf 26941189316623) (lf 8929206034056095482002) (lf 3227913) (lf 128655343566906))) (node (node (lf 43433863667727) (lf 106115288719513) (lf 995415378645057692) (lf 3440993)) (node (lf 1253401) (lf 12027664485213765386246) (lf 130307900334251) (lf 100065759117336)) (node (lf 1482915) (lf 12322848423588720623630) (lf 16712114389) (lf 14630469667)) (node (lf 97318524493969) (lf 16443416725) (lf 3227941) (lf 13825065027)))) (node (node (node (node (lf 1597579) (lf 13825253454) (lf 1597579) (lf 1597579)) (lf 102816619602099) (lf 48934106603545) (lf 3522871)) (node (lf 679955) (lf 12550815914) (lf 8634112179769926238370) (lf 3482023)) (node (lf 7969822190145161560200) (lf 14027399367) (lf 1974479) (lf 12886179904)) (node (lf 11879653543) (lf 114912858284177) (lf 16443613405) (lf 11677769774))) (node (node (node (lf 11208351879) (lf 15369715802) (lf 11208351879) (lf 11208351879)) (lf 16443187381) (lf 136903762026649) (lf 3293509)) (node (lf 954862087250813074) (lf 12953452704) (lf 15504007367) (lf 3408255)) (node (lf 10551960966121102950414) (lf 113813212455051) (lf 16175177937) (lf 12482723870)) (node (lf 129205167038635) (lf 102158438020455122562727954) (lf 3195139) (lf 128655075131446))) (node (node (node (lf 900812294652502150) (lf 15705358442) (lf 900812294652502150) (lf 900812294652502150)) (lf 100617260679318) (lf 14698561738) (lf 3359063)) (node (lf 100615582834835) (lf 1745091) (lf 9150634525732254580904) (lf 117657408552976)) (node (lf 105563922071704) (lf 761933) (lf 134156727894194) (lf 12214255651)) (node (lf 1360112928808026126) (lf 5704933397) (lf 3211543) (lf 12885450816))) (node (node (lf 113809185431687) (lf 136901614297241) (lf 6376087631) (lf 3539297)) (node (lf 88520954929301) (lf 118210990497927) (lf 15772246187) (lf 13087473688)) (node (lf 1482925) (lf 13893198023) (lf 66528306077785) (lf 1884323)) (node (lf 106114751766673) (lf 48934106488855) (lf 3162407) (lf 14630469699)))) (node (node (node (node (lf 1105927) (lf 131955220676686) (lf 1105927) (lf 1105927)) (lf 102816619585683) (lf 66526426882073) (lf 3277117)) (node (lf 14161191059) (lf 12550815914) (lf 860261) (lf 3424627)) (node (lf 6107389971) (lf 14564335817) (lf 1925295) (lf 14631010394)) (node (lf 11879653513) (lf 1080978823360118984) (lf 1933532) (lf 131953073193006))) (node (node (node (lf 13356032135) (lf 133055537627226) (lf 13356032135) (lf 13356032135)) (lf 31339772698647) (lf 1117012018828214424) (lf 3293511)) (node (lf 17044108140551) (lf 614467) (lf 1908841) (lf 3539327)) (node (lf 2214846489) (lf 120410416439435) (lf 132507057660081) (lf 13825064990)) (node (lf 8633859947400709554314) (lf 120410819158163) (lf 3293443) (lf 105565599039546))) (node (node (node (lf 111062084075659) (lf 131957099724906) (lf 111062084075659) (lf 111062084075659)) (lf 66524279136281) (lf 1567303803656110156) (lf 3359067)) (node (lf 118209782161559) (lf 1745101) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 417827) (lf 14832771277) (lf 66528306159701) (lf 12885426211)) (node (lf 35737416622097) (lf 14832804051) (lf 3359007) (lf 119859653066816))) (node (node (lf 927837190347636870) (lf 106115288604825) (lf 6375989279) (lf 3211625)) (node (lf 101715631349911) (lf 127008023044231) (lf 1639370194860933196) (lf 15369175064)) (node (lf 1368103) (lf 62127843434573) (lf 13872528070710125068344) (lf 16107462768)) (node (lf 132504104607913) (lf 12617996333166656798742) (lf 3359023) (lf 1884227)))) (node (node (node (node (lf 4764852231) (lf 14362124374) (lf 4764852231) (lf 4764852231)) (lf 6863008549520194945170) (lf 5973286937) (lf 3473729)) (node (lf 945853788350218387) (lf 1581121) (lf 1908965) (lf 3375481)) (node (lf 120957017759892) (lf 15638012041) (lf 1080992568866095278) (lf 15704752234)) (node (lf 15637749897) (lf 50033618231379) (lf 8658034801) (lf 105565330604086))) (node (node (node (lf 1188989885118226438) (lf 15704342629) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 1396146124410372118) (lf 6241869899) (lf 3408207)) (node (lf 30238650327059) (lf 1663171) (lf 136905372803303) (lf 9663963152)) (node (lf 2214797329) (lf 8634004080183119200394) (lf 1666395641519816786) (lf 1875998)) (node (lf 15906250925) (lf 133605361344659) (lf 3482023) (lf 119859250413626))) (node (node (node (lf 43432789811215) (lf 136355548954736) (lf 43432789811215) (lf 43432789811215)) (lf 106115288719541) (lf 121510733389981) (lf 3244381)) (node (lf 963853893275631750) (lf 1630279) (lf 15906726115) (lf 10470227992)) (node (lf 1466531) (lf 1695823) (lf 136905641320661) (lf 13825064995)) (node (lf 1369155863667154960) (lf 16443449557) (lf 3490079) (lf 128655746220096))) (node (node (lf 936845489248256136) (lf 7084382990303170461848) (lf 12986931216839938277408) (lf 3457387)) (node (lf 119307817394325) (lf 8486466154191170060422) (lf 15906726061) (lf 133051108442136)) (node (lf 100617059377319) (lf 5436465169) (lf 136905641238713) (lf 16644333688)) (node (lf 8855234388183685070992) (lf 118211661586583) (lf 3506479) (lf 16107044931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13da431c3b90801 0x7743c148658932 0x764364486783b6 0xd92433c8670d86) (w 0x21ae1be886988d2 0x72a436c31705b9 0x1ab42eb486f80ba 0x21c608a87c48baf)) (q (w 0x17ea439c8310e82 0x108437c45fb8d46 0x217c21086fc90eb 0x1d2408a87cc90ef) (w 0x170c31148799072 0x21d643a88548c47 0x177c15485c10c41 0x21f635186a090f7))) (q (q (w 0xb7243fc317086d 0x1ab42fb48818856 0x1a8435186668bef 0x220e2bb84850d43) (w 0x221609e846b0909 0x1992443c8711061 0x222e09788898bae 0x17162e286ab0b39)) (q (w 0x1aaa446c6ad0cc9 0x1674332888f8d5a 0x1b52449c4851123 0x1af244ac851070e) (w 0x17aa44bc745070e 0xb240b1862f0cc6 0x1a7a44dc4531133 0x4543de488f911e)))) (q (q (q (w 0x1aac356868a913b 0xe2c1c782dc913f 0x17ae2f581629143 0x1782451c3370895) (w 0x1a7434248a58b86 0x13de16484f70c56 0x179c2d986150535 0x151c148429b82c6)) (q (w 0x179e10c82908b67 0xa4a30ac1d90551 0x1ad42ce48a7843a 0x16742e186b69153) (w 0x1a3c2ee45e18bc2 0x4fc24248ab8bfa 0x35420348ad870e 0x21440c187b0915f))) (q (q (w 0x22ce0d281ca9163 0x14aa45ac72b0e5e 0xaa424285718ae2 0x22de30e86650d16) (w 0x22e60af821d0029 0x101a45dc2550471 0x63245ec30f062e 0x101a45fc03705da)) (q (w 0x2e409748c18966 0x89c10f48c3826e 0x231e0de8592918b 0x1542464c42d0b19) (w 0x9c40ba48cb8aba 0x1fb43b28014919b 0x2346336866a919f 0x1a3c32048d38c42))))) (q (q (q (q (w 0x23560fb82b08c83 0x17fc321c66d0c85 0x16f62de860a91af 0x5232bc6ad0cad) (w 0x523b4c7f10ed2 0x523acc7d10eb2 0x16723aac7b90eaa 0x6fc15746b18d62)) (q (w 0x9dc46648d98b2e 0x236e196844a919b 0x109c44048dd88ba 0x17f62df85fc884f) (w 0x1284440c4a30b25 0xafc160844691bf 0x1284251859091c3 0x1946351865091c7))) (q (q (w 0x239e1fb88e58bb6 0x176a327c6ad0c9d 0x1d4400a48e98b7a 0x170c30047518f42) (w 0xaba300c1cd0b87 0x95441548eb83c2 0x93a476c7d50f4a 0x117416e48ef830e)) (q (w 0x1e9420987b491e3 0x193e327866491e7 0x16222efc5c10bbd 0x1a9c2f248f5885a) (w 0x120a309c1630c26 0x5d22e0c5c10cd6 0xb223b2c8210eca 0x57c14848f78c4e)))) (q (q (q (w 0x237c46648f982ba 0x16ec2f648cd91f2 0x6a414a45bb82c6 0x23e62ae85888bdb) (w 0x23ee15581bb0521 0x93a47ec3bb0805 0x102247fc15b02be 0xaaa480c2bd0582)) (q (w 0x15742a7490383da 0x18f6356863c920b 0x1aa432c46ad8cca 0x241e2ae85848cb3) (w 0x24262cf85a70fc9 0x1f92485c5a10e91 0x1ed2486c5a90b42 0x17ec305490f8b42))) (q (q (w 0x24460f882ae8bf7 0x4ba17fc2bd05fd 0xe8c41848e791ce 0x21ec097491390a6) (w 0x96e309825a90f7 0x52309c1b10529 0x523a6c74d0f0e 0x5247fc90111fe)) (q (w 0x2c23b0c7e90ec2 0x117c08e49158452 0x24662d08854922f 0x246e24e84a30a99) (w 0x24760e688ab025d 0x1ad248fc15b0319 0x178409746b58cda 0x16942d0885e9243)))))) (q (q (q (q (q (w 0x127c25185869247 0x33c10b824a924b 0x24a62df868c924f 0x24ae3c584130f35) (w 0xe6e16982d70735 0x24b60b4816f0501 0x1a5a497c1d70551 0x85c14946978d46)) (q (w 0xc841d882dc9263 0xafc160844e9267 0x24de34f8578926b 0x73a49cc2270525) (w 0x81414945fb8bf6 0x24f635285aa9277 0x24fe0b180010bc6 0x24a0c5570aed))) (q (q (w 0x18d42d7c5b10b5e 0x250e21085768b63 0x73a34ac6a90d29 0x16ac0004945834a) (w 0x26414945ab8b5a 0x94c12a87008b5b 0x25260fb82aa928f 0x252e3e681a50f35)) (q (w 0xa4a4a1c2571285 0x1274248494d813a 0x1184389449182c2 0x16fe2df861e929f) (w 0x2546234846b0e6d 0x16522dfc5bf0d19 0x954398468d8aaa 0x1f4412a880892a7)))) (q (q (q (w 0x23c622c88f092ab 0xf7c2b54957888e 0x256e230844892b3 0x16524aec4b70641) (w 0x1144346495f8456 0x19fe347867e92c3 0x19f2347c4f30b25 0xf642ca467d8d52)) (q (w 0x258e1ec83c28d53 0x14224b2c2650555 0x13cc2cb45378a6e 0x25a612882aa92cf) (w 0x165a4b5c2950f89 0x1a94324496d87c6 0x159c2ca46498c4e 0x25c60ea852892df))) (q (q (w 0x25ce3cb81d70db1 0x25ca4bac1c303b2 0x95c3f2497390ce 0x25e6174840692ef) (w 0x10224bdc3b9089d 0xb724bec033006e 0xdc1b8497f87ba 0xd4c2244981805e)) (q (w 0xf7c18e82dc9307 0x261e1798408930b 0xb724c4c1690505 0x5a4100498b87ae) (w 0xee422442018406 0x263625b858c8407 0x16142c4819d0999 0x264633f84da931f))))) (q (q (q (q (w 0x247a4c9c5fd0395 0x93c4cac24b0322 0x1bbc3718014932f 0x1bbe0ea82b08dc7) (w 0xb24000893d0c4d 0x146c28b848e8c4f 0x81e103893e927b 0xa020b2c1650029)) (q (w 0x266615782ad032a 0x9224cdc219049d 0x6360b5825f031a 0x16424cec2690559) (w 0x75c3c4499f87be 0x26864b9850f0d9a 0xbea247c49d091d 0xe1c24249a38622))) (q (q (w 0x1a463368690934b 0x100a4d3c2190525 0xcc422549a98772 0x109c457433188ba) (w 0x26ae1f1854c915f 0x16124d6c1b50529 0x16224d7c4c90852 0x100a4d8c585033a)) (q (w 0x1fa4d9c4090622 0x222424049b586ae 0x260e4c1844e936f 0x15da4dcc2190aa5) (w 0x1202447c59d111e 0x196435749bb9122 0x189a4dec59d0886 0x23a409749bf864a)))) (q (q (q (w 0x15242b548e98476 0x1ab423e49c18456 0x13a4e1c37d06ce 0x66c015c02b062a) (w 0x271e0a382ac938b 0xe961d2839f0c4d 0x13a444c8890909 0x960428081004a)) (q (w 0x19aa027c2f10811 0x8642a7466b8d22 0x182c35186b08d23 0xac43c1460b8476) (w 0x1ace359859c9393 0x23961fa88e5025d 0x12124e5c37d0a49 0x7d415849cd86f2))) (q (q (w 0x167435a8652939f 0x1abc2ce46b587ee 0x27461ee85948d5f 0xb224e9c4510b29) (w 0x223430346318c62 0x1aac446847c8c0f 0x194e33686528d57 0x153235ac0c90d69)) (q (w 0x1c22446c56309be 0x189430749d588c6 0x100401a84028c1f 0x275e0a089ba8c4b) (w 0xac24ecc2510561 0x10c03f49db833a 0x189417e84008087 0x277e1be852893bb))))))) (q (q (q (q (q (q (w 0x9241258033123d 0x278e27e82dc93c3 0x22363c88787111a 0x165244fc89f0b39) (w 0x279e1ec89e587ae 0x1e1c3c884fd05ba 0x19441fa488d911a 0x99412446678cce)) (q (w 0xd541ad844a93d3 0x18ae31582c893d7 0x16124f6c4b70a49 0x15742c949ef897e) (w 0x27ce2ae859093e3 0x13324fac4650e11 0x35c21b49f78326 0xb224fcc4010812))) (q (q (w 0x16cc2c9462f8c5e 0x27d64fa85968b67 0x1e443c389fb85ba 0x1aac2ce49fd911a) (w 0x192632482c88d57 0x4ec3c181fb0d85 0x19b432e49ff827a 0x280644685928cbb)) (q (w 0x27f2501c0c90475 0x2ac1f449fd8ac6 0x27f64fe8a0087d3 0x1002500c19d0555) (w 0xb7c1b44a0585e2 0x282612982a8940f 0x1622505c1d5055d 0xb0c2484a0d84d2)))) (q (q (q (w 0x245604a89148923 0x892247c161091d 0x56c0c5422582be 0xf0616083c08317) (w 0x124a2b5c4a30ad5 0xaf417c449382c2 0xbee15e82fa85f3 0xf12111c15f0445)) (q (w 0x5740db43c58582 0xcf615f833c836f 0xf1a1e1c2c10785 0xaf417e43c78582) (w 0x8860af822085fb 0x6e210fc15f043d 0xafc1a041b982ba 0x142625085088683))) (q (q (w 0x132a19fc2bf067d 0x127c26644cb893e 0x134624f84d0899b 0x2312267c49f099d) (w 0xa7c4b948c582be 0x2616251898492e7 0x25624b1c2c112c5 0x58449e49598946)) (q (w 0x268e15e89a2927b 0x22fa4e0c4a31381 0x125c25d48bf82b6 0x156624d85588977) (w 0xb9a442c5a91109 0xadc19542e7856a 0x12f624b84bc8657 0x8322adc49b0ab5))))) (q (q (q (q (w 0x126427c420d82ae 0xebe15c83ae89f3 0xeb21d5c2b90755 0x5540d343ad8572) (w 0x5f60a9817c834f 0xb920bdc15302f5 0x56424542e5856a 0x12260ac84888917)) (q (w 0x250a461c46b1185 0x128429b49438b42 0x268614f89a08a6f 0x2692456c5a51159) (w 0x59c0c649a58b4a 0x270e2d289c2831b 0x26fa507c155127d 0xae41d249bf856e))) (q (q (w 0x22de2d188b6874b 0x22dbc5b70001 0x16d400045b98b72 0x16d62f181628003) (w 0x58a2f1c5e502c5 0x18a416441638bd2 0xb2631682c88bcb 0x17422cec6b70b39)) (q (w 0x19b42e945d18d46 0x17a635286708ba7 0x17ba314c6a50c65 0x1a9c2f145ef8d4a) (w 0x179635385e48bc7 0x18aa2e3c69d0b8d 0x1a24000462b8d3a 0x58e34481628003)))) (q (q (q (w 0x18da164c6890591 0x198c2db462d8cc6 0x18be331862e8b6f 0x522dcc61b0b71) (w 0x59c00a415b82b6 0x5860b0801482cf 0x520a8c1510029 0x57c00a415d82ba)) (q (w 0x186e3b5801482bf 0x52319c7290029 0x1dec00a46378ede 0x19b63bb80148cc7) (w 0x52338c7070029 0x1dcc00a46898efe 0x5636080148d3b 0x5d2003c00702e9))) (q (q (w 0x440ba400d801a 0x5d63ae81748023 0x1222245c2bb0915 0x125424544898576) (w 0x122624a84888917 0x124a351c2c3091d 0x127449e4493893a 0x1a9e1ec89c08d4b)) (q (w 0x5420b0c2c302c1 0x1fcc30d41518eb6 0x5d63fa81748c37 0x18ca29bc3590a6d) (w 0x1fe431b46338e6a 0x198e40286628c6f 0x19c2336c8010cd9 0x202434446718e22)))))) (q (q (q (q (q (w 0x1a763fe869c8d13 0x270a00ac6cb0029 0x11d435a46b788d2 0x1b0612188c48d6b) (w 0x57a365c09d0a9d 0xf02383c00d000e 0x165a365c54d0d96 0x26c4cb47118a02)) (q (w 0x171430e4729800a 0x1dae44f85288ebb 0x18123b7c5490525 0x2ec39546058b6e) (w 0x1dde2b185948ee7 0x154a3bdc3d71355 0x69a3bfc54f07b2 0x23dc2fa85ab022e))) (q (q (w 0xb8c170834d0c5e 0xd9426b84dd0886 0x22a4320867f0cba 0x1d2c3c2878f0d66) (w 0x26c1e041a78652 0x1fd63ae82a88beb 0x3400880070e99 0x227e2ae85948ffb)) (q (w 0x92249ec3550b2d 0xe7422449ab831e 0xab24e1c3f51383 0x9e43fe4a1184a2) (w 0x2762509c79104e6 0x19041b549d983aa 0x1c241f3811e942b 0x13cc4b84a178b2a)))) (q (q (q (w 0x2866059840692e3 0x26fe17182e1137d 0x239233cc62f0cf1 0x286e20b80bb0266) (w 0x12ea50eca1705b9 0x28862f18a1f8cee 0x1122511c3230895 0x18e41724a258762)) (q (w 0x16fc2954a278b72 0x27439445bf8552 0x28a613389c68e53 0x274a018c0310811) (w 0x1e1c3c882dd0ac6 0xdf43cc86ab1457 0xb8c1d24a2d8f2e 0x1e3c19481a710d6))) (q (q (w 0x22a4321837d0e96 0xe962898794834f 0x19cc0d3c48b034e 0x11f425c84530c5e) (w 0x22a443e88d10ae6 0x1e143c7878b0d62 0x28be3c4837d0f36 0x1794518c63505cd)) (q (w 0x21ac1b384b9003e 0x22a443e86430ae6 0x1c22519c37d0d62 0xeb251ac4510242) (w 0x18e432682e7058a 0x110c00f808f0b72 0x199431e865710d6 0xca451a847d0d6e))))) (q (q (q (q (w 0x1e5c1be874b0f0a 0x1e52162c3eb0f1a 0x28bc16286b793fa 0xd0c3cb87990f26) (w 0xb163c4878d145a 0x22a446889d308f9 0x15544fec79706fa 0x165a162c789058a)) (q (w 0x28be2808a2d88a2 0xdcc29c89ff0e55 0x1404517847d1376 0x287a4ffc8a911a2) (w 0x11f418483750bca 0xb741e4856313a6 0x23442b984b713fe 0x1e1c35888a910fa))) (q (q (w 0x1e243c2878f0f22 0x27fe3cd85210f32 0x1a1450fc4f909ad 0xdd42a6862b090e) (w 0x11f41ce839f06f2 0x19f446889610886 0xca435788a90cb2 0x155429087850f1e)) (q (w 0x1e243c589ff0d6e 0x1ff24ffc7990f1a 0x1ddc16e47fd8f22 0x1e443c38451145e) (w 0x28de2808592946b 0xeb24fac50113e9 0xde41ba86498c92 0x2344221847d011e)))) (q (q (q (w 0x13cc26b86810cba 0xecc2a684870b26 0x27d416e83c90ac6 0x1e443c38329146a) (w 0xfac3cc87850f1e 0x110a35bc7990d6e 0x1adc4ff49f58652 0xb163c68789058a)) (q (w 0x1ade31880890b71 0xb84171845508a6 0x23441f883f508fa 0xdf435888a90ca2) (w 0x1d2c3c2878f0f2e 0x1e2c4ffc3a30f12 0xb8c22a86b6946b 0xfc41fa844305c2))) (q (q (w 0x1ac435786510cb2 0xb743ca83c90652 0x1e443c3850109f6 0x28b43a587850f1e) (w 0x26f21e4c7890746 0xd8423e46b78652 0x196446883f10886 0x1ac435788a90ca2)) (q (w 0xe8c51a83c906c3 0xb9a1e4c7890f16 0xd9c43589bd803e 0x18d421f8a3586fa) (w 0x1e3c29284b90bca 0xdf422984550f0a 0x171434588a90c86 0xfac3cd89671473)))))))) (q (q (q (q (q (q (q (w 0x140450e4a3b88a2 0x28b450ec7870f22 0x1e2451d879708a2 0xdf435543c98792) (w 0x12ee25d85728d57 0x287c358887d0a7a 0x179431586770d0a 0x19f419486b70742)) (q (w 0x142c3ca46778d5e 0xde41ba86770d0b 0x1e3c45488d108fa 0x1e6c35587970f0a) (w 0xd821e4c7890792 0xf2416243618746 0x26f41b242c58f1a 0x1e5419483c986ce))) (q (q (w 0x13cc51c879709f6 0x1e6c4548643145a 0x115423c85e50c6a 0x104c20e87850f1e) (w 0x16c233bc79b0832 0xd9c51a83a9003e 0xca435b83a990d6 0x16c61be88a90c86)) (q (w 0xea61be83a90885 0x19cc24484410a7d 0x16c41d483250c5e 0x1e143c785250ade) (w 0x1064209841d0e96 0x1abc32c86b10d2e 0x171434588a90c86 0x119416e432586fa)))) (q (q (q (w 0x15be2cb844188c6 0x16c63c887870e12 0x285a50fc32509e6 0x1e1c28082dd13aa) (w 0x27563cb85b10f22 0x1e2433b8789143e 0x1caa50bc79b0f1a 0x23441b384830252)) (q (w 0x287e19488a90c86 0x16c41be888d0f2a 0x1e643c489d50f1a 0x190c51a49d5942e) (w 0x22343ca83291152 0x1e5c2cb8413083a 0x179431a84510f32 0x10643c2878f08aa))) (q (q (w 0xecc1f44a35883a 0x28bc16e43e98ac6 0x11443848a3507d2 0x1b9450b879913aa) (w 0x1e1c162892b0842 0x1e343c4879b0f22 0x1e5c20586aa858b 0x102c4ff8a3887d3)) (q (w 0x259c3c487970f36 0x155451949d588a2 0x1e5c3c2878f13fa 0x1e6c44687950652) (w 0x10cc2cb879907d6 0x27543cc8a2b05ae 0xfa4228845508a6 0x28721f4c40b0f12))))) (q (q (q (q (w 0x1e1c28082dd07ba 0xf744cf44338f22 0x1e1c21989fb111b 0x1e3416283e90f22) (w 0xd9431a89bc858b 0x107423c85e506ce 0x10e41af82c487d3 0x1e0c43388b68867)) (q (w 0x1c243728147028a 0x267e09884850842 0xb7c4dec39d0801 0x27ee435844313ab) (w 0x271c2c982710ad5 0x119c395813d0f06 0xb4429d84390b2e 0x1e6c21086e505a6))) (q (q (w 0x17144cf843309e6 0xdf445488d10906 0xc963cd86ab064a 0xc0419284551135) (w 0x1714468899f0866 0x1e143c7837d1152 0xf12192c79b0e96 0x10ce20384010136)) (q (w 0x1e5c44dc50d0f25 0xa4a192c32513ff 0x7ec1574a178456 0x4fc3c186c3143b) (w 0x1e4a361c1310282 0x287c3ca8a2b8a26 0xeb2517c79706fa 0xb2439581130c96)))) (q (q (q (w 0x1e3c35b8a1f06ea 0x104c20c86850f0a 0x1e6c1928a2f083a 0xdaa164c9ff0d56) (w 0xeb617183f70036 0xb221d2c3290749 0x1144090464b8cee 0x1e4c1d283c88cef)) (q (w 0x18d43cb837d07d6 0xc043c2878f0bca 0x190c468899f058a 0x1e5c1be88a90b8a) (w 0x115421c879b06be 0x1532162c2c908a6 0x143416243a58766 0xe962b183a4858b))) (q (q (w 0x21aa162c2c50f25 0x1e4a21dc3f10876 0x1e3c3178673034e 0x190c21d82e10f0a) (w 0x115435888a90ca2 0xb143c589ff08a6 0x69e19282c90c96 0x153a162c0d7080d)) (q (w 0x1dcc37242c98aca 0xd141b24325938e 0x6c2dc443b8696 0x197c22b462f86d2) (w 0x1e143c7864b8c56 0xfdc1d3862e8ce7 0x198431582e107e2 0x1caa1d3c4570cbe)))))) (q (q (q (q (q (w 0x18bc326412b8256 0xfc41fb808b075e 0xebe1aa833e8117 0x22e1bc82e10115) (w 0x14a40ea82a71391 0xe9c315c34d054f 0x1d2c3c2878f04a2 0xe9a32fc13106fa)) (q (w 0xe9e3a587850f1e 0x135c095853d07e9 0xe9c1a6834506ce 0x1ac4328865f111e) (w 0x24a432186af0cfa 0x22a446884850d66 0x18ac32543a786fa 0x1e143c782510a7b))) (q (q (w 0xe742a6462b8262 0x4ac24383f50cbf 0xd341a2836709ae 0x18ac44785550ce6) (w 0x1e541d387990116 0x1d2c3c287930a26 0x1abc33e86b10ca2 0x121435989290c86)) (q (w 0x1e5c1be88a911a2 0x1e6c3c5892b1136 0x2214395408b834e 0x223c12883250f06) (w 0xf2c1e9870907ea 0x22a432888d10116 0x226c3cb837d0d62 0x22e3cd878b1256)))) (q (q (q (w 0x15cc12884b90a79 0x21f43c2878f111e 0x4c435989290d62 0x1a3445488d1090a) (w 0xa9a095c37d08a2 0x25042cb825109e6 0xdf424281310256 0x11443cd889b0f2e)) (q (w 0x22a446886b110fa 0x4ae0d386b31252 0x114409582030f31 0x4ae0d3878d0116) (w 0x1e143c78a2307d1 0x190c20c83eb08a2 0x18b42f542a79152 0x1e3c15383450792))) (q (q (w 0x11e420e83eb0e96 0x1e6c09588a90c86 0x22e0d3878d0116 0x101a095c34d09ed) (w 0x118438442a785be 0xe9e2dd867a864b 0x10021f4c4fb0b25 0x23c422444d785da)) (q (w 0x1c24230812089ef 0x120c0d3878d0262 0x1e5c1be88a911a2 0x112a045c08b1136) (w 0x114422541a78676 0x271a315c3230a7b 0x2454085462d919a 0x42ea81188ce7))))) (q (q (q (q (w 0x46610782928003 0x12022eac0550529 0xbdc20346678cce 0x1c26102823a8d0b) (w 0x1dce2b282150a9d 0xa523cdc94d0785 0xc3c2194915835e 0xbb4219492b85a6)) (q (w 0xe742a1494185a6 0x27261aa844a933f 0x2c50fc33f0895 0x922517c4490786) (w 0x1a344474a338432 0x28e64b38524946b 0x28ee22f845b05b9 0x22a251ec2ef080d))) (q (q (w 0x28fe1be85c18b82 0xaaa33cc6790979 0x89c1124a4184d2 0x150a521c24f049a) (w 0x2916224839d0d1a 0x291e1768429080d 0xb72524c40b0b11 0xb72212c429084a)) (q (w 0x1b94217c431085e 0x293613d82b09497 0x21b61ee835710d9 0x165a527c4ff0b2d) (w 0x12b412649e393c6 0x294606b858d080e 0x171434586ef0a51 0x4f4372878304f6)))) (q (q (q (w 0xdf40458131026e 0x28e625b8a3894a7 0x141c2cb4a5586fa 0x159c3fe8a2f14af) (w 0x16342c2822f04fa 0x22c3c6835f14aa 0x1a2c3c584150dca 0x226c3cb837d090a)) (q (w 0x295651585c50cca 0xcc0c882450315 0x21aa52cc407096a 0x163452c82df1446) (w 0x17143458a551472 0x1e5c1be88a90c86 0x28ac3c384931136 0x27b252ac08b0f1a))) (q (q (w 0x9ec2cb858d09e6 0x4dc09e86e50f06 0x1714345808b14aa 0x1cac44d879706fa) (w 0x259c529489b8f26 0x27b61be840b090a 0x294e2b482630b0d 0x14343cb889113d9)) (q (w 0x226e395889b0f26 0x29561768a590b19 0xc963c683251135 0x5ea44dc5690b29) (w 0x138c14a4a5b8be2 0x1246289849094bb 0x163252fc2630b11 0x298e2618a6184da))))))) (q (q (q (q (q (q (w 0x1aac1d183050751 0x14942798a2d0d6e 0x12fc3cb837d10d6 0xca4045874b0f0a) (w 0x190c2e2868b096e 0x28ac3ca88a90cba 0x28b21d4c799064a 0xea43c9465d89e6)) (q (w 0x149418386788753 0x14343cb837d10d6 0x15b43c2878f09e6 0x114c22a8a2d0cf3) (w 0x1e1614385408e97 0x1a2c321874b0f25 0x1e5419485c51152 0x1d2e04583251456))) (q (q (w 0xb741a186790b61 0xe8c1d0878b1282 0x22a435b868b0c86 0x1e6421c87910b8a) (w 0x28ac3ca83290f0e 0x16142b3874b064a 0xe863c9808b0752 0x293a1d4c1310241)) (q (w 0x27b439545b188a2 0xd8428684510f2e 0x19941d0840b0f16 0xc963cc83250b8a) (w 0x27f43c185810559 0xdf424281310282 0x10b4372850d0f2e 0x102c2e28665064a)))) (q (q (q (w 0xc963c9808b0742 0x154a1b0c56114bd 0x13f42c943a1877e 0x1b9627f85928cf3) (w 0x14e23a5c8f113e5 0x195c4fd478f83e6 0x1a3c29246578c7a 0xd6c1aa84468d1f)) (q (w 0x27ee22e89f293db 0x27f61dc89ed0849 0x1542515c35705b9 0x1e5a52fc561042a) (w 0x157420586ab146e 0x27ea51bc3250116 0x292a4fdc42513fa 0x1aac4dd87970d86))) (q (q (w 0x102c3c88787146e 0x231c14a46c38116 0x15744e986c293fb 0x1a3a361c08b064a) (w 0x12dc1be85c50d16 0xc94361855d0b0a 0x140c2c9468f8116 0x123c32f86b6946f)) (q (w 0x1e5c25f87870f2a 0x1b0c2ae85850d1e 0x27ca32fc08b064a 0xed447882dd0a02) (w 0x1e5432f878c8f2b 0x13141f4848f0a9a 0x1e1c3478797097e 0x1b0c2ae85850f22))))) (q (q (q (q (w 0x15744e9808b064a 0x16da045c08b064a 0x8644f043258112 0x197e2f485b4891f) (w 0x1332347c00301b9 0x236c16e46c38332 0x159c4c7478791e2 0x14643c9478d85a6)) (q (w 0xb72045c08b0f12 0x51408d478987b2 0x1e4e2b485928f23 0x16123cbc96f05b9) (w 0x65c02648db8b1e 0x28ec225496f8562 0xfc401182e49497 0xba42194a6587ea))) (q (q (w 0x1a9c2cc4a6785a6 0x1a8635084808b33 0x2262534c2d308cd 0x19643574a6b8706) (w 0x29be09882ac94db 0x1652538c0c9025d 0x5241564a7388c2 0x29de13d89c694eb)) (q (w 0xab415781ef1199 0x262e1a9898a94f3 0x149453dc66b0909 0x29fe1ea83c494fb) (w 0x150a540c145023d 0x9f42c64a838aaa 0x11444e04a858986 0x2a2616b8508950f)))) (q (q (q (w 0x12142bc85230551 0x1714468887d0c3a 0xa52291c8a90d62 0x2a362848a8b837a) (w 0xfd2547c66b0a55 0xe8c1f84a918746 0x2a5645c82929527 0x239605d83a311c9)) (q (w 0x2a5e1dc82e90801 0x161a54cc5690b11 0x7dc50987fd0ad2 0x16944ff47fd83e2) (w 0x284e05c88e893ff 0x22a54dc5650b29 0x2741e1408b93fe 0x2a764b1844893ff))) (q (q (w 0x164a54fc2790b19 0x8bc2c94aa1837e 0xcc04d815a9547 0x2a9e1798406954b) (w 0x101a554c2590f69 0x2aae31e8a07940e 0x16e2556c3290f4d 0x44c2db4aaf8222)) (q (w 0x2ace10a82989563 0x1d4255ac1b30529 0x2ade3d58011001a 0x2ada55cc37f0d89) (w 0xf542a64ab7800e 0xf541e04abb87be 0x1e7408a87a6957b 0x2b060f682ae957f)))))) (q (q (q (q (q (w 0x17d2473c0bb11cd 0x1ab41b345f587aa 0x1eae3d58ab69587 0xac255bc13d0e59) (w 0xab2562c1f504ee 0x7bc1574ac784e2 0x2b2e09b872c9593 0x92566c5a91151)) (q (w 0x96042819f063e 0xc7e10a85610a9d 0x1eae13882770f55 0xdc23c3c2e90f0d) (w 0x1c0a567c2f300de 0x23c45124ad188c2 0x2b4e1158222944b 0x1d024b3c9670a51))) (q (q (w 0x25464a88ad58a32 0x2a962008aa5080d 0x11224a8c46b12a1 0x57a56bc2dd07ba) (w 0xf5c5154ad98132 0x87a56dc44f0896 0x2b762a9854d0456 0x1024201831105f9)) (q (w 0x154a570c3bb15bf 0x8ac2a94ae38772 0x154a572c3b90a9a 0x2b961dc8ae5043e) (w 0x72256bc98315ad 0xf542034ae7834a 0xb72574c2f3130e 0x8941254aeb85da)))) (q (q (q (w 0x290c48f816b0322 0x164c1ad846695db 0x76c3634aef8b2a 0x2bce104854295e3) (w 0x150a57ac9251099 0x170c0e44af78d2a 0x2bee250859295f3 0x24fa504c1d91411)) (q (w 0xaaa15dc2bb092a 0xc4c2034afd83e2 0x102c1534aff8636 0x2c0622e8710854f) (w 0x164a581c0510529 0xa5414984e30d4e 0x100c1768ad6960b 0x100a56bc9010812))) (q (q (w 0x11842254b07886e 0xf5c4d383c29613 0x112a585c44f0896 0x113c1e18b0d87ae) (w 0x164c0df8508961f 0xed427b4b118556 0x1aa427b4b1385ba 0x2c5649a82d308b2)) (q (w 0x247c58bc18f0555 0x2c6e1ef85869633 0x5f258ec31305fd 0xbfa58fc5af0be2) (w 0x29742c94b218622 0xb7418d8587118a 0x153404e86790582 0x2bec55d855d0a9e))))) (q (q (q (q (w 0x1b9438346798aba 0x26c42c28227093e 0xb0404e86790b12 0x19e62ae854f0a9a) (w 0x2bee03080670d79 0x2bec39b805d0d99 0x16941be8a7c95f7 0x2c8e033892094fb)) (q (w 0x16941be8ac30909 0x2c9606483f49587 0x2c9e398813b0d91 0x2ca60988085027a) (w 0xd9a595c0c911d1 0x16944e54b2d86fa 0x1f4c03387309397 0x340038662965f))) (q (q (w 0x7843834b319092 0x1c3aa4b3383ca 0x199259ac7c3001a 0x4459a4aab9556) (w 0x2cde0dd8294966b 0x1cfc003800d0c65 0x15aa59cc73f0022 0x165c59dc59307c6)) (q (w 0x2cfe2f68b38967b 0x1c00680110eb1 0x1a842bb4b418fb6 0xbd617a80388d43) (w 0x2cee27f8b3b149d 0x15aa5a1c3d70781 0x1444284496d92da 0x16542c981b706b6)))) (q (q (q (w 0xe1c40b4b45918e 0x1a942a74b4786fe 0x1c9421086de9693 0x20e421086f49697) (w 0x2d3e57f84ce969b 0xd9a5a8c5070b25 0x19d42454b538c7a 0xd96194836496ab)) (q (w 0x46a5abc32906cd 0xef456f4b59845a 0x113c4c1833e96b7 0xb7c50a865a96bb) (w 0x88c149465b8886 0x2d7e59b82ae942b 0xb4416b83c5160d 0x285649c8a14960f))) (q (q (w 0x2d8614a805502b9 0x164a5b1c6a70b29 0x14343514b658a62 0xd6c2844b678a16) (w 0x16542c981b316d3 0x2db6054811a96d7 0x16525b7c2790561 0x8bc5b4c59316d2)) (q (w 0x100c31280dc96e3 0x28ae1f18a2a96e7 0x161c2c4831b13ed 0x25442d487f496eb) (w 0x2de64a885c496ef 0x120a5bdc2a90c3a 0x11c0834b7d86fa 0x2b46568873a96ff))))))))) (q (q (q (q (q (q (q (q (w 0x28ae2c98a2b0b2d 0x10043a383a30e71 0x110c485839d13e2 0x18fc32086590d66) (w 0x1d0c57d832906ce 0xdcc288850b0e56 0x25441ca830f062e 0x165c228838d0e6e)) (q (w 0x140c2cb8ad10a06 0x140c39f87351456 0x14e428684ce871b 0x18fe2d489d6899f) (w 0x14343a0472b92a2 0x2b4613c82aa93af 0x694357867d09b1 0x2e0e10a82929703))) (q (q (w 0xb725c2c3290e75 0x109455e4b87872a 0x67418d84d09713 0x69426c44d18b06) (w 0x2e2e320886a8b07 0x1d225c6c2110591 0xc5403f4b8f8b1a 0x2e4e13482489723)) (q (w 0x2e5628785190999 0x5042d482530fe9 0x1ed420b86e6972f 0x2e6e12f82ac9733) (w 0x1c025cec2690b19 0x1bca5cfc413082a 0x10843704ba18842 0x79413282b09747)))) (q (q (q (w 0x152404e8224974b 0x2e844154ba78456 0x10544054ba1973e 0x8ac1244ba98de2) (w 0x23fe47f88ce9757 0x2eb6200831313b9 0xaaa5d7c4150df5 0x2641124bb183c2)) (q (w 0x166a5d9c24d0492 0x51c3814bb58a12 0x7dc0f88b38976f 0x9e41398b389773) (w 0x102c2c68ba09777 0x4f40a186bc977b 0x259e2288966977f 0x17143558bc18d16))) (q (q (w 0xdf43d14bc386fa 0x2a40874bc58f62 0x2f2603387a2978f 0x4925e5c4610e15) (w 0x9d45e341258152 0xb0c2494bcd885e 0x1a9616186a48927 0x17d229bc1bf0a6d)) (q (w 0x127c4fb45f587f6 0x1eae13387aa93ef 0x2b1a593cbbf164d 0x52c5624bcf828e) (w 0x262e160898a958b 0x2c92383c0110e0d 0x11b45484b2588ea 0x24ae18b892a9523))))) (q (q (q (q (w 0x2b32538c47514e1 0x11a453e446b88d6 0xaee0ac82ba94fb 0x2df2566c2c11711) (w 0x5bc59d4b7d8b4a 0x22be00488ae9713 0x1e32324c2b90c91 0xb043ca478d85b6)) (q (w 0x2b6e49a8ada8f2b 0x2dd258ac2db1629 0x5cc5e64b75924a 0xeb623983ac979b) (w 0x286a355c5a50d55 0x11c44724a1b88ea 0x239623a88e688e3 0x38a473c4691785))) (q (q (w 0x1c1a070c0e1000a 0x11b454940e382ea 0x1c1e2148a6688db 0x2df2549c4691659) (w 0x11a45614b2d88d2 0x28262d38a089587 0x1aaa5bec1490241 0x11bc35b46ab88d2)) (q (w 0x1ff60f687fc8d6f 0x1422473c5a511cd 0x24b41554bc3837a 0x2cd63e18b3497a3) (w 0x290a018c02d0061 0x7ac1574bd3830a 0x2f5e468848097ab 0x247a5ecc25f0555)))) (q (q (q (w 0x101a5edc225000a 0x61c5ba42fd85fa 0x340ba815a97bb 0x2f865ee824c97bf) (w 0x1c0a5f1c37d06d1 0xe9c25e4be58292 0x1d40398632874f 0x34008868880eb)) (q (w 0x1372344c84d000e 0x178c2f84be78652 0x2fae1ec840297d3 0x25925f6c1230299) (w 0x35c125496583ee 0x2fc6233859697df 0x165a5f9c555146d 0xe8c29f4bf58a06))) (q (q (w 0x140c4b68a368a7f 0x2fde0de829092db 0x123e247818f1465 0x1c006801102c1) (w 0x83c0714bf9893a 0x2ff6008815a97f7 0x20625ffc175001a 0xaaa1c0c6db0702)) (q (w 0x2a42600c27903ca 0xee42a64c038176 0x301e1dc8624980b 0x7bc604cbfb0525) (w 0x12442784c0b83ea 0x7bc0fa8bfa8923 0x28cc019824a981b 0x2fec1254c0f8432)))))) (q (q (q (q (q (w 0xa3a608c0330302 0x5bc5b8428f842e 0x2404188897e96e3 0x2e22609c4030812) (w 0x15aa60ac1af0bce 0x2a265b48b3d1512 0x1422441c3871105 0x162260bc59713da)) (q (w 0x93260cc56707ba 0x1632017c02f005a 0x1b8260dc319062e 0x6fc59e4c1d81ae) (w 0x76c35e4c1f9512 0x308e06c824a9843 0x92c126818317f5 0x309e1078a88984b))) (q (q (w 0x8ea614c5130e85 0x1544bd4c2b8412 0x30be13f8588985b 0x1bdc00680110dc5) (w 0x1a72618c6f7000e 0x2104008800d000e 0x44003815c9867 0x340038760986b)) (q (w 0x1c5a61bc8110022 0x170c4594c39822a 0xa5c23f87550cde 0x57400a806106fe) (w 0x340038c33186e 0x254407181750022 0x114409885690816 0xab42c387fd0b1a)))) (q (q (q (w 0x143c298859715ea 0x7ec0f8850b0a66 0x15b44a482ab03aa 0x11fe2ae8586852f) (w 0x18da299c57f0b29 0x3400880070a1a 0x9e413984a10a06 0x220400347fd852e)) (q (w 0xa5c13c82730c6e 0x22040064c3b8ffa 0x9cc13c87fd1876 0x22040084c3b852e) (w 0x9e413987fd1876 0x22a440c50d052e 0x1e9261dc9510a22 0x11c261ec6f31426))) (q (q (w 0x1e9c61fc6e7082a 0x1eca620c9511656 0x81461e8c411656 0xa4c57d838d1256) (w 0x94423381490732 0x27c44a8827b04d2 0x244409885671876 0x15fc29c83570a1e)) (q (w 0x22040f882970b26 0x2745ae492b8ffa 0xa540d68293142a 0x9a4285850f1256) (w 0x1ff444089f1052e 0x1e9c61f87a49257 0x8243e24c3d8f66 0x2e43794c3f91d2))))) (q (q (q (q (w 0x45441b4c418192 0x30f46208c3f0f96 0x2bec18784610866 0x27c44a88399029a) (w 0x6e21ccc13106ae 0x119c0e088f1001e 0xe341cc8149072a 0x14342878357055e)) (q (w 0x16042b3850b0a72 0x9a412885930afe 0x7c40b8829704f6 0x30ec0e187fd1102) (w 0x6943d7438d9256 0xe342cb43998f3a 0x16842e0438d8ffa 0x168421089ba8ffb))) (q (q (w 0x19c2440c9510dd2 0x24ae0068011000e 0x1c0a61ec5a11125 0x2ec3d24c3f822a) (w 0x1be2620cc410dce 0x3400a4c438172 0x440038636988b 0x2cc2623c83d001a)) (q (w 0x17435d4b318022 0x72c46b83669893 0x312e19184da91af 0x1d0a626caf90b39) (w 0x4543a34c4f822a 0x260c609844898a3 0xc5c4314c538772 0x19c4454c55861e)))) (q (q (q (w 0x130c54f4c57965a 0x31664a888a8953f 0x47a48ec0671239 0x17443d4c5b88c2) (w 0xe8c579487b83ae 0x2074539871495e7 0x29262aa8a4894e7 0x127e251849f0b09)) (q (w 0x219e4ba88670fc1 0x7f24bac8b3109d 0x168c42f4c5d832a 0x65c0fe4c5f8b4e) (w 0x1fd20cbc08100fa 0x26420147f584aa 0x26260b7898898c3 0x9324e6c41d1399))) (q (q (w 0x31960c48c6381a6 0x5f2633c53b1765 0x31a60e481cb003a 0x1222635c02102f5) (w 0x45440e465f8cbe 0x31a62f78c6898db 0x31c60d28c6f8b6a 0x31a62da85c318d1)) (q (w 0xb9a639c1a50b3a 0x161a63ac5b90c72 0x51c15744bf897e 0x7940f0876498ef) (w 0x1bcc63ccc77179e 0x1c5263dc1370e2a 0x1d9409986f3179e 0x7940f581e10d9e))))))) (q (q (q (q (q (q (w 0x1584139858898fb 0x220e5d0888298ff 0x120a640c0c50b55 0x24a446885290cba) (w 0x10ba30fc61f0c42 0x16244f8859506b6 0xaa412888ed0aba 0x209c0ee83870c3e)) (q (w 0x254436785a90a22 0x1f543f68821028a 0x320e2308c6c8c3f 0x29408d4c858b2a) (w 0x187c6418120990f 0x187e38a87390f7a 0x20ac644cba1111d 0x32144a885550aba))) (q (q (w 0x1bcc12987bd0b52 0x187c39c87a50faa 0x2a6c3b2461f8e2a 0x156e1e6855a9537) (w 0xe7408a84491039 0x155435786950a86 0x1e9441482090b2a 0x25443de87d50b52)) (q (w 0x267a30fc61f0e72 0x320c38a499f8aaa 0x187a642c7391907 0x4f439c87bd1906) (w 0x322230fc7d50e72 0x181c6154c8992a2 0x2e844148257134a 0x31e454d86f31882)))) (q (q (q (w 0x7840f2882b0f4a 0x7ac36781ed104e 0x320c38a895118fa 0x181e30f87bd0e72) (w 0x1444413868d1105 0xaac0a482510d9e 0x16844a88c79055e 0x1c5430f8c7b1056)) (q (w 0x1ef2303c7390c0e 0x181e39c86071906 0x1d92441c131158d 0x2a6e0f281e11136) (w 0x20a462082090c15 0xaac44f825104f6 0x1ef454d87a50e72 0xe3441385a512a2))) (q (q (w 0x1ef2303c61f0c0e 0x27c2303c607190a 0x13cc2c1461f89fe 0x73c096823e9537) (w 0x31e608885aa958f 0x2fc6404c7b8b6a 0x320613982ac98fb 0x1512641c13d0e71)) (q (w 0x12242adc5410ab6 0x16d42dd85e90d36 0x322e2468678990b 0xa1c0e7801b040d) (w 0x207c3f588bb047a 0x1fac1034c8d8ec6 0x182a647c763103e 0x5e42f58c8f064a))))) (q (q (q (q (w 0x16742e1860f191a 0x1f5441588ed0b52 0x1e94303878b12a2 0x1fac40f87630f7a) (w 0x5045eb8680864b 0x10bc41286f30b06 0x1614243848d0816 0x119423084c10d96)) (q (w 0x13cc22884630882 0x20842ae89f1113e 0x208c2d489510fda 0xa845738c84891b) (w 0x29ca150c2090472 0x16dc08b808f1506 0x183c15081790bd6 0x1abc2ce86950b86))) (q (q (w 0x1fac24688290412 0x16a44a88763103e 0x1f54192856d0e2a 0x181c3c587a50f7a) (w 0x160c27989f08543 0x18c2db4325890e 0x181e04e821e891b 0x207c0b186170539)) (q (w 0xa8430bc29f0ec6 0x1a0662087388543 0x12d2365c48d0bd5 0x72a3d2c5130926) (w 0x2dc55748299156 0x179432a84229157 0x19561c98b868847 0x2dea44ec89d1039)))) (q (q (q (w 0x11444dd48ed83aa 0x2a0e2e288b694e7 0x1b0a573c0cf119d 0x1b0e47c847f0636) (w 0x11fc44f831b0881 0xc6c2c44b8791f2 0x32365298569099a 0x323e0b7856916d1)) (q (w 0x13e2648c75d0c29 0x5140904347868e 0x7642d48c7289f3 0x1304218858c98e7) (w 0x2f042e04c9384de 0x202c0ec837d0b8a 0x142c28a878b104e 0x208a5e0c5a90a2e))) (q (q (w 0x31e23c5c78b0a36 0x19c0e789210042 0x16d439c86b30bfa 0x31cc413850f1016) (w 0x8cc3b1881f0fd6 0x6942d489510542 0x2f04412878b0f7a 0x14aa3c5c7d512a2)) (q (w 0x239c345840b131a 0x1e2a473c37d0b8a 0xe823c5c7d51906 0x312c22543a18436) (w 0x5fc5d9498d89e6 0x312e2b48bb29783 0x1d92130c261178d 0x1e2c12f82651592)))))) (q (q (q (q (q (w 0x2f1e3c582ad0542 0x1212106c6050419 0x23410646059116 0xb7c1b8408d82ae) (w 0x222e1a182dc841b 0x31ce16e84c90b19 0x1cc40458b2f1241 0x29265248542992b)) (q (w 0x1b6264bcb230e25 0x2d1e5a386cd06fa 0x217a64ccb370555 0x18c5584c9b8826) (w 0x327602f89209563 0x161c1ee831b0869 0x3c0db4c9f8b12 0x2f265e4872c9943))) (q (q (w 0x2aa64a38aa90dcd 0x251e4a389770dd5 0xfac62080bd0dc1 0x328e033812e92ef) (w 0x3461a4ca58176 0x1c4416e4c3582ea 0x7e40714ca78882 0x10f41fa4ca983e6)) (q (w 0x32ae45489bb0ca6 0x19ba598c8491661 0x6da57cc17715f2 0x2a2c226805509d2) (w 0x165414985970d4e 0x72a226c29508c2 0x13a41d74cad8bee 0x7644ef43af80aa)))) (q (q (q (w 0x32be0ad824893bf 0x19ae4ef866b1659 0x1852658c1d9165d 0xa62659cb2d11a6) (w 0x32de0718cb5986a 0x32e6393873d0535 0x226265dc82d0c95 0x30e43864cbd86ea)) (q (w 0x330608a870c997f 0x330e3eb81150e61 0x1c4a662c1150da1 0x1d4c14d4cc780ce) (w 0x60c5d94cc98f82 0x126c24b85729997 0x5dc128824c8ae7 0xa2e14581ca999b))) (q (q (w 0x33360e68ccd0551 0x2fe2661ccc30f6d 0x333e4f8867909fe 0x2fde1488bf71869) (w 0x2a2e5fb8a8b01c5 0x2fde40f87630535 0x34c037818905e9 0x4462242f58082)) (q (w 0x4543aa4c45800e 0x110408e4cd18ed2 0x335608a882e99a7 0x48266bc35b0241) (w 0x57c657445f88be 0x252e4a5885a995f 0x3366407875f0535 0xa1442187750535))))) (q (q (q (q (w 0x3362e780cc99b7 0x31ea2e7c8470535 0x4546644cdd818a 0x168c0ec87f499bf) (w 0x16d42f7817c99c3 0x17ee2fd823e99c7 0x18ca672c0450209 0x1622673c0d3019e)) (q (w 0x15e22b0c2750ac2 0x15e62d482550826 0xf961ee83e5020d 0x33a63d182551035) (w 0x19b2675c4610b2d 0x33b600680070022 0x16da677c04700f9 0x132416e4cf1822e))) (q (q (w 0x31ce3c68c7299e7 0x161a67ac1150f6d 0x49c5484cf78a8e 0x33ee0dd8c3499f3) (w 0x1cda627cc4f0f8d 0x2bec4594cfd822a 0xe3442d4cff83aa 0xaaa681c8571a03)) (q (w 0x3cc08d4d05919a 0x342609d86ba9a0f 0x2332685c16f16d1 0x7c465b4d0d966e) (w 0x76c35d4d0f83ee 0x308661087449a23 0x215a689c14b055d 0x101268ac7c9034a)))) (q (q (q (w 0x19cc5f744058816 0x5bc0ff467381ae 0x16943904bef82d6 0x346668487029a2f) (w 0x1cba628cc510f95 0x1f2268dc7bb00ce 0x30e43814af195e2 0x347620987249873)) (q (w 0x347e15f833b02c9 0x20ca64dcc9b104d 0x343463b4c4f989e 0x2cdc0ff4d0d938e) (w 0x5bc2b28b689a43 0x1bf40a087e09a47 0x4f409b86ea9a4b 0x34a608a86e89a4f))) (q (q (w 0x34ae09e81410dc1 0x1ba4696c1150dc1 0x327c44f4d2f8dea 0x2ec6554d318aba) (w 0xf2c65d4cab882a 0x3400387689977 0x11fc5d94d338022 0x1b7a69ac1830986)) (q (w 0x34e63818d37826e 0x2222676c84519d9 0x205a444cca506fa 0x108440d4d3b9646) (w 0xdf43904d3d8de2 0x35060a48ac89a7f 0x2c7a6a1ccc50d8d 0x2c7e0ed81cd02a6)))))))) (q (q (q (q (q (q (q (w 0x1f246a2c1151069 0x34ce4178d329a8f 0x10843e64d49822a 0x2d3469781151a97) (w 0x1b7421086b89a9b 0x12042418d3d06fe 0x354608a880c9a9f 0x33d43eb4d538f76)) (q (w 0x35560598c9499eb 0x311265acbfb1969 0x172402c4d578da6 0x350435e40598b56) (w 0x352e6a586e88b93 0x35660fa814916dd 0x21da6adc1490561 0x12042418d3d06fa))) (q (q (w 0x4ec09f86e09abb 0x1af409b86b8827f 0x105437c4d5f827e 0x203403086d09ac3) (w 0x358c0ed81cc9ac7 0x24aa6b1c8350da2 0x2bd4071492b8e36 0x359e0f782b29acb)) (q (w 0x19444e14d698292 0x20d24e1c0bb0d62 0x2d1c30248899112 0x38c4824d6b95f6) (w 0x23e418d8b949adb 0x132421a4d6f88fe 0x35c623f88f91576 0x35ce6b58a75192d)))) (q (q (q (w 0x4dc4dd84511385 0x32ec1fa49c3882a 0x20d4328834b070a 0x26ec35888930fde) (w 0x33ac0a64cbb9956 0xab415581ef037e 0x11c602e84709aeb 0x354a4b6c16f12d9)) (q (w 0x4dc4e18d779646 0x4543e34d798176 0x270c2878cba9af7 0x2ec20a81371af2) (w 0xe344b68c089977 0x30344f04d7991be 0x2a242838a8c9afb 0x22244064d7f967a))) (q (q (w 0x222620a81371956 0x165c5fd85071785 0x26ec22882950526 0x270c6bc88890a2a) (w 0x4dc65d88df134e 0xefc06f4889882a 0x27a412585530302 0x118460b49e984ca)) (q (w 0x2da40fa8ba7029a 0x305e0b482ad0556 0x29d436849e993d2 0x32ac490805d0e2e) (w 0x99405d81371386 0x2c544ff48899112 0x270e23084490526 0x934204803715bd))))) (q (q (q (q (w 0x2e4c258855293ff 0x32ee2528cf6962b 0x12a65ce84a910c5 0x33de12684b30811) (w 0x15f412383fd0969 0x2c5465d8c050952 0x331c09744a98772 0x32ee1be8892962b)) (q (w 0x13325e3c149178d 0x9a450685870852 0x360e0f7807e9b03 0x351a6c2c123197d) (w 0x170c0e68d4303b6 0x2bec5a384850cde 0x362641e80e29b0f 0x161a6c5caff0969))) (q (q (w 0x1746a14d8d974e 0x76c3684d8f825e 0x4b408a81cb106a 0x73a6c8c1a50b86) (w 0x36c0b04d93825a 0x7fc5ec416181b2 0x11444db4d9582de 0x365e6a08cbe936f)) (q (w 0x2d322f0c5e11b1d 0x2f1c38a4d99822a 0x33f667e880c978f 0xe5c6c14d9b8f76) (w 0x10dc16d82d701c6 0x1024201802b117e 0x894005809d00ee 0xdf4389402b8496)))) (q (q (q (w 0x22fe0338ac2872f 0x290c127809d15ad 0x28ec18082e69587 0x2abc22587250c72) (w 0x4541b480b71072 0x1994452863d025e 0x22fc24283230cde 0x201c09b806706fa)) (q (w 0x217c40d877d109a 0x1ca42244ad78f9a 0x332e0b58cca9b07 0x18026cec149023d) (w 0x1806155866f03aa 0x202c033837d0c09 0x30341554605904e 0x92447d8bde9b3f))) (q (q (w 0x18042424bdf9b3e 0x12d2300cafb168e 0x7d415544d189a2 0x19941bf8b529b3f) (w 0xbc6178840696a7 0x140c09789b70b2d 0xe3440d868900ce 0x2bf45918c36936f)) (q (w 0x153c2aa888e9b43 0x26dc6d082510486 0x143c5b38b8d0166 0x14e445e8a2a936f) (w 0x2d3c45ec50303e2 0x213441588090d12 0x237c0714da1871a 0x368e0e189e115fa)))))) (q (q (q (q (q (w 0xe343b28bf31911 0x38c003899697e7 0x2d9c5c688bd1b4b 0x14341c68b4f1202) (w 0x368c1288bf311be 0x14340e189b71b42 0x27fa45ecb67171a 0x259445e49b78772)) (q (w 0x5d40038bfc917b 0x171449b4175801a 0x2d3e4af8224926f 0x25244f04bf38132) (w 0x171c01f4bfd8386 0x3b418583890c8e 0x18c5f98bfd04a2 0x2cc591892100ba))) (q (q (w 0x174c1a584510a42 0x252448f403f9152 0x9344af8225000a 0x238c6d2430b8496) (w 0x24da1c4c38d12da 0x9941c445c7896e 0x114401f830b04be 0x70c28689bb1126)) (q (w 0x39c09b8889117a 0xc2e4b28d78807f 0x4dc07388bd007e 0x2cc591403f9112) (w 0xe3428688748713 0x17d201fc0e7007e 0x34c4126854d0952 0x11fc47c84ab094a)))) (q (q (q (w 0x202456b44a98aba 0x12141cb87208c8f 0x35ca1cbc5d70cca 0x252628c88bd8166) (w 0x33da4b2cd750ec9 0x92c10889650772 0x22fa56bc24d0306 0x2094405881d0652)) (q (w 0xb445884bf3904e 0x33dc1d28ba7086e 0x12c456b8bf3080e 0x2524125824d0966) (w 0x252628c85130952 0x2c4c4c28c5500fd 0x10042a881ef00a6 0x5845fc844f1306))) (q (q (w 0xee4161849d095e 0x2a6c40a416195c6 0x1c841be85970f76 0x1994240848508a2) (w 0x2c542ec85d70cfa 0x35ac2438bf91a82 0x19c6a88d1a8bb3 0x12dc52c4a9b825e)) (q (w 0x15541fd83ff0af6 0x70c2ec85950aa6 0x176c43e82510a26 0x175c332848108a2) (w 0x35ac0b080b31536 0x146405982430c0a 0x5864a4826504be 0x170c2f9817d039d))))) (q (q (q (q (w 0xdf4242866f0b6e 0x2d405b81a500ce 0x18143de88251016 0x4dc3b187eb104e) (w 0x12bc1d284368af7 0x12be20184090622 0x176646c8d9717d9 0x358c6278b571b35)) (q (w 0x2d1c57d85c30c7a 0x12046a0866f0cca 0x342ec845108ce 0x153c21b84a305a2) (w 0x624258815b1182 0x1464289824f02ee 0x2bc1dc890104ca 0x12bc1de825f0766))) (q (q (w 0xbb46c545d984d2 0x16542c9835b05ba 0x152c5d38b6902e2 0x12bc1d985d90482) (w 0x191c0b0857b1202 0x144c28c894904d2 0x222409b80e70466 0x27a44b24161807e)) (q (w 0x31b4120c6a3171a 0x305c071454b8f7a 0xee4571891b1aea 0x2a845b445d98a2a) (w 0x23e42fa854c8ec7 0x29d438e45f58aba 0x152c2ec89498bc2 0x22f428a86a3171a)))) (q (q (q (w 0x13ac227454b8166 0x165a275c3b915c6 0xc844f1496589be 0x1dfc16083fb07fe) (w 0xdcc47189650aa6 0x1204242803b08a2 0x175c2e8866501da 0x18142758a9b0bb6)) (q (w 0x2cc09b81c30a3e 0x322441544eb8996 0x20ae00686368eff 0x20ac6a0888f0e49) (w 0x1dfc06d8ae30bc2 0x153c39485550946 0x13ac28a86a30aa6 0x97c13482650486))) (q (q (w 0x70c059854b04a2 0xfc444813701ce 0x2c5c3b244eb82c2 0x8441268d75136e) (w 0xdf461e454b8496 0x92c61b8d6519da 0x27fc5d386e5162e 0x70c28f854b113a)) (q (w 0xfc444813701ce 0x92c108824d02c2 0xc4421b421189d6 0x15742a5c4030812) (w 0x90460283b9074a 0x15745ba42418d46 0xb441a089808eff 0xbcc552843710fe))))))) (q (q (q (q (q (q (w 0x1dfc58c882b8006 0x90444e8901074a 0x93410885150d46 0xfc44480e70386) (w 0x314a108c4eb02c2 0x2fc23bfc3b91236 0xb546d284ff1a82 0x361c552843705a2)) (q (w 0x265c0bb8003006e 0x147c3bf8901049e 0x2e9c372487f8386 0x39c1d9887f1b12) (w 0x147c132825f09d6 0x84413488230386 0x4dc444803f02c2 0x13fc446843690ff))) (q (q (w 0x100c2048da50622 0x147c411887f1236 0xfc44480e70386 0x9a412f84eb02c2) (w 0x265a188c21104ca 0x20ae480824f1056 0x313c3378d910f89 0x350422885e10902)) (q (w 0x2bbc09b8b690b2a 0x152c1dc882b174e 0x14543518823074a 0x13ac10882690622) (w 0x222407381c302c2 0x23041264161807e 0x34f403389210166 0x146420584a91742)))) (q (q (q (w 0xbb444588f68423 0x12bc20385ab0766 0x248405980b5016e 0x1df44258d3d00ce) (w 0x2e844268809100e 0x39c28c821104d2 0x107c20d840b026e 0x2c8c69e42118842)) (q (w 0xc46059840b11f2 0x34f434485b118ad 0x97c134826510ee 0x2cc0e1851f0622) (w 0x352c2ec8d988623 0x2e3420588f91742 0x3662275c5150d46 0x90c5d08d4b15c6))) (q (q (w 0x145435184eb04d2 0xee46a643118622 0x102c47c8ba113fe 0x2e843bf8d4c89d7) (w 0x3532275c4eb04d2 0x145420588f90482 0x2e9c5a8424189d6 0xba41dc882b05ba)) (q (w 0x1a242038403074a 0x9945d0884d1012 0x1a8c5c6824104d2 0x84418884eb0a2a) (w 0x70c0b0840b0842 0xfc444813701ce 0x16242558c4a82c3 0x171c52c4211973a))))) (q (q (q (q (w 0x9440e183ff07f6 0xc461fe84d08483 0x34ec45f881109ed 0xafc188840105da) (w 0x124c120844f0646 0x2cc30286470a26 0x9a41228d77026e 0xfc4448137117a)) (q (w 0x90628c80b302c2 0x35ac54d8a75072d 0x33dc2558d8c848b 0x222411985130af6) (w 0x904126824b007e 0x209c65d880a8623 0x14241eb859a872f 0x89458383c502de))) (q (q (w 0x2ed2268c09d174e 0x2fb415644eb82de 0xf841ee84eb0056 0x100c2a582d707be) (w 0x9340c48ccb0a26 0x8943b18bd88057 0xc44015809d174e 0x58407381c30496)) (q (w 0xfc289857b0482 0x1652015c2331112 0xec42b5831194e6 0x12cc16d8ac287bf) (w 0xf7e1ef84090a96 0x93c46089590621 0x2742188c51309a2 0xc44201854b12b2)))) (q (q (q (w 0xac12f826907be 0x4dc07382330af6 0x144c0b0803f1112 0x842015c5190482) (w 0x22ac09742118816 0x17fc19385df0c62 0xaac0ea88b311ae 0x252c42d806706fa)) (q (w 0x34f4403877d1096 0x39c10888771a96 0x106c0e18513026e 0x1122120c421083e) (w 0xc462ca856b07b2 0x23c462b82ed1431 0x20246a6831108a2 0x21dc5d08d3d109a))) (q (q (w 0x39c120825f04d2 0x1464210840b026e 0xae0b0803f0056 0x2d3c4f08d1f0895) (w 0x175c332848108a2 0x35ac1228a75162a 0x70c05980db01b2 0x1ca45398b4e8483)) (q (w 0x70c120824b13fe 0x33b2120c1c30a3e 0x147a122cc371976 0x9a413282451676) (w 0x70c1cb824104be 0x278400282248483 0x15a45d98193123e 0x281a122cb9d0b12)))))) (q (q (q (q (q (w 0xdf445480b30c86 0x2e8469e80671646 0x912188c40b10ee 0x904205831104d2) (w 0x222409b80e70386 0x9060158161007e 0x224c1c38bc70d9d 0x15a41124311904e)) (q (w 0x2902112c9e11b02 0x5ac5d98327831e 0x247a112c0d9044a 0x2dd45d38987064e) (w 0xc44112824b049a 0x56a112c1c3026e 0x2d3c124844b066e 0xc9e47080db01b2))) (q (q (w 0xc9c1258d83169d 0x13444c38b18864f 0x2524059824b049a 0xc444dd8451064e) (w 0x39c11281c30a2a 0x91443a4225826e 0x70c07382250816 0xffc1fd8932844b)) (q (w 0x3b401d88dd0892 0x238445485d30166 0x25645f5856a864f 0x238c1938595072f) (w 0x2846ce871c864f 0x22a42e980eb0bc2 0x28609b89bb08a2 0x284059839713a5)))) (q (q (q (w 0x26ec1b98451064e 0x94409b83111126 0x9a413284cb04be 0x8941348875044a) (w 0x39c0b0802b0482 0x269c015c03f1112 0x2cc6ba8c248143 0x144c46f860517e6)) (q (w 0x35ac0fa8bde82c3 0x46405980db01b2 0x35d410b83c4844b 0x894612824b19ee) (w 0x29043b1856702c2 0x35fc28988df04d2 0x2fea0b0c5130232 0x12ac5c98225966e))) (q (q (w 0x237c5208a9f173a 0x4640b0840b1afe 0x5dc30041618a26 0x906125824d181a) (w 0x7d4606818d17bd 0x18146b580db01b2 0x9a452082410166 0x35f20c6c8df0386)) (q (w 0x9040598d6b03ea 0x90646f81c30556 0x90412f82651969 0x237c0e1851f1712) (w 0x2fea0c6c161031a 0x2e740cc89e1122a 0x90646f82691482 0x92c126818f17f5))))) (q (q (q (q (w 0x3692188c8df0556 0xe24188825f04ca 0x147c1208d3d1712 0x70c0b0818d0816) (w 0xfc444813701ce 0x586050802b11be 0x9a446f822513c1 0x328414a418d9482)) (q (w 0x2482112c8df0882 0x14dc1aa837100b6 0xff411285970a12 0x6640a68b9d0852) (w 0x2cc0c6816903ea 0x29044ce85150a32 0x534383856e831b 0xc446068d75037e))) (q (q (w 0x208c0c6824b1202 0x237c1348a41133a 0x145408c8d7f0a32 0x4dc01f80a10386) (w 0x584015888901ce 0x1af40a4899c8057 0x12a201fcd39027e 0x2bec45a40a184d2)) (q (w 0x1c0a0b0c1c31842 0x170c0b0818d94ea 0x2eca112c4850cde 0x1af46ca88ad15f2) (w 0x6343a281c31842 0x144c3a181a5052e 0x284665802b0e5e 0x284108826901ce)))) (q (q (q (w 0x2902050c26901ce 0x9a414b82118d86 0xe1c0c686bc8483 0x904122840b1126) (w 0xa5c01f87450142 0xac07381c304d2 0x1d242108224807f 0xdf42898743007e)) (q (w 0x14343a285190e6e 0x1c0a050ca6f0056 0x19bc2e181611a82 0xfc3a48421090a) (w 0x1cdc1be85130e86 0x2ce428687450a32 0x28412f802b04ca 0x34e409f85c8807f))) (q (q (w 0x97c1328b39007e 0x1d0401580e70142 0x239c60f403f8056 0x144c28c81190e6e) (w 0xc2c3a282ab03aa 0x1d04015803f134e 0x4c444940a18056 0xdf44d38c1f055e)) (q (w 0x146428687370e8a 0x2ce42108741182a 0x97c13482650e92 0xae015803f0142) (w 0xfe01a83fd1345 0x34243698bcf1889 0x6fc0ff40a18276 0x5863298a90827f)))))))))) (q (q (q (q (w 0x2c7a0c6c1150de9 0x73404481bf8042 0x4ec02e81db1242 0x7fe2ce85c30466) (w 0x2eca01bc037123d 0x2942112c9e117b6 0x4440df4241885a 0x1740ed8921039a)) (q (w 0x140c67541bf8276 0xaac1328c311a5e 0x16742e181cb03aa 0x2e3437881a500ce) (w 0x142c5b3850f0df6 0x1ae2122c6e90dc2 0xaac53a81d510de 0x9944b68c30852f))) (q (q (w 0x16742e1829704be 0x91428586fb034a 0xe3401586e10dd2 0x1b8437681fe848b) (w 0x29d435c82450dfa 0x6fa0ffc02b1452 0x350435c859d0b86 0x7fc12f82651862)) (q (w 0x1b8437482450dfa 0xac1198a290dda 0x6fc01586de837f 0x5dc0d28d9283ff) (w 0x2cc2e1824d0e3e 0x14643868c970b3a 0x7fc13381bf0a26 0x9140df871c848b)))) (q (q (w 0x1c0c0ff826714de 0x23ec61a41bf837e 0x179c24784b10592 0xaac46f82191466) (w 0x7fc1858d2083ff 0x1bc2122c2ab03ff 0x144c28c8a8911ce 0xac37e82ab03aa)) (q (w 0x63c0fb8a330df2 0x70c122816b02d2 0x9160df82ab0056 0x6fc15581c303fd) (w 0x3ff 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3320711202731244797958),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,8597119583838906024081),(21,7121267441558748520473),(23,101167351849095),(24,118211594018951),(27,1035937327380496551),(31,119310837670039),(33,7674638261116055175303),(39,1040449725517127830),(44,342309857845723142),(58,932341339932188702),(69,11677712430),(70,513446645296685062),(80,58337017233056073467043871),(102,118477903405421912725274630),(112,117659959230615),(113,1026919683100868776),(140,12550856885),(146,990891434562527385),(149,32947139744653367101161538),(159,8855504605810728960144),(168,80273610948643),(173,873790146729820294),(174,873792345753075846),(175,873796743799586950),(176,15827824379233628250134),(177,26911473698),(178,873791246241448070),(179,873797843311214726),(186,1026919682631073959),(189,161631296610310),(190,161631833481222),(197,819750800968704134),(198,981868285610156056),(203,594274090083935937877033230478),(211,129207382007947),(219,1053937981860438154),(220,1053944579064422538),(223,7121280982596482482223),(255,477900472504124073941620473903),(256,1080969475564880016),(257,133605428519127),(259,30225580726326077035921414),(262,936862535503691847),(264,75264598469620856327176375),(271,837769598330101906),(272,1089973376620331187),(273,1089971177462849682),(274,599232499111769452597506064552),(288,9187518998431128805529),(290,477900472504052016347582545967),(301,4427668968992734986264),(304,65288746582760457151651976),(325,1360119526280519694),(327,102816619511955),(333,6711361570),(336,117660227911766),(339,118207567044679),(349,6643924998),(354,972895730301067417),(370,1468216364308684806),(371,1468220762355195910),(376,1040450275608486038),(378,8523328107792261324935),(380,1035945575865450695),(381,963883583378350214),(382,69521204589668203077222534),(383,1035945575462789254),(389,1090003613928349879),(392,7121285486749557293206),(399,1121529913046163637),(402,109416974248172158869528623),(405,1486246157188956235),(408,15772377293),(414,981897982156300426),(415,1053955576194228362),(416,1053962173263995018),(419,200118633341003),(432,1121529912375042229),(434,100949253964441708053258310),(448,8929151952371149840465),(454,16712081601),(460,8633913996085943459883),(461,131955691233424),(464,1094498968963309715),(466,133605831139541),(467,540489686356394018),(468,14765236257),(469,12470404365078758055954),(470,103375480398456633684475911),(471,130305953980587),(480,981902380739747986),(481,1089988771796639890),(482,1089990970819895442),(483,1089990970954113170),(484,827042477165307855321470419016),(498,8154420235271450837128),(500,16376537323),(514,968389381894357081),(529,2434136767347830231678982132613144),(530,9187505488733838868674),(531,8412692696941886718105),(535,9187505488733100589209),(537,8929206035155875692742),(541,12322848430735546228806),(544,1026942224498704541),(550,1117013116661907613),(559,120410281869469),(565,28723126303),(566,12618090910408166268998),(568,2332702436106670014641409597054993),(575,136905507012792),(580,23757406307),(581,23757471843),(582,122406174417886809864421391),(584,1090000867967975594),(585,16242262243),(591,16711983320),(599,74962366974176557190545558),(605,931039717589282765553613340744),(606,197920146923592),(607,1121530463808970936),(614,1080992019110232232),(615,74962293209714411527602344),(619,1040450275608510665),(635,1026941125658214594),(636,120956816400529),(644,1080994218401956012),(657,316949224232488240312916312096),(665,136904835825849),(667,130307833077937),(670,14698496093),(671,13651113095330339184727),(684,204517015437396),(685,13726043988680449474610),(688,1121529912375025817),(693,1117027414004367540),(696,911162559004888571988586995760),(697,1693423836756484184),(700,13872496536164938293303),(705,13355929156955920621615),(716,1117022464725639347),(718,28992077918),(725,1751936541212688390),(726,12550594707),(727,1769950939722170374),(729,1094504467058352298),(730,26039058466),(731,1823994135250616326),(732,1842008533760098310),(733,27448344610),(734,3449143),(735,316946806048744554688024018976),(736,576512435524599840),(737,3547439),(738,27717009502),(743,133048557846562),(744,3449113),(745,3514649),(746,13624631435),(747,3383583),(751,3514655),(753,26374602786),(754,14499591248083033849922),(756,3187043),(757,27112800290),(758,12550791341),(759,3186983),(762,9187573047676252913815),(763,3383599),(765,16624574905800796888285198),(766,3481903),(771,950361788171845811),(773,4722789852024635015190),(775,3547447),(777,12550791307),(778,96718788444595699400957984),(779,14362878038),(781,80273610948709),(783,136905507037357),(785,3547457),(786,118761685926023),(787,247613398103517356855681761286),(788,3187015),(789,14697603147),(790,869297543963713689),(791,67963555842068352477073370509482319890),(792,15052993570294320398402),(793,80273610948638),(795,126453636219014),(798,3383631),(799,423388948413816857),(800,3481935),(801,3514703),(804,282280555275775397087943393298),(805,30226576990133590396829762),(807,2892119),(808,3449175),(809,3514711),(810,8892357580805304238225),(811,8377170021389043361204896317169738),(812,3416411),(813,492728548786953075409384194062),(814,893021),(815,58280827969570),(817,1089951383434608754),(819,316941063208415568323806494742),(821,316946806196372558170414243872),(822,1080944184179867760),(824,85771705991302),(825,534855084556336815274632355976),(827,10738704477),(828,1121529913650462902),(830,3416427),(831,3481963),(832,963870386016665623),(834,1040450275608019079),(836,1116991675178483832),(838,1802357),(839,819738705199775883),(840,1099011914909311159),(842,3416435),(843,3449203),(846,1053922586415644778),(848,316949224343168706955740381216),(849,15705358563),(850,1859759),(851,136355885244595),(852,14765695187),(853,62128581705807),(854,2892111),(855,27918336094),(856,28186771550),(857,28455207006),(858,4722762847470307696671),(859,4722848418613416312911),(864,837771247530205330),(865,9187573055373639614641),(869,30225580672271335293075471),(881,684627416971264024),(882,16376488109),(887,106115221422129),(900,1396214294534086678),(904,16175038669),(916,1035943925054292115),(917,50583440990233),(933,75264598451605360051028162),(934,783706608773414958),(936,819735405792378934),(938,837749804301860922),(940,864771402066083904),(942,21542994014),(944,927821796849270862),(945,134156526633137),(946,963869287847886934),(948,981864992377716826),(949,4722875449007474868272),(951,134706483585211),(953,133605830910133),(955,16309256405),(957,133605831188693),(959,133605361377430),(962,13651113095330338922539),(963,68916852360328629752225986),(964,9039931532844889342146),(965,117660630597718),(966,1121528264047395029),(967,8892393620597372199057),(968,86321931649169),(969,16712040629),(970,75264598474123358187970760),(971,9187505490382368080066),(973,1089988771796639931),(978,1089998668676251814),(981,869296444452053046),(1018,38690090763108074094198816),(1022,544987238133006368),(1044,1292559484488859662),(1073,1094495120471548102),(1074,200118431989836),(1075,8855301942176215605295),(1076,1504246261309063238),(1077,1504264403250921542),(1078,1026942225639678146),(1079,11142049619144025038865),(1080,126456320188447),(1081,15436824762),(1082,136354878128217),(1084,136354073100408),(1085,2596381181641910281517685511733265),(1086,3449209),(1088,6862873409089941487648),(1089,106115020038177),(1090,1585315452715278367),(1091,126458468450335),(1095,4722911482202540408888),(1096,23690477662),(1097,576512435256164384),(1098,131956831551569),(1099,131951059673118),(1100,3689727158896883679266),(1101,16711909557),(1103,16712098012),(1104,8412670175645416308881),(1105,120960977592459),(1106,3547423),(1107,16308986003),(1108,28723642462),(1111,8412683683694915035271),(1112,1080956830509563958),(1113,11142315338119512449038),(1114,91280762353385084899541006),(1115,1020099166546584232057572294688),(1116,8965991420966902775942),(1117,11437526296992653131814),(1119,34155401386895302713409567),(1121,1288059732078305294),(1122,837771247731761298),(1123,16375980203),(1124,1121523864993988761),(1125,136905506832562),(1126,869297544836251801),(1127,963850593868234838),(1128,3514721),(1129,2892097),(1130,1085473625417785504),(1132,120959232483488),(1133,1121526614914212056),(1134,14698537165),(1135,229),(1137,1876188),(1138,26599578080260235488075790),(1140,232749654376493142173167042574),(1141,106114617548960),(1142,797207507151290400),(1143,1040432131183337622),(1144,1026942225773822146),(1145,1117010367546597430),(1146,1121530462063755417),(1147,14315123807345938333762),(1148,136905506881720),(1150,986407080079573139),(1151,6752183951195412414550),(1152,14430003350),(1153,132504104665263),(1154,136905506963634),(1155,136905507012824),(1156,136352327802993),(1157,16644055070),(1158,16644571265),(1159,136351656714294),(1160,132504104575136),(1161,1089997568291299411),(1162,15772115117),(1163,986401029074690196),(1164,16644882561),(1165,16309330130),(1166,232756605441688001758707834902),(1168,4722789838828884639758),(1169,16644964481),(1170,16711983288),(1171,842274297670213779),(1172,3481969),(1173,98967590600860),(1174,1116994424628682904),(1175,96718788228417968880746513),(1176,12550856851),(1178,1794243),(1179,4722911475605470642232),(1180,12550873269),(1181,1531955),(1182,14765629643),(1183,450396248902615046),(1184,8929264583050610270409),(1185,1693419988129865753),(1186,11142315338119445266446),(1187,1116998270905163831),(1189,9150639005139001606187),(1190,14161502355),(1191,121510733398094),(1192,95),(1193,864757652734271518),(1194,1116999922856960055),(1195,8412701701392228221122),(1196,1117027414004408500),(1197,14698561693),(1198,7969930299079226622057),(1199,14765433011),(1200,958557),(1201,1103514963975757970),(1203,13577380161131182161968),(1204,12953452601),(1205,15436431418),(1206,136355684163757),(1207,60453412252694212653424774),(1208,13577871088677286715472),(1209,1080959577744744497),(1210,91282533492991351870316558),(1211,819738700904062999),(1212,972895730905194646),(1213,133605361377482),(1214,118211594215559),(1215,8412710712439907877058),(1216,936862535503896711),(1217,14698561741),(1218,1103501219409182857),(1219,968389382498336903),(1220,1116998273120706712),(1221,1026942225236975816),(1222,13356510183438378950698),(1223,75264635363109006095352008),(1224,1914089222441615402),(1225,1914056233065988110),(1226,69519986937908557633470598),(1227,8486326530506415587462),(1228,9150454355355659141272),(1229,1094477526070509718),(1230,136902151168160),(1231,1666466566462398514),(1232,783705505234690097),(1234,12987016786332369551377),(1235,16308986039),(1236,1094495120471548054),(1237,828762948696940713),(1238,15772115083),(1239,1121530462063894697),(1240,136905573990569),(1241,118211594494102),(1242,8154384215269987958920),(1244,1094498968359362743),(1245,576512435524665376),(1246,118761685827667),(1247,2028466291749552967052931537059858),(1248,14765744211),(1249,1089991520709730461),(1250,109413823348873),(1251,106115221397657),(1252,130306893635789),(1253,1657386792527921231),(1254,106390195037557474279890976),(1255,869295894494970001),(1257,1998941),(1258,118761684885575),(1259,1974302),(1260,106113609965617),(1261,1049444827861950624),(1262,69521204589670402503540930),(1263,111225898279994890541080623),(1264,8486331036855090659496),(1266,16376307923),(1267,1745107),(1269,15906595021),(1270,130306826453197),(1271,1121530463808970968),(1272,16712098028),(1273,136905507045596),(1274,104576031423286146071412815),(1275,1080992019110232231),(1276,74961333870937287085834423),(1277,75264598415571615095644354),(1278,16376094893),(1280,128106058088617),(1281,11437373169657520209951),(1282,1040450275608510671),(1284,96718234826095207838384153),(1285,12953321521),(1286,1121530462130938039),(1287,450396249506594822),(1288,12953321529),(1289,232749654376493142173167067150),(1290,1089973926577488018),(1291,16443203765),(1292,118761685827607),(1293,36573216146123571549315086),(1294,132504104468625),(1295,8634067138824441004170),(1296,504460889337430050),(1297,14765744203),(1298,8412701704141745488066),(1299,23576710133423742791073798),(1300,106115154288793),(1301,1062974870412394690),(1302,1933405),(1303,599233709292125307270466224332),(1304,1765458337761648646),(1305,1094477526137757862),(1306,8117143919711268569144),(1307,16376537261),(1308,13577853097918277230672),(1309,8412710713539151020189),(1310,972895730502123655),(1311,4722875441310759247904),(1312,136902151168176),(1313,8929061901822569136274),(1314,1666452823103922226),(1315,1121523315238314134),(1316,111834825621627465345155122),(1317,8412701696994047443101),(1318,1121502421899804825),(1319,15772385453),(1320,75264155639668449299849369),(1321,136904768413877),(1322,616564265785070719723181252782),(1323,14765629613),(1325,215507366371334),(1326,15906726075),(1327,1121529911972421813),(1328,1121523865061089449),(1329,1121523315305275561),(1330,846849517793882950767603204168),(1331,8929206035155875651785),(1332,995415378108162204),(1333,34155844131274919848198178),(1334,23287824478),(1336,10551929453568162258958),(1338,106115221397649),(1339,136902150955161),(1340,869297543158374545),(1341,13614273638832905256992),(1342,4169450606598625550368),(1343,1089990971155439762),(1344,990878239953158289),(1345,316949224232488235914869735456),(1346,1121523315305160857),(1347,14697603155),(1348,9150675063626861543596),(1349,1067478468563206312),(1350,1080994218401956027),(1351,13023977838920633810992),(1352,12618090910408166268950),(1353,1504264403250921486),(1354,1094481374629412998),(1355,8966104026902922125513),(1356,136903694680245),(1357,5801308950768048489361797980348438),(1358,9039994588188481601682),(1359,1121523315305357481),(1361,15839207605),(1363,972895730904776839),(1364,1116992773347090489),(1365,874050957662513207375844466702),(1366,8043600130098720235574),(1367,15089733922307694649350),(1368,122407096840666035289055247),(1369,133603213615274),(1370,15772115119),(1371,100059920646177),(1372,819734302455095350),(1373,133605831155925),(1374,981904030141407378),(1375,981886985562406943),(1376,132504104591520),(1378,106114214731921),(1379,767614100285683728870908674079),(1380,106114483224721),(1381,100059182276633),(1382,75264044968212307621019794),(1383,7933036814230610911367),(1384,136902151110825),(1385,1103514961828012178),(1386,1695774),(1388,873796744135131270),(1389,1026941125591122120),(1390,8966135548799832473746),(1391,8486470663288824971398),(1392,69521315270132641979064454),(1393,1094498968963571890),(1394,73450582456316567458594962),(1395,64684283546847403920375894),(1396,968391031765778567),(1397,69823878766432928203858114),(1398,599232499111764944048062873734),(1399,134155050057884),(1400,8855274904080005603375),(1401,111829918476942290041921591),(1402,15369437304),(1403,1878064824006098994),(1405,113259361722383),(1406,132504104665261),(1407,128107534688406),(1408,16175030477),(1409,12550529163),(1410,136355214155963),(1412,14698496157),(1413,8080637785668266156178),(1414,120410819158218),(1415,1089991520709853330),(1421,1121523865128444088),(1422,1049465171377447046),(1424,1035947225669755014),(1425,38689094571364202219560982),(1426,12617969311018801094687),(1427,12886081569),(1428,7674710322557778927647),(1429,232759023588511171590498803726),(1430,1585329197416046624),(1431,927847080649941007),(1432,1089970077414260850),(1433,564559297937638673671957897362),(1434,837768498281513018),(1436,98967590600734),(1438,136355684122804),(1439,842272098110210078),(1440,864790096045736000),(1441,995415378779332754),(1442,134156123463818),(1443,131955220938833),(1444,1099011912761753775),(1445,136349912072281),(1446,1117012564556595289),(1449,13023824697839591759886),(1450,27381350499),(1452,101716973584541),(1453,73450730012249808406995078),(1454,1053962723422486666),(1455,106115422855328),(1456,914337389534658694),(1457,136354207522995),(1458,16376537265),(1460,134156526633132),(1461,9003092074696912765099),(1462,99516541018265),(1463,1121502421899878560),(1464,131957100322997),(1465,7969961829223346929810),(1466,9187577558973266985127),(1467,35737886392352),(1468,3383424),(1469,576496490189815840),(1470,120959232352401),(1471,65289410570967669760229521),(1472,38689611206327097360867375),(1473,16308986037),(1474,981843547941068830),(1475,9187573048774153928861),(1477,1914091969341636678),(1479,1044953873154768926),(1480,7674750867601494253710),(1481,1121502422369714342),(1482,128106997809320),(1483,423374102792110105),(1484,9150404799260976144438),(1485,106115154485408),(1486,1121523865061171383),(1487,136349643120727),(1488,136353804386393),(1489,83571004612638),(1490,869295345141883040),(1491,134704335896755),(1492,963883580156223566),(1493,1103483076057931942),(1494,70428415467721786926940354),(1495,1053925882802675799),(1496,106115221545133),(1497,8929061902373466046630),(1499,106113677860894),(1500,1085473625149415454),(1501,1121502422503882782),(1502,1044952773643403353),(1503,9664208929),(1504,73146875104243433854066857),(1505,1080994218401956011),(1506,1080977172481056822),(1508,927841582420713487),(1509,121510733201462),(1510,616555801939071663091001532552),(1511,106115020071065),(1512,9150454355355390812312),(1513,73146875099735434166681735),(1514,106114617442449),(1515,15827882927678319951904),(1516,106115154485424),(1518,75264635363083714307678375),(1520,75264635363083714307678358),(1521,12322933999678222024718),(1522,106113677795358),(1523,13355924648408021327914),(1524,19797934114),(1526,990880438909304976),(1527,1080963428250927248),(1530,16175038637),(1531,14362001466),(1532,124806650757288),(1535,8412526040113757872262),(1536,136902151102633),(1537,103367400738063698075312153),(1538,1099011914909573335),(1539,1094495120471548039),(1540,1026923531660001448),(1541,8412584595156257611921),(1542,68915893003520062491336849),(1543,1094477526137757831),(1544,68915671629080378624761991),(1545,8412710711340798935190),(1548,136904030462136),(1549,136903225057464),(1550,968374535332282392),(1551,9150675063626861543601),(1552,1080943078694838302),(1553,968375087236792467),(1555,614091408353126401925044396204),(1556,15503015966),(1557,11437499272096421175318),(1558,1094495120404078731),(1559,616567892008974100318041473176),(1560,810742502202212376),(1561,1053941280395296874),(1562,1026919682631098536),(1563,927840490828922958),(1564,14631010363),(1565,1974318),(1566,544987237864570912),(1567,10469728315),(1568,963870386016215063),(1569,1035911480870166551),(1571,126455918198952),(1572,702640709861367823),(1573,75264672265580160560324774),(1574,4722789847626051567654),(1576,133053390143579),(1577,1094500068475199638),(1579,279802862029813605686598426646),(1580,3506304),(1581,120407261946004),(1582,8855301948225745174700),(1583,136355549028417),(1584,972895731106341011),(1585,828762947891437703),(1586,1040432681274515591),(1587,6863017558368784269427),(1588,130869909565319121383800866),(1589,161631296610327),(1591,91277588972940015912173602),(1592,747748126183658934179455164450),(1593,5050914272049770234123288969674921),(1594,25994561772653001140486150),(1595,106114684526745),(1596,14351864159359312584710),(1597,3689646084755191750662),(1598,14351864157160289329175),(1599,1121529912375124149),(1600,136902151151776),(1601,117653516066849),(1602,111830066050903126927884322),(1603,87971467567251),(1605,1121529913650503862),(1606,75264487744095128357609640),(1607,136905305702581),(1608,38689795615202894808473632),(1609,1121523314298642585),(1610,510089331044961625543394197526),(1611,510078449015331490871541751830),(1612,106115422945453),(1613,1117024663345430617),(1614,38689094571355955815170065),(1615,9187577548526832779416),(1617,86441664446142054620454934),(1618,708130115438087740064599891993),(1619,8892357580804700258461),(1620,8892357563211104788625),(1621,38689094625429387980562457),(1622,1860013037537542158),(1623,7158165463545855164550),(1624,7600923311622486089743),(1625,316946805606018193319367401504),(1627,1026923531458674856),(1628,475166),(1629,4722875441310490812448),(1630,30226244908205117931012130),(1631,119859250954271),(1632,102265051111455),(1633,119859653853248),(1634,981863887563644944),(1635,927827288299659279),(1636,1523770),(1637,8929264565456276480169),(1638,53175245572228331539964286925090848782),(1639,9187573052621639286952),(1640,8043618165941666365471),(1641,8412616124200396234900),(1642,125908711596063),(1643,130305886519453),(1644,13825065018),(1645,16107659376),(1646,30225580726326075895046167),(1647,12482994207),(1648,36574175430877293685628960),(1649,450389652168523782),(1650,55616823422429918951276689),(1651,824242854582894622),(1652,9150512902143969075257),(1653,15839486109),(1654,1080962878159519856),(1655,7674750846159474008206),(1656,14942272563558670942214),(1657,75264229480686291741327529),(1658,981890284365807647),(1660,103367400738063698075328543),(1661,1026919682966642856),(1662,119860592492603),(1663,91281500236679177088491567),(1664,1085496166009733226),(1665,1053948423730757738),(1666,869297544232272025),(1667,833253902531109015),(1669,134156526633141),(1670,106115422724249),(1671,8892357570358467264689),(1672,702640714290700335),(1673,106114684493969),(1674,8855491099955487432747),(1675,16107405441),(1676,10470162465),(1677,927843781712404495),(1678,136349911556183),(1681,133606770819253),(1682,1080969473886650401),(1683,105563317084191),(1684,837753099681783832),(1685,10201079841),(1686,83568991100952),(1689,981883686357368922),(1690,75264155504543417981370537),(1691,85772107784223),(1692,10470228001),(1694,1117005967486820430),(1695,131951864979535),(1696,106114483200145),(1697,981886983012081680),(1698,1080983764853022751),(1699,1080983769819512863),(1700,8043591158639565955103),(1701,1116994972370542650),(1703,7140022261010161706786314013868064),(1705,981897980947316767),(1706,510089331045065227028534919200),(1707,810742502202146832),(1708,1121502421430018193),(1709,869295894964707473),(1710,7140022271288023457899419649409056),(1711,10201727009),(1712,126454038470743),(1714,6789212565475876470904),(1715,869295894763405457),(1716,869295894763380881),(1718,75264598415575460902961320),(1719,1121529911771070632),(1720,75264598406561664846864536),(1725,1053944574500364319),(1730,990911777272397855),(1735,5801308944721869864786460504481814),(1741,119860593377358),(1743,106115221495953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e7459e8a5d183d 0x5ac156831101f2 0x63c519819902d2 0xaac0ff81f7048a) (w 0x237c1558c0b037e 0xe1c3b541ff837e 0x2cf437e84f303b6 0x97c13489a70616)) (q (w 0xac0ff8267037e 0x1ae46a086de837f 0x99c1328c31037e 0xae01581ff04be) (w 0x6fe15f8337195d 0x7fe37e8415104d 0x1ef2122cbaf1049 0xaaa133c6e9082a))) (q (q (w 0x1054367429797de 0x70c43342bf8d72 0xc9e11989768593 0x25b21b2c46f06c9) (w 0x11dc48e4389871a 0xf7e2d38614872f 0x2e42237c4691399 0x125c1d3448f861e)) (q (w 0x11d623a8b2a874f 0x3292095c4990255 0x4e443d447388e6 0x12c61368d348953) (w 0x315a265c9351495 0x55c103446988d2 0x13462d48cb2840f 0x11ba23bc4771645)))) (q (q (q (w 0x169c4ef446f8b42 0x12c60b584b089d7 0x19aa2a5c5a30fe9 0xdfc1b3456f8b4e) (w 0xf5c16b8a1e8af7 0x1faa2cdcb5d0786 0x16c615a880308da 0x2f622e3c1bd1869)) (q (w 0x6fc22545c997de 0x17660dd81b6837f 0x1532188cc990621 0x76c36b45e18582) (w 0x22a22f3c1a51a2a 0x104c3de416182c2 0xaf416789f88c03 0x185616f8a188c0b))) (q (q (w 0x332a323c16b1781 0xee4223466b84ca 0x135e26b82dc8dbf 0x1d0a376c2650c8d) (w 0xac0454707916a 0x1ef64d589e08ed7 0x1c823f5c4131045 0x1fd64498b470292)) (q (w 0xac2300c6010f99 0x2e94623480783ca 0x2d42dc482591d6 0x32ec409482b816e) (w 0x4c4433c51d109b 0x4c428e87f50ed6 0x2e6c41247f58ed6 0x1fd63b587f5104b))))) (q (q (q (q (w 0x1fd443a81470e39 0x22ca3fac76b104a 0x1daa412c0671416 0x1daa3fac7f50a22) (w 0xaca3b5c7f50a36 0x6a461a47f583d6 0xb2c160860490ef 0x21ee06c88fc8c0b)) (q (w 0x21fe6938d2b0e61 0x22260e48cb1039d 0x222e3db81410dd1 0x223610c89951335) (w 0x265a106c3730419 0x23fa44ec21701b2 0x27452148ab81ae 0xe3c1b8424f849e))) (q (q (w 0x113c22583ff11e2 0x3022456c06b066e 0x2a2245ec295035a 0x8640af89ad035a) (w 0xa541498217041e 0x204a460c76b0fa2 0x96425448d7866e 0x238637c86d50e82)) (q (w 0x4ba456c00f1159 0xdf403388b70bae 0x96464848e783b2 0x21fc460808b0df2) (w 0x6b461348fb8ed6 0x247614a8293036a 0x223448e491f934e 0x8640b08804911b)))) (q (q (q (w 0x58614a829302ba 0x24d40ae8ad90531 0x33c46781610ed2 0x72a14cc0b301ae) (w 0x16740b085c3025a 0x68c10b88ff0ed2 0xa1465c82950526 0x58614c808b03b2)) (q (w 0xa54149821702b9 0x247c0b089350533 0x2a220b0c8fb1182 0x22f44d6816b02d2) (w 0x223406b89a71042 0x22360b0841311f6 0x23c413580490ce5 0x35c5734049917a))) (q (q (w 0x19ce009829884d7 0x23ec446826b11fe 0x58666d81610826 0x22363e984511145) (w 0x228e6a58d2d1699 0x1d0445688e71025 0x1f7443988e1107a 0x584045876b01be)) (q (w 0x199a456c0b30016 0x113c225839d08a2 0x199c19b884c8ccf 0x35c3c5841310e6) (w 0x5843b580b3115a 0x22b653d852a909b 0x21ca460c1d91505 0x32ec44648e182c2)))))) (q (q (q (q (q (w 0x190c5f1488d9376 0x1e1c4548b2f0fa6 0x100c20383b105be 0x223420584130f16) (w 0x1c72446c00f0fb6 0x22fc40948e788c2 0x239c2258323066e 0x23061be88c0917f)) (q (w 0x101c1d887871026 0x102c209878b0806 0x223441e8741117e 0x22c3b5884d11c2) (w 0x1d02426c00f02c2 0x22fe3ee888d827a 0x23f2426c76b109a 0x1dac3ee48e181ae))) (q (q (w 0x9640a286f891f7 0x1c7444a83df023e 0x25c2e28c3d0c3a 0x1e2a47ec8e70892) (w 0x102c209887511c2 0x18dc3b5887311fa 0x22c47d884d02c2 0x1e2a0b0c8fb111a)) (q (w 0x213620584130806 0x1c82446c3f50f15 0x23ee22488e188c2 0x21421dfc85d077e) (w 0x4f43a2416182c2 0x23fe06b8b4a91fb 0x112a451c0d71145 0x32ec4dd845111ae)))) (q (q (q (w 0x2cb4315886a91af 0xec416f87871026 0x21d406b884d080e 0x102c209878b107a) (w 0x1994321887311ae 0x1dac00785c51152 0x18da46bc1610c26 0x22ac37146738ce6)) (q (w 0x7743c886d49157 0x187412882a90e3a 0x25c04e85c51846 0x21d43c580d7109a) (w 0x1f7431b88670826 0x235c0b0876b0ce6 0x59c073828282c3 0x18144558caf02ca))) (q (q (w 0x4f4381416587d6 0x4f431941678e1e 0x1f4c09e873683bb 0x18161ce895a8b8b) (w 0x22fa0eec1dd0eb1 0x21440b087918ed6 0x4f43a4416190aa 0x15ac1f3812290cf)) (q (w 0x1d763ae892e9157 0xf1416983d505f9 0x16540b588aa85fb 0x5642a248ab917a) (w 0xc0c31348d782ae 0x2a4423680c70182 0x30f4329876d10a6 0x114c358887d0ae6))))) (q (q (q (q (w 0x22a4468848108aa 0x22a432985b11046 0x20c43a089a70fd6 0x114441e88aa8b63) (w 0xf5c09147eb9376 0x35c20183c507b6 0x2c3f5840b10ea 0x16c64d3871d0b62)) (q (w 0x19ca0b2c89d02c9 0x2b7a2d8c8730b62 0x1adc3a142fd85fa 0x45431946738e6e) (w 0x21ce0058b0e8fd7 0xa5414c88ab80aa 0x184c14c491d926a 0x112c4a68b608533))) (q (q (w 0x24d44dd84510892 0x12443a491f8b62 0x112c1eb8461107a 0x17542058935089e) (w 0x1dac48f891d02ca 0x16c449a82990b62 0x2cc06b888c8093 0x5943948aec82cb)) (q (w 0x28d41ce82590df2 0x1f744dd84510892 0x12445486530b62 0x35c43a41658ed6) (w 0xa66205887b15da 0x1124426846111fd 0x1e2a394c4130f16 0x1dac0b284130532)))) (q (q (q (w 0x58428885b10092 0x11245b1824a8093 0xfd40598a3504a2 0xee445486530f16) (w 0x11241ce876b134e 0x11241dc878b0826 0x1dac2d88049134e 0x1e2c1dc872882cb)) (q (w 0x59422889bb0826 0x1dac2d88049134e 0x2134451878a8093 0x1ae20b2c4130842) (w 0x1f5214cc1430282 0x1e4402445b19906 0x1ca6098811a8093 0x261a3c8c04910a9))) (q (q (w 0x20f60028ae9078a 0x213616082bd0801 0x21ca43ac0d915c1 0xc9c3404873866e) (w 0x1a060f88c34864f 0x21ee431884d15d5 0xb72446c3591455 0x2b72451c8451002)) (q (w 0x23fe16182c10026 0x41c086822d0161 0x8b64a3879e8163 0x454490805f0da1) (w 0x19cc39d491f92a2 0x247e48f8d528ce7 0x1f5a497c13d0fbd 0x1d0a499c73b027a))))))) (q (q (q (q (q (q (w 0x17c4614949925e 0x1845a9848292cb 0x1ada030c95106fe 0x131c5304977873a) (w 0x135e48d84d6932b 0x454339499b873a 0x26ae1de821e9347 0x1cdc37881371ab9)) (q (w 0x26436049b792a2 0x263e24f898e939b 0x27462c284a70a99 0x277e09b80b908d1) (w 0x15342a782731355 0x10024f1ca0d0b12 0x254432b49d193a2 0x27a64fa87428caf))) (q (q (w 0x20344fac37d1069 0x27fe28b808a93f3 0x1bc439b81371375 0x4dc3a24a0792a2) (w 0x25444dd86ab0dfa 0x201e13b88069417 0x24264848c5f0fc1 0x26ea177c2ef115d)) (q (w 0x1bc2457c951169a 0x2d3431f4a0d8c7e 0x18fe4a887d70dea 0x100c56e80990aa5) (w 0x28640b288789433 0x143435189a3073a 0x243414284511376 0x4544f4416592a2)))) (q (q (q (w 0x100c06b8a1890f3 0x1a8c4d189e9873a 0xa14228887f0a1a 0x20c20b2c165121a) (w 0x5960b28a1f8a1a 0x135c06b86a31431 0x35744d1839d0806 0x254414288a911a2)) (q (w 0x21e64a888789457 0x118c23284511455 0x21e653688789457 0x243422884d7073a) (w 0x28ce4a8846308ca 0xa144d189e910fd 0x28ac2e28a330d46 0x59461c890d08a2))) (q (q (w 0x24cc1be87fc93d3 0x27a44068839106a 0x5964a8845102ca 0x27a605280d1020d) (w 0x27fa519c2d114d1 0x292e41a89ff89a2 0x296639b837d0e89 0x25442e0850b022a)) (q (w 0x170450f89f494bb 0x2974406895108a2 0x27d60b2890d08a2 0x22fa50fc0db1479) (w 0x5944fa8a3d8a26 0x27441eb8aee82cb 0x27d60b2855d13a3 0x27d435183a515dd))))) (q (q (q (q (w 0x1b024fac1650aba 0x1a8c5d6854f077a 0x27d422084c115fe 0x161424f88f9050a) (w 0x1f82360c1650aba 0x1d124fac5a50b52 0x45467e873113fe 0x1f5a4ffc95104a2)) (q (w 0x9444ff880d1496 0x9bc66749ff92a2 0x13144ff887f04ea 0x11443608c390882) (w 0x16144d8849f11f2 0x242a0b2c1650aba 0x9d62d08839022a 0x1a8c5a489ab0a99))) (q (q (w 0x135c35146c18a36 0xb4c168854d1357 0x14344d1883093ff 0xe7422889a384ea) (w 0x164c250844113fe 0x341c4964a4b9872 0x2da451581310566 0x153c35182ed080e)) (q (w 0x11044ff83bd043e 0x1dac3b185930942 0x292c6858c391246 0x28ae4a8828502ca) (w 0x121c5158b811065 0x1b0410f808b0a9e 0x292c68589230ed6 0x13cc22089ff077a)))) (q (q (q (w 0x59461c85930942 0x206a10fc951050a 0x280429c46c18b42 0x168434449ff899e) (w 0x26ae4d58a188d13 0x21e2500c5a11295 0x22a43cc9511246 0x4ec3688bd5104a)) (q (w 0x16742e085c30262 0x20cc41a873b06fa 0x268c4918cfd10f2 0x59422889ab073a) (w 0x30e42328563050a 0x14e210fc951043e 0x9d43b5456383e2 0x87e4a88165043e))) (q (q (w 0x144c41881150e81 0x2f546af421f843e 0x5245ea48258262 0xb741eb840090f3) (w 0x1a8c1ad84c1094e 0x9cc5fc86e513e2 0x127c2c289b113c6 0x59410f855d11f2)) (q (w 0x59c4dd4165850a 0x11440b2890d0816 0x25dc420421f92a2 0x26ea372c8111236) (w 0x1144372842710fe 0x254448684650816 0x18fa420c21f02ca 0x142c420882f084e)))))) (q (q (q (q (q (w 0x594228821f08ca 0x1aac50687d28c7f 0x26ec21388419a4a 0x1b964a8840b0dca) (w 0x242420588411375 0x1aac422484192a2 0x102c42084271022 0x119431f816508a2)) (q (w 0x140c2b1421f843e 0x4c450e8d5e8ac7 0x102c22889bb0c7f 0x87c0b2827512a2) (w 0x30fc46f8465084e 0x282c4db421f82ca 0x254449188a911a2 0x119446f8427043e))) (q (q (w 0x5942058451187e 0x1cea13ac717043f 0x20e42d088af026e 0x9d423284270dea) (w 0x87c0b2882f08a2 0x5941ee8aee843f 0x110213ac21f0aba 0x10a413a881191be)) (q (w 0x2dba0b2c165043e 0x45439a421f83ea 0x1c340b2c1650fe2 0x133c4ed853884eb) (w 0x1fc66308b72899f 0x1922420c6131529 0xe7432d48a98832 0x196e4a88403080e)))) (q (q (q (w 0x22be3db813d0e5d 0xda4194837d10ad 0xa02484c95106d6 0x27541b54281828e) (w 0x246e4a883290d6e 0x22020aec1b102b9 0xf744ee48819116 0x310c3a0497787ae)) (q (w 0x297c4d88c2e9347 0x1bd24d5c3d707c6 0x59466449b79426 0x2cb40598aaa93ab) (w 0x276e4a8837d08d2 0x246a358c9510d61 0x1c2248dc6b30c82 0x304c2a9860f0166))) (q (q (w 0x114435b839d0b3a 0x1fc42a9470992a2 0xdd41bc88a893c7 0x1adc3fe89bb0226) (w 0xfac38c871f0e06 0x1c944a8853b08a2 0x1c5c3898167121a 0x254469f85c09153)) (q (w 0x283612a84d09417 0x204c22887210e4a 0x145c045850b0f5a 0x59c4a888a90a26) (w 0x143440b47258e1e 0x254440d8ce11153 0x1adc37289bc9433 0x954268883510ae))))) (q (q (q (q (w 0x26f651f885e8dcb 0x114450c850d0dca 0x1104176890d08ca 0x146c045872511be) (w 0x23043d846e592a2 0x1b943d187b50a1a 0x2544486851b0116 0x213c38488308dcb)) (q (w 0x237c486846504aa 0x32a429c48c18d46 0x15342a98bad0b1e 0xe741b9840b0dba) (w 0x1adc2e089bb00c2 0x230441c885b0652 0x1144288808b19b2 0x1c9446f890d02ca))) (q (q (w 0x275437286a30ee6 0x22446ae406192a2 0x254448684510b1f 0x20d438488569123) (w 0x1a8c2288255141a 0xbbc420808b137a 0x114403088131122 0x237c220890d08ca)) (q (w 0x2544372872513aa 0x1924089872c80c3 0x1ff44dd83750832 0x1ed43d487af0d6e) (w 0xfac03087a70f46 0xc04486853b08a2 0x254439288df0882 0x1144506885080c3)))) (q (q (q (w 0x144c40988550f5a 0x18428585170116 0x10ac4cd406192a2 0x114409e887f0ce6) (w 0x1104486846308ca 0x1926392806111be 0x4f449987090e85 0x243423286490d46)) (q (w 0x2adc12a85c511be 0x28f4392806110ce 0x102c26b406180c2 0x1f7c35b839d1376) (w 0x1f5c28989510fa6 0x304c4208d5489af 0x1adc4a3839d05de 0x114435187df0e12))) (q (q (w 0x19264a887d30fb6 0x277c4ed842b0dd5 0x142c3f08731165e 0x1f6c22087d308a2) (w 0x135c32485170116 0x2754231846508a2 0x11043cf87d7121a 0x254439280610fb6)) (q (w 0x19264a8891a89af 0x2cbc32489ad0fbd 0x21044f4808b0eb2 0x21fc21582ef008e) (w 0x110426b8131164e 0x1843ed87d70fa6 0x24344ea846508a2 0xaba030c9510e4a)))))))) (q (q (q (q (q (q (q (w 0x87459982ab0206 0x1dbc4ee8553086e 0x1a944bb877315de 0x275403088df0a36) (w 0x2da43b18bd08207 0x19265bc866489af 0x163e4a889230b1d 0xd5c1ad8d0f13fd)) (q (w 0x25dc28f877308ce 0x163a372c8df0d46 0x135c2b289990262 0x248c50587128e13) (w 0x4c453c8d188e4b 0x1b9428687090e4a 0x275403084510206 0xffc194865a8207))) (q (q (w 0xaac0cd8321109e 0x153c296853101c6 0x1dcc46f8593146e 0x28cc081454f8d46) (w 0x13b426f85b28207 0x254462188e889db 0x72c5eb85fe8b67 0x7540fa813115f6)) (q (w 0x10dc46682ab055a 0x30d43b789dd0816 0xd4c27881a3035e 0x248c2338aef06b6) (w 0x13b43b983a51466 0x144c28b850b0116 0x275446f84510206 0x12d2081c95100c2)))) (q (q (q (w 0x1fc406e831b12fa 0xa4c2a38549095e 0x143417684d7114e 0x12be46f84411a1a) (w 0x13c63608d3d140d 0x18f42d98ab906d1 0x13c43398d4f0cca 0x26da2d9c95115f6)) (q (w 0x16cc485890f0a9e 0x374128840705be 0x14bc29880030556 0xe742a48593168a) (w 0x1dcc4cc813113c6 0x2bec27882050d46 0x13c64a885110116 0x1c02297c9511375))) (q (q (w 0x242c4878a130b42 0x7dc15582510a5e 0x21b418d856301c6 0x22c57d84f10816) (w 0x4c446f84410a22 0x81414a88a70292 0x1a8c3b989990526 0x1844ea8103095e)) (q (w 0x4c42c7895108a2 0x1a8c3b984511332 0x27540308103095e 0x175c3328d4e895f) (w 0x304c05987411946 0x4c40a48b051026 0x22c49187731332 0x144c28b850b09da))))) (q (q (q (q (w 0x40c2328d0d095e 0x275403088df08a2 0x2e143a1406192a2 0x12be4a884828207) (w 0x1702276c1f70d01 0x65436144f192a2 0x2bbc1ee89aa8a9f 0x158e030855d13aa)) (q (w 0x1842ae897715dd 0x2fe46b6458f9466 0x10b44e8858e8b67 0x158e030855d0ac6) (w 0x23e44d882731515 0x164c46f835b084a 0x1842ae89d50ac6 0x16142628a8c8ac7))) (q (q (w 0x163e2ae88df084a 0x13fc2738ab317f1 0x11944d7858f0cf2 0x27c446f84410aba) (w 0x1864ea80610ac6 0x254450f850d0091 0x158c21588808ac7 0x158e3e687b70b46)) (q (w 0x120c17682c51115 0x195c50f86650092 0xdf43e687b70b46 0x146c045448392a2) (w 0x222c12c84d10f8a 0x1f24241842b0dd2 0x25443db87cd0ac6 0x9d422087c70652)))) (q (q (q (w 0x11443e187bf0f76 0x182241c06102ca 0x120e2418563934e 0x59424185130f89) (w 0x1daa241c061134e 0x5944a887cd0b42 0x120e2b180610906 0x2bfc35182431209)) (q (w 0x109447c85850982 0x18413a84650882 0x5943e184830aba 0x26bc1b08b3484eb) (w 0x119430f8441084a 0x9d438687c30aba 0x269c241806102ca 0x2cc202406180c2))) (q (q (w 0x168c4a8860b111e 0x1d4415e87d112aa 0x2400780131372 0x15342aa8553040a) (w 0x9d640482c30582 0x119c21b80fd138d 0xb3c165884d1202 0x15342ae8275059a)) (q (w 0x18416182c10f72 0x2544350406182ca 0x4be4a8812e81fb 0x12120b2c95107e1) (w 0x2544240427592a2 0xb364a884428597 0xfda1b0c95108f9 0x25441fc43f192a2)))))) (q (q (q (q (q (w 0xfd64a883f487ef 0x22da1f9c95107e5 0x25441b343f992a2 0xda64a8836886cf) (w 0x24821b5c95106d5 0x2544474440592a2 0x110e4a889a4886f 0x223a23ec9510c15)) (q (w 0x25442ce448192a2 0x12164a886ae8907 0xf222b1c9510d65 0x254431743c992a2) (w 0x10ee4a8843a8b1f 0x2992045c9510115 0x2544449459d92a2 0x182e4a88b968b83))) (q (q (w 0x30f22a5c9510a95 0x25443fe462f92a2 0x1a064a88c4c8caf 0x12a2350c9511929) (w 0x254464e44a992a2 0x1ace4a88caa8d5f 0x284a361c95119c1 0x254401546e592a2)) (q (w 0x15ee4a8857a8057 0x24da384c9511b1d 0x254464b472592a2 0x1ee64a88a9a8edf) (w 0x22b23b5c9510ed5 0x254402447c392a2 0x1d764a8875c8093 0x32ea0b0c95102c1)))) (q (q (q (w 0x254429147db92a2 0x1ff64a88ca28a47 0x28d2333c9510ccd 0x25443c8480992a2) (w 0x16941c6885c8f23 0xb0e16185e09103 0x1cb22f0c65307e1 0x1cda193cc41064e)) (q (w 0x223e40587a308ea 0x11d637084750dcd 0xa5413988df10ed 0x4ba43bc2ab15a2) (w 0x524391489180be 0x229e0a387229127 0x18c230ac61506d1 0xcaa456c41b083e))) (q (q (w 0x103c26a83f3073e 0xddc25e86310a4e 0xb8c1b4836b06f6 0x18ec33d85ef02fa) (w 0x19040e585bb0b6a 0x177432889290bfa 0x2ec23983970bb6 0x16221bbc1d900ce)) (q (w 0x1c8a1bdc2631756 0xd3429443f3938e 0xe0c332868b095e 0xe0e06d8aa6869b) (w 0x16342c484c50f11 0x12f60338368881f 0x12ba1aec50506b9 0x133226ac37508aa))))) (q (q (q (q (w 0x234413a450595fe 0x1e26414812e8bdf 0x2c06f482980ba 0x199413a48b78006) (w 0x175e3fe837d0bae 0x23e1e5808f0c4d 0x24fa1e5c113106d 0x4bc0e680890042)) (q (w 0x12ba313c8a50b86 0x69443248c18d5a 0x9340c9850490cb 0x170c66641938b1a) (w 0x9bc0c948e98c46 0x4f43a34193885a 0x316446883609217 0x2cc21b0c5a10826))) (q (q (w 0x2cc2486c27704e2 0x2b2448680a9139e 0x4ec36d87230236 0x242c3f181310e8e) (w 0x243e6728b309217 0x242c37f81370e8d 0x246e035807c9217 0x173e14287790b9d)) (q (w 0xf8411480ff015d 0x2c14981230242 0x9d4356836881ff 0x13fc0e046ad86fa) (w 0x76e0ed886e9243 0x21be2d0888110c1 0x2d72440ca910fad 0x85c0ad49378136)))) (q (q (q (w 0x56e126824b030a 0x23e24a3c94d16b9 0x1e224a6c5f513f6 0xb7c25e4951834a) (w 0x11b6329846c92ab 0x25f614a81a30f11 0x22a19ec3530679 0x16a43ee499b839a)) (q (w 0x159c22c8594934b 0x22ae45581b69357 0x26964fa850d1349 0x1a8a116caa90459) (w 0x82411f44a5894a 0xb4c16b8796935f 0x1fb642687ec936f 0x26e64f78bad0b09))) (q (q (w 0x14e24ddc45d0b2d 0x25d43e248db91b6 0x26f62bf89e092eb 0x273e287850d1025) (w 0x1a2a4e8c50f1025 0x16fa4eac52b16f2 0x33a43e945bf83b2 0x2dec494857093b7)) (q (w 0x194c1fb45718ac6 0x277e15689a493bb 0x2dea4f1ca57186d 0x2bdc24249e983b2) (w 0x5540ac84dc93df 0x27fe020808493eb 0x4c41568b590e29 0x1d940fa82ae940f))))))) (q (q (q (q (q (q (w 0x1d960988ac9140e 0x16c24c8c9910ac5 0x33ec14a45b18eca 0xa844e382770ecb) (w 0x1f545e78c771452 0x1b3c41087390272 0x1ce238ac7150b62 0x1b3c38a86f30266)) (q (w 0x24ec21b46f38b62 0xa841428bf68e2b 0x134612884d08543 0x7f249dc4a70b09) (w 0x158a0fec16b02de 0x10bc47c4a078cfe 0x26de22c89b69417 0x12ba506c09d0445))) (q (q (w 0xdf413a4a13870e 0xe1c4b38a129433 0x28a63218c5892cf 0xca44c84a2b86ce) (w 0x28d609d872c9323 0x7340e785e715e1 0x103420886308bcf 0xab40ca8cfa946f)) (q (w 0x193c5484a3f855e 0x3162327c41504ea 0x2dc45444a4b8bc2 0x297e28d885094bb) (w 0x36606c80db0cd9 0x1372532c9a50909 0x7640e444dd940e 0x72c0978c208393)))) (q (q (q (w 0x1a02503c5c3114a 0x29a63e58859034a 0x1012536c06518f5 0x29b414f89a519ba) (w 0x29be44986da94db 0x251a539c38f15b5 0x290411149478016 0x29ee14a82930bb2)) (q (w 0x2a0e0f881f71661 0xa6a545c14516fd 0x14644294a9b8f82 0x2a9649c82aa9543) (w 0x2a9e1568227147d 0x414084831d12fd 0x2aa6033836a92ff 0x18ae549862b1659))) (q (q (w 0x2a42555c14b0109 0x24d43b483a31492 0x16941c688009493 0x2b0e28d86369573) (w 0x4d43718a4904d5 0x18da135c0b308ee 0x1d3413587e90a32 0x198c12182051586)) (q (w 0x2694319815f0432 0x1ac432882170eb2 0x2ae4015426b934a 0x299434a826a9493) (w 0x85c0af874d1492 0x1d12135c2171586 0x1d9403f474d8b4a 0x281c2414a49841e))))) (q (q (q (q (w 0x86453d4ab995f6 0x1be253dc20f042e 0xac2561c741026e 0x4c46af887f181a) (w 0x208c35986f895af 0x166a56cc8310e82 0xafa56dc50f0a16 0xdb416585d90106)) (q (w 0x11242278451052a 0x316420288d100ba 0x70c28f89b70786 0x270c0a789a5124a) (w 0x258c2708590857f 0x113a2c8c4490896 0x30641e1829509de 0x14642cd44ef8b22))) (q (q (w 0x164415f87028b23 0x270c56d84ef14f6 0x85c10c892515ae 0x90c01780090166) (w 0x70c01380db01a6 0x2a1c1fa42bf84d6 0x13be35886510a5e 0x85c10c851d0b35)) (q (w 0xafc045851701b6 0x269456c42bf84d6 0xdcc5248b468b23 0x90c4928027005e) (w 0x1b843278738805f 0x193c40549b78e8e 0x26dc23b88190de2 0x20d41bb87d68c9f)))) (q (q (q (w 0x1bd439d880d103a 0x193c41687ef0ece 0x1e9428c84c3005e 0x15b411985910a1a) (w 0x34c4928ad7134a 0x9ac06d8035057e 0x8640598243048e 0x114451c8bbc805f)) (q (w 0x204c1be8b2d0fb6 0x158c62c892911a2 0x144428e851b14be 0x249456b802f0116) (w 0x36c0698243134a 0x2ccc155402f84d6 0x7fc23886d886ef 0x1d1437e8835104e))) (q (q (w 0x3034015886f0b4a 0xe3415f808b0556 0x34c56b80db0432 0x24017892506ee) (w 0x85c107824304d6 0x9ae44087d4805f 0xafe49281691179 0x1b521bbc38d164d)) (q (w 0xddc4be847180ba 0x14e21bbc1d503f2 0x261402585010726 0x12e0d0831d01f6) (w 0x12c0f483770115 0x38c26389950b0e 0x91c059820f057e 0x2494017800f0006)))))) (q (q (q (q (q (w 0x12e28689d70486 0x3ee212842f01bd 0xba0d0c9a518b1 0xf641e241e98c26) (w 0x7a60f4808a857f 0x15542a183a31265 0x3d453285890d2a 0x16c4485891d0236)) (q (w 0x2b5c0b38b2701ae 0x8641028131055a 0x90c492802f0006 0xdde531851e81eb) (w 0xddc07d846501fd 0x3c00189ad117a 0x6d424840ff924a 0x2bbc2be87a50a3e))) (q (q (w 0xb5c22e835306b6 0x13f43d2851e86a7 0xd4c2ca85970afa 0x3c00180fb007e) (w 0x38c531871c86a7 0x90c492820f0a0e 0x70c07f8353151a 0xbc025892503d2)) (q (w 0x90c10c8217048e 0x13f467980e286ef 0x3c2cb8377149e 0xd4c2c485670b1a) (w 0x7a40e1820f01fe 0x91c017804b124a 0xdde1218219042e 0xb744da89a51571)))) (q (q (q (w 0x664264819f0556 0xa540d18051117a 0x16242c6856706ee 0x85c10c80ff06a6) (w 0xbc00782470166 0x7a40e18243124a 0x1622025c0f50096 0x59a07aca7f057e)) (q (w 0x1d0207fc131023a 0x132445e411d80ce 0x110438e419f924a 0x24940078519033e) (w 0x48c38e419f8b1a 0x6fe00181be8247 0x482057c0af0245 0x2bc091871d01de))) (q (q (w 0x14642c48567033e 0xbc025820f0486 0xff417f40af842e 0x48c44683708247) (w 0x2bc07d82d1065e 0x249400780030a32 0x85c121802f0096 0x3f2017c02f1606)) (q (w 0x784520404b8b42 0x63c2a78bb2815f 0xe3415584b101fb 0x67e015808a8247) (w 0xe9a0f4c38d0d81 0x1434400420f8612 0x86650b8d0a842f 0x5fc1158bb11ac9))))) (q (q (q (q (w 0x15b4126824b17c2 0x1daa123c76b04d2 0x15a461b40af815e 0x1dac134817f17ba) (w 0x146c26640af815e 0xdec11585870636 0x9a449281e51666 0x1dac5c980990fd2)) (q (w 0x1dac13480af0556 0x1d8a057c51d048e 0x2bc0cf42478aba 0xf8404980ac815f) (w 0x24e2b48a990462 0xaac0fa81ef17fd 0x29d44ce814b0126 0x24945c9824b0066))) (q (q (w 0x144c647403384d2 0x294c54c831b099a 0x24e057892304d2 0x38a056c1ef1481) (w 0x2b413489250126 0x367c05789230066 0xce057892304d2 0x248c132816b0245)) (q (w 0x248c0574093815e 0x172410882248247 0xcc40b851d0a32 0xce09182690126) (w 0x24e28c8d6f0449 0xce05785a50065 0x9a45d88c8f186d 0x84628780328247)))) (q (q (q (w 0x22c10881e90055 0xae01985110066 0x97c5cd8149052d 0x1dac60081228067) (w 0x297c28b851d0b4a 0x1ef401783108247 0x29042d288170a32 0x48c057892304d2)) (q (w 0x12b44fb40af8056 0x7a6017824c8247 0xaa108c2691726 0xac4d380af0616) (w 0x2be26489bc8057 0xdc2112c14f0109 0x23411f4231865a 0x97e20982ca811b))) (q (q (w 0x922132c41304e9 0x6fc65741e983d2 0xa5e1698a24837f 0x287a185c4610e3d) (w 0x7a2188c2dd084a 0x53a1a9c18104da 0xdde040807f0082 0x59a1c9c4a10b8d)) (q (w 0x11841d443e192b6 0xff643789a48753 0x2692250c55d0a99 0x1444e44ad871a) (w 0x132600288748963 0x28622a6c5a51425 0x1684024457d8b4a 0xbbe16882ee8093))))))))) (q (q (q (q (q (q (q (q (w 0x24da1a6c5a50699 0xb6c14b45918016 0xb6e4268bac852f 0x1e1a2d8c5a50f85) (w 0xb4c4bb42bd857a 0x103e160840e8b8f 0x2ba327c4971441 0x4dc35940af8982)) (q (w 0x175e2d285d68d67 0x148a047c2b9011d 0x169c2df42b98b52 0x169e5618ad88a47) (w 0x29822d1c5a31011 0x9b412684b5007e 0xfe26181830a32 0xbba024c56d0091))) (q (q (w 0xb3c2e3418385aa 0xb562d286ac859f 0x1f6a177c2631919 0x269435045a98b4a) (w 0x64e06b81928b7f 0x171e13b8271000d 0x12a350c1d71051 0x254c396404b8826)) (q (w 0x2f3c0a38a3e8d5b 0x1e1e28688548d83 0x1e1e3c389230ed5 0x1dae3c385a10ed5) (w 0xb323c3c8df196d 0x9a407e42cd8cee 0x19aa07ec16b0ed6 0x1dac13484c308fe)))) (q (q (q (w 0x35940ba82488987 0x1dac134856d15ea 0x3f626180fc8cd7 0x19de1588b9b0cd6) (w 0x1daa091c3130245 0x9a433b43139482 0x253421a46778ed6 0x2aec12680f90636)) (q (w 0x5fc35188f908fe 0x145c33584c30dda 0x9a42b68af51762 0x25346b846ed8ed6) (w 0x1d2c0308c9e8f7b 0x147c3de84df13e6 0x157447c847f0636 0xac1af824d1766))) (q (q (w 0x1dac134856d15ea 0x7844cd44c38986 0x9a44ef44df83aa 0x2f742e447bd8ed6) (w 0x17263b582690ad2 0x190c1b3834900b1 0x17fc1cb80b7016a 0x19ac5d884df0116)) (q (w 0x172415581d5031e 0x1d1436c837f00be 0x1dd40a381490dfa 0x4c42d287210ffe) (w 0x9a401581770f7a 0x4fc4f840598ed6 0x2ec40568bb30556 0x844134816f02d2))))) (q (q (q (q (w 0x3e426140ad8ed6 0x19ac2ae88f90586 0x19dc134824d1766 0xd263b58211015a) (w 0xcc20585a90e41 0x9a401583491532 0x84405686770262 0xbba015c76b00b2)) (q (w 0xce3b5816b0a36 0x2ecc376855d0585 0x2b433b802b0066 0x1dac02c821104d2) (w 0x2ec4019866a8057 0xc4c07e876b04d2 0x1d92015c02b033e 0xac0f4818f0232))) (q (q (w 0x9a42b68af50626 0x2e9c5ba402b8ed6 0xac1c6876a8067 0x3c07d840e8057) (w 0x244c4f740598016 0x3ee4e68550815b 0x1e9a07ec95f01c5 0x13208cc6f50172)) (q (w 0x13608581090296 0x12020c7c14711d5 0x8742a9419f84ae 0xdfc2784211877a) (w 0xca451542698276 0x4c409081668627 0xe5e43387e48693 0x217a1dec6ad0e91)))) (q (q (q (w 0x103e3d887e104aa 0x130e2cb89710555 0x137e40d85a910bd 0x15463a28067102d) (w 0x357c2a9cbcf1a31 0x183416f85e08b93 0x1eb406487408bc3 0x185e30b878a8bff)) (q (w 0x1f4a335c8df11e1 0x1f2233bc7e106fa 0x9643a446ad86fa 0x301c30b46ed8dc2) (w 0x2ce23b2c40b0826 0x21fa0f3c1e303ce 0x19ca3b5c13117aa 0x20c39c83a300e2))) (q (q (w 0x119443684270e76 0x41c3a3845108c2 0x2942d68841023e 0x1cd455a873f000a) (w 0x18cc036807a80e3 0x26940b3861300e2 0x4c43b5804503ce 0x5a40f3876b1a0a)) (q (w 0x1c60e8829480db 0x862036c16b00d9 0x1b459f8511156a 0x746194836680db) (w 0x26620f3c55d1361 0x79c2d942198056 0x1b6409c86268b67 0x1dd442187ff0592)))))) (q (q (q (q (q (w 0x76429446138fc2 0x80603e82008ed7 0x1e2e3a484170dc1 0x28c17286290b99) (w 0x3ac07683cf007a 0x286c2ed80910ba2 0x3b201ec417025e 0xf42ed80190ba2)) (q (w 0x105c05c86e5025e 0x9bc632401984ae 0x2460028b5a807b 0xa4c14a8215147d) (w 0x3ae23187768147 0xc210ac4130b81 0x144c3ee40318772 0x38c2a78ad085cb))) (q (q (w 0x327a071c2931566 0x7421e7c55d1416 0x9bc63144178c86 0x1736015887e8a9f) (w 0x174601585190fb9 0x189a2edc3351615 0x1264637477780ba 0x8cc14a81a309b6)) (q (w 0x27d424185c30116 0xac4d285630cfe 0x269c28e8b0f0646 0xd7c2e8851d1342) (w 0x75e0eb877689b7 0x1dc436b87430272 0x120c26d87fb107e 0x1474045802b134a)))) (q (q (q (w 0xcd458744db8ba2 0x165219ac9a709b6 0xe3c47889a7153a 0x114447144db8012) (w 0x136c39f813d09e2 0x136e1b9802b134a 0x9bc08583e70b15 0x1fa085c0d30082)) (q (w 0x260412643e78bb2 0x1ef61f382948eef 0x1f0e1b880350eed 0x34c013814f00f9) (w 0x1ef23edc02b049a 0x147400187db0052 0x176c4d389c300de 0xcd42e884db04a2))) (q (q (w 0x7541bb47db800a 0x1f6c037816716f6 0xac4d285d109b6 0x2f0c6754377800a) (w 0x142ed8377052a 0x1419a850f11ba 0x1db441d81d6866b 0x207a1bbc6d50fee)) (q (w 0x125441688470a7e 0x147404544db8936 0x1f0c01687768a7f 0x1b5409c87408bb7) (w 0x4e41bb87408273 0x147424185d10116 0x4e628c802b134a 0xdde36c805d0e89))))) (q (q (q (q (w 0x996411826510a9 0x1b4435e86b30d71 0x25cc5bd46cf8d9e 0x1be412c82b88eef) (w 0x17345d0885510a2 0x20a3e1c50f0ba2 0xac03780410402 0xf9c2748b3c8107)) (q (w 0x9442ed81fd052a 0xc2e881d50552 0x26944d384830c46 0x10428780830262) (w 0x1f0c015813900de 0x4e4037804100fe 0x234413240838f86 0x22fc01589a50342))) (q (q (w 0x1464015808306e6 0x10bc08540838a3a 0xe3c1c588a1099a 0x249428a83e70722) (w 0xbd4020835300de 0x9bc004800302b6 0x20c09c829501a6 0x159c45087bc8217)) (q (w 0x2428a850f16ea 0xa409c806f0006 0x2142014c08303d2 0xac4d28b7b03b2) (w 0x174401482510a1e 0x146408585cd0116 0x1cfc2058c028053 0x2cc40d08653093e)))) (q (q (q (w 0x208441786f70d22 0x5cc24e84a302e2 0xd4c19a802b0052 0xa628e810b0106) (w 0x24a041c1d70905 0x92c5ba80938456 0x153c0c481810a1e 0x147401480d304de)) (q (w 0xa404985888217 0x4e628c851d13c2 0x56e21a8b951635 0x56c18d80930b0d) (w 0x147401489e10272 0x1d12049c10b0a32 0x1dd43e485b518f2 0x2dec0ec87ff1086))) (q (q (w 0x22c00b802b134a 0xa42e8809304a2 0x42c2e6850f0a3a 0x9b46b88bb28127) (w 0x1a8c049816b0302 0x42c01485150a32 0x4e60028bd28127 0x27ca0adc16b05dd)) (q (w 0x2494212898b06aa 0x36c4c380090852 0x24c1b985db0706 0x228c1c386d282d7) (w 0x5ac41e832d05ba 0x2ba400483730bb6 0x24c1c1842901b6 0xac4d285c10a1e))))))) (q (q (q (q (q (q (w 0x5ae04983830816 0x26940b582510eed 0x5ae28781c30056 0x7641b982311145) (w 0x102c2148b7b0b82 0x36c1798ae9107a 0x143c01589a50706 0x1be049816b00de)) (q (w 0x2b3c31083730bdd 0xb64422834107be 0x7540e041818006 0x262c44f41898552) (w 0x14540c088a1159e 0x2ba420584290772 0x24c1c180db130e 0x2694004825100de))) (q (q (w 0x1be0b5850f0056 0x261c12680330495 0xce287851901b6 0x26ea0b5c06f1249) (w 0x20f460884250a0e 0x303c0f4838301b6 0x24a0c0c0090052 0x1bc0b581810066)) (q (w 0xce2e8851d0116 0x1734085842d0705 0x335c0e040338066 0x1b2422187e080df) (w 0x42e0ec85b08127 0x5ae4d285a11a05 0x18ba01bc037080d 0x15f20c0c1d90ae2)))) (q (q (q (w 0xab20ebc3df11a6 0x10020fec9991272 0x3ec2c542019276 0x5645f3877081f7) (w 0x2a3c257415982aa 0x2e445386fe8463 0x4c401587b308ee 0x1e64550881907fa)) (q (w 0x1b0414a42658e8e 0x212409987230dfe 0x1ecc50886e485b3 0xc744b742ef8056) (w 0x20da082c1050212 0x167c1c08c59082e 0x218442e8859128e 0x243413d8911122a))) (q (q (w 0xb6417786ff020a 0x1741328aa11032 0x1d1c10287990db6 0x41604a8099000a) (w 0x9960a58ac91219 0x52c1328d67121d 0x7d46ad872284cb 0x266216ccd671662)) (q (w 0x2b240158b3104f2 0x414132889305b2 0x41604c8213012a 0x12fc42e85a50905) (w 0x29ba132c8a510a6 0x1ecc37282d980ba 0x4ba177c1310056 0x2e4569826505b2))))) (q (q (q (q (w 0xbbc12b88610262 0x1e641028747055a 0x41411182270f66 0xfcc37f42658056) (w 0x414111822704ca 0x29aa082c2930056 0x2a0c1584265870a 0x2e409b840485b3)) (q (w 0x19c1fe802b0f66 0xd1418288f685df 0x2a4c59684bd07a2 0xbd6033837d0b52) (w 0x24445e7890d05b1 0x1c8c0a382f510ba 0x190c46880c518f2 0x1bfc4858c59080a))) (q (q (w 0xff43a3806705de 0x1ecc42388030ef2 0x1e6408287cb0056 0x41428c8818820b) (w 0x27a43cc410590a6 0x1f8c12c8141134a 0x269432442d9820a 0xc2432742ef820a)) (q (w 0x1de417782750e4a 0x1f8c12c8141134a 0x1bfc16c8421020a 0xbbe05c87fc85b3) (w 0x106c20f834d1131 0x1de40ec852f16f2 0x26943cc88471006 0x4143f186ff0282)))) (q (q (q (w 0x106c20f8cbc85eb 0x143c40c852f09e2 0x269442388030ef2 0x4143f186ff0282) (w 0x214a17ac2f510ba 0x312c2ca43098a1a 0x29a43d9825102ee 0x1f8c0a0860b0552)) (q (w 0x4144d284830c46 0x6fa154c2850f32 0x1a0401981a3051e 0x7a427581771032) (w 0x76422888050cba 0x1e642b189290fc6 0x20620dfc105134a 0x16ec45685a90a2a))) (q (q (w 0x1ecc0df87cb0552 0x2de4305834d04a2 0xc2442e81d913d2 0x1e6442388030ef2) (w 0x1f8c37f8141134a 0x114416c8861020a 0x173c628414185ea 0x18c20a0c141106e)) (q (w 0x14bc2e0845306f2 0x316446884d5115a 0x17041a788ac837f 0x2284677428f89e2) (w 0x51427c845b1476 0x50440288490e46 0x189c033881900b6 0x242c0ec88030906)))))) (q (q (q (q (q (w 0x1f8c4d288470ef2 0x1b2a154c799020a 0x120c31382a90796 0x211c48581d91006) (w 0x1e6408287e3134a 0x143c42e42a98ef2 0x5144ff42d98552 0xb741ae8b3085eb)) (q (w 0x2140298047008a 0x2a417a86630102 0x114408f80a50156 0x21242e082cb06e6) (w 0x2344154885d100a 0x120c401862703aa 0x206403388470ef2 0x3164485879905b2))) (q (q (w 0x5040a28105134a 0xb740378b3080a7 0x2140288047008a 0x195417a86630102) (w 0x212405280ab0152 0x334a022c145100a 0x14c20580451516 0x5044028849028a)) (q (w 0x11dc05982a910ba 0x120c401862703aa 0x206403388470ef2 0x2694485879905b2) (w 0xd9a022c723020a 0x112419184511182 0x1de40414051889e 0x242c4d288471006)))) (q (q (q (w 0x11436d81050fc6 0xae2022c7470f32 0xebc2cb40538842 0xcfc1a8807e80df) (w 0x2ae137824a8103 0xda2082c4510a5d 0x11442d1414187de 0x16a41be81408497)) (q (w 0x11428d88528283 0x6140c38048808b 0x2694144847c830b 0x146c3c14187853e) (w 0xac26b42a98056 0xbd6514836485b3 0xc2602f86151121 0xc6e229845511ed))) (q (q (w 0x1bf219acae30089 0x16842d28701071a 0x8244e089ee8683 0xd3e1d48d38869b) (w 0x35646a08c811861 0x6361a7818c86a3 0xab41a889390431 0xd3e0988d371abe)) (q (w 0xd46345866512cd 0x11d43728b9911c9 0x17c3d1435d8542 0x2e841f8405f8d8a) (w 0x17c501860d0ca6 0xc9c09882a106ba 0xbe424787410056 0x81445c803905be))))) (q (q (q (q (w 0xabc12880e10526 0x2da42ae88cd0056 0x1dcc3c3819b0322 0x1c40e981b10556) (w 0x2ad415587870322 0x1a943b985110a3a 0x1fe201cc5ed0a36 0x2daa01cc0390a36)) (q (w 0x7843c38ab30aca 0xe601c81ed03ca 0x285c0f68ab516d1 0x2972038c1e50f0e) (w 0x21dc14a81b30a22 0x17b401c80710556 0x223c32283688073 0x1fc5a38afb140e))) (q (q (w 0xb7c4e282fb061e 0x94403b851f0f4a 0x22c19380050556 0x2142038c0390056) (w 0x11405681d38b4a 0x1ec20f6c02b0542 0x11f43d642f98b4a 0xd0420a80ec85f7)) (q (w 0xbe411d860d0ba6 0xdbc190803b05f6 0x7b422788f106da 0x4c415088df0a32) (w 0xc9c14982050f36 0x68c1c480710056 0x4c42aa81af035a 0x165c1f188df147e)))) (q (q (q (w 0x9ec46385810afe 0x9440b781bd167a 0x62c0098293040a 0x6ec1558a15000a) (w 0x5a401c802b052a 0x6ec2ae8bd08077 0x1c614a802b118e 0x3b601d88df0145)) (q (w 0x6f42cb84510095 0x3b409882a1052a 0x27f2025c02b04a2 0x217a025c04b0aaa) (w 0x68c42a81db0a1a 0x177410285fd0522 0x32402e812f086e 0x12c3da87490dba))) (q (q (w 0x22c150825104f6 0x52c09880390056 0xec0388c9901da 0x19e427380e28077) (w 0x15744f88b691916 0xe3401d88df0056 0x144c0e9852e8097 0x11441c6858d0816)) (q (w 0x1e1c5688199032a 0xa5451f81310076 0x88a038c56911be 0x1c414981b70016) (w 0xe40158569052a 0x161a038c04b0076 0x1e1c56881950332 0x327a071c03b00e2)))))))) (q (q (q (q (q (q (q (w 0xa4c03880e3044e 0x38e2d2883480e3 0xa4c569809517d9 0xa5451f8ad103ea) (w 0x1c42ca889b0f0e 0xec46f802b0096 0x12c01581fc8097 0xa4c082895e80e3)) (q (w 0x1c40988ba11246 0x4c44be40958096 0x22c3a0832700e2 0x204a076c02b0072) (w 0x1d0407680670a2a 0x10a082c0390116 0xdc436782ff03ea 0xb441aa835913da))) (q (q (w 0x14bc22885970a12 0x204c0828b690d4e 0x3b402d806700ba 0x248c03881311742) (w 0x1d0401d80950f0e 0x10e02580390116 0x165c28489ed0b4d 0x2da4353852f08a2)) (q (w 0x248c03881311742 0x1e9a04ac03b0096 0x19c23a84370d66 0x14542708813088e) (w 0x4c42ca85970d4e 0x1d04193892300e2 0xa8402580390116 0xaac12882050056)))) (q (q (q (w 0x25604a804303aa 0x19bc3078a030f59 0x94404a84510596 0x2e8402181d50556) (w 0x1d0449180710262 0x81401582a10096 0xac19340438526 0x10e2878042812b)) (q (w 0x10c36681490e25 0x64472404380e2 0x10c3a0885500ba 0x2e84038808b0262) (w 0xe401582a10096 0x19c12b87148033 0x64045874110aa 0xe402580710262))) (q (q (w 0xac3d686f9012a 0x10e28687b08033 0xa4c544822b16d1 0x1e8c28c8018812b) (w 0x175c02140ed8056 0x1c409883270e5a 0xa845cc878101da 0x6402580390056)) (q (w 0x8ec2f084b480e3 0x2da452e82050a8e 0x143428982510526 0x7d41558191033a) (w 0x2e0c289809481db 0x2e8419380ed0f0e 0xec025801900e2 0x2a9204ac02b0542))))) (q (q (q (q (w 0x3b43c3809503f6 0xec1508ba1064e 0x1c400c802b0096 0x66286801880e3) (w 0x4c43a488970c5d 0x640258ba100e2 0x1b3c02e8404812b 0x4c40458c411246)) (q (w 0xe4015804b0032 0x5342268071012a 0x7f4025803900e2 0xd4200cc02b0096) (w 0x12e2d281db0bee 0x1e2457d85190da9 0x1ec2038c6c50192 0x1c441480c90096))) (q (q (w 0x2b5457d404b8056 0x16941a885f70396 0x22c02586bd0e8a 0x12e14a81a303aa) (w 0x28cc07283dd0099 0x1764455800308ce 0x8a42c983e90a02 0x3f45c1822b0426)) (q (w 0xa4c02581f709da 0xab4098814b052a 0x6431688cd0556 0xa8446f80390076) (w 0x312420240198056 0xe342d28d148073 0x1b6201dc08b1402 0x16842d286dd071a)))) (q (q (q (w 0x12e045803b1052 0x2692038c5a502d5 0x68c14a81c30076 0x2561a089a48077) (w 0xe34344822b16c9 0x3b64d281f703e2 0xa54569800b0bb1 0x91c4d2802b0ec6)) (q (w 0x3f4647822081fb 0x26940158923048e 0x182076c0ed0386 0x246207ec8630a1e) (w 0x4164d2838d0a1a 0x2f415084250805 0x1364341860f0476 0x231404e84a1090e))) (q (q (w 0x13cc1c98295139a 0x27c446f82c306b6 0x944102855d113e 0xac17c8071044e) (w 0x248c13d809504f2 0x160420140bd934a 0xa543c385ad118e 0x8841118a0d0032)) (q (w 0x4144918279017a 0xaac113803b0056 0x244205ec0ed134a 0x5bc0b48afd0502) (w 0x2cf2076c38d0056 0x41468b414d8a76 0x114192890482d7 0x281c57886830412)))))) (q (q (q (q (q (w 0x1d3405c86e50096 0xec0e1816b0292 0xabc0988251017a 0x25401582f900e2) (w 0xaac082892304f6 0x12e05e8293134a 0x345a038c5a50f91 0x1d3408a80e312b6)) (q (w 0x1c41048543073a 0x248c17c8247008a 0x4143b185550056 0x7540e585f90d2a) (w 0x2f402582930076 0x91c022403b934a 0x2414252847e8097 0x169467640bd808a))) (q (q (w 0x62e082892282d7 0x5aa0c8c5a506ed 0x6664d281ef03ea 0x269415781491a2d) (w 0x323c01d81910332 0x38a01dc1050316 0x345a082c74d022a 0x1694400419188c2)) (q (w 0x676139816a8333 0x6720ddc8cb0089 0x31ca0cec9a504f2 0x74a0f6c925084a) (w 0x74e01d8513095a 0xec0e9850b1245 0x3004647816a8077 0xe3401d808b03c2)))) (q (q (q (w 0x1c20e9c9a50316 0xec045811510ee 0x74c0c589a5071a 0x7f62f6808a83a7) (w 0x27042a142218076 0x82461586090d2a 0x227c2ca80450aaa 0x8840388d1708c2)) (q (w 0x94413d80950172 0x38c647816b1762 0x300401581d305f2 0x62c1c6803b0116) (w 0x62c1c6874d134a 0xe340ce4095934a 0x2cd2071c9a50316 0x440038d330fd6))) (q (q (w 0x237c6008787001a 0x26940c5803b0116 0x62c1c68104833b 0x109454c4105934a) (w 0x64082807083a7 0x164c27e819903a6 0x62c1c6819d0ad2 0x38c04a88df134a)) (q (w 0x15a40c8859480e3 0x1c44d2818b071a 0x62c1c68c0102d6 0x1c601d808b134a) (w 0x1c40f081ab1241 0x269401d808b012a 0x216c18988388077 0x24402240718076))))) (q (q (q (q (w 0x4c44758d268123 0x38e0f58a4c812b 0x17ea082c03b13a9 0x55e0aa815702a6) (w 0x5ae30b89a70541 0x12f40c5c9bf06cd 0x7d43c3419180ce 0x66668d8afb03de)) (q (w 0x74a0cec1ef15f5 0x323c3c9801909fa 0x2f920d5c27302e6 0x2bec6408149198e) (w 0x67c4b0852e83a7 0x1d220fac03b0842 0xee402242219746 0x91e29d856a8453))) (q (q (w 0x124a140c8b90089 0x14ec11142f98a76 0xbee29d83c48447 0xb2a13ac03b04e9) (w 0x157402242cb8076 0xc4e01d8576861f 0x112192c03b0ae9 0xed402243418766)) (q (w 0xd6629d83c286a3 0x1121aec53b078d 0xec294436f8a92 0xe0601d852486ef) (w 0x12ba1c3c03b0a4d 0x157c022438b8076 0x87610e80448767 0x14aa10dc21b0089)))) (q (q (q (w 0xec20243b58076 0xf0e4bd80448773 0x25621e2c53b12c5 0xec29743c78a76) (w 0xf7601d847c8797 0x1ad21f1c9f30089 0x14ec21943e98076 0xe961d2804487e3)) (q (w 0x12021f9c03b16f1 0xec25d43fd8076 0x105e01d8482880b 0x1212219c03b0d61) (w 0xec62c44358076 0x111e01d85628887 0x112226c03b0d6d 0x27c402244538ef6))) (q (q (w 0x11f629d894088eb 0x28ba240c8630089 0x27ec02244838a76 0x123e3ca8044890b) (w 0x112249c53b14cd 0x2a5c022449d9576 0x128e5728044893f 0x1702252c53b1485)) (q (w 0xc7c02244ad8076 0x12be4828044863f 0x11225dcc070089 0xec27844bf980a) (w 0x138629d896c89af 0x112273c53b1511 0x30b4022447f88fe 0x13b63a5804489d3))))))) (q (q (q (q (q (w 0x1242278cc530089 0x227c02244918a76 0x149e47c80448a4b 0x1a02294cb870089) (w 0xec2b9452b8076 0x11de01d84768a5f 0x1aba254c03b0951 0x348c02245478076)) (q (w 0xe2629d83888a93 0x1c922a7c5f50089 0xec3b7455d8076 0x158e3bf80448abf) (w 0x1d722b2c53b0c8d 0xec0b0456b8076 0xe861d0804482c3 0x93a2b8c03b0ccd))) (q (q (w 0x14ec17e424f8a76 0x15ce01d879085fb 0x1122bac53b10e5 0x2104022406180c2) (w 0x15fe36f80448aef 0x1122c3c9a70089 0x21ec022458b8c3e 0x168601d86728b3f)) (q (w 0x247a2d1c8ff0089 0x2a5402245a58076 0x135601d84d48b4f 0x166a2d6c53b1155) (w 0xec474459b8a76 0x128625080448b63 0x112161c2c30089 0x31fc02245c1920e)))) (q (q (q (w 0x173e29d8ad28b9b 0x264226ec03b09b9 0xec12f45d38076 0x13be01d84ee84bf) (w 0x3d22edc03b1495 0x14ec53f40f58a76 0x17be01d89ee8bc3 0x2c3a15fc53b057d)) (q (w 0x16cc02245f58a76 0x80e10180448b67 0x67a051c0a30089 0x79c022419f8076) (w 0x17de3b2804483cf 0x130a108c2110089 0xec47644c38076 0x3ae07580448bf3))) (q (q (w 0x112041c03b0105 0xec4f443cf879e 0x8c601d82308bf7 0x602134c03b04d1) (w 0xec05641818076 0x14ec26d40ad8a76 0x6fe01d81be89b7 0x11209cc53b0271)) (q (w 0x26a402240fb81f6 0x182e01d876a8c13 0x1420c4c03b0311 0x14ec50640518076) (w 0xa3e01d828e8a77 0x852018c0310089 0xec17a42158076 0xd3601d834c85eb))))) (q (q (q (w 0x11201cc03b0071 0x1584022403b81fa 0x1160b5804481fb 0x64a0b5c145122d) (w 0x2d72120c26f0482 0x104c41c45618452 0x1d1444b83768c1b 0x18861f9868a8c3f)) (q (w 0x83e1bb820f070d 0x191e3e485a90f75 0x10ca324c5a90f61 0x199e54886638ca2) (w 0xf2c18185ab0635 0x199c06080c70c5e 0x19ce28c87a28c5f 0x1eaa33ccacb0dcd))) (q (q (w 0x2adc3cf82ad1a82 0x19e43858a350d8a 0x229420b46798262 0x1184286871c8d03) (w 0x622341c5030b2e 0x33ec2c686c904a2 0xdcc1bf853903e6 0x5c40b4816f09ae)) (q (w 0x5a620b8623098a 0xff20c4c3950f1d 0xe5c2aa82a10826 0x4c448885030b26) (w 0x143c03043958466 0x1a2628184e10b2e 0x1cac683072a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3320711202731244797958),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,14362878139),(18,8597119583838906024081),(20,963884132261617799),(21,1581239),(23,1121499123834839191),(24,986406525491798130),(25,136903090692231),(27,69521204589650608743833750),(28,5756032695184392445974),(29,8892326057807338586226),(30,1121523313090437255),(31,1121523315976364201),(33,127005807738934),(34,14362230870),(36,126456119214201),(37,1121528264315510898),(38,4381495708741934918596408827347078),(39,1040449725517127830),(40,8080619704192298385422),(41,4464621008333490618393),(44,5050916747324758651723824525041798),(47,7600878292668978028559),(48,995415378846400626),(54,842269347316768798),(55,120960105144491),(56,74962034874184199735730190),(58,932341339932188702),(64,579418205555438929239906271368),(65,247607957531388113819781029905),(69,1425454),(70,767557281178026244116104527878),(71,30226576958603994689978374),(72,8486470661086043594866),(73,106394327428013047157358624),(74,788225052746457119),(80,58337017233056073467043871),(81,1026926830463221874),(85,1121496924475826326),(86,8486484122404553154610),(87,75264672225056010184048814),(88,534854175943384603354314457224),(94,1121524962425192562),(102,118477903405421912725274630),(108,8855405529915917942896),(112,117659959230615),(113,9187347839653445312657),(117,14295474290),(118,132504104575133),(122,9187460449436949430387),(125,616567892599378012461369319538),(126,1121515066619011186),(127,120959165169697),(129,1053962164874338334),(130,62129386946608),(133,34155991723241357808361504),(140,8043600154838469697559),(142,126449139179535),(145,131957033328807),(146,990891434562527385),(149,4021867640762111950914),(151,1288047087694561294),(156,6863013050369096867955),(159,8855504605810728960144),(160,100949475293838794884833294),(166,136355281010803),(168,80273610948643),(171,247723820377620494),(172,1630431714076123171),(173,1121528264047124661),(174,7158178969948368552070),(175,873796743799586950),(176,1117024664419754118),(177,26911473698),(178,1540279456911474758),(179,12886179873),(180,41377110013892974550117749640231772192),(181,8080597228530326208657),(186,1026919682631073959),(189,161631296610310),(190,161631833481222),(192,4464621016580431929376),(193,118210990121095),(194,100617059360889),(195,292766415130648598),(196,8892393620596902437009),(197,454633859402235799525011484646539853447182),(198,684579581168181272),(199,869290946961055897),(200,454633859402235799525011484633345714020370),(201,9187559539076192723097),(203,594274090083935937877033230478),(204,62266800964111097982738447),(206,7600927850414807048207),(207,544999332492271641),(208,3506368),(211,129207382007947),(213,9187559519283507060917),(219,1053937981860438154),(220,1053944579064422538),(221,136903291977842),(223,123314123359377918959812633),(228,11142342363015744405542),(232,12322906976431257542670),(233,9187406396345614196751),(235,34155401386890355515187232),(237,11142342353119804121105),(238,864771402066083873),(243,136903694557298),(244,1121499123901980838),(246,616566683599766914639731294377),(250,66524144730137),(254,12550774830),(255,1080981568514555993),(256,75264635322574959376261330),(257,120960977657970),(259,3689646084756601200646),(262,932356183070220359),(263,13577344132335169568802),(264,1017931725836279922),(266,66526292607008),(267,15503745136),(268,1116998822540869784),(269,100617327632498),(270,102816350888050),(271,1121502421430042769),(272,136349643120670),(273,819754100241612915),(274,62871226962404328078450824),(276,120410953375858),(278,1116998272919207993),(280,4169432585602509176864),(288,1121528263040491673),(290,1053959970750283865),(291,1117027411990839411),(293,544986688108634168),(295,7785363769252576936051),(301,4427668968992734986264),(303,1585333595462623264),(304,65288746582760457151651976),(306,4169414566806020440098),(307,963872585039945786),(308,50582836731921),(309,846816881224440323224990384150),(314,193519952724000),(320,7158178972145177116786),(325,1360119526280519694),(327,15052993568094625726489),(331,120410953392322),(332,83572547919905),(333,6711361570),(336,14362787926),(339,118207567044679),(340,127005874454574),(348,4464621020978478514208),(349,6643924998),(350,8412701704141678436551),(351,1103501769634365555),(353,16376160370),(354,972895730301067417),(356,1080969473349263407),(357,193520221224992),(358,12765867561265159356490),(359,1035949424760234190),(362,4169360520860974448654),(364,9150684070826116391064),(365,8597218685024632193230),(370,15772155968),(371,1468220762355195910),(375,86441110935733452277014553),(376,1040450275608486038),(378,481935193277063238),(380,15705333875),(381,981901281160478835),(382,569518312461471699435135221875),(383,1035945575462789254),(388,6775032974612055878588697816588305),(389,128657693302890),(391,16712114290),(392,616563056268892237742038507655),(393,1693419988130136120),(397,14315123812294747291714),(399,1121520564580032626),(402,1693419988130267192),(403,117659959230487),(405,1486246157188956235),(408,15772377293),(410,1017933926738837618),(414,995415378242396298),(415,1053955576194228362),(416,118211795902578),(419,200118633341003),(420,14765522977),(422,8117553744529989263415),(423,7121285469147303763992),(424,120410819158130),(425,1121499123834757255),(428,963886882650996851),(430,981902380672106611),(432,66526628208720),(434,12322906976431257542726),(435,1504246261309063182),(436,1504246261309030414),(437,1504245711217672206),(439,134704335839346),(443,1657386792527724592),(445,1121515066753458342),(448,1657386792527921232),(449,972895730905047175),(451,1657386792527921200),(452,132504104575091),(453,193520221159456),(454,16712081601),(457,130304208887976),(458,9150670523181648240673),(459,136352327729185),(460,8633913996085943459883),(461,131955691233424),(464,1017933924591100018),(466,124259244089458),(467,65977744687138),(468,14698127393),(469,12470404365078758055954),(470,103375480398456633684475911),(471,130305953980587),(473,136905641074802),(474,1657386792259289136),(476,17594266599438),(478,1116998272918429726),(479,1080984316958097520),(480,981902380739747986),(481,120410953302130),(482,1103499570611110003),(483,1117027412326383731),(484,100957333602311148436799560),(485,6174736416),(487,616563056490262173825807876210),(494,30790016974870),(495,11806425149669892284448),(496,120410617675809),(497,136905037152370),(498,8154420235271450837128),(499,579418808948415062281202778248),(500,396364600662482975),(504,8043753311868605218931),(505,413),(506,1540279456911474710),(507,1540278906820018198),(508,124523824041323385426673696),(510,66528238829624),(514,113652309244507547402698824),(519,9150666030035837517881),(523,432),(529,2434136767347830231678982132613144),(530,9187505488733838868674),(531,8412692696941886718105),(535,9187505488733100589209),(537,420),(538,416),(539,16926990841650492131688462),(541,1504253408134668358),(544,1026942224498704541),(545,428),(547,424),(550,481935743771099215),(553,124259646742642),(559,120410281869469),(564,34155548960833047976206358),(565,28723126303),(566,15827824379233628250182),(567,1585333594590093344),(568,1035907082286784527),(569,86441406191725022686732313),(570,16712040562),(571,355810211233259542),(574,8523377665534265466995),(575,136904768422002),(576,986407080079966322),(577,579422437386274564424498511987),(578,75264044972715907516743794),(580,23757406307),(581,23757471843),(582,122406174417886809864421391),(583,75264524628595319854661746),(584,1062978718233084019),(585,8043753311868269699187),(590,124259378307186),(591,8080646800015688802418),(592,136904365981810),(593,68312389450507019835555954),(594,6863013045421294633075),(596,2398328957001978265617),(598,5906235424),(599,136904365719666),(600,8486470650642897944723),(605,986407080079450226),(606,12322785372643577421855),(607,1099002568590942322),(609,13577794536283472535632),(612,8486488680436113793171),(613,1026941125121343645),(614,1080992019110232232),(615,614091105973980459235259318432),(616,55916988535711858478669856),(618,1585317101915709472),(619,6174670880),(621,1666451723256750181),(622,58830449360938),(623,9150666037728257966112),(624,136355616497779),(627,9150666053125447975027),(628,986406527370879090),(629,13577312604387052888111),(630,75264340161154582020898930),(631,986336702744494102),(632,1026941125993349234),(635,1026941125658214594),(636,120956816400529),(642,8855486620552029077654),(644,1080994218401956012),(657,34155991687204313848209440),(658,16711909490),(659,136903694680178),(660,9187505476087374389362),(661,26391433527334),(663,206716307021912),(665,136904835825849),(667,130307833077937),(669,950359589014364275),(670,14698496093),(671,1695790),(675,355801964828868625),(676,131957100290162),(677,544971292731113504),(678,1585329197415661585),(679,9187496482082259132530),(680,1080977167783157775),(681,869294244153655329),(684,204517015437396),(685,13726043988680449474610),(686,66527433523256),(687,7600761145750876053526),(688,8634062633025789837426),(689,120410952876146),(690,6863017558368448749683),(693,292764765259038737),(695,34156139315207796238442528),(696,8080583679793862803478),(697,136354878382214),(698,986405980030984307),(699,873801143792222322),(700,13872496536164938293303),(701,1504245711217238030),(702,1585329197147611168),(703,990912328974811250),(705,13355929156955920621615),(707,12550856818),(709,136904969658482),(711,8296332496021207130562548075782162),(712,1053962723153600659),(716,1117022464725639347),(717,70730241085243671257890931),(718,103375185250551454533009480),(719,571997215002210520882378014834),(720,8634058124470709272606),(721,107214867447922),(722,539804123670973299462550839318),(723,873801141309194354),(724,62128313196576),(725,1751936541212688390),(726,70730241085226080816947315),(727,1769950939722170374),(728,1072111387911702669827462397966),(729,9187505488181733982322),(730,26039058466),(731,1823994135250616326),(732,1842008533760098310),(733,27448344610),(734,3449143),(735,7600923345158597246998),(736,136904768684146),(737,3547439),(738,113262583201825),(739,8412584594056007590023),(740,106115019964449),(742,1121515067424546930),(743,1103481976277581939),(744,13893034048),(745,486447589735653418),(746,13624631435),(747,34155401386880458299793430),(748,1053939631262097546),(749,48384350666774),(751,3514655),(752,981904029939548275),(753,26374602786),(754,14499591248083033849922),(755,747788327911460538984306098190),(756,3187043),(757,27112800290),(758,12550791341),(759,63779392602162),(762,986405979695497331),(763,8080511648040630501465),(764,97311141593120),(765,508942495779250208),(766,3481903),(767,126456051720215),(768,1117010367815032890),(770,14698127443),(771,950361788171845811),(772,986407080079573106),(773,13577312604387119996975),(774,1117012560395837527),(775,3547447),(777,1072128616654514500039738646542),(778,100953275899579284265820174),(779,14362820694),(781,80273610948709),(783,13577884581332884258846),(784,369),(785,3547457),(786,118761685926023),(787,8782530966338077492384473463119886),(788,3187015),(789,106397795537479051457593358),(790,869297543963713689),(791,164715775270639916533841368610751128010783),(792,15052993570294320398402),(793,80273610948638),(795,126453636219014),(798,3383631),(799,132504104402977),(800,3481935),(801,3514703),(803,8855364999164310536224),(804,8855256858896579870752),(805,30226576990133590396829762),(807,61579698176034),(808,3449175),(809,3514711),(810,8892357580805304238225),(811,66526628151328),(812,3416411),(813,534855082268526168386226962446),(814,893021),(815,58280827969570),(817,343),(819,517963990832963606),(821,121510733349058),(822,1080944184179867760),(824,85771705991302),(825,127005807460406),(827,1080977173152145472),(828,12214255649),(830,3416427),(831,3481963),(832,287),(833,16175030445),(834,1040450275608019079),(836,1117025213370523821),(838,1802357),(839,819738705199775883),(842,3416435),(843,3449203),(846,1053922586415644778),(848,19646778751849431402987537),(849,15705358563),(852,14765695187),(853,62128581705807),(854,1080966170586767418),(865,4464621008333423632416),(881,684627416971264024),(886,1116976274834137118),(887,106115221422129),(889,14362001441),(899,91282533294896190184472590),(900,708167595791243854139286085654),(904,16175038669),(916,10537304097),(917,50583440990233),(936,819735405792378934),(938,837749804301860922),(940,864771402066083904),(944,927821796849270862),(945,134156526633137),(948,981864992377716826),(962,13651113095330338922539),(963,102816418201768),(964,14508844018487257410486286),(965,1116976276444995614),(966,1121528264047395029),(971,9187505490382368080066),(981,869296444452053046),(988,708167596529302768272017711126),(1014,14497112150),(1016,7969961829223347151000),(1018,869295894897623185),(1022,10551893420373096783894),(1027,869290946692645017),(1032,121509458231453),(1042,106114617376801),(1045,15089733908563597926423),(1074,13429720619805338624043),(1076,1504246261309063238),(1077,1504264403250921542),(1078,1026942225639678146),(1080,126456320188447),(1084,106114617417873),(1086,3449209),(1087,12886147105),(1089,106115020038177),(1090,1585315452715278367),(1091,126458468450335),(1092,91281500304216125042147366),(1093,864793393237540897),(1096,10551893412126692392977),(1098,131956831551569),(1099,131951059673118),(1104,8412670175645416308881),(1106,3547423),(1108,127007418351694),(1111,105565598990369),(1112,1080956830509563958),(1113,11142315338119512449038),(1114,91280762353385084899541006),(1115,117657945956491),(1117,11437526296992653131814),(1118,1026923531659968651),(1119,15436611617),(1121,1288059732078305294),(1123,16375980203),(1124,1121523864993988761),(1126,869297544836251801),(1127,963850593868234838),(1128,3514721),(1130,1085473625417785504),(1131,203417369329699),(1132,120959232483488),(1133,75264524646610818211381424),(1134,14698537165),(1135,229),(1136,131956228186224),(1139,15436849371),(1141,106114617548960),(1143,1040432131183337622),(1145,1117010367546597430),(1146,1121530462063755417),(1147,14315123807345938333762),(1149,131956093894768),(1150,131948912058401),(1152,14430003350),(1153,132504104665263),(1156,100954161428869262558674958),(1160,132504104575136),(1165,7674777867756701311112),(1171,842274297670213779),(1172,3481969),(1173,98967590600860),(1174,1116994424628682904),(1175,1053947873034772511),(1176,12550856851),(1177,119859653066785),(1178,1794243),(1182,14765629643),(1183,450396248902615046),(1185,1693419988129865753),(1186,11142315338119445266446),(1187,1053962723153895571),(1188,128655746220065),(1189,9150639005139001606187),(1191,121510733398094),(1192,264937001834009812461609467918),(1194,12323321301549594304543),(1195,8412701701392228221122),(1197,14698561693),(1198,7969930299079226622057),(1202,10551893424771076136977),(1204,12953452601),(1205,15436431418),(1210,91282533493061170858680334),(1212,972895730905194646),(1215,4624936620792319960538468557439124),(1217,14698561741),(1219,968389382498336903),(1220,1116998273120706712),(1221,1026942225236975816),(1222,13356510183438378950698),(1223,9187577558973267247304),(1225,1914056233065988110),(1227,8486326530506415587462),(1231,1666466566462398514),(1233,126454038192151),(1237,16711901397),(1239,11437499272096353927190),(1241,118211594494102),(1244,616567892931419408538531381442),(1251,106115221397657),(1252,130306893635789),(1253,1657386792527921231),(1255,1974350),(1256,16175120462),(1257,1998941),(1259,1974302),(1260,106113609965617),(1261,9150512907648506642489),(1262,1932092074401251350),(1265,8117495246667463852110),(1266,16376307923),(1267,1745107),(1269,15906595021),(1274,199018785882147),(1275,1080992019110232231),(1276,1080983771161509969),(1281,11437373169657520209951),(1282,1040450275608510671),(1284,96718234826095207838384153),(1287,450396249506594822),(1294,132504104468625),(1295,972895730502393991),(1297,14765744203),(1299,23576710133423742791073798),(1302,1933405),(1304,1765458337761648646),(1307,15052993573043837698114),(1310,15772155937),(1314,1666452823103922226),(1315,1121523315238314134),(1319,15772385453),(1320,75264155639668449299849369),(1321,136904768413877),(1322,616564265785070719723181252782),(1323,14765629613),(1324,131955220422686),(1325,215507366371334),(1327,16107561072),(1328,1121523865061089449),(1330,3408064),(1334,2028436574841048498591739681177631),(1336,10551929453568162258958),(1337,8412701700842807967889),(1339,136902150955161),(1340,869297543158374545),(1342,4169450606598625550368),(1344,990878239953158289),(1346,1121523315305160857),(1353,1504264403250921486),(1357,12482723874),(1359,1121523315305357481),(1361,15839207605),(1363,1026926829926441120),(1364,12322780866295170981919),(1365,7674714826158548066440),(1366,8043600130098720235574),(1367,15089733922307694649350),(1368,122407096840666035289055247),(1374,981904030141407378),(1375,981886985562406943),(1376,132504104591520),(1377,15436283937),(1378,106114214731921),(1379,767614100285683728870908674079),(1380,106114483224721),(1382,75264044968212307621019794),(1384,136902151110825),(1386,1695774),(1391,8486470663288824971398),(1399,134155050057884),(1401,111829918476942290041921591),(1405,113259361722383),(1407,128107534688406),(1408,16175030477),(1409,12550529163),(1412,14698496157),(1414,120410819158218),(1422,1049465171377447046),(1424,1035947225669755014),(1426,12617969311018801094687),(1427,12886081569),(1428,7674710322557778927647),(1430,1585329197416046624),(1431,927847080649941007),(1434,837768498281513018),(1436,98967590600734),(1440,864790096045736000),(1441,995415378779332754),(1442,134156123463818),(1443,131955220938833),(1450,27381350499),(1454,1053962723422486666),(1455,106115422855328),(1460,134156526633132),(1462,99516541018265),(1465,7969961829223346929810),(1466,9187577558973266985127),(1467,35737886392352),(1470,120959232352401),(1477,1914091969341636678),(1479,1044953873154768926),(1487,136349643120727),(1488,136353804386393),(1491,134704335896755),(1492,963883580156223566),(1499,106113677860894),(1500,1085473625149415454),(1501,1121502422503882782),(1503,9664208929),(1506,1080977172481056822),(1508,927841582420713487),(1509,121510733201462),(1510,616555801939071663091001532552),(1511,106115020071065),(1514,106114617442449),(1522,106113677795358),(1524,19797934114),(1530,16175038637),(1532,124806650757288),(1536,136902151102633),(1544,68915671629080378624761991),(1545,8412710711340798935190),(1549,136903225057464),(1550,968374535332282392),(1552,1080943078694838302),(1556,15503015966),(1557,11437499272096421175318),(1560,810742502202212376),(1561,1053941280395296874),(1562,1026919682631098536),(1563,927840490828922958),(1565,1974318),(1569,1035911480870166551),(1571,126455918198952),(1581,120407261946004),(1582,8855301948225745174700),(1587,6863017558368784269427),(1588,130869909565319121383800866),(1589,161631296610327),(1591,91277588972940015912173602),(1592,747748126183658934179455164450),(1594,25994561772653001140486150),(1596,14351864159359312584710),(1597,3689646084755191750662),(1598,14351864157160289329175),(1602,111830066050903126927884322),(1603,87971467567251),(1607,136905305702581),(1609,1121523314298642585),(1613,1117024663345430617),(1619,8892357580804700258461),(1622,1860013037537542158),(1623,7158165463545855164550),(1631,119859250954271),(1632,102265051111455),(1633,119859653853248),(1634,981863887563644944),(1636,1523770),(1640,8043618165941666365471),(1642,125908711596063),(1645,16107659376),(1647,12482994207),(1649,450389652168523782),(1651,824242854582894622),(1653,15839486109),(1654,1080962878159519856),(1655,7674750846159474008206),(1656,14942272563558670942214),(1658,981890284365807647),(1660,103367400738063698075328543),(1663,91281500236679177088491567),(1664,1085496166009733226),(1669,134156526633141),(1670,106115422724249),(1672,702640714290700335),(1673,106114684493969),(1674,8855491099955487432747),(1676,10470162465),(1677,927843781712404495),(1678,136349911556183),(1684,837753099681783832),(1685,10201079841),(1692,10470228001),(1694,1117005967486820430),(1696,106114483200145),(1697,981886983012081680),(1698,1080983764853022751),(1699,1080983769819512863),(1700,8043591158639565955103),(1707,810742502202146832),(1711,10201727009),(1712,126454038470743),(1716,869295894763380881),(1725,1053944574500364319),(1730,990911777272397855),(1741,119860593377358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199c194848b09b9 0x16d43ef81a30bd2 0x7044ed87d90eae 0x4f406484130a16) (w 0xe5c49981f30a1e 0xa842818b27077a 0x24441ca86830d12 0x59a0e0c2330262)) (q (w 0x1fe21cac1c1071a 0x622245c521042e 0x11045fa4189898a 0x2c9c28181710312) (w 0x7041c683950916 0xe3428181688313 0x1fe42204169939e 0x6240b8850d02d2))) (q (q (w 0x135a0b4cbf508a2 0x102c1e5439588a2 0x6245fa845102d2 0xea220c4e102d3) (w 0x102c150806105d2 0x1f4465383cb04be 0xfcc33280eb02e2 0x140c220859708a2)) (q (w 0xee11986830312 0x12dc29c83730715 0xec12a83250bf2 0x10cc1f9887d0cca) (w 0x15542cb84510312 0x5a442a85030b26 0x143438e80ed0a1a 0x8ec63582388077)))) (q (q (q (w 0x3b62e48b2681d7 0x5a6004800f03b9 0x17142d0844d125d 0x21fc0988c868473) (w 0x7ce0f98084864b 0x25fc13882770021 0x321c6af44418026 0xc960988325143a)) (q (w 0x195416e80471555 0x64660444d83f6 0x29c220448b81a2 0x113422c87170916) (w 0xd5c26740a78026 0x7ec1c682d10a02 0x1c6c0538d3886af 0x7040988d1906ae))) (q (q (w 0x59c0158679071a 0x29e1928703064a 0x9c613882770019 0xb403d43258566) (w 0x24020844d07ca 0x70469c83250ce2 0xe340fd83570cf2 0x59c68c871b0056)) (q (w 0x3342004c0a70262 0x7ee0fd82b30b8e 0x1a192c13b0029 0x2a419285c711aa) (w 0x29c09881fb0236 0x704004862d08c2 0x7ee0158679071a 0x4c40fd82710559))))) (q (q (q (q (w 0xac33c838d0382 0x11c59441c18c7e 0x16e20fdcb2710fe 0x44c1cf8631075a) (w 0x8e41ba86430ca6 0x17141b083290342 0x10ac287892f0de6 0xc0443f840b0a16)) (q (w 0x4f43e787d90eae 0x39417688be8473 0x2a8c29a8321006a 0x8e4130810f020e) (w 0x2d040548bcd072e 0x114409e81fb03f2 0x5a4230893308ca 0x21fc02381f3014e))) (q (q (w 0x19540988009164e 0x29c0b482dd164e 0x704004846308ca 0x3352004c8df13ae) (w 0x1c6c3c38b3508c2 0x5cc0b681710e7e 0x1bcc1ce8c12814f 0xf7457985ef0166)) (q (w 0xab43b182510aaa 0x11940538131055e 0x10cc34b82090e76 0x1184004802b0cf2) (w 0x2a64038b38814f 0x41e09888eb104a 0x9dc59c85190339 0x12c10c416d8e82)))) (q (q (q (w 0xabc0ea870702da 0x170c083808b055a 0x1cbc0538549082e 0x2ce2025c0090262) (w 0x1d8c0ca822f16be 0x4c402582af055a 0x145403040098012 0x29e28987408097)) (q (w 0x22083c5190e6d 0xd3c6944009814e 0x21fc23081370dea 0x21fc004816d9a72) (w 0x5c40b6870282e3 0x16dc30c829c82db 0x82411f811102f2 0x49e09384170c1e))) (q (q (w 0x128c19a809909e1 0x5ce5e5820282e3 0xdf43d8850d0f59 0x19e420584ad0ce6) (w 0xdf402141958f5a 0x16041e340438f46 0x19e432487a2833b 0x7ce1518c2a8383)) (q (w 0x28b20fcc2670c8d 0x2cc2d841fb8726 0x7e644581f88433 0x135a06dc0db0271) (w 0x1ac0ee413984ca 0x16ec14741dd964e 0x1ccc39e850f112e 0x1cc435e81430e4e)))))) (q (q (q (q (q (w 0x15aa11ccc1d0056 0x8e406f80e704b6 0x1c9c39e82330092 0x26c03a808b005a) (w 0xac39886bd0286 0xcc3c540758a32 0xd720a1c63319ce 0xf0212dc5870aea)) (q (w 0xcdc2c480f50766 0x2282130c06b06e2 0xb7c13083910f1a 0x19441fa83f70816) (w 0x1ce41ce82c10866 0x1641cd426191be 0x149a02cc8df05ae 0x16604d805906b2))) (q (q (w 0xdc419b80f50a9d 0xfdc20582df00b2 0x1a8c219865107ea 0x9bc13080750a2a) (w 0xe7405980490e92 0x26c67380d30e72 0x50c33183f480b3 0xe740598059116e)) (q (w 0x16628c87390136 0x14a03ac519131d 0x1d1403a87490dda 0xac43f8c1d0e62) (w 0xfec16983d901ae 0x12ba029c50f00b2 0x58435185270486 0xcdc19c82fb0a32)))) (q (q (q (w 0xe0c31980530a1e 0x1d602c809b07f6 0xdc20a1c23900b1 0x50c11cc06b1142) (w 0xffc319805300ea 0xb0402c83fb0706 0x2282029c8df0136 0x237c160837113ce)) (q (w 0x1b8c09a83b880b3 0x16402d806b0eb2 0xe0c015809b0166 0xee202cc0d707f6) (w 0x16401580b3164e 0x12a203ac05b00a6 0x1d6400a8caf04a2 0x68c02b40158056))) (q (q (w 0xb041c180150d42 0x7a45d341438532 0x306c2c689f70492 0x1ae412c86dd0b12) (w 0x2ddc28c82510286 0x14c04d80b30532 0xac16480d707f6 0x17602e83b88287)) (q (w 0x4ce37586c90266 0xdc428e808b0286 0x2cc02c80750a1e 0x16606b80530056) (w 0x350a03ac02b0265 0x1d414c805d052a 0x22c00a833700aa 0x26c05982c10a3a))))) (q (q (q (q (w 0x35c1fd838300a6 0x17ec06c401580b2 0x4d428e850f0116 0xac04d87590dc6) (w 0x35c1fd838300a6 0xafc4c7405584a2 0x1a8c28784af0926 0x2a8c14140758a32)) (q (w 0x142462e807f0336 0x143c1b680751312 0xcbc035802b0a3a 0xfec04d8339066e) (w 0x15400a824301ae 0xafc4f2401580b2 0xdbc057405587e2 0xb742b985890b1a))) (q (q (w 0xe0c16080550682 0xcdc28e851911be 0x1641fd809b065e 0xe0c00a8caf002a) (w 0x5604d82c107f6 0x10cc3288ba107e9 0x37c01980290c2e 0x19b412885fa8053)) (q (w 0x26c16080d3195e 0x1474287808b0052 0x26c2e8839d0166 0x14c2e8813d002a) (w 0x2c9c53983708053 0xc015833703ba 0xac07f405591be 0x1545a183c107b6)))) (q (q (q (w 0x2d0c6c2805280ab 0xa412d83c107b6 0x8e202cc09b002a 0xe4045407591be) (w 0x2c2419b80750a3a 0x15416080b306a2 0xcdc00a809b00a6 0xd6201cc02900b2)) (q (w 0x16419b8039161a 0x5600a809b0052 0xe74014c9dd0885 0x2cc12d861705be) (w 0xe600a83ff0136 0xb7c1ce8029119d 0x541ff80350072 0x88a00ac0b30136))) (q (q (w 0xa5414981b702de 0xe60a38120806b 0xab2029c8df0145 0x2c9c68c8c5b01e6) (w 0x156098801501c2 0xfd402cc41310a9 0xf644c784430ca6 0xb04450838f07aa)) (q (w 0x15403e88df073a 0x9c15080b30262 0x143c04d80e5005a 0x29ca02ac0150a32) (w 0x9c03e88df06da 0x5404d80e5005a 0x194c68e83f480ff 0x28e150839d0886))))))) (q (q (q (q (q (q (w 0x16241e2836f0179 0x3dc0a285150146 0x384059807f01f2 0x112a03fc0150136) (w 0x11c41dc40a3872a 0x2be28c851d0116 0x146402a807f0e82 0x1aa41e040558166)) (q (w 0x15602a809b1686 0x1ba203fc3250c65 0x187a05ec72f026e 0xb431b40d39842) (w 0x357c05140df8136 0xdcc450863701aa 0x26c28c80df06e2 0x15416083ff0762))) (q (q (w 0x4ec02e40a391be 0x14643a0805d8daa 0x28c03a851d0116 0xec41ff82c10166) (w 0x17404540a380aa 0x37e28e80b300bb 0x1be42c4825710a9 0x30ac2a182510aaa)) (q (w 0x18dc06a87c50412 0x183c34b851d006a 0x2cc20b84330f5a 0x14641fd809b073a) (w 0x5428a80a3066e 0x32fa01ac0550452 0x1652051c7091502 0xfc41eb809b057e)))) (q (q (q (w 0x15401a83fb07fe 0xb042ea807481c3 0xd0456a80b3015e 0x2be02a83ff01c2) (w 0x1d40a28cef1315 0x237c16088a100d6 0x177c384853e81ef 0x32fc07b80f98886)) (q (w 0x3c448d40ff8682 0x22c051870901de 0x2cc22185df0a3a 0xb0445080f88147) (w 0x3fc05188df0682 0x2b5401a80b3015e 0x37402a83ff01c2 0x28e04d80150006))) (q (q (w 0x165c07985370565 0x22845938d19023e 0x15407083410a2a 0x26c00180dd0582) (w 0x237c00a80a30262 0x17628e805c815f 0x1d41978cef05b9 0x2bc28c805d00d6)) (q (w 0x3841a08ad50166 0x374160805507fe 0x28c098809b0006 0x119a02ec8df002a) (w 0xb0403a80f7065e 0x46c07989c6815f 0x3464593813101df 0xd0401a805d015e))))) (q (q (q (q (w 0x37402a83ff01c2 0x28c04d80150006 0x146406f8ad480bb 0x20c408a896a8147) (w 0x9c016851d07ce 0x146456a8515006a 0xb0405188a100ba 0x237c02a80e10682)) (q (w 0x4542d38754805b 0xd404d802d0ed2 0x384160805d15aa 0x1cc41de85fa805b) (w 0x11145a140358e8a 0xa410684d680ab 0x3740a380ee80bb 0x76a051c02b0006))) (q (q (w 0x2322057c851038a 0x237c16e40df898e 0x3be46f842681c3 0x32008c8df0021) (w 0x237c003400d91be 0x3c646f8424800f 0x1212079c8df0f2d 0x237c43640f791be)) (q (w 0x3fe46f848e81f3 0x255a08dc8df085d 0x237c27b413391be 0x50e46f8acc826b) (w 0x13b20cdc8df1821 0x237c29441dd91be 0x8e646f8c34841b 0x22f2121c8df0995)))) (q (q (q (w 0x237c15e424991be 0x96646f859e84af 0x228212dc8df0ca9 0x237c0ba426191be) (w 0x99646f831082eb 0xf3a133c8df0b65 0x237c553427191be 0x5c646f81708507)) (q (w 0x14920c5c18b06d1 0x2f3c054428f88a2 0x2ce2054c147031e 0x17b45dd89030356) (w 0x6ae3978c010e6a 0x7a2036c06d177d 0x5be0b782630336 0xbc20cdc23716ed))) (q (q (w 0x1fda11bca05005a 0x14643fb42638a1a 0xad45c584468533 0x1ffc14c87e7056e) (w 0x260c078426384c6 0xa7622c80f28533 0x8e60b783530471 0x1492151c2631055)) (q (w 0xc1c63a42b580c2 0x175c16a80890046 0x1a15bc26300ce 0x19ac2cb42bd86a6) (w 0xec41678448857f 0xb3e1d880e08583 0x23208ec11d1025 0x5a2046c2630c1e)))))) (q (q (q (q (q (w 0xa9409c41698026 0x276c2fd413984c6 0x1ea431342a5902e 0x19c0e681530336) (w 0x111c2fe841708ee 0x7641de819b84c6 0xa7c0e6c2a50bf6 0xbc61318c7c85bb)) (q (w 0x23216ec2dd10a1 0x105c5bb8063038e 0x4ba046c0c90772 0x289a17dc2631562) (w 0xa42088113003e 0x98c1d186670772 0x5be0b782bc8603 0x38a07ec0fd04cd))) (q (q (w 0x31f418d40e38296 0x98c25683cb06f2 0xc6c18282f4857b 0x15ea17ac26308f2) (w 0x110c3218269087e 0x16bc1bc8a3084d3 0x190c062836706d6 0xc1e13184430772)) (q (w 0x682188c3790c9d 0x12b20d0c4bd0c86 0x7fc190c5db06c6 0x209c37e80bb0772) (w 0x27447d4325827a 0xcbe28c8850813b 0x230a19cc09d0525 0xac3d886810642)))) (q (q (q (w 0x7fc05d81370fc2 0x1d1440b86fd064a 0x17cc0bd40bb904e 0x11dc1dc80650b6e) (w 0x18141fa41ff84c6 0x972192c4430ca6 0x31e430883250826 0x1b643fa808b02f2)) (q (w 0x4c409e813b0fc2 0x94411f872103fe 0x21c21983dd0b7a 0x2ec07388170eea) (w 0xce43e48209065e 0x1d1441380c9077e 0x75403d425d84c6 0x184c3138145008e))) (q (q (w 0x1404580770aa2 0x1d1442187750016 0x58203bc2630056 0x184a03dc8ef0156) (w 0x1dc070855102d6 0x27c03d83b70116 0x4f420b8721014a 0x1ec401580cf0fc2)) (q (w 0x4c00280bb04ba 0x4e04e8745065e 0x4e00983bb11f5 0x1de22186430315) (w 0x16e203dc263141d 0x98c325409d84c6 0x2ae13188f6813f 0x1792067c2630c61))))) (q (q (q (q (w 0x98c2d5416b84c6 0xc9613185ae84bb 0x2aba197c2630b1d 0x98c49f433984c6) (w 0xd4e131848c8683 0x31e2103c263040d 0x98c095435784c6 0x613180008257)) (q (w 0x189a1aec26319e1 0x98c63d436184c6 0xdae1318a6c86c7 0x28da1b6c2630845) (w 0x98c041437984c6 0x6fe13181be8107 0x18ba18dc2630635 0x98c093438384c6))) (q (q (w 0x98e2bb808a824f 0x6721c7c11304b9 0x2c051419d845e 0x8be14285a48147) (w 0x1aec38c87050105 0x22c0b3870f0e06 0x105c2e1828a8723 0xe6e19b8b08872b)) (q (w 0x1ce01580730721 0x2e9c5b488c700ad 0x145428c851d132e 0x113c00a85870006) (w 0x1ca00ac50f066e 0x561cd801500d6 0x15e02d806b0bcd 0x143c20380f102c1)))) (q (q (q (w 0xa5c01682570a32 0xc2ba844f11ba 0x5600a8337001e 0x1ce3d8854d0d89) (w 0xe461938b9f0ae1 0x2c7418a85c10162 0x118422783d71642 0xe6e2fa82a10896)) (q (w 0x135c1b9825706e1 0x113c00585f507ae 0x95e19b844b08a2 0xe7e59080f906e1) (w 0x135c44b80c900b9 0xa8422188d100e6 0xe7428782570452 0x113c00a844b08a2))) (q (q (w 0x118468c405d866e 0x17619b844b00ba 0xcdc225800f0cd5 0x1d417485f480e7) (w 0x2c007807305a6 0x592039c05d066e 0xd4064865311e6 0xa841ce80290886)) (q (w 0x52c1c8402985be 0xa84227839b0052 0x34e2014c3c305fe 0x170401481310162) (w 0xbfc58e831508c2 0xb41a8839f00ea 0xf0c227844b0a32 0xc02e850f00e6)))))))) (q (q (q (q (q (q (q (w 0x5419b800b001e 0x1b52007c51d0116 0x1ac02b8c21015e 0x105c2e189750a1e) (w 0x3c02d851d0116 0x2c0c00740158a32 0x27a007c515002a 0x221421d8411081a)) (q (w 0x1994223864109ae 0x11dc045401587e6 0x854188855c8053 0x16ec0674057827a) (w 0x16d4178874480bb 0x1f82035c7751086 0x104336407391fa 0x514084810d014a))) (q (q (w 0x2be12e831a80eb 0x2c62e081e70a09 0x43621985bd03e5 0x6e628d85130371) (w 0xa1430d81510535 0xdf402841b98372 0x102c25b8b8e83e7 0x16a408283f904a2)) (q (w 0xe9a082c3f316ee 0x95e332857d061a 0x6fa17fca590209 0x44c04e430d813a) (w 0x6fc15183b900ca 0x1b42188c74f0f52 0xd1426b431590f2 0x110c321837506ce)))) (q (q (q (w 0xee4032838e866f 0x95c1da43518546 0x106c20f812a84af 0x1a4c2be838b09d6) (w 0x19c0ec83610cde 0x27e41b4412b86fa 0xc1405743759212 0x10fc4348367003e)) (q (w 0xc94066401f8226 0xe3e20c83ca819b 0xbc415e84190155 0x2bc1c780ce8157) (w 0x105a057c113013a 0x2e423b438f86c2 0x78c0f08b268723 0x346405080a883c7))) (q (q (w 0x201c15781eb03c6 0x4dc3a440a18262 0x1a340cf40a98e02 0x884015867902da) (w 0x2eea054c1370152 0x34e41568d5f1a82 0x2a609881370152 0x5b6054818d0dc1)) (q (w 0x1b840b6834f0179 0x126c2da40a98152 0x554104854104ba 0x6361a985ea82db) (w 0x2a20cfcac50151 0x4c453c41e39a26 0x49c0b8434f8152 0x2cd40158679053e))))) (q (q (q (q (w 0x44006815117f2 0x2cd459c8d49000e 0x4c4054834f16da 0x7ac04581ef033e) (w 0x4c4564415183c6 0x5440548ac51256 0xd8a0a8c0a91106 0x5442a9419f82f2)) (q (w 0x28c03f41e38152 0x54468c80a901a2 0x5443948d1883df 0x2ee409d8d56869f) (w 0x1fa0f8c1f703e2 0x382003c007001a 0x9dc003400d85da 0x19e409881890566))) (q (q (w 0x2940f181f10056 0x54468c80a9069e 0x2a406a81ee80ff 0x78e19982428313) (w 0x1b1c09386091989 0x19e414f813b0d7e 0x2840458d0d0056 0x346415681010312)) (q (w 0x2a41a7813102a2 0x40400485968203 0xab41578277027e 0x3464050807f0262) (w 0x257203fc0a902a2 0x7541b483b505be 0x1f603e808500b6 0x1fc042c3a902cd)))) (q (q (q (w 0x2a620582368143 0x40648089b301c1 0x22fa093c02d0801 0x155c02e413f80fe) (w 0x10ac408834882a3 0x24606880908313 0x9bc2c681230949 0x204206bc0d7058a)) (q (w 0xfac3f6806108fa 0x8dc03f80a102ce 0x9bc52840a1827e 0x1fc05083488247) (w 0x59c0b481888143 0x1fc43f807f0142 0x2860ec838e80ff 0x35045e78ac51865))) (q (q (w 0x4ec09b86d70df6 0x4fe4a487430e3e 0x1c7a0c4ca770e3d 0x7be068869d0146) (w 0x189406880a30d39 0x197c2a240a38806 0x82438f80a3073a 0x1ebc41f87710f8e)) (q (w 0x343421a86950056 0x16a440a40a38e3e 0x4fc42b851901a3 0x213c051840b0a1a) (w 0x7c606a89868147 0x3420f7c0d503dd 0x7bc304804f0816 0x143442b813f0452)))))) (q (q (q (q (q (w 0x7a027c84f0146 0x110c32b80a38c86 0x1dc440a85a906fa 0x146442b813f107e) (w 0x213c286804f1066 0x643a1818910b6 0x13e41987431af6 0x13c18580390e3d)) (q (w 0x13e04e83788073 0x37400180270101 0xeec43582df080e 0x7ac22584490646) (w 0x230c4b2805b0dae 0x177c32184510e86 0x20541be844309ae 0x4fc288851d10ae))) (q (q (w 0x914205802b0f5e 0x215a013c0390df6 0x4fc288851d01a2 0x1d0a013c0270103) (w 0x6fc26b831b06a2 0x20fc3b8881506fa 0x215c20f8833027e 0xe437d84211a02)) (q (w 0x9e28e80270102 0x1d0a040c519109d 0x4fc22185df05de 0xe437d802b0f5e) (w 0x9c0458081102a 0xe622a805c804f 0x17606083ef065d 0x3ca040c1a90115)))) (q (q (q (w 0x19aa060c5970a0e 0x34629285c10982 0xee20c4c24b0795 0xe0c23641a98642) (w 0xc9452d41ef88d6 0x183c104823f03ef 0x3244d74245882e 0x9de009866c8497)) (q (w 0x16642880590b51 0x1d12185c36b0f59 0x1cc43a483bd0572 0x20c42ff83008573) (w 0x2142180c7410eda 0x12b218dc8130b52 0xb241b04321870a 0x73a197c4170116))) (q (q (w 0x7021a4c15502a6 0x4400341c191e6 0xd3e32e8376800f 0x344292845d0235) (w 0x3ae5f480ea86a3 0xda6321805d06f1 0x212a1bcc40b01a1 0x11bc05543838a5e)) (q (w 0x13543e087cd0f3a 0xd02055c44311a2 0x26c07240218042 0x10608781090082) (w 0x135a04dc0a90c2d 0x16a4051c4430146 0xbc42da40a986fa 0x104c11b861681cb))))) (q (q (q (q (w 0x14346a341098816 0xbc61be8256821f 0x4543e087530151 0xe1628b808a8153) (w 0x22a054c0a91b35 0x20e40c0839b8a36 0x43c28680a913f2 0x125c24c83868153)) (q (w 0xe7e0ec8c70821f 0x2a667a85190151 0x2a44998115115e 0x190c20583088153) (w 0x105c22184ad114a 0xbc634582f08613 0xd8a1d1c0170681 0x6021d4c0a100c6))) (q (q (w 0xd241b143ad86fa 0x11240f182ce876b 0x93e1ff824e83c7 0xbc2167c37f0611) (w 0x252c03381d9195a 0x22c3be881b10be 0x1eec1d687c88613 0x215c0108944875b)) (q (w 0xd2408881d91086 0x170c0338477072a 0xea440b4021882e 0xeb4010880f0ebe) (w 0x144c28d808b0612 0x13e438640218a1a 0x125c24c89ca8613 0x8609e8020875b)))) (q (q (q (w 0x27c19b8b2f0735 0x1f842d48b2d0832 0x2a421c846f0a1a 0x19943e987e50fb2) (w 0xf821dbc02107e6 0x110c3298b25073a 0x338a1dfc07f0de6 0x19dc4a281a105c6)) (q (w 0x19e4154850d165e 0x1fc3798413077e 0x1f4c20b85c3076e 0x1f643db87e50fbe) (w 0x144c05480210eae 0x2a600e83628043 0x80a010c5190041 0x4ba1dbc3cb08a2))) (q (q (w 0x158c30b43bf818a 0x54c0e487748783 0x8dc20583b68787 0x104c06484ee878b) (w 0xf3e03380a0878f 0x1d4c3e48d1b0141 0x80c30b43d58f82 0x36e06d804887b3)) (q (w 0x841f0c1151061 0x1c721f2c0210f8a 0x212c2da43f78042 0xc011804904ba) (w 0x112c191833f1552 0x110c32184770222 0x204c219869711ae 0x14440458449073a))))))) (q (q (q (q (q (q (w 0x142c3e283f708c2 0x1eb401083e51602 0x1a5c522425d8042 0x332410488e70866) (w 0x143c010825d07ca 0xcfe01087c484bb 0xed202cc0590c2d 0x5c06d808b0aa2)) (q (w 0x210c20b85c30092 0x103c035818687ef 0x205c02c83f70f62 0x164409406b8042) (w 0x1d7c1d4405981b6 0x36e0c0837d101e 0x204c41d876d0615 0x1ac06d808b00b2))) (q (q (w 0x8419f825d10aa 0x31c2035c51500b3 0x764427883b0eda 0x1474045833f10a2) (w 0x8420b85c30466 0x95436180ea81b7 0x20ec3b687ad0412 0x3ae21985bd10a2)) (q (w 0x16406d87c510aa 0x166010825d00d6 0xa1c26c834709b9 0x16ec343869b0ab6) (w 0x1f72035c4330d2e 0x16602c80db8042 0x61e1be801f1659 0x4b41ce83f50c2d)))) (q (q (q (w 0x11441da84490406 0x5c2fb82cb0706 0x199428880490116 0x110c32983f30d3e) (w 0x1a8a12ec4170b86 0xd8a143c1710a16 0xe0c06480c70e9e 0xa1c30b841309de)) (q (w 0x841f9869f04ba 0xf9419f885500b2 0x127c389425d8042 0x1c841e58b2d0816) (w 0x80c4ad813508a2 0xfcc33289350452 0x1eb40c2824c850f 0xff412883b50116))) (q (q (w 0x594181809f07a6 0x3240638449073a 0x11441a580b3025a 0x85412f838309de) (w 0x10e414386170826 0x194c1f9869f0cca 0x215420b85c30886 0x8402c83e5067e)) (q (w 0x3241e0405984ba 0x25e4070409f8166 0x4f402c416581de 0x13d41a5838080b3) (w 0x16406d4185819e 0x36e2b380e080b3 0x9762e1834906c1 0xa1e6a3837d1b35))))) (q (q (q (q (w 0x3a44a842cb8a1a 0x42c29181d90256 0x1d9c41686f5106a 0x48c0338cdf0f7e) (w 0x106c01c823081d3 0x1bc408581d9083e 0x203440788170ebe 0x351a01cc12301d2)) (q (w 0x12f4322862307be 0x159c1f882df1b36 0x12dc2c6858504a2 0xe628d808b0072) (w 0xa8c637868710c9 0x346c033875f0de2 0x42c305849704ba 0x3c41a18d4703b2))) (q (q (w 0x24a43dc80b31202 0x19bc33485c3114a 0x22c216840b110a 0xe611980390a36) (w 0x12b41f784bd1b35 0x110c2ef87b90c86 0xe601c839b0c2e 0x1d4c3df80a30c8d)) (q (w 0x20b41b540a38f82 0x3a655f81150ece 0x28a085c6210759 0x164165803901d2) (w 0x1eea01ccd9b0a1a 0xa3c1c540a38d5a 0x346c0ec825d0cde 0xbc2074c7c10f92)))) (q (q (q (w 0x4543b3880d07e6 0xa1c0748d4503b2 0xe42b6851b0116 0xefa01cc0590a1a) (w 0xe4438406580ca 0x3a401c883081d3 0x229430a812e8073 0x3a6332863d0cde)) (q (w 0xe6a091c28f09ad 0x4be286812b87aa 0x78c0ea814f0049 0x129405980d90f12) (w 0xdf40098d150956 0x19c1208373168e 0x1304335851b0116 0x319a012c059126a))) (q (q (w 0x12941fd837b0a66 0x9402883bb0956 0x19c49a84c10cd6 0x144c01c851b0116) (w 0x2952012c0590a1a 0x30467640d98852 0x12cc12740c186fa 0x12d452b8174829f)) (q (w 0x3cc0608051029e 0x9452980d90cd6 0x19c28982f9007e 0xe449a851b0116) (w 0x1d2012c50d00b2 0x2384137811b034e 0x50416486fd0e42 0x11dc14584730166)))))) (q (q (q (q (q (w 0xcc428b808b00ce 0x170c22186430bbe 0x24d402c8617082e 0x94286812f0072) (w 0x118419980f280a3 0x1c842fa859b1926 0xa2009c0130176 0x541f780298a36)) (q (w 0x4c1be85a9075a 0x185c1f9868b0872 0x146c1e7808a8027 0x1d6c3f98217002b) (w 0x16401280510026 0x278a009c50d0072 0x1fa433580f3191e 0x362012c2f9007e))) (q (q (w 0xbe428d80250982 0xfc61b40258a26 0x27ac2418a4f09ca 0x16542cb844b0ad2) (w 0x9438984611356 0xe402c850d0026 0x9607b80d08027 0x77433589c901e5)) (q (w 0x1344470405180b2 0x13042ca847f08a2 0xc3c28d808b00a2 0xe4009850d00b2) (w 0x1444a7852480a3 0xe402c8013126a 0x10a426288da8027 0xb1c22b40518cd6)))) (q (q (q (w 0x102c33083630e56 0x8c203809d019a 0x112c1918aa905be 0x170c08880b30692) (w 0x105c23b83370c86 0x10e41f588e70886 0x22c03387c50466 0x5f44a240238a22)) (q (w 0x1db419285f1109e 0x11dc2e18111018e 0x142c0118617082e 0x8cc288808b00ce) (w 0x8e00980390f8a 0x61203ac26d0ac9 0x107c42785bb074e 0x22c06b86f90a2e))) (q (q (w 0xf3c596840b07a2 0x20ec3b688510636 0x1a2c33284c90ada 0xe4009802307e6) (w 0x5041dc40c180b2 0x1332063c4430c86 0x1e342c6848305a2 0x3584228826f0a2e)) (q (w 0x214418d8b2d0816 0x22c03a83f30cca 0x1db441d8851079e 0x16401180c10c2e) (w 0x4c40980130072 0x1d647385248047 0x8a418780f71371 0x4c03a80588183))))) (q (q (q (q (w 0x1612009c0390046 0x8a418780f705b6 0x101c38880f08047 0x112c1918aa905be) (w 0xb0436a825b00a2 0x66c23b81d50166 0x204c2218643059e 0x14649a85110116)) (q (w 0x324125811103fd 0x1eb403ac4330b7a 0x185c3e288130eda 0xe4009850d00a2) (w 0x1a2c12b405180b2 0x26ac07040d187e6 0x3ce028812a81af 0x1ea43a780150f61))) (q (q (w 0x288c18340158f46 0x76408888e10692 0x146c045819b00ce 0x3de20b85c307d6) (w 0x1d7c40b83a90735 0x3cc00a80f7101e 0x3ce01c80510026 0x2cb436384510611)) (q (w 0x1eec3e481f90a8e 0x5ea07bc3f30cca 0x17c440788170752 0x54c00e832500ea) (w 0x29c407b824b0222 0x177c2de80150192 0x3cc30b84430866 0x1f1400ac0510026)))) (q (q (q (w 0x3ce421836a80eb 0x204c079810b06d5 0x1443d680750eda 0x96200ac0150026) (w 0x129c07d83b31306 0x5c411486090902 0x14611485a30532 0x16400a80130072)) (q (w 0x3ce5e5852480eb 0x3cc064837909dd 0xe42d180750c2e 0xe602c80150026) (w 0x8fc088815303ed 0x45418a8cbe80eb 0x8bc3dc80790116 0x13a07bc4430bbe))) (q (q (w 0x6a4032811309aa 0x177c3e087530f7e 0x110c07b8d9b0cca 0xad430b80c907e6) (w 0x454014880c809f 0x42e01487ba81f7 0x2df436840fb81f6 0x366c1678115197e)) (q (w 0x2ac3dd412b80c2 0x3ec09587530f7e 0x2032055c04f0056 0x42c08a860d0352) (w 0x13c05586170192 0x2ae07186e6809f 0x13e015804f157d 0x146c20389550115))))))))) (q (q (q (q (q (q (q (q (w 0x45408c89f9085a 0x2cc22186430056 0x32430b8d9b071a 0x38c37440f781ee) (w 0x22c04e86c7037e 0x1f0423b81131122 0x38e22185df0ea6 0x1a14026809701e9)) (q (w 0x291c13d8a9f0806 0xaf430b86e90816 0x38c05980c90172 0x1d4c3df87bb00ca) (w 0x110c2ef80f70f82 0x74122404d809e 0x1ee411f81110ece 0x110c2ef83b9022a))) (q (q (w 0x25e10484330b7a 0x10642ab82d50809 0x18e433d80cf05ce 0x22c03383370672) (w 0x20b4406846f0a36 0x31408a88390ece 0x1a7c33280970192 0x13e026804f07e6)) (q (w 0x11bc26a8065015d 0x1d4c3e687bf0f76 0x177c026804f0f82 0x1361f984430cca) (w 0x2afa021c02b0085 0x115a026c02b009a 0x77c2d48b2d07a2 0x180c183832b1166)))) (q (q (q (w 0xce41ab863b0cc2 0xe6c0338349066e 0x105c16786650b86 0x32421c829f07e6) (w 0x288a027c0c5017e 0xb7c1768aa90cd6 0x191c335871080cb 0x101c205842b01de)) (q (w 0x190c28d808b00ca 0x1ba405989010886 0x1340648617009e 0xec4006404f8172) (w 0xa2006c403080e 0x494123404f809e 0xa5c0a384610b2a 0x2e430b86f10e26))) (q (q (w 0x13c3f4804d0192 0xee4054823e812f 0x82421985bd012e 0x13c40787bb0ebe) (w 0x2a6026809f012f 0x104c27740298052 0x102c22d8258815f 0x8a41db82031306)) (q (w 0x206c38980af0c2e 0x13404b80a90052 0x23d44cf84028053 0x1d204bc27b085a) (w 0x25c37840758412 0x2cc06480b90c2e 0x30da04bc7bb0412 0x35a40a4821f03a6))))) (q (q (q (q (w 0x94400e807515f6 0xee4615823f0e26 0x13c3dd8209012e 0xa421985bd0d2e) (w 0x1bc42168608803b 0x2cc06480b90c2e 0x146015805080eb 0x2a1413d8d69186d)) (q (w 0x102c5d48afb0b9a 0x185c27783b90abe 0x22c027807500a2 0x134014801d0a36) (w 0x1c2c0a4845e803b 0x1e84167800d0d8a 0x2cc01581950f46 0x1eac1ed80408053))) (q (q (w 0x142c0a584830892 0x114436287110712 0xc9c10a825f06fe 0x13401486170382) (w 0x1e8c1f98665032a 0xa600e802b0f6a 0x22c02f88790e15 0x1e8c01484770772)) (q (w 0xe2a014c02b003a 0x22c5e480e90a7a 0xeec3a883330a36 0x1e84342800d0806) (w 0x36021802b0f46 0xfbc02e843b019d 0x12b4321840d0822 0x3430b844309ae)))) (q (q (q (w 0x1ea43d1804d0166 0xac02181950e9e 0x5c06e4041803a 0xeec31a80e705ce) (w 0xd14200816b06da 0x12f41b382df060a 0xe2c13a864107a2 0x2f243fe80e90bba)) (q (w 0xfac006851b0116 0x6543d487a3009a 0xac01480430ada 0x22a006c041003a) (w 0x11dc20a86c50156 0x3430b81a90a8e 0x743d180290082 0xcdc1b4400d8056))) (q (q (w 0x2f2422184ad08ee 0x185c021851b0116 0x1ea43a7800d02e6 0xac026801d0f46) (w 0x2745aa400d8a32 0x19f40d289f509ba 0x22cc09f401d886a 0x78407680068053)) (q (w 0x4c415881e503d6 0x22cc244816c800f 0x170c21986970396 0xce433a86ef082e) (w 0x9440ab824b02f2 0xf7409481110b7a 0x32409882090866 0x1fc379802b0cf2)))))) (q (q (q (q (q (w 0xd140474041801a 0x1aac17082e3164a 0x10e221865307d2 0x162410585550bdd) (w 0xfb4171827b0002 0x10c25e840b0c02 0x2f422186431526 0x1eec3e48d1b06fa)) (q (w 0x19e402087c10ea6 0x3403f86f30056 0x103403b40018a32 0x346c05186670226) (w 0x43e087530f76 0xac33c80c90082 0x1464006807f0de6 0x67a000c50d0736))) (q (q (w 0x4a40ab89450e32 0x1bcc20b85c30192 0x944501404180fe 0x7540bc82b3040e) (w 0x4540148945105a 0x10cc2de81310252 0x1fc37984170b86 0xa609f802b0cf2)) (q (w 0xc8c22584610081 0x4444a28179003a 0x420b85c30252 0x3433c813f0116) (w 0x22c00680290056 0xa2411f40018a26 0x628d8000803b 0x35045e78ac51669)))) (q (q (q (w 0x1c3405e813b0d8e 0x10a000c00d0002 0x44c5498191081a 0x33aa006c4430c86) (w 0x1c74014c461131a 0x22c01381a50083 0x13600084350cfa 0x134027c001110d)) (q (w 0x15041e683aa809b 0x63c49640518a8a 0x142426185ef095e 0xd5444a8555174e) (w 0xe7443c844b0b2a 0x256c2308ceb051a 0xac428871d0052 0x19f41f9868b0d46))) (q (q (w 0x44438001086a 0x30c2026c04d004e 0x9ec13c8273012a 0x145c0264007800e) (w 0x17e23b881280bb 0xce432682bb00a1 0x1a5c088812d0692 0x31421c84170b86)) (q (w 0x13428a805f0192 0x17404584330412 0x17a027c04f0002 0xf82028c09f0a2a) (w 0x13402780510002 0x13e000805d0116 0x14543d18bc90c55 0xc82028c08b157e))))) (q (q (q (q (w 0x190c0284075883a 0x1ec41f984430cca 0x174026804f0056 0x104c0218a92809f) (w 0x1db442888551026 0x306c03e40519076 0x10c121840b008e 0x9ec1be8a930646)) (q (w 0x2b0c38e88130daa 0x1bcc098883b10a2 0xfcc345813b0cf2 0xac03f84430c86) (w 0x1bcc02881290002 0x1fc22186430cf2 0x145409480010056 0x1bcc064812902ae))) (q (q (w 0x174045804d0cf2 0x221c015804f00fe 0x13628880438002 0x69408a80411061) (w 0x22c00084350cfa 0x10c2858027009a 0x19f40d280288083 0x1f12014c4350116)) (q (w 0x592000c0410002 0x38417480ef024e 0x1a419285ca8083 0x1d0200dc01b0087) (w 0x4397404d8002 0x134c614804c809f 0x22400d40518002 0x1764ec83dc8037)))) (q (q (q (w 0x14743818029009d 0x17aa014c0010e86 0x6c4a2817906ba 0x1cf420b85c306be) (w 0x22c00087430e4e 0x5e4103805c8037 0x105c2e188b5128a 0x17604580010e7a)) (q (w 0x17402181790039 0x45c5ea808b0036 0x1443a180290e76 0x1e402784170c1e) (w 0x6e000872706be 0x23441e5825f0135 0xd3c26b401d8886 0x1a2c44b87451842))) (q (q (w 0x4287802987e6 0x1cb200dc01b0a7e 0x6e015801b0002 0x10e22881210e05) (w 0x13e17a86290791 0x110c321873b0206 0x10c596405d8e7a 0x110c46887370e8a)) (q (w 0xaba021c01b0002 0x2b040458a1d19fe 0x439784170b86 0x10c028801b004e) (w 0x85422883d88037 0x48c021c74909ae 0x19742e940698002 0x439b873b09ae))))))) (q (q (q (q (q (q (w 0x9c0d28a5900d2 0x2b52034c0010e5e 0x15541a640778002 0x2f9401440798b2a) (w 0x6c00085170116 0x45db801a8053 0x107c03c805c80fb 0x1cbc03e86e1082a)) (q (w 0x114439b87450b52 0x403b8a5909ae 0x34a013c029004e 0x7d427986e10296) (w 0x7434584510b2e 0x6c3a4806907e6 0x146c045800100a2 0x128200dc027009a))) (q (q (w 0x1a200ec4af0c0e 0x1a8c28d808b0a32 0x1440158549003a 0x275a00dc0270036) (w 0x22a00dc01b0002 0x6cc045402782fe 0x1360e181b68053 0x147a028c1b10115)) (q (w 0x70c0cb40698386 0x1f60e185be80ef 0x16b2047c1c30961 0x297c04540958386) (w 0x26e0e185d8812f 0xf9a01bc1c3006d 0x574045409f8386 0x2a60d5808a8147)))) (q (q (q (w 0xcba036c06d0115 0x70c06c40ab8386 0x1e003808a817b 0x72045c07f0de5) (w 0x36c2c440cf8a92 0x2409040d38982 0x6c00081310e06 0x160c27984748013)) (q (w 0xac004872c8037 0x30c1a040018002 0x402c87408013 0x15641e6859c8187) (w 0x58c2f186990c6a 0x3c43c6804081b3 0x36e2c580fc8083 0x8e292802300c1))) (q (q (w 0x321206ec1130319 0x38e3e282090eda 0x2bba073c4330d2e 0xc3c2fd8251041a) (w 0x944138852481d3 0x43ee40ed8bf6 0x126c24a854081eb 0x15b441d80e681ef)) (q (w 0x3ee27e847481cf 0x8c07a885101da 0x8cc28a80e70b46 0x8e061838509a6) (w 0x15b4269883b01c5 0x38e21986970186 0x36c1f184311021 0x204c2758d2b09e6))))) (q (q (q (q (w 0x3d41f9868b0e3a 0x214406182330b46 0xe14011851501c6 0x466140238a16) (w 0x1d2420982b881c7 0x8e289802281cf 0x32e0658179047d 0x34e08d80d30b19)) (q (w 0xa7207ec1d9070d 0x5407a410385a6 0x42e29f80010e82 0x42a08ac00119e9) (w 0x213a085c001117e 0x33ac41841178046 0x17ac0bc84f306ba 0x1c740ec81c9041e))) (q (q (w 0x6941e1885101d6 0x82407b87dd022e 0x1a2c11980010f8a 0x1a5c20b85c307e6) (w 0x432075c10b0866 0x3ac04587c50bfe 0x35a075c0f50466 0xe6c07540d791ba)) (q (w 0x1c3c23080788217 0x1e600087b71986 0x8600080210069 0x5208bc51901d5) (w 0xbc439b41218002 0x76408b81210e4e 0x842b6807907e6 0x8611980eb0216)))) (q (q (q (w 0x843a285190029 0x8607580790002 0xd62075c1550785 0x256c08f83db014a) (w 0x3ac54d40a588c2 0x42c20b85c300f2 0x3dc004810c822f 0x82406584330d2e)) (q (w 0x45c04584170c1e 0x105c2e1807901d6 0x33a004c0210216 0x8600480230466) (w 0x11d422884f30add 0x1643a240798a4a 0x4e4021805c8197 0x10645bb873714b2))) (q (q (w 0x1c9c39e80750212 0x1d0c15c83bd0e92 0x164011873101ce 0x2411980c30002) (w 0x17600080ca8087 0x402c80430e89 0x194c1af80d88087 0x32e1fe84b90886)) (q (w 0x32c2e289d30d55 0x15e420983fd0aaa 0xe5c1de87270e7a 0x1a7c04582330e62) (w 0x164021800907e6 0x402c87450002 0x32e33b81228087 0x1a8a067c0010071)))))) (q (q (q (q (q (w 0x10c01180210736 0x146406780ca81b3 0x8401186a30002 0x1a8a067c0090086) (w 0x8c02180210a32 0x1d1403c873681cf 0x33c07381098e62 0x36402180090002)) (q (w 0x10d433e801a819f 0x121c06c80cf027e 0x2401180430042 0x6e61d80099992) (w 0x402c89d70011 0x10e06082b48043 0x5e43b682bb00d5 0x213c0d28111158e))) (q (q (w 0x105c30785c30ada 0x82407b84350cfa 0x8c4eb84330d2e 0x840048cc90a42) (w 0x14b423f401b8036 0x12bc00e822708ea 0x8c11986a30036 0x2428680210012)) (q (w 0x6e01680b08013 0x105a00ec2d70205 0x30a010c1d918d2 0xe6401040238a32) (w 0x1ea43a7879f0a2a 0x14fc00487b10002 0xaec3c240218a1e 0x5dc5ba852b0aaa)))) (q (q (q (w 0x18c6578c67010e 0x17ec1ca869504a2 0x9dc0ec800114ca 0x56c29f800f0066) (w 0x3d43e280230042 0x38c035c9350e82 0x1a2c087818c810f 0x14fc0ec839507e6)) (q (w 0x170c07581111a8e 0x21c3e2853f082e 0x18da035c74100d6 0x8c019800f0742) (w 0x12743c640878d46 0x3040748d468183 0x454351830f0586 0x8401180870a7e))) (q (q (w 0x3a2043c06b0a2a 0x30410d815f001e 0x1cc439a8745095e 0x4351806b010e) (w 0x145401180210066 0x1492010c5190a7e 0x22fc01040239686 0x832010c5190002)) (q (w 0x143c010403384de 0x1e7c00a872c8043 0x5601080090002 0x1e7c39680390f59) (w 0xe601080090002 0x185a035c00105c9 0x2cc20582df080e 0x1f42d481a1018e))))) (q (q (q (q (w 0x459787d30e62 0x764082407d8042 0x1d1439b837d010f 0x841c2806b0026) (w 0x1f2060c0150002 0x424061407d8cee 0xe403580130a26 0x8400083850182)) (q (w 0x415487dc80d7 0x2f626080bc8183 0x84060807d0fc1 0x29f203ec001002a) (w 0xe6c3a040c1856e 0x4010807d0026 0x1d141be8087002a 0x5403e80130e6e))) (q (q (w 0x32a00ac0210002 0x16400980010042 0x5401c80210002 0xb7c1b2873a80fb) (w 0x88460e82c50c12 0x16a4321840b0842 0x185c3a4837d0886 0x1d0c1be8749042a)) (q (w 0x5401c87370e8a 0xe603e802100d6 0xe43a2837d0245 0x54010807d0e6e) (w 0xe600088bf002b 0x111c2fe839f0735 0x5400485131292 0x1cc439e87270e5e)))) (q (q (q (w 0x17401c800100b2 0x17600088be80b3 0xe2035c33b089d 0x2db4633407d8736) (w 0xe62898038810f 0x6944448177010d 0x59c09880391292 0x19e443f826f115e)) (q (w 0x111c2fe807d0012 0x400a80730042 0x21fc0b3803300b2 0x5402c80090cf2) (w 0x40b440338002 0x143400ac033002a 0x400987ac8067 0x932004c0210012))) (q (q (w 0x9bc21680df006e 0x400487dc8027 0x143402e80330e82 0x8c2504001802a) (w 0x5614280008013 0x1662010c2950001 0xa4c230895b075e 0x1a019c0011612)) (q (w 0x68c0104007826e 0xe61098000806f 0x202cc1af0001 0xa4000405d836a) (w 0x1f614080008053 0x2043c2910001 0x20400040c38526 0x14602880008103)))))))) (q (q (q (q (q (q (w 0x2065c21d0001 0x233400040cf835a 0x38e493800081b3 0x2073c9310001) (w 0x7f400040e9863e 0x40e00a829a81eb 0x2047c08f0001 0x98c00041058492)) (q (w 0x4362c380008217 0x2088c9470001 0xbc000411583d2 0x14e0298000805f) (w 0x208bc2110001 0x540cc40198032 0x28e0518000823f 0x2a2090ca790001))) (q (q (w 0x1b400040a9802a 0x48e11c800080db 0x232092c16f0001 0x336c0004015802a) (w 0x2c24230806e8003 0x23629f871d00df 0x8205fc0bf0f59 0x2bc42a408d811a)) (q (w 0x15f440940af8192 0x24f409941278cca 0x4a64d981010cd6 0x9e13680270229) (w 0x204051803909cd 0x2da201cc3850186 0x20401c80050b9e 0xe601083850186)))) (q (q (q (w 0xdbc093840b0c49 0x2da403f800107e6 0xa406180190216 0x1894022412b8102) (w 0xdbc093840b0826 0x14408580c3168a 0xe400083f30052 0x61c41c40298a7e)) (q (w 0x217c3a484df1036 0x190c014884b0efa 0x2341f984430cca 0xe409588bf0a7e) (w 0x44c15d40298a7e 0xa601480208073 0x30a022c3ad101d 0x56400f4051840a))) (q (q (w 0x19941be85a9165a 0x19fc221864307e6 0xfcc3458045088e 0x20c44098851003f) (w 0xc443d1410b870a 0x14fc08541278172 0x1cc2085c08d0e82 0x22fa036c06d0152)) (q (w 0xa4085806d000e 0x104c02740079876 0xc6c1948b2d06fa 0x190c33280751026) (w 0x1a2c04b80450886 0x213c418885507e6 0x7ba014c02b117e 0x30ec01440458826))))) (q (q (q (q (w 0x14fc1c28007011a 0x20409180a28053 0xbe0178086809f 0x42027c04f0041) (w 0x9c0ad804f01ea 0x1e61d80070052 0x8ea008c06f0041 0xe6c003402780a2)) (q (w 0x2d140ce82aa800f 0x100c56f85150136 0x14ec04c80050016 0x1c06180190446) (w 0x268c1ee40058042 0x215412a87ac8053 0x1c00287dd0bf6 0x16c03b404f90a2))) (q (q (w 0x76430581cb06e6 0x68c0a684f30fba 0x17f41f9868b00b2 0x140988007088e) (w 0x139a027c851009e 0x40a028c14d037a 0x13c028406d81d6 0x76c5938034809f)) (q (w 0x111c2fe88510daa 0x68c002804f000e 0x76408e81ca809f 0x13e027802080eb) (w 0x1d203bc0050fb9 0x17f401b80070a2a 0x1502040c077088e 0x23742aa88310072)))) (q (q (q (w 0x17ec128804111ea 0x3ac20b836100c6 0x76408784470bfa 0xe600383f30d16) (w 0x35c1308047013d 0xa84180801d001e 0x1be436a82350072 0x17ec0d181c900ea)) (q (w 0xd8402d80830336 0x111c2fe80eb082e 0x282434581d9021e 0x8400383f30c3a) (w 0x145328695009e 0x1d043d680770102 0x1600288bf0002 0x760b380a510fd))) (q (q (w 0x88c285800b0099 0x2e01080c30712 0xe600284fb0299 0x13cc05f82bb09b1) (w 0x71c0e2814d0772 0x21540bc854b109e 0x10600384470cfe 0x31403d8353039d)) (q (w 0x22ec11e820b0bd6 0x1db441d885504aa 0x16f422385fd0082 0x1d043d680070866) (w 0x1400580390fba 0x9f406f400b800e 0xe4406486f90542 0x311c287881308ee)))))) (q (q (q (q (q (w 0x2c4eb87ad0076 0x22fa002c005000e 0x14005c07f0032 0x8ac2718592800b) (w 0xe600280210186 0x106061822b1a15 0x111a002c0050072 0x3941dc40399326)) (q (w 0x11c03389d0808f 0x143a0883b0eda 0x1600587ad000e 0x1d5a005c14b0241) (w 0x1c4a023c1550786 0xbec406802100de 0x2294033880f0bd6 0x4b420b85c3008e))) (q (q (w 0x143400380050a32 0x2e4013404d800a 0x2c15586f104a2 0x10457d860f023e) (w 0x1342868519082e 0x9e002800700ce 0x1c16f806506e9 0x46415e86f0809b)) (q (w 0x100c09a840b085a 0x81429d80bd01ee 0x10401080c300a2 0x3241a482a10a32) (w 0x170c34b80b30172 0x1c20b84330772 0x14013850d05f2 0x76436182f0804f)))) (q (q (q (w 0xafa027c0070e4e 0x744568873b0726 0xe41be80bd03aa 0x10401081a300a2) (w 0x1402787310032 0x110c32183f305f2 0x9c3a280070e86 0xe60138005020e)) (q (w 0xe4027c50d0009 0x1cc40ec82fe8073 0x18e39b80070e8a 0x1445968ad103f5) (w 0x18c0208021023e 0x1c1f986650e6e 0x9c02787450072 0x2aa2013c0050a32))) (q (q (w 0x101c16f8065155a 0x2cc3cf8019000e 0x110c1dc80a10c86 0x1e8c00387a90e9e) (w 0x14643d887af032a 0x9c3968005009e 0xe428c8bc88073 0x144c0028007004e)) (q (w 0x7c37a4027800a 0xe6205865a803f 0xa9a019c0330041 0x11dc2d481a10166) (w 0x86423b404186fa 0x412027c067082e 0x1043b0405194c2 0x41413681ec80c7))))) (w 0x3c43c6826500c6 0x1c047802b0662 0xcb 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966192),(2,126456857804915),(3,1589294),(4,9187496482084272357490),(5,12953264273),(6,153824247044126196614425510474494964391950),(7,14698537099),(8,14698528925),(9,616566985831221806749401137199),(10,282276625491972282262648782879),(12,1753281),(13,616566683599771424287813656690),(14,8080637780168895520801),(15,4746623651376907334305513770049560),(16,170),(17,9187460451088028811378),(18,9187519000632232525938),(19,106664842649632),(20,1035911480937472050),(21,1581239),(22,14161666199),(23,136901479973015),(24,986406525491798130),(25,136354140373149),(26,74962256118053576584200222),(27,43),(28,532359555005559852862892752910),(29,16174653495),(30,1121523313090437255),(31,1121523315976364201),(32,64986846862960814364819487),(33,9187564034428878995570),(34,2454456318477390948396892701327391),(35,1360219041746509859),(36,126456119214201),(37,1058467423098429554),(38,454657123792903175203260073798981189361678),(39,55311271125693298064490527),(40,1121523865061089419),(41,12953321586),(42,995413179554685074),(43,2454448887210230167289970563498015),(44,15772000427),(46,15771984011),(47,8486430041270303055894),(48,995415378846400626),(49,35727181038511072298304016224404897823),(50,2776769487340044554719589986047899801407979551),(52,1080992568866095151),(53,129207314825355),(54,1360219035572641839),(56,74962034874184199735730190),(57,131954281152545),(60,75259838637609664867852320),(62,873796743262683250),(63,1761313),(66,14698414113),(67,1458346),(69,704545),(71,1035946124077326383),(72,8486470661086244921458),(73,106394327428013047157358624),(74,70730241085224981237751855),(78,224852409729030),(80,279804674422274725315143262222),(83,1925150),(85,4868253717376505554402170103914510),(86,8486484122404553154610),(87,74961887304717066066722847),(88,75264487744112722690883698),(93,1080981572138762352),(94,9187519004480523280431),(96,2292179706860665627358148860051487),(97,178),(99,4169356017258796933134),(101,12013690994),(102,25993897523210070901538822),(103,11611234443),(104,36271943912930937720291360),(105,9187518992384485949593),(107,1121516717631668418),(108,106115288629401),(109,1121525514328285298),(110,3689758668148806246415),(112,116561924391106),(113,101167351931027),(115,1499283),(116,136904365744242),(118,5050849891308454728839693901094944),(119,977399330331181209),(120,1121515618656944322),(121,1121516715953242166),(123,203417369485362),(124,121510599205058),(125,136904969920626),(126,13577312604388730609711),(127,9187564036628237844594),(128,968390482211733654),(129,819234),(130,12282298507),(132,616566682714219566822353797150),(134,1499250),(135,202317723639856),(136,128657558978707),(138,136901547188390),(139,124259243548786),(141,1121515617918664857),(146,136901479989383),(147,62266394734841393131495447),(148,8080642294766995259542),(161,9187460452737296728210),(168,36574323099424718399799330),(176,1117024664419754118),(185,986406528108871734),(192,4464621016580431929376),(193,118210990121095),(196,544983937785987104),(197,55497297290311987246705503494408912910),(201,9187559539076192723097),(220,1040425531965784198),(221,136903291977842),(223,15052993574142812094489),(230,5030631855191235327265835814608928),(232,12322906976431257542670),(235,34155401386890355515187232),(243,136903694557298),(248,968389382498361479),(249,8080619722334240243726),(250,66524144730137),(256,75264635322574959376261330),(257,120960977657970),(272,136349643120670),(274,62871226962404328078450824),(276,120410953375858),(278,1116998272919207993),(283,127008090284239),(306,75263565325837645441851527),(307,1121515066552057970),(308,409870998880526350),(309,846816881224440323224990384150),(312,75263786695773729211220082),(315,1080984316354281584),(321,106114885968032),(331,120410953392322),(336,14362787926),(338,5030631855191235327246594361122848),(346,1121516168412774514),(350,2028466292051599846406918072688663),(358,12765867561265159356490),(364,9150684070826116391064),(366,614090803521155609590000640032),(370,15772155968),(375,86441110935733452277014553),(380,15705333875),(382,569518312461471699435135221875),(390,247615513834210991420853075974),(391,16712114290),(393,1693419988130136120),(397,1080990368231260192),(403,117659959230487),(408,15772377293),(410,1017933926738837618),(411,43435876941838),(414,995415378242396298),(420,166029410197518),(424,9187519000630822903922),(439,134704335839346),(443,1657386792527724592),(454,16712081601),(455,30224916589484681816432654),(465,74223746039826),(466,124259244089458),(476,17594266599438),(482,8523382168583599439904),(483,8080218887672142495775),(485,6174736416),(487,279804674938864631319263182879),(494,30790016974870),(505,413),(523,432),(537,420),(539,16926990841650492131688462),(545,428),(547,424),(553,124259646742642),(564,34155548960833047976206358),(567,1585333594590093344),(569,86441406191725022686732313),(570,16712040562),(571,355810211233259542),(584,1062978718233084019),(592,136904365981810),(599,136904365719666),(605,986407080079450226),(607,1099002568590942322),(621,1666451723256750181),(628,986406527370879090),(658,16711909490),(678,1585329197415661585),(680,1080977167783157775),(688,8634062633025789837426),(689,120410952876146),(696,8080583679793862803478),(703,990912328974811250),(712,1053962723153600659),(717,70730241085243671257890931),(736,136904768684146),(737,3547439),(738,113262583201825),(744,13893034048),(751,3514655),(752,981904029939548275),(759,63779392602162),(765,508942495779250208),(766,3481903),(772,986407080079573106),(793,80273610948638),(801,3514703),(809,3514711),(812,3416411),(822,1080944184179867760),(825,127005807460406),(827,1080977173152145472),(828,12214255649),(833,16175030445),(839,819738705199775883),(843,3449203),(849,15705358563),(865,4464621008333423632416),(944,927821796849270862),(1016,7969961829223347151000),(1032,121509458231453),(1087,12886147105),(1098,131956831551569),(1106,3547423),(1108,127007418351694),(1112,1080956830509563958),(1119,15436611617),(1128,3514721),(1132,120959232483488),(1134,14698537165),(1172,3481969),(1177,119859653066785),(1185,1693419988129865753),(1204,12953452601),(1217,14698561741),(1255,1974350),(1259,1974302),(1295,972895730502393991),(1310,15772155937),(1319,15772385453),(1324,131955220422686),(1330,3408064),(1374,981904030141407378),(1399,134155050057884),(1405,113259361722383),(1407,128107534688406),(1431,927847080649941007),(1443,131955220938833),(1454,1053962723422486666),(1465,7969961829223346929810),(1506,1080977172481056822),(1569,1035911480870166551),(1607,136905305702581),(1613,1117024663345430617),(1654,1080962878159519856),(1660,103367400738063698075328543),(1672,702640714290700335),(1694,1117005967486820430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x293c27f833d0921 0xac031812500b2 0xbc17e4059811e 0x19402c800300ba) (w 0x9da017c007011e 0x3841328aff00a2 0x146198829701e2 0x2dc028830d1069)) (q (w 0x1bf41dc80b3016a 0x210c3ba8551102e 0x9c2898193005e 0x1043e9402f800e) (w 0x204a02cc7e100a3 0xac02c81d9009e 0x1662898027000e 0xc5c18e81830449))) (q (q (w 0xa5c19880e1143e 0x332019c02b0066 0x176044809d037e 0x5c02e80331069) (w 0xe3c055816103aa 0x1dd42a888170772 0xac11980591086 0xbc1f58007004e)) (q (w 0x31c3ea402f8a26 0xce3f087d3165e 0x76408783cf1025 0x11c42883f30d16) (w 0xac20b80330b86 0x144c0178007004e 0x104019402f814e 0x13a02cc02b0fa6)))) (q (q (q (w 0x203c081404f83b2 0x9c02c804f0ebe 0x6f4010404f800e 0x2f439088110b2e) (w 0x1a401f8c8f19da 0x19b202cc2f9000e 0xf413780e3020a 0x1a401f80590176)) (q (w 0x1c01782f9004e 0x44390403d809e 0x13420384090bc2 0x110c1dc80b30c86) (w 0x22c4082403f902e 0x20d4128859b049a 0x209c64d804500ae 0x1dd44218233007e))) (q (q (w 0x2cc42f802b0fc2 0xfe40b80e70772 0x22401f83a302c1 0x1dd42a8803d0772) (w 0x1c013804f1086 0x604068402f805e 0x76439b872714b2 0x1d14013802b0e62)) (q (w 0x1434017c007005e 0x20c4008871c807b 0x20ec37c80b700ba 0x2cc11983eb0026) (w 0x105c2e1834908ee 0xdc0e7401180ce 0x1be4137811502ee 0x110c2ef882308e6))))) (q (q (q (q (w 0x4403384170b86 0x1c013802f007a 0xba008c02f139e 0x5442f740138a16) (w 0x2d74102839d01ee 0xcdc23780030186 0x1a5c22188d10092 0x170c03383490866)) (q (w 0x20c2001c855082e 0x3dc0a880ad00ba 0x11bc00b80c3040a 0x23441198049066e) (w 0x11dc21986970886 0x105c2e180670692 0x204c00388550006 0x4401e80270026))) (q (q (w 0xc01e87408007 0x4601385d10007 0x105c2e180470205 0x3f442140138056) (w 0x4c00bc4970932 0x1a2c003850f0022 0xe013800307e6 0x4c406182830041)) (q (w 0x1fc098801c8023 0x170c03640138006 0xfcc3458017082e 0x166c0678094803b) (w 0x144c03f81110042 0x742013c0070006 0x1f7c3eb826b08f6 0x6403f87d3165e)))) (q (q (q (w 0x190c33c80c900fe 0x22c28984430ca6 0x7401380070006 0x16002850d000e) (w 0x76002802b0025 0x19dc0c5840d19f1 0x1f5c08987d30116 0x110c3298643165e)) (q (w 0xac20b85c3008e 0x10cc34b84db000a 0xc03f801d000e 0x22fc2868003027a) (w 0x1600180050056 0x4c008c0110005 0x11c26d81028027 0x105c21985c30d2e))) (q (q (w 0x4c001800700fe 0x143c00240038022 0x1c9c08140038006 0xe00180058e7a) (w 0x8840eb4011821a 0x1bc412987a28027 0x9e23b8006803b 0x1f4c3cf87310172)) (q (w 0x2017c87f0dd6 0x1c001804300f2 0x1c0e68000806f 0x206a01bc0370a1a) (w 0x205c0218d3d0312 0xc01b801d0bf6 0x17ec4544037800e 0xdc1938027003a)))))) (q (q (q (q (q (w 0x76017887f000e 0x9615a80030049 0x158c2b085910d1d 0x746218026806f) (w 0x49c1dc403d90fe 0xf437381730f4e 0x21fc003800300ce 0x9a01ec01d1026)) (q (w 0x7401e8813064e 0x4c000401d90fe 0xc003850d0212 0x1cb4129873710fe) (w 0x1d0400e86e1005e 0x92009c011003a 0x2cc080401d8006 0x1404102836f07ba))) (q (q (w 0xe942cb85950186 0x17ec42840258006 0xbe28a8012804f 0x9e11680270fb9) (w 0x2bba01ec5190025 0x2c421485251022 0xc3c25084bf005a 0xf435183a50026)) (q (w 0x1f7201fc003005e 0xf401f822d0bf6 0xc08680070002 0x15c201fc0130a1e) (w 0x15413f81e70816 0x8c46e859504e2 0xc3c25784a10196 0x1a8c19382a1191e)))) (q (q (q (w 0x4c086803d005e 0xf4013803f0006 0x8e001810d000e 0x21fc011850f0025) (w 0xdc407c857e8027 0x3c41798031065a 0x45c19a8b7300fa 0x3c001810d0452)) (q (w 0x204c03381f28047 0x82013c0070e82 0x9a017c59709c6 0x6428580010452) (w 0x9e00980030a26 0xdbc3f8840b0635 0x165c2ca84e3010e 0x142c289802700c2))) (q (q (w 0x4c00180190056 0x640158036804f 0x206a018c0030026 0xde3a4870105de) (w 0x250c370801f0de1 0x105c34f88a5006e 0x1084060401f87e6 0x1d3c3d186e70f6a)) (q (w 0x165c279801f0e5a 0xb642aa803100c2 0x1c2868001003a 0x641f580030056) (w 0x1ed200ec0270026 0x94420580290626 0xaac102836f0fe2 0x1a7c29885550186))))) (q (q (q (q (w 0x1841f985970b2a 0x74034838d0062 0xc00c802b000e 0x1a00ec0270026) (w 0x146400e401f80be 0xb40a180b0804f 0x11d401184a106b6 0x1a8c08b850f0a4a)) (q (w 0xc00980190a2a 0x1be40fa88548047 0x1eb4013801d0046 0x7601380130056) (w 0xdc4128805b086d 0x8141b784450b12 0x9e025802e8047 0x165c012853112d1))) (q (q (w 0xb600180528053 0x4e009801d0262 0x76009800301b5 0x114431984690ec1) (w 0x182425d82030166 0xc114806b000e 0xbc4c180ee805f 0xc11480010122)) (q (w 0x3ec08d402f8026 0x760098003003a 0x7428a81cd000d 0xc086800105ca) (w 0x95442a401d8a16 0x7651e801c8063 0x171433b8b2f0019 0x363ec87570116)))) (q (q (q (w 0xde009800306a1 0x8e2e083190045 0x1284133843101fd 0xc07480130d06) (w 0x3242b182a0807b 0x1a4003403f8166 0x165417580228087 0x3c06b807d0862)) (q (w 0x10c001830f0026 0xc25784a1007e 0x82011c0370d46 0xf4011402189d2) (w 0x8e00e80370d46 0x8e011800301e5 0xa8410280c907b9 0x114c1eb82010376))) (q (q (w 0x170412884c101c2 0x11d41ad811b01a6 0xc009830f0a4a 0x10b400d82b4806f) (w 0x12bc25080cb0012 0x1a8c00dc0130006 0xf600e8023006e 0x99c065842d1579)) (q (w 0x4c01d84af0942 0x1a8c01e800301d2 0xde011801d006e 0x1ec400180790ce5) (w 0xee286879f000e 0x32c004850f0569 0x1a8c00d8003095e 0x7401180370076))))))) (q (q (q (q (q (w 0x1c28c81088013 0x8e28680090006 0x6c25f88dd01d9 0x1a8c398830f0212) (w 0x1d140038003003a 0x26004802313ae 0xc00383c500a1 0x6c1e382a08037)) (q (w 0x73200dc7e50fc2 0xc0038001078a 0x11dc28c82a48047 0x1c01182a10192) (w 0x514166401b8036 0x24c387843d087e 0x1f4c11b840b0796 0x1f843eb80130082))) (q (q (w 0x8e00383f30cca 0x196401185190065 0x20e2011c00714ca 0x5c36180a101ba) (w 0x17f402383f30d16 0x8c0038001088e 0x2f1200bc0090036 0x1ed43d881810a32)) (q (w 0x1c00480170f3e 0xc421b40178a1a 0x814003881300ce 0x743518003066a) (w 0x243ee8003007e 0x7c403e401b802e 0x8a419a801b001e 0x5c35180130006)))) (q (q (q (w 0x2bc150400f803a 0x1eb40048017001e 0x5c3ee400f802e 0xaf423c80388037) (w 0x206c03380710652 0x212c3be885b1072 0x95401240238166 0xc03080070046)) (q (w 0x1a8c003801f05ba 0x43618854803f 0x7e003801f0a1e 0x7c15080310029) (w 0x7400380030036 0x1eb40078009002e 0x275c01a400f802e 0x440038009001e))) (q (q (w 0x32007c0850013 0x3c49980730a32 0x14340048679000e 0x2409e8009117e) (w 0x16001810d000a 0xc0dc807d010d 0x6400180208013 0xbdc204400d800a)) (q (w 0x8a4006800901aa 0xc28980130222 0x362004c0050032 0x1400982ad11b2) (w 0x24a46888376801f 0x3c0a38011888e 0x24030859709e6 0x1c2868b470002))))) (q (q (q (w 0x6400180130016 0xbc0134009800a 0x6403f80030a16 0x1f2007c009000a) (w 0x3419a812901aa 0xc1d280130452 0x1e9a006c0050032 0x1cb43d186c504d2)) (q (w 0x1a400680610052 0x2bec004800f0d46 0x4c005802b000e 0xe00280030032) (w 0x42004c02d0009 0x240a384f3112a 0xc28c850f0002 0x1c00980050016))) (q (w 0x11442a686ba800f 0x240a380070b2e 0x403f80130016 0x143c1f986650032) (w 0x1d6c000c0050006 0x63f980008007 0x80030205 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h31 h48 h51 h55 h59 h61 h62 h79 h95 h112 h119 h123 h125 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4096,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1232,(R (R Z2217 u111 111) u123 123),Z3543⟩,⟨(R Z403 u70 70),Z1444,(R u48 Z2458 48),Z3808⟩,⟨Z607,Z1799,(R u126 Z2793 126),Z3938⟩,⟨Z951,Z2021,Z3113,Z4017⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4117,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1283,(R u48 Z2242 48),Z3618⟩,⟨Z459,(R u30 Z1617 30),(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z1850,Z2859,(R Z3957 u14 14)⟩,⟨Z1021,Z2070,(R u63 (R u48 Z3270 48) 63),Z4037⟩⟩,⟨⟨⟨Z172,Z4144,Z172,Z172⟩,Z1369,(R u13 Z2294 13),Z3684⟩,⟨Z525,(R u98 (R u65 Z1694 65) 98),Z2681,Z3899⟩,⟨(R u48 Z796 48),Z1903,(R (R Z2934 u59 59) u61 61),(R (R Z3975 u51 51) u79 79)⟩,⟨(R (R Z1126 u70 70) u94 94),Z2112,Z3337,Z4057⟩⟩,⟨⟨⟨Z310,Z4165,Z310,Z310⟩,Z1423,(R u126 Z2365 126),Z3749⟩,⟨(R Z561 u79 79),Z1751,(R u119 Z2729 119),(R Z3919 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1959,Z2995,Z3994⟩,⟨Z1210,(R u98 Z2158 98),Z3467,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1248,(R (R Z2222 u111 111) u123 123),Z3574⟩,⟨(R u13 (R u1 Z417 1) 13),(R u30 (R u13 Z1453 13) 30),(R Z2511 u51 51),Z3823⟩,⟨Z614,(R u34 Z1811 34),Z2802,(R Z3943 u14 14)⟩,⟨Z963,Z2034,(R (R Z3120 u123 123) u128 128),Z4022⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4121,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1322 82),Z2257,Z3633⟩,⟨Z497,(R Z1631 u31 31),(R u119 Z2626 119),Z3875⟩,⟨(R u13 Z726 13),Z1866,(R Z2883 u55 55),(R Z3962 u79 79)⟩,⟨Z1051,Z2083,(R u63 (R u48 Z3274 48) 63),Z4042⟩⟩,⟨⟨⟨Z187,Z4148,Z187,Z187⟩,(R (R Z1389 u95 95) u123 123),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3697⟩,⟨Z531,(R u34 (R Z1729 u2 2) 34),Z2693,Z3903⟩,⟨Z817,(R u34 (R u6 Z1912 6) 34),Z2948,(R Z3979 u79 79)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2117,Z3372,Z4061⟩⟩,⟨⟨(R Z322 u5 5),Z1427,(R u63 (R u48 Z2390 48) 63),Z3761⟩,⟨Z575,Z1777,Z2736,Z3924⟩,⟨(R u82 Z906 82),(R Z1983 u55 55),(R u126 Z3004 126),Z3998⟩,⟨Z1215,Z2166,Z3493,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4107,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1265,(R u48 Z2228 48),Z3581⟩,⟨(R u1 Z426 1),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2538,Z3831⟩,⟨(R u13 Z630 13),(R u98 Z1827 98),(R u127 (R u119 Z2841 119) 127),(R Z3948 u14 14)⟩,⟨(R u82 Z998 82),Z2047,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4027⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4127 u51 51),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1337 u94 94),Z2269,Z3641⟩,⟨(R Z510 u66 66),(R (R Z1657 u95 95) u128 128),(R u119 Z2633 119),Z3883⟩,⟨Z777,Z1886,(R u119 Z2889 119),(R Z3966 u79 79)⟩,⟨Z1063,Z2091,Z3320,Z4046⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4154 u51 51),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1394,Z2329,Z3719⟩,⟨Z542,(R u98 Z1735 98),Z2699,Z3908⟩,⟨Z830,(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z3984⟩,⟨(R u119 Z1171 119),(R u34 Z2128 34),Z3434,Z4066⟩⟩,⟨⟨Z336,Z1432,(R u63 Z2398 63),Z3765⟩,⟨Z593,Z1789,(R Z2751 u125 125),Z3928⟩,⟨(R u82 Z912 82),(R Z2006 u111 111),Z3091,Z4007⟩,⟨Z1223,(R Z2191 u59 59),Z3500,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4111,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1274,(R u48 Z2235 48),Z3603⟩,⟨(R u65 Z446 65),(R (R (R Z1499 u77 77) u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3847⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),(R u98 Z1837 98),(R u127 (R u119 Z2849 119) 127),(R Z3953 u14 14)⟩,⟨(R u82 Z1009 82),(R Z2059 u112 112),(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4031⟩⟩,⟨⟨⟨Z139,Z4131,Z139,Z139⟩,(R (R Z1363 u31 31) u59 59),Z2276,Z3651⟩,⟨Z518,(R u34 (R u1 Z1668 1) 34),Z2664,Z3895⟩,⟨Z785,Z1894,(R Z2911 u128 128),(R Z3970 u79 79)⟩,⟨Z1075,Z2102,Z3327,Z4052⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22),Z4159,(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22),(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22)⟩,Z1413,(R u126 Z2361 126),Z3735⟩,⟨Z554,(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),(R (R Z2990 u26 26) u62 62),Z3988⟩,⟨Z1191,(R u98 Z2151 98),Z3462,Z4071⟩⟩,⟨⟨Z353,Z1438,(R u48 Z2446 48),Z3799⟩,⟨Z598,Z1793,(R (R Z2779 u22 22) u62 62),(R Z3934 u51 51)⟩,⟨Z934,(R u48 Z2016 48),(R Z3096 u59 59),Z4011⟩,⟨Z1227,(R Z2196 u59 59),Z3538,(R Z4092 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4097,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1233,(R (R Z2219 u111 111) u123 123),Z3545⟩,⟨Z404,Z1446,(R u48 Z2459 48),Z3809⟩,⟨Z610,(R u34 Z1800 34),(R u126 Z2794 126),(R (R Z3940 u14 14) u79 79)⟩,⟨Z952,(R u48 Z2025 48),Z3117,Z4019⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4118 u51 51),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1285,Z2247,Z3619⟩,⟨(R (R (R Z484 u2 2) u14 14) u26 26),(R u30 Z1618 30),(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z1852,Z2878,(R Z3958 u14 14)⟩,⟨Z1023,Z2076,(R u63 Z3271 63),Z4038⟩⟩,⟨⟨⟨Z173,Z4145,Z173,Z173⟩,Z1370,(R Z2297 u61 61),Z3686⟩,⟨Z528,(R u98 (R u65 Z1695 65) 98),Z2682,Z3900⟩,⟨(R u48 Z797 48),Z1905,(R (R Z2935 u59 59) u61 61),(R Z3976 u79 79)⟩,⟨Z1129,Z2114,Z3339,Z4058⟩⟩,⟨⟨Z317,Z1424,(R u126 Z2374 126),Z3756⟩,⟨(R Z563 u79 79),Z1764,(R u119 Z2730 119),Z3921⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z1965,(R u126 Z2997 126),Z3995⟩,⟨Z1211,(R u98 Z2160 98),Z3488,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4103,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1251,Z2223,Z3575⟩,⟨(R u1 Z421 1),(R u30 (R u13 Z1455 13) 30),(R Z2512 u51 51),Z3826⟩,⟨Z615,(R u34 Z1812 34),(R u127 (R u119 Z2834 119) 127),(R Z3944 u14 14)⟩,⟨Z964,Z2041,(R Z3121 u123 123),Z4023⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1323 82),Z2258,Z3635⟩,⟨Z498,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u119 Z2627 119),Z3880⟩,⟨Z729,(R Z1877 u5 5),(R Z2884 u55 55),(R Z3963 u79 79)⟩,⟨Z1053,Z2086,Z3317,Z4043⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4149,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1390 u95 95) u123 123),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3703⟩,⟨Z532,(R u98 Z1730 98),Z2695,Z3905⟩,⟨Z820,(R u34 Z1916 34),Z2958,Z3981⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3384,Z4062⟩⟩,⟨⟨Z330,Z1428,(R u63 (R u48 Z2392 48) 63),Z3762⟩,⟨Z588,Z1779,(R u119 Z2738 119),Z3925⟩,⟨(R u82 Z907 82),(R Z1984 u55 55),Z3015,Z4003⟩,⟨Z1216,Z2170,Z3495,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4108 u51 51),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1267,(R u48 Z2229 48),Z3582⟩,⟨(R u65 Z434 65),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2539,Z3832⟩,⟨(R u13 Z631 13),(R u98 Z1828 98),(R u127 (R u119 Z2843 119) 127),(R Z3949 u14 14)⟩,⟨(R u82 Z1000 82),Z2053,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z4028 u51 51)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4128,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1341,(R Z2270 u112 112),Z3642⟩,⟨Z512,(R (R Z1658 u94 94) u128 128),(R u119 Z2639 119),Z3884⟩,⟨Z782,Z1887,(R u119 Z2892 119),(R Z3967 u79 79)⟩,⟨Z1064,Z2093,Z3322,Z4047⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4155 u51 51),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1400,(R u48 Z2330 48),Z3722⟩,⟨Z546,(R u98 Z1736 98),Z2700,Z3911⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),Z3985⟩,⟨(R Z1176 u95 95),(R u34 Z2134 34),Z3437,Z4067⟩⟩,⟨⟨Z342,Z1433,(R u63 Z2399 63),Z3773⟩,⟨Z594,Z1790,Z2753,Z3929⟩,⟨(R u82 Z914 82),Z2011,(R Z3092 u59 59),Z4008⟩,⟨Z1224,Z2192,Z3505,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4112,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1277,(R u48 Z2236 48),Z3613⟩,⟨(R u65 Z447 65),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u98 Z1839 98),(R u127 (R u119 Z2850 119) 127),(R Z3954 u14 14)⟩,⟨(R u82 Z1010 82),(R Z2063 u112 112),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4032⟩⟩,⟨⟨⟨Z141,(R Z4141 u51 51),Z141,Z141⟩,(R (R Z1364 u31 31) u59 59),Z2281,Z3670⟩,⟨Z519,(R u34 (R u1 Z1669 1) 34),(R (R Z2670 u20 20) u51 51),(R Z3896 u14 14)⟩,⟨(R u48 Z786 48),Z1898,Z2912,(R Z3971 u79 79)⟩,⟨(R u82 Z1103 82),Z2103,Z3328,Z4053⟩⟩,⟨⟨⟨Z300,Z4160,Z300,Z300⟩,(R (R Z1418 u20 20) u26 26),Z2362,Z3738⟩,⟨Z558,(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),(R (R Z2991 u26 26) u62 62),Z3990⟩,⟨Z1192,(R u98 Z2152 98),Z3463,Z4072⟩⟩,⟨⟨(R Z400 u70 70),Z1439,(R u48 Z2453 48),Z3800⟩,⟨Z600,Z1794,(R u126 Z2781 126),Z3935⟩,⟨(R (R Z940 u20 20) u51 51),Z2017,Z3097,Z4012⟩,⟨Z1228,Z2200,Z3539,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1235,(R Z2220 u123 123),Z3560⟩,⟨(R Z405 u70 70),Z1447,(R u48 Z2460 48),Z3813⟩,⟨Z612,(R u34 Z1801 34),Z2795,(R Z3941 u14 14)⟩,⟨Z960,(R u48 Z2028 48),(R (R Z3118 u123 123) u128 128),Z4020⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4119,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1286,Z2252,Z3620⟩,⟨Z486,(R u30 Z1620 30),(R u119 Z2621 119),Z3866⟩,⟨(R (R Z723 u70 70) u94 94),Z1854,(R Z2880 u55 55),(R Z3959 u14 14)⟩,⟨Z1038,Z2077,(R u63 (R u48 Z3272 48) 63),Z4039⟩⟩,⟨⟨⟨Z184,Z4146,Z184,Z184⟩,Z1375,Z2307,Z3688⟩,⟨Z529,(R u34 Z1720 34),Z2690,Z3901⟩,⟨Z814,(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),(R Z3977 u79 79)⟩,⟨Z1130,Z2115,Z3341,(R Z4059 u51 51)⟩⟩,⟨⟨Z318,Z1425,(R u126 Z2375 126),Z3758⟩,⟨(R Z564 u79 79),(R Z1769 u51 51),Z2732,Z3922⟩,⟨(R u82 Z901 82),(R Z1979 u55 55),(R u126 Z2998 126),Z3996⟩,⟨Z1213,(R u98 Z2161 98),Z3489,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4104,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1260 u26 26),(R u48 Z2224 48),Z3578⟩,⟨(R u13 (R u1 Z423 1) 13),(R u13 Z1464 13),Z2525,Z3829⟩,⟨Z616,(R u34 Z1813 34),(R u127 (R u119 Z2837 119) 127),(R Z3945 u14 14)⟩,⟨Z966,Z2043,(R (R Z3122 u123 123) u128 128),Z4024⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4125,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1328 82),Z2259,Z3637⟩,⟨(R Z507 u66 66),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2630,Z3881⟩,⟨(R u13 Z735 13),Z1880,(R u119 Z2886 119),(R Z3964 u79 79)⟩,⟨Z1057,Z2088,Z3318,(R Z4044 u51 51)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4150,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2327 u77 77) u125 125),Z3706⟩,⟨Z536,(R u98 Z1731 98),Z2696,Z3906⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z3982⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3412,Z4063⟩⟩,⟨⟨Z332,Z1429,(R u63 Z2394 63),Z3763⟩,⟨Z590,Z1780,(R u119 Z2739 119),Z3926⟩,⟨(R u82 Z909 82),(R u119 Z1987 119),Z3071,(R Z4005 u51 51)⟩,⟨Z1217,Z2172,Z3496,Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4109,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1268,(R u48 Z2230 48),Z3601⟩,⟨(R u65 Z440 65),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨(R u13 Z634 13),(R u98 Z1829 98),(R u127 (R u119 Z2846 119) 127),(R Z3950 u14 14)⟩,⟨(R u82 Z1007 82),Z2056,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4029⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1343,(R Z2271 u112 112),Z3644⟩,⟨Z513,(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),Z3885⟩,⟨Z783,Z1892,Z2898,(R Z3968 u79 79)⟩,⟨Z1069,Z2096,Z3323,Z4048⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4156 u51 51),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1401,(R u48 Z2331 48),Z3726⟩,⟨Z547,(R u98 Z1737 98),Z2710,(R Z3912 u51 51)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z2965,Z3986⟩,⟨Z1182,(R u98 Z2145 98),Z3446,Z4068⟩⟩,⟨⟨Z345,Z1436,(R u63 Z2401 63),Z3774⟩,⟨Z595,Z1791,Z2756,Z3930⟩,⟨(R u82 (R Z916 u66 66) 82),(R u48 Z2013 48),(R Z3093 u59 59),Z4009⟩,⟨Z1225,(R Z2193 u59 59),Z3524,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4114,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1280,(R u48 Z2240 48),Z3614⟩,⟨(R u65 Z452 65),(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨(R (R Z719 u70 70) u77 77),(R u98 Z1840 98),(R u127 (R u119 Z2852 119) 127),(R (R Z3955 u14 14) u51 51)⟩,⟨(R u82 Z1011 82),Z2064,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4034⟩⟩,⟨⟨⟨Z159,(R Z4142 u51 51),Z159,Z159⟩,(R (R Z1366 u31 31) u59 59),(R u13 Z2283 13),Z3680⟩,⟨Z522,(R u98 (R u65 Z1689 65) 98),(R (R Z2671 u20 20) u51 51),(R Z3897 u79 79)⟩,⟨(R u48 Z787 48),Z1900,Z2920,(R Z3973 u79 79)⟩,⟨(R u82 Z1109 82),Z2106,Z3333,Z4054⟩⟩,⟨⟨⟨Z308,Z4162,Z308,Z308⟩,(R (R Z1420 u20 20) u26 26),(R u126 Z2363 126),Z3739⟩,⟨(R Z559 u79 79),(R u98 (R Z1745 u66 66) 98),(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1955 u70 70),(R u126 Z2992 126),Z3992⟩,⟨Z1202,(R u98 Z2154 98),Z3464,(R Z4073 u51 51)⟩⟩,⟨⟨(R Z401 u70 70),Z1440,(R u48 Z2456 48),Z3803⟩,⟨Z601,Z1795,(R u126 Z2787 126),Z3936⟩,⟨(R (R Z941 u20 20) u51 51),(R u48 Z2019 48),Z3111,Z4013⟩,⟨Z1230,Z2205,Z3540,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1247,(R (R Z2221 u111 111) u123 123),Z3572⟩,⟨Z406,(R u30 Z1452 30),Z2488,Z3817⟩,⟨Z613,(R u34 Z1802 34),(R u126 Z2799 126),(R Z3942 u14 14)⟩,⟨Z961,(R u48 Z2031 48),(R (R Z3119 u123 123) u128 128),Z4021⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4120,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1316 82),Z2253,Z3632⟩,⟨Z489,Z1623,Z2623,Z3868⟩,⟨(R u13 Z725 13),Z1855,(R Z2881 u55 55),(R Z3961 u79 79)⟩,⟨(R (R Z1044 u5 5) u22 22),Z2080,(R u63 Z3273 63),Z4040⟩⟩,⟨⟨⟨Z185,Z4147,Z185,Z185⟩,Z1381,(R (R Z2323 u111 111) u125 125),Z3691⟩,⟨Z530,(R u34 Z1726 34),Z2691,Z3902⟩,⟨Z815,(R u34 Z1911 34),Z2947,(R Z3978 u79 79)⟩,⟨Z1135,Z2116,Z3353,Z4060⟩⟩,⟨⟨Z320,Z1426,(R Z2377 u112 112),Z3760⟩,⟨Z565,(R Z1770 u51 51),Z2733,Z3923⟩,⟨(R u82 Z903 82),(R Z1982 u55 55),(R u126 Z3003 126),Z3997⟩,⟨Z1214,(R u98 Z2163 98),Z3491,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4106,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1262,Z2227,Z3579⟩,⟨(R u13 (R u1 Z424 1) 13),(R (R (R Z1494 u77 77) u94 94) u95 95),Z2537,Z3830⟩,⟨Z617,(R u98 Z1826 98),(R u127 (R u119 Z2840 119) 127),(R Z3946 u14 14)⟩,⟨(R u82 Z997 82),Z2044,(R u126 Z3220 126),Z4026⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1329 82),Z2265,Z3639⟩,⟨(R Z509 u66 66),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u119 Z2632 119),Z3882⟩,⟨(R Z749 u31 31),Z1882,(R u119 Z2888 119),(R Z3965 u79 79)⟩,⟨Z1058,Z2089,Z3319,Z4045⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4153 u51 51),(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1393 u95 95) u123 123),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3716⟩,⟨Z541,(R u98 Z1732 98),Z2697,Z3907⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 (R u6 Z1923 6) 34),(R (R Z2960 u123 123) u125 125),Z3983⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2126 34),Z3424,Z4065⟩⟩,⟨⟨Z333,Z1430,(R u63 Z2396 63),Z3764⟩,⟨Z592,Z1781,(R u119 Z2742 119),Z3927⟩,⟨(R u82 Z910 82),(R u119 Z1996 119),Z3085,(R Z4006 u51 51)⟩,⟨Z1222,Z2179,Z3498,Z4083⟩⟩⟩,⟨⟨⟨⟨Z88,Z4110,Z88,Z88⟩,Z1273,Z2233,Z3602⟩,⟨(R u65 Z441 65),(R (R (R Z1498 u77 77) u94 94) u125 125),(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨(R u13 Z637 13),(R u98 Z1836 98),(R u127 (R u119 Z2847 119) 127),(R Z3951 u14 14)⟩,⟨(R u82 Z1008 82),(R Z2058 u112 112),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4030⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1349,(R Z2275 u112 112),Z3649⟩,⟨Z517,(R u34 (R u1 Z1666 1) 34),Z2647,Z3886⟩,⟨(R u48 Z784 48),Z1893,Z2901,(R Z3969 u79 79)⟩,⟨Z1072,Z2097,Z3325,Z4050⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u77 77),Z4158,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,Z1404,(R (R Z2354 u14 14) u62 62),Z3733⟩,⟨Z548,(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),Z2968,Z3987⟩,⟨Z1190,(R u98 Z2148 98),Z3460,Z4069⟩⟩,⟨⟨(R Z352 u79 79),Z1437,(R u63 Z2402 63),Z3794⟩,⟨Z597,Z1792,(R (R Z2778 u22 22) u62 62),Z3933⟩,⟨Z917,Z2014,(R Z3094 u59 59),Z4010⟩,⟨Z1226,(R Z2195 u59 59),Z3536,(R Z4091 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4116,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1282,(R u48 Z2241 48),Z3617⟩,⟨(R Z455 u77 77),Z1606,(R u98 (R u82 Z2583 82) 98),Z3858⟩,⟨(R (R Z720 u77 77) u94 94),(R u98 Z1841 98),(R u119 Z2855 119),(R Z3956 u14 14)⟩,⟨(R u82 Z1012 82),Z2065,(R u63 Z3269 63),Z4035⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z4143,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,(R (R Z1367 u31 31) u59 59),(R u13 Z2285 13),Z3682⟩,⟨Z524,(R u98 (R u65 Z1692 65) 98),Z2678,Z3898⟩,⟨(R u48 Z795 48),Z1901,(R (R Z2933 u59 59) u61 61),(R Z3974 u79 79)⟩,⟨(R u82 Z1115 82),Z2109,Z3335,Z4055⟩⟩,⟨⟨⟨Z309,Z4163,Z309,Z309⟩,Z1421,Z2364,Z3745⟩,⟨(R Z560 u79 79),Z1746,(R u119 Z2727 119),(R Z3918 u14 14)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1958,Z2994,Z3993⟩,⟨(R (R Z1208 u20 20) u22 22),(R u98 Z2157 98),Z3465,Z4074⟩⟩,⟨⟨(R Z402 u70 70),Z1441,(R u48 Z2457 48),Z3806⟩,⟨Z604,Z1796,(R u126 Z2788 126),Z3937⟩,⟨Z948,(R u48 Z2020 48),Z3112,Z4014⟩,⟨Z1231,Z2211,Z3542,Z4095⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
