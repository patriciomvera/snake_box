import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2567062 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 133603213598867) (lf 14698520733) (lf 3408215)) (node (lf 7674638256168252850312) (lf 630857) (lf 136904835915977) (lf 3383707)) (node (lf 6789122479188201341064) (lf 7315497035) (lf 134156727894226) (lf 119857371365406)) (node (lf 6912532487) (lf 120410953392339) (lf 3277079) (lf 117661569302606))) (node (node (lf 9597689991) (lf 1396146674501730326) (lf 6376087583) (lf 3539297)) (node (lf 99516339658901) (lf 98530627489893313900199942) (lf 130307900334283) (lf 119856431841296)) (node (lf 10805829783) (lf 114912858300615) (lf 2039929) (lf 14362632278)) (node (lf 12416524425) (lf 7852433491) (lf 3162411) (lf 136353804124246))) (node (node (lf 900812294115631238) (lf 101717107974297) (lf 106994141370980030466244642) (lf 3457387)) (node (lf 47830836371463) (lf 5973286983) (lf 15906726093) (lf 117657945423896)) (node (lf 88521357631641) (lf 62128917192781) (lf 2007277) (lf 102266795671606)) (node (lf 15906218155) (lf 14430126278) (lf 3211577) (lf 16107044965))) (node (node (lf 113809185431691) (lf 12550824107) (lf 128108608643271) (lf 3473779)) (node (lf 118208171532435) (lf 12175328513094859710530) (lf 132506990739664) (lf 14362574934)) (node (lf 811043) (lf 132505178579089) (lf 3260675) (lf 123157785346106)) (node (lf 132503030833297) (lf 66526963769417) (lf 3342663) (lf 132503030833297)))) (node (node (node (lf 1204363) (lf 12416622771) (lf 1843405) (lf 3539287)) (node (lf 3422740499) (lf 11953940565911115726914) (lf 132506789159081) (lf 3506559)) (node (lf 828750302635278472) (lf 15906480331) (lf 2007157) (lf 128653464518686)) (node (lf 127005875314855) (lf 133604958691475) (lf 3440927) (lf 126457662455886))) (node (node (lf 10134610055) (lf 101717107957911) (lf 1843297) (lf 3342691)) (node (lf 1237015) (lf 113812943986823) (lf 129758144512202) (lf 128652524994576)) (node (lf 1318945) (lf 936862535504150670) (lf 66527500640313) (lf 15033720928)) (node (lf 1400875) (lf 14295916693) (lf 3440943) (lf 128657491050586))) (node (node (lf 13624500363) (lf 136901614297241) (lf 133056612294818) (lf 3342701)) (node (lf 84023517438318590189256710) (lf 7047159881) (lf 132507057627309) (lf 126454038577176)) (node (lf 123705863954585) (lf 101553901283135817486237712) (lf 8658034801) (lf 119858981978166)) (node (lf 3288686607) (lf 14430027926) (lf 3440961) (lf 131956831289446))) (node (node (lf 113810124955787) (lf 1532063) (lf 127008761233574) (lf 3342709)) (node (lf 118209782210711) (lf 113813212455051) (lf 1085497268139327664) (lf 15436316774)) (node (lf 1859747) (lf 132506252353681) (lf 3350935) (lf 131953878499386)) (node (lf 131953275011216) (lf 1794139) (lf 3342667) (lf 131953275011216)))) (node (node (node (lf 1105927) (lf 16443187381) (lf 1679517) (lf 3473755)) (node (lf 5570453523) (lf 14228750536) (lf 1117020816129196200) (lf 86871082516496)) (node (lf 6107389983) (lf 1695823) (lf 136905641320661) (lf 12214255651)) (node (lf 1035920284480454790) (lf 133605361344659) (lf 3293473) (lf 136353267253326))) (node (node (lf 13355901063) (lf 12282290327) (lf 12987084341976450596896) (lf 3506535)) (node (lf 30238650343447) (lf 127008023109831) (lf 129207784521898) (lf 10470227992)) (node (lf 2214846481) (lf 1712209) (lf 13872528070709319761976) (lf 15704342563)) (node (lf 129205167038635) (lf 1761367) (lf 3277107) (lf 15033213024))) (node (node (lf 43432789811215) (lf 1116994424628740264) (lf 958565) (lf 3441009)) (node (lf 118207768879251) (lf 15638077641) (lf 62129454063665) (lf 136349643374616)) (node (lf 123705863938193) (lf 123709085573321) (lf 1056881) (lf 128655075131446)) (node (lf 166029477363726) (lf 53332287348809) (lf 3547567) (lf 133056611369066))) (node (node (lf 1187857) (lf 466977) (lf 66527500755017) (lf 3449251)) (node (lf 7896026202252887867526) (lf 120410416439435) (lf 1666395641519816786) (lf 16644276344)) (node (lf 1482915) (lf 1728595) (lf 3547567) (lf 14362001475)) (node (lf 63225878470707) (lf 14698561738) (lf 3490127) (lf 63225878470707)))) (node (node (node (lf 2617434119) (lf 31339772698647) (lf 6510338127) (lf 3440993)) (node (lf 14161207443) (lf 56630687948871) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 1302559) (lf 12322848423588720623686) (lf 16712114389) (lf 1335363)) (node (lf 15637749927) (lf 1089990970819895442) (lf 3260709) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 8120639543) (lf 1859683) (lf 3309929)) (node (lf 30238650327059) (lf 963883583378350214) (lf 1639371844329701452) (lf 100065759117336)) (node (lf 53328528744465) (lf 62127843434569) (lf 16712106168) (lf 16241279011)) (node (lf 1053944578930204834) (lf 12617996333166656897046) (lf 3424567) (lf 133055940280416))) (node (node (lf 5301723143) (lf 3959840811) (lf 1612345848116297798) (lf 3539313)) (node (lf 100615582834823) (lf 1663051) (lf 13577380161131920359472) (lf 12215091254)) (node (lf 1335331) (lf 123709085573265) (lf 3195139) (lf 12482797626)) (node (lf 401425) (lf 66526426882073) (lf 3293509) (lf 136355683172466))) (node (node (lf 792721505079378056) (lf 581699) (lf 13282196226605860028488) (lf 3187075)) (node (lf 84122774184073) (lf 981897982156300426) (lf 134706483716307) (lf 102265185058846)) (node (lf 98967590600866) (lf 63227757748243) (lf 3211535) (lf 15704342595)) (node (lf 11289920815357025861650) (lf 15101288605) (lf 3162451) (lf 11289920815357025861650))))) (node (node (node (node (lf 1138823) (lf 6863008549520194945170) (lf 1794205) (lf 3424599)) (node (lf 936845490254913672) (lf 696397) (lf 136904835915945) (lf 3408255)) (node (lf 720660063086346376) (lf 7315529805) (lf 134156727894194) (lf 123155906297886)) (node (lf 56628540137479) (lf 133605092925651) (lf 3277083) (lf 119860592590926))) (node (node (lf 10134560903) (lf 1396146124410372118) (lf 6376054863) (lf 3162467)) (node (lf 117108525703317) (lf 98531217785703672605851654) (lf 130307900334251) (lf 123154966773776)) (node (lf 10805829775) (lf 114912858300559) (lf 66528306077785) (lf 14630469667)) (node (lf 15637881001) (lf 7852466261) (lf 3309867) (lf 123159932829786))) (node (node (lf 900812294652502150) (lf 136901614297269) (lf 133606435250403) (lf 3539307)) (node (lf 47832447049751) (lf 7047028807) (lf 15906726061) (lf 119856968712216)) (node (lf 88521357631633) (lf 62128917192777) (lf 1999084) (lf 12214362166)) (node (lf 15906250925) (lf 118211594469526) (lf 3244349) (lf 16241279077))) (node (node (lf 87420906365063) (lf 12550815914) (lf 127558852821190) (lf 3506547)) (node (lf 118209782145171) (lf 12175328519691929477186) (lf 132506990739632) (lf 14631010394)) (node (lf 1368227) (lf 132506252353737) (lf 3285391) (lf 12483076154)) (node (lf 132503030800529) (lf 53332287234073) (lf 3162443) (lf 132503030800529)))) (node (node (node (lf 1335435) (lf 12148170901) (lf 15101173917) (lf 3178841)) (node (lf 5570224147) (lf 1679561) (lf 136904835670185) (lf 3539327)) (node (lf 828750302635262088) (lf 1712333) (lf 1675403390463279188) (lf 131951999451166)) (node (lf 127004935774343) (lf 133605361377491) (lf 3473695) (lf 128656685744206))) (node (node (lf 11208351879) (lf 12416639143) (lf 53332287299617) (lf 3359079)) (node (lf 17044108140563) (lf 127008023060679) (lf 129758144512170) (lf 131951059927056)) (node (lf 18144022437905) (lf 114363102478478) (lf 13872528070710125199448) (lf 1335397)) (node (lf 7181131819) (lf 2007253) (lf 3457327) (lf 131956025983066))) (node (node (lf 111062084075659) (lf 136901614280857) (lf 827491) (lf 3285391)) (node (lf 84023517546404981246148614) (lf 14027399367) (lf 1080994218401956012) (lf 128653061865496)) (node (lf 123705863954577) (lf 123709085573325) (lf 8658034785) (lf 123157516910646)) (node (lf 3288653839) (lf 118211594469526) (lf 3473729) (lf 133056342933606))) (node (node (lf 113810124955783) (lf 1499295) (lf 1908841) (lf 3252619)) (node (lf 118209782145159) (lf 129207314784459) (lf 1990771) (lf 15704752234)) (node (lf 19596607522) (lf 8265082710607389065360) (lf 3449251) (lf 133053390143546)) (node (lf 131953274978448) (lf 6107586635) (lf 3359055) (lf 131953274978448)))) (node (node (node (lf 1543626759) (lf 16443154581) (lf 1008926177527169180) (lf 3490139)) (node (lf 10134659219) (lf 1630279) (lf 1117024664621220008) (lf 9663963152)) (node (lf 6107389971) (lf 44535523139655) (lf 136905641320629) (lf 12215148598)) (node (lf 11879653543) (lf 1089990970954121427) (lf 3178789) (lf 119861129461846))) (node (node (lf 13356032135) (lf 828762948696850582) (lf 106390194929471083827036192) (lf 3539303)) (node (lf 47830836387863) (lf 118211393151111) (lf 1941613) (lf 86871619387416)) (node (lf 53328528793617) (lf 53331750412365) (lf 136905641238713) (lf 15704809578)) (node (lf 129204227498123) (lf 48934106587159) (lf 3309875) (lf 126458870415456))) (node (node (lf 5301739535) (lf 1116994424628740248) (lf 1892455) (lf 3457393)) (node (lf 87421443301511) (lf 14027399305) (lf 13577380161132188991568) (lf 10604478494)) (node (lf 123705863905425) (lf 132505178595529) (lf 1056865) (lf 131953610063926)) (node (lf 166029477330958) (lf 66526963769431) (lf 3178821) (lf 136355146301546))) (node (node (lf 44533509398537) (lf 401441) (lf 66528037642313) (lf 3473785)) (node (lf 7896026205551422750854) (lf 129206509461643) (lf 1666395641519816754) (lf 10603487262)) (node (lf 1417385) (lf 50033618231379) (lf 3383707) (lf 14630469699)) (node (lf 63225610002451) (lf 15101288661) (lf 3539279) (lf 63225610002451)))) (node (node (node (lf 4764917767) (lf 30239992635415) (lf 6510338079) (lf 3473761)) (node (lf 14161436819) (lf 47834057990151) (lf 1630362445917470762) (lf 9664225296)) (node (lf 2214846479) (lf 12322848423588720623630) (lf 16712114357) (lf 13825064995)) (node (lf 12416589993) (lf 1089990970954113170) (lf 3309861) (lf 128657222615126))) (node (node (lf 110511187435657) (lf 66524279136281) (lf 63229100089443) (lf 3342697)) (node (lf 47830836371475) (lf 1035941177416278150) (lf 16175177963) (lf 102264782405656)) (node (lf 6509830169) (lf 62128917192783) (lf 136905574121656) (lf 16241680498)) (node (lf 1053936882281627786) (lf 12617996333166656798742) (lf 3473719) (lf 136354475212896))) (node (node (lf 5301854223) (lf 483379) (lf 1612345848116297766) (lf 3359091)) (node (lf 118207768879239) (lf 50033081294923) (lf 132507057856721) (lf 12483526714)) (node (lf 319523) (lf 132505178595473) (lf 3219847) (lf 113262180548666)) (node (lf 925745) (lf 66526963769429) (lf 3342661) (lf 925745))) (node (node (lf 936836693155233928) (lf 614467) (lf 136905372803303) (lf 3219847)) (node (lf 101715094462613) (lf 1053955576194228362) (lf 134706483716275) (lf 10603749406)) (node (lf 1368103) (lf 102157552558725185994768402) (lf 3293455) (lf 16107044931)) (node (lf 133602945179827) (lf 1794261) (lf 3277139) (lf 133602945179827))))) (node (node (node (node (lf 1204359) (lf 8929043885775664726162) (lf 1843413) (lf 3473751)) (node (lf 1204243) (lf 827469) (lf 136905372803273) (lf 3441023)) (node (lf 828750302635278484) (lf 14027432139) (lf 134156727763122) (lf 10604027934)) (node (lf 10847144912192639614982) (lf 118211795902611) (lf 3359007) (lf 123159127523406))) (node (node (lf 11208302727) (lf 12416639155) (lf 6376054815) (lf 3260771)) (node (lf 954862087250813074) (lf 118211393167559) (lf 130307900137643) (lf 9664503824)) (node (lf 10671546511) (lf 113813078204559) (lf 66528306077753) (lf 14631067738)) (node (lf 15637749897) (lf 1745107) (lf 3359023) (lf 14630559834))) (node (node (lf 11476787339) (lf 101717107875993) (lf 128658297348258) (lf 3178861)) (node (lf 47832446984199) (lf 5973352521) (lf 16175177933) (lf 123155503644696)) (node (lf 123705863954589) (lf 62128917192721) (lf 1056863) (lf 113261912113206)) (node (lf 129754184655018) (lf 14430126230) (lf 3350935) (lf 16643981413))) (node (node (lf 113809185431687) (lf 2588730) (lf 127558852821158) (lf 3277173)) (node (lf 100615985488007) (lf 120410416455883) (lf 132506990543024) (lf 15033663584)) (node (lf 1400995) (lf 123709085524113) (lf 3293443) (lf 126456320278586)) (node (lf 97318323159184) (lf 66526963769369) (lf 3244363) (lf 97318323159184)))) (node (node (node (lf 1335443) (lf 16443154611) (lf 1843357) (lf 3359067)) (node (lf 417811) (lf 1745097) (lf 1117024664621465768) (lf 83572547584016)) (node (lf 3959676947) (lf 15906513101) (lf 1675405039932047444) (lf 133051511095326)) (node (lf 127005875298439) (lf 120410953375891) (lf 3490079) (lf 131955220676686))) (node (node (lf 13355835527) (lf 12416639127) (lf 12987084341976450662480) (lf 3424615)) (node (lf 30238247673875) (lf 118210990497927) (lf 129758144315562) (lf 133050571571216)) (node (lf 2214846489) (lf 114363102445710) (lf 13872528070710125199416) (lf 15435874339)) (node (lf 1342130966965346338) (lf 1745045) (lf 3506479) (lf 133055537627226))) (node (node (lf 1171471) (lf 136901614182553) (lf 860261) (lf 3375473)) (node (lf 87421443301523) (lf 15638012103) (lf 1974385) (lf 131951596797976)) (node (lf 88521223381137) (lf 132505178595533) (lf 1056889) (lf 12214640694)) (node (lf 2886000655) (lf 53332287348821) (lf 3506497) (lf 136354877866086))) (node (node (lf 711647915559436422) (lf 12483739806) (lf 66528037642343) (lf 3375481)) (node (lf 6715326495144419672198) (lf 129206375243915) (lf 64329148555315) (lf 16107405424)) (node (lf 1384611) (lf 8855378520966094717072) (lf 3482023) (lf 136351925076026)) (node (lf 1466419) (lf 1558297154224275530) (lf 3440975) (lf 1466419)))) (node (node (node (lf 2617368583) (lf 1499191) (lf 6510338139) (lf 3318163)) (node (lf 14161191059) (lf 47834058006599) (lf 1925227) (lf 10939924496)) (node (lf 155035032076306) (lf 44535523139599) (lf 16443662549) (lf 12482723875)) (node (lf 12416524455) (lf 981902380739747986) (lf 3195173) (lf 123159664394326))) (node (node (lf 84122371432583) (lf 1515577) (lf 15101206689) (lf 3178857)) (node (lf 30238247673863) (lf 127007486173319) (lf 62129722712141) (lf 10200834072)) (node (lf 6509830175) (lf 62127843434573) (lf 16712106216) (lf 16107044899)) (node (lf 129205167022219) (lf 48934106488855) (lf 3359031) (lf 128657893703776))) (node (node (lf 2080497671) (lf 1116994424628641944) (lf 57731273482279) (lf 3482023)) (node (lf 100615985504407) (lf 15638012041) (lf 13577380161132188991536) (lf 1277987)) (node (lf 725166411895472272) (lf 114912858284177) (lf 3162371) (lf 133053121708086)) (node (lf 166029074677774) (lf 53332287348761) (lf 3195205) (lf 133057014022256))) (node (node (lf 88520417992841) (lf 3825606689) (lf 13282160193960349040712) (lf 3506553)) (node (lf 1253401) (lf 129207314768011) (lf 1666395641519685682) (lf 10940039198)) (node (lf 1482921) (lf 63228026216531) (lf 3522823) (lf 15033172035)) (node (lf 63225878437907) (lf 15101288653) (lf 3178833) (lf 63225878437907)))) (node (node (node (lf 4765048839) (lf 1396146674501828646) (lf 6376087639) (lf 3490145)) (node (lf 945853788350218387) (lf 56630151012359) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 2080563215) (lf 12322848423588720590862) (lf 16443416757) (lf 13825761358)) (node (lf 11879653513) (lf 1744981) (lf 3326245) (lf 131955757547606))) (node (node (lf 110512261243017) (lf 8120639513) (lf 106993846205060452603936802) (lf 3391851)) (node (lf 47832446984211) (lf 1035945575462789254) (lf 132507057873101) (lf 10201096216)) (node (lf 6509830161) (lf 53331750412305) (lf 16712007864) (lf 16643981347)) (node (lf 1053944578863022218) (lf 12617996332616565440534) (lf 3506487) (lf 15435874405))) (node (node (lf 9961593097067841052678) (lf 483371) (lf 1612345848116068390) (lf 3391859)) (node (lf 118209782161559) (lf 58829979639883) (lf 132507057856689) (lf 1278019)) (node (lf 352291) (lf 132506252353741) (lf 3227907) (lf 117660227125306)) (node (lf 7583703057) (lf 53332287332377) (lf 3211591) (lf 7583703057))) (node (node (lf 936845489248256136) (lf 680003) (lf 132506789404873) (lf 3416479)) (node (lf 101715631349911) (lf 1053962173263995018) (lf 134706483585203) (lf 113260301500446)) (node (lf 3691307015) (lf 102158438002440724053245970) (lf 3162391) (lf 16241279043)) (node (lf 133603213615283) (lf 14698586269) (lf 3342675) (lf 133603213615283))))) (node (node (node (node (lf 1335431) (lf 8929061900174174208146) (lf 15101239453) (lf 3490135)) (node (lf 188435) (lf 827477) (lf 136905372803241) (lf 3473791)) (node (lf 828746454143238280) (lf 1679563) (lf 133605831098546) (lf 126454441230366)) (node (lf 100616656707719) (lf 133605361361107) (lf 3408159) (lf 13825253454))) (node (node (lf 13355786375) (lf 101717107957927) (lf 6375989279) (lf 3309923)) (node (lf 954862087519248530) (lf 127007486189767) (lf 129207851638955) (lf 126453501706256)) (node (lf 87971601760398) (lf 114363102478534) (lf 66528305946681) (lf 15033172003)) (node (lf 8560118009301034123400) (lf 16443416787) (lf 3408175) (lf 126458467762266))) (node (node (lf 13624270987) (lf 136901614297257) (lf 133056343859362) (lf 3244397)) (node (lf 84022336846697872777953286) (lf 7047094345) (lf 16175177901) (lf 10201374744)) (node (lf 88521357598865) (lf 101553310987325458780586000) (lf 25636634718) (lf 117659958689846)) (node (lf 3288686631) (lf 118211594469526) (lf 3375425) (lf 128658296356966))) (node (node (lf 113810124972175) (lf 1532087) (lf 127558852591782) (lf 3309941)) (node (lf 118208171532423) (lf 129206509478091) (lf 132506722107568) (lf 1278053)) (node (lf 1466531) (lf 132505178546321) (lf 3326211) (lf 128655343566906)) (node (lf 131953275011240) (lf 103972048106303450790821912) (lf 3293515) (lf 131953275011240)))) (node (node (node (lf 89070240874630) (lf 12416622741) (lf 1745053) (lf 3391835)) (node (lf 679955) (lf 1745101) (lf 1080992019110232232) (lf 10470162448)) (node (lf 6107160595) (lf 1941709) (lf 16712114419) (lf 136350046027806)) (node (lf 819747502366670982) (lf 133605092909203) (lf 3522847) (lf 133054732320846))) (node (node (lf 11208417415) (lf 12282388631) (lf 12987084341976450662432) (lf 3457383)) (node (lf 17044108140551) (lf 127007083520135) (lf 1062978719843958954) (lf 136349106503696)) (node (lf 53328528793625) (lf 113813011087502) (lf 13872528070710125068344) (lf 15436374118)) (node (lf 102815948431499) (lf 16443416725) (lf 3522863) (lf 136354072559706))) (node (node (lf 2080514063) (lf 833265998702641304) (lf 893029) (lf 3408241)) (node (lf 100615582834835) (lf 13490512009) (lf 62129722695729) (lf 133051108442136)) (node (lf 123705863938201) (lf 114912858316945) (lf 8657969249) (lf 126456051843126)) (node (lf 166029477363750) (lf 66526426882133) (lf 3522881) (lf 131957099724906))) (node (node (lf 927820697673220230) (lf 466993) (lf 62129454243913) (lf 3424633)) (node (lf 7895918115861830975622) (lf 129207314800843) (lf 64329148424243) (lf 16241623154)) (node (lf 1417379) (lf 8855446076609772716176) (lf 3514795) (lf 13825065027)) (node (lf 32439284424723) (lf 14698569931) (lf 3457359) (lf 32439284424723)))) (node (node (node (lf 4764852231) (lf 31339772796967) (lf 6510338135) (lf 3375457)) (node (lf 12013723795) (lf 56630687899719) (lf 59930564976683) (lf 100065222246416)) (node (lf 10738704532) (lf 44535523106831) (lf 16443662517) (lf 12483584058)) (node (lf 11342766217) (lf 1089988771796639890) (lf 3227941) (lf 14362124374))) (node (node (lf 110511187370119) (lf 3825655833) (lf 15101198496) (lf 3211625)) (node (lf 47832447000599) (lf 127008023044231) (lf 1639370194860933196) (lf 10939990040)) (node (lf 2214797329) (lf 53331750412361) (lf 136905574121656) (lf 16107462768)) (node (lf 837764100167843978) (lf 12617996333166656897094) (lf 3408183) (lf 131956428636256))) (node (node (lf 43432789794823) (lf 1531963) (lf 57731273252903) (lf 3506545)) (node (lf 118208171548823) (lf 1044949476249747592) (lf 13577380161132188794928) (lf 1335452)) (node (lf 1008894837821505680) (lf 132506252353743) (lf 3187075) (lf 136351656640566)) (node (lf 1450033) (lf 66526426882121) (lf 3227973) (lf 136355548954736))) (node (node (lf 97317584773263) (lf 1441222253261226016) (lf 13282196222757368004680) (lf 3539321)) (node (lf 48932092911641) (lf 1053962173398221003) (lf 1666395090623021106) (lf 100066161770526)) (node (lf 1482925) (lf 50033618214931) (lf 3162383) (lf 15435874371)) (node (lf 11289668611578869858322) (lf 1843419) (lf 3244369) (lf 11289668611578869858322)))) (node (node (node (lf 79187223900077411688054791) (lf 1396146674501828630) (lf 6376087631) (lf 3514795)) (node (lf 86321931657363) (lf 56630687883271) (lf 1630361895557480490) (lf 117657408552976)) (node (lf 10551960966121102950414) (lf 12322848423038629232654) (lf 1117027414004367540) (lf 14362001443)) (node (lf 15637815465) (lf 5973385299) (lf 3162407) (lf 133055269191766))) (node (node (lf 756688309946753158) (lf 1405189058262908952) (lf 106994141352965631956762658) (lf 3441003)) (node (lf 30238650327047) (lf 1646665) (lf 132507057873069) (lf 113259898847256)) (node (lf 10625756950164884619280) (lf 62127843434513) (lf 136905574121656) (lf 16644333688)) (node (lf 11879686315) (lf 118211661586583) (lf 3522871) (lf 15704342629))) (node (node (lf 87420906365067) (lf 3959840811) (lf 1612345298024710182) (lf 3424627)) (node (lf 100615985488019) (lf 12175256455500821782594) (lf 132506789224625) (lf 13825704014)) (node (lf 417827) (lf 123709085556881) (lf 3252619) (lf 119859250413626)) (node (lf 7583703057) (lf 66526426865689) (lf 3293511) (lf 7583703057))) (node (node (lf 936845490254913678) (lf 811075) (lf 132506789404841) (lf 3359103)) (node (lf 101715631349897) (lf 1679437) (lf 133605898215603) (lf 117658348077086)) (node (lf 6912663591) (lf 102158438020455122562727954) (lf 3211543) (lf 16643981379)) (node (lf 133602945163411) (lf 1794253) (lf 3359063) (lf 133602945163411))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a8a3edc38b0781 0x113c25b47dd83ba 0xcec20c83188fbf 0x9e413f84588fc3) (w 0x56c0b0845a8fc7 0x1f9e198832a8fcb 0x1fa619782cb0655 0x18aa3f5c04f03a1)) (q (w 0x1a042c247ed8d02 0x1c1c08887648b0b 0x19c42d447ef8f4e 0x1eea3f9c62d0fe3) (w 0x1b223fac7b308da 0xf9436647f787ca 0x1db23fcc7d70f6e 0x1fee3d7870f0222))) (q (q (w 0xcaa3fec04500d9 0x15c42e747ff869e 0x1622400c2770b9f 0x1eca401c62d0ce2) (w 0x17323fbc7cd0fee 0x20162c682770ade 0x1724403c6710cdd 0x202e13b852d1013)) (q (w 0x118a406c1df04ed 0x1a042d2480f8886 0x19bc33886188b4b 0x161430b466f8866) (w 0x19fc2a34811823e 0x1a0433645738ae6 0x205634086169027 0x185c40bc6810cfd)))) (q (q (q (w 0x206e21988198a8e 0x1a4240ec7ed0cd9 0x166a40fc70b068a 0xa240b585d90c2a) (w 0x208e2b6862e9043 0x444385482588be 0x19b2413c7ab0ed2 0x20a62a38817902e)) (q (w 0xcb2409c8130b69 0x1a04326482b8052 0xd3c1aa8290905b 0x166e2cd816a905f) (w 0x163a418c2e90521 0x6a425548338ae2 0x20de3358646906b 0x20e60b584b70b2e))) (q (q (w 0xa2425b88370bad 0x157c2e18264896f 0x73a132c16b0b2e 0x76c13b455f82fe) (w 0x20de34485468b87 0x163c2a385710d15 0x16ac32a858a8b1f 0x20f6149832c9077)) (q (w 0x1e8c41fc1110e05 0xd1409c84329083 0x211606d83c89087 0x211e20a84170f25) (w 0x211c3ca841d0f45 0x105420d8700908f 0x1e8c21087029093 0x6ac0e8484b9092))))) (q (q (q (q (w 0x1a8a427c6f9109b 0x1362428c1350262 0x9dc21988538a52 0x21562e386170c9a) (w 0x215e0b38201001d 0x87242cc3590659 0xb2c1e4485b8472 0x18ae416862a90bb)) (q (w 0xb2c15d834d0521 0x4bc058811e90bf 0x218e104820290c3 0x1382432c1c10a85) (w 0x19ac2eb48678976 0x21a628785048baf 0x3a435c357086d 0x35c081486d8e42))) (q (q (w 0x21c630f861c90df 0x19542f748738b9a 0x21d61b184368bdf 0x1b1243bc5530e05) (w 0x187c2f848798aa6 0x1b9243dc5ad0be3 0x15ac2dc487d8aa6 0x21fe20e87008ad7)) (q (w 0x1d82306c6810c19 0x154c3d148818aa6 0x1c96392800e9107 0x3a394c729001d) (w 0xd4414847178e2e 0x221e2048405110b 0xac41934889886e 0xfd61fa88849117)))) (q (q (q (w 0xa42342c6850a8d 0x1e4a446c409080a 0x1e0a447c41f0846 0x16aa448c72500d2) (w 0x172c0e988938ada 0x1ca40348784912b 0x1e04034800e912f 0x226644b84170e42)) (q (w 0x226e20c84230f29 0x8d411048999132 0xd2e1a58290913b 0x227e37e84250f01) (w 0x227c21384230dfd 0x16d634085b4913f 0x171a409c8130441 0x228e11088a18b6a))) (q (q (w 0x884452c56f0b79 0x19c430148a78b1a 0x17fa454c5890c07 0x22ae33685ff8d02) (w 0x1962456c56b0b11 0x88a457c4d90ae2 0x74a452c58d114a 0x1c4c00748b18b52)) (q (w 0x16ac32a86868e27 0x22ce0e985ab8a8e 0x1e822b8c5710b5d 0xa4245ac7470472) (w 0xf4c3ab48b787fe 0x185a45cc74b0e8e 0x15bc2c648bb8bfe 0x1d2c11c87ba8b1b)))))) (q (q (q (q (q (w 0x170433d8594917b 0x187421845c182d6 0x158c2d8456f8ade 0x5e22b1c59903f2) (w 0x174c14445b18e42 0x5ac2b4859c8e43 0x167628785388ad3 0x22fe21284170e05)) (q (w 0x23060e985a50c2d 0x230e3b084170eb9 0x12aa462c50f0a05 0x1a042f548c78886) (w 0x183a465c6171193 0x2336300860f8cfa 0x2232467c54d0e1d 0x234e29e88d1890a))) (q (q (w 0x14d246ac54d0f41 0x17bc2c548d78a1e 0x15242a787ba91b3 0x237626284e491b7) (w 0x237e2a9854d0f75 0x1b22dcc7f10b71 0x1fc61968327008e 0x1bfa470c3070095)) (q (w 0x10843c9487f90fe 0x1e9a43fc87f084a 0x1172471c7cb06ea 0x201408f48e588da) (w 0x8fe2e0823e900b 0x1bfa2e0c71d001d 0x1c7645f87950836 0x47a45fc43b0e11)))) (q (q (q (w 0x139a41dc1d31076 0xe141e248e790be 0x6460b1819091d3 0x23ae0c9819909cd) (w 0x139427182d10921 0x1a2630f868891db 0x1f5a2c7c58f023d 0x236e46d87b70a96)) (q (w 0xdba477c56d0ca5 0xcb21b7c28d051e 0x5d412948f1856a 0x76413b425384aa) (w 0x76444a827684ab 0x19c432f48f38a8a 0x23de022807891eb 0x23b232dc6810cb5))) (q (q (w 0x5dc12846818346 0x66c0f248f982e6 0x5fc47986a091f7 0x106420a878300ce) (w 0x5fc3d348fd809a 0x5fc47948ff8e92 0x197433e85b69203 0x2416198832c9207)) (q (w 0x1e8a483c5b903a9 0x1552484c785083e 0x42c9890b8cf2 0x1564000490d82d6) (w 0x19c34c45598ab6 0x19722adc75b0df2 0x6ac0ea490f8cfa 0x244e11c87d29223))))) (q (q (q (q (w 0x15562ab85550001 0xcb22abc2cb0579 0x155c19549158062 0x19f42d34557865e) (w 0x8dc11c86d08b4f 0x24660d5876c922f 0x246e3dc84190f1d 0x24763a584190e89)) (q (w 0x247e3dd84190f21 0x242420a84190f05 0x24861a982909213 0x117a491c2370d81) (w 0x5a4223492582fe 0x15b62b685ba888f 0x12c2493c2ef065d 0x1e02494c045008e))) (q (q (w 0x9da495c785082e 0x100c36f492d8472 0x24c625d84aa925f 0x24ce29685090a85) (w 0x24d62a1850909e5 0x13da2f5c82d0bd5 0xfec45b482d83e2 0x226e44d892a916f)) (q (w 0x1972495c8a1043d 0x2e448645a78b4e 0x190632a86408cbb 0x12722b6c56d0c5d) (w 0x19f431e462f8356 0x127c33ec5b70c7b 0x24e61a9832c926f 0x126432f86710c7d)))) (q (q (q (w 0x11f4270465f89e2 0x24f60be890c9277 0x224249fc4030dc1 0xc440358897082a) (w 0x10543b048919212 0x10543d349418ebe 0x10543d449438f66 0x10643c449458f6a)) (q (w 0x8e448f49478f66 0x174c33c85f8923f 0x178e33c85e28bf3 0xfc21f9c3f307e9) (w 0x151440643f585de 0x76c0ec86aa901b 0x252e23585349293 0xf224a6c2a70659))) (q (q (w 0xe94148494f854a 0x254e1c583f092a3 0x1172316c6710c59 0xcba338c1cf0fe6) (w 0xa9414847f38562 0x255e409852c92ab 0x12424acc2a5064d 0x124627084e5033e)) (q (w 0x73a4adc2b30795 0x25424aec2210b72 0x48c195495f90ba 0x258e152888c92c3) (w 0x7a24b2c3d90a5d 0xf120f4c1eb02e6 0xa9418581eb92a2 0x25a615288b692cf))))))) (q (q (q (q (q (q (w 0x8824b5c19b049d 0x14d24b6c45d0ada 0x11ac29e496f8a12 0x93a4b9c23512e3) (w 0x68c24749758412 0xf024bbc5350a72 0x18ac22e4979874a 0x14d2315c54509b2)) (q (w 0x190424e497b8a32 0xd2e1a8834a92fb 0x3a2d7c8af0b5d 0x107c37146b78d6e) (w 0x242c2e948af8dbe 0x24322e9c2890002 0x87c0be890b83de 0x5b4007497f8442))) (q (q (w 0x26061b1829082db 0x10da4c1c4390a05 0x10743c049858616 0x1ed2447c88f0f06) (w 0x49a4c3c78b0832 0x187c32b498980d2 0x262e1c583c48caf 0xe1c4c6c3ab0a01)) (q (w 0x26461778326931f 0x14e2245c48b0a69 0x1a5a4c9c5350346 0x158c0b54995809e) (w 0x265e18383f08ac7 0x205e2a388170a5d 0x1a0a40cc819085d 0x26662a383ed0c1e)))) (q (q (q (w 0x119a4cdc2db0ba5 0x47a4cec2d10596 0x13da456c21f115a 0x10a4cfc49f04be) (w 0x6844d0c027059e 0x269623d84e69347 0x22ee1dd88bb0865 0xd1c14485d70bed)) (q (w 0xddc1b985d2868f 0x175e23584e68ba7 0x8f413b853103ae 0x26061ae89808bef) (w 0x11b41f2866f0a61 0x269e15883ca8cdf 0x184c278861f0cc5 0x159c2e285e89353))) (q (q (w 0x12a2170c00105c2 0x26ae17385e98982 0x134a30ec6570c39 0xcdc21946578676) (w 0x26be1f2842e935b 0x181a4d8c1930321 0xeec344c5470d12 0x1a0e34185469367)) (q (w 0x14d22edc5db0511 0x1a1c2a349b589b6 0x194e32986550d0f 0x195633f88150859) (w 0x26ca303c61f0c0d 0x17442df467f8186 0x151c10f868b0b7f 0x26ce05b823b102b))))) (q (q (q (q (w 0x26de1e080310789 0x14ea4dcc13b1031 0xb419349bb8492 0xaec1e049bd8656) (w 0x26f415e49bf936e 0xcec26b49c1864e 0x271626082909387 0xee24e3c46d08b1)) (q (w 0x14f230cc6190c06 0x27262418465032a 0x272e241818908c9 0x273628981fb0a05) (w 0x118c23280330571 0x274623d8534939f 0x150a4e9c02b0659 0xa4c1e349d58a1e))) (q (q (w 0x276617389c093af 0x276e28981fb0a09 0x11622ecc5d90511 0x19542a349dd88f2) (w 0xc6c46584308cab 0x17e414449df80a2 0x184e30f86128bf3 0x87a30fc46b08b1)) (q (w 0x12417c49e18186 0xc624f1c4ab0952 0xa643f049e58532 0x27a615883c093cf) (w 0x9da4f5c47b09c1 0x5a422249ed846e 0x81e0b38206888b 0x11220c7c163031d)))) (q (q (q (w 0x59c102444982d2 0x6de0b281b6840b 0x6ea0dcc1650371 0x59c10141bb82ca) (w 0x6f60b281bc8407 0x212a431c16710c5 0x113423a48919122 0x142e228850a88eb)) (q (w 0xb7a171c27b05c5 0x5740d642df84f6 0x11de2268476835b 0x143223cc44d08f1) (w 0x57c0fc450d88a2 0x7de0af81f683f3 0xdfa25cc44f0971 0x9f41bd437f84fa))) (q (q (w 0xdf613e837c86f7 0xa8a0c2c15b0309 0x9e415042a384f2 0x10fe0b0843e8543) (w 0x110221ec1610879 0x106c430444182c2 0x1c7644c871c90c3 0x210a44cc0d111d1)) (q (w 0x9ec17048438a9e 0x212647e884885c3 0x22ea47ec15d1219 0x9ec4cd48bb882e) (w 0x174e13e85d29337 0x2152337c54b0cdd 0x159400048558a9a 0x159e2b380008acb)))))) (q (q (q (q (q (w 0x22aec55d0001 0x15d400f40018ac2 0x15862c9816a803f 0x5aa2bac59502d5) (w 0x16640b545938b2e 0xa262ea828882d7 0x7a2a3c68b0a8d 0x19e4311401f8ba2)) (q (w 0x15de33c85768b2b 0x167a2bec6790af9 0x19e42d045978cf2 0x15d633d85748b33) (w 0x1572144c67b0511 0x19ac2c9455d8cd6 0x167e32586248b27 0x5aa000c64b0001))) (q (q (w 0x18542bd416b8c96 0x164630a85908af7 0x179a2d0c6150bbd 0x18542b245d18c2a) (w 0x175630a85d88acb 0x3a2b3c5c50acd 0x5c4007416382c6 0x5a60b4800e82e3)) (q (w 0x3a0acc159001d 0x59c007416582ca 0x5be0b7800e82cf 0x3a2e2c719001d) (w 0x1bd400745d98e56 0x179e397800e8bbf 0x3a30ac73b001d 0x1b5c00746238e6e)))) (q (q (q (w 0x192e39f800e8c4b 0x3a335c733001d 0x1c0bc400f8d2a 0x2e0058178800f) (w 0x10fa006c00d02f1 0x9fc21e417984fe 0x10fe13f8440887b 0x10f20bcc44b02f1)) (q (w 0x112c21f443d8896 0x1106212867e887f 0x19e61eb83cf0ba9 0x80a33dc293064d) (w 0xb744f2467f831a 0x1a5611488628d17 0x59a36bc0250321 0xcaa37ac00b000e))) (q (q (w 0x26c2814719860e 0x11c4410472b872a 0x1cbe2b985c688e3 0xee22d9c5650b65) (w 0x1242399c52f1156 0xe944c64737898a 0x140c1d385068e77 0xc9c02382fc8e7f)) (q (w 0xe0c4f4498d865a 0x27be2b3862893cb 0x9da4f8c0450375 0x202429849f38e5e) (w 0x75c235880984ee 0x17f24fac4e509c2 0xdc428245fd8ace 0x27e60bd846693ef))))) (q (q (q (q (w 0x17b24c1c1ed1305 0x2dc39945ed91ea 0xfb430986308e67 0x27ee16e829908b2) (w 0xcb24fec5ef063d 0x27fe0238003057a 0x13d2500c9c105fa 0x2dc1dc4a0383da)) (q (w 0x281e0158162940b 0x266a399c23b0e65 0x14242784a09852a 0x175431c4a0b8872) (w 0x283e2b3863a941b 0x11d2508c4bb13c5 0xa8a23ac5750c6e 0xfb231bc5670bc2))) (q (q (w 0xb41e549a99352 0x285623584e09427 0x126232ac33b0ca9 0x17e41be4a178972) (w 0x17e616e83ec86fb 0xf1250cc2dd1331 0x10441484a1b81ae 0x13da50fc40f143b)) (q (w 0x15a43244a218872 0x28961b883c09447 0xf241e080990731 0x118a514c2ab144f) (w 0x28a2515c2ab08fa 0xaac2314a29851a 0x28be27c8542945b 0x1382518c2ab0791)))) (q (q (q (w 0x138a519c2cd0596 0xf2251ac4e505a2 0x13141484a3781ae 0x28ee06b81269473) (w 0x140251ec4430951 0x14aa51fc5150706 0xaac2334a418a16 0x291628b85029487)) (q (w 0x4c2b34a4783f6 0x10e42314a49863a 0x13c4048837a9497 0xbac254437b89e6) (w 0x16842cd4a4d897a 0x29462b4863a949f 0xf02529c4bb0a85 0xaac45b4a558556))) (q (q (w 0x296616c83f094af 0xc6a52dc039034d 0x18c0934a5d85b2 0x1192530c0d314bf) (w 0x10ba531c469059a 0xc1c4f146198c32 0x299e2218a3d14cb 0xf22534c2b70791)) (q (w 0x28cc1e04a6b855a 0x29be0f6821e94db 0x140a536c4bb14d9 0x278a538c51703fa) (w 0x29ce5368a2f945e 0x27253ac5c704ed 0x241ca4a77813e 0xa641db4a7985f2)))))))) (q (q (q (q (q (q (q (w 0xa341658a2694f7 0x29fe1b884f494fb 0x4240858093014d 0x2a0e2b486689503) (w 0x2a1620083fd0521 0xf22543c0e714d1 0x15bc41b4a8981ce 0x63a546c33b1517)) (q (w 0x2a3e23284630066 0x2a3a548c2350a71 0x11944e4853d0456 0xde405d83bc9527) (w 0x2a5e2428290952b 0x28b254cc48108c5 0x12f42704a2d8902 0x2a7623d8a929537))) (q (q (w 0x2a7e28d82430a6d 0x13c22f4c2eb0bd1 0x1172550c68511ea 0x91c29e4aa388d6) (w 0x2a9e0cd853c954b 0x2aa625d848709c6 0x12a2555c0390211 0x2ab625d8a6594ca)) (q (w 0x12ba557c1bf03c9 0x260443344af85b2 0x29ee1ba8a7a9563 0x29ea54dc9811535) (w 0x272454746898d12 0x2ace1c8850694f7 0x13a255ac4c30a85 0xc2c1484ab783c2)))) (q (q (q (w 0x2aee26385429573 0x1592395c72b0a01 0x16542b04abd810e 0x128c1314abf887e) (w 0x19ee16c867a9583 0xa42561c2b108c5 0xa041514ac585ce 0x21c2b382e10bc2)) (q (w 0xee41db83ed0036 0xb860e081b68503 0x20ae159882b0791 0xa44563c51912ed) (w 0x2b1e1468ac69593 0xa42565c5190a85 0x14641484acd874e 0x2b4628d8542959f))) (q (q (w 0x29ea502c3d51409 0x22da53dc53d0492 0x150429a4ad38902 0xc4013810695ab) (w 0x6c1514ad7857a 0xa0256cc3b9076e 0xa94513428186ea 0x1141954adb851a)) (q (w 0x2b7e18382fc95bb 0xac4445832d008e 0x2b8e146841295c3 0xa82572c3411041) (w 0x87a573c01d149e 0x30c08f4ae989de 0x293e52782a295d7 0x119a576c2d90655))))) (q (q (q (q (w 0xbcc1954aef88d6 0xe3c07183c495e3 0x2bd6288850095e7 0x1ffa57bc39107e1) (w 0xb9c19347ff85ce 0x24861a6892095f3 0xf124acc35312b1 0xa2c4ec4afb871e)) (q (w 0x2006400862093b3 0x263257ec19b09cd 0x12ec51a4aff854a 0x2c0e18389509603) (w 0x185c2ff860d0501 0x7b427b4281885e 0x2c162ea86668c1b 0x2b0a583c61d0865))) (q (q (w 0xa4c4824b0988f6 0x63415a84669617 0xf2404c89e8961b 0x93429e4b0f8562) (w 0x2a62589c4831623 0xcc440d4a99854e 0x2c5e1868290962b 0x2c6624182470a6d)) (q (w 0x9da58dc28f0995 0x171c219853109a2 0x1a142b98871100e 0x187426c4b1d906e) (w 0x2c861ba83b8963f 0xf02591c375076d 0xef2592c2a5071e 0xf02466c3ed119a)))) (q (q (q (w 0x2ca61c58b27854a 0x14e2414c8290a61 0xeac1484b2b8a36 0x1382596c30b0a86) (w 0x2cc62428b2f95aa 0x22da599c5170a85 0x8442a14b3586a6 0xbc04c8162966f)) (q (w 0x2cee15983c89673 0x2cf62b085990359 0xfc259fc29b1219 0x2d061c683cb064a) (w 0x1ae25a1c23d0ead 0x1d5c45c83e501ae 0x110c2584b458852 0x2d2616e8748968f))) (q (q (w 0x15925a5c10d0acd 0x101c1484b4d821e 0x69429e4b4f8816 0x1c4a4d1c9a11346) (w 0x1b625a8c00d0016 0x1c5a8440b8816 0x1d04088874896a3 0x2d5618282fc96a7)) (q (w 0x2682520cb051481 0x268603d807f033a 0x20260ed846d1011 0x2076298881d08b9) (w 0x2c160fe85130a05 0xffc5abc2a70521 0xc6418084d296b3 0x193431885f1066a)))))) (q (q (q (q (q (w 0xe041f84b5b8fda 0x1941964b5d8522 0x100c3694b5f8566 0x14ea5b1c84b16c3) (w 0x8341024b658a12 0xb7c2c985e496cf 0x13c4481822096d3 0x14d429e8509046a)) (q (w 0xf0459c83c89207 0x15b62b6845e96d7 0x15c40e84b6d8442 0x16be2d781d296df) (w 0x106c5b8c4030dc9 0x1b9220dc84b16c6 0x9da425c909150a 0x39c39448a39146))) (q (q (w 0x2dce04b816696c7 0x2dd61f883a51571 0x14045bbc20d0405 0x2d541964b798a0e) (w 0x2dee1c5850696ab 0xe2c280820d0a0d 0x2df4101850696fb 0x8dc4514b7d8716)) (q (w 0x39c07087249147 0x11a40cc818e96ff 0x24f40e94b8188c6 0xac41e4493d8ae2) (w 0x2e1642389091707 0x127c32185bf12fd 0xb6417987a90356 0x1b0c1978439046e)))) (q (q (q (w 0x35c5bf81251702 0x1d7c5c280a901ce 0xac413582690e92 0x1e9442389090836) (w 0x1a825c2c7730e46 0x76c0ec87ab06b6 0x88405483c8970f 0x8dc13b85c70b6a)) (q (w 0x2e1c51b86c30276 0x4941e44b89865a 0x1d240bf85451712 0x27bc21f4b8984d6) (w 0x4c04481f113df 0x88410e845f0356 0x16d43f681cf03a6 0x151413b85c70b4a))) (q (q (w 0x1fc35047ed82fe 0x1fb40eb81d9170e 0xa4c3b987231092 0x25444881269093) (w 0x1b0c06b8a1b020a 0x9ac3a48235046e 0x28ea5c3c41b108e 0x4ec35086c300ce)) (q (w 0x2e1c4244a3b827a 0x1d243af8b891476 0x242420d826b04d2 0x2e144a187a3108e) (w 0x28ee09d86c29093 0x4125c2c1ab039d 0x8dc3628b87813e 0x29da5c5c74b046a))))) (q (q (q (q (w 0x4dc3dc86c5071e 0x87447981ed03e2 0x16a42b586e51716 0x1d84135874b03a6) (w 0x13442380e104d2 0x242403386a303b2 0x23ce42484150836 0x23cc0bf8b0f0f65)) (q (w 0x1054135874b1212 0x49c423841b1092 0x23ce20d884701c2 0x224453bc1270835) (w 0x4dc4064b8b91e6 0x217c1a787b70d46 0x203614882e90656 0x2e363db8ac70fe9))) (q (q (w 0x8dc0ec81370fd9 0x1a8c1ad89a0971f 0x11744068b8d171e 0x16ec2da88230b8e) (w 0xa944a1817f0442 0x1dd448482930562 0x224413487610e4e 0x23cc07387290152)) (q (w 0x2e2c06b86c5046e 0x106c135874b108e 0x1a8a406c849082a 0x7643db8b8d86b6) (w 0x4dc5c64b8f83b6 0x173c26c82770f6e 0x127c321863d0c9e 0x2e04233843908d6)))) (q (q (q (w 0x25740bd817f0f66 0xbcc3da81ab171e 0xcb4197833105b2 0x1ca43628237101a) (w 0x2e2c05480e701ae 0x1d2c3b088f31122 0x212420a826b04d2 0x106c2a28909108e)) (q (w 0x20b2327cb710c87 0x12c448d83710872 0x203644d895307e2 0x203640681ab130d) (w 0x12a2424c2ab1701 0x190a170c4b105c2 0x22463278419125e 0x23ce36080e10d6d))) (q (q (w 0x179c4c3c2b108d1 0x5a400781631202 0x19c034804d0e3a 0x106a480c41b00d6) (w 0xa940204b8b824a 0x240411a83c90212 0x19c007864f027a 0x1a4035871d02da)) (q (w 0x1ac03487130836 0x9ac5c5841b1122 0x224403580690d6e 0xb3c081471d8836) (w 0x2d065a0893e971b 0x193c20b86430e3a 0x190a38ecb8b1122 0x224432784171682))))))) (q (q (q (q (q (q (w 0x8dc4804b419716 0x1ac034826b0e26 0x2d0400781390836 0x1a4033806b0e3a) (w 0x1c76327841b1122 0x105c491489194ee 0x5fc4ae49018c9e 0x26741a987991292)) (q (w 0x1e6c0d58a8506aa 0xcb419788c305de 0xc448086e104d2 0x190c20d80d3005e) (w 0x105c44d80a90e3a 0xb2c5ba48c38c9e 0xbc4480c32f0656 0x39446187469247))) (q (q (w 0x106c44d892310da 0x1c7432784170c86 0x10ec49b40e59122 0x8dc0d586150442) (w 0x5a4134871716fa 0x179c335871302fe 0xcbc23482d905de 0x226e491816302d2)) (q (w 0x226c1528a850c49 0x105c06b88f30152 0x226e073892301d2 0xa42461c56b0445) (w 0x226c49749378556 0x190c20d889101ca 0x39638e864f0832 0x24fa448c17b1339)))) (q (q (q (w 0x1c74072812701c2 0x193c20b86430836 0x190e1588b8081cb 0x104a327c1811219) (w 0x1a6238ec543061e 0xa4c3f6489b83ba 0xcac4b3832e92bb 0x1adc53bc2f112cf)) (q (w 0x1b0c1e2838d1676 0xa441528a369683 0xf141c0896705ca 0x16662cc85609717) (w 0x1c4a5c8c1db1145 0x2cec4b3838d05e2 0x1d24090826b078a 0x9ac072874b082a))) (q (q (w 0x243c27a4b938836 0x2e5e2b881ce972b 0x2e6635184150d41 0x2e6e36284150d85) (w 0x106c5cec12101c9 0xf141c68716973f 0xe341e24ba19676 0xf141c586149747)) (q (w 0x8740f88ba31676 0x8dc13b85c70b6a 0x8725d0cba10252 0x29dc5d04ba583e2) (w 0x9a41f48b8b1682 0x1d7c4ae8b8894ef 0x57413487a30ee6 0x9dc2e385a5039e))))) (q (q (q (q (w 0x106c07281290a8a 0x1ec4486495d82fe 0x5744ae84150eea 0x2d42e385a5039e) (w 0x8dc5c88277015a 0x5fc07281290a8a 0x105437240b583b6 0x1ebc4b8862a9683)) (q (w 0xd1411a82390526 0x2d043d1895d1712 0x2e6c0a081471732 0x5fc0ed8a77016a) (w 0x2e7c5c980e50a8a 0x58c53140b58836 0xbc422482910bce 0xe041c682ef05ca))) (q (q (w 0x2cec1e289670716 0x2d420d80e50242 0x18ae0ed89ec871b 0x25763a584150e91) (w 0x250c1588b9f0791 0x1eaa05ac0b5071a 0x19c21c6c7b7082a 0x13840d581d708d6)) (q (w 0xb9c184894509ca 0xe94148885f0656 0xf141e48293054a 0x25045c1894302fe) (w 0x9ac4ae82691676 0x2d605a838d0836 0x24321c6c2e90655 0x2d2338c27f0896)))) (q (q (q (w 0xa4205ac41b173a 0xf141c08941929e 0x250c17289669287 0x2dd205ac0b5173e) (w 0x22dc484494390ba 0x257616683c8928b 0x247e11a853d123d 0xa4c15589470fda)) (q (w 0x257427381d70792 0x9ac48e8129128a 0x1dbc48480e51286 0x9a420c875b0e36) (w 0x8723f6c0b50836 0x1e324a2c5c70b6a 0x1fb605a84190fda 0x196c0e781a91019))) (q (q (w 0x9ac48e89090b4a 0x247c48e480d8836 0x251a48fc41b04d6 0x5ec0bf843908ca) (w 0x196c406896789ee 0x75c48f82770b8e 0x7c4425895d09ce 0x250c3f687b70ec2)) (q (w 0x254c1f8891b06e2 0x9a448481290a8a 0x2d4135891d01ca 0x259c10e47ed8836) (w 0x9dc2e385b50cb6 0x3940948545123e 0x2474134876103e2 0xf12406c41b04d6)))))) (q (q (q (q (q (w 0x1b7a48fc90907de 0x259e35f89438282 0x1fb605a891f0fd9 0x247e094862b12cd) (w 0x106407289430835 0x251c53188b69287 0x8dc10e817b02fe 0x13dc21c89430d7e)) (q (w 0x247c2e385b50cb6 0x151420c875b03e2 0xdc4135891d04d2 0x3941e2838b1236) (w 0x2d420d87ed1212 0x20344ae884a8a8b 0x246c3f681db0a8a 0x24241e283710716))) (q (q (w 0x2d620d8b9d016a 0x2d407281230835 0xac0168468816b 0xc9619282e081cb) (w 0x106e145885d15fd 0xfc42a2c3a5072d 0xc00480f08cb7 0x20360bf87b28fdb)) (q (w 0x211a425c2a91271 0x2dc2484c0b5127e 0x2d44238909082e 0x211e23d8464816b) (w 0xd2a2ebc3310bad 0x10da484c437080e 0x223405a491b8696 0x223c44480b4923b)))) (q (q (q (w 0x223c0a286e2911f 0x223e20e887f016a 0x1b8a48fc2a71119 0xb3415e4939881a) (w 0x251e21d84f29287 0x1bd24b3c48509c1 0x14e44c98209156a 0x143c28185010136)) (q (w 0x12ac18484b093db 0x14c02d869094ef 0x1bf4027869c95ff 0xcfc26c4b4195fe) (w 0x2e2e02d858e9713 0xee2406c80d0e95 0x12fc2554b938186 0x4a404188509733))) (q (q (w 0x2e760ed84d49737 0x14ea32bc54f0cad 0x1c30a4b9f85a2 0x1c38b4ba18016) (w 0xe625d3c00d0016 0x2c2ef4ba9874a 0x147a5d5c00d000e 0x2ebe2a18bad8756)) (q (w 0x654104822704a1 0x94653182b8844f 0x11925d8c44308d1 0xe941ca4bb38886) (w 0x2ede26184aa976b 0x2ee619e83450f19 0x2eee37883e50d61 0x2ef63d783e50d85))))) (q (q (q (q (w 0x45600085830229 0x160e09c83450cdd 0x138a337c8c90635 0xb7418c4bbf8976) (w 0x2f0e10781169783 0xbee1f8899705f5 0xfb414989fd0c21 0x265e14c87448c23)) (q (w 0x174a4fec43b0e9d 0xc3c2654bc585b6 0x2f1e05081168997 0x3b2265c4cb0a85) (w 0x1c225e4c3c5136e 0xc6c0d482dd095a 0xa425e5c05303a2 0x138a1afc35f06ca))) (q (q (w 0x1942ef4bcd8336 0xcec2184bcf80c2 0x2f4e23684d497a3 0xb2c4754bd583b6) (w 0x2f5e244846508c6 0x2f660f081e31755 0x1c025edc03b0205 0x11ec2714bdd96c2)) (q (w 0x2f8650f86d297bf 0x15c44648a5d1795 0x154c21886210c2e 0xcc40eb8b41027a) (w 0x1bf41b18703016a 0x28d41b3869106a6 0x131c5968bdd098e 0x139c2428be094bb)))) (q (q (q (w 0x26e62a989b89797 0x14d25eec429016a 0x2b444da8bcb09ba 0x66c29f4bcb8a36) (w 0x121c27084e70a82 0x14f42a08bcc97c7 0x2bf25e6c4871326 0x2f345d54be5890e)) (q (w 0x14644c94bcb9796 0x2f9e1b38290979b 0xe6451380050575 0x2fae22189ec97d3) (w 0x28f25f6c1ab0935 0x1cea5f7c2e70982 0xa9c5f782910886 0x2fc602481b697df))) (q (q (w 0x2a3c16683c50571 0x7fc04b8bf102e6 0x2fbc22180050136 0x2fbc2528a6697e7) (w 0x2fde4c7829097eb 0x177c1578bf505d6 0x984024844317e6 0xae4002839497e7)) (q (w 0xadc1c785de97eb 0xa441758bf497f3 0x278c1c885de85d7 0x2fe4175828b055e) (w 0x1245f985070e7e 0xbae5f78443094a 0x29e41c882f50bbd 0x278e43d81d2894b))))))))) (q (q (q (q (q (q (q (q (w 0x129453cc5410a01 0x2fbc14682ab055e 0x110c1758a770956 0xbac53b8bf7094b) (w 0x28fc15c4bf38886 0xa445f982f90006 0x110c1758a77094a 0x110c51f42eb97de)) (q (w 0x12961758a3d138a 0x134c19c83351481 0x18142ff88ef0cda 0x41c35983d9076e) (w 0x15240d183710752 0x145438584930a02 0xc44e2839d0976 0x273c15c846b004e))) (q (q (w 0x1c0420f84a50dfe 0x110c27587050df6 0x1c3c5f786fd0526 0xea61758a3d0966) (w 0xbac51e898f1389 0x1f21d4c3a90886 0x7540e78b4103ae 0xcfc273870a894b)) (q (w 0x1f43488aff063a 0x2eac5238a8e89a7 0x16b42f884d30326 0x1bf41498929094a) (w 0x12c40d48a3d0382 0xb3c16682cb05d6 0x5ec1558bef113e 0x129622183a914c6)))) (q (q (q (w 0x1cca269c39114f1 0x25408386b307b2 0x80428383711672 0x6540c486f705c2) (w 0x145c3858bab0a92 0x12c451e81c10976 0x134c39585090886 0x1bfc44f84a50bbe)) (q (w 0xaac15782cf14c6 0xbac51e83a9051a 0x2fac5f784430e1e 0x2e045238baa855f) (w 0x11a40cc80030366 0x6ce157880f0886 0x145c28181fd036d 0x6640e08bab05d7))) (q (q (w 0xabc407844308d2 0x5dc17543a98366 0x177a175c1b30886 0x7fc5c044a58cfe) (w 0x129623484a5000a 0xb6438585491331 0x1c3c1b883a9147a 0x140c287838f10fe)) (q (w 0x129428383910e02 0xbac5d581b10366 0x203c22184690332 0x297427244d3855e) (w 0x201c11c852c8b5b 0x1a440ee81cf0b52 0x3940c6807d0dee 0x152416882d50bbe))))) (q (q (q (q (w 0x16b4385849309a6 0x140c284850f0e1e 0x2eac0df81b1094a 0x6a40d983a905d6) (w 0x11a40cc817b08d6 0x6ce157880f0886 0x15a41ef86690a15 0x16d433685310a5a)) (q (w 0x41c359823b043a 0x1c143798b81005e 0x1bdc2a4846902f6 0x7b40fd82090416) (w 0x2eac16a85170a06 0x130c387870b0926 0x11ac2758beb0976 0xabc40784690332))) (q (q (w 0x6ce22181b30956 0xcaa157c2310791 0x14f438742eb85de 0x154c11b89f28753) (w 0x209434343df8276 0xdd446644a58876 0x1db41ec86ba89a7 0x181616884928b5b)) (q (w 0x19fe1e983d90d89 0x19fc36883d50f75 0x1e541f286c08cff 0x20961f286b28e67) (w 0x83427e809b040d 0xa34147836c913f 0x23361b8850686db 0x1cce33f87330f41)))) (q (q (q (w 0x26fa4ccc2d500f9 0x1024e2c3c1059a 0x8bc5bb4a4185a6 0xe0c1e28501012e) (w 0x6cc3864a798e7e 0xa2c17e87e895ff 0x2fbe166853c96ef 0x9ac37c4bf38782)) (q (w 0x4f43814bf584ce 0x1d12428c8510d22 0xcb25fbc7530676 0xd3c3a24bf99342) (w 0x4225fdc05b132a 0x2840854bfd8152 0x300602d874497ff 0x1d24601c4030db1))) (q (q (w 0x1c4a602c7410222 0x223a603c0cd01a6 0x19c5e7488f8762 0x301e06a8c06979f) (w 0x259a37ac00d0de9 0x10945c94c0986a6 0x2c8620e8b209727 0x2a52345c41f0d15)) (q (w 0x10945754a95884a 0x19c60b08670884b 0x2f52575c54f17a1 0x9f41be4bd18a92) (w 0x1a2620f868886fb 0x2e7232ac54f0ca9 0x56c3274b9d8a9e 0x11c622684708c9f)))))) (q (q (q (q (q (w 0x27d24fdc42313f5 0x15342fb49f58a9a 0xa0620a82808bef 0x2c8a20ac4171409) (w 0x10645754a05883a 0x18ae2a8862a95d7 0x286232ac4190ca9 0x10742694a19883e)) (q (w 0x2c8e2a88b9089a7 0xc72404c5511011 0x105c14c833d00a6 0x7de2d981f6882f) (w 0x116a509c0291425 0xbbc4804b918876 0x302e14c845c97ab 0xf22606c30505f1))) (q (q (w 0x298c2494c0f8576 0x2fc42544c1188ca 0x6da609c4ab17e3 0x231c51e8049037e) (w 0x11de5288476982b 0x1f4a60bc06b1095 0x192a60cc7c708da 0x306e003800b001a)) (q (w 0x155a128c25108d1 0xfc260ec00305e6 0x127a60fc44909fe 0xb540214c2185ba) (w 0x30961ba84f09847 0x5a2613cbad1575 0x30a6003800b001a 0x14b2615c00d02c5)))) (q (q (q (w 0xe2c2804c2d88da 0x30c61c589b6985f 0x30ce2ac857f018d 0x147a17ac2f507e1) (w 0x2c6e2658baf1636 0x1aca61ac2d10a79 0x7743484c3781ba 0x30ee14c86fc9873)) (q (w 0x6ce38681b30e11 0xc7a61ec1f1043d 0x2d261fc8370be2 0x39c4794c4187ee) (w 0x1c3354c438762 0x592622c00d0016 0x1702623c00d000e 0x3126006800b000e))) (q (q (w 0x312e3c4817f0e89 0x1b8a0dec1bd0389 0x11ec5474c4d8222 0x13cc2d381ce989f) (w 0x314628785368b4f 0xa42629ca0d08f1 0x14cc2a14c5586c2 0x2fb433e821c98af)) (q (w 0x19f60f8843b02fe 0x11e418083a11419 0x127c27b84f30586 0x6ac33e845b08be) (w 0x16ec32088230876 0x7c410e85b7121e 0x14cc55d45b782fe 0x2836029878e8cfb))))) (q (q (q (q (w 0x316606180b10d81 0x1d424b6c17f12d9 0x2a2a62dc7410356 0xf9440c4c5d8a96) (w 0x1d8435d8c5f8a96 0x317c3674c61816a 0x189262fc0b50f72 0x318e005800d000e)) (q (w 0x2c00680070e51 0x319e2a5881a98cb 0x1bf2634c1110da5 0x1d72635c41f0842) (w 0x31b635d86f90166 0x316435c80b30e8d 0x5fc05886c898b3 0x4ac09786a298df))) (q (q (w 0x3400385e68257 0x16e45d24c718016 0x1ecc0d5817f039e 0x1ee43a587610f6a) (w 0x2e860068ba08b73 0x2c4027817f1075 0x1aec34c87650df2 0x74443d831a98e7)) (q (w 0x2e5e5cb854690f7 0x31d63ab817f0f99 0x1c3263bc1110e11 0xd6c2734c798222) (w 0x31f616587da98f7 0x2046575805b1021 0xf1263fc0c30441 0x14244c14c8196e6)))) (q (q (q (w 0x18b4296885b08b6 0x2eda4c1c8070ad6 0x2a41e24bb78362 0x7be0f782229907) (w 0x237a642c4510b35 0x4443d14c878a36 0x322e02d87849913 0x2012646c05b1075)) (q (w 0x1e4a647c1d9009e 0xb743e3493f927e 0x324618e831b0532 0x21343a8817f0f8d) (w 0x66c0f34c9383a6 0x15442a687d6992b 0x1ec0ce81e6992f 0x4b43834c9980fe))) (q (q (w 0x8e44f94c9b8d92 0x92c1268c48993b 0x328604b83c4993f 0x10da651c2990639) (w 0x13c37f4ca58292 0x32a60d681ce994f 0x6124d6c3e11359 0x6160e781d1002a)) (q (w 0xbaa655c3db1041 0x298c14842eb809a 0x15842cb8184995b 0x165e026832c830b) (w 0x2bb2657c06511e1 0x190424d4aed809a 0x32ce07282509963 0xcaa65ac3311379))))))) (q (q (q (q (q (q (w 0x14da65bc06105e2 0xb9c2564cb988f6 0x101e203835e9977 0x1a7c3708cbd886e) (w 0x4a409a81310f2a 0x33060ef8b88997f 0x330e283873f0729 0x33163c983f90dc1)) (q (w 0x1552663c35f086d 0x28d450f4cc9817e 0x15bc2e64ccb898e 0x333604f81168adf) (w 0x1972667c3db0bb5 0xe84286465d817e 0x33460a788888a1b 0x21fa53fc50914fd))) (q (q (w 0x30b2669c0b507ee 0x130c4ea4cd58a92 0x336621c8bec99af 0x2a8a66dc9291201) (w 0xb0c23c4aa38526 0x14f266ec45b08be 0x33861488cdf8902 0x338e0ea811d0445)) (q (w 0x1584672c10d0aa9 0x332605c8cc899cf 0x2272674c3e10859 0x28d45964ceb8152) (w 0x3054677c4e519db 0x33ce09a86fe99e3 0x13da67ac5191241 0x10f4286c4f30a1a)))) (q (q (q (w 0x15842b485950cd2 0x754009890a99ef 0x1dc442d822104b2 0x242a67cc71f0f2e) (w 0x33ee38f87970ee2 0x166c67d8abd1029 0x15c42df8cf902fa 0x1e8445a85530a8e)) (q (w 0x1d743a380b50f2a 0x22d63b887970e3e 0x10e455ec94b08b5 0x143c20784030e56) (w 0x9740e74cf982fe 0x1e7c5d2826f19f7 0x15c42df862d19f2 0x2d40bf85470d0a))) (q (q (w 0x33e637087950aa6 0x143c50f84810a69 0x2e1467b4cfd8f32 0x2e160f8821d04de) (w 0x166c2b28113127d 0x15c42df8b8502fa 0x1e7c3418547121e 0x1e5c3b88cf919fa)) (q (w 0x1e542a980b50e3e 0x1d7445a85210dc2 0x267449d47478e8e 0x24fe02a8564916b) (w 0x80a5c2cabf08b5 0x12ec2724cf98136 0x110c28a8cac99ff 0x340662c86fe995b))))) (q (q (q (q (w 0x139a681c93f0b35 0x10343704d0586ae 0x16c23a3c7471a0f 0x12b2123c243048e) (w 0x2a5a684c1bf0386 0x132627284e70992 0x13241b0c36117cd 0x2a5e61385b08993)) (q (w 0x1b043998b150bed 0x15cc33685c70f42 0x2c5605a87950aa6 0x1b825f3c43b09ed) (w 0x33b467f4d0b943e 0x3436067886c99db 0x8d42a981d713e5 0x27cc3408bbe93e7))) (q (q (w 0x305454b46818976 0x33b425d8b370336 0x170a340c4bb0d02 0x8d4340879d0e5e) (w 0x1a063ca8553016a 0x24c24f9c03b020d 0x5dc599844717e2 0xcc462e4bf18976)) (q (w 0x16c40cf8867182b 0x8ca687c795016a 0x15c405481d302f6 0x1bfc02785470b1e) (w 0x2aec34f84fb04d6 0x343c0df81e11262 0x1e542a980b503ae 0x1a043d08ced0e8e)))) (q (q (q (w 0x6da340cbf10976 0x24c42548049184e 0x12ec5f88681088e 0x2fc61b3893a8d03) (w 0x33b425d81e51a16 0x343e25d817502ee 0x2cb2678c4bb19e1 0x11fc0c98867133a)) (q (w 0x33b46788a970976 0x64e25d86811a1e 0x333a340c4c11959 0x10bc2b483410686) (w 0x15cc54bc61710aa 0x64c3ce81db195b 0x2d438f87970ee2 0x64e3d087950aa6))) (q (q (w 0x122401e833105ad 0x287c2d88c5d1466 0x1bfa667c5430a2e 0x33c60278ced84d6) (w 0xe40d384db0101 0x33c434f81e3029a 0x1b84026817b199e 0x15c40d5884d039e)) (q (w 0x9143ae85530a8e 0xe8c28544db8e8e 0x139a667c52d0a62 0x19a4667846b182a) (w 0x136c0eb826f0ad2 0x19b438f87970b62 0x136e27585530ae6 0x7844268cf10d3d)))))) (q (q (q (q (q (w 0x5cc26388ed03ae 0x1d742a385710e8e 0x1d1c52384da982b 0x288e51184b889b7) (w 0x291e5f6849f0602 0x305426d879f0876 0x1c7c3cb84cd162a 0x18f43cc81ab0f42)) (q (w 0x154c3ae80b50d06 0x76c54b44db8f2a 0x11142b984db0f3a 0x2d438f87970ee2) (w 0x1e6c3d087950aa6 0x2a5e18084b889b7 0x151c58ac5710309 0x1d1c10a871f0f2e))) (q (q (w 0x6ac3ca8553016a 0x139a60ac4530eba 0x342c678c47d06ce 0x30540eb81d90d3e) (w 0x32b226dc4db0f36 0xca260ac1db0aa6 0x30543ce4cad85b2 0x1dc43d0819309b6)) (q (w 0x1e5405a871f0f2e 0x136e25d89d48327 0x6dc37081bf1995 0x111c49884a90092) (w 0x91a26dc4bb09b6 0x1e86287859d1576 0x10ec341863d148d 0x1c7c3cb87a10f3e)))) (q (q (q (w 0x1d740d584cd0e8e 0x154c3cc84db0f36 0x10c411a880089b7 0xcc40eb8b2d186a) (w 0x154c25d8867177e 0x287a3d0c4db08f6 0x118c2d884c71466 0x1b8467e84491396)) (q (w 0x114c23d8a9f0f42 0x1d1c3ca80b509b6 0x12cc4b884d489b7 0x111c2b9864d1826) (w 0x154c05a82470b3a 0x14f2123c7470f2a 0x1a7c11a804d1332 0xcc41a2827703a2))) (q (q (w 0x171c0d481bf1126 0x15cc25586871516 0x130c4ea84471a16 0x1e542a980b5048e) (w 0x91e26d879d03b6 0xa9c233817b19f5 0x15bc2d2833b0f02 0x1d7411a82770b8e)) (q (w 0x14f424081db0aa6 0x2d41238d0b0902 0x64c26d879d0f2a 0x7d4334850c848f) (w 0x73c327856903eb 0x1a0c343890f1126 0x1e5c3b8879f0876 0x1caa2b7c1ab0e3e))))) (q (q (q (q (w 0x15bc287873b0806 0x14843cc84450dc2 0x15be3cd879d03b6 0x14f23ccc51b0995) (w 0x171c13b87a1846a 0x11940bd81cf0b4a 0x1e740ed87950aa6 0x120450f480189b6)) (q (w 0x1b8467e84491002 0x1e6c0d5856f08a6 0x1d740c984db048e 0x64e3ca8553016a) (w 0x337a123cbf1143d 0x18f424f44db8492 0x33b22b7c43b0d06 0x1e543a38193026a))) (q (q (w 0x1b8631d8cdc8327 0x44467648018ad2 0xa424b8c75d0e8e 0x7fc55944898912) (w 0x64c4b88cc49333 0x18be16e862e8327 0x12724b8c26b10fd 0x9045ff4ab395da)) (q (w 0x3056169810295db 0x1b62662c05303a1 0x16cc0fc4ccb8472 0x16ce0ec892c83f3) (w 0x1d4a676c29308cd 0xef267dcb51090e 0x7e267ec27904fa 0x24920fcc15f011a)))) (q (q (q (w 0x13fc4f64d0b8532 0xf4419b88ba9a1f 0x11ec3a94295852a 0xb540204d118e9e) (w 0x1a7419d86aa9a27 0x1545a64bb99772 0x121c0f184e69a2b 0x300437b4d1786b6)) (q (w 0x245c5a186b89803 0x316405b86b29687 0x16c08f4d198762 0x311e0058c469a37) (w 0x146c68ec24b0a71 0x3486287872a9a3f 0x12a265dc4c11975 0x194c26c4d23958a))) (q (q (w 0x22ce0bf88b28ca7 0x1bc2692c5dd0545 0x78c37a4d278472 0x8e434b4d2983c2) (w 0x76c4e14d2b8d5e 0x270c30e8aea9387 0xcec58f8aea8c3b 0x2bac43985c29a5b)) (q (w 0x1dcc50c87789a5f 0x154c3ca4d3184fa 0x34ce19988208f2b 0xc541f6808f0aa9) (w 0x314486431580b2 0x313436d4d35817a 0x5fc4f18ca29a6f 0x34e608886a093c7)))))))) (q (q (q (q (q (q (q (w 0x99269dc05b0dbd 0x1d8269ec7630e2a 0x11342954d3f9912 0x9740e8452b88a2) (w 0x350e23d853c9a83 0x1e4e3c980c30e91 0x27544f684c31851 0x22864508c7e9a8b)) (q (w 0xa8a6a3c1e100fd 0x228413b4d498582 0x992450c1350aa6 0x351a38fc7970e3e) (w 0xec0414d4786b6 0x353605081009a97 0x1f4a6a7c1110f5d 0x1c6c13249199232))) (q (q (w 0x11fc2734d518f0e 0x2aae1228aaa9aa7 0x95c3e0873504c9 0x32e2bf80ca9aab) (w 0x32722bfc1111a79 0x88a6abc54d03b6 0x15642bc4907920e 0x4f43474d5980ba)) (q (w 0x357606785de9ab7 0x14e2674c33719d1 0x302a6afc24b0a26 0xf4c2984c0b82fe) (w 0x117a6b0c5530472 0xb445964d638532 0x35965df8cff0976 0x1bc26b3c04d03a9)))) (q (q (q (w 0x8e43c84ccb9996 0x8e460d4d698e8a 0x120c29b4b5196a2 0x28c0824483849a) (w 0x35ae05181168a6f 0x2c003800d0c45 0x7c41ba84f69adb 0x1c8c3b988209adf)) (q (w 0xec03d4d718f4a 0x1b5e0cb86d69ae7 0x174a6bac1130ac9 0x348a6bbc333066e) (w 0x111a691c2910982 0x5dc3cc4d7993aa 0x35ee26289ea8f33 0x2e426bec1bf188d))) (q (q (w 0x31dc3b34d7f82fe 0x360608886fc98ef 0x1a3a07dc0fb022d 0x30e43854d838266) (w 0x1d6c426878a9873 0x1da40d587ce9b0b 0x360e6c186d29b0f 0x36263ad805b0df1)) (q (w 0x1b4a44dc89b0ed1 0x362e36d8c4d989a 0x1ea26c6c3d30de1 0x10ec5f64c7798ee) (w 0x353c3b64d8f8dd2 0x364e42087609b23 0x132e0bb85170995 0x1aca6cac13b0d99))))) (q (q (q (q (w 0x1aca6cbc1350276 0x1b0c35d8d998222 0x36761ea88189b37 0x1f226cfc1110ed1) (w 0xf943c84da18532 0x34e434c4da38d7e 0x369608887aa9a73 0xf943b64da78ed2)) (q (w 0x36ae08887829b53 0x90c5954dad8eb6 0x36a66d486ba9b5f 0x10c46d1833b0ff1) (w 0x1aca3fcc429085e 0x1a326d8c1330272 0x36c66d88691025e 0x29608b83ad0149))) (q (q (w 0x23126d9c2ef05c1 0x5dc6134db58dea 0x36de25d8c12984f 0x47a6dcc9291839) (w 0xcec40d4d3b9a76 0x1d6c6c087829b77 0x185c19e866e9b03 0x27a41d38a268cdf)) (q (w 0x6d42584dbd8562 0x2c0038c2a9b7f 0x16c6d58d889857 0x11b44144dab823e) (w 0x370e16b82909b83 0x45a6e2c33b0d7d 0x77426c4dc78416 0x6426e4c46d068a)))) (q (q (q (w 0x11b43294dcb8066 0x37363278b968ca7 0x373e0c4819f08c9 0x374636683d50f39) (w 0x374e35d83d50eb9 0x1b8c375862f0dbd 0x3186630876c8c5f 0x1e403f82d30085)) (q (w 0x283650686ac8087 0x310a611c1a51845 0x56c6424c4381ae 0x346610a8d18990b) (w 0x2f02211c4231945 0x15446604bc1883e 0x32362138c8c9947 0x26b22e1c5510b85))) (q (q (w 0x15245e949ad8832 0x33062a58ce897a7 0x11da674c5491b91 0x53465e4477889a) (w 0x323e0988c8e9b93 0x3242511c44f1445 0x1064408441d883a 0x242e0af890a9023)) (q (w 0x2e2a648c5531a5d 0x107c61f4b8b884e 0xc5620f8314987f 0x330220fc54b1359) (w 0x153c69644198832 0x270e2a889c2935b 0x32722d9c54d0b65 0x7842644c9d8a9a)))))) (q (q (q (q (q (w 0x18762a8861c8993 0xbea660c33d0635 0x17c31242fb8a8a 0x34b60e08c468a8b) (w 0x34be3778d8f0dd5 0x1c1a6c7c1bf0375 0xf643464c3b9876 0x7743544dd58d5e)) (q (w 0x1d726ebc1ab1b0e 0x33f43b845ad8b5a 0x1d741e9876099fb 0x360e6c186e48ebb) (w 0x290621b8a410215 0xa426eccbbb0dc9 0x213c3844a5594aa 0x306c1e98c64909f))) (q (q (w 0xf4c3db45b18b62 0x1db260dc7d70f3a 0x2ac2b34ddb8eba 0x31a438040ab815e) (w 0x377e0cb81909bbb 0x1aea6f0c1db039d 0xeec0c94de38276 0x30726f2c0a901ba)) (q (w 0x3746864de780c2 0x357606a8d5c9a1b 0x36666d48d991779 0x18626f4c3d31031) (w 0x64a30cc3f106e2 0x2c1c26c4de99bd2 0x2bc60308af0960f 0x1f8c3f2844f1041)))) (q (q (q (w 0x21543168bd10682 0x76c2b986850c9a 0x20641ed83e108da 0x208601d8a1e8fc7) (w 0x15cc42a4deb80f6 0x1f8c3f74ded83b6 0x1ba23f7c26704d6 0xcec6f64def8806)) (q (w 0x1fbc3f18dee9bdb 0x37ac1aa8a1e8fdf 0x194c3834deb80c2 0x1b4c6f586fd0676) (w 0x4d41358d9710a2 0x10a43f7812903b6 0x27c0a681009bdf 0x37c613585de8203))) (q (q (w 0x37ce06788210201 0x9ac6cb88510da6 0x10a441482351be2 0x1c1c329842b08da) (w 0x76c3f7813504d6 0x377c03e47ef9bde 0xf140c94ddf9362 0x5043764def87a6)) (q (w 0x37ae0a68dea9beb 0x369c6fbc4030dd9 0x99c135870b1bf3 0x9ac38547ef8fde) (w 0x2eee06e8bba9bf7 0x333a6ccc0dd1b31 0x100c5dd4a839506 0x37fe1c185049bfb))))) (q (q (q (q (w 0x45c700c1350da5 0x81c105812904d6 0x380e09a86fc8417 0x37c2702c1350e0d) (w 0x4d42ef4df1826a 0x382613587fa9c0f 0x3822705c6f10806 0x99c7054e0984ce)) (q (w 0x100c3d747ef8fde 0x383620186f09c17 0x303a397c72f04a9 0x13da607c399051a) (w 0x1fa707c15f02c2 0x12456e4e11829a 0x2f9e1ba8be695bb 0x3662709c2671bd1))) (q (q (w 0x2ea46f74e1581d2 0x384c40c83e51c2a 0xf125d4c2670012 0x362418f4c0f981e) (w 0x1cdc1484e1785ba 0x106c70b875a9c33 0x17c43b3885f1c32 0x386270bc293106e)) (q (w 0x44437e841b8836 0x31dc5458a190662 0x37bc1e483711c2e 0x29e440c83e51c2a) (w 0x2ea46f4844504d6 0x2b7270dc7ef04ce 0xaec17984ad10be 0x37bc1e483831466)))) (q (q (q (w 0xf4c1f281931c2a 0x386c3f784bb1032 0x38625d4c2671752 0xf2270dca3310be) (w 0x36a46cc88991c2e 0x9ac40c83e51bb6 0x36663f784290e2e 0x177c35988991c31)) (q (w 0x36a654583310222 0x40c083814d11f5 0x131c27380951a5e 0xb3c1cc8d9b0966) (w 0xa3453e8a3312ba 0x37bc1358da90792 0xf4c1f281931c2a 0x1a0c31e8d991032))) (q (q (w 0x34be1338ba90fde 0x2bcc38b81110bbd 0x20641e9826b0326 0x34be69782671752) (w 0x111c6cccc271b6d 0x366e3f78d2f04ce 0x36a60b481651261 0x366c6d48af31c25)) (q (w 0x2bce5d487ef1a5e 0xc9c14583090921 0xd3470c4309931a 0xc4416f434d851e) (w 0x38543908c0f0bc6 0x20641f283db07c2 0x18f424f849b0602 0x1ea40d5843b0d06))))))) (q (q (q (q (q (q (w 0x1e943d387ad1b32 0x1d7c3f784470ee6 0xf2444c8e1a8bc7 0x178c0718819177a) (w 0x6ac21d849b0966 0x1a0c31e8d990f52 0x111c3af87a70fde 0x99c5798e130f5a)) (q (w 0x75c02d884c8bc7 0x219c27387830f52 0x3864380895d054a 0xf241c1885f04d6) (w 0x20641f28e151bde 0x37a43af85470ae2 0x99c57985e30fde 0x217e47581908bc7))) (q (q (w 0xf4c0c98dfd1bdd 0x149c501823295e7 0x257445b4527846a 0x149c3774a0389ce) (w 0x217c50181d704ee 0x100c5458bbb0662 0xf4c0c98af306e2 0x1a142e388f51032)) (q (w 0x178c13387ef0ae6 0x217e16781068a4f 0xf4c0c9838b15e5 0x178c29382671032) (w 0x178e49083268a4f 0xf946f78e150325 0x217c15e4a0387a6 0x4f409d868c90bf)))) (q (q (q (w 0x1ec16782bc95e7 0x2ea61ad80610612 0x1c1c38686890df9 0x2ea45ddc1350e02) (w 0x9ac094842910a2 0x64c1e985270fde 0x2ea62938df104ce 0xd6c1848b8d0579)) (q (w 0x33c04f83d31776 0x365c4288e0119e6 0x1fbc2148ba904d6 0x36625c6c5270252) (w 0x111c3f78b8d04ce 0x214409a8bd8971b 0x82c1194ba98852 0x377c5d482670482))) (q (q (w 0x303c1ad806100fe 0x10a442881291c0e 0x82e1358d9701ba 0x27c7008129022d) (w 0x365c7008b8d0416 0x82e29387ef04d6 0x1bf41ad8bcf0659 0x37941498299026a)) (q (w 0x21446cb86850c06 0x37325c6c3d30852 0x1c240d5811304e6 0x27da5d4c6fb0e02) (w 0x2f641db81fb0a2e 0x2aac37e88ed0532 0x1be45d484bb1bce 0xf4c5c6852b026a))))) (q (q (q (q (w 0x10a442881290326 0x180c2b9866d1b2e 0x106a0fdce050d0a 0xdc450c441b86b6) (w 0x1c2420d83c50dfa 0x2574433441b8e02 0x217462a49f79c32 0x4d4207841b13ee)) (q (w 0x1fbc70381fb01ba 0x380421488511b2e 0x30ca0fdc52704d6 0x9e414f81350de6) (w 0x64c1e983b70772 0x27c04e8371071e 0x7ec04281ff019e 0x3d413386850c06))) (q (q (w 0x9ac6cb8e011c0a 0x7ee1058527042a 0x3802105c2f1064d 0x149c0fd826b0806) (w 0x106e1ad832c83f7 0x32da293c1fb1c11 0x7b446649f786b6 0x2e361358cd2919b)) (q (w 0x2ea61778b751321 0x31ac38084270f05 0x1afa5ddc26b084f 0x34240db4c33825a) (w 0x109a62ac4e5095a 0x2e340758c411676 0x10843924b8d84d6 0xd2c19344218bbe)))) (q (q (q (w 0x32de28a8dfe98d7 0xc9c679c0470659 0x32dc1a5888d054a 0x108421380b5045e) (w 0x25c40748b8d01c6 0xefc63540e39882 0xefc67980b50706 0x8be05a83830696)) (q (w 0x25c4071894f1239 0xe0c1e240e39882 0x31040718bba92e3 0x2e3656d888c81c7) (w 0x38c6698c41084e 0x1082071c26b016a 0x36a2117c3c1045e 0xb3415d442185e6))) (q (q (w 0x2eee0a288ae8577 0x2c3c5b58169130d 0xabc2334b0f8562 0x334e1c0834a98d7) (w 0x63a680cd191a01 0x119c16b88eb004a 0x2e3405a48eb88fa 0x3466620842710fe)) (q (w 0x2c944a7882b045d 0x21fc68c891d054a 0x2d44438c41084e 0x1672117cc41084e) (w 0x5fc42d442781fa 0x1a3c09b86b090ff 0x1d4c43f87c89a33 0x366e0708afa9a5f)))))) (q (q (q (q (q (w 0x30425fcc06717f1 0x8ba0b1c16302da 0x2eee05a84371776 0xa9421b81230659) (w 0x247405a822f1776 0x48c13487468247 0x38e447822f01c6 0xf0a091c12112b9)) (q (w 0x3104071422f855a 0x223e1598a8881c7 0x14e44c989750a05 0x1a5c6518752923b) (w 0x27a44bb49758e8a 0xf02544c3a50756 0xad44934bbb8596 0x42410780a69b9b))) (q (q (w 0x10344574ddf8206 0x2d44438c41016a 0x6ac36540b581c6 0xb401483c881c7) (w 0x22be098868e805b 0x1c0437e8a190e11 0x368c09c88189883 0x2d43c2869d0d7e)) (q (w 0x1b1409587029bcb 0x380c3c2412b9b62 0x37a609a87b49b63 0x37be3c2813d0d39) (w 0x1aa26f8c13d0d41 0x4d43804dfd827a 0x37a66f487089bff 0x20a2701c12d0d61)))) (q (q (q (w 0x1bc435886d90476 0x4ec3654e09816a 0x2d3c0a288749c27 0x37f66fe87b49c2b) (w 0xcf4029866f0861 0x144c4e8466f816a 0x1b1409b86a29c2f 0x16ac0ea4af395e6)) (q (w 0x1e8a2d5c0b502fe 0xc2c46e4e1b9bfe 0x1cde185873691bb 0x38761838d0911b9) (w 0x2952552c4871549 0x4446204e1f86e2 0x388e02f866a9c43 0xe7c199833706f9))) (q (q (w 0x389e04b86949c4b 0xf0429a84610a01 0x17e62fc87089c53 0x2232715c33b0f55) (w 0x10dc09083c90556 0x38be50c86ea9c5b 0x366c1e280e916f1 0x38ce71786e29c63)) (q (w 0x11147188e3586e2 0x103412b86df1c5a 0x2952716c4051302 0x11b46514e379c6a) (w 0x1ebc3d387ab0d42 0x2d42b98e2f0c9a 0x38dc2228e3106e2 0x328e12b814b0dbe))))) (q (q (q (q (w 0xf041b88e330dbd 0x328e65184370596 0x38de65282cb146d 0x10142048e2d1945) (w 0x23aa651c40d111a 0x11f41558467055e 0x38e62068c4c9c5b 0x54c21b4ca39946)) (q (w 0x15343c84e3b86ca 0x38fe2a686f09c7b 0x38fa720c54d0f5d 0xab44224e43881a) (w 0x328e7218ca2908b 0x376646f8dd91c11 0x11ac6ec8e351435 0x237c185830f09c2))) (q (q (w 0x2d0c40a86d89bb3 0xf1450d81ed0152 0x376420983a5196e 0x1b7c05a88df04d6) (w 0x28dc1b38de49bb3 0x379650f82ab1c5a 0x1ed43e989af0d95 0x2d441b8a1910e2)) (q (w 0x1e8c5de8818935f 0x237c4d78e09816a 0x38b451b836715e6 0xdc46f28a1f0556) (w 0x103c20888df14aa 0x36126f2cca31bb2 0xab4473804d03ae 0x35c51b895d024e)))) (q (q (q (w 0x1afa473c2570282 0x239c6c2cda31372 0x1e1450f85470ae2 0x239e05a840f11be) (w 0x1e8c3618bbd1371 0x384c3da49b9816a 0x26e44d78a191c27 0x388c35449af91be)) (q (w 0x287c19e82ad024e 0x286443887b50862 0x117271ac0b5106e 0x5fc1ed833308e2) (w 0x1e9c3a4842f0862 0x38d439187af0f46 0x20dc4388d310526 0x2d446f86850c5a))) (q (q (w 0x49c1568e229c8b 0x388e50c8a1f1bfa 0x16ac10e80591215 0x1d240d5823902fe) (w 0x1e943d787a90f4e 0x151c2df8e451c46 0x35c1e4826b1a62 0xdc447389af0282)) (q (w 0x37646f284451c62 0x366c65188df04ae 0x1fe437248e7816a 0x237c05a883710e2) (w 0x286c1b88e2e9bb3 0x1b8c36f88df1bb2 0x1bb43f086e49bb3 0x17c41b883c10526)))))))))) (q (q (q (q (q (q (w 0x2d416e88371c5e 0xdc450d8e129bcb 0x37643718e2f1bca 0x239c65188df0dbe) (w 0xaac51b8d849bb3 0x361605a8785143e 0x2bac1558a371c25 0x21c43da87cf143e)) (q (w 0x237c05a88371432 0x10442078a5506e2 0x28ec7044d859b0a 0x1e8c50f82ab146e) (w 0x239c65188df1b0a 0x1f8c3c84d859bb2 0x17023f1c0b50f1a 0x28dc09382ad00be))) (q (q (w 0x37bc09d86bf01ae 0x1e2450f87e30252 0x38d23f1c8df0f0a 0x50406b83c91c46) (w 0x328c46f87e3135e 0xdc46ec88e71b36 0x95c6c284451c62 0x37c402f807a935f)) (q (w 0xb3c1568a8b0e4a 0xcec0a080d710ba 0x1eac4dc8a1f146e 0x37644d787830f46) (w 0x328c46f8d9b11ce 0x380437242ad816a 0x26be1568c4c91cf 0x141a4dcce2d143d)))) (q (q (q (w 0x36161e28b79012e 0xdc46c28a030ff5 0xcc44dc84451c42 0x95c41f8a8b1032) (w 0x26bc1568ca311be 0x4442fc4a03816a 0xf1406e8d848bf3 0x11147108dd986e2)) (q (w 0x365c50f83671372 0x26bc46f8257107e 0x280c1568ca310a2 0x11c62388cce9407) (w 0x8e408480dd0e91 0x53401d8471046a 0x26e435086670f4e 0xcc4199833d0baa))) (q (q (w 0x2a2c3368bbd07b6 0x1dcc27585731032 0xafc3d787230f4a 0x2672238c0b5143e) (w 0x37fc23842af855e 0x237c50187830f46 0x280e4d782ad1946 0x295406e84451b09)) (q (w 0x1fe47108371078a 0x95c41b8871107e 0x2d42fc4d85816a 0x103c2088d848bf3) (w 0x17e430786829b0b 0x104446f8a5506e2 0x365a2fcc0b5081e 0x95c41f8e211bb2))))) (q (q (q (q (w 0x36146d885f9088a 0x26bc1568ca311be 0xcec62e45f99406 0x1ebc3d187ab1bfe) (w 0xab450185f90f06 0x40a156c0b51946 0x21222fcc09f01a2 0xc3c51f829104d6)) (q (w 0x26be5338443150e 0x48e43a81231561 0x173c5a185c30dd9 0x38dc13580b50a8e) (w 0x102420282910246 0x2232501c6e5055a 0x237c64b84050246 0x29ca091c2ad1406))) (q (q (w 0x48c6344a038976 0x1edc3fa8a828247 0x1ec413b81d71602 0x22f2541c7bb0e4e) (w 0x173c3368a8304d6 0x13ac4d785470ae6 0x103c14888df055a 0x20fc05a8411081a)) (q (w 0x104a091c123081a 0x299c221830f147e 0x24e649c87a28b9f 0x386437641238246) (w 0x20dc43886df15d6 0x26fc1d284130616 0x2a0e05a842911be 0x2a0c571c28b15c5)))) (q (q (q (w 0x48c21482ad0b9e 0x23e464a80829507 0x35c01d826b0212 0x280c3fc8bb90282) (w 0x2a2c41b833110e2 0x2d4208842911be 0x2a0c09182ad143e 0x1bf419d870a8ff3)) (q (w 0x2a2c50181111773 0x11c47154c95816a 0x32543c180b51516 0x104421488df143e) (w 0xab40918a830ff2 0x11c60758a6a8247 0x26fc39b83a50825 0x21d457147f9911a))) (q (q (w 0x1fe625d8a670ff2 0x223416882cb101d 0x1b92535c5cf086e 0x38dc68c4a83911a) (w 0x4a421b828d06be 0x48c5418ae318d2 0x31a64d7883e9507 0x5fc329831711c9)) (q (w 0x9ac3a581db1166 0x20fc05a86850c5a 0x31a43d98a030f6e 0x10443c287bb143e) (w 0xc5e1568a83081a 0x237c64b840d0ff1 0x280c18b89389407 0xc5e15681230252)))))) (q (w 0x11b41ed84b70cad 0x1bb437484190caa 0x1b7c37886e70dba 0x2d42b986170c9a) (w 0x26fc1d2841305fe 0x12543fc8a6b15c6 0xab409181291406 0x20cc3170852))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(15,130868802688602808906743815),(22,14429577351),(33,53198934889711963091353734),(82,810735904394248338),(85,15089733908563597926423),(90,95),(101,118477903405421912725274630),(113,1053925879648182296),(114,127008760782983),(125,833253902531109015),(128,55616380669045303061651592),(138,2435231445201759387654),(145,74962366915629761765531680),(149,1008893188151312417),(172,80273610948643),(177,74962256293718157952106630),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,26911473698),(182,92918531571846),(183,95117554827398),(184,99515601338502),(188,194621209362531),(194,91277662967085192211415074),(199,100066833784966),(200,126455112851590),(201,14362820694),(214,163834346553387),(217,1040418382992457758),(219,102266125508746),(220,128655344107691),(221,128654404575370),(222,8707917147370107019402),(244,16107577488),(245,118211191832726),(247,11437247068317056942099),(250,123324084731801904668434451),(251,19949416089176351397003270),(252,513446645296685062),(253,614087779472288341232139903070),(257,837769598330101906),(258,1089971177462849682),(259,1089973376486105234),(261,986402681496584331),(275,136351858450599),(279,968389382095683719),(287,4427668968992734986264),(291,1085497268071800977),(296,8523413693231168536710),(297,136351858475160),(298,1441222253261094929),(306,6711361570),(320,1427404240209083502869060838906419088105685024),(324,14499591248083033849922),(330,38689205287875036433350678),(336,12027664488512367419398),(337,12027736546106405347334),(342,74962366987689005676085307),(343,8523364150886153109687),(349,1049465170840576134),(367,1486237360290627659),(368,1058470170803519626),(369,1486246157188956235),(373,1058466322915647503),(378,129207314825355),(381,73148646149317541103812746),(388,614091105900292572028834799814),(394,963221926005094775715224895503),(395,74962366915629761765834811),(402,71032730763035317487394954),(419,2028478670243140771177216585777168),(421,123709286916303),(422,9150670554527864299720),(431,123709286916241),(432,132505379938449),(438,1080981022584717456),(439,1080987070167130256),(445,916177787583101432530488442964),(446,282280555275775397087943393298),(447,12470512453668838203410),(454,936862535705018507),(468,1044936279223894046),(495,436900844592824345),(505,123709756678351),(506,129207314825423),(515,123709085163665),(517,123708816932918),(522,12618009843415447429145),(523,12322888965331752706065),(524,74962366915629761766326331),(525,1085481322938507406),(526,827014676888993628745944915982),(527,12987052816778052313120),(528,8892389103253513715846),(529,12322888959833724805134),(530,10551929453568162258958),(531,1121529908683808919),(542,194620672491619),(543,194621209395299),(544,4722762847470307696671),(546,15705358563),(547,16242229475),(548,16242262243),(568,118210990366855),(570,4132543606553617956898),(571,540489686490611746),(572,1621361844068098120),(577,1121530463137374361),(580,1085495617529675945),(581,136905573867689),(584,9150670557827942711496),(594,38689869460746878073749542),(599,1062978719843696715),(604,200118633341004),(612,1121528812594897041),(613,133606770819253),(617,4243161012353010024470),(621,1121523314298642585),(645,204517015437396),(646,13726043988680449474610),(659,614087780763781106072554315870),(661,1693423836756484184),(667,7859141725703172726934),(674,5866767257255587995782),(675,28992077918),(682,1751936541212688390),(683,8486466158039661658246),(684,1769950939722170374),(685,6862832853051513225232),(686,1787965338231652358),(687,1360143716006101034),(688,26039058466),(689,4206308040657774854162),(690,1823994135250616326),(691,1842008533760098310),(692,27448344610),(693,3449143),(694,1400676115538296870),(695,38689869460746878073782314),(696,3547439),(697,27717009502),(698,26374602786),(699,3186959),(701,3318031),(702,3186967),(703,12482994207),(705,299615645461932319828600889361),(706,3383583),(710,3514655),(711,4722789838828884639758),(712,3318049),(713,26643038242),(714,3187043),(715,114363102445583),(716,20066369570),(717,27112800290),(718,16712097976),(719,3285347),(720,3318087),(722,3383599),(723,35063091961341453757923366),(725,576517380843585550),(726,9150548933144977547322),(727,38689795660247136882442254),(728,74961665921321318558793817),(729,1441218404903288849),(730,3383607),(731,19940752691209069401735408180678557751),(732,4908922549543589407519679718031408),(735,3547447),(736,927821796849270862),(737,175929444204576),(738,80273610948675),(743,601709892008001861296529719452),(744,3318091),(745,247615514129579597174357114886),(746,14942313105852063088706),(747,132502963167313),(748,80273610948709),(749,15052993570294320398402),(751,711649014735487006),(753,1085484072322023622),(755,1035908187906162790),(756,129207784661197),(757,3023183),(758,3039567),(759,3481935),(760,3514703),(763,931027632500442595834974175257),(764,7932820613957418115208),(766,1526756559844163590),(767,3383639),(769,3449175),(770,1117024664621293736),(771,3514711),(774,1666430276136091730),(775,3416411),(776,60147527923586310206996494),(777,3514715),(778,1089951383434608754),(780,4442347869664792435880689844617238),(782,508966138030972960),(783,1612416766616289350),(785,1080944184179867760),(786,85771705991302),(789,1441214006856777753),(790,3449191),(791,109416420733248415315361851),(795,252563344724350999822212415494),(798,3416427),(800,3481963),(801,8523413693780991590534),(805,1116972981198831736),(807,463925741630054418),(809,38690090848697360352673840),(810,62128917250127),(811,13577312604388730871887),(813,1089991520709853330),(814,3689646082556168495127),(815,35063092006408789468790858),(821,1053922586415644778),(823,4722803375469175767057),(824,6643924998),(828,122408203798455938494070850),(829,114363101438023),(830,1121528814004281517),(831,1117015863091470423),(832,9039999101135031689382),(833,27918336094),(834,28186771550),(835,28455207006),(836,38689869442725882091987023),(837,100949254004974105169363023),(842,837771247530205330),(859,684627416971264024),(875,15436406921),(880,123323642009942486707617830),(890,98968060395688),(905,819735405792378934),(907,837749804301860922),(908,114363102503054),(910,1099001469012181148),(911,14362001466),(912,14315123807345938333762),(914,981864992377716826),(916,1008886590141939808),(917,9003105606939157643476),(919,576512433108287505),(921,1117015867252736089),(923,1117025214175748296),(925,16309305557),(927,133605831123122),(931,117660227911766),(942,8265105217604838694970),(969,8043744286519219970071),(970,123159664664662),(972,136905305702581),(976,16712007737),(1005,133605361377478),(1006,1008885488952279089),(1007,200118431989836),(1008,12322934001327489499206),(1009,41210936217157394311120892536437227598),(1010,196819561537571),(1011,113813010628689),(1012,113813011112078),(1013,1360113478563782673),(1014,963870386017198219),(1015,614090803521052000414520320094),(1016,7674777888648294695046),(1017,1040449725315760270),(1018,9150621011627119288416),(1019,9150621011629736509529),(1021,1117012566838853752),(1022,770202407363797126),(1023,1058459725644046478),(1024,886401340035455313957731221538),(1025,2941215),(1026,316941061880069820791631560718),(1027,3449209),(1028,4464621029226359226400),(1029,38690090862208706440200224),(1030,1035951071812124711),(1031,1094503917638443206),(1032,4169401053255070638102),(1033,1697887849535553558),(1034,4722789852024635015190),(1035,4722911482202540408888),(1036,576514084926324768),(1037,4722803383716452892704),(1038,316949223900487379383126261798),(1039,8855148803293056737310),(1040,86321931624585),(1041,3481959),(1042,5829855740962542395422),(1043,1080983769819889776),(1044,4722911475605470642232),(1045,118211460325511),(1046,13651108582383788974135),(1047,116562259992721),(1048,954876934080757899),(1049,3547423),(1050,129758144512043),(1051,28723642462),(1052,490950640211165218),(1053,28411527819529241829228558),(1054,114363101986887),(1055,1008893184392781883),(1056,1008926173902405691),(1057,106389641527148872540037137),(1058,118210990121095),(1059,1121528813870399654),(1060,8523413693780588937350),(1061,1085481323139809415),(1062,1360145915297792014),(1063,91282533294887394091450382),(1064,123155906691105),(1065,911162559004888571988586995760),(1066,1020099166546597750554042433568),(1067,1094477525801844870),(1068,1013423728900579470),(1069,1396182408629731366),(1070,118211527385238),(1071,569517102945257196904988704902),(1072,10551974489564368805902),(1073,837771247731761298),(1074,16375980203),(1075,132506923630800),(1076,136905506832562),(1077,132506252337312),(1078,963850593868234838),(1079,7932820615056929751176),(1080,3514721),(1081,2892097),(1082,132506252288160),(1083,123155906568222),(1084,123155503915032),(1085,28412708595820634847920142),(1086,15033663617),(1087,1396182411850997810),(1088,123157785616442),(1089,123159933100122),(1090,1013426478418354380),(1091,15101206735),(1092,15101190304),(1093,1040449725382910154),(1094,1843400),(1095,118211392823431),(1096,127007620407335),(1097,3481903),(1098,176474837794830),(1099,67705712620638843091812430),(1100,118211795427475),(1101,1080966174814453809),(1102,1396217593001721878),(1103,134704335896755),(1104,29319661111355401872654367),(1105,38687655585709916623675414),(1106,1292563332980850710),(1107,1292563883072208918),(1108,2810143),(1109,3088727),(1110,232749654376493142173167042574),(1111,85771570913311),(1112,230900663369742),(1113,4722830405312002261006),(1114,1085497268072161446),(1115,1794248),(1116,9150593984536427307062),(1117,316941969755201819257287737366),(1118,1117015865104793657),(1119,8633787858466026315806),(1120,194067023839246),(1121,1896045683048497174),(1122,136905506963634),(1123,1094504467595583658),(1124,3383631),(1125,2892111),(1126,133605830058035),(1127,136350046101534),(1128,136905372803297),(1129,136905372737720),(1130,136353804197974),(1131,16712098024),(1132,2744607),(1133,136355549806721),(1134,16174915760),(1135,16644833409),(1136,112711351517323),(1137,8929260079443331440723),(1138,13208413754460270542886),(1139,123155906789409),(1140,118211795402899),(1141,8892371089404626256054),(1142,9150670557827942449320),(1143,3481969),(1144,1040445877024571527),(1145,48060409819999336426815512),(1146,3449203),(1147,6494024117452704669832),(1148,136351858475181),(1149,101716705247376),(1150,450396249506594822),(1151,1035947773277192231),(1152,120410416431246),(1153,616564261504849560192244039702),(1154,113812742193233),(1155,2029367051181713702926),(1156,123708950970525),(1157,3689646084756601200646),(1158,450396248902615046),(1159,3416435),(1160,1360145915297710094),(1161,1117021357562339383),(1162,936862532081139847),(1163,136349642858551),(1164,1117021362931564587),(1165,123709286899872),(1166,9187577560622265974936),(1167,127008694198471),(1168,132505379938511),(1169,120410415939723),(1170,1612345298024710199),(1171,1058466322848465038),(1172,129207784038539),(1173,1445686270402904086),(1174,11806492734450561318944),(1175,14698528846),(1176,132506923581610),(1177,13873014463318507454520),(1178,1666461612217483314),(1179,1040449725651321031),(1180,14630518874),(1181,1085497268072218825),(1182,1072086299601847625891736338446),(1183,14942159955973921456143),(1184,968390482010407062),(1185,1049465171377447046),(1186,1445686270402904102),(1187,13651113095330943262770),(1188,16107307057),(1189,16712106089),(1190,1040445877025054862),(1191,118211393167510),(1192,14161641672),(1193,133605361377482),(1194,968390482010407111),(1195,316949224343213723158590046230),(1196,1085485721589465289),(1197,968389382498336903),(1198,128107534688406),(1199,968389932388810902),(1200,936862535503847583),(1201,123709488226503),(1202,113643749955257344492765209),(1203,1121528814205796553),(1204,120410953343175),(1205,833265998702715032),(1206,3837386676579871416342),(1207,16712007797),(1208,133605092925590),(1209,16710967353),(1210,111230030769542853118722102),(1211,1121530463741853896),(1212,14430150854),(1213,16712007893),(1214,1914089222441615402),(1215,767553049937662097064517189654),(1216,132506252378321),(1217,8539496120686536751460354921783334),(1218,15101173920),(1219,1040455773166624934),(1220,932333094467453067),(1221,133605361377430),(1222,8634058125577939419334),(1223,133605831172309),(1224,1058466322915647686),(1225,16712106153),(1226,819734300642762767),(1227,7600878270131204579382),(1228,1094498968963309715),(1229,2028466290842674116885172300431366),(1230,127007620407462),(1231,916185041101089603360561643579),(1232,7674741838960152158350),(1233,136902553567369),(1234,1121528813870252208),(1235,1040449725517127830),(1236,35063091961365645899743306),(1237,129207784562893),(1238,4169432588351221137440),(1239,73450914551754740972765343),(1240,126455716831366),(1241,38690090763120168722120729),(1242,1121530463809020113),(1243,14430126215),(1244,1085494518219407517),(1245,1121530463204597913),(1246,114363102478471),(1247,1035946125889749192),(1248,8486466158589753508040),(1249,1657386792527863887),(1250,1049465171444646094),(1251,13208413754460270772294),(1252,136904701657257),(1253,1121523315976364201),(1254,1121529913046130869),(1255,8560329705974331457736),(1256,136905574195431),(1257,936862535235461255),(1258,16712098028),(1259,118211594076231),(1260,8671005660219488985293),(1261,1121529911972389045),(1262,7302553858654636807934968194465862),(1263,2596388618047743773859212368797713),(1264,11437373169657520209951),(1265,255044061059643080644877484046),(1266,1094501717474189519),(1267,100949475365906288218857546),(1268,127008023134415),(1269,1121528814205984976),(1270,136905507037410),(1271,34458297014653207179313158),(1272,128654404575375),(1273,7416419864085382987921),(1274,72846488431799447536992288),(1275,1085487920612253835),(1276,127558852591655),(1277,264950604278852041168223092815),(1278,8486321992267675230262),(1279,69521130771167260804972683),(1280,579425459663930110651060027592),(1281,614091710400041822645910765697),(1282,12618090910408166268998),(1283,91819019985034),(1284,16617195862012337906097615151594356742),(1285,1666466567536140370),(1286,1089984369185931279),(1287,1625835751646314502),(1288,8892389113699881304268),(1289,118211594018951),(1290,132506990542953),(1291,110025605532102609328504906),(1292,576519582283087951),(1293,118211594150041),(1294,14228717725),(1295,1638557),(1296,1666456664415027250),(1297,61579966644258),(1298,14430027859),(1299,1089990971021230278),(1300,1089998118048161993),(1301,1085494518957662409),(1302,1121523315976626377),(1303,73450951463257286632915148),(1304,127008023060630),(1305,132506990485703),(1306,132506990485680),(1307,118210788843673),(1308,132507057684680),(1309,981868288160776225),(1310,1094504467595583690),(1311,133605831139541),(1312,557128634464950065476003823750),(1313,1044962121573015718),(1314,133605830860978),(1315,896302442313618174260468334626),(1316,67963555842068352477073370509482319890),(1317,127558852591715),(1318,1085496717980950733),(1319,30831298100308143983837190),(1320,24227119138),(1321,16376537323),(1322,1040449725651370188),(1323,127008291610823),(1324,14698561611),(1325,70124486732194071539032209),(1326,1085482420772519966),(1327,720663361621205127),(1328,720663361822531719),(1329,127008761258150),(1330,1062978719844090062),(1331,8966180598543021719758),(1332,127008022642823),(1334,1085496717242679497),(1335,1396214294534086678),(1336,133605830910133),(1337,4929222292121585775192378330153161),(1338,1855553418979311648),(1339,129207784546474),(1340,1094498968695120058),(1341,1121523866068074649),(1342,1089990971021205705),(1343,1666466566462398514),(1344,64079857652130375701569672),(1346,14698479773),(1347,127008022716551),(1348,9187559530829721493704),(1349,576514084926259232),(1350,4722875442960160907296),(1351,1044962122311057576),(1352,16712106041),(1353,136904768807138),(1354,12618090908207934595091),(1355,200118633341003),(1356,1121523315976560841),(1357,8892389116998885998797),(1358,136905372786914),(1359,136904768413877),(1360,4722888963654916227154),(1361,1612416773058781222),(1362,136905372393641),(1363,136904768364713),(1364,136905372819625),(1365,6752269527285920612497),(1366,1085496717980942542),(1367,97318256050320),(1368,1085496718383653076),(1369,109415461452963107158966287),(1370,16376488109),(1371,8892393620597372199057),(1372,14228791496),(1373,16376537261),(1374,13208990287230585815078),(1375,513468638348206114),(1376,1067482319538315442),(1377,1044962122311327951),(1378,1058462474557808840),(1379,136905305669845),(1380,1121528264047296712),(1381,16712040661),(1382,134704336044232),(1383,136905641001160),(1384,16712040629),(1385,136904835915995),(1386,16712048872),(1387,69521130735134064464044180),(1388,6937391252185562137352696987500616),(1389,1089990971021189321),(1390,114363102224523),(1391,128657491845258),(1392,8634116677871190278351),(1393,123159933690012),(1394,279804675603033005059975168034),(1395,30226318681666765529079842),(1396,93696068076206599713513494),(1397,1585329197751590944),(1398,6752323570481717518472),(1399,127006881923177),(1400,1058460275534078091),(1401,123155504037921),(1402,1121529913046376658),(1403,133605361270931),(1404,1058460275534569670),(1405,133605092409491),(1406,1085495067505270953),(1407,1058472916629209118),(1408,132506923376816),(1409,14161633480),(1410,1121529913046163637),(1411,2596428235151942711924782415609888),(1412,9187564043226314367183),(1413,113808983597127),(1414,1044962121035997319),(1415,1040449725315235974),(1416,136904768299161),(1417,136904701190297),(1418,130869983559464297683042338),(1419,130306356682952),(1420,1121530463137489065),(1421,9150675063626861543596),(1422,316949224232501754411876810784),(1423,13023977838920633810992),(1424,12618090910408166268950),(1425,4169211879530732658710),(1426,1094492920844198035),(1427,118211594543305),(1428,1094495120404373705),(1429,16711614645),(1430,15839404232),(1431,136905372795088),(1432,136905372598473),(1433,16309387445),(1434,132505849700559),(1435,15839207605),(1436,116009685147786),(1437,118211392749703),(1438,477436539975327778),(1439,30226355579657962484154386),(1440,113260302041103),(1441,136351656902713),(1442,74960116147105199498666038),(1443,1094503917571096746),(1444,8043600130098720235574),(1445,15089733922307694649350),(1446,14942272563556993196038),(1447,15101132957),(1448,9150404814659709632569),(1449,981886985562406943),(1450,70730204160228680669446282),(1451,1040448076048335047),(1452,1040451924674601159),(1453,888879638002563292213115723846),(1454,986406529585987784),(1455,968388282986668167),(1456,14698135582),(1457,67707778714526292569571424),(1458,136904768422005),(1459,1103514961828012178),(1460,3689754181594428039202),(1461,118210788909194),(1462,31133455732197912253612054),(1463,238047488983054),(1464,15034179680),(1465,98416425255046),(1466,120410550649032),(1467,8634058125027780444298),(1468,8966135548799832473746),(1469,1094498968963571890),(1470,73450582456316567458594962),(1471,8043748777478558138458),(1472,1040455772025569414),(1473,127008023109782),(1474,886399526425369468378483572770),(1475,6789122481387425939603),(1476,111225898279992691517685777),(1477,576504185160458262),(1478,1089994819513278671),(1479,1008921229388415025),(1480,13208386729564038815782),(1481,12617969311018801094687),(1482,1878064824006098994),(1483,576512432571498534),(1484,1085496717980573866),(1485,8265078190510522507295),(1486,1657386792527921249),(1487,1121530461661241528),(1488,1089970077414260850),(1489,120410952876179),(1490,11437499272096421175334),(1491,837768498281513018),(1492,1058466322848481478),(1493,810742502202261534),(1494,136355885498548),(1495,136355684122804),(1496,1094503917571063974),(1497,1094503917638443174),(1498,119861130453138),(1499,129207784399021),(1500,8855364983771751915550),(1501,118211594559689),(1502,9150566928848098377817),(1503,132506923630768),(1504,12322906976431257542726),(1505,101716973584541),(1506,2028466291749516073564784185065478),(1507,99516541018265),(1508,7933045807683017572498),(1509,1121528809910419486),(1510,16711852201),(1511,932325396946477086),(1512,1657391190910009447),(1513,13577348635934797389872),(1514,129207314800782),(1515,1085494518957547689),(1516,8892141388778314014750),(1517,7416311777694326096017),(1518,6510280729),(1519,1121528814205984944),(1520,13423067166),(1521,136905372598441),(1522,1121528812326559913),(1523,111829881547431942942285874),(1524,599232500292500700848365093064),(1525,136905507037415),(1526,1630362445917470779),(1527,136902688170168),(1528,1085497268072161425),(1529,1121514518809747640),(1530,12281397278),(1531,8855364996965891448886),(1532,7674777867757640941713),(1533,7711662360793385787407),(1534,828750302635163671),(1535,6789217058629136621704),(1536,927841589400092687),(1537,14698332214),(1538,102266795638815),(1539,716156463526002742),(1540,1121528814205788361),(1541,13208337187767973437495),(1542,981899631557959818),(1543,599232500292500697545736077446),(1544,9150666051479267508390),(1545,1062978719843827884),(1546,7711644334306893152404),(1547,1085481323139948679),(1548,9150639029324163661929),(1549,9150666047630171045977),(1550,8671005660219421343883),(1551,1053967122072944819),(1552,13355924648408021327914),(1553,128103306305670),(1554,13651113095330339184727),(1555,136355684163757),(1556,124806650757288),(1557,98967590600871),(1558,113643749955257346237980728),(1559,1099011914909573335),(1560,133605361377415),(1561,927825091356794911),(1562,136903225057464),(1563,7932924197298468274200),(1564,1080950781651591198),(1565,8486430102296889712670),(1566,11437499272096421175318),(1567,4722776353871411855374),(1568,70730204155700337332338718),(1569,968361341193633816),(1570,1053941280395296874),(1571,98967590625448),(1572,927840490828922958),(1573,1035941176207327271),(1574,119857371906107),(1575,9187564043226314096808),(1576,136905507012792),(1577,297139463225707137219013705794),(1578,72846488553444473883279498),(1579,136905037258937),(1580,963870386016215063),(1581,1053944579600334891),(1582,544988887534665760),(1583,8929233021562958790688),(1584,9150593969141250998304),(1585,98967590600860),(1586,1008905284121591904),(1587,4464548966684519170080),(1589,1044962121572991159),(1590,7896044219949998620695),(1591,8486186851288941322263),(1592,1035926881885814886),(1593,38219077798237607465094493431413473312),(1594,1117019163639873575),(1595,1053962172055666794),(1596,1089957978893410363),(1597,1085495067438088337),(1598,1094495120404390089),(1599,11437373169657520111647),(1600,968389380619190406),(1601,14430126103),(1602,27112939559),(1603,134705208270977),(1604,1008926169741352991),(1605,1008919572671356943),(1606,2914801757321091604502),(1607,4722789852023024173073),(1608,508960089508872224),(1609,91282533493058972573630478),(1610,22199176751285866554564172240547257800533922504736),(1611,16644964481),(1612,8855373998671816433806),(1613,1035914785915191329),(1614,544987235649716256),(1615,9187406391946964574286),(1616,118211594313875),(1618,123709018071193),(1619,963857187447382031),(1620,11143175551487534563366),(1621,299611716231621604707718938658),(1622,936862535235256395),(1623,1040445877024596103),(1624,1914089222441812010),(1625,8523413693231168536719),(1626,113813010571345),(1627,133605092925618),(1628,1121530463808970936),(1629,129206509478058),(1630,123705796829329),(1631,117653515804703),(1632,100948885029553636389298190),(1633,8966135553199758000274),(1634,1360130521396756497),(1635,123709286514833),(1636,14351864157160289329175),(1637,136351656935481),(1638,87971467567251),(1639,113652751997893262736949304),(1640,123708950945945),(1641,8302021239699354034383),(1642,13872496542763753201720),(1643,136905507037357),(1644,1630427866926506043),(1645,8670987648569691422859),(1646,108816532174566936611143718),(1647,136904701452472),(1648,1121523315037012152),(1649,93702893101279751723859999),(1650,14351864159359312584710),(1651,3689646084755191750662),(1652,13577348635934461796369),(1653,1396217599444312102),(1654,127558852329543),(1655,16175169712),(1656,1085494517279621265),(1657,936862535571259531),(1658,1121531013564604623),(1659,916111901088998416896095567906),(1660,950361788171845811),(1661,75264229273503114548084790),(1662,1540348726613663766),(1663,132506923434160),(1664,7896026205551489114135),(1665,3689646071011094970383),(1666,1085495068646301872),(1667,15101247574),(1668,129206173704365),(1669,13208332681419566997559),(1670,6752197464743073595478),(1671,1121529913650340019),(1672,9187527987483609186358),(1673,1049431081818857606),(1674,14942272563556993196047),(1675,1121528812259319953),(1676,85772108693537),(1677,10551960991959693385750),(1678,136905573703833),(1679,16711590041),(1680,9187573047676253159636),(1681,1058470171474780360),(1682,14462706763836066160646),(1683,136349911294007),(1684,1085466478256726161),(1685,1116992772810154000),(1686,130304208887976),(1687,93700606493217119598936114),(1688,1053962168162705475),(1689,247617327407619549125874827298),(1690,3689740664197066539031),(1691,119859250954271),(1692,981886983012081680),(1693,86445796863617575390797846),(1694,1523770),(1695,1008926175781453855),(1696,166030215610382),(1697,136905372786872),(1698,1121529913650086056),(1699,8892262983769363980430),(1700,12027736552154121953286),(1701,7674750854956036858001),(1702,55617266144289887205113992),(1703,1117012562408857631),(1704,13825065018),(1705,1085494517749383337),(1706,16107659376),(1707,544997683627483168),(1708,193138594659056679163395170310),(1709,85771571437601),(1710,6752197464743073595422),(1711,136905506594969),(1712,13872496536165609562167),(1713,13208332681419566997542),(1714,16175161520),(1715,166035852705830),(1716,1117005969499996217),(1717,117108727062681),(1718,1080962878159519856),(1719,111829881506892948957519927),(1720,981834202427785288),(1721,7674750846159474008206),(1722,14942272563558670942214),(1723,2028481148239060909712999339802630),(1724,136905037234403),(1725,1121528813870252237),(1726,98967926169768),(1727,13208386729564038815799),(1728,981897980947972174),(1729,1008893188419747873),(1731,1080992565912535083),(1732,927843788423381007),(1733,119859250970780),(1734,1116978476005138519),(1735,128654740119690),(1736,1117012566838542367),(1737,1008926175781961824),(1738,1080947480969617441),(1739,86871619936289),(1740,9150675064176684843194),(1741,133605092483219),(1742,4722803383716385390617),(1743,1080966172667240479),(1744,8855473044873370263623),(1745,9150512885652569923662),(1746,1080983764853022751),(1747,1080983769819512863),(1748,1085496712611577990),(1749,5801308950768048777618012655312918),(1750,981897980947316767),(1751,16711606453),(1752,1008919576832491553),(1753,8670987648569691291786),(1754,9187573047673702678696),(1755,1085496717980680364),(1756,8671005666816961405067),(1757,38689795628729638756933664),(1758,9039994594235728453839),(1759,1058470170803527819),(1760,38690090848697360352739384),(1761,8560244127685135614088),(1762,7600743167640612773912),(1763,99517816111261),(1764,123705595469969),(1765,126457193234599),(1766,8671010166567827783815),(1767,1040455771018895529),(1768,8855401009271242760281),(1769,7896044216647773003834),(1770,9150269686874108518416),(1771,72544183090852946040463403),(1773,9150593984536695742522),(1774,981871590654828574),(1775,64078972100324597892792456),(1776,166033839439910),(1777,837753100084658209),(1779,8671005660219421368459),(1780,1053965468711075873),(1781,932331444797317259),(1782,38690090848694061817782304),(1783,1008919575892967457),(1784,981863890114265121),(1785,6789226064178855436433),(1786,1080952431926517872),(1787,16107921520),(1788,131953878499359),(1789,131953677172766),(1790,1053965467771551777),(1791,981871586695659553),(1793,85772107784223),(1794,1035914782559707169),(1795,5829828728713110102049),(1797,136349978919002),(1798,16644792440),(1799,203417369329699),(1800,7674638254519522304142),(1801,1053965468308422689),(1802,132506251944093),(1803,1121529914053157045),(1804,9150670554528199868616),(1805,1008926173902356513),(1806,132506923409581),(1807,1040449725651320915),(1810,2312442312143882537840047381143570),(1811,102266997989527),(1812,9187577560622601789650),(1814,1085494518219407561),(1815,8633778858412791709775),(1817,8634058096985334497359),(1820,123709689151547),(1821,123708548259985),(1822,136353267327054),(1823,16644276353),(1824,136354072633434),(1825,16644841601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567062,get4 s2567062 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567062 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12de25d8a730521 0x2ffa3fcc40f0822 0x89c37a8a6b8076 0x21446cb880f0332) (w 0x11a426185410a06 0x299c22189af0556 0x2bca113c4290252 0x286c09282cb1342)) (q (w 0x28bc09483c50782 0x49a4d7c4110852 0x35c0bf825f1ace 0x1f246ca87531a5e) (w 0x12cc3f189c30fae 0x19346cd8429135e 0x151c2df85710ae6 0x89c0948a0304d6))) (q (q (w 0xc5c20c87f9143e 0x97e05a82ad0246 0x136425982751265 0x11b4326866d0cae) (w 0x1c3c3858bb90ae6 0x38142148db1026a 0x4a4501825f016a 0x10643fc8a1f044e)) (q (w 0x48e1568123062e 0x109c28182291239 0xb444ae8445086e 0x14d42ce888d0902) (w 0xe9438e42278a1e 0x89c287825f9c52 0x28fc38e42ad8246 0x89c28782ad088a)))) (q (q (q (w 0xe3c34a42ad8246 0x257422289c50a06 0x95c1568a1f0902 0x48c28785350b3a) (w 0x10dc0908c4c855b 0x14d444682d112ba 0xe94287871d0a1e 0x4845e1824e862f)) (q (w 0x325220cca3701d2 0x32443d544278aa6 0x8d442084270f06 0x365c1258d44884f) (w 0x257420c84271082 0x104450f8485059a 0x2fac4e28317081a 0x14d44c9859d055a))) (q (q (w 0x2e02091c1230a1e 0xaac53183c9005e 0x2cb424842ad8886 0x173c39b43178976) (w 0x2d0c13b441995c6 0x195e70186d2884f 0x1a5a34ace2f0dbd 0x277a39bc6a702fe)) (q (w 0x32845e447e3867a 0x1f8e05a87e28ff3 0x21060f081e3174d 0xdf2499c37113ad) (w 0x389421749af87b6 0x17bc30b83ed0636 0x161c2c585850c1e 0xdc43084587816a))))) (q (q (q (q (w 0x184605a83c50792 0x26b207ec0fd01f5 0x4cc3f149ad83b6 0x260e11c89828fc7) (w 0x1c1a4ebc3a5137d 0x8744efc17f18de 0x2d4342856b102a 0x1f240bf87529407)) (q (w 0x13644c18650945f 0x34f2328c46d03b6 0x26047164a378246 0x1a9a539c405111a) (w 0x1a12541c0b50e5e 0x22542d94685816a 0x2334501489583b2 0x28ca34ac4450d2a))) (q (q (w 0x2a428183c90a82 0x15ac42d822103da 0x38ec541868502fe 0x21d409484450d2a) (w 0x229c68d46958472 0x225435048a7816a 0x229c05886c31c76 0x1c043d3805b02fe)) (q (w 0x21d409482390d2a 0x223436f82690de2 0x1b6471f8a3714e6 0xdc464b8e328d2b) (w 0x1b7c202840914aa 0x2a453748958d2a 0x151c1e285070b7e 0x233605a8a1906e2)))) (q (q (q (w 0x52e1b2814b086d 0x111411c88cd0dd5 0x1a543718c970de2 0xd9636c88950dbe) (w 0x43c1998337135d 0x1b9450c8c5d1032 0xec437386eb0da6 0x1bc405a826909d6)) (q (w 0x28dc13488e711be 0xd9637186df06ca 0xa4234ac26911cd 0x173c51f8409055a) (w 0x102425b45cf8886 0x260c2e44895880a 0x11b43a28c4b0b86 0x11b44c149af8f12))) (q (q (w 0x1724374817f1407 0x1bb437882390b86 0xd942e78895192e 0x9a436948958db2) (w 0x101421b835f115e 0xd7e51b88950252 0x1e446b489af0f19 0x17240bf8982912b)) (q (w 0x32442e187b30fea 0x1bb437889af8472 0x26b252ac8df112a 0x1d2c3a7875308da) (w 0x225452a8757135b 0x173c4eb84130832 0xd7c57188df06ca 0xd7e1af8a370d2a)))))) (q (q (q (q (q (w 0x355c1988e2d0f19 0x2d43c2879118ba 0x229c1b88c8286cb 0x1ed445e87031432) (w 0x45220cc8df0f46 0x57402d80590112 0x73c0e9885b0442 0x9dc2e385a50b6a)) (q (w 0x229a08acd310472 0x33c434883c90152 0x8e408a81d703b2 0xaac23e846702f6) (w 0x218442286d0839f 0x33c40f18587031e 0x16c33786af021e 0x1ebc3e9870f05ba))) (q (q (w 0x5ec20c81cf0f8a 0xec4134847d08ce 0xaac46f812309d6 0x355c3db41cf86ca) (w 0x286220cc0b50f76 0x32443d587cf144a 0x2a343eb45878472 0x73c20c85870d2b)) (q (w 0xaac20688df06ca 0x2d451b835f143e 0x287c1b389b8839f 0x10343a5866f0d2e) (w 0xd946f6875286cb 0x1d5c3a5875105ba 0x237c0e787490e8a 0x73e05a835f081a)))) (q (q (q (w 0xd963d188cd0f69 0x1b2c2c3c14d1a95 0x2a405886a910ba 0x45445381d703b2) (w 0x8e438487c702fe 0x21742c386c290c3 0x76405480b10d42 0x5fc08a88a703ae)) (q (w 0x218446687a70e02 0x237c091823904d2 0x4562228a1f081a 0x27142a08d2909d1) (w 0xcc435785010a0e 0x2864545866f06e2 0x1ebc3e987bb05ba 0x237c0918d51022a))) (q (q (w 0x1114538835f081a 0x45605a8a37039e 0x1f3a091c8df1129 0x8e44d787ab119a) (w 0x48c20c8695088a 0xd7c20688df022a 0x1bda08ac0b5039e 0xf6c5a2837d021e)) (q (w 0x317440c83c50666 0x1d2c3a88a1906e2 0x1d243a287570e9a 0x237c27583b1022a) (w 0xd7c50f82bf081a 0x15b46974115816a 0x98c31381ed087e 0x188c14981b50aca))))) (q (q (q (q (w 0x1b341c788450792 0x2c405f80b9078a 0x1c2c0bf88a70152 0x26bc39a877b0f92) (w 0x48e24a84eb0472 0x76c575805b1181 0x1f5c3dd8c750e1e 0x73c09189ac839f)) (q (w 0x12dc156889504d2 0x237c2078411022a 0xd7c51b8a1f081a 0x1ed470f8a18822b) (w 0x387c62041238f46 0x48e6d88123026a 0x73e3dd81350e1d 0xdf63a581350ded))) (q (q (w 0x237c20784110245 0x103408a8a3704d2 0x2334384412386be 0x11141b281351bfe) (w 0x8e46d888df0246 0x28dc13481cf06fa 0x48e1af840d022a 0x76c02d8a031161)) (q (w 0x1ecc3db870302fe 0x1c2c0bf865086cb 0xd9409a8e051772 0xdf409184b7055a) (w 0x4541348db1039e 0x28dc2078411143e 0x4561af840d11be 0x45428789d70e39)))) (q (q (q (w 0x30a46da412395c6 0x89c12f8122855b 0x2752091c1150a1e 0x14d44e28d0f1582) (w 0x27b42e7850f146e 0x2572091c1150246 0x1674222891d01fa 0x3f628785350902)) (q (w 0x128c61481fd04c5 0x122c07e89ed0986 0x48c4ea8a1f0a1e 0x275207eca37022a) (w 0x99c51b4115861e 0x22bc36940fd81fa 0x26fc4eb8be88247 0x2d408f422781fa))) (q (q (w 0x97e05a83b6823f 0x10ba1afc0b50865 0x2d44214365816a 0xfb605a83ec876f) (w 0x10b2217c0b50861 0x2d41dd442d816a 0xef605a83bc8777 0x21521dcc0b50771)) (q (w 0x2d418d4431816a 0xc7605a831c8637 0xc7a18cc0b50631 0x2d42c7431f816a) (w 0x122e05a883a8867 0x22b225bc0b51009 0x2d440c456d816a 0x163e05a88148b0f))))))) (q (q (q (q (q (q (w 0x15ca2e7c0b51365 0x2d440b4573816a 0x151e05a85468c4f 0x20da328c0b50d05) (w 0x2d43434683816a 0x1a5605a89a88d0f 0x2b62402c0b51491 0x2d440d4815816a)) (q (w 0x206605a8b5a902f 0x2a82252c0b50949 0x2d42c1481b816a 0xf7e05a83de8b07) (w 0x21ea41bc0b51515 0x2d4639483b816a 0x215605a8c9c9087 0x3172430c0b518cd))) (q (q (w 0x2d42b7487b816a 0x225605a8b968adf 0x278a456c0b51165 0x2d464748af816a) (w 0x22ce05a8d9c9163 0x3702466c0b51aad 0x2d466049a9816a 0x20a605a8828935b)) (q (w 0x36aa4d7c0b51a75 0x2d467e49b3816a 0x278e05a8b069373 0x1cba0fdc0b503f5) (w 0x2d43f7472f816a 0x280e05a8dba8fdf 0x194a512c0b51639 0x2d468d4653816a)))) (q (q (q (w 0x186605a8618946f 0x1bba05ac0b50a4d 0x66c5d04527881a 0x295630383ba9493) (w 0x29be62c8d010ded 0x1d02112c22510c5 0x25ac27448439086 0x25ae45483bc90c7)) (q (w 0x14d2541c2990779 0x149c545c50f11a2 0x2a860048bc8951b 0x107616e841d0f35) (w 0xcac15e8aa105f9 0x329c34f42bd865a 0x2a86028811e8d3f 0x47a560c47709b1))) (q (q (w 0xf8c2ed4ad9809e 0x8441274b0787ba 0x2d6e439835e963b 0xcb25cbcced0639) (w 0xbc430a4bc380c2 0x35aa620c32b11e2 0x185c2174c5d829a 0x3ac59d4c678682)) (q (w 0x14e42428acc81d7 0x16c18e4acd8a7a 0x8cc133889e9677 0xccc217489f8a72) (w 0x31be46c831c98d3 0x2922639c95d091d 0x240774a49837e 0x43c3d64c838006))))) (q (q (q (q (w 0x21c00c890c991f 0x20cc2b8811f03a6 0x327624284e6992b 0x62423f824514b5) (w 0x296e28c89d08313 0x2692650c8cb085d 0x9520e1c9eb0386 0x6ac3ef4b5b96b6)) (q (w 0x227c0cc8c729947 0x227e12483c50a7a 0x151c653c2731279 0x33060428127009a) (w 0x154c39c877d0f86 0x1c34094826b0eaa 0x17c30a4ced826a 0xd8403d4cfd80c6))) (q (q (w 0x33b467e81269a03 0x4d4386813d0d5a 0x14f43ec4ced8252 0x11ac4bf82350472) (w 0x37ac3c7833b09b2 0x151c2b985bf0c9a 0x154c39c877d0f86 0x185409e86ad0152)) (q (w 0x4ec36780cd01a6 0x76c37781350e1a 0x28c680497f8faa 0x1dac4bf811701f2) (w 0x33b40668cfd04d2 0x1bbc356826b0eaa 0x4ec09e870d0d9e 0x10b207cc129026a)))) (q (q (q (w 0x152c1e9868310e2 0x3e420687b892ff 0x18403d40f98dde 0x33f60a58b4e99db) (w 0x18263048833023d 0x170c2e6887106c9 0x49a680c54d047a 0x232c18e4d0f80ce)) (q (w 0x22ca465c33b06be 0x7743f54d1b8a9e 0x2d565aa832e8fd7 0x1806300860f07d9) (w 0xd7454d847f1c31 0x2ac2145c28b051e 0x2cdc29c435d8912 0x12265e5870e88ff))) (q (q (w 0x27ea307c43b0fa5 0xc1c17c49fb8876 0x1446378aa09537 0xc1c4b0815680a3) (w 0x154c63249618822 0x22042a9883e9543 0x220c1cc8bc904ce 0x1b438c4ab187fe)) (q (w 0x20ac558800918df 0x1d2c11b85b89563 0x154c362826b04d2 0x24c42088a811562) (w 0x10455081bf12c2 0x111c643882b0522 0x14e44908485090e 0x234c2ce853d1a86)))))) (q (q (q (q (q (w 0x10844c6404183ae 0x2b6c5928959054a 0x20ac1fb8409111a 0x2e32210c8df06ae) (w 0x2a822dcc3f71516 0x25862638535190e 0x1382545cc09090a 0x2a2c14884c518ae)) (q (w 0x10449085b90336 0x121451c40418842 0x248402084e709ca 0x154431140418842) (w 0x20ac1968327008e 0x2a2e1e083c90132 0x2ac62a985510f6d 0x258c558834b1515))) (q (q (w 0x325a020c0411562 0x21f24b1c28d1512 0x10842dc887d943e 0x106020828d12c6) (w 0x1f62210c54d0ed9 0x390c46f45b98a9a 0x6fc56e81ba92c7 0x101420488850377)) (q (w 0x137c4bd8920910b 0x6ee4b181bb03d2 0x21f2544c8871561 0x2a24545c35706a6) (w 0x2c962a987b29513 0x131424282fd1381 0x269427284e715ba 0x325e2a887d4971b)))) (q (q (q (w 0x1eaa694c53512c5 0x34c62a8879d06ea 0x27741de8019141d 0x198c411860708be) (w 0x1f2421d84f10cc2 0x1cd43bd87c10f9e 0x142469885510f3a 0x21446b8c971a52)) (q (w 0x27044a18165057e 0x263417e8293137a 0x2ac4204852115ba 0x258c0dd8a89171a) (w 0x154437642bf8082 0x198648f898c89e3 0x2e345588409057e 0x258c02081bb1512))) (q (q (w 0x2ac420684f08377 0xa444f589d8857f 0x258c5658c091242 0x6ec15f84bb0082) (w 0x198e2a987b48377 0x139c26284851401 0x276667f84e5134a 0x27764ec84dd18ad)) (q (w 0x1044ee896109c1 0x25864b18a8b17ca 0x2806604848515a9 0x25864b18961111a) (w 0x14f2507c5530e95 0x24c456f4acb89ba 0x27ac4e0844713fe 0x25842ce8acb1812))))) (q (q (q (q (w 0x258c0208a8b13b2 0x1da2020c2bf0376 0x280445b41bb83e2 0x25841fb8ab092c3) (w 0x2806125853e9383 0x102545c5530f71 0xee2020c9631382 0x51471f48a99152)) (q (w 0x11fa0a2c111119e 0x13940f08aa1190e 0x1045588d171512 0x98c136447f91be) (w 0x1f403389f1119f 0x268c26e82430412 0x263429a85391a3e 0x131425d85411542))) (q (q (w 0x2a244b0847f098e 0x237c0208ab11a2e 0x28cc03b832c88ff 0x8dc2db49a389ca) (w 0x1e9c3a487a90ebe 0x134c3b987a50d86 0x2a345e58a9f18b2 0x13340c989630a42)) (q (w 0xa94149814b1c76 0x2c19582d9054e 0x34140f1807716ee 0x102425d898d059a) (w 0xfdc43a89a3098e 0x104544847f111a 0x16e426988d48b6f 0x7f453785351c82)))) (q (q (q (w 0x2c2db826304ce 0x1dc1958b7705b2 0xb34682888503c6 0x15044c68293054a) (w 0x52c4d184c70976 0x10444688751c76 0x2a2423f840907ee 0x10623f840d09e2)) (q (w 0x11fe02085530f09 0x169a25cc6450971 0x1a8a269c17f03e2 0x11fc02984f18aa6) (w 0x16de42a86ae8b4f 0x1d4a2dcc3750c01 0x15443c6460184d6 0x52c44645518082))) (q (q (w 0x9ac0ca818e8297 0xb441658467186a 0x1460598050910b 0x40a037c06f024d) (w 0x150443148d5814e 0x10ec0bf8b6c90c7 0x283c3318b25046e 0x14d24c6c5530d8a)) (q (w 0x27c64e889c1938a 0x1082544c8751119 0x237c544814504d2 0x14cc4314145857e) (w 0x146428d88d31302 0x14ce68387948843 0x218e4df8b2d13d5 0x234e5368a291319)))))))) (q (q (q (q (q (q (q (w 0xf0414984eb10c6 0x1044f884210152 0x218e1e280e91436 0xf0414984eb11a5) (w 0x27c421083c50152 0x3a44318a390082 0x27c450d83c50a32 0x1041ba81450a66)) (q (w 0x14ce1f48371057e 0x3874256800905f1 0x12ec4328269044a 0x141422282090dea) (w 0x143c280848708f6 0x2a34545859d11ae 0x14cc0a282258082 0x51615f837107d2))) (q (q (w 0x14ce46f83f71c81 0x51420683f70dc5 0x321c59b853e91a7 0xafc2428aa6931b) (w 0x2c9421d84d29473 0x11243318a9d0356 0x17b418d44d39516 0x10e416c85ed89e6)) (q (w 0x14242698931095a 0x2a840df85430b4e 0xd9c0eb81f11472 0x259c51a8a0f0662) (w 0x235c545888104d6 0x220c45b8485131a 0xafc0a2853311a6 0x22dc2428ad504d2)))) (q (q (q (w 0x51429988d31106 0x10e42f64145857e 0x24c428481f10b4e 0x9a40df85431102) (w 0xd9c5078a391542 0x2c044c6826b0662 0x235c54584bb10ce 0x237c15f88b7090a)) (q (w 0x20ea299c3f105b2 0xcc41b381d70b4e 0x22040d58967146a 0xb6415f88df116e) (w 0x9a4299866307e2 0xafc45b848515aa 0xfec148453391be 0x150429a88de8b4f))) (q (q (w 0x20ee24288b68bdb 0x17b646f82bf0bda 0x134a41dc83b11bd 0x28d450781d71a12) (w 0xfbc2a1850904d6 0x220446f88d7116e 0x22dc5538a3489a7 0x237c4c684d31542)) (q (w 0xafc29985ed1076 0x28cc59644d384d2 0xe4c299ca2709c2 0xafc46f88d7074a) (w 0x2fa41c945ed89a6 0x121423d83a513aa 0x237c15f80410bda 0x12144a845ed89a6))))) (q (q (q (q (w 0x197a41dc8df057e 0x2a2c16e843b12de 0xe4a440c8df11ae 0x296c23182910556) (w 0x235c2248881164a 0x131425d86631076 0x51415f85ed0966 0xe4e269888311be)) (q (w 0x17b625d84491539 0x66c224826b151d 0x17b45ef847b0a7a 0x134c1c9822509d6) (w 0x221241dc2bf11be 0x12b45968a9b0006 0x66c55081bf1076 0x14f42f689eb17be))) (q (q (w 0x1044e8847b0a36 0x237c1c9822509d6 0x284241dc2bf09a6 0x221602084a9060e) (w 0x1e54284894b13f5 0xb7421d88630d2a 0x220c0a288850cc6 0x13ac41d8447164a)) (q (w 0x134c46f8393044a 0x27c43ca4863857e 0x18fc31684590532 0x197c24c846b0a12) (w 0x198c16e843b1102 0x2c9443184b30976 0x220c1c982251076 0xafc02088df09a6)))) (q (q (q (w 0x234456a4145828a 0xe4e0a282bf044b 0x25ec269c98109c1 0xe4e15f81450726) (w 0xe4a31fc98113d5 0xe4e15f814511a2 0x197e2a0893b1119 0x5160a283931c85)) (q (w 0x22341c9c4c712cd 0xafc21a805b0912 0x2a244b18521028a 0x16c43b4435857e) (w 0x134a21ac145086a 0x223424285350a82 0xd8464e44d3880a 0x2cc4148483b916e))) (q (q (w 0x258c15f83ff07f6 0x30c42e879490c7 0x21dc0bf88a70152 0x258c61a8235028a) (w 0x14614c80509103 0x258c15f848509c5 0x8b45b388ce91a3 0x233e1e483c10132)) (q (w 0x30c59288911919 0x22060a288771102 0x21e423380511649 0x220450782490456) (w 0x66c55788cf0f2a 0x14d42a088d103ae 0xd9c16584f1186a 0x121446b88630662)))))) (q (q (q (q (q (w 0xfec43b88e70522 0xafc1fb83ff0806 0x21e2028c963028a 0x2c42278c877025a) (w 0x2aa42244863890e 0x21de24388d71392 0x89c29e8a7d15f9 0x21e643b848711ae)) (q (w 0xc6c20e84211105 0xcc408f858b0bde 0x66c12684e914de 0x2aa44c9853d0a82) (w 0x2f2c5528487086a 0x21e443b814502e6 0x10415f896300a2 0xafc43184f0883b))) (q (q (w 0x2a2420e8963028a 0x51615f841d0252 0xafc694848510f9 0xdd43ca441d92c6) (w 0x10e416c8695144e 0x2efc4428a331a12 0x146428480511106 0x51428d8aa10a82)) (q (w 0x121420e850f1516 0x108615f896310fa 0x1a541ba85330f29 0x142454e8b250876) (w 0x121454585410a32 0x143c22482bf10fa 0x198c16e8963083a 0x14602888830842)))) (q (q (q (w 0x144242836309c1 0x107615f84c712c6 0x107620e888d00a1 0xafc4b1822500a1) (w 0xafe52d863e844b 0x8942068ad118c5 0x258c0288145083a 0x38f4269847e80a3)) (q (w 0x10602885510082 0x9542e68871085d 0xcc434e87851bde 0x131c0e184c9057e) (w 0x21dc52d80411892 0x350c11a89d10a36 0x131454c829080a3 0x24840e189eb1852))) (q (q (w 0x296c43b851b00a2 0x15cc53a405193a2 0x116433d8498828b 0x1a14328862d0c7a) (w 0x31c44628ba10876 0x12ec61486f5188a 0x11ac02084b3098e 0x2132112cb2f090e)) (q (w 0x99c1968ba7009a 0x11640bf829319f6 0x1a142b8862d08b6 0x10ec23580410a8e) (w 0x30a437a88c51742 0x311c63889310cd6 0x30a4006800b000e 0x75c5978487099a))))) (q (q (q (q (w 0x286a20ec22509ca 0x146429c824f074a 0x27fc174826b0522 0x31da210c0690656) (w 0x98c44986db109a 0xffc025804d0d0e 0xa4450f843585d2 0x81433e85390a32)) (q (w 0x111c49881d70082 0x108427281bf13aa 0x12142438225083a 0x81c21a447f965e) (w 0x14641488a1f04ce 0x14e221ac9d50082 0x75c23f84350cfa 0x6fc4ea84471262))) (q (q (w 0x10740b7842109ca 0x2cbc2428487044a 0xa441358c6e8843 0x2424285430a32) (w 0x1d944568740886b 0x1c64148447f9926 0x11fc02685430a32 0x121402086871126)) (q (w 0x784210843503ae 0x27542238931165e 0x894272841d037e 0x9a46378290886b) (w 0x2421a85430a32 0x78459784850842 0x1076112841d09ca 0x146414883071379)))) (q (q (q (w 0x107459784850a86 0x1342194225844a 0x1045e58657057a 0x2bcc12a868e857b) (w 0x49403e85730b8e 0x27641e280a9057a 0x258450f888d074a 0x90c11a81770082)) (q (w 0xa4426e851b0a72 0x308c25d8485098a 0x2cdc59782251a3e 0x14e445b89dd1056) (w 0x2cbc24282250a36 0xaf61ba83bc844b 0x2cb2112c0510449 0x10766318353098e))) (q (q (w 0x89420e8353143d 0x10745e68920883b 0x26d4568441d844a 0x896112841d0a36) (w 0x1cba20ec4bb1659 0x287c36f4421826e 0x1a7221ac535090a 0x288a210c4c90842)) (q (w 0x6ac5f6849f0602 0x108223fc6510c7a 0x36bc62484350a32 0x2c1c5ee4421954a) (w 0x15a43b7888d0f0a 0xa4417f87870e36 0x8d429e84850a32 0x89402084350842))))))) (q (q (q (q (q (q (w 0x1c6c23f875a8843 0x1e2c133878f0876 0x14f424282911c3a 0x133421086bf0492) (w 0x2a946d78c490f12 0x14421a850f0a32 0xf1a210c2250082 0x11ac149853d19d6)) (q (w 0x1e04625845b094a 0x1a14316856b0f12 0x104284881b06e2 0x1e3c210874500a2) (w 0x24bc3c143c7844a 0x206c1e38375086b 0x8943c780410a12 0x11ac625845a878f))) (q (q (w 0x18b43c483c70a6a 0x89402884210d0a 0x2aec64f43c78082 0x10842ce850f123a) (w 0x10ec1e34421844a 0x125422284210f1e 0xf1e02882250f12 0x12a4024892f1535)) (q (w 0xf1c3c584bb1262 0x1e2c25d8d79044a 0x1460288225078e 0xf1e058812d1145) (w 0x10864e782cb08c5 0x135a23fc8ef0d0d 0x23bc429448783be 0xef2278c687028a)))) (q (q (q (w 0x2e5432845338c0e 0x18fe1ad84e48aa3 0x1bfa331c0350105 0x19ee65f819304d2) (w 0x2d3a33ec97d0d0d 0x95c38f469590ea 0x8d464847198e8e 0x1d1e1d680a68e3f)) (q (w 0x14d23c0c28d11a9 0x5dc0f3479588c2 0x2c7429e41e782ea 0x190434348538a6a) (w 0x21f60e5822090f3 0x812440c1491111 0xd14217409b8136 0x221671d888c9107))) (q (q (w 0x224611080890ac5 0x1a52451c33b06bd 0x85c66e414f829e 0x23462f88682919f) (w 0x13840eb846b1015 0x21dc5d7480b89ca 0x112422381750976 0x2356137821c91a7)) (q (w 0x19f246fc0670659 0x103436c467d85ba 0x26741c88a06923b 0xc9c1978b7507e2) (w 0x258644986869297 0x74c0ea8dd71135 0x14ec46d826312c2 0x26740bd818f032a))))) (q (q (q (q (w 0x307c27c835305a2 0xfcc5a38b7507e2 0xc02280611702 0xcbc02683271296) (w 0xf341e885da87e7 0x171c33685f691b7 0xce419a85da8bef 0xa6452a8682866b)) (q (w 0x174e2e9825e8673 0x10fe21f818108bd 0x1d401080ff007d 0xb5c233832d032a) (w 0x120415384370a7a 0xfe02086508043 0x127a03ac5b91409 0x1e4c38040ff90f2))) (q (q (w 0x1db22dcca050776 0x131c47647938472 0x23343ea487982e6 0x252e135875501f2) (w 0x11ac2738331085d 0x185c0b58665199e 0x1a140eb8573100e 0x3e439c87c310aa)) (q (w 0x9ac3aa82390082 0x385437749619296 0x25843dc894b12c7 0x16448588d49297) (w 0x151c44a85ab0b7e 0x1f0c3be87d10356 0x22da3e8c17f0ed6 0x6fc70e82f91602)))) (q (q (q (w 0x24c46db84a90092 0x111c3e587d10976 0x104135875504d2 0x252c3ec80510622) (w 0xb6446489ac8fa3 0x12b43568a0d0b8e 0x75c524836104ee 0x138411a82110892)) (q (w 0x2a744e885ed09c6 0x1f4452d847b1a86 0x258c3dc80510622 0x252c3ec804101f2) (w 0x1f462078ce08bdb 0x1bbc11a8cdf143d 0x252c3ec8041028a 0x3e42f687d503b6))) (q (q (w 0x5fc12e88949193 0x1f540ed88c90f96 0x1d543b580410bda 0x31e42f6c26b04d2) (w 0x1dac37784030f5a 0x1f2e1778cda8ed7 0x2f6a01bc037020d 0x67c43348c9829a)) (q (w 0x76c26c48d599fe 0x258617787e89297 0x12da4b1c76304c9 0x34324bdc2370162) (w 0x168c0d6497d81b2 0x2536417894c931b 0x122a4d6c05b063d 0x146c29f49b5809e)))))) (q (q (q (q (q (w 0x8dc11049cf8496 0x27760988ad893b3 0x25ae061896b0849 0x365c362812d0e05) (w 0xaf614c82bc93f7 0x1eb44a3c9470f51 0xce447183b893ff 0x28360208682940f)) (q (w 0x2832507cdd10f6d 0xdd44ff4a3994aa 0x4ec6e244f589ea 0x29261d3839893ff) (w 0xbb42564a558a72 0x28dc46c89ac85db 0x29d602d870691b3 0x21420cfc19f00f1))) (q (q (w 0x1122545c12900f2 0x2a6e4c387f305e6 0xc72550c0030085 0xb1c23b4aa7867e) (w 0x90c2898cb89563 0x144e05b83ba8487 0xc1619783050659 0x1edc3ee848b0e05)) (q (w 0x6446e589d29577 0x13c6ea869e8323 0x274e61986fc8d3f 0x88a4a2c9450b85) (w 0xf4c1b24acb83f2 0x2b6602d8c9495ab 0x212a56ec28d116d 0xe2c0774afd80ca)))) (q (q (q (w 0x2f0c3f84b118722 0x2c9620188e6963b 0x7540e981db1b0d 0x2cc606c8d5c965f) (w 0x825a3c50f0a01 0x6c45cc402186a2 0x6260f1818896cf 0x228a441c54f1105)) (q (w 0x152c0fd48a38a9e 0x2db62a78c6683f7 0x25ea5c6c1531111 0x5cc550497b825a) (w 0x26ce08c89b29543 0x275a4f1c54f13c5 0x113423a49d7851a 0x1e06169878088eb))) (q (q (w 0x1a7a4a6c28d1299 0xc58e469f8232 0x22ce09788b2963b 0x268a329c5490ca5) (w 0xec42dc49a386b6 0x28962a98a248b73 0x202a4c1c54d1305 0xf94680454d8a9a)) (q (w 0x7ee29081fa9017 0x232a2a4c5491351 0x153c50148cb8a9e 0x4be0978d1a8a9f) (w 0x3ca44fc0dd113d 0x8e437b40938126 0x280e0618a829353 0x116a151c4570545))))) (q (q (q (q (w 0x1fa450f4a83889a 0x20bc5af47e981fa 0xac40018b6a972b 0x1aaa5b5c643130e) (w 0xb743af4b9980a6 0x2dd60238b74974f 0x154448784f511c5 0x238e713850489eb)) (q (w 0x1db25edcde30ec1 0x189a5eec6bb047a 0x8042834be58476 0xcf441b4be9871e) (w 0x26a43874c098266 0x1e4e3c98740983f 0x30ce3a982390fad 0x30b63838c2d0e1d))) (q (q (w 0x1c2c348823b0b05 0x1c1c37b870f0d66 0xb2c1b545838e06 0x138c27384c506c2) (w 0x311e0a685f889c7 0x1e32624cc8b0e05 0x27262bc70b00b6 0xa6412f409d81a2)) (q (w 0x31be0ec86a098cf 0x31e62548d2d0961 0x1d2643c26b10a1 0xcac19682d90526) (w 0x181c39983b880eb 0x32466d0878c9917 0x324e3a780c30e0d 0x1da264bcd5b0dc9)))) (q (q (q (w 0x9fc4f74c9d8676 0x327e68589ef82c2 0x97c5c989971925 0x265e12f8c3b0772) (w 0x32e6359823d0e1d 0x2562074c0e9186d 0x30de152892119e6 0x32fe1e98c310325)) (q (w 0x1bfc53783d90671 0x92429c4cdb8d66 0xa64061896c99bf 0x14c0ee88ae99c3) (w 0x1d4449687d299d7 0x33ce2068d8a925b 0x3406084820f0205 0x264a682c4811119))) (q (q (w 0xf642fb49938a1e 0xd76202835c9a0f 0x1a82686c2370d85 0x11b43534d1b8262) (w 0x264c1564d298d5e 0x121e19f84869a5b 0x1aca698c1db09ad 0x2c3a69dc70f07b2)) (q (w 0x20ac445832d008e 0x352e1528ac49a8b 0x35463dd813d0d5d 0x1cfa0f7c0bd03dd) (w 0x1b92640c3831902 0x1d926abc6b10276 0x1d426adc7670876 0xf4c40b49fd93fa))))))))) (q (q (q (q (q (q (q (q (w 0x359e0d5855e9abb 0xd926b5c0410a8d 0x17c418f4d798082 0x33fc46a81e49b0b) (w 0x27ec65e865691ab 0x208c5c24d878252 0x11b46bf4b858d0e 0x344e0d28d129b17)) (q (w 0x365635581310e15 0x4b4098814f0d19 0x368620e88669b3b 0xdae63e830b06d5) (w 0x4e619e8139102d 0x2da223fc47f09b1 0x32525b4c44f0602 0x1f26d5c1d9009e))) (q (q (w 0x75c0a2407d9b1e 0x1f0c61287969b1f 0x1e5e228844b0f4a 0x1c02612c3d304bd) (w 0x13d43284d1b9a36 0x1aac027870a89eb 0x36d64a481448ca3 0x36ee368812d0e1d)) (q (w 0x1fd26e0c3031071 0x76c23f86531c0a 0x1eda6e2c1cf0082 0x37146e5c70b026a) (w 0x347c2ce82069b8b 0xb9c1704dd1800a 0x375e6d585469bab 0x3641338dd10465)))) (q (q (q (w 0xebc1484dd18492 0xc140838c350a72 0xac12480d90322 0x940198187031a) (w 0x2cc5fa40259ba2 0x19419682930776 0x205c1db83310d32 0x1da435d87611ba6)) (q (w 0x181c01281930082 0xce1338a0d10e2 0x1584672826b0e05 0x443ba87b10e4e) (w 0x1acc5a588da820f 0x2db436386b50d7a 0x161c2b98a0f07aa 0x99c0c980110082))) (q (q (w 0xcc083826b004a 0x41e30383b88067 0x32f20c3c26b13f5 0x9ac679419182a2) (w 0x24521d7c26707ee 0xc4411243b78052 0xebc0758032922b 0x36ac6b54033922a)) (q (w 0xcc0128186941f 0x9046a64025875e 0x20bc05181028067 0xd413588e700f6) (w 0x3640948c8700ca 0x321e4908308875f 0x278a0e2c30f0389 0xebc0c349e383b6))))) (q (q (q (q (w 0xebe04c83f4830f 0xac444582af1751 0xba42f142af85de 0x2ea61e08acd074e) (w 0x48c47388850cad 0xe36030838c99e7 0x21826a6c1db0289 0x25aa278c1db09e2)) (q (w 0x30424b5c293009a 0x124a0d1c4650346 0x228a0d2c2d5034a 0x49a16ac5c310e6) (w 0xefc5bc449380be 0x30a44234dd19702 0xc1414848479856 0x37661588d449ba7))) (q (q (w 0x27944904de381fa 0x14e24f2c0fd1bc6 0xe0c28883c511c6 0x26fe5dd89be91c7) (w 0x374a5ddc1430925 0x374e4f483830562 0xfb23cac7950781 0x17ac5c44de38c26)) (q (w 0x2c7e58f842e8bd7 0x220e0ee88c11105 0x36ca460c34315c9 0x19045594ae58f96) (w 0x294a559c6870866 0xf8c6994b898a12 0xf762c3883707ba 0xf8e3aa82670ed5)))) (q (q (q (w 0xf722f6c5ed0e19 0x4ec3e1877d0e72 0x1f621eec0410d9e 0x1f542148c5f00a2) (w 0x10409d82371a9a 0xf761f186cf07ba 0x21c46348b070b0d 0xf945ad43e38d06)) (q (w 0x1cba367c13b047a 0x1cbe09b870d8082 0x1ee23b5c0410289 0x35ca1eec3dd0a4e) (w 0x5341fe8a85105e 0x1e3c02683dd0dde 0x1df42a38c9500b6 0x1f0c39c80f903b6))) (q (q (w 0x323c68143fd8082 0x1df42a38c9507fa 0x1043e180f903b6 0x28c37743fd8e72) (w 0x2bf45af829115ae 0x27dc1728c410c2a 0xcb4042810f0f5a 0xff43ea835b0656)) (q (w 0x3e40a2823507ba 0x8943ec47ad8082 0x21c421787b88fb3 0x10429380f90d06) (w 0x8e40fd875493ef 0x1e7c1f382b10566 0xf7429387b901ea 0xf9c56a87d887cf)))))) (q (q (q (q (q (w 0x1ee416283490506 0x21c43ea852701f2 0xd9418880410d06 0x1ee42aa85f50c16) (w 0xcb4341887100e2 0x5141fe87d506b6 0x151c3be8c9500aa 0x1f0c39c852701f2)) (q (w 0x5163d689f70082 0x1bba141c5fd06fd 0x1f541ee835b1c22 0x5160a281d707fa) (w 0x1bbc1a4c14d1999 0x184032861507ba 0x5343314145828a 0xa440e28ba086cb))) (q (q (w 0x20c022803b0072 0xd841b2861500fe 0x53404f80a30142 0x2844648a1e8143) (w 0x2a41fe87d507ba 0x1df464a81d71716 0x16c3e187390a8e 0x10407c81450f1e)) (q (w 0x328418d40a18dde 0x375a0a2c3f105b2 0x1043e1877d0e72 0x28605086ad01f2) (w 0x314a07ccc2711a9 0x17b20e2c2c90a52 0x8ec11040a18142 0xdfe1ec851286cb)))) (q (q (q (w 0x153c19d83b50639 0x70c23d8420876b 0x20a41628caa87bb 0xeec585835e858b) (w 0x16242c286030c2e 0x10412d858e87cf 0x144e2f58aa687fb 0x288a1ecc3d91471)) (q (w 0x208c5c88895099e 0x10ec07f83010d0e 0x149e1468c36899f 0x1ac2294c8d11781) (w 0x341446b45eb881a 0x17d620686568bdb 0x2822fec4b319b1 0x2f1418c460b9762))) (q (q (w 0xef430ac3d10856 0x181c2f882990672 0x27fc4a546638d06 0x3584368847b0d9a) (w 0x19b4364846708d6 0x1ab62b986630c9a 0x266c02c829b0639 0xf4421583cd07da)) (q (w 0x1bbc04383bc8ddf 0x198a39cc29918ce 0x10ac1d9842300b2 0x17c430386130e72) (w 0x10fc5e243b38d06 0x165418a831f05ba 0x10b419b83330e42 0x1a1c30988711046))))) (q (q (q (q (w 0xa641b98375141a 0x1af435a8a0d0be2 0xc5636285530d8e 0x155219bc0e714bd) (w 0x5fc11185610122 0x9ac1e286b90152 0xdc436386bd0d6a 0x154c6cb85470b7e)) (q (w 0x24618a86c10d8a 0x1640c0827303a5 0x154c2a385710122 0x4944d040918d8a) (w 0x1b041e283c1137e 0x1ad422980910766 0x1b146cb85530d8e 0xc441b8812915e6))) (q (q (w 0x17c41f583188123 0xa4c4d08331141a 0x1b146cb805f0252 0xc561b883c115e6) (w 0xb74365844305c1 0x28342f8831f05b2 0xadc66086b6863f 0x1ae418a8c430796)) (q (w 0x1b1c35e86b504d6 0x4a43628d970aa6 0xc5604886c906e2 0x10b21b9c7ed1775) (w 0xc7c02c86151aee 0xdd405086c70d6a 0x1a0c2f885730c2e 0x1ad41348b3f0aa6)))) (q (q (q (w 0x1b241bb86c70d7a 0xc541b986c10122 0x2bcc3628d970d62 0xfb4189842c8123) (w 0x181c30986ef04be 0x15cc34186170be2 0x2864365425f8aa6 0x75c0ed86cd1aca)) (q (w 0x1af435a8547127a 0x282189c5530d8e 0x1341894115822a 0x21412f88f3024e) (w 0x4a436386b50d6e 0x1ab4360425f9b2e 0x2a46218031005e 0x97c0088063024e))) (q (q (w 0x1ae42a986c70d6a 0x365c094831104d6 0x7c448b858e80c7 0x83c050839917e6) (w 0x45c07e8a1f081e 0x2eec1b980a9014a 0x1ae42a980630012 0xfa40948d9704d6)) (q (w 0x2441348bdb0622 0x1b146cb86b104d6 0x238c148406395e6 0xd3c4d083048123) (w 0xac449286c8841f 0x10e41e0825f8526 0x9ac35c838314f2 0xa9446f431384d2))))))) (q (q (q (q (q (q (w 0x1b2a18ac82f0522 0x1b24223843b0952 0x284158825f0642 0x157c41a86ca84bf) (w 0xc7e56186c91ace 0x111c1798c431705 0x97c197831f0892 0x11fc698846b0966)) (q (w 0xcc41ad86cd03b6 0x1ae418a831317f2 0x15cc32685470ae2 0x83c13586871046) (w 0x253450f425f80ce 0x76c6ac88ac8627 0xa7c46f835b0d9a 0x5fc0f7845f0526))) (q (q (w 0x1ad421c83130d92 0x16fc35f80670d7a 0xc7e34388230a8e 0x1d41a7c9ed0141) (w 0x2f4c198842b0da2 0x1b2c25584b31a62 0x76c6f08d670352 0x5fc6cb80670aa6)) (q (w 0x24c417e40758d72 0xd6c6a3832b036e 0x365a0dbc20f07d2 0x38a1bbc12917f2) (w 0x5ec1908de10952 0x11ac259846508c6 0xddc198847f1a62 0x1b340ed80750d92)))) (q (q (q (w 0x1b041b9831f036e 0x4d41348bdb04be 0x15c403386b9027a 0x1afc2b9864d0a8e) (w 0x365c358826b00c6 0x1b142a9812915e6 0x18c20186c280c7 0x2dec05040758d62)) (q (w 0x1c3c430870281c7 0x97e0698780836f 0xc7e36680b70ea5 0x1982190c54b06bd) (w 0x13c55d437387ee 0x1d2c40686a30186 0xdb461a829086ef 0xdd438c436d930a))) (q (q (w 0xf2e05885ea8767 0xfb221fc5070141 0x1034375446386ea 0x151e47a8cf68a0f) (w 0x2822a5c89b1085 0x21a4050455394ce 0x185619f8cea8b2b 0xdca330cafb0141)) (q (w 0x385c42343738812 0x2dc03a46638386 0x1ab609e800e8d07 0x11fa358c1310d4d) (w 0x4b4346447f8082 0x4c435946b58d22 0x241a35ac6b5026e 0x1b060ae815f02b6))))) (q (q (q (q (w 0x1d92377cc190f9d 0x312a39cc769138e 0x1e323aac73700a6 0x231c050477d9732) (w 0x1041f285868f1f 0x1eb6412870e8f3f 0x81a1c5c38b0141 0x7f4050420789d6)) (q (w 0x145e28b80a083fb 0x282281c5030141 0x141405045018a02 0x110e22180a08a0b) (w 0x28228fc4eb0a3d 0x13ac22447b990ae 0x13ee27d80a08893 0x28227fc4ff0141))) (q (q (w 0x10413b44f989f2 0x816275820484ef 0xd7a1ccc4eb0731 0x143c050435f8082) (w 0x145628a80a08a1f 0x14c2297c0410a5d 0x10429645318082 0xe0e1c180a08a5b)) (q (w 0x2821c3c3870141 0x13ac1cb43898712 0xe6e275839a872f 0x2821c8c3910141) (w 0x13f4050438f871e 0x135e02084d689fb 0x10ba26ac04109a9 0x104216442f8082)))) (q (q (q (w 0x144628880a0885b 0x282100c2010141 0x10426c41ff83fe 0x10ce020843289b3) (w 0x28225bc041096d 0x13ac22347c392a6 0x1f5602088ba888f 0x2822c3c0410b0d)) (q (w 0x1042c747d9931e 0x173e02085ce8b1f 0x1102412c9db0141 0x13ac51344418082) (w 0x210e51f80a0906b 0x15ca407c80f0141 0x10431345738082 0x1a1602086848c4f))) (q (q (w 0x282343c0410d0d 0x1cfc050473b8e76 0x215e51e80a08e7f 0x28a2434c9d50141) (w 0x1f6c050489b89d6 0x22ee2758a7c8fb7 0x282395c72b0141 0x10434448c795ee)) (q (w 0x234659480a08d13 0xa0246ac4eb15b5 0x2df405042818082 0x205e020881691c7) (w 0x2062479cb050141 0x13ac5d648198082 0x129602084a4920f 0x28240dc0411035)))))) (q (q (q (q (q (w 0x30c405048c5918a 0x254e61780a09297 0x309a41bc041106d 0x29e4050498f89d6) (w 0x26fe52280a09337 0x2c6a4eac4eb175d 0x1044b249db89d6 0x27b662880a092cb)) (q (w 0x2824fbcb790141 0x262c05049ff98fa 0x286653880a09317 0x282513c041187d) (w 0x2734050459d8b3a 0x28a666180a0939b 0x333a51ccbeb0141 0x1042b74a3d8082))) (q (q (w 0x1a0634080a08adf 0x14aa44ac0411129 0x10412a452b8082 0x22b602088ac84ab) (w 0xa5251fc0411715 0x10445842958082 0x22ce02088b29163 0x36f240ec0411039)) (q (w 0x1044144a4589d6 0x1fbe02087ee9053 0x2824ccc9990141 0x13ac6cc4a5f996e) (w 0x1866020861894cf 0x2d2538c4eb181d 0x10433740b58082 0x3f607e80a08cdf)))) (q (q (q (w 0x109a2d5c0410b55 0x335c05044278082 0x260e4c180a094f3 0x2823f1c0410fc5) (w 0x1042d74a7d9b36 0x2a9e0208c688b5f 0xbea560c0411581 0x1041e342fb89d6)) (q (w 0x2b5e69080a0878f 0x28256dcb470141 0x1044bd48d791ae 0x2bde5d980a092f7) (w 0x255a19cc0410671 0x10407f49578082 0xfce1f980a081ff 0x234a33ec0410cf9))) (q (q (w 0x10456a48d389d6 0x1042758a0695ab 0x90e12180a0940f 0x154252ac4eb14a9) (w 0x2c4405045518082 0x2a6e2758a9a95f7 0x282524c4eb1491 0x2bd405047e98fd2)) (q (w 0x196e275865a95eb 0x282156c2ad0141 0x10466d4b059a5a 0x121e0208486960f) (w 0x2f92585c0411859 0x264c0504b118082 0x2c6e65f80a09327 0x24b2594cbe90141))))) (q (q (q (q (w 0x2794050492d8082 0x2cfe0208d8e93cb 0x3532367c0410d9d 0x1046da4b478082) (w 0x2c7e0208b1e96b7 0x3e25afc0411811 0x10427840f989d6 0x13ac02084f489e3)) (q (w 0x1e5e275879689eb 0x2821f1c04107c5 0x374c0504b799ba2 0x2df664080a096f7) (w 0x2824b8c9710141 0x104698436b86d6 0x51602081449717 0x4e204dc4eb0135))) (q (q (w 0x10455941398082 0x2ace0208b8489d7 0xf9a162c0410589 0x10428943e78082) (w 0x2e160208d5c8a27 0x14a2267c041099d 0x17b405040418082 0x24604880a08a53)) (q (w 0x2822f6cb330141 0x198c05044cb8996 0x2866af80a08cc7 0x20da599c43b1841) (w 0x10ec6584b99867a 0xf4c3d74ba18d0e 0x19f43af4bad8f46 0x19f43a24baf8eb6)))) (q (q (q (w 0x12943b24bb18ea2 0x207c26b4bb38ece 0x1d925e0c70b0e06 0x23bc26b4bc58c9e) (w 0x2fa62368b9097cb 0x2ac626b8ab109a9 0x1d02482c04d1209 0x2fae3b387651afe)) (q (w 0x14325f9c13b00c5 0x7c42c74bf98cca 0x1b343a982371813 0x30663018684981f) (w 0x24743a54b219642 0xd7e30b835e984f 0x21bc1e180951bbd 0x223420282cb05a6))) (q (q (w 0x309a437c0d7081a 0x1d2a616c6b90276 0x30be36c840d027a 0x311c24988450e25) (w 0x1c4a618c03b01ae 0x232624988c9013e 0x25fc3ab80fb1869 0x301c02f807b0662)) (q (w 0xec206874b1192 0x298450f8c310e32 0x1034617869706fa 0x3ee0948c2d0db2) (w 0x10ca082c3ad0209 0x2e0c537437d809a 0xfe407e43ad8152 0x325c6c685869193)))))))) (q (q (q (q (q (q (q (w 0x131c4344c078852 0x30be41b87ba985b 0x161a618c5730b8d 0x21543784c3787a6) (w 0x100c0eb81e1192e 0x22dc2638a3507ee 0x259a61fc4c710d2 0x22b24b3c8370662)) (q (w 0x33bc620c1d700a6 0x1ecc1c983610d46 0x22dc1fd805112ce 0x2ada4b3c4c707ee) (w 0x325c4b34ab786ce 0x131c45b8485156e 0x1daa4b3c40307ee 0x2f7c0eb853d046a))) (q (q (w 0x121455b8c9712ce 0x100c1fb84c7116e 0x74a4b3cc3f131e 0x14c16587b313f2) (w 0x1a8c27082911882 0x14bc29683d308d6 0x35ac3428571100e 0xf4c31349f983ae)) (q (w 0x1ecc02688ac987f 0x248449d8a33065a 0x27e46f78c3f0522 0x150c28a85090e32) (w 0x8540eb898f098e 0x33ba4fcc4111aa2 0x325c4fc8c3f898e 0x27e40f08c3e93f3)))) (q (q (q (w 0x2a224fcc1291512 0x4941964c3f8252 0x2144270895d1466 0x14540f089210922) (w 0x150c67780fd13ca 0x27e461f84c7131e 0x124c6a849f992ce 0x27e40b782390252)) (q (w 0x7846b281bc988f 0x31461348009098e 0x8d46288b87192d 0x314609489f9122e) (w 0x22f4629c13d1a55 0x311c53089f9042a 0x27e4094891718a2 0x1fc01d8b2c988f))) (q (q (w 0x131c0f0805f00f2 0x3340b78c5300ff 0x22f448b8c4701a6 0x245e10a812913f2) (w 0x27e445e8135183d 0x4a45448917042a 0x1fc13481bc922f 0x35946ab88e70252)) (q (w 0x1fe2638c9703c2 0x287c0dec485156d 0x22ec38c49f9898e 0x2f7c6b284e909ea) (w 0x13d6284848510d2 0xdc41ba8a1b0e31 0x121429a85090aa2 0x1d434c81f1143e))))) (q (q (q (q (w 0x21a410a813d0276 0x37c44288269098e 0x245c4b3807f13f2 0x154444d83b2965b) (w 0x142427a8c410f66 0x287c24280510a6a 0x1a8c3d1876103e2 0x27e44288269165a)) (q (w 0x131c434821500fe 0x1fe61f8967122e 0x287a1d9c173189d 0x20d438c43938726) (w 0x1ecc020868b0526 0x20dc2f787a30f6a 0x21a42238aad0d0e 0x144188840f098e))) (q (q (w 0x63c0018c0c8083 0x287c22488b51a12 0xcc40208bdf0766 0x85402883110726) (w 0x21a403f896702e6 0x1f32020c40d098e 0x263a1c9c76d1ace 0x13c45644f58082)) (q (w 0x8e459f88788d17 0x1c6248bc04100fe 0x1e4407e846b1816 0x8540f0863f156e) (w 0x7646b38264956f 0x15c43168ab70d5e 0x1f3450f8d6b0d0a 0x245c3e2873d0fa6)))) (q (q (q (w 0x131c27a804112ce 0x24ec1988c2e922f 0x2cb6263840d143e 0x287c51a81d710a9) (w 0x10403f8917165a 0x208c3434917898e 0x11ac596c45b146b 0x19bc3c8892109c2)) (q (w 0x1f343dd86af18ea 0x24c43c7843910aa 0x75c0f08d7d05b2 0x85448b8d651a12) (w 0x10403f817302ee 0x131c27a840d081e 0x18ec467850c8083 0x13d60b585690cca))) (q (q (w 0x5fc541817f1001 0x57c342862d099a 0x131c2a1850909e6 0x284231dc68511ea) (w 0x1aa2337ce1d122a 0x131c67784c91882 0x10ec2a1851900a2 0x19bc29084c70c76)) (q (w 0x263c3748967088e 0xd8c57144c98082 0x11ec4f584491b42 0x13244c784c70766) (w 0xd8e0208967042a 0x1aba1d9c617085d 0x18b43e68ab70e1a 0x285429644c98d0a)))))) (q (q (q (q (q (w 0x259c34288070992 0x223449d850900fe 0x21a42a183ab1302 0x1046938363098e) (w 0x1326263836310d2 0x3f431dcc070e31 0x78410a88bd069a 0xeac209830b09ca)) (q (w 0x259c2648ae30a86 0xd8c26388690082 0x19bc4f2863a8cdf 0x13940f08215117a) (w 0x150c1d584130616 0x21a402089670992 0x75c3b58363098e 0x1324209830b09ca))) (q (q (w 0x1fc02085430756 0x3332020c4c712ce 0x20a03fc9fb0252 0x1fc47341e183c2) (w 0x1ca4099800e80ff 0xaac0bf8e0486c7 0xc42df80f30442 0x2a426e82d71ad6)) (q (w 0x36c39444c9966e 0x78c5e38c6489bb 0x27ec01d81e11736 0x21441b081350252) (w 0x239c20784110522 0x3ec60f84c88c77 0x2f645768d0117fe 0xec0f08bcb0106)))) (q (q (q (w 0x4a442889fb06c2 0x18ec148870300fe 0x1fe473840f0822 0x2aca041c3d30a91) (w 0x24dc5c041e188da 0x3dc59044c98006 0x35aa07bcc3d1a1a 0x19ec34180f70b7e)) (q (w 0x18ee13580fa81ef 0x100c03a8bdb01ee 0x27ea07bc40d13f6 0x3de20680f704d2) (w 0x163a337c9a10781 0x2d8a341c4930152 0xe641e2480181c2 0x35aa48bc801119f))) (q (q (w 0x214093804d194e 0x7c43418801122e 0x1ec43938129046e 0x2f6c31d813b0eea) (w 0x27ec03a8af304d2 0x1034207840301ee 0x355c0a58d1881ef 0x5b207bc0f70cae)) (q (w 0x4a44468ca504be 0x7c426b87688d07 0x25242b9858f0c9a 0x1e0248bc5430966) (w 0xcc400489170152 0x259e066806e926f 0x147c49b8683000a 0x8d4122824d01f6))))) (q (q (q (q (w 0xf454082691112 0x318c4468ca510ea 0x325c20280f70252 0x91611c8916807b) (w 0x5d410882131481 0x21d412286f08427 0x35407d80a90662 0xb4c68080d30426)) (q (w 0x325c01e888d194a 0x84c500812901ee 0x4a41698d0101a6 0xf44468ca505a2) (w 0xf613480f7192e 0x97a109c96702dd 0x1e5c5e24245800a 0x7c40f982211372))) (q (q (w 0x163c2df860711ea 0x119c6b58a0d0d0a 0x2a406a80fb031e 0x91410980090f02) (w 0xb4c540823504d2 0x2224168886f0596 0x5dc0b9888d194a 0x101407b8129007a)) (q (w 0xf60918c9707ee 0x239c01e888501ed 0x3561fb8b24807b 0x1352109c8a9023d) (w 0x262a122c5cb11de 0x93647180e3012e 0x1a1212fc5ef0d0d 0x9c461e451f91ea)))) (q (q (q (w 0x1e0643b88528d07 0x21be11c83d31449 0x135a43ac8c1106d 0x1a2a454c34503be) (w 0x381c394468b83ba 0x238e42880611183 0xe042f1881f106d 0x245e348813d008e)) (q (w 0x2c7a49bc3a50731 0x1c2c40f88d708d6 0x245c49b83830bc6 0x7642ef8047077e) (w 0x7ec3878691027a 0x1c3248bc0290132 0x245c07780f5047e 0x1bcc382821503f6))) (q (q (w 0x1a4409e80990052 0xf4400e8a4e847f 0x224c1dc83bd03a6 0x76434286870c06) (w 0x1a44379870506e2 0x13405486ff08a6 0x8b45228538803b 0x3a4367870f055e)) (q (w 0x11c44583310d22 0xc44014801d0bbe 0x16ba157c099047e 0x2b0c0bd870b08d6) (w 0x112248bc9871612 0x1b3c3878917055e 0x11c445833101d2 0x8fc014801d0bbe))))))) (q (q (q (q (q (w 0xc4404c869103b2 0x8b42ce42af809a 0xcc4367870f055e 0x8fc00e888b01d2) (w 0xc442ef80470d22 0x34ea00ec0990052 0x3a62ef8b31004a 0xee40748cd11905)) (q (w 0x2a434286030da6 0x8fe37f809906e2 0x14e452a85110729 0xabe030832905e2) (w 0xabc1ad8ac7105d 0x1a1430183bd0526 0xdba157c6ff06e2 0x16721b7c28f159a))) (q (q (w 0xdbe04c836f072e 0xbc41cbca550b39 0xef4149836f0652 0xabc00e86850c06) (w 0x1c0c0fd870f0492 0x36437f83710152 0xabe11f80991662 0x3a41b7cc190771)) (q (w 0xdc405482af1906 0x2ed2157c6ff0132 0x22ac29846cf8132 0x1c3c65c846b0772) (w 0x3bc0748025161a 0x2641b880a91906 0x72074c2af0dfe 0xef4149832f179e)))) (q (q (q (w 0x1b3c17886850c06 0xdc4054823f0e06 0x3a459886ff0132 0x2bec71c86f881d3) (w 0x3a407580dd04ce 0x8fc1058834847f 0x3ac2ef83bf0696 0x82e1d2809901d2)) (q (w 0x8fe29388310bc5 0x11142ce82291189 0x20bc6ec82298fde 0x1c3a157c23f01d6) (w 0x376416888d709e2 0xe64157881f0452 0xba417882f30522 0x37410589fb0e06))) (q (q (w 0x177c1d2823f0e16 0x3a41df809901d6 0x1c0c00e832e8453 0x3a41df82290416) (w 0x1844178328803b 0xe94114801d0417 0x3a407583bf0bbe 0x4b4219401d8132)) (q (w 0xcbc02680610d6e 0x37407580990152 0x8a619884d681d3 0x10cc094891b10a1) (w 0x13400e80e90152 0x34e2074c32f074a 0xabe00782f104ce 0xabc26bc04f0865))))) (q (q (q (w 0x2a6c4ce8b7a855f 0x3a435a82ae8a4f 0x26400e80eb01ba 0x10dc4fd40e98152) (w 0x20c65a38768855f 0x18419683a5105d 0x165c219488b81d2 0x1c941c0882f0b2f)) (q (w 0x4b413387170222 0x374074888b0d6e 0x7404c80a901d6 0x1a7c1ac873281d3) (w 0x10cc34286030772 0x9413383b70326 0x2641b880a901de 0x26ea077c0e9003a))) (q (q (w 0xd542d883a7091e 0xee41ac882f06b6 0x134301800f065a 0xdc42198685141e) (w 0x17140ac85d902da 0x3644be817102de 0x7404c80a901de 0xe1c14840ef81d2)) (q (w 0xedc1828449133a 0xe1e0148469124e 0x3bc2348169176a 0x3be59c80e90132) (w 0x3a1d3c5f513f5 0xe9c06c8729110a 0x26407781350262 0xef803a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(14,7785458344844214853662),(15,130868802688602808906743815),(16,1121523315909451977),(18,136903090692231),(22,14429577351),(25,55315034689386229911437448),(27,7416419864085382987911),(30,86871888519201),(31,416),(32,16174653495),(33,53198934889711963091353734),(40,16712081486),(49,1008889885521879064),(55,62265583384411803342684294),(58,123155503128600),(62,70729835063185730297741448),(63,132506184826913),(65,4464621029226963460152),(72,9187446934790850691186),(73,7896026205551422775430),(77,950359589014364275),(78,7933045805483658739859),(80,136901345615986),(82,810735904394248338),(85,15089733908563597926423),(90,9150621008333282263137),(101,118477903405421912725274630),(106,14698135585),(113,1017933926738837618),(114,127008760782983),(116,64987548262639410370298007),(117,118211393020039),(119,63778474828531546857857162),(123,10201489441),(124,9150670557276709978227),(125,12214255649),(126,119861197521010),(127,58830449360938),(128,55616380669045303061651592),(130,959367886438342806),(131,1932092624492707862),(138,16711786610),(143,1288047087694561294),(145,86871888756769),(149,1008893188151312417),(151,508960090045538329),(156,436897547668365329),(162,66196436693305054948753422),(165,15100797073),(167,132506251927705),(172,80273610948643),(177,74962256293718157952106630),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,26911473698),(182,92918531571846),(183,95117554827398),(184,99515601338502),(188,194621209362531),(194,91277662967085192211415074),(195,1008920128266493985),(196,8892371075658583056529),(199,100066833784966),(200,15100780689),(201,14362820694),(207,8596943934656338837640),(209,9150666051479267647654),(210,136355549880457),(214,163834346553387),(217,1040418382992457758),(219,74961665669069155716038686),(220,128655344107691),(221,8855274888140710928435),(222,9187564045973415370897),(225,1121528813870252205),(226,277330306792439746886575341625),(231,1117015863494377505),(240,299615948062362642307487154210),(243,16107610289),(244,16107577488),(245,118211191832726),(247,11437373171306787553299),(250,123324084731801904668434451),(251,19949416089176351397003270),(252,513446645296685062),(253,1035928528602734689),(254,102816485367922),(255,100617327632498),(256,102816350888050),(257,837769598330101906),(258,819754100241612915),(259,837768498751094899),(261,7822351843439678726283),(263,7637875372410497278094),(265,26599578134303431016497166),(274,136905372590158),(275,1035947775492735176),(276,1657439569421631536),(279,968389382095683719),(287,8892299034010014236811),(289,9187564043223428407410),(290,1445717610041507888),(291,1085497268071800977),(294,8338914727845095194738),(296,8523413693231168536710),(297,136351858475160),(298,175925618802705),(303,335),(306,6711361570),(315,175925618933792),(320,156547503123621810774869456923951722938400),(321,282277532887434871271873200134),(324,14499591248083033849922),(325,9150670557277851328681),(330,3579060206902842753046),(336,12027664488512367419398),(337,98531328466168114862940166),(342,1121495274805854322),(343,936836694027730977),(349,1049465170840576134),(350,103367400792108542871592982),(351,1121528814205984993),(354,2454429083796748003944181132623906),(362,4169401058206027284512),(367,1486237360290627659),(368,1058470170803519626),(369,1486246157188956235),(373,1058466322915647503),(374,1062978718434410635),(378,129207314825355),(381,70730241085243671257890931),(386,113813212414094),(388,614091105900292572028834799814),(393,1040445323913339022),(394,7933054828629254725777),(395,1117025214511497416),(396,1504246261309063238),(397,1504246261309063182),(398,1504246261309030414),(399,8855256894083166822423),(400,12987052816778656350240),(402,71032730763035317487394954),(410,123314603015258981840576578),(411,968361891486376071),(412,463919145969901590),(419,2028478670243140771177216585777168),(420,86321931640977),(421,123709286916303),(422,9150670554527864299720),(423,136904970092658),(430,1085496717913718953),(431,1855536378696826912),(432,132505379938449),(433,67705232996282978609143839),(434,11437526291493953937430),(437,67707926540712351242518642),(438,616566683415272453403711897744),(439,48384350765078),(441,1053969321498902735),(443,39881505382408465625774246879419432991),(445,916177787583101432530488442964),(446,78617229123606),(447,12618117929805699014681),(449,118211795902578),(451,571994494623927941041799487623),(452,117112149532786),(453,120410953375858),(454,936862535705043083),(455,118211661160562),(456,120410684416114),(457,747790745615525802462866235440),(459,1121516168144158866),(460,981901281160478835),(461,981902380672106611),(467,10604445729),(468,1044936279223894046),(470,8523328107242841112599),(471,1058466322848080019),(473,226505905537056),(474,826978101976098343806891646990),(475,114363102060679),(476,1540279456911474710),(477,1540279456911376406),(478,1540278906820018198),(483,247724370334834713),(485,1013393482733314071),(492,544983388365463574),(494,75264524642109967228846253),(495,53330005327897),(497,123314123386399516724035609),(499,710640149700285549333606301718),(502,190221619183690),(505,69823546689005306452033650),(506,129207314825423),(510,32439351566358),(515,123709085163665),(517,123708816932918),(522,12618009843415447429145),(523,12322888965331752706065),(524,9150666047622251733024),(525,1085481322938507406),(526,132506923442376),(527,12987052816778052313120),(528,8560329705974331482318),(529,12322888959833724805134),(530,10551929453568162258958),(531,11807033199947459985440),(534,193520556769360),(535,193520556703776),(536,124523824041332732282142752),(537,17594266599438),(538,13825163342),(542,194620672491619),(543,124258908258418),(544,396364600662482975),(545,129208120270962),(546,15705358563),(547,15436898419),(548,15705333875),(561,1558308699096408138),(568,118210990366855),(570,504460889471647778),(571,540489686490611746),(572,1621361844068098120),(575,62129386946608),(577,1121530463137374361),(579,1657386792527716369),(580,1085462078800461854),(581,1771058585456223633422),(584,9150670557827942711496),(585,720663361621205131),(594,517972787932479526),(599,1062978719843696715),(603,2066251526631850164238),(604,213312772874316),(612,69823804979456633365512331),(613,131957100290162),(615,34760639186070445251412002),(617,16712081633),(618,1657386792527921200),(619,17594266599441),(620,1657386792259289136),(621,1121523314298642585),(622,67707778687504694805348448),(625,72846340929954487597588656),(629,515045622238861879591110434838),(632,544997683829014560),(634,503677388429974213412066381604505143140386),(636,134705409843314),(637,134705409581170),(638,134704335839346),(639,124808731189362),(640,134155586912370),(641,134155586650226),(642,134154512908402),(643,15705317482),(645,204517015437396),(646,13726043988680449474610),(647,16712114290),(648,136905641074802),(649,34155991682703462462791694),(650,16443416690),(651,16443154546),(655,371),(659,69823399124062662661619851),(660,136904701649010),(661,206716307021912),(662,1693419988130267192),(663,1693419988130136120),(664,1693419987324829752),(665,1932092074401251350),(667,7859141725703172726934),(674,5866767257255587995782),(675,1042381785096107204935806238754),(676,544997684231733304),(677,4868347813516238115249194478813216),(678,72846488431799449416040480),(679,508960090113040416),(680,63779392602162),(681,8707921675711564857458),(682,1751936541212688390),(683,8486466158039661658246),(684,1769950939722170374),(685,6862832853051513225232),(686,1787965338231652358),(687,1360143716006101034),(688,26039058466),(689,4206308040657774854162),(690,1823994135250616326),(691,1842008533760098310),(692,27448344610),(693,3449143),(694,16926990841650492131688462),(695,517972787932512298),(696,3547439),(697,413),(698,26374602786),(699,3186959),(701,3318031),(702,3186967),(703,12482994207),(705,5030631862445970836599073125040158),(706,3383583),(707,6510280736),(710,3514655),(711,30790016974870),(712,3318049),(713,26643038242),(714,136903291977842),(715,7674777888639838052374),(716,20066369570),(717,27112800290),(718,16711614578),(719,3285347),(720,3318087),(722,3383599),(723,14698512584),(725,56628540162062),(726,9150548933144977547322),(727,4169432579003291844622),(729,1441218404903288849),(730,3383607),(731,9150233609146070204432),(732,846816880043695580120248672326),(735,3547447),(736,927821796849270862),(737,175929444204576),(743,544983387359035417),(744,3318091),(745,56826525286097205461726660409856114694),(746,14942313105852063088706),(747,132502963167313),(748,80273610948709),(749,15052993570294320398402),(751,711649014735487006),(753,1085484072322023622),(755,1035908187906162790),(756,129207784661197),(757,15100739608),(758,15839174770),(759,3481935),(760,3514703),(762,123705662570529),(763,124528251687765581851000857),(764,7932820613957418115208),(766,1630433372470599739),(767,3383639),(768,131952066560054),(769,3449175),(770,1117024664621293736),(771,3514711),(772,1544752266454679566),(773,1058472919313989746),(774,1666430276136091730),(775,9150638968851158327395),(776,7932775541672294039566),(777,3514715),(778,4169428079254035685393),(780,66196141545404274179309590),(782,508966138030972960),(783,1612416766616289350),(785,1080944184179867760),(786,85771705991302),(787,66528238829624),(789,1441214006856777753),(790,3449191),(791,109416420733248415315361851),(795,252563344724350999822212415494),(797,10670751777),(798,3416427),(799,1085497266461343889),(800,3481963),(801,8523413693780991590534),(805,1116972981198831736),(807,463925741630054418),(808,1080950781652107279),(809,544997684231667760),(810,62128917250127),(811,86871888822305),(813,986405979695497331),(814,3689646082556168495127),(815,1103514415360909520),(816,118207567519858),(817,9187564043225106022514),(821,1053922586415644778),(823,64987511373633969777156238),(824,6643924998),(828,122408203798455938494070850),(829,14362001441),(830,486447589735653418),(831,1117015863091470423),(832,9039972078437486870642),(833,11437499272096353886230),(834,420),(835,424),(836,4243215057748501389391),(837,508963386432938001),(842,132506251952285),(854,5387097863744826122273),(856,1035907085977788447),(858,86871620321313),(859,684627416971264024),(864,30238918754318),(871,119861130453143),(875,15436406921),(880,123323642009942486707617830),(887,9150666053128802877545),(890,98968060395688),(902,3758358545),(905,819735405792378934),(907,837749804301860922),(908,14362787926),(910,1099001469012181148),(911,833228059980718112),(912,14315123807345938333762),(914,981864992377716826),(916,1008886590141939808),(917,9003029041347177382002),(919,3758301201),(921,1117015867252736089),(923,1035927979517337616),(924,886437612163849164542370693178),(925,15168348274),(927,124259109585010),(931,98966516703378),(938,8486430115494854189071),(942,8265105217604838694970),(949,3758489632),(958,1080977169931173903),(960,9187564043776405455000),(967,1062978720179241074),(969,1116994974383554617),(970,9187577554025263587538),(971,1666451723256750181),(972,136905305702581),(975,66526963302425),(976,16712007737),(982,9150296712870456139806),(988,842271545871089778),(993,120410953302130),(997,1058470171944542347),(1000,1121523314499977373),(1002,29319698144468883111936022),(1004,124259512524914),(1005,120410953269362),(1006,1008885488952279089),(1007,200118431989836),(1008,12322934001327489499206),(1009,436892599530545169),(1010,196819561537571),(1011,113813010628689),(1012,8043748801118460821618),(1013,1360149212691685393),(1014,963870386017198219),(1015,9150666050926625734753),(1016,7674777888648294695046),(1017,1040449725315760270),(1018,9150621011627119288416),(1019,9150621011629736509529),(1020,7933045807684426907800),(1021,1117012566838853752),(1022,770202407363797126),(1023,1058459725644046478),(1024,8265109706363072757856),(1025,2941215),(1026,8296332496021207130562548075782162),(1027,3449209),(1028,4464621029226359226400),(1029,544997683828621337),(1030,1035951071812124711),(1031,1058473471284658290),(1032,4169401053255070638102),(1033,1697887849535553558),(1034,846849518089030855946956030024),(1035,53332220182560),(1036,13245271208861257801798),(1037,63779392733266),(1038,36573843430029008950460454),(1039,8855148803293056737310),(1040,86321931624585),(1041,3481959),(1042,1121511768218574962),(1043,1080983769819889776),(1044,66527433523256),(1045,118211460325511),(1046,13651108582383788974135),(1047,116562259992721),(1048,1080966169043075104),(1049,3547423),(1050,981902930495455347),(1051,6510215200),(1052,490950640211165218),(1053,9187564036628304756881),(1054,114363101986887),(1055,1008893184392781883),(1056,8892168412026620747834),(1057,124259244089458),(1058,118210990121095),(1059,9187564043223227007144),(1060,8523413693780588937350),(1061,1085481323139809415),(1062,1360145915297792014),(1063,91282533294887394091450382),(1064,123155906691105),(1065,1121523862779265176),(1066,66524144861216),(1067,1062978720179503218),(1068,1013423728900579470),(1069,1396182408629731366),(1070,118211527385238),(1071,569517102945257196904988704902),(1072,544988887132012576),(1073,136905372278937),(1074,16375980203),(1075,132506923630800),(1076,16712040562),(1077,132506252337312),(1078,963850593868234838),(1079,4464621025927757226016),(1080,3514721),(1081,2892097),(1082,34155844189823363868540960),(1083,136905372786857),(1084,1117025214175510701),(1085,66526963695648),(1086,11437233557518913028111),(1087,1396182411850997810),(1088,123708950962329),(1089,4169401030715082153998),(1090,15100747921),(1091,15101206735),(1092,15101190304),(1094,1843400),(1095,118211392823431),(1096,6287829257686260463036423700004898),(1097,3481903),(1098,3221569574),(1099,67705712620638843091812430),(1100,118211795427475),(1101,1040451375120064627),(1102,1396217593001721878),(1103,9187559539076192723097),(1104,29319661111355401872654367),(1105,12987016787981637378080),(1106,1292563332980850710),(1107,23878351220444054044270614),(1108,1657386792527863825),(1110,56628540211214),(1111,31133049948876931300982798),(1112,30788406132753),(1113,53332152672281),(1114,1085497268072161446),(1115,1794248),(1116,9150593984536427307062),(1117,981902930294153331),(1118,1117015865104793657),(1119,8633787858466026315806),(1120,8264852994036614610977),(1121,1896045683048497174),(1122,136904365719666),(1123,120410080436338),(1124,1013428127484059762),(1125,34155733468823776454246414),(1126,66528037232672),(1127,8043748806615549231219),(1128,986406529787306098),(1129,132506386243699),(1130,981902930159935603),(1131,16712007794),(1132,2914918868503589281814),(1133,123314123386405015691821122),(1134,16174915760),(1135,936862535235395729),(1136,112711351517323),(1137,67707483562114764608946209),(1138,13208413754460270542886),(1139,123155906789409),(1140,118211795402899),(1141,8892371089404626256054),(1142,9150670557827942449320),(1143,3481969),(1144,1040445877024571527),(1145,1121520564580032626),(1146,3449203),(1147,6494024117452704669832),(1148,136351858475181),(1149,101716705247376),(1150,450396249506594822),(1151,1035947773277192231),(1152,120410416431246),(1153,616564261504849560192244039702),(1154,113812741693455),(1155,136355884990579),(1156,123708950970525),(1157,3689646084756601200646),(1158,450396248902615046),(1159,3416435),(1160,1360145915297710094),(1161,1117021357562339383),(1162,16712081615),(1164,1117021362931564587),(1166,15100985398),(1167,127008694198471),(1168,132505379938511),(1169,120410415939723),(1170,1612345298024710199),(1171,1058466322848465038),(1172,129207784038539),(1173,1445686270402904086),(1174,96723216208173269390852128),(1175,14698528846),(1176,132506923581610),(1177,118207566995527),(1178,1666461612217483314),(1180,14630518874),(1181,1085497268072218825),(1182,1072086299601847625891736338446),(1183,14942159955973921456143),(1184,968390482010407062),(1185,1049465171377447046),(1186,4169216392477416931360),(1187,916146359274931756155043266610),(1188,16107307057),(1189,120410952753266),(1190,1040445326866129038),(1191,118211393167510),(1192,14161641672),(1193,1099002568590942322),(1194,968390482010407111),(1195,36574286156372784414244886),(1196,1085485721589465289),(1197,968389382498336903),(1198,128107534688406),(1199,968389932388810902),(1200,1058466322848489614),(1201,12482723874),(1202,13872496542762007986201),(1204,120410953343175),(1205,60149335686491133622616095),(1206,3837386676579871416342),(1207,16712007797),(1208,118211795402866),(1209,16710967353),(1210,111230030769542853118722102),(1211,1121530463741853896),(1212,14430150854),(1213,247724369865023502),(1214,824242854582894678),(1215,66526963753040),(1217,127243907139973097386860582),(1218,15101173920),(1219,1040455773166624934),(1220,932333094467453067),(1221,120410952876146),(1222,222108462825515),(1223,136355616497779),(1224,1058466322915647686),(1225,16711491698),(1226,819734300642762767),(1227,846820507706706249576388157522),(1228,1017933924591100018),(1229,1017931727581429874),(1230,127007620407462),(1231,916185041101089603360561643579),(1233,8892393606853006991505),(1234,1121528813870252208),(1235,1040449725517127830),(1236,819742001720664094),(1237,129207784562893),(1238,1504245711217672223),(1239,10552465437449156550678),(1240,126455716831366),(1241,86446239810705903323439126),(1242,1771058585456223633425),(1243,14430126215),(1244,188030850195478),(1246,114363102478471),(1247,124256962101362),(1248,9187577553474702426318),(1249,1657386792527863887),(1250,1049465171444646094),(1251,13208413754460270772294),(1252,136904701657257),(1253,1121523315976364201),(1254,1121520564311597170),(1255,136904768397465),(1256,136905574195431),(1257,927828394858102817),(1258,136355281010803),(1259,126458267345102),(1260,1396146123604959254),(1261,9150666053125447975027),(1262,157232243326993),(1263,8486213926214093299735),(1264,11437373169657520209951),(1265,4169432588351825379360),(1266,1085494518420791410),(1267,100949475365906288218857546),(1268,127008023134415),(1270,136904768422002),(1271,513468638280433670),(1272,9187577559522016379086),(1273,7416419864085382987921),(1274,72846488431799447536992288),(1275,8338874179505261527154),(1276,1121528809977520273),(1277,123155906756641),(1278,8634112154473641828406),(1279,986406529921523826),(1281,103366957998188231465033759),(1282,12618090910408166268998),(1283,846820508149126327687409426454),(1284,16617195862012337906097615151594356742),(1285,1666466567536140370),(1286,428),(1287,3689646071011162185745),(1289,118211594018951),(1291,110025605532102609328504906),(1292,124257364779122),(1293,118211594150041),(1294,14228717725),(1295,1638557),(1296,1666456664415027250),(1297,61579966644258),(1298,4464621025927824343072),(1299,409871001766641678),(1300,8338910223695174844530),(1301,1085494518957662409),(1302,1121523315976626377),(1303,1080990366620844071),(1304,127008023060630),(1305,132506990485703),(1306,359),(1307,1288072926284996630),(1308,136904970133618),(1309,981868288160776225),(1310,13873626949019069382712),(1311,43432857034774),(1313,1044962121573015718),(1315,896302442313618174260468334626),(1316,1103501769634365555),(1317,127558852591715),(1318,1085496717980950733),(1320,24227119138),(1321,16376537323),(1323,127008291610823),(1324,14698561611),(1325,136905372786901),(1326,1085482420772519966),(1327,118211795632242),(1328,720663361822531719),(1329,127008761258150),(1330,1062978719844090062),(1331,9150670557277918281843),(1332,127008022642823),(1333,60755311652693745165607057),(1334,1085496717242679497),(1335,963870386419859479),(1336,569518312461471699435135221875),(1337,132506655138007),(1338,1035914782559559695),(1339,129207784546474),(1340,136904969658482),(1341,1121523866068074649),(1342,118208171499634),(1343,1666466566462398514),(1346,14698479773),(1347,127008022716551),(1348,16175079584),(1349,8264934065427245498401),(1350,136905372737650),(1351,1044962122311057576),(1352,16712106041),(1353,136904768807138),(1354,12618090908207934595091),(1355,200118633341003),(1356,1121523315976560841),(1358,136905372786914),(1359,136904768413877),(1360,53199119357152700186869899),(1361,1612416773058781222),(1362,136905372393641),(1363,1585320400450592800),(1364,136905372819625),(1365,6752269527285920612497),(1366,1085496717980942542),(1367,97318256050320),(1368,111225603132089712731619362),(1370,16376488109),(1372,14228791496),(1373,4868332949771883721548032964214798),(1374,13208990287230585815078),(1375,513468638348206114),(1376,911160140858051893006644412450),(1378,1058462474557808840),(1379,136905305669845),(1380,1121528264047296712),(1381,767557281178026244116104527878),(1382,1121528812528042168),(1383,136905641001160),(1384,16712040629),(1385,136904835915995),(1386,1585333595798167584),(1387,9187496482084272898162),(1388,1072086300081512511404085870623),(1389,136904365981810),(1390,1794261),(1391,128657491845258),(1392,8634116677871190278351),(1394,1058470171944542394),(1395,30226318681666765529079842),(1396,93696068076206599713513494),(1397,1585329197751590944),(1399,127006881923177),(1400,1058460275534078091),(1401,123155504037921),(1402,1121520566325100658),(1403,1058473471284396146),(1404,1058460275534569670),(1406,1085481323139833991),(1407,1058472916629209118),(1408,132506923376816),(1409,14161633480),(1410,136901278662770),(1411,529893348768790964247219265566),(1413,931005871429635980159749652510),(1415,1040449725315235974),(1416,544999332492271641),(1417,136904701190297),(1418,130869983559464297683042338),(1419,130306356682952),(1420,1121530463137489065),(1421,66195551420748845068066905),(1422,936862535235387531),(1424,517963990832963606),(1425,4169211879530732658710),(1426,123160000446497),(1427,118211594543305),(1428,1017931725836279922),(1429,16711614645),(1430,57181517660198),(1431,11142914413086481104910),(1433,109412029908202684592807978),(1434,132505849700559),(1436,116009685147786),(1437,1504246261309030431),(1438,477436539975327778),(1440,113260302041103),(1441,136351656902713),(1442,74960116147105199498666038),(1443,7583760416),(1444,8043600130098720235574),(1445,15089733922307694649350),(1446,14942272563556993196038),(1447,15101132957),(1448,9150404814659709632569),(1449,981886985562406943),(1450,8634058125027579117706),(1451,1040448076048335047),(1452,1040451924674601159),(1453,131951059468320),(1454,986406529585987784),(1455,53331615801361),(1456,14698135582),(1458,136904768422005),(1459,1085496717980688557),(1460,490941842641739810),(1461,1040455773166624950),(1462,1855545175393804320),(1463,238047488983054),(1464,15034179680),(1465,98416425255046),(1466,986403230782185611),(1467,8634058125027780444298),(1468,4685796232327918672635962653196402),(1469,8523364149786573914226),(1470,8338896712343852466290),(1471,8043748777478558138458),(1472,1040455772025569414),(1473,127008023109782),(1474,544988887064903712),(1475,6789122481387425939603),(1476,16175161461),(1477,202317723697232),(1478,123708950913169),(1479,1008921229388415025),(1480,13208386729564038815782),(1481,12617969311018801094687),(1482,968390482009923719),(1483,100953866267494516076961806),(1484,53331615809553),(1486,1657386792527921249),(1487,1121530461661241528),(1488,517973337956999210),(1489,120410952876179),(1490,11437499272096421175334),(1491,8043618144497229717562),(1492,616568195162869804197345689739),(1493,810742502202261534),(1494,9150593986729276547159),(1495,65894058065284569856688170),(1496,70729761325728686972256298),(1497,70730646787462470421659686),(1498,119861130453138),(1499,129207784399021),(1500,8855364983771751915550),(1501,716158662482206859),(1502,9150566928848098377817),(1503,132506923630768),(1504,911196412728069753011326812190),(1505,936862535235281035),(1507,99516541018265),(1508,7933045807683017572498),(1509,1121528809910419486),(1510,16711852201),(1512,1657391190910009447),(1513,13577348635934797389872),(1514,129207314800782),(1515,1085494518957547689),(1516,8892141388778314014750),(1517,1008908581313396769),(1518,1116994972370288697),(1519,1121528814205984944),(1520,13423067166),(1521,136905372598441),(1522,1914091971287842864),(1523,111829881547431942942285874),(1524,108203325485551235583762470),(1525,886435798775119776134854410298),(1526,1630362445917470779),(1527,136902688170168),(1528,1085497268072161425),(1529,1008889885925007393),(1530,12281397278),(1531,8855364996965891448886),(1532,14759061656808184365106),(1533,7711662360793385787407),(1534,828750302635163671),(1536,927841589400092687),(1537,14698332214),(1538,102266795638815),(1540,517946396499173398),(1541,13208337187767973437495),(1543,72542264476330953554747414),(1544,9150666051479267508390),(1545,1062978719843827884),(1546,7711644334306893152404),(1547,1085481323139948679),(1548,343),(1549,9150666047630171045977),(1550,8671005660219421343883),(1551,1116992773749678110),(1552,13355924648408021327914),(1553,128103306305670),(1554,12618117935304398225478),(1555,12214599734),(1556,124806650757288),(1557,98967590600871),(1558,136905372311666),(1560,321),(1561,1117024661197946937),(1562,136903225057464),(1563,66526963752992),(1564,1080950781651591198),(1565,8486430102296889712670),(1566,11437499272096421175318),(1567,16175079457),(1569,968361341193633816),(1570,1053941280395296874),(1572,1008919576832638991),(1573,1035941176207327271),(1574,119857371906107),(1575,9187564043226314096808),(1578,72846488553444473883279498),(1579,1080977170870697999),(1580,963870386016215063),(1581,1053944579600334891),(1582,117108525703313),(1584,9150593969141250998304),(1586,1008905284121591904),(1587,12618036865563303231567),(1589,1044962121572991159),(1590,7896044219949998620695),(1591,119856431841329),(1592,1035926881885814886),(1593,8855486620552029077654),(1594,1117019163639873575),(1595,1053962172055666794),(1596,1058470170803470504),(1597,1085495067438088337),(1599,11437373169657520111647),(1602,27112939559),(1603,614091105900292572029103235270),(1604,1008926169741352991),(1605,1062227515372777581783139631126),(1606,2914801757321091604502),(1608,8855473096552094556231),(1609,8486322015906839584791),(1610,1072086299601816092997629239310),(1611,123155772473377),(1612,8855373998671816433806),(1613,1035914785915191329),(1614,8855274878243026100282),(1615,7261384920476589719399252239728646),(1617,1639370192847331371),(1618,123709018071193),(1619,1072086299601847618195087835150),(1620,11143175551487534563366),(1622,936862535235256395),(1623,1040445877024596103),(1625,8523413693231168536719),(1626,113813010571345),(1628,1116979579207491614),(1629,129206509478058),(1630,123705796829329),(1634,1360130521396756497),(1635,123709286514833),(1636,14351864157160289329175),(1637,136351656935481),(1638,87971467567251),(1640,123708950945945),(1641,8302021239699354034383),(1642,13872496542763753201720),(1646,108816532174566936611143718),(1647,136905573720217),(1648,31435871731116144759070751),(1649,93702893101279751723859999),(1650,14351864159359312584710),(1651,3689646084755191750662),(1652,13577348635934461796369),(1654,7674777867756701311112),(1655,16175169712),(1656,1085494517279621265),(1657,10604478497),(1658,1121531013564604623),(1659,916111901088998416896095567906),(1660,950361788171845811),(1661,75264229273503114548084790),(1662,123705729720465),(1663,132506923434160),(1664,815239503753166984),(1665,3689646071011094970383),(1666,136904835916001),(1667,124528251687765581783891993),(1669,13208332681419566997559),(1671,932333094467453073),(1672,9187527987483609186358),(1673,128102769434758),(1674,14942272563556993196047),(1675,1121528812259319953),(1676,85772108693537),(1677,981871589849776161),(1678,136905573703833),(1679,16711590041),(1681,1058470171474780360),(1682,14462706763836066160646),(1684,9150620967646654177296),(1685,1116992772810154000),(1687,93700606493217119598936114),(1690,3689740664197066539031),(1691,119859250954271),(1693,9150296712869919252510),(1694,1523770),(1695,1008926175781453855),(1696,166030215610382),(1697,136905372786872),(1698,1040449725382910150),(1700,12027736552154121953286),(1701,8670938105125499658439),(1703,1117012562408857631),(1704,1117015862554853409),(1705,1085494517749383337),(1706,16107659376),(1707,123155772538913),(1709,8634112156672665083962),(1712,13872496536165609562167),(1713,13208332681419566997542),(1714,16175161520),(1715,11142315362309506523184),(1716,1117005969499996217),(1717,432),(1718,1080962878159519856),(1719,111829881506892948957519927),(1720,981834202427785288),(1721,7674750846159474008206),(1722,14942272563558670942214),(1724,193520556769312),(1725,1121528813870252237),(1726,98967926169768),(1727,13208386729564038815799),(1728,981897980947972174),(1729,1008893188419747873),(1730,1932087675817869326),(1731,86871620329505),(1732,927843788423381007),(1733,108203325485551235583762487),(1736,1117012566838542367),(1737,1008926175781961824),(1738,1080950781652107297),(1742,8892344039765488967711),(1743,1080966172667240479),(1744,132506923630792),(1745,9150512885652569923662),(1746,1080983764853022751),(1747,1080983769819512863),(1748,1085496712611577990),(1749,130869909619354619324129297),(1750,981897980947316767),(1751,16711606453),(1752,1008919576832491553),(1755,1085496717980680364),(1756,8671005666816961405067),(1757,1116979579208007713),(1759,1058470170803527819),(1760,490950640211206178),(1761,8560244127685135614088),(1762,74962256289213459617939489),(1763,99517816111261),(1764,123705595469969),(1765,1080987066475348001),(1766,8671010166567827783815),(1767,1040455771018895529),(1770,8670987641972487307402),(1772,127008023118031),(1773,9150593984536695742522),(1774,981871590654828574),(1775,64078972100324597892792456),(1776,166033839439910),(1777,235851351736394),(1779,8671005660219421368459),(1780,1053965468711075873),(1785,6789226064178855436433),(1786,1080952431926517872),(1787,16107921520),(1788,131953878499359),(1789,131953677172766),(1790,1053965467771551777),(1794,1035914782559707169),(1795,5829828728713110102049),(1797,136349978919002),(1798,16644792440),(1799,203417369329699),(1801,1053965468308422689),(1802,132506251944093),(1804,9150670554528199868616),(1805,1008926173902356513),(1821,123708548259985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567062 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33cc1fc88e3065d 0x123e5da800305e2 0x16c604c80e91769 0x123c054837d065d) (w 0xbc40748099003a 0x2832074c0ef0b62 0x13430440ef8a66 0xa4c1b88901077a)) (q (w 0x2142247c19305e2 0xfe416582cf19da 0x123c0948cf3150a 0xefc00e80a904ce) (w 0xefc04c8bb501d2 0x3bc436401d81d2 0xc400e829306e2 0x2a404c80e9077e))) (q (q (w 0x1a9c6bf86a8803b 0x100c6c140e98d2e 0xc41f7832e891f 0x7404c80f30052) (w 0x7760ee89b48a67 0x1232299c5330d9d 0xec16b8931055a 0x5a40b781710522)) (q (w 0x2be4076816502da 0x20bc5ca8dd91786 0xe0c1df801d0132 0xc8c6e142ad8a66) (w 0x36a42588a77091a 0xb5e0b2816d02d2 0x1eac47f813303b9 0x28ba0eec7010d42)))) (q (q (q (w 0x47c245858b17ca 0x4cc45686a6891b 0x1236026848d01f6 0x1c3c0bf846d0b5d) (w 0x123437b87070e16 0xcc42598949009a 0x8fc0228327095a 0xb5e1c182d705e6)) (q (w 0x12b2246c4431701 0x1ff417982d3162e 0x16ba2c5c06d0fe2 0x1edc3fa880d0fba) (w 0x162c11f833105ae 0x264054806d0fe2 0x36c24682ad0706 0x13400e8533077e))) (q (q (w 0xa4416888d685af 0x1ff417984ad061a 0xb5c1c1806d0fe2 0x14cc06d82ad077e) (w 0x444131871685af 0x177c0b28b730e4a 0x36c16b832f05e6 0xb5e29983bf0132)) (q (w 0x152c6c9811103b9 0x1a0eec5830256 0x7a412981a7176e 0x1e1a781dd1432) (w 0x1c27c84a10a85 0x182c01182ad0152 0xb44490832f005e 0xefc01483050522))))) (q (q (q (q (w 0xb5c076882b0706 0x1e2998099003a 0xefc011c3a51069 0x1e2998007034f) (w 0x23bc08f8c391781 0x10bc310861b1066 0x5ec2018d831576 0x111c256899d0966)) (q (w 0xbbc3e5804516ea 0x26441988927009a 0x5940b484b083bb 0xa42f1882f03ba) (w 0xe0449382ef1322 0x26405480070716 0x47a003c533077e 0xa42ef87291c0e))) (q (q (w 0x77604c80a9009a 0xcba0f4c46b1205 0xefc506858d03ba 0x7a438741dd8a66) (w 0x33a423f843b02fe 0x1c2c40f8c390e0e 0x1bdc38486910e06 0x206c5b286ae83d3)) (q (w 0x3a421d8be908d6 0x1a14316868b0d52 0x4cc08f40e982fe 0x94e35587b70ca2) (w 0x16fc0bf889d01d1 0x4cc26b40e99ad6 0x10ca099c6a70f66 0x4cc07480fb132a)))) (q (q (q (w 0x19342c681e904a6 0x82c3218573141a 0x2a42f181dd0006 0xe041df801d06e2) (w 0x1c299838b0892 0x26a458540e987de 0x19b422288c50e1e 0x307a099c70b0ae6)) (q (w 0x7b410f82350b3a 0x16fc054813303bb 0x7400386f71ad6 0x2a40ee85028267) (w 0x111409985090dee 0x1c00e8d6b0b7e 0x8d429d870e8267 0x35fc1108be908d6))) (q (q (w 0x1c2c0998a4902fe 0x16fc38480990152 0x1c1c342862d1ad6 0x1c074801d0dee) (w 0x248441585de8267 0x4cc0118383047e 0x3a429983bf0132 0x7766f18a0c8267)) (q (w 0x1c041b887f305b2 0x8fe449868683d3 0x11fa129c17b03a6 0x30e4129846708d6) (w 0x20bc38581e9009a 0xcc407483831242 0x14cc09983bf1a8a 0x3a429983bf0046)))))) (q (q (q (q (q (w 0x14cc07481a68047 0x1a6c39b8aca8267 0x95c4ca804f00aa 0x69e6b584330b7e) (w 0x2c0a0f4c4ff04c5 0x184105814d1ae6 0x1240f44253905e 0xc2c0d387f30992)) (q (w 0x94c1be8383065a 0x143c4bb40498706 0x82c6ec81a683d3 0x12420982e90616) (w 0xe0c01180e90152 0x3b429983bf0266 0x12604c801d0006 0xcb4198842f1a7d))) (q (q (w 0x15cc2198617009a 0xab60548596834f 0x3a40548049034d 0x12629983bf0046) (w 0x82c1748d730521 0xba420941a780c2 0x3a4428820b04a6 0x14cc1df81330706)) (q (w 0x26400e800301da 0x20bc0d340498092 0xd8c06d812a834f 0x10cc0268b548417) (w 0xefc04c80a90416 0x124011800701d2 0xefc156420b8a66 0xe0c105882f0046)))) (q (q (q (w 0xca2011c5330266 0x12407483bf15be 0xe0c105882f000e 0x238a003c5330266) (w 0x8c04c80070052 0x2d54669832c800f 0x3b45c6806c8047 0x7404c80230052)) (q (w 0x8e0038533077e 0x3b421b815300d9 0x2640038029003a 0x7419184b0803b) (w 0x264014816502d2 0xd44581401d8046 0xefc00e832d065e 0xd2a00ec0070a66))) (q (q (w 0x307c5a34023874a 0x8c58e40498e16 0x14cc003801d077e 0x1c0908436800f) (w 0x17fc1af401d8046 0x181c22b83bc8047 0x6ac506889508fe 0x1ed43b087b303b6)) (q (w 0x9ac00340e98f6e 0x4ce1f78bb481db 0x1c32105c3b10132 0x1a8c3a586c5046e) (w 0x2d1c3db832d06b6 0x1c6407383bf112e 0x1d2c36282370416 0x7400380990622))))) (q (q (q (q (w 0xcc4011420b81da 0x3c439983b70772 0x2641b880a90e32 0x2482011c0ed003a) (w 0x1c340074253874a 0x94c19688df008e 0x8c1df80e70132 0x8e1058915000e)) (q (w 0x1ac01883051599 0x3b4003809901e2 0x1c4c11b86b681e3 0x39c1df85391752) (w 0x8c11a8b4301e2 0x8e07680070132 0x1c4c2f3817f1645 0x2a43118b0f1886))) (q (q (w 0x1c07380ed0132 0x2d0c04c839681e3 0x2a4110820b846a 0x28bc31586c884a7) (w 0x2d1a129c25302fe 0x15ac12987530416 0x3b42b985c70d0a 0x171c5cf84268417)) (q (w 0x63c4a48573032a 0x13e41c18b7b062a 0x376429386430892 0x1a407380ed0416) (w 0xbcc174800701e2 0x4cc01180f105e2 0x35c09940238132 0x8e04c80070046)))) (q (q (q (w 0x3c600381251201 0xa4c1df83bd0e31 0x3ba099c3710152 0x1c6414983710152) (w 0x94e076820b877e 0xcba156c1ab0b55 0x1c0118253024a 0x1a140f888c28047)) (q (w 0x5fc05482690e2e 0x264076802301f6 0x20bc3564253800e 0x5a45b980230e7e) (w 0x94c00e80990e52 0x4ce303813284a7 0x3b4092820b0659 0x3ba105c253000e))) (q (q (w 0x190c38c8b810526 0xdc4054820b0bce 0x82e04c816901da 0x11a41cd844305f9) (w 0x39c59c8099070e 0x1ac0188305065e 0x2832129c0070416 0x2bcc1ad89771916)) (q (w 0x13e44938395051a 0xb5e1b88447088a 0x39c00e834f0e65 0x2a41b7800701a6) (w 0xe6c076871906e2 0xbf404c800701ce 0x181c20a80e885d3 0x2bcc03a8a0d06b6))))))) (q (q (q (q (q (q (w 0xb5c1748bd504d2 0xc1438c833104a6 0x39c06983b7065e 0x2a4105806b0062) (w 0x74003809906e2 0xc6076802301f6 0xcb457983551605 0x743f683bf065e)) (q (w 0xc4034802301da 0x35c367401d800e 0x3c2003c007003a 0x1e018800705e2) (w 0x1c1e0401d964e 0xc61cc80fc8047 0x15c418e8c4b03a5 0x1ae5068d6b0be2))) (q (q (w 0x3a614784010061 0x22546b5875516dd 0x3c605b836481db 0x3bc1cf808f0505) (w 0x10cc02b82990672 0x11ac23387068417 0x20a40bd829308ae 0x1acc11d80f106fe)) (q (w 0x28343038d6b0b7e 0x94e29086ff1a76 0x1d0a10cc2190ed5 0x30c4dc428384ce) (w 0x6ac07f42d78ee2 0xba63ac827f04f6 0xc364f480071705 0x26b4191c2690df5)))) (q (q (q (w 0x9e450682e90be2 0xb5a1afc76f04f6 0x283430386fb061a 0xd7e174826906be) (w 0x9dc1b1c1d71ac9 0x9fc41643658472 0x97c4d6436f84fa 0x3ba12fc27b04f2)) (q (w 0x9f413c837d8186 0xe1c1868770870f 0xe1c12f876e870f 0x10460943238646) (w 0xd7c3bc83230886 0xd7e1af87790976 0xd7c1b7c51f06dd 0xd7c191875886bf))) (q (q (w 0xd7e08886fa8647 0x1d621c3c38b07e9 0x28d422f439786de 0x1ddc13c827f02fe) (w 0xa42191c3230733 0xfdc3ba439b8a22 0x9fc13c8924873f 0x9fc186877684ff)) (q (w 0x180c316876f05ae 0x9a437d868504be 0xefe51c8776876f 0x182a200cb3d0abd) (w 0xc4407e44138316 0x17c43f0839e882b 0x110c3bb827f0c62 0x9ec13c8415049a))))) (q (q (q (q (w 0x1de4191877b042a 0x1d641b783b705d2 0xedc1cb436f876e 0x1dd41988ca4872f) (w 0x1bec3f083190d7a 0x3bc12f85ef016e 0x9f413d82790d0e 0xdbc3b883230ef6)) (q (w 0x9ee2218ae484bf 0x97c3b7830d0731 0x2dc44086bc8647 0x306419187711372) (w 0xefa191c25f0ede 0xe5c342862d04fe 0x9fe1db82e90ef2 0x9e613e82791849))) (q (q (w 0xe642218a870c85 0x9fc3bf82790ee2 0xba41cb8c190ef2 0x97c3b783b7042a) (w 0x1dca13cc3230eea 0x1de416b8111070e 0x1bec17483971832 0x1d6412f876f04f2)) (q (w 0x100c36e425f876e 0x9f612f828284f3 0x97c3a1826b06bd 0x9f43ac82790ee6) (w 0x9e623a882884bf 0x23c41a585110c09 0x1e3c53b84bf05f2 0x83413086f518f2)))) (q (q (q (w 0x664280843f13ee 0x3940028003101e 0x396305818d0886 0x3f213ec4430e75) (w 0x39413e8395061a 0x2bd2072c48d000a 0x34dc57f427d8712 0x394133826b081a)) (q (w 0x150407e872a81cb 0x394221891f0e76 0xa0e1538ac484ff 0x9fc20288570aa6) (w 0x97c05540e581ca 0x163c2848a908157 0xd84272427f8aa2 0x116449984f685af))) (q (q (w 0x5ec45a88b685d3 0x29d462542f983a6 0x97c2df8aca8647 0x1aac09e885486bf) (w 0x21d21b7c7d70ea6 0x1c621c4c25f04e6 0xac614982b10882 0xf8a1cbc1db1445)) (q (w 0xe6612f813b0ad2 0xa4209bc13704a9 0xe2c01842559462 0x13041838856873f) (w 0x956221884304aa 0xede3c68d69168d 0x56c10c874d1929 0x35ac51f805b03a6)))))) (q (q (q (q (q (w 0xefe12f86871126 0x203471d840b0521 0xcd419d8975073a 0x1d3c2b4865308da) (w 0x56c63a88550e9a 0x1a1c44988ef03a6 0x2d1c5a183b703b6 0x22145a1433584be)) (q (w 0x102c57588bc8817 0x2d1c19a80531a56 0xcd61db8a0d10e2 0x102e12f80590aa9) (w 0x1c2a20ac25f1991 0x9643b4841504d2 0x2242b0840b03aa 0x28bc6198221043a))) (q (q (w 0xcd43e087350ea6 0x224c342856b076e 0x9a43b443358d0e 0x1552220c259085f) (w 0x1f2422085ab0026 0x28bc61982210112 0x1a142b58d2f0ac2 0x1cd43eb87530f82)) (q (w 0x3324024444184be 0x15ac11085610882 0x1cd43e08a2f0d0a 0x110612f8c330ea6) (w 0x10940548b830e31 0x28342c687530866 0x72c32e822088af 0x1a1442a856b08ae)))) (q (q (q (w 0x1f5c3a987350f82 0x110612f84411866 0xd7a22bc143024d 0x35ac3b580550396) (w 0x47a1afc0c30866 0x18da22cc25f1a2a 0x3bc1e8810f002e 0x97c1ba8b210866)) (q (w 0x7b42848502891b 0x12c617f82908943 0x56c0b08d630e59 0xc861e98320897f) (w 0x182a264c95d1485 0xbe534802f056e 0x264215bc0c30865 0x213226bcbd512d6))) (q (q (w 0x13e63e7823f847e 0x1a1c4498d031221 0x3441e2451184be 0x14ce19988368a4f) (w 0x4a4093804d194d 0x3334376453b84be 0xc945c0454b9bea 0x13e445687c90886)) (q (w 0x2400280671292 0xc9602687690ea6 0x9520a3c1471a1d 0x8dc09b455381c2) (w 0x190c1b88a20826f 0x8dc5d24583934e 0x1b340028583145e 0x35ac2df81f10a96))))) (q (q (q (q (w 0x9ac3a9803f121e 0x28bc110458394fa 0x1aaa2c5c215046e 0x303c09b832508ae) (w 0x152c18f82570d9a 0x9ac3a985730b8e 0xc9637685830f3a 0x2ddc107839b0fad)) (q (w 0x142422186ab12ca 0x8dc282843f026e 0x4842c58125181e 0x35ac2e3866d0b7e) (w 0x3843a9879d0ae6 0x2a406f8099012e 0x152c3668009064a 0x33f435540999bee))) (q (q (w 0x1cd41cc872f0f6e 0x8dc04c878d0f82 0x152c366826b0ea6 0x1bb204cc42f0dda) (w 0xb7450b40df881a 0x2761c7809c8243 0x19e209bc25f11f9 0x97c2ae432584be)) (q (w 0x612f8000871f 0x159a1cdc25f0ac9 0x97c2ea442f84be 0x152e12f87208a0b) (w 0xa222aec25f0bb5 0x97c2aa428984be 0x156612f85588aab 0x2d322b2c25f1009)))) (q (q (q (w 0x97c140456784be 0x160e12f8b4a8503 0x24322c5c25f0c9d 0x97c49f459784be) (w 0x16c612f890a8b5f 0x7e22e2c25f19c9 0x97c6ba41f984be 0x176e12f8c948bab)) (q (w 0x339a2ffc25f1279 0x97c1a3460584be 0x182612f88da868f 0x34d2305c25f15b1) (w 0x97c507461b84be 0xf8e12f83e28c63 0x36aa0e2c25f0389 0x97c0fb463784be))) (q (q (w 0xb1612f82c483ef 0x882105c25f0415 0x28bc12fcd6b0b7e 0x10a45f9464f8ea6) (w 0x71622681c48ca3 0x2ed232ec11919e5 0x1b5431840318062 0x33cc369868f0dce)) (q (w 0x35ac2b88d408cf3 0x248c03086788d17 0x213a33cc26b0806 0x48a34dc69103b2) (w 0x1c0a34fc8511b3a 0x184247437786ee 0x123e1fb892300d2 0x1c193885d16e9)))))))) (q (q (q (q (q (q (q (w 0xfc44b4892305e2 0xd1441b46b785e2 0x1c0a35ec6970ea6 0x29bc33f86190426) (w 0x250c16788d71bbe 0xfdc247804d16b2 0x19e400180f30e32 0x2432d892300d2)) (q (w 0xfc41d283710d6e 0x3ce1788403116e 0x1a44383817f1105 0xada33fc6f70e16) (w 0xddc33f86bd009a 0x55c07985e307e6 0x1a4030804d0806 0x1c641fb848f1246))) (q (q (w 0x1adc004865b0cf2 0x3ce17883f1074a 0x109419885850765 0x7cc111415789ae) (w 0xdde2aa854a85e3 0x33121d9c5690ab9 0x28d45c843f383b2 0x15cc3268ac0891f)) (q (w 0x2834277810689af 0x8ec05b8b110b1e 0x8e4574852e820f 0x15762c581d289df) (w 0x2e8424d84551479 0x9bc2b483970cd2 0x1b3222ac6870c82 0x4d409687b71b92)))) (q (q (q (w 0x161638586ed1b2a 0x178e46b899318e5 0x27da33cc2a711d5 0x2984311467f8886) (w 0x1af606684568d6f 0x40a367c1350df1 0x1a0a36ec0cd013e 0x512341c6850ad6)) (q (w 0x133c5d046fb8676 0xa646c28a0c899f 0xfae1f580ee8e43 0xea20ddc1bb0ea5) (w 0x11fc218823508d6 0x11da1d4c5730ed6 0xb2630b88a30592 0x10ba23bc5670b35))) (q (q (w 0x2ac2198057021e 0x2ae388874d07c6 0x13622b3c1e31aa5 0x34443c042c98592) (w 0x196426c472f8ea6 0x1d561ed83b28e87 0x152a065c5590195 0x1d6620a858707b6)) (q (w 0x74a3b7c0b1147d 0x34426e477182f6 0x1dce0bf822089bb 0x11fc2f8846b172d) (w 0x16bc2cd4775941a 0x1de62218a8e8eef 0x23223bdc5590bb9 0x22523bfcb4f1176))))) (q (q (q (q (w 0x8fc3b04781901a 0x4f43d9423f8f6a 0x4a4093478f8d4e 0x4a401681268f3b) (w 0xb403d47cb81ce 0x2142016c129006a 0x1f2c094802d086e 0xb63e58129055e)) (q (w 0x1d82157ce050f65 0x2d3c09146cf8d9e 0xb4c3e588510fbb 0xd46c347e1805a) (w 0x1ad23f0c7cb0fc2 0xb43e58657080e 0x2d3c018822e880f 0x14051834b07f2))) (q (q (w 0x101c06d8103005a 0x40c3a387e10252 0x4a420380db1a02 0xa42117c7e1000a) (w 0x1442289b701d2 0x36c08180a3105e 0x239c4fd87e10252 0xb43e5822f10a2)) (q (w 0x3a61fc8b24805b 0x195c117c8850245 0x3845d140e981d2 0x35c2a2812687f3) (w 0xb42018d57192e 0x3541fb812907f2 0x1b54373853a87f3 0x3ec31280851ad6)))) (q (q (q (w 0x355c06b802d04d6 0x1516417832a880f 0x325c06b8493080d 0x115a203c1291aae) (w 0x302407e44579002 0x35c03182370927 0x9ac07d8bbb0152 0x1ca2312c7a30ec2)) (q (w 0x18943a3c80111d2 0x6a43c04625805a 0x2bc402587f3171e 0x1894033845705e6) (w 0x1896203826b07f2 0x30244cd830d0889 0x2a406b8063046e 0x3ec03384571776))) (q (q (w 0xfe43d1876104d6 0x2a82031c4070c4a 0x35c02581b9037e 0xbdc3a38bbb00be) (w 0xb4094862500c6 0x18e147840707f2 0x14ea0dcc6511475 0x17640ac87170226)) (q (w 0x35ac1e283850e4a 0x9ac07d83f9005a 0x35c3288b7e851f 0x18c1fc828f05ef) (w 0x2eec06b81b8851f 0x18c20383f9051e 0x6e6033879c80c7 0xbdc417838d0629)))))) (q (q (q (q (q (w 0x3f20dcc3f90372 0x35aa147c0d701ee 0xfe446742f78a76 0xe1441085f8870b) (w 0x6e414780fd01ee 0x18c20383f90252 0x1ca404282f68373 0x9ac07d802d1776)) (q (w 0x101c0dc87b10e4e 0x124c1078314851f 0x35c0928075046e 0x6e43b0828f0152) (w 0x4a413580fb00c6 0xc343c7406387f2 0x13431d8125915a 0x35c35181d9024e))) (q (q (w 0x1b720dcc12915e6 0x252449084e71a26 0x2264026812503ae 0x9ac07d86ad024e) (w 0xb409489890372 0x1ba092caf301ae 0x2bcc06b802d0252 0xf241558a1e80df)) (q (w 0x3f4037800914e2 0x2bcc06b802d024a 0x18e203806307f2 0x2612037c40d1a31) (w 0x1dfa092c0630252 0x257c50d41b99212 0x4a40dc8d1901ae 0xfe40948125086e)))) (q (q (q (w 0x52c031412580c6 0x4966798063824a 0x49609281291979 0x4940dcc40d0245) (w 0xb2c50f412580c6 0x83e031812511ce 0xf02147c3830781 0x25e41fc820f0062)) (q (w 0x3441e44031841e 0x4944fd820f0062 0x287c473403180c6 0xc4031885106aa) (w 0xd641a887dc841f 0xc60318031041e 0x20fa00ec01d129d 0x1b3c016826d03f6))) (q (q (w 0x73c03183f91c36 0x1982107c063024a 0x2084676435181a2 0x214447389fb0252) (w 0xd641a888c086b3 0x10dc4fd802d01fa 0x235450f43598252 0xd64094843711ce)) (q (w 0x8d460480fa870b 0x29c429e80a901ba 0xec41a85f90576 0xd641c2822713ae) (w 0x27ec42888e7005a 0x1b3c1fc8129086e 0x18c0948031086e 0x226c50f4031841e))))) (q (q (q (q (w 0x4941fc88e701fa 0xc60318031061a 0x1ea031c40d19e5 0x230401d89ff008e) (w 0xe2c3e18527150a 0x239c4fd802d0252 0x27c04e412590a2 0xc401688c10f72)) (q (w 0x3f204ec8e713f6 0x494016804b11c6 0x3f2025c09d0012 0x66c08580a3105e) (w 0x2c01c88f700f6 0x2f1c09281af008a 0x27ec473809d10a2 0x69a107c1290062))) (q (q (w 0x238407e80a312aa 0x83c0258047022e 0x27ec0948125013a 0x98a023c85111ce) (w 0x276133804b840a 0x5dc66688c1035e 0x27ec018802d0252 0x272092c04711ce)) (q (w 0x2760948031178e 0x11a06ec0dd1555 0x27ec4738009013a 0xabc201889a813b) (w 0x37407d889502fe 0x214447389fb0252 0x42c0518ab9008e 0x23dc03d81d70336)))) (q (q (q (w 0xe404e81a9008a 0x27ec0948bc70016 0x2e092885111ce 0x2f1c00680390205) (w 0x2c46080d1013e 0x239c4fd802d0252 0x17d2005c12510a2 0x17aa006c00b01ea)) (q (w 0x6e4005800d110a 0x1034117400b8016 0x34ac0988c1e801b 0xc4134800a805b) (w 0x135c160831c8017 0x23340ed833b0a9e 0x310a018ca0d0be2 0xaec1e440458732))) (q (q (w 0x8d45a8853d189e 0xe5c0d5867c808f 0x76c31189310cd6 0x17040ac816502d2) (w 0xc40238622813b 0x1c4c005876b115a 0x5c42e0815902d2 0x2a12018c16f02da)) (q (w 0xe041b084e712ba 0x2743118725078a 0x14cc01881d703b6 0x17040228127009a) (w 0x176438b81430016 0x310a018c26b02b2 0xf22022c0a913b2 0x8d45a8853d1546))))))) (q (q (q (q (q (q (w 0x2df446e8314808f 0x1dac5d2862303ae 0x18b40228047168e 0x5fc6b586850b7e) (w 0x179c0b8816d02de 0x1c5c0b480310c86 0x9ac00587130e52 0xc60a1833704d2)) (q (w 0xc404a8143022d 0xc601880e1078a 0x308c29e81a110a5 0x78c26f8852808b) (w 0x116022807900f6 0x1d2c35c879f0ead 0x2eec13580d70016 0x302463040478062))) (q (q (w 0x35c5a180a90016 0x11c0188bbb04d6 0x1c1d2839f04d2 0x11e0188bbb0012) (w 0x11c3378367143d 0x2eec06b805f0286 0x9ac0a180450062 0x2eec06b805f0006)) (q (w 0x79c02140458062 0x35c02280a502ea 0xc004805f1776 0x2252018c1430062) (w 0x176c6b540438b16 0x29846fe404583b6 0x10a46f481291c26 0x1d4413883fc808f)))) (q (q (q (w 0x2a4134876704d6 0x37a46fe86eb1776 0xd24023866b0852 0x10a47098dfd0dd6) (w 0x17e06d895a808f 0x20a203cc42f0c11 0x33da03dc8170bae 0x139c3e7409d83e2)) (q (w 0x75c296846b09a2 0x28ac0f540a58662 0x116c2a187c7098a 0x216c11084ed0152) (w 0x18b46b585bf0892 0x14241e9879b0d0a 0xc343e340d18a46 0xb14199878b02fe))) (q (q (w 0x148c1c487cf01a2 0x24b43cd8837014a 0x1efc39883d307b6 0x15cc33685c7042a) (w 0x5c25240a58a42 0x2b4c46b4017802a 0x37621c861e81a3 0x386391820b0f4d)) (q (w 0x1d143a486890e9d 0x45e19889f48207 0x2ab2092c3530839 0x13bc1dc41598886) (w 0x596403856b0c06 0x180c5908a070f05 0x2de0818685016e 0x40e0f883750ebd))))) (q (q (q (q (w 0x1b3a0b6c1111c35 0x376c2c3416f8222 0x64c1e987fa82e3 0x1e9c649848c8343) (w 0x32120d3c7070e5a 0xd0c40b41af8a0a 0x79e2aa86348373 0x7520f5c5591a49)) (q (w 0x294a102c15d02b6 0xcec216420f8a2e 0x1d42117c7910fae 0xaee07f876b1226) (w 0x1f12162c25b03f1 0x5d40f243158a56 0x35945298247120e 0x1d62123c4bb131e))) (q (q (w 0x6c513431d883e 0x1d9c5d782dd026e 0xc442728cff0966 0x75c19883378ec6) (w 0x1d8c3b685db10f6 0x26cc0888d3f021e 0x814506858d0622 0x5bc6b5857100b6)) (q (w 0x642cb416f8232 0xb8c00d89ac8693 0xb8e2cd85d10736 0x26cc08683491222) (w 0x1e8c70d875f0a66 0x16c102816f0f4a 0x35ac2c685f10ae2 0x5be1888119141a)))) (q (q (q (w 0x1a640eb8369066d 0x28fc31885db021e 0x35ac38a876300b6 0x22141e5433782de) (w 0xcde08883368693 0x4a434f8369086d 0xcde0b78119066e 0x1a841b48151086d)) (q (w 0x4b40a786c286b3 0xd6469b43698dc6 0xda43d287230c62 0x386a0b7c16f066e) (w 0x1b6a19bc11906d2 0x36b21acc111048e 0xd6c570436982de 0x1d84318869902e2))) (q (q (w 0xd641b487630e2a 0x221434c43818222 0xd5c1b943858d76 0xd661ac83690702) (w 0x3e4230807710b1 0xd5c533886719fe 0xd661ac89e48703 0x1aec5c68ad50ec1)) (q (w 0x21c434c835b1a0e 0x1d8c50685730c62 0xe260c9876d0e2a 0x103c50f89210cf1) (w 0xda41ac8388872f 0x33c08243598222 0xcb4361829100ee 0x1c9411a823d15f2)))))) (q (q (q (q (q (w 0x24ec4fa8461195e 0x219c67f80f915e2 0x2eb409284bb0f5e 0x4161c0888880ef) (w 0xcb40bd804d1221 0x6842c3412588d2 0x1b0c5c687a30343 0x18c4350835b1a0e)) (q (w 0x46418681930ae6 0x1e0c3d787a50e46 0x1b7a11ec16f06b2 0x4644e98db1029e) (w 0x4a44448d3e86b3 0x8f409a816f06b2 0x8f619d883682df 0x15821b4c33b09e1))) (q (q (w 0x8f43d14381882a 0xe262bf87830f56 0x103469b439982de 0x10c21ccc399073f) (w 0x376a0efc1df068a 0x18c434c4345861a 0x2f721e0c7150ec6 0xf061e08b47171a)) (q (w 0xfe61e9830d0325 0x1d82141c39d0505 0x101e3b68793144a 0x1ebc3d588cd0e91) (w 0x107e09a8d3e883b 0x10c668d88850d85 0x1d6c3b683690ec1 0x124e19d82c888af)))) (q (q (q (w 0x4443b083450b0d 0xf046cf43458732 0xd160b78399068a 0xf06226844f09a9) (w 0x35c21a2c1110689 0xd0c196832b0506 0x13c402683310682 0x1eac3d781db0d16)) (q (w 0x13160d581848507 0x13466b5857103b6 0x114c14184d78f52 0x1e943918399042a) (w 0x5bc1a287ab0ebe 0x1da2141c3451272 0xd1420e4399919a 0x1b3a0b7c16f0506))) (q (q (w 0x4b40988119070a 0x386a141c11102de 0x4b408c82830862 0x2d7c34c416f82de) (w 0xb8a141c75b0ec2 0x10cc50685f1021a 0x14cc6b58571040a 0x764351869d0d4a)) (q (w 0x4641418b410d16 0xa0e0b7849507d2 0xa0c25d8bf1116d 0xe6c2d1428382de) (w 0xd1622b876885c7 0x165a20ec64d0925 0x37dc0b744578022 0x181226fc283047a))))) (q (q (q (q (w 0x24ba276c04500aa 0x11226fc16f09be 0x1ec439384ef80b6 0xa0c26f87850f6e) (w 0x137e10286048507 0xbbc25d8b3518a9 0xa0c0b7850581e6 0x11402689008a2f)) (q (w 0x1cf43e282ef0a4f 0x145c141816f0fae 0x13c402687e68a57 0x1d8c38a8769008a) (w 0x1a2c19882ea8a5b 0x14b46fb81db09e2 0xa0c28b852b05de 0x149c3db42eb82de))) (q (q (w 0x145c17587270f62 0xa0e0b7828305de 0x55e026837102ad 0x3782175cc370325) (w 0xfdc141451782f6 0xfdc0b7428382de 0x464592816e8a4f 0xd54193452b8506)) (q (w 0x3a42954327854e 0x3a6141816f0232 0x185c3728ad50de1 0x26ba141c1930ae6) (w 0x28342c683c90152 0x100c0b7828314ae 0x5bc08c8b2502de 0xd563bb85da8507)))) (q (q (q (w 0x1b6a295ce0d02dd 0x27fc475452d8806 0x46413642ab8556 0x15fe05c85968a9f) (w 0x1cd22d1cb7102dd 0x64a2e8c15b1bc2 0x185c18685d795aa 0xa0c29585eb8ae6)) (q (w 0x4640b78b250b46 0xa0e52c80fe82df 0x1f5a0b7c52702dd 0x1f1439e879109de) (w 0x1da46c480448a4f 0x14ae08c87630e2a 0x43c00885550c89 0x356c55381fb0242))) (q (q (w 0x1db43b087670e82 0x185c3af87150eb6 0x11c411345a38ae6 0x68205acc89016a) (w 0x5bc05a8d3f0232 0xfc31e85a316a6 0x13340b78447155a 0x5bc2238a66816b)) (q (w 0x21c3cf80ca8343 0x5c400883b1147e 0x1db43b0874103f6 0x24420b8c7150eb6) (w 0x1bc437381ab08aa 0x14cc102868b0dd6 0x19b40b7805b0dd2 0x1b946b585710ae6))))))))) (q (q (q (q (q (q (q (q (w 0x5bc0d081710dbe 0xab205ac0b50806 0x4443d387a900b6 0x5c60b78d3d1b5a) (w 0x216c1fe81830afd 0x1ba436a86e71996 0x1a142b582150de2 0x5c469e840303e2)) (q (w 0x2d60b780b50342 0x64a0b8c95916b9 0xcbc19882b3170a 0x212c1a682fd0656) (w 0x31bc34541838006 0x60c02680650222 0x2d40b78d4f03f6 0x32245a98d3d0342))) (q (q (w 0x148c17441839a7a 0x4443d389470876 0x30c03d8193014a 0x18b447a81d70152) (w 0x7c4342885507fa 0x6840b78d4f0472 0x60e69f8d3d0306 0x18c43548afd116d)) (q (w 0x1d443df873103f6 0xab607581fa844f 0x27f41e18371133d 0x13408f80a9055a) (w 0x2b744908969065a 0x1a1447a8a0d0b1a 0x175a113c22705d6 0xffc11382d902e2)))) (q (q (q (w 0x1262113c5730c2e 0x12cc0b882d90ce2 0x33bc05280b90326 0x161c1fe89e10032) (w 0x215411c885b03ae 0x15ac31e822703e2 0xffc0b78685007e 0x68469e81831c1a)) (q (w 0x2d60c18b71016a 0x4646c083691b4d 0x5c669f80b51b22 0x185c0fd80eb0bad) (w 0x1e942b040eb8ae6 0x640c1c1110b8a 0x8e442d83fd02b6 0x36440758b5303e2))) (q (q (w 0x34fc0b786850ad6 0xd12075cd3d02e2 0x3ac2238ae5016a 0x315c26f417182de) (w 0x15c408c81fb0022 0xcd40d0c7c11ad6 0x1c6c276422782de 0x13c419d82b38f0e)) (q (w 0x3ac706822705fb 0x111c5728171016a 0x3aa0b8c16f01d6 0x60a0b8c17116e2) (w 0x6841a24183817e 0xd1429382fd0a4e 0xba20d0c0b502de 0x64c05480a50876))))) (q (q (q (q (w 0x68419a4227944a 0x3fa0d0c16f016a 0x2fa40e682e996d2 0x1d946ad804517a2) (w 0x1c543b687670ed2 0x18b42b9864d0ec6 0x126a17ec16f0d0a 0x246421d80ff16d2)) (q (w 0xd1639e87cd0fa6 0x1f1c3de872d0989 0x1f942278604869b 0x76c1a6846d17a2) (w 0x4417e83451bee 0x15cc32682150fde 0x35ac2b886850c5a 0xfa40b7803f0c7a))) (q (q (w 0xf8457342fd8622 0x101c39c8be910de 0x1da43b28d5b0e82 0x1d8c38a876d0ece) (w 0x1d3a1a2c6850c5a 0x2f421b4c7c9119a 0x1d444fe8c5b05d2 0x1f942b983110c9a)) (q (w 0x1a14316836908da 0x89c1fe42e982de 0xba40f8823910de 0x38341b48df708da) (w 0x68418882fd068a 0x5c434288f50c5a 0x3ac1f4816f016a 0x144205ac0eb16e2)))) (q (q (q (w 0x103437840eb8b16 0x126c54b80fe82e3 0x1924334850d04b2 0x68634288f50ad2) (w 0x96c28642278876 0x1a1447a85690cd2 0x53c364425b8876 0x2bc30242e98dd2)) (q (w 0x10ec0d58a46815f 0x1bac37486d50dce 0x2f4c6e084d885fb 0xe7a1a2c46d04de) (w 0x1ba205ac0b507ee 0xa2c1ae43c3881a 0x8e40c183fc8517 0x12c20c1c1110e46))) (q (q (w 0x25f42a58971108a 0xf6c1f08bbd0326 0x442e2858707a6 0x1e9439181fb0006) (w 0x4443d7818316a6 0x60c2068d3e8307 0x2d40b78d371a7a 0x7ec58d8d788307)) (q (w 0xcb21aec5730c2e 0xd9422243fd9242 0xd741758c03049a 0x2dc21aec5730b8e) (w 0xba43d9440787ee 0x5bc1ae840685d3 0x5be0c18e0d016a 0x1bb457588d10dbd)))))) (q (q (q (q (q (w 0x15cc30b8403116e 0x38342b986170bae 0x101c0b780b50306 0x4743ea40b58306) (w 0x5be1e9833b1196 0x60e2b486691479 0x248464382a51c31 0x1a9a1aec4451086)) (q (w 0x11563d986c9110a 0x138a166c2cd0921 0x23741e4829112ba 0x11c6214885503ae) (w 0xb3625d82cd10cd 0x1d4c3db83490d55 0x2ab406e88668693 0x12ec536849081bb))) (q (q (w 0x14544258e188963 0x131621f850102ce 0xcb21b5c36b0961 0xdaa26fc32b1a96) (w 0x107c05a436b8716 0x1f3415e87ae883f 0x4b4098838489c7 0xe140888430870b)) (q (w 0x2d408c841f025a 0x4645c6869e870b 0xe1409a8406883f 0x30d46d040b5816a) (w 0x2efc0eb876b046a 0x2d423d838590ce 0x14d428c8360880f 0x296c148443190ce)))) (q (q (q (w 0x13b41858d7a89db 0x350a185c0b5145a 0xf744d284ed91f6 0xc2c1eec47b0842) (w 0xc2e05a84070892 0x159c4238a9f189d 0xd82210c47b0386 0xc2c210c42114b6)) (q (w 0xc2e05a84070892 0x198a203c47b11ad 0x8cc136450197c6 0x101c05a44fb89f6) (w 0x8142ed430b8616 0x32743ad45118ae2 0xc2e18583888a2b 0x15541c4c29d1359))) (q (q (w 0x18f455381210c8a 0xfc08786170be2 0x1d9c2b98a0d05ba 0x1c543b2875b1ab6) (w 0x111c2668aad0222 0x18b406e87668a47 0x1c84342833105ba 0x1d6c6c48299106e)) (q (w 0x64c08881190eca 0x376185852301fa 0x148455682270f51 0x1e94391875f099a) (w 0xfc31e87a7088e 0x148e06e830b016a 0x1b0c293c2490b39 0x3f40c980e10166))))) (q (q (q (q (w 0x121404840b38f06 0x24627284e7097a 0x2ca070c10d0b15 0x2d418580dd0a46) (w 0x2cc088852a8167 0x1e0c27787aa81bb 0x2cc06e87230f4a 0x22da059c54f1a7e)) (q (w 0xf7206ec449145a 0x2c64423430b8842 0x90e121850f185a 0x17cc59d829318d5) (w 0x12142b882f8890b 0x2efc43381d70662 0x11ec06e805b0976 0xe14224830a81bb))) (q (q (w 0x2d405980dd08f6 0x22da06ec0b500a2 0x14f4115822d0992 0x2cc56980b50166) (w 0xed46fb422b816a 0x28342f8805b147e 0x8ac06e80b30326 0x37da06ec0b3125e)) (q (w 0x22dc24089ed0e3e 0x37405a8243016a 0x376059892f0166 0x1e2115c9d71075) (w 0x8ac0c985870182 0x14cc043869903ae 0x362451f86310bb6 0x35ac38a87630232)))) (q (q (q (w 0x6fc6b24079816a 0xbf20dfc9311b6e 0x1334201803f0c7a 0x1e603c8447037e) (w 0x100c2c386e70c11 0x8b630485868457 0x1e606e80790165 0x1b32121c4ef0f91)) (q (w 0x1a2c0ed87c1015e 0x227c02d8a3f040a 0x14ac05a8d6b0ae2 0x10ca057c0dd00f2) (w 0xbe650685f1076a 0x3042c187c10459 0xbe6299843305f2 0x8f43e085330459))) (q (q (w 0x2a5417c8057085e 0x15e50686070532 0x12fc02b87bd0485 0x2bc0c986850c5a) (w 0x15e06e80790a56 0x1d6a03cc0510169 0x15c03c878d0566 0x2442228ada80af)) (q (w 0xcc419e86991082 0x209437d81450ed2 0x149c63640798716 0x1d9403c81930416) (w 0x16c1f481190e2a 0xe2c28789f080f3 0x236414987da8123 0xfc44c582d90152))))))) (q (q (q (q (q (q (w 0x14cc11540af8716 0x18b406084bf0b06 0x2bc0c98685147e 0x15c06e80b500f2) (w 0x143c4e040578166 0x8d42ce40798716 0x15c49740af968e 0x2dc405940578166)) (q (w 0x1124210405780ae 0x153a059c47b0862 0x193416440c180ae 0x25cc22d40dd8ae6) (w 0x56c0b0872d174a 0x586342862d0ad6 0x205a105c18b1855 0x8ae1588433120a))) (q (q (w 0x20a211ecad50e95 0x1862121c17b15de 0x1de2158c2ef07a6 0x3052159c47d17ae) (w 0xfd44c8812b012a 0x4a454282a7064e 0x154204ac3af05de 0x41c35d412b8a12)) (q (w 0x11e02387b4820f 0x392159c4430565 0xd0441b42c987ee 0x6e61f081b885f3) (w 0xfd217ec3d30ca9 0xa820abcbd502ae 0x30c05f80b90ef6 0x1540f981368543)))) (q (q (q (w 0x1a142b584330446 0x88c02a81f88617 0x133c14f813683f3 0x88c5d983af83e6) (w 0x1d9438a876302fe 0x1a142b587670e82 0x7e60bf81f8876b 0x4742d5839b1319)) (q (w 0x25021f4c0b9017e 0x8e14882a50046 0x47a1f8c9ab1086 0x47e41985bf03f2) (w 0xfd602e85590af1 0x166a210c0870026 0x28cc4c844858baa 0x12f659a88b70976))) (q (q (w 0x604388874d0909 0xcc428044858e9e 0x1d2c2c388371172 0x10e45c484f2897f) (w 0x22dc4ff893a8993 0x10e42228bed0966 0x139601f863d049a 0x2b6a277c30d0fed)) (q (w 0xa0a280c8c519f2 0x1a1447a84f706e2 0x80e10185028507 0x302a291cc911249) (w 0x1d943b6875b08da 0xa7c4f7454b8ed2 0x18b423688e5165a 0x16fc0bf81ef0d0a))))) (q (q (q (q (w 0x31400f454f9ad6 0x108c45689ef00e6 0x32443be86ab1a16 0x16fc0bf81ef0f1a) (w 0x1e4430a86ae803f 0x17c46b5801f0a9e 0x7e342862d141a 0x12ba039c0c513dd)) (q (w 0x2d0442744238966 0x41c3b644af9872 0x58a083c1930b5a 0x2c33d416382d2) (w 0x20401389428a9f 0x132e2658500804f 0x342a2acc0691839 0xdd413f407380e6))) (q (q (w 0x159e2c8859a84ff 0x12042bfcacf0a71 0x164625988688b07 0x35bc22145a397da) (w 0xa4c12145ad8872 0x171605e85968487 0xf6c1f082f90765 0x1bcc04185490a9e)) (q (w 0x85460f870b0e0a 0x2d4381870f0e0e 0x20c2a7887a85f3 0x19d4438842c87b7) (w 0xd92216c46d0a62 0x1fc1b245d79862 0x1c3c17c85730b8e 0x111c57242f9816a)))) (q (q (q (w 0xda42df887e8be7 0x34f40f882151ad6 0x1d94041876886d3 0x56c29d45f98ec2) (w 0x2f442d87970c0b 0x163c2df88f50152 0x2c11c8d6b0d0a 0x153c2fc81f10a9e)) (q (w 0xbe42f9823906d2 0x17425988a886d3 0x4c0d485770956 0x22b42af82230ac2) (w 0x7c418881db02fe 0x16fc2b885730c9a 0x1f143eb87cd1ad6 0xda43b687bb0e7a))) (q (q (w 0xf6a1b4c447016a 0x1d843b287690a2a 0x85419a43db8472 0x5fc3de82f68be7) (w 0x2a42f9854f017a 0x216c0ad82390b1e 0xf6c0f88d6b0b7e 0x159217bc36905f2)) (q (w 0x138c16d8609017a 0xa6420187af045e 0x17cc2a786f113ce 0x283430b85f10c0e) (w 0x1f5c3e685730676 0x1eec39e87c50f22 0x111c533836905ee 0x17e42a788cc845f)))))) (q (q (q (q (q (w 0x8543c9876d0ed2 0xbde4c185c885b7 0x11b410a87930b86 0x13621b4c17f0eda) (w 0xa4c477832d0662 0x35842ad881d0ce6 0x2c2a7813d0eba 0x11b40bf81db06d2)) (q (w 0x1d943b4876d0f26 0x8bc05a82150ec2 0x5fc0f043698622 0x15cc336818283c3) (w 0x306c2c341838472 0x23345ad86ed0062 0x138e17c83db8472 0x138e27188cd0f6d))) (q (q (w 0x177428583a11029 0xe860b585750cca 0xf4c04184730e5a 0x1adc3554083889a) (w 0x189c30380830132 0x4a41888a0d1052 0x1d42a783d3027a 0x2c2ac82390276)) (q (w 0x1ecc0f087b68a17 0x138c28587270f62 0x78611782f9092a 0x4c65188a900b9) (w 0x164c11185770c8e 0x2db42df82590ac2 0x35ac45688950c9a 0xc4405a81db0ae6)))) (q (q (q (w 0x142e3eb87c50e7a 0x1d435e8a610c95 0x1bc409d855900ce 0x142c094800b1aa2) (w 0x7843dd87cd18ea 0x78617c821506d2 0xf4c041c6550105 0x193c0f7807286d3)) (q (w 0xda43e48a2f0f1a 0x189c30385bf0c5a 0x28346b586851052 0xf4c11c821505b6) (w 0x8bc0f084e30a9e 0xf5c1bb4073892a 0x2f40628819079e 0xa644b68c0b103a))) (q (q (w 0x1edc40687850fea 0x1cc39387b10f66 0x854271854f0472 0x7bc64f407383c2) (w 0x35ac34285bf0c5a 0x17cc2a788af00b2 0x1f3463a833b03b6 0x1db43dd87910fae)) (q (w 0x125410a81e100e6 0x45c1904073845e 0xd84258411787a6 0x7861fd836b0716) (w 0x3f216dc5d700e5 0x342c3c241e183c2 0xd4c18b43218f66 0x116c235886706a7))))) (q (q (q (q (w 0xda63e686850c5a 0x18b468581e10e31 0xdae3c882150d0a 0xb6c3e68c7506d2) (w 0x6fc21c822f042a 0xcc44bf42db80e6 0xdde235886706d3 0x20a21ebca351a15)) (q (w 0xcb21bbc3d306ee 0xd6c03382cd859a 0x6745fe822089c7 0x11ac2df8bbf0336) (w 0x83c6148b2d1ad6 0x138c3c78af302fe 0x10e4020822f05f2 0x1cc16d8129037e))) (q (q (w 0xddc31683208337 0x10e411c819b0d0a 0xb6c2a78073037e 0x138c1eb87908337) (w 0x153c0cd87cd1aa2 0x1cc0df843905b6 0x25c4011407385f2 0x6760188dda8337)) (q (w 0x2d4039840d0da5 0x8be250821c841f 0xb6e20688cd0dd9 0x1cc2b985c706ca) (w 0x41c440854a85f3 0x41e342862d03e2 0x22242a5814b003d 0x87408386850c5a)))) (q (q (q (w 0x2c094849502fe 0x35ac2df82f90a9e 0xf0c039820f0472 0x4a40398a8900e6) (w 0x5c4039401f85f2 0x2b1c011401f803e 0x14e453f89c480e7 0x28458241078a7a)) (q (w 0x1e407e40a194f2 0x83e062859680f3 0x157c11181ef02ba 0x69c3d942f982fe) (w 0x9b610a826c8643 0x1d921e1c8d51591 0x33da1ebc7150802 0xf5c0f882f90e5a))) (q (q (w 0x35ac2df857103b6 0x115a17cc68511ea 0x1da4517862303de 0x1e5c17c87350132) (w 0x26ac1e187190ab2 0x125410a844715ca 0x23d46b585bf0a42 0x2af204cc01f0d0a)) (q (w 0x10e405787c9145e 0x9b404c850f069e 0x7c342862d042a 0x114422584f28803) (w 0x191c0b085928897 0x113c18187df07ae 0x1e84235847f09aa 0x35ac2b885730c9a)))))))) (q (q (q (q (q (q (w 0x15520b0cb4703b6 0x115e38c81ef018a 0x88c2b08235020e 0x1da451781bb174a) (w 0x8540b087350f82 0x1a1447a8d6b0b7e 0x128629187c882c3 0x10e403c8719015e)) (q (w 0x8542008161069e 0x7c342862d092a 0x6b404482e280f3 0x874110801302ba) (w 0x5fc456855f174a 0x1d94396809c82c3 0x9c404ec1db02c2 0x16fc2b88495035b))) (q (q (w 0x1a1447a87971ad6 0x111c57280790016 0x17fa171c01f0a42 0x7bc11182750842) (w 0x6ec08c813d174a 0x1edc39a8769145e 0x2b943cb82e30b0a 0x35ac2df8215088e)) (q (w 0x153c005868511ea 0x2cb2171c31100f2 0x28403a440182fe 0x1004210c7b30276) (w 0xd3c21c88d708d6 0xb8e03c801f05c6 0x279a0b0c1db02c1 0x1d843ad89c30846)))) (q (q (q (w 0x112c10782228803 0x6a420081f103de 0x111c0bf855f02ba 0x1ef40d6420f83b6) (w 0x7c2908495041e 0x9c45d2420f8a9e 0x83c3b48401945e 0x15c42b9864d042a)) (q (w 0x28342f88d6b0b7e 0xb8c03c868511ea 0x7bc09e83f4841f 0x1e1438d829f0232) (w 0x24944568db10eb6 0x35ac2df817f1a16 0x10842a786850c5a 0x7c1a7843903b6))) (q (q (w 0x83c1a784390942 0x18b403c854f05c6 0x18a03cc01f0d0a 0x121c34c820f8296) (w 0xc6416c84a90966 0x1d943b4875b0532 0x10dc19888890a9e 0x76c1eb42e38252)) (q (w 0x35ac2b887630ed2 0x8d408387188633 0x148410a8b4705f2 0x41e34288f50896) (w 0x42444682d3086d 0x8dc05486cd0292 0x28bc5d28223046a 0x26418c81f1020e))))) (q (q (q (q (w 0x1e424a821504da 0x26600f8d6b0b7e 0x15cc32682e300f1 0x2642238a0d0be2) (w 0x7c422581ac820f 0x2640838401035b 0x15c42908495042a 0x1a1447a8d6b0b7e)) (q (w 0x2d1c3764099803e 0x103416884370252 0x16740f488d7046a 0x1e600f80790132) (w 0x11742a8846b16c9 0xf241e2829306e2 0x35ac2df82230152 0x1c6404cc6850c5a))) (q (q (w 0x2a405e853a820f 0x4a448441e98a9e 0xb8e044822085a7 0x115a18cc2d319e5) (w 0xdd40ee40998132 0x146c52941dd8ebe 0x7161e681c487af 0x6fa200c40b0ac1)) (q (w 0x21a2210c079088e 0x7c03c84238976 0x342c3ad401f8842 0x21cc08b40798eca) (w 0x21c408b442186ca 0x163c30d854e88af 0x1bcc3828b4703e2 0x1c3c4d4870b0df2)))) (q (q (q (w 0xe643b6445d842a 0x1edc4a4836e8733 0xdbc01886ec86df 0x7c074845d042a) (w 0x161c3db436f919a 0xdbe466836f1836 0x1f14250c5470d09 0x12541b784a98e7a)) (q (w 0xe640f8801f08a6 0xe640f884a905b6 0xb6e00f8453092a 0x2f45d2844b0c09) (w 0x163c2df88f50152 0x7c42a78d6b0d0a 0x3a422e8d3d06df 0xe6611c82db003e))) (q (q (w 0x1db4254c27106dd 0x3a422e82db0732 0x13240df42db803e 0xe660f8868511ea) (w 0x11762eb82470de1 0x237a264c2db003e 0xddc3b044e386b6 0x142e2a7876d0f26)) (q (w 0x148e062817d0445 0xb6c26483990a15 0x13240948a89042a 0x154c5bc42db85b6) (w 0x956221802f04aa 0x34c1dd82931701 0x306c13c43998152 0x9e611c8b470e6a)))))) (q (q (q (q (q (w 0x306c5c282c71051 0x1c645a382790f6e 0x114c13cc239042a 0x2bfc12a8443037e) (w 0x85400f82db01d2 0x2db441c8ab084ab 0x1f1439e85730c9a 0x9543dd87d703b6)) (q (w 0x110c0df8453092a 0x7c164801f05b6 0x16fc117425585b6 0x2bda117cd6b0c4e) (w 0x8bc414817b08d6 0x65c547422f8886 0x65e22181a515ee 0x340447c81951855))) (q (q (w 0x4cc2de41a58212 0x34c110867f1702 0x5ec0d280a9019a 0x95409480e915fe) (w 0xb6c22181bf032e 0x80a069c215003e 0x42460980cd0d02 0x30440d1817502e6)) (q (w 0x4a40748aff01a6 0x110c0df819704aa 0x34e10a801f05b6 0x8e40698733045d) (w 0xb6c00f82550016 0x19fc20183948267 0x42408580cd0146 0x4ec03a80d3046a)))) (q (q (q (w 0x2bfc09987bb0de2 0x954005812901d2 0xb6c22181bf032e 0x7c1648215003e) (w 0x118441a40a385b6 0x33629c853d0a32 0x1e52069c72319ed 0x3a628d889b12a2)) (q (w 0xa4428c83a50f29 0x2f3414841339136 0x80e2c1853c8347 0x854117cad3151d) (w 0x95600f80a31392 0x1da45a382350405 0x25ba163c01f0146 0x7c445b84f30902))) (q (q (w 0x10e434288f5058e 0x28c00f83ff04aa 0x1bb401886aa84ab 0x2e7411a870d05b7) (w 0x2a4c28c846b0a72 0x193425984c10522 0x226c1868a650ae6 0x11860ed84d4872b)) (q (w 0x1eac68f831f04fd 0x2a3c23584611ada 0x13262b9864d042a 0x12cc26481f1058d) (w 0x28c60984c11392 0x142e10a8719003e 0xc1c2408acf10c9 0x130c63c8a8f0956))))) (q (q (q (w 0x142c29dc17702e6 0x7c1368215072a 0x2b421cac2550146 0x68a074c0e90982) (w 0x8d406641a39136 0x28c00f8769168e 0x3340f88934819b 0x30a40d184c1019b)) (q (w 0x28c34288f501d2 0x332074c439003e 0x1a1407488f50986 0x16b406940cd8872) (w 0x34e229849503e2 0xbfc074c5690459 0x1e5c0698715058e 0x148400f868511ea))) (w 0x33410a87190146 0x66c255072a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363217926),(3,14161666199),(5,1761313),(6,123705662578721),(7,657604719695413264),(11,517972787932028935),(14,14430101705),(15,129208052826167),(16,1121523315909451977),(17,118211728761036),(18,136903090692231),(19,4726370954754116574936580775616654),(22,9150404802563201769505),(23,1058472920454586482),(24,1008924524702572689),(25,55315034689386229911437448),(27,7416419864085382987911),(30,86871888519201),(31,416),(32,16174653495),(33,463925740422119442),(34,4169414539314941124622),(35,128657893703713),(36,9150666024536668110878),(37,6899902037667009937523),(40,16712081486),(43,8265069188811980013599),(47,968389382498361479),(49,15100788769),(53,69520835506098663225425934),(55,123705259851809),(57,9187559539076192919756),(58,123155503128600),(59,22655962938329229140967758123180451211902532116512),(60,886434588963856399786253434935),(61,72844274430684240670031904),(62,70729835063185730297741448),(63,132506184826913),(65,465544495707183908818842643810468705787960),(72,9187564036628506329202),(73,7896026205551422775430),(74,4766938252864218899970120836341793),(76,35536215512065162834255093412001261200341228339223),(77,950359589014364275),(78,4126059862046169500518183183279389794200125495),(80,136904969494642),(81,136355213951031),(82,4746383463504526401792493467656224),(85,450639494108667310295430193177),(87,136896848994336),(89,1121528813869736051),(90,16644522015),(91,569518312129322200471960215577),(96,1008919578711162911),(101,25993897523210070901538822),(102,594282251513863969196592259104),(104,136904701599858),(106,14698135585),(110,2434168957718266375670545084858400),(111,16107970672),(112,463925741160292383),(113,1017933926738837618),(114,1058472921126355058),(116,3689785711739621621792),(117,32342566154362915203047442),(118,8486430115494854262826),(119,47834259308566),(120,11437526309087280939033),(121,14698537099),(123,10201489441),(124,9150670557276709978227),(125,12214255649),(126,119861197521010),(127,58830449360938),(128,55616380669045303061651592),(129,65893319875754501448589363),(130,614091105937190567624104689779),(131,5050775608254090963024653404487718),(138,16711786610),(139,871582634144947686614732570656),(143,1072090532207288853195393327126),(144,901329760518984575620118863948),(145,86871888756769),(146,747785607533317614725862613051),(149,134697892593714),(151,508960090045538329),(153,75264155689209696548913267),(155,54978467217414),(156,436897547668365329),(162,66196436693305054948753422),(163,932332544308986001),(165,15100797073),(167,132506251927705),(171,581898014790141573661959913503),(172,8892389116448660373618),(176,767614102499576776932266016823),(177,9150666051473898553478),(178,127243907144467899847467030),(179,98416089710726),(180,124804368777350),(181,26911473698),(182,8265123216606024179743),(183,299615645240526346702414938143),(184,16644841592),(188,194621209362531),(193,4464625533376547708962),(194,91277662967085192211415074),(195,1008920128266493985),(196,8892371075658583056529),(199,100066833784966),(200,15100780689),(201,14362820694),(203,74962256311735307656568946),(205,968387733029568626),(206,614085966194351989665848565818),(207,8596943934656338837640),(208,7342529416892083051268122754900002),(210,74960116183138948078551176),(211,38219726894767858523100628846864089120),(214,4126059862046169500518183183279389791448653857),(215,4316988519395361357863),(217,1040418382992457758),(219,74961665669069155716038686),(220,544997683828957216),(221,8855274924974552252467),(222,9187564045973415370897),(223,132506923581626),(225,1121528813870252205),(226,33853797202363193859080249),(231,1117015863494377505),(238,8043618148895813091386),(239,15200662114420499152913),(240,614091105937186063475258540146),(243,198464130662406),(244,130872086488289249388142615),(245,30830486416546750760370182),(247,11437373171306787553299),(250,123324084731801904668434451),(251,2140065534970014351366),(252,767557282543085305570141585423),(253,1035928528602734689),(254,102816485367922),(255,100617327632498),(256,102816350888050),(257,136904701477048),(258,20267163662),(259,837768498751094899),(261,1040430481513177223),(263,15100682273),(265,26599578134303431016497166),(268,247724370401951767),(274,136905372590158),(275,7342529416892083051269772156559394),(276,1657439569421631536),(277,4685749180629503872528556312748054),(279,9187519004480791560360),(286,106393737087154047727091744),(287,8634085135073625374734),(289,8522940745992001486887),(290,1445717610041507888),(291,9150670557278253588595),(294,8338914727845095194738),(296,8523413693231168536710),(297,7895918115859816964126),(301,36272017821517620126900258),(303,30790016876566),(306,6711361570),(310,12483543095),(315,175925618933792),(316,614090803299830675969883430944),(317,8671010166567828144242),(318,1121520566324584562),(319,75259875432023017860251670),(320,19109802627395240573104181753411813408),(321,8080191877072380379178),(324,1769969634775760968),(325,1117025214511456425),(327,118211795796082),(330,3579060206902842753046),(336,23576710133417695477227543),(337,98531328466168114862940166),(341,72846304013949990973390962),(342,8486470661638013788257),(343,1035951070201561121),(344,581898014790249665552722427926),(345,8892389116447519326322),(347,391843406298734606),(349,614088988361052308435596820512),(350,103367400792108542871592982),(351,1121528814205984993),(354,7650828294),(356,129208120254578),(358,74962293205222907065262222),(361,123708950945825),(362,4169401058206027284512),(363,1085497266796888209),(365,8855446079905286979600),(367,1486237360290627659),(368,1058470170803519626),(369,11437233557519047376915),(372,1085493960879374360),(373,963872582959636512),(374,1062978718434410635),(376,11437499269896189689875),(378,129207314825355),(379,97020761649607368019206182),(380,4665414758806516207510997428789303),(381,70730241085243671257890931),(382,544997683829071951),(386,113813212414094),(388,614091105900292572028834799814),(389,284756434210463352741062500374),(390,15503909071),(393,1040445323913339022),(394,206724829847640),(395,1117025214511497416),(396,123708950954017),(397,1504246261309063182),(398,479137679226598748020886613718575343722519),(399,8855256894083166822423),(400,38219848678364418403066779981113311264),(401,69520835506141546326319119),(402,14942407690241203429452),(403,1040445326933696657),(410,9150666050928169631776),(411,1085487363003785247),(412,463919145969901590),(418,911160443089524823708710412322),(419,247617025176164644919093821456),(420,72542264296176517663350800),(421,123709286916303),(422,91282533493014992108568624),(423,136904970092658),(424,118207768846450),(425,9150670557278186905807),(426,130869909538289826031460370),(428,1085480765128712223),(430,614091105900292572029304561778),(431,34457595853725325345423391),(432,132505379938449),(433,16175161393),(434,11807001703885046210592),(436,114907086069847),(437,337600155745879753329999159786299139571767),(438,616566683415272453403711897744),(439,5866582561836136587297),(441,1053969321498902735),(443,8892389055967399698488),(445,916177787583101432530488442964),(446,391858252256043039),(447,12618117929805699014681),(448,450390201588768791),(449,118211795902578),(450,1121528814138884128),(451,1058466323385409650),(452,12322888955435275247623),(453,120410953375858),(454,936862535705043083),(455,218255339962374),(456,120410684416114),(457,747790745615525802462866235440),(459,1085494517682323613),(460,6937156081058045269902805508489303),(461,222653386473478),(463,123709689380895),(464,56826870144009941067289408719450341410),(467,10604445729),(468,47756739275831658301095966),(470,8523328107242841112599),(471,19109822912281630850059545845002715170),(473,450406147326279714),(474,579425458483194323610227916822),(475,9150666037732418633760),(476,1540279456911474710),(477,1540279456911376406),(478,1540278906820018198),(479,819698566112215071),(480,202317723639856),(481,616566683599780431486799937651),(483,247724370334834713),(485,1013393482733314071),(491,136905372819637),(492,544983388365463574),(493,614090803299582977990042509344),(494,75264524642109967228846224),(495,53330005327897),(497,15052993577441346977817),(499,710640149700285549333606301718),(500,32040334510305874536554519),(501,409875399880261654),(502,190221619183690),(504,1058470171676106866),(505,166031557738513),(506,23575307996200166655909894),(508,8523328109439380889689),(510,1085484072321990798),(512,450403395728195599),(515,136905372786802),(517,1751943688038268943),(521,8671010155020405497970),(522,1751930493898842135),(523,12322888965331752706065),(524,9150666047622251733024),(525,1085481322938507406),(526,8356649896469834682729152039370784),(527,8892344067253883641887),(528,4888645093207451722983338041335840),(529,136905372819570),(530,10551929453568162258958),(531,11807033199947459985440),(534,36574175471427284732870712),(535,224852409729030),(536,1121528814138884241),(537,17594266599438),(538,13825163342),(542,194620672491619),(543,124258908258418),(544,74962256185607575356833823),(545,129208120270962),(546,15705358563),(547,15436898419),(548,15705333875),(549,203417369485362),(554,1035883995830878224),(555,1062225400194896248949197701152),(556,122414291183437625738649622),(558,74962293205223450578706464),(560,202317723697256),(561,1558308699096408138),(568,4888593092777614459429679847104544),(570,504460889471647778),(571,450409992798068742),(572,1621361844068098120),(575,62129386946608),(577,1121530463137374361),(578,8486321979070314102823),(579,1657386792527716369),(580,1085462078800461854),(581,1771058585456223633422),(582,19109721485375612037220243545558081558),(583,517972787999858726),(584,9150670557827942711496),(585,68462706006797076615730139077420531744),(592,36272017817013470743642146),(594,517972787932479526),(596,716135566630379553),(599,747788327911550634074047643678),(600,74962293205222907535048912),(603,2066251526631850164238),(604,213312772874316),(606,132506923524303),(607,596756922666741252741562548256),(610,337600155644457797560260334780218801733746),(612,2776769486675349424699840009474307462917447730),(613,75264487762132616812609650),(615,4243233078740993228834),(616,34156102466767189562540066),(617,16712081633),(618,1657386792527921200),(619,4746623623267537295317268473233442),(620,1657386792259289136),(621,1121523314298642585),(622,8265109703064537874528),(623,8670938105125566800014),(625,1085481322938622097),(626,4888640136615059691762176672751675),(629,515045622238861879591110434838),(630,9187564043223025680528),(631,74961665925839760250421337),(632,544997683829014560),(634,503677388429974213412066381604505143140386),(636,8855491059270000443406),(637,606659232653117013927694352498),(638,134704335839346),(639,124808731189362),(640,9187496464489939107954),(641,134155586650226),(642,1085496717511090362),(643,15705317482),(646,13726043988680449474610),(647,16712114290),(648,15975330754185635553294),(649,34155991682703462462791694),(650,8855364999164914704442),(651,166037463900202),(655,371),(657,1396163716932059143),(659,136901479833714),(660,136904701649010),(661,8855364999162297057311),(662,14698364986),(663,1693419988130136120),(664,1693419987324829752),(665,53331616178208),(667,7859141725703172726934),(669,9187537021628549873837),(674,954876934013198478),(676,544997684231733304),(678,72846488431799449416040480),(679,704545),(680,63779392602162),(682,213857293451270),(683,8486466158039661658246),(686,11142297346260991098894),(687,1360143716006101034),(688,26039058466),(689,4206308040657774854162),(691,19395280930),(692,27448344610),(693,3449143),(694,16926990841650492131688462),(695,517972787932512298),(696,3547439),(697,413),(699,3186959),(701,3318031),(702,3186967),(703,136902889504952),(706,131951999451169),(707,6510280736),(709,56631560036370),(710,3514655),(711,30790016974870),(712,16711041133),(714,136903291977842),(715,54977863237638),(716,20066369570),(717,27112800290),(718,16711614578),(719,3285347),(720,3318087),(721,13356564168352274858043),(722,3383599),(723,14698512584),(725,56628540162062),(726,916146661986501892092209881143),(727,1823976542863245327),(728,450392402021474310),(729,1441218404903288849),(730,3383607),(731,9150233609146070204432),(732,846816880043695580120248672326),(735,3547447),(736,927821796849270862),(737,175929444204576),(738,3689740658148343209990),(743,544983387359035417),(744,166042362265635),(745,56826525286097205461726660409856114694),(746,1824007880823816198),(747,1085496710933176352),(748,80273610948709),(749,130869909538289826031460366),(751,711649014735487006),(753,9187559539076192452722),(755,1035908187906162790),(756,129207784661197),(757,8523328109439380889632),(758,15839174770),(759,3481935),(760,3514703),(762,123705662570529),(763,124528251687765581851000857),(766,1630433372470599739),(768,131952066560054),(769,3449175),(771,3514711),(772,15052993577442018517068),(773,130869909677909111195566111),(774,1666430276136091730),(775,9150638968851158327395),(776,7932775541672294039566),(777,3514715),(782,508966138030972960),(787,66528238829624),(789,1441214006856777753),(790,3449191),(791,109416420733248415315361851),(792,450378656582459409),(795,15975330746489054158865),(797,10670751777),(798,3416427),(799,1085497266461343889),(800,3481963),(807,8855473083357954768918),(809,544997684231667760),(811,86871888822305),(813,986405979695497331),(814,10469253151),(815,1103514415360909520),(821,1053922586415644778),(824,6643924998),(833,517946396431884310),(834,420),(835,424),(837,3959816206),(842,132506251952285),(845,91282533294887400533901326),(847,1085454381278830623),(856,1035907085977788447),(858,86871620321313),(862,5866771764703640297614),(864,30238918754318),(871,1008908581716049953),(875,15436406921),(880,123323642009942486707617830),(887,9150666053128802877545),(890,98968060395688),(902,3758358545),(905,819735405792378934),(907,837749804301860922),(908,14362787926),(910,1099001469012181148),(914,981864992377716826),(916,1008886590141939808),(917,9003029041347177382002),(919,75264155486511422520475702),(921,1117015867252736089),(923,1035927979517337616),(925,15168348274),(927,124259109585010),(929,1945617168411000880),(938,36573695829055371668422690),(949,3758489632),(951,355814609279770649),(952,166037463367694),(953,1396172513092231190),(954,69821590910728050070388750),(955,450378656515244047),(960,8486511180284925706282),(967,1035951069262037025),(969,1116994974383554617),(970,9187577554025263587538),(971,1666451723256750181),(972,136905305702581),(982,9150296712870456139806),(988,842271545871089778),(1000,1121523314499977373),(1004,124259512524914),(1009,436892599530545169),(1012,8043748801118460821618),(1013,1360149212691685393),(1015,9150666050926625734753),(1018,9150621011627119288416),(1020,7933045807684426907800),(1023,1058459725644046478),(1025,2941215),(1027,3449209),(1028,4464621029226359226400),(1029,544997683828621337),(1030,1035951071812124711),(1031,1058473471284658290),(1032,4169401053255070638102),(1033,1697887849535553558),(1037,63779392733266),(1038,36573843430029008950460454),(1039,8855148803293056737310),(1041,3481959),(1043,1080983769819889776),(1044,66527433523256),(1047,116562259992721),(1048,1080966169043075104),(1049,3547423),(1054,114363101986887),(1056,8892168412026620747834),(1057,124259244089458),(1059,9187564043223227007144),(1060,8523413693780588937350),(1061,1085481323139809415),(1062,1360145915297792014),(1063,91282533294887394091450382),(1064,123155906691105),(1066,66524144861216),(1069,1396182408629731366),(1071,569517102945257196904988704902),(1072,544988887132012576),(1073,136905372278937),(1075,132506923630800),(1076,16712040562),(1077,132506252337312),(1080,3514721),(1083,136905372786857),(1084,1117025214175510701),(1085,66526963695648),(1086,11437233557518913028111),(1088,123708950962329),(1090,15100747921),(1091,15101206735),(1092,15101190304),(1094,1843400),(1095,118211392823431),(1096,6287829257686260463036423700004898),(1097,3481903),(1098,3221569574),(1104,29319661111355401872654367),(1106,1292563332980850710),(1107,23878351220444054044270614),(1108,1657386792527863825),(1110,56628540211214),(1112,30788406132753),(1113,53332152672281),(1114,1085497268072161446),(1115,1794248),(1116,9150593984536427307062),(1118,1117015865104793657),(1119,8633787858466026315806),(1120,8264852994036614610977),(1122,136904365719666),(1123,120410080436338),(1126,66528037232672),(1129,132506386243699),(1130,981902930159935603),(1131,16712007794),(1135,936862535235395729),(1139,123155906789409),(1142,9150670557827942449320),(1143,3481969),(1145,1121520564580032626),(1146,3449203),(1149,101716705247376),(1151,1035947773277192231),(1159,3416435),(1160,1360145915297710094),(1161,1117021357562339383),(1162,16712081615),(1164,1117021362931564587),(1166,15100985398),(1168,132505379938511),(1170,1612345298024710199),(1172,129207784038539),(1173,1445686270402904086),(1174,96723216208173269390852128),(1176,132506923581610),(1186,4169216392477416931360),(1188,16107307057),(1189,120410952753266),(1190,1040445326866129038),(1191,118211393167510),(1193,1099002568590942322),(1195,36574286156372784414244886),(1198,128107534688406),(1200,1058466322848489614),(1201,12482723874),(1206,3837386676579871416342),(1208,118211795402866),(1209,16710967353),(1211,1121530463741853896),(1213,247724369865023502),(1215,66526963753040),(1217,127243907139973097386860582),(1218,15101173920),(1219,1040455773166624934),(1221,120410952876146),(1223,136355616497779),(1225,16711491698),(1226,819734300642762767),(1227,846820507706706249576388157522),(1228,1017933924591100018),(1230,127007620407462),(1233,8892393606853006991505),(1236,819742001720664094),(1237,129207784562893),(1238,1504245711217672223),(1240,126455716831366),(1242,1771058585456223633425),(1246,114363102478471),(1247,124256962101362),(1251,13208413754460270772294),(1252,136904701657257),(1253,1121523315976364201),(1254,1121520564311597170),(1255,136904768397465),(1256,136905574195431),(1258,136355281010803),(1261,9150666053125447975027),(1262,157232243326993),(1263,8486213926214093299735),(1265,4169432588351825379360),(1266,1085494518420791410),(1273,7416419864085382987921),(1274,72846488431799447536992288),(1276,1121528809977520273),(1277,123155906756641),(1278,8634112154473641828406),(1281,103366957998188231465033759),(1282,12618090910408166268998),(1284,16617195862012337906097615151594356742),(1285,1666466567536140370),(1286,428),(1289,118211594018951),(1292,124257364779122),(1294,14228717725),(1295,1638557),(1300,8338910223695174844530),(1303,1080990366620844071),(1305,132506990485703),(1307,1288072926284996630),(1308,136904970133618),(1310,13873626949019069382712),(1311,43432857034774),(1317,127558852591715),(1318,1085496717980950733),(1320,24227119138),(1321,16376537323),(1323,127008291610823),(1326,1085482420772519966),(1327,118211795632242),(1328,720663361822531719),(1329,127008761258150),(1333,60755311652693745165607057),(1335,963870386419859479),(1337,132506655138007),(1339,129207784546474),(1340,136904969658482),(1341,1121523866068074649),(1346,14698479773),(1347,127008022716551),(1348,16175079584),(1349,8264934065427245498401),(1350,136905372737650),(1351,1044962122311057576),(1352,16712106041),(1354,12618090908207934595091),(1356,1121523315976560841),(1358,136905372786914),(1359,136904768413877),(1362,136905372393641),(1364,136905372819625),(1365,6752269527285920612497),(1366,1085496717980942542),(1367,97318256050320),(1368,111225603132089712731619362),(1370,16376488109),(1375,513468638348206114),(1379,136905305669845),(1384,16712040629),(1386,1585333595798167584),(1387,9187496482084272898162),(1389,136904365981810),(1394,1058470171944542394),(1400,1058460275534078091),(1403,1058473471284396146),(1404,1058460275534569670),(1407,1058472916629209118),(1408,132506923376816),(1410,136901278662770),(1411,529893348768790964247219265566),(1417,136904701190297),(1418,130869983559464297683042338),(1424,517963990832963606),(1428,1017931725836279922),(1429,16711614645),(1431,11142914413086481104910),(1433,109412029908202684592807978),(1440,113260302041103),(1441,136351656902713),(1442,74960116147105199498666038),(1443,7583760416),(1444,8043600130098720235574),(1451,1040448076048335047),(1456,14698135582),(1459,1085496717980688557),(1460,490941842641739810),(1461,1040455773166624950),(1462,1855545175393804320),(1472,1040455772025569414),(1473,127008023109782),(1474,544988887064903712),(1475,6789122481387425939603),(1477,202317723697232),(1481,12617969311018801094687),(1482,968390482009923719),(1484,53331615809553),(1488,517973337956999210),(1490,11437499272096421175334),(1491,8043618144497229717562),(1493,810742502202261534),(1494,9150593986729276547159),(1496,70729761325728686972256298),(1498,119861130453138),(1499,129207784399021),(1500,8855364983771751915550),(1503,132506923630768),(1508,7933045807683017572498),(1509,1121528809910419486),(1512,1657391190910009447),(1514,129207314800782),(1515,1085494518957547689),(1516,8892141388778314014750),(1517,1008908581313396769),(1519,1121528814205984944),(1520,13423067166),(1523,111829881547431942942285874),(1524,108203325485551235583762470),(1525,886435798775119776134854410298),(1526,1630362445917470779),(1527,136902688170168),(1528,1085497268072161425),(1530,12281397278),(1531,8855364996965891448886),(1532,14759061656808184365106),(1533,7711662360793385787407),(1536,927841589400092687),(1537,14698332214),(1538,102266795638815),(1541,13208337187767973437495),(1544,9150666051479267508390),(1545,1062978719843827884),(1547,1085481323139948679),(1551,1116992773749678110),(1552,13355924648408021327914),(1555,12214599734),(1556,124806650757288),(1557,98967590600871),(1561,1117024661197946937),(1563,66526963752992),(1564,1080950781651591198),(1565,8486430102296889712670),(1566,11437499272096421175318),(1567,16175079457),(1570,1053941280395296874),(1572,1008919576832638991),(1573,1035941176207327271),(1574,119857371906107),(1575,9187564043226314096808),(1579,1080977170870697999),(1580,963870386016215063),(1581,1053944579600334891),(1582,117108525703313),(1586,1008905284121591904),(1587,12618036865563303231567),(1592,1035926881885814886),(1593,8855486620552029077654),(1594,1117019163639873575),(1595,1053962172055666794),(1596,1058470170803470504),(1597,1085495067438088337),(1599,11437373169657520111647),(1606,2914801757321091604502),(1608,8855473096552094556231),(1609,8486322015906839584791),(1611,123155772473377),(1612,8855373998671816433806),(1613,1035914785915191329),(1617,1639370192847331371),(1620,11143175551487534563366),(1622,936862535235256395),(1625,8523413693231168536719),(1626,113813010571345),(1628,1116979579207491614),(1629,129206509478058),(1630,123705796829329),(1635,123709286514833),(1637,136351656935481),(1638,87971467567251),(1640,123708950945945),(1642,13872496542763753201720),(1646,108816532174566936611143718),(1647,136905573720217),(1648,31435871731116144759070751),(1649,93702893101279751723859999),(1654,7674777867756701311112),(1655,16175169712),(1656,1085494517279621265),(1657,10604478497),(1658,1121531013564604623),(1659,916111901088998416896095567906),(1661,75264229273503114548084790),(1663,132506923434160),(1666,136904835916001),(1675,1121528812259319953),(1678,136905573703833),(1679,16711590041),(1681,1058470171474780360),(1684,9150620967646654177296),(1691,119859250954271),(1693,9150296712869919252510),(1694,1523770),(1697,136905372786872),(1700,12027736552154121953286),(1704,1117015862554853409),(1706,16107659376),(1709,8634112156672665083962),(1712,13872496536165609562167),(1714,16175161520),(1715,11142315362309506523184),(1716,1117005969499996217),(1717,432),(1718,1080962878159519856),(1726,98967926169768),(1727,13208386729564038815799),(1733,108203325485551235583762487),(1744,132506923630792),(1745,9150512885652569923662),(1746,1080983764853022751),(1747,1080983769819512863),(1748,1085496712611577990),(1751,16711606453),(1752,1008919576832491553),(1755,1085496717980680364),(1756,8671005666816961405067),(1757,1116979579208007713),(1759,1058470170803527819),(1762,74962256289213459617939489),(1763,99517816111261),(1765,1080987066475348001),(1766,8671010166567827783815),(1767,1040455771018895529),(1770,8670987641972487307402),(1773,9150593984536695742522),(1774,981871590654828574),(1776,166033839439910),(1779,8671005660219421368459),(1780,1053965468711075873),(1785,6789226064178855436433),(1787,16107921520),(1788,131953878499359),(1789,131953677172766),(1794,1035914782559707169),(1797,136349978919002),(1799,203417369329699),(1802,132506251944093),(1805,1008926173902356513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567062 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9c3d881f10941 0x114c24a80cd0ec2 0x336051801f0a42 0x1045df843109d9) (w 0x7c05180cd08f6 0x34e4e4822e819b 0x11ac23081bb0991 0x304c25989c9151e)) (q (w 0x8542b9864d0a9e 0x34c29d80a3003e 0x33400f80a3042a 0x68e68f80f681a7) (w 0x142427981f10a59 0x10e445b84810a6a 0x7c069868511ea 0x40c40d41bb8146))) (q (q (w 0x40e34288f509e6 0x14242418ab51851 0x68c09d80750206 0x28c06984390376) (w 0x1d6066854f003e 0x6ec3d1851f0b59 0x7c03a876101a6 0x40a03ac0cd0a9e)) (q (w 0x23ec21c820307fe 0x14d42848cf507ba 0x1045df88670862 0x2c2a7807508f6) (w 0x1d600f80a3019a 0x3366158a631119 0x33428d8d050a69 0x341454740cd9392)))) (q (q (q (w 0x1d2066c0cd02e6 0x142408140d387ee 0x1c6444684810a6a 0x1d406684390266) (w 0x34c10a801f0146 0x37203ac0750812 0x1da43ad851503b6 0x92c42340cd8e2a)) (q (w 0xa42069cd431626 0x26004827d1baa 0x1d400f8a390145 0x1d6333850c803f) (w 0x4dc0b581f317f1 0x11b45978de1002e 0x2fac3b3876902fe 0x1c543b187651ab6))) (q (q (w 0x18b46b58571042a 0x28e00f868511ea 0xbe40bf8235020d 0x8543e787c7013a) (w 0x23d40f8844b0b7e 0x35ac2b886850146 0x23343e98521003e 0x2e9204ec01f0f9e)) (q (w 0x40e0bf8d6704de 0x5f42ea840311fd 0x1f243748de10b36 0x2740d585d10206) (w 0x85405181f10896 0x23d46b585bf0ae2 0x4dc6f0409d8d0a 0xed40bf80c5017a))))) (q (q (q (q (w 0x8543b187650ed2 0x28e00f8d6b0ae2 0x1f1c0d6823902c1 0x35ac2df85710f9e) (w 0x28c00f868511ea 0x324a083c09d0a9e 0x40c34185d103d2 0x7c422581070356)) (q (w 0x85404e854f0146 0x23d46b585bf0ae2 0xb74231409d8d0a 0x41e54c8a1e8147) (w 0x1c62099c15d0ba1 0x114c0668b6b01d2 0x80c17f87630e2a 0x1da42e18793046a))) (q (q (w 0x2612066c5730b8e 0x80c06687610292 0x1da42e18793046a 0x18ac35d85730b8e) (w 0x112410a8769119a 0x7c2b985c7013a 0x76c49640cd84da 0x18241cc40e98f9e)) (q (w 0xedc4c381270e32 0x5ec026814116da 0x15a445e8ccb0926 0x23346f0884d084e) (w 0x171c22981db0b86 0x283430385730c9a 0x8546b585710266 0xc44a4413b8356)))) (q (q (q (w 0x1bb43eb885504f2 0x112410a80e90276 0x112c2b985c708a6 0x4ee34288f503e2) (w 0x23d40f8844b19ed 0x35ac2b881330d0a 0x23c09585428293 0x2ac40be84b30aaa)) (q (w 0x19340ed8de10ac2 0x1a1447a844b0ae6 0x6ac6b585710266 0x1124083412b83e2) (w 0x100c05187aa820f 0xfcc35580310e32 0x4ac37681070f1a 0x4ec29081490356))) (q (q (w 0x35ac2b88453042a 0x4aa051ca0d0c26 0x3a4083c0df119a 0x4ae2b985c7042a) (w 0x4ac29081070291 0x7c04e84530146 0x258a04ec0cd04da 0x28e6b585710266)) (q (w 0x23d422585c50d05 0x16fc0f885230d0a 0x4cc051854f1ad6 0x27604e8d6b0ae2) (w 0x27400f82150995 0x21a4259861c8147 0xcfc24b831a819b 0x41e1f9848700a6)))))) (q (q (q (q (q (w 0x1cc437781830fa5 0x76c1c9412b8f7e 0x15c404e88cd0256 0x1f5a095c01f1ad6) (w 0x12409587b707b6 0x189a095c0b5042a 0x35841e982390106 0x8540ed87810726)) (q (w 0x15c42b9866d013a 0x153c50686071ad6 0x4ac0238d3d0356 0x9cc6b34083803e) (w 0x4ac02380830f92 0x7c69e8d6b0ae2 0x4ae56a87188107 0x5e415d85d516d1))) (q (q (w 0x2ac42cd862902fa 0x24642b4841d1bc2 0x76c46687c50f76 0x35ac32685710266) (w 0x27400f82150ae6 0x4ee04184531a7a 0x1c2c38682db04f1 0x85409d87d71866)) (q (w 0x4ee0418453016a 0x102a0a4c0670625 0x11cc1d0416b817a 0xf4c6b083150c4e) (w 0x283430385730cda 0x174c5b441738472 0x11cc15184b5064a 0x5e451e8bed093e)))) (q (q (q (w 0x166c31485e10cd2 0x19b40b987b10ad2 0xfc31e8a0d0c0e 0x15c40d58de102fa) (w 0x5ce2b982391ad6 0x159c2d885cf027d 0x5cc08382fd0f62 0x114c0998de102fa)) (q (w 0x15c42b9864d0a9e 0x6ac50685f11ad6 0x30843d7413f808e 0x15dc0bc840300ba) (w 0x1f142b485610c52 0x21340be81738e7a 0x1eec0ed8de1027a 0x18f40d5813f0de2))) (q (q (w 0x34f46b5803f0ae2 0x2740418453016a 0x4fe00f813b008e 0x16c42b0816b0b1d) (w 0x9cc27c805902d7 0x4f435581490f1a 0x1edc3768c330e16 0x153c09f87350f82)) (q (w 0x2d469e801f0276 0x1f3a02cc2150106 0xfc31e80af0b46 0x28c21c809d1a7a) (w 0x1bf2041c01f00b2 0x4ee381870b019a 0x11c01f863d0b45 0x16405184390106))))) (q (q (q (q (w 0x16669e809d003e 0x1112041c24306fd 0xdca051c0a30a52 0xfcc2db413f910e) (w 0x220444283b71292 0x5266b58571042a 0x5245a18b4701bd 0x15cc2e380e90356)) (q (w 0x7c02c8d3d042a 0x274051414984da 0x52600f814900b2 0x33cc35a8cd1095d) (w 0x1a3c08386de8307 0x220403741a3881a 0x83c0c185070346 0x193450685f1016a))) (q (q (w 0x1646b585710ae6 0x274051801f0292 0x16406f801f00b2 0x1be2fe846480b3) (w 0x31ec1ad802711bd 0x15f41e980c8804f 0x21540eb856100f6 0x16fc42d8019016a)) (q (w 0x1640f8858f1ad6 0x1a640ce807a8033 0x21c2aa409d8ec2 0x112c0ad817d0ac2) (w 0x2740f88c3d174a 0x35ac2df870d04da 0x21540eb868511ea 0x6204ec23900b2)))) (q (q (q (w 0x30f437386d5010e 0x1b9403d83e50db6 0x35ac2df8239013a 0x6642a81d700b2) (w 0x1d8434c819d0b0d 0x1c64126835c813b 0x16410a858707a6 0x9a051c01f088a)) (q (w 0xc40a1802780ce 0x1c3413680a30d46 0x21540eb80590472 0x93407e40c98032) (w 0x7bc2054149842a 0x20343c285611222 0x30dc39387b10f6a 0x111406481490e32))) (q (q (w 0x16fc2b8801f042a 0x1c3400c809d1ad6 0x2fb2064c23904da 0x139c35482cb1496) (w 0x287c259847d19e2 0x7c04e80c919de 0xfc31e870d04da 0x8e402c885503ae)) (q (w 0x15842058910813b 0x1b6c375808902be 0x1b7c110885b089a 0x1ba4051817f1306) (w 0x16fc2b88685003e 0x8e404e86e51ad6 0x139431740a38032 0x33bc25986db0dd6))))))) (q (q (q (q (q (q (w 0x30dc38c80a307f2 0x6404e86e50b0e 0xfc42a863d03ae 0x6602c801f042a) (w 0x9c0f784010f21 0x1f1401881430e32 0x75c10a8c750e7a 0x1bc4013c1d90d5e)) (q (w 0x8541c98c751222 0x15c43e9876d04da 0x7c00c8d6b0b7e 0xc346b4409d80b2) (w 0xc4357870d07e6 0x1eba051cd6b0ae2 0x148c201859b0baa 0x8540f880a30e32))) (q (q (w 0x1cf43e2876d04da 0x646b585bf1232 0x287a051c09d003e 0x1abc0eb80c999e2) (w 0x5ca0a4c70d0ed6 0x5ce4268895002a 0xe5c3c883f304de 0x2d410a80a30292)) (q (w 0x15c448c87d30eda 0x6401f863d1ad6 0x2742298059003e 0x138a00cc0190de2) (w 0x249403c86990526 0x1d843b28d5b027a 0x7c2a7805906de 0x5fc448885a80f3)))) (q (q (q (w 0x8e438a87630eca 0x179a04ecd6b0b7e 0x1af416782a919da 0x1341ad88df143e) (w 0x21341ef878f0d92 0x85413987811ace 0x6ac6b585710252 0x1a143168079013a)) (q (w 0x11c02c826d0472 0x5aa051c01f0032 0x1ef43c48149802a 0x359c42688950e5a) (w 0x15c411c854f04e6 0x5ae02381ab1ad6 0x28c1398d670dd1 0x18b403c809d02d6))) (q (q (w 0x9b46b586850ae2 0x8e400f8019008e 0xae45eb8a8e80f3 0x2a453081471702) (w 0x7c10a844902ca 0x8541cb409d80b2 0x2e9c24c40a380b2 0x5960648058828f)) (q (w 0x100c2598439028d 0x21040f185ed151e 0x274051875b02ca 0x4f46b0869908d6) (w 0x1d845ed86db1bb6 0x2c094826d042a 0x19b434280470a9e 0x16401f863d0ae6))))) (q (q (q (q (w 0x27600c8079003e 0x5ec23e806f1169 0x18f41398895143e 0x1be02381ab007e) (w 0x167c23586651479 0x3fc259817909c2 0x19c19582d9093a 0x18f42b9866d06b6)) (q (w 0x1b540a440a3807e 0x9cc42688950dce 0x1bc64b80a30dbe 0x114c04e81ab06de) (w 0x153c136823900f2 0x1646b58571008e 0x2442037c01f0032 0x8541c98c75004e))) (q (q (w 0x1646b585bf0ae2 0x75c0b940278eda 0x9c22984a90192 0x24646a886f1027a) (w 0x18f4037876d0f76 0x11c6b5803f0ae2 0x16405a801f0032 0x52c347401984da)) (q (w 0x8e4386826d081a 0x5c400c40278032 0x16400c8c3f004e 0x1404104859c8033) (w 0x294423c4027918a 0x1e643b8c4e80df 0x1e9a048c09101f9 0x166c04ec5d50806)))) (q (q (q (w 0x56c0bf817d0dd2 0x112c6b585bf174a 0x34f434288f503e2 0x1cc404c85608147) (w 0x8540bf81030446 0x112c6b585bf0ae2 0x8d434288f503e2 0x225400a809c8133)) (q (w 0x9bc374859b109a 0x2643e3872d0356 0x7c0f8844b0146 0x1a1447a8d6b0ae2) (w 0x111401380191a7a 0x9e00c801f042a 0x11ec03c844911ad 0x16400f8215004e))) (q (q (w 0x20c07840198032 0x181c6b585bf0476 0x1c2f1401f941a 0x112454c88b6804f) (w 0x6460286f680b3 0x26600c891c8107 0x1c0a04ec8d51119 0xd12051c18703f6)) (q (w 0x3c62b98b470c9a 0x1d4c3ab81038e9e 0x64388874d01f6 0x3c4383413d892a) (w 0x1c2c38786f30e0a 0x4f424a826b016a 0x1c3c03180a281e3 0x3c40a3c0b50147)))))) (q (q (q (q (q (w 0x3c609e826b027a 0x15ec3a581df00b9 0x15c42cd8881109a 0x15cc6b581811686) (w 0x1d440ed8b47112a 0x316c3ab86f70e9e 0x1c443a680fb0ea6 0x2d418880190e82)) (q (w 0x53408440f181e2 0x1fbc40f803501b2 0x32e4369840d0e06 0x76c5a38653046a) (w 0x2d4385870f0e0e 0x4f6078826b01e2 0x3c409e826b0145 0x64434840a3816a))) (q (q (w 0x2d40a78cb90e1a 0xb32078c0b50da6 0xab40c98b850662 0x1c0c00c86f70e1e) (w 0x4f605a80a301e2 0x12ec22384fb0a85 0x1a443868235037e 0x4f401480650056)) (q (w 0x28c078870303f6 0x2d400c86f70e1e 0x127425984908053 0xcc4015c9bd05b2) (w 0xab44258193170a 0x1c0c0fd803f0c7a 0x1bdc38780a301e2 0xa438481ab0032)))) (q (q (q (w 0x1a6a09ec0b50df2 0xa409e804d00ca 0x15c4078870303f6 0x6437b870f1ad6) (w 0x1c32014c0a3016a 0x50c0a086971686 0x6436c8019024e 0xeec06b871880cb)) (q (w 0xcb42fb82930d72 0x1d5c5a288610662 0x2a450686070ae6 0xa40518065184e) (w 0x2142ae40658032 0x1a434b871303b2 0x15c4032804d00ce 0x1d3c3a680291ad6))) (q (q (w 0x305c18b40658032 0x2e14447871880cf 0xd5c40640698eae 0x1a5c0ec889500d2) (w 0x1d44015833106b6 0x18f460b806718b6 0x28c00c803f00ca 0xa6014826b0052)) (q (w 0x64014814701f5 0x6401480fb04d6 0x11fc1818ca28053 0x10f4279852508c2) (w 0x15a412c86290c92 0x19342b888f5030a 0x2d1c2b98d6b0d0a 0xa0403b402b83b6))))) (q (q (q (q (w 0x64c18881bf0a0a 0x1c2c38183f9061a 0x1bdc24a8aff0056 0x6422986f30e0a) (w 0x2d4014870f0df2 0xa40828afe80cb 0x2bfc015870b016a 0x1be43798705092a)) (q (w 0x6401484530e1e 0x35aa015c065016a 0x1c2c032c1db162a 0x6ac38286f308a6) (w 0x17ac01440678e12 0x1c0a034c0b50e1e 0xac033806901e2 0x2d437c80190052))) (q (q (w 0x31c00085808057 0x2c84502801b00cf 0x177c04280950e02 0x3d41fc836915e2) (w 0x239c0c388510e06 0x153c379870f13f6 0x2834303802915fe 0x2d400c86f70056)) (q (w 0x1de094888880d3 0xaa034c02b00d2 0xcc423f409580fe 0x373c01c846b0102) (w 0xa22040cc1108ca 0xe742bc847f08e6 0xcac2a2805d0662 0x3fc5f682d90602)))) (q (q (q (w 0x214403880810872 0x1c14387831113f6 0x76c01f863d0252 0x378400a804d02f6) (w 0x35ac2b881ab0e16 0x1c2c0ed884f00ee 0x35ac2b886f90052 0x1bdc01580690e12)) (q (w 0x49200ac0b50032 0x1762248a050526 0x4a444480950029 0x17ac3a540158056) (w 0xa601480190eae 0xa2015c25919ed 0x612014c01504d6 0x264014406983ae))) (q (q (w 0x5431d801504d6 0x33c5c340158032 0x1aec6f98d368053 0x36e40c98717025e) (w 0x1a6402687ff0786 0x20c411a8631008a 0x1d8c3b486f90ec2 0x5404180250e2a)) (q (w 0x1dda040c44715ca 0x1c940228095810a 0x15c409981110f56 0x97402140a39ad6) (w 0x1c1c2ef81db010a 0x243c3cb80a30e16 0x26ac1e18db9007e 0x2b9400a8083004a)))))))) (q (q (q (q (q (q (q (w 0x52040c081088e 0x29e458240a3815e 0x20c6d78081018f 0xc9c0364081802a) (w 0x3cc17788b712c2 0x35e08e848c80db 0x1be43b0875f008a 0xc4438a87630ed2)) (q (w 0x4cc015806481e3 0x35ac48785710f2e 0x12542908019007e 0x94186806d08a6) (w 0x80a015c0150106 0xac41341058492 0x1b4186819301e2 0x114c00a8083004a))) (q (q (w 0x59c514402b8102 0x2463c82f3061a 0x9ec4e58a99139a 0x94040802b0886) (w 0x772004c0150106 0xb8416c840d189a 0x2404e81931b72 0x31a015c44715ca)) (q (w 0xac00a80831b5e 0x86010888c8057 0x2600480150056 0x217c4178af90521) (w 0x40404f85370076 0x946f388c1019e 0x2144473800b0252 0x412015c9fb0492)))) (q (q (q (w 0x239c4fd80150822 0x2400a80830056 0x1d2004c0090632 0xae02a85af03ee) (w 0x21401f8045121e 0x1c543b18d5b0e2e 0x37dc00485210032 0x3cc0418015004a)) (q (w 0xb945f7829080eb 0x2064178545065a 0x3c352808501d5 0x4cc1a680810d52) (w 0x15c411a804d009e 0x646b58b470d16 0x3cc0128df703b6 0x5400483fb0106))) (q (q (w 0xaa007cb6100ea 0xfc022890f021e 0x1da437c8d5b0ebe 0x148400c87150ec6) (w 0x1dda03ac009002a 0x1a2c2b9864d0782 0x4cc0868da703b6 0x3c03a8d6b0ae2)) (q (w 0x15a40fa858a8103 0x6ac44a803f121e 0x1c1c45f870903b6 0x20437987050e16) (w 0x2400a852100ea 0x38444a4081801e 0x179c2ec81db0356 0x26646fb866b0e2e))))) (q (q (q (q (w 0x111400a802501e6 0x31c0578da6818f 0x2040048083002a 0x31c057870a818f) (w 0x1d7a040c0150102 0xc340c988b701ae 0x1d8c3b48761008a 0x15c409984530622)) (q (w 0x542248a991ad6 0x16602c8014818f 0x76c1e0811109ad 0x15cc32684530032) (w 0x4cc06380591b4a 0x37e202ccd6b0ae2 0x2404080590146 0x7fc1c8859480b3))) (q (q (w 0x5a40b38502818f 0x143c01280f3018e 0xcb41c68b56818f 0x134438440d7905e) (w 0x1be437987050e16 0x64040845300b2 0x2463b40598012 0x1e5c099834d04b6)) (q (w 0xfc6b5890f0ae2 0x64007809d00ea 0x16400480150a42 0x16400a802103b6) (w 0x3c06f8058801f 0x1c4a78976801f 0x10142228adb0e56 0x31c44383730a1e)))) (q (q (q (w 0x20c0048059001e 0x1342ab400f802a 0xb6409a81db047e 0x2c01282af0ade) (w 0x1b3c6f481ab0106 0x3c00a85850012 0x2a6445b816c8043 0x112436780150042)) (q (w 0x2b5a010c00f0012 0x2c22280c7158e 0x4a466688c080b3 0x54012800f13f6) (w 0x317406b40758106 0x27ec428807500c2 0x842934061801e 0x20c007801513f6))) (q (q (w 0x86007865d05a6 0xabc2b782d90aad 0x1c240d58083004a 0x15c4427804d0df2) (w 0x54007800b1ad6 0x8438581db0012 0x10ac02e8e1a804b 0x11ac23f88b70662)) (q (w 0x5ec0128a9908ca 0x35ac44a86070ae2 0x153c00a8449141a 0x6ac38581db001e) (w 0x1c0c37c80090e12 0x18402c40218042 0x5404188e70042 0x3c18c8009001e)))))) (q (q (q (q (q (w 0x261888015044a 0x52007c04d0a21 0x2fd43a04021922a 0x9600481190032) (w 0x76c12e81130085 0x1d343a9874f0e92 0x111c57280250032 0x1d22021c00904d6)) (q (w 0x225436c84850806 0x643a98c5b03b6 0x164135800880b3 0x1802012c0250086) (w 0x9400480190146 0x1b6465d87d0804b 0x1945a381a9046a 0x1d34388801508a6))) (q (q (w 0x9ac01280190ea6 0x316c03240158012 0x64388874d0ea6 0x9ac00a802508a6) (w 0x225200ac0210012 0x6436c402182f6 0x2431d8014804b 0x30437b40098032)) (q (w 0xea200ac0090032 0x1c2c381833b03b6 0x2400a80570dfa 0x2d1c4b9847e802b) (w 0xc436c404383b6 0x13c4021875680af 0x643a9800917ee 0x13c439e80dc8087)))) (q (q (q (w 0x10a02cc33b03b6 0x1d2a021c01504d6 0x5400c804304d6 0x1522021c3f7002b) (w 0x22143878cb91a76 0x18604c801480bb 0x196004852b0df1 0x244a48b410d15)) (q (w 0x644626407580ca 0x10c032801500ea 0x1a4200ac06104d6 0x2ee46e240438a26) (w 0x2d400480150e06 0x1c1c02e854e80c3 0x1760308015016a 0x17437e8b410085))) (q (q (w 0x30ec383846d03b6 0x2438780150a9e 0x2ee44bf4043816a 0x542a787030012) (w 0x5202ec0b50e1e 0x17602e88850bea 0x1a1c3ba88930ee1 0xcfc61c80431682)) (q (w 0x2d437e805d0d22 0x5407d826b0012 0x2d46fd40438032 0x10c00c801501f6) (w 0x1b5c4d88a8a8087 0x386c1b882f480bb 0x181c14c82bd01de 0x81a030c54f141a))))) (q (q (q (q (w 0x18405482331b8e 0x36c4094892900ba 0x92415788e70012 0x111c00c80fb13f6) (w 0xb6432d405d9182 0x6ac599856f1c36 0x36c4005805d1bd2 0x1a1c32086cf0012)) (q (w 0xd4084405d855e 0x924094805d01b2 0x6400a80fb13f6 0x27cc50e405d8086) (w 0x174067809f0a6e 0x27ec12488e70252 0x10c00c801501f6 0x3ec4fd82490b3a))) (q (q (w 0x1760218019002a 0x195c66f83ab198d 0x4a402e8061997a 0x6400a80fb0086) (w 0x10dc124836c80bb 0x4a400488510d6a 0x6400a80fb0086 0x8cc21c860c80cb)) (q (w 0x1304176407584a2 0x1d40bd8de10352 0xa445428e1b06ea 0x92400581290a6e) (w 0x1a1447a86871126 0x3ec26d80090a9e 0x10c2c2805d0032 0x19400a88e713f6)))) (q (q (q (w 0x4445428e1a80eb 0x11ac23f833b0e06 0x1d4118846703b6 0x36c436788e71182) (w 0x6407d84db0572 0x194021858500ba 0x54005800913f6 0x92447381290052)) (q (w 0x27ec021801901f6 0xcc1034029802a 0x63406c80350466 0x6407d8129000a) (w 0x6ac28b846880eb 0xae40148de90892 0x1a1c44984db00ea 0x239c032805d0016))) (q (q (w 0x9242c280090d9e 0x6400a80fb13f6 0x3ec4fd85270086 0x18400a80430032) (w 0x3ec021812900ca 0x18ea014c019002a 0x5401480438032 0x21e45558baa802b)) (q (w 0xd406c803317b2 0x1c0c00c86f703f6 0x2d43878015029e 0x287c1208a6a8053) (w 0x1bdc0c4898f1756 0xa405a80150032 0x224c03480c88067 0x1bcc00a80190d0e))))))) (q (q (q (q (q (q (w 0x6cc0d584530e0a 0x2d401480330df2 0x1eb42c387028053 0xa420680338e06) (w 0x5440194029816a 0xa6014814d016a 0x14cc0db83e10ea9 0xcf438286f30e1e)) (q (w 0x2434886fd0e06 0x32e43864033816a 0x1a4400a8033029e 0x2a22014c0b50052) (w 0xa4369403382a6 0x22c0334029816a 0x283419c860718ce 0xf4c008854f0032))) (q (q (w 0x1bdc387870303f6 0x2437e86f30032 0x2d438380290a9e 0xcc091403581ea) (w 0x5401a8033829e 0xd601483a70052 0x11240d5802104a1 0x8600580091bd2)) (q (w 0x1124010818d08c9 0x9c4414837708d6 0x1bdc37c801504e6 0x153c38183d30032) (w 0x612010c0b50e1e 0x6ac6b5857104e6 0x1be400c80210366 0x2d422987050de6)))) (q (q (q (w 0xd401480150066 0x302010c029074e 0xfdc1cf80298012 0x89c38440338052) (w 0x148400a84cd037e 0x1c1c38286f30df2 0xd6223803f0c7a 0x8401980090122)) (q (w 0xd4010405d802a 0x22dc6ee40358066 0x2f2c26389f9037a 0x1a4437c8021002a) (w 0x64c38386fd082e 0xcc02e86870bde 0xd4546405d8012 0x54019805d0e06))) (q (q (w 0x131c42340338042 0x11ec54f8aa5057e 0x5401980210132 0x29740e140298052) (w 0x8401980151796 0x1a5403f40218052 0x54010812919e6 0x1d5c175874a8043)) (q (w 0x8400c80570032 0x21ea014c02104d6 0x1d143ab8697067a 0x9ac00480190e96) (w 0x82014c0210052 0xa6014809904d6 0xa601480430041 0x6fc4fe81a10ea1))))) (q (q (q (q (w 0x133422386870c82 0x1d3438887410a42 0xce00c80150052 0x11240e1899d1b41) (w 0x2c4c53d8847031e 0x350c4e8821108f6 0xcc229872f002a 0x6400a8029099a)) (q (w 0x840a08a608067 0xd45cc8696806b 0x8470a874b0086 0x640048745002a) (w 0xcf403540358066 0x1a5c149805303b2 0xc454380e70792 0x243a2874b0326))) (q (q (w 0x36dc17d40318032 0x2cc4fc8447016e 0xec41ea81390d2e 0x1401a86b90062) (w 0x1d2c3a280330006 0x5470a80090032 0x8413580290042 0xe010826b004a)) (q (w 0x2b4453c8cfb0709 0x6407d84cd0976 0x160148003002a 0xc01485911761) (w 0x1462d80190012 0x1b6400c84030e92 0xe010826b0032 0xa002cbb515b5)))) (q (q (q (w 0x7f4001400984ae 0x660d88002802b 0xa010c1b50005 0x98c00140258f72) (w 0xc613380028053 0xa019c2690005 0x804001403584c2 0x14e47980028087)) (q (w 0xa02bc0091951 0x24132405d9432 0x1966df800280c3 0x158a033cbb70005) (w 0x2d9c00140698012 0x1d6594800280d7 0xa040c00906bd 0x12c00140839aaa))) (q (q (w 0x12e00481f88007 0x47a04cc00907d1 0x24015409d8012 0x22c4fe84f68013) (w 0x10b2015c0b90112 0x1c3c5dc8c1f07a6 0x1e42044c70b0e0e 0xf4c38787cd1406)) (q (w 0x27e38c89971172 0x19c2051c60f0f99 0x215437b40b5821e 0x2c40558744816f) (w 0x30661b87908157 0xdf205bc0b70e1d 0x16e45d688b906ea 0x31e50686070e32)))))) (q (q (q (q (q (w 0x30e451787eb0e6d 0x224c5a080ed03aa 0x277c2c740c98d0e 0x33e342856b043a) (w 0x76c5ea83c1001d 0x35ac02483350c9a 0x8e4081400f8ae6 0x4cc5a383c118ea)) (q (w 0x15cc32681db1bc2 0x6a406bc6871126 0x110419a40d9892a 0x36602480d901bb) (w 0x744198804d1931 0x275425981db1716 0x15cc32680190352 0x36409486871126))) (q (q (w 0x28bc6198c7e81bf 0x3ec06f80e18e16 0x1a142b580d90a9e 0x27540e089da81b3) (w 0x39e099806081bf 0x214206cc0d901bd 0x1cdc3f5804900ee 0x32444a8893145e)) (q (w 0x6a406c89490d0e 0x7442af832280ef 0x1102064c1db1bc2 0x3e0248335001e) (w 0x35e19a80d70881 0xd1204cc0990865 0x2142cb40d98cb2 0x11404a800281bf)))) (q (q (q (w 0x19340ed81330782 0x37434388930ae6 0x22f203bc0770092 0x5845a1802d110a) (w 0x4c409a812d08aa 0x26a40b0402d81f6 0x15ac01687070e1e 0x3ec34386851126)) (q (w 0x35fc03187f4805b 0x4c409a812d08aa 0x1c1c6c5870e812b 0x15ac070802d012a) (w 0x3ec34386851046 0x1c6203bc0770a9e 0x26ac5ea8073034e 0x111c2af80c908aa))) (q (q (w 0x37c001409583b6 0x25406fc1a901bb 0xefc2e380770c56 0x176c02a804d0c62) (w 0x1a1c44981331ad6 0x15cc32681db0782 0x162c05d8458812b 0x1a1c4498de10b36)) (q (w 0x15cc32681db0782 0xf0c3a4871901be 0x1d3c3a289ab17aa 0x176c0268055012a) (w 0x35ac03b8447077e 0x224c0998a0d0b1a 0x19340ed83c10d0e 0x166402b40958ae6))))) (q (q (q (q (w 0x1c1c37b817f00af 0x224c0998495012a 0x19340ed83c10d0e 0x2d427940958ae6) (w 0x14e41ff85090f4e 0x1545a3823500e6 0x224c0998d6b0bb6 0x19340ed83c10d0e)) (q (w 0xec03e40738ae6 0xfec07988b7105e 0x10a403987190642 0x1b2422a86a7042e) (w 0x6a42af8de10192 0x13431883bf168e 0x224c0998d6b0bb6 0x19340ed83c10d0e))) (q (q (w 0x3742b985c70c56 0x25401f890f00ee 0x4cc6b585db00aa 0x76c1e086871126) (w 0xa0a01dc5730c9a 0xc3a481a9011a 0x1d440048085021e 0x14842ed803b13fa)) (q (w 0xfc4878d6b00ee 0xf0434388930266 0x2542b9864d03b6 0x6a400b80dc8013) (w 0x1bdc384855f115a 0xf0404a80090e0e 0x193444981db0266 0x2eaa004c5730d0e)))) (q (q (q (w 0x24041403b80ce 0x6a408d85aa8013 0x30c11181ed0052 0x5fc342856b0a9e) (w 0x402039c063055e 0xa40018039012e 0x5840d482350076 0x111c24a80731bc2)) (q (w 0x15ac34388930b0a 0x239c4fd88510d0a 0x3ec03182af02fe 0x12941d78be68007) (w 0xdd47078003008e 0x100c0bf87971c36 0x2c03188e7055e 0xfc48780fb0a9e))) (q (q (w 0x7b40d480288007 0xe00180088073 0xc004c4bb13a9 0x11e338849a8077) (w 0x275421984b30056 0x21543e381cb038e 0x190463a817f02fa 0x1ce34288f50d0e)) (q (w 0x166c42d81f30b5d 0x1de39887d30f7e 0xb64267832f0e35 0x10ec25280ff0526) (w 0x16ac026805b00ee 0x4da03bc6850ad6 0xac05f848f089a 0x1a1447a84330132))))))))) (q (q (q (q (q (q (q (q (w 0x28c27a407d82ba 0x7243b588550f8a 0x133403b815d00fa 0x1a1447a86871046) (w 0x4dc2d781d480ef 0x8840f9859b017e 0x1ef43e6823910b6 0x224c03980770e5a)) (q (w 0x1ce342856b0d0e 0x2165d084b313a9 0x2560e681c70a21 0xac04bc01b026d) (w 0x1a1447a81c90866 0x35ac3a6809508be 0x1d3c343882313fa 0x1d14026841a8147))) (q (q (w 0xa4c05183bf0bb6 0x1a5c042809508be 0x1d3c4fe87510c6e 0x35ac03987110e9a) (w 0x872039c6871046 0x26a40bf80850072 0x1c1c37b870f0e12 0xec342856b00e6)) (q (w 0x75c58040398006 0x2f2c02888b7077e 0xee48a806b155a 0x1aa46228d170f15) (w 0x1c6c31f869280e7 0x1cc5d084cf0966 0x157c02d804f03ae 0x13d2042c17f0b56)))) (q (q (q (w 0x1dac21d8d7f089a 0x16c02781c900e6 0x5fc042815d00fa 0x208c4498521099a) (w 0x1ce34288f50d0e 0x1e243b788630d91 0x31c431b86a71a2e 0x104039872d0f7a)) (q (w 0x155425c40739ad6 0x2e8407f81810602 0x1f6343889303aa 0x129466e829d03cd) (w 0xefc043807d038e 0x1d440288a3f00b6 0x1cc388874f13fa 0x1a1c4118521099a))) (q (q (w 0x1bdc020848880e7 0xe4290803b00e6 0x88201cc003088e 0x81404c403b8702) (w 0xea039c6871126 0x15ac6b487870e36 0x1b8201dc05b0d0a 0x10cc01580bf085e)) (q (w 0x208c0bf868511ea 0x814039843b0d0e 0x22b203ec6871126 0xa4c063408584ea) (w 0xd6c20f8bd5065a 0x214026805b06b2 0x884005869f1686 0x153c06186850ad6))))) (q (q (q (q (w 0x14204cc0fb02fe 0x26404280a380b6 0x5fc342856b0442 0xe42a780fb0186) (w 0x4b417440998006 0xc04c80b59c0a 0x8e466e40998072 0x14426689130876)) (q (w 0x21402d85af0c72 0x884111815f03e6 0x153c07d80c302fe 0x1a142b586871046) (w 0xe40018099016a 0x1ac5e58008810b 0x4dc2674009888e 0x1bcc4d48221017a))) (q (q (w 0xa7c342856b0e0a 0xb0c037817f094a 0x243848d7f094a 0x1c1c0bf86871046) (w 0x3ec04286f30e0a 0xc26680390a9e 0x12540e480d68007 0xf0423b87ae8013)) (q (w 0x3c19a844110aa 0x1934004889502ba 0x1cc02a817f0ae6 0x23343e64009892a) (w 0x31ca004c0090f92 0x8d429a82210152 0x3e28d81751656 0x3c38c8a9118fd)))) (q (q (q (w 0x146c342856b02fe 0x1b2423589ce801f 0x3c3e4862b08c2 0xc0048ad10966) (w 0x262b9864d0b8e 0x5fc007c1db00ad 0x1bcc38287070e16 0x125434388930012)) (q (w 0x14fc23584d48013 0x1d5c568851b0966 0x8d43a68711068a 0x1d3c3a981db0b86) (w 0x171c00184950012 0xa82004c5730c9a 0xc2c6bf84a50586 0x378413783110782))) (q (q (w 0x11042e1813301d2 0x19342e38799066a 0x1a1c41188930ae6 0x1e643e6403982fe) (w 0xe43e485c30472 0x13da01cc5730b8e 0x4dc0f982230116 0x76c6f088ad002e)) (q (w 0x1c2c38488bf02fe 0x224c01c87050e0e 0x1a1447a856b0d0e 0xcc465680fe802f) (w 0x271c32981cd0526 0x134343882317d2 0xe43cc87568073 0x1d4402281db1802)))))) (q (q (q (q (q (w 0x1d3c37b875313fa 0x2400b87110e9a 0x5fc44a40098006 0x241eb8002802f) (w 0x14241b3854c8073 0x35945298317155e 0x1f3411c89310976 0xc0ba84470072)) (q (w 0x2e417840398012 0x6a40eb801680af 0x111c01c89311aca 0x28cc1fe40398012) (w 0x74418b804d1802 0x6a456881d70a3a 0x24c425d8d6514a6 0x111c01c86871126))) (q (q (w 0x10ca01cc0090006 0x1054219406b8702 0x72c02b85ae80df 0x14442a87cc80e7) (w 0x1ef4396806b00b6 0x1584039806e80a3 0x1ef438380510b36 0x1a142b580090e5a)) (q (w 0x2f2c051807c80a3 0x1be26681770a42 0x88426781f3012d 0x122460f84a510b6) (w 0x1dc37987050e12 0x5dc028817f00de 0x1a142b580090006 0xac2c540518072)))) (q (q (q (w 0x1a1c44981d30866 0x1292037c68511ea 0xb64149849f012a 0x26541ad832b065a) (w 0x35ac037804d1802 0x1d3c3a686870c82 0x1be3a889fd0dee 0xe6c2c5801b08bd)) (q (w 0x1a1c41184330056 0x133a00dc68511ea 0x166c00d81cb0392 0x1bdc4fe875100de) (w 0x144388874d0e9e 0xf2004c0090072 0x6e004807f081a 0xabc35888851935))) (q (q (w 0x3474016402b8e0e 0xa4106858501ee 0x2400184950036 0x5c0ed85848073) (w 0x6c07d80390352 0xe6a00bc0090056 0x166c14f870f00ae 0x12945f48133089a)) (q (w 0x5fc070802d1afe 0x208c2b5802b0f32 0x5c34386851126 0x242a780fb0036) (w 0xf042cb40038006 0x262b9864d03b6 0x4cc2df805500ae 0xfaa00bcd6b0ae2))))) (q (q (q (q (w 0xc0419782df0526 0x18f407f849b05b2 0x8a4275402b807e 0xaa016c5730c9a) (w 0x1341c785e50ce2 0x73408e805b00aa 0xe8c16081ae8057 0x23c54a83b90aa2)) (q (w 0xb425a802b011a 0x5c0e581cd0782 0x283430385730c9a 0x4746b585710266) (w 0x123420687b6802f 0x22dc3d5802d8dda 0x1c6400b84411532 0x16c2248453061a))) (q (q (w 0x4746b585710266 0x116421a40178006 0x20cc02d87870b36 0x4746b585710266) (w 0x22dc23b87a88073 0x5c3df80e91532 0x112400181330072 0x15c42b985c700aa)) (q (w 0x1f142cd40179ad6 0x1c6201cc2210472 0xe40bd89870056 0x1e46b585bf0b5e) (w 0x382a015c11d0892 0x43c2c78ccb0472 0x1e408e802b011a 0x56c671402b8892)))) (q (q (q (w 0x15c4015815d02be 0x2152015cd6b0b7e 0x16c3c8803b0396 0x24b4489887c8073) (w 0x1e401c802b023a 0x35ac2e385bf002e 0x5e22480030ae6 0xe6c0ed87c10b35)) (q (w 0x10cc05f80b903a6 0xae6b58571040a 0x35ac2b8820500d5 0x86c34288f50896) (w 0x74a015c4330056 0x12cc023403b8432 0xf60eb81c719de 0x19142fd812106f5))) (q (q (w 0x114414282870f0e 0x4dc20a80010ce2 0x133401d803d03aa 0x18f434288f50056) (w 0x81405f80b9007e 0x10cc0618d6b0ae2 0x1ed4052807a8003 0x18c40eb86a9110a)) (q (w 0x1b2c49689130fa6 0xf62b985c70f7e 0x1c6401e8b830001 0x2a405880c3040a) (w 0x1e46b584330ae2 0xc00b802b0892 0x221420e87028003 0x233408386b30d22))))))) (q (q (q (q (q (q (w 0x171c379862b03b6 0x15cc00184530c9a 0x28342f88d6b0ae2 0x5e000870b0e12) (w 0xec380821704fd 0x76c54c88b703a6 0xc3437f80490b86 0xc38580170dfa)) (q (w 0x15c42b985c70892 0x2f8200bc0011ad6 0x1e405b81d719e2 0x12242d986910892) (w 0x42b985c70082 0x5e00b802b8006 0x22146248bb90751 0x171c31581db0d66))) (q (q (w 0x5c5a0870b0ae6 0x2201ec0010056 0xa4c1de8013017a 0x1c041018375060a) (w 0x170c54c88b7046a 0xf418686ff0092 0x5c026802b0e16 0x15cc50685c70c0e)) (q (w 0x112400180010de6 0x295c5a489ac8003 0x8f2004c3c90526 0x1c6462c8013910a) (w 0x1a5c21980a90012 0x263a687110c62 0xc341d680130e31 0x21c434b80090e8a)))) (q (q (q (w 0x283421986310be2 0x112400180790eae 0x1d443a687110dee 0x1c4402240098002) (w 0x5e3a980138e9a 0x2600086f70012 0xd6c3ab83730479 0x1bdc4ca844900f2)) (q (w 0xc3438c85730c2e 0x400180091802 0x221461b874a8057 0xf65a387571686) (w 0x146414883070a89 0x8d401e8a990a72 0x1c640158753168e 0x1346008995061a))) (q (q (w 0x112400086f70012 0x175c24440018006 0x33da004c0010082 0x15c447a800f042e) (w 0x21543b58d6b0d0a 0x1bcc24a845303b6 0x1c2c00180010e0a 0x373403640098012)) (q (w 0xfe1b183be8057 0x11e01f82470dbd 0xa028c363096d 0x11e0008009008e) (w 0x2f7c05988d303c9 0x10425d804700f2 0xc72023c0030002 0x1f043eb83490a66))))) (q (q (q (q (w 0xec10281db03b2 0x10cc1db86170ae2 0x11c00485731ad6 0x1ae15b871880af) (w 0xe6004803900ad 0x26c6b680190051 0x1b3468f8b13078a 0x2a4058803b03b6)) (q (w 0x46b584330ae2 0xe400180470012 0x1e0a00cc00900d6 0x166c22c820307fe) (w 0x2d1c419811d046a 0x16c38d87871ad6 0x11c01c801918ae 0x2e4a00cc0090006))) (q (q (w 0x16bc1bc8a951a92 0x4cc1e0859b0b42 0x15cc30385710c9a 0x1540ed8a0d1ad6) (w 0xc44229802c8073 0xe43d587350186 0x2454035804d0056 0x4229830d0e32)) (q (w 0x6418880090006 0x641868002805b 0xd5c44280f8808f 0x24023806a80af) (w 0x1ac01c844080d7 0xc44004800308a6 0x11c38c802d0032 0xc000802d08ba)))) (q (q (q (w 0x12b416c87e28013 0x2b446be86970e96 0x2f7c05982bf1552 0x300400987530976) (w 0x2437b80010e8a 0x25342bf40138006 0x1344ca82350ffe 0x1d4c0ed80450ed6)) (q (w 0x1bdc0098311044a 0x4004874d0e22 0xfc00b40138006 0x437b87451802) (w 0x11437b40178012 0x66004874d0e22 0x22e452983570cbd 0xb618687190426))) (q (q (w 0x1c443a588b90501 0xeb402b80398e32 0x12f43a48375005a 0x125422980190ea6) (w 0xc4400986f70002 0xc00b830d0e32 0x223401c40198012 0xf43a984bb17e2)) (q (w 0x1344ca802b0e92 0xc4418687190032 0x2437b8013002e 0xc2298001092a) (w 0x2625180288003 0xdd454e8a0b13a1 0x10bc1f180ca8027 0x11843e04017810e)))))) (q (q (q (q (q (w 0x19200cc44d089e 0xc4000402b85e6 0x39a016c0d50003 0x193400c8d6b0ae2) (w 0x28241f640398ae6 0x53c378403d8536 0xf41e781cf1b76 0x43c07787970026)) (q (w 0xdd4590861311ea 0xb419b8a0d0d0a 0xe41ac805b0d82 0x153c07d80c30016) (w 0xe01880030002 0x23d4099879700c1 0x2c6b586850ae2 0x34a009c02d0002))) (q (q (w 0x7aa01cc35b0386 0x8e463f810f02fa 0x16fc47a82c11c1e 0x35ac34280c71642) (w 0xdd40e783110016 0x114c2a780fb0186 0xc34f89fb0072 0x4009802d066e)) (q (w 0xc4009801b0062 0x4c000812910d6 0x1bcc03040018006 0xcc00080038e0a) (w 0x2d1c02c88bc8003 0x4e19a8453076e 0x93c2a180150011 0xd3c287859d1326)))) (q (q (q (w 0x422188488013 0x6e00081e0802b 0xb22016c05b00a1 0x1eb416a40398002) (w 0x8dc3a2403d8e06 0x28fc1db403f8d7e 0x1d2a023c00115fe 0x76c06686c512f6)) (q (w 0x16c00080910106 0x15e009808280a3 0x28fc054898b13c9 0x146000805100ae) (w 0x1e340488da30b0d 0x1443c2803f168e 0xfc04040518002 0x29bc02bca3f0e8a))) (q (q (w 0x27ec00080510e32 0x1b2409b85aa80a3 0x2e405880bf0d8e 0x27ec02d8051147e) (w 0x1d24055843280b3 0x16435c874b1806 0x35aa02cc9fb00b6 0x1e240588065813a)) (q (w 0x402c86bf0e8a 0x161a028c05113f6 0x16600084070f5a 0x16409d803d0105) (w 0x1c0c37e89fb0002 0x14435986f7046e 0x1acc11b825e807b 0x2b403480ce80b3))))) (q (q (q (q (w 0xf4383817f00b2 0x8dc38286f30002 0xf602886b30dee 0x14648e83cb147d) (w 0x20c53980650f11 0x1d1401f83cb168e 0xfe01e800100a2 0x29bc38c800100ad)) (q (w 0xfe01e8063007e 0x5fc03480ad0441 0x1c2c5398707019e 0x46b58b470b7e) (w 0x1acc11b87050de6 0x7c38740518dee 0x2c1c383401f951a 0x2a343878d3b003e))) (q (q (w 0x14438c8b470e16 0x1acc11b86fd0002 0xf401f80630dee 0x260a00fc0330062) (w 0x20343d987bb0fea 0x193a01ec0010e96 0x9a01fcb47063e 0x1652028c001061a)) (q (w 0x401880510ff2 0x14bc66a84ee80a3 0x15c284871c80af 0x452f83870de2) (w 0x74402687e880af 0x15c01481a9094e 0xf22014c001070e 0x348c21f82a5000e)))) (q (q (q (w 0x20c014800114be 0x13fc5e4402980a2 0x15e00080430062 0x2e544548d2908c1) (w 0xac25580250966 0xa401a80571086 0xf440385c70b4a 0x172c477830d0b92)) (q (w 0x76c0188051084e 0x1445a180010106 0x8a014c01f0062 0x1340e881a91976) (w 0x297a01ac34b09be 0x169401a83830ff2 0xa40ed85c30b8e 0xc404180511686))) (q (q (w 0x22014c001003e 0x2e02004c0010062 0x348c1538a630416 0x110c4df873f00ce) (w 0x1c6201ac0010062 0xad4209403d807e 0xac03380250dea 0x4221803500ba)) (q (w 0x245a1803c8057 0xa400f802b0062 0xa65a1803e8013 0x257201ac0010845) (w 0x124443384b1000e 0xac01a83530976 0x1d5c63a83c6807b 0x12ec67f89f503ae)))))))) (q (q (q (q (w 0x1c0c210870e807f 0x1a8a028c4bb0dee 0xfe01f835b1166 0x1b44346835b13e9) (w 0x1ccc02888b1007e 0x2d0c53787190976 0x268c2068154807f 0xfc1ab88890922)) (q (w 0x2425d803d122a 0x2600f80310056 0x2b6a01fc30d003d 0xfc222801f004e) (w 0x2d1a02bc0010012 0xc404180571686 0x1314509802480af 0xd74079838b01c6))) (q (q (w 0x210c03a8921122a 0x402b803f088a 0x93a01fc009003e 0x1e64018859d1326) (w 0x1d5a02bc0090002 0x1ae43a9874b1016 0x2045a3870a80b3 0x15c5a1871900b2)) (q (w 0x4fc0008031007e 0xa202cc009003e 0xfc38c805900ae 0x7c48a80298062) (w 0x166000808080af 0x16435c88b30e95 0x94c38740638062 0x2d0c38c80630dee)))) (w 0x18e018803f00ae 0x1ae00f8009027e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,1294366),(2,9187496482084272357490),(3,14161666199),(4,129203220709408),(5,1761313),(6,123705662578721),(7,11142342385559289511970),(9,74962256262181967859949600),(10,8671010164368402202758),(11,2028481146727608356659302647390214),(12,24698028133),(13,74962293205222908139069646),(14,14430101705),(15,1687704),(16,15771984011),(17,118211728761036),(18,98415552807026),(19,75264487744112172667101298),(20,131951999778848),(21,15772475599),(22,72846450957311210300891158),(23,1058472920454586482),(24,183),(25,159),(26,16712081643),(27,7416419864085382987911),(28,15772475617),(29,11142081144890501292046),(30,132506923491535),(31,118208104431648),(32,16174653495),(33,12013690994),(34,4169414539314941124622),(35,5030631863957386473633977125306390),(36,9150666024536668110878),(37,93695957341683567086977039),(40,41210956511946397137943797996538036254),(41,136904365744242),(43,136899802103840),(44,391843957598060575),(46,15168086130),(47,968389382498361479),(48,819234),(49,123155906756640),(50,4206321549806114430998),(51,15772434605),(52,513465336524455954),(53,127004197453856),(58,124259243548786),(63,132506184826913),(64,4206249492763375829023),(65,1966192),(68,5030631862445306753812415889727518),(73,7896026205551422775430),(78,130870426294833414276374550),(79,56829527426906984994210541569772888146),(80,136904969494642),(87,136896848994336),(91,9150404802556759113758),(96,9150512855415328981024),(101,25993897523210070901538822),(104,136904701599858),(108,1069616768118053498895798312994),(113,1017933926738837618),(114,1058472921126355058),(121,14698537099),(125,12214255649),(126,119861197521010),(138,16711786610),(139,871582634144947686614732570656),(149,12987471698275460718624),(153,20268843043),(157,616566683378365428064432947230),(162,66196436693305054948753422),(171,581898014790141573661959913503),(172,8892389116448660373618),(177,9150666051473898553478),(183,299615645240526346702414938143),(203,74962256311735307656568946),(205,968387733029568626),(207,8596943934656338837640),(210,74960116183138948078551176),(220,544997683828957216),(226,33853797202363193859080249),(231,1117015863494377505),(257,136904701477048),(277,4685749180629503872528556312748054),(290,1445717610041507888),(315,175925618933792),(325,1117025214511456425),(327,118211795796082),(330,3579060206902842753046),(336,23576710133417695477227543),(341,72846304013949990973390962),(343,1035951070201561121),(344,581898014790249665552722427926),(345,8892389116447519326322),(354,7650828294),(358,74962293205222907065262222),(363,1085497266796888209),(369,11437233557519047376915),(378,129207314825355),(379,97020761649607368019206182),(388,614091105900292572028834799814),(390,15503909071),(410,9150666050928169631776),(419,247617025176164644919093821456),(424,118207768846450),(426,130869909538289826031460370),(430,614091105900292572029304561778),(432,132505379938449),(433,16175161393),(434,11807001703885046210592),(437,337600155745879753329999159786299139571767),(448,450390201588768791),(451,1058466323385409650),(452,12322888955435275247623),(453,120410953375858),(459,1085494517682323613),(467,10604445729),(473,450406147326279714),(475,9150666037732418633760),(477,1540279456911376406),(479,819698566112215071),(492,544983388365463574),(499,710640149700285549333606301718),(504,1058470171676106866),(506,23575307996200166655909894),(510,1085484072321990798),(515,136905372786802),(524,9150666047622251733024),(530,10551929453568162258958),(537,17594266599438),(545,129208120270962),(546,15705358563),(555,1062225400194896248949197701152),(556,122414291183437625738649622),(568,4888593092777614459429679847104544),(570,504460889471647778),(581,1771058585456223633422),(603,2066251526631850164238),(606,132506923524303),(607,596756922666741252741562548256),(617,16712081633),(620,1657386792259289136),(622,8265109703064537874528),(623,8670938105125566800014),(632,544997683829014560),(638,134704335839346),(647,16712114290),(660,136904701649010),(664,1693419987324829752),(674,954876934013198478),(679,704545),(687,1360143716006101034),(693,3449143),(694,16926990841650492131688462),(696,3547439),(697,413),(707,6510280736),(710,3514655),(711,30790016974870),(714,136903291977842),(717,27112800290),(722,3383599),(723,14698512584),(730,3383607),(736,927821796849270862),(737,175929444204576),(745,56826525286097205461726660409856114694),(749,130869909538289826031460366),(751,711649014735487006),(756,129207784661197),(759,3481935),(769,3449175),(773,130869909677909111195566111),(776,7932775541672294039566),(790,3449191),(795,15975330746489054158865),(799,1085497266461343889),(834,420),(835,424),(864,30238918754318),(905,819735405792378934),(908,14362787926),(916,1008886590141939808),(923,1035927979517337616),(925,15168348274),(929,1945617168411000880),(938,36573695829055371668422690),(953,1396172513092231190),(970,9187577554025263587538),(1004,124259512524914),(1013,1360149212691685393),(1018,9150621011627119288416),(1023,1058459725644046478),(1025,2941215),(1027,3449209),(1028,4464621029226359226400),(1030,1035951071812124711),(1031,1058473471284658290),(1032,4169401053255070638102),(1033,1697887849535553558),(1038,36573843430029008950460454),(1054,114363101986887),(1057,124259244089458),(1064,123155906691105),(1066,66524144861216),(1069,1396182408629731366),(1076,16712040562),(1080,3514721),(1086,11437233557518913028111),(1090,15100747921),(1091,15101206735),(1094,1843400),(1097,3481903),(1104,29319661111355401872654367),(1106,1292563332980850710),(1107,23878351220444054044270614),(1112,30788406132753),(1115,1794248),(1116,9150593984536427307062),(1118,1117015865104793657),(1122,136904365719666),(1123,120410080436338),(1126,66528037232672),(1131,16712007794),(1142,9150670557827942449320),(1143,3481969),(1162,16712081615),(1166,15100985398),(1170,1612345298024710199),(1173,1445686270402904086),(1186,4169216392477416931360),(1189,120410952753266),(1193,1099002568590942322),(1195,36574286156372784414244886),(1206,3837386676579871416342),(1208,118211795402866),(1217,127243907139973097386860582),(1221,120410952876146),(1226,819734300642762767),(1242,1771058585456223633425),(1262,157232243326993),(1265,4169432588351825379360),(1266,1085494518420791410),(1286,428),(1307,1288072926284996630),(1308,136904970133618),(1311,43432857034774),(1318,1085496717980950733),(1327,118211795632242),(1329,127008761258150),(1335,963870386419859479),(1339,129207784546474),(1366,1085496717980942542),(1375,513468638348206114),(1386,1585333595798167584),(1389,136904365981810),(1403,1058473471284396146),(1407,1058472916629209118),(1410,136901278662770),(1440,113260302041103),(1441,136351656902713),(1462,1855545175393804320),(1509,1121528809910419486),(1512,1657391190910009447),(1531,8855364996965891448886),(1533,7711662360793385787407),(1536,927841589400092687),(1537,14698332214),(1541,13208337187767973437495),(1551,1116992773749678110),(1557,98967590600871),(1561,1117024661197946937),(1563,66526963752992),(1572,1008919576832638991),(1573,1035941176207327271),(1579,1080977170870697999),(1586,1008905284121591904),(1594,1117019163639873575),(1599,11437373169657520111647),(1606,2914801757321091604502),(1608,8855473096552094556231),(1625,8523413693231168536719),(1626,113813010571345),(1629,129206509478058),(1640,123708950945945),(1648,31435871731116144759070751),(1657,10604478497),(1712,13872496536165609562167),(1716,1117005969499996217),(1717,432),(1748,1085496712611577990),(1765,1080987066475348001),(1776,166033839439910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2567062 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1d5a036c3f700c5 0x1c3a037c6b907b2 0x1bc02c86b307b2 0x221c03683090526) (w 0x1ac02b8b4300c6 0xfc38c8a6f0052 0xe9c00f80310012 0x2743c440098066)) (q (w 0x7e0008d6b147e 0xca411a804d0ad9 0x7b427e83ef0a72 0x31d4158880c8053) (w 0x15e0008064807f 0x9202cc0011471 0xe2c071802f05ea 0x1d12031c0010886))) (q (q (w 0x1d2c3ab875302de 0x203c14980470186 0x169c5318c2b0332 0xac03385e900ba) (w 0x1c64000844315fe 0xacc148406380c6 0x422187d9149a 0x166018805900c6)) (q (w 0x18e00480010141 0x13742ef88110b81 0x76c24540658152 0x1c0c4068c490f6e) (w 0x12dc02d8c4a80d7 0x200c492406d9142 0x315c64887c9084a 0x1cd43e08abf0e16)))) (q (q (q (w 0x252c032406f8002 0xe2c17a80091316 0x404183510002 0x31d464640658012) (w 0x76c0368d690472 0x1ae38c80c300d6 0x1bc03580890e05 0x16424a80650e32)) (q (w 0xe1a032cc0300c6 0x44162406b8002 0x22f43db8729128a 0x3cc061803f02ae) (w 0x1c6400082ef118e 0xf4c404401180d6 0x1c0c383870b0e1e 0x32d44f1403f983e))) (q (q (w 0x1d4c3a7871308da 0x443a587571172 0x231c0358719007e 0x403282ef01e6) (w 0x262a008c06300b2 0xd4417a8da901b6 0xfe00480010716 0xa543e684751ac1)) (q (w 0x1624403805b0d82 0xeea032c0c3146e 0xa6460588a7038a 0x514199806502fe) (w 0x180c316809f06e2 0x30c02d8a370b12 0xd8c03640658e32 0x30c26680651ad2))))) (q (q (q (q (w 0x18c008803f0e32 0x229c3c2406580b2 0x30c03288bd101a 0x18c008803f0e32) (w 0x307c028405980b2 0x4401f871900b2 0xb5c34b403f80c6 0xfec1df81d703b2)) (q (w 0xfc37b87450976 0x4600884bd0022 0x4201fc6370d2d 0x4cc1d940118062) (w 0x224c1e883cd0032 0x1a1c115864d16da 0x166a02cc0c30ae6 0x15ac025406588b2))) (q (q (w 0x12e06180010b52 0x58c148802114ed 0xbc03a8843002a 0x11a00ac0010886) (w 0xac0008aff0186 0x18200ac0150e32 0x54010c7110e9a 0x32343c8401580c6)) (q (w 0x312c110402f98ea 0x12dc2e3805b0b6a 0x76c01782390b86 0xa4c1478022805f) (w 0x1abc026845f0ffe 0x2744da848b0c66 0x11e00087cd18ea 0x7b43ff8a5f0045)))) (q (q (q (w 0x16d4110821f0e6e 0x22c425b85c7009a 0x10e402382390b86 0x40ed802f07e2) (w 0x116c23782a0808f 0x157c2d4862d08be 0xc443e6873d18ea 0x1342a2873680d7)) (q (w 0x16946f081d10fd6 0x1ac11c85c30b8e 0x10e465d82e70352 0x25c400983f10336) (w 0x18c00080470152 0x3a023c1db002a 0x1cf463a848b0096 0x30c0ed87c50f9a))) (q (q (w 0x12540238719119a 0x1d0a007c063002a 0x76c3a28bf70c16 0x12da023c74d0e22) (w 0x12e0ed85db01b2 0x1ae011840f0db1 0x1c6445c83e700c9 0x1344ca87ff00d6)) (q (w 0x1d3438884950096 0x32a025c7570e96 0x18cc087845b0302 0x19600480f50bb6) (w 0x1940268bfb09bd 0xfc44b8819b0872 0x1d3438880010762 0x2b52032c0a90e9e)))))) (q (q (q (q (q (w 0x1c6405d83550c42 0x11b4023804b00ca 0x1d2c3a4874f0eae 0x76c00787110e9a) (w 0x3e03180150022 0x170c0bf846d05ed 0x1bdc60f87070e1e 0x540318001001e)) (q (w 0x562007c0310106 0x1f3200ac0010056 0x10e4000875706d6 0x11e00a8035155a) (w 0xb42e684570f09 0x12ec061823906ca 0x1d2c45c8586805b 0x6c38c8047005a))) (q (q (w 0x1aba016c035002a 0x11e0eb81d90c7e 0x1abc026835b0599 0x30c02389b50916) (w 0x11e25d875718ea 0x21c463f81171019 0xd942e385cd0b6a 0x11c01084bb0472)) (q (w 0x54016803d0e32 0x8600780350022 0x14438c803d0035 0xd400a8021183e) (w 0x1a2007c00f0022 0x260c42d844d02be 0xc4007401182fe 0xa2c0f288ec801f)))) (q (q (q (w 0xe400488850976 0x30c017806e802b 0x861fb800e8037 0x3f200ac0410029) (w 0x5400d402d8002 0x39424a802d0e32 0x18c00780010042 0x223200ac00f123a)) (q (w 0x8e463a401b803a 0x76425b848b003b 0x1c64061868f009e 0x244428cd10036) (w 0x84031800101ca 0x3c48e8015001e 0x76403180b6802b 0x3c00488850d22))) (q (q (w 0x14c2007c031002a 0x32cc0cf40159026 0x6e000844315ee 0x6540d280930215) (w 0x174632801b0316 0x110c015819700ce 0x214400581290012 0x4007807f00c6)) (q (w 0x136418183468017 0x16ec1e788ef17a2 0x88400a8ce1052e 0xabc40687f512da) (w 0x8e40ed87b10016 0x214403880c3026a 0x18c0e7854f01f6 0x2e007807f1b96))))) (q (q (q (q (w 0xa642b883f503a5 0x207433b80c5017a 0x5fc2368d61002a 0x1c1c60f81db07a6) (w 0x2c3798aff0e06 0x18c0e7807f1b96 0x3ec42880710002 0xc4206800f0a9e)) (q (w 0x342005c00f19e6 0xb44014400f8002 0x262c38c401591ae 0x9da00dc0a90186) (w 0xaa400a40219256 0x407988b7004a 0x231456d801b003e 0x2c00784450002))) (q (q (w 0x30c2c7400f9806 0x1e542ca871903da 0x1204148873b074a 0xc3c10188d7046a) (w 0x56000850f10d2 0x10c002802701f9 0x9e00088c515b6 0x2c0078015088a)) (q (w 0x14c0208b048053 0x5422280290002 0x9142e140158016 0x80c46b823508d6) (w 0x443481150966 0x235a014c75303b6 0xa6014847b0002 0x10c002891501f9)))) (q (q (q (w 0x11140138001118a 0x2c00780150052 0x1c2c00080ae800b 0x3e0008407000a) (w 0x22dc01b82351289 0x10c00385df014e 0x3cc1fd840303da 0x4ec01388c515b6)) (q (w 0x2c22280530012 0x1c2c383817f0002 0x1c0208bca800f 0x1600286f7001e) (w 0x1e041830d0025 0x28fc6198059076d 0x1c38c80c30102 0x1e00284190002))) (q (q (w 0x20f42e9400f9806 0x114301804d00aa 0xc3438c88b90d0a 0xcc45fb83430682) (w 0x1d4c007874909e2 0x1c443a6874b0eae 0x22da003c005000e 0x1e12007c0010556)) (q (w 0xa9c1fe40138182 0x13400988b7051a 0x1c640618a3f0866 0x4e0038005001e) (w 0x1e446b4887d10a9 0x1a142b58a3f0866 0x1c00989e4802b 0xe5c37840138002))))))) (q (q (q (q (q (w 0x5400080810472 0x1400987190186 0x566018013800e 0x12fc014c00113c9) (w 0x1c0008013002a 0x4e4528a36800f 0x16c009801d0ad9 0xd842a084e88027)) (q (w 0x255c5a081d708d6 0x312c3c8856d0042 0x142442180131ad2 0x407181ed12a6) (w 0x400d800b088a 0x4e0038005066a 0x4c079805f0049 0x24000838b01c6))) (q (q (w 0x4e0058007088a 0x30c61b80570f99 0x5402b87b2802b 0x1c00987190186) (w 0x1f32009cc03000a 0xb7430840158472 0x1f4c3d7879100b6 0x442184710152)) (q (w 0x1a442d401b8152 0x1ec4393880d0f76 0x7c19a80b90036 0x111400086850ad6) (w 0x1f341c080568037 0x20c00c8133119a 0x1934000801b06ba 0x6634388930ae6)))) (q (q (q (w 0x30c040809d0029 0x46b580190e32 0x4c00280070016 0xb741c48016802b) (w 0x1c4460087450866 0x5e34385ef0e9a 0xbfc0dc87550b0d 0x5c1ae80230106)) (q (w 0x111400083b11086 0x1d5c3a8874d0e22 0x185c095874f0e92 0x543a587570ae6) (w 0x4c00280070016 0x15ac0008010800f 0x1c1c05487728023 0x30dc38c800f1316))) (q (q (w 0x402486850ad6 0x3e3878c1f0dee 0x5fc00882e310b5 0x30dc38c80290e0e) (w 0x3c02486850ad6 0x1bdc3818c1f0e1e 0x160188005000e 0x4d439387b100c1)) (q (w 0x14a2001c003000a 0xfdc01340018002 0x1d3401f400589a6 0xec4ee40078e22) (w 0x224c347804f03b2 0x1c506858d0d0e 0x103400488851ad6 0x111400240078006))))) (q (w 0x1a440ec80b70002 0x2c0048885000e 0xc004800d0006 0x330062) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h6 h13 h20 h22 h23 h26 h30 h32 h55 h59 h61 h62 h95 h96 h97 h108 h110 h114 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u87 := (R u23 Z1129 23)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2567062 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1280,(R u110 Z2364 110),Z3718⟩,⟨Z404,(R u34 Z1719 34),Z2681,Z3881⟩,⟨Z612,(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125),Z3971⟩,⟨(R u23 Z936 23),Z2091,Z3427,Z4103⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1366 u31 31) u59 59),(R u63 Z2398 63),Z3764⟩,⟨Z497,Z1768,Z2732,Z3908⟩,⟨(R u95 Z756 95),Z1985,Z3071,Z3996⟩,⟨(R u82 Z1010 82),(R u34 Z2125 34),Z3517,Z4122⟩⟩,⟨⟨(R Z190 u66 66),Z1423,Z2513,Z3806⟩,⟨Z530,(R u34 Z1801 34),(R u126 Z2787 126),Z3929⟩,⟨Z804,Z2025,(R u126 (R u110 Z3220 110) 126),Z4034⟩,⟨(R u82 Z1109 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3582,Z4145⟩⟩,⟨⟨Z330,(R u95 Z1484 95),Z2623,Z3839⟩,⟨Z551,(R Z1875 u5 5),(R (R Z2906 u119 119) u128 128),(R Z3950 u14 14)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2053,Z3323,Z4056⟩,⟨Z1224,Z2240,Z3651,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1316 82),(R u126 (R u110 Z2369 110) 126),Z3724⟩,⟨(R u1 Z420 1),(R u34 (R Z1729 u2 2) 34),Z2692,Z3885⟩,⟨(R Z616 u108 108),(R u98 Z1937 98),Z2965,Z3976⟩,⟨Z952,Z2100,Z3463,Z4108⟩⟩,⟨⟨(R u65 Z125 65),Z1370,Z2435,Z3774⟩,⟨Z512,Z1779,(R (R Z2747 u119 119) u125 125),Z3913⟩,⟨Z777,(R Z2006 u111 111),Z3091,Z4000⟩,⟨Z1023,(R u98 Z2152 98),Z3539,Z4128⟩⟩,⟨⟨(R u65 Z239 65),Z1430,(R (R Z2539 u97 97) u114 114),Z3817⟩,⟨Z534,(R u34 Z1813 34),Z2795,Z3934⟩,⟨Z810,Z2034,(R u63 Z3269 63),Z4040⟩,⟨(R u23 Z1132 23),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3616,Z4154⟩⟩,⟨⟨Z341,(R u127 (R u95 Z1595 95) 127),(R (R Z2646 u119 119) u123 123),Z3849⟩,⟨Z557,Z1882,(R Z2911 u128 128),(R Z3955 u14 14)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2057,Z3328,Z4061⟩,⟨(R (R Z1232 u87 87) u96 96),Z2276,Z3670,(R (R Z1232 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1329 82),(R u126 (R u110 Z2375 110) 126),Z3738⟩,⟨(R u1 Z426 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2697 u114 114),Z3897⟩,⟨(R u13 Z634 13),Z1958,Z2994,Z3983⟩,⟨(R Z966 u87 87),Z2109,Z3473,Z4112⟩⟩,⟨⟨(R u65 Z129 65),(R u95 Z1384 95),(R Z2459 u46 46),Z3791⟩,⟨Z518,Z1789,(R (R Z2752 u119 119) u125 125),(R Z3918 u14 14)⟩,⟨(R u32 Z785 32),Z2011,(R Z3096 u59 59),Z4007⟩,⟨Z1058,Z2170,Z3559,Z4133⟩⟩,⟨⟨Z309,(R Z1442 u96 96),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨Z542,(R u98 Z1837 98),Z2878,Z3938⟩,⟨Z818,Z2042,(R u63 (R u32 Z3273 32) 63),Z4045⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2228,Z3620,Z4159⟩⟩,⟨⟨Z353,(R u32 (R u30 Z1618 30) 32),Z2655,Z3861⟩,⟨Z562,Z1893,(R (R Z2933 u59 59) u61 61),(R Z3959 u14 14)⟩,⟨(R u82 Z903 82),Z2064,Z3339,Z4081⟩,⟨Z1248,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3686,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1349,(R u63 Z2390 63),Z3760⟩,⟨(R u65 Z447 65),Z1763,(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨Z724,(R Z1979 u55 55),(R u126 Z3003 126),Z3991⟩,⟨(R u82 Z1000 82),(R Z2115 u97 97),Z3493,Z4118⟩⟩,⟨⟨Z184,(R u32 Z1401 32),Z2488,Z3799⟩,⟨Z524,(R Z1794 u97 97),(R (R Z2779 u22 22) u62 62),Z3923⟩,⟨Z795,Z2017,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4011⟩,⟨(R Z1071 u87 87),(R Z2193 u59 59),Z3575,Z4138⟩⟩,⟨⟨(R u23 Z319 23),(R u30 Z1452 30),(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨Z546,Z1852,(R Z2884 u55 55),(R Z3944 u14 14)⟩,⟨Z830,Z2046,Z3319,Z4051⟩,⟨(R u32 (R u23 Z1190 23) 32),Z2233,Z3639,Z4165⟩⟩,⟨⟨(R Z400 u70 70),(R u34 (R u1 Z1663 1) 34),(R Z2673 u20 20),Z3866⟩,⟨Z593,(R Z1900 u97 97),Z2946,Z3965⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2080,Z3384,Z4093⟩,⟨(R Z1260 u26 26),(R u110 Z2359 110),Z3697,(R Z1260 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1282,(R u126 (R u110 Z2365 110) 126),Z3719⟩,⟨(R Z405 u70 70),(R u34 Z1723 34),Z2682,Z3882⟩,⟨(R Z613 u108 108),(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z3972⟩,⟨Z937,Z2093,Z3446,Z4104⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1367 u31 31) u59 59),(R u63 Z2399 63),Z3765⟩,⟨Z498,Z1769,Z2733,Z3909⟩,⟨(R u95 Z758 95),Z1988,Z3085,Z3997⟩,⟨(R u82 Z1011 82),(R u34 Z2131 34),Z3524,Z4124⟩⟩,⟨⟨(R Z191 u66 66),Z1424,Z2525,Z3809⟩,⟨Z531,(R u34 Z1802 34),(R u126 Z2788 126),Z3930⟩,⟨Z805,Z2028,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4036⟩,⟨(R u82 Z1115 82),(R (R Z2218 u108 108) u111 111),Z3601,Z4147⟩⟩,⟨⟨Z331,(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R Z2641 u119 119) u123 123),Z3840⟩,⟨Z554,(R Z1877 u5 5),(R (R Z2907 u119 119) u128 128),(R Z3951 u14 14)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2054,Z3324,Z4057⟩,⟨Z1227,Z2241,Z3661,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1322 82),(R u110 Z2370 110),Z3725⟩,⟨(R u1 Z421 1),(R u98 Z1735 98),Z2693,Z3886⟩,⟨(R Z617 u108 108),(R u110 (R u98 Z1942 98) 110),(R (R Z2990 u26 26) u62 62),Z3977⟩,⟨Z953,Z2102,Z3464,Z4109⟩⟩,⟨⟨(R u65 Z126 65),(R u95 Z1372 95),Z2453,Z3784⟩,⟨Z513,Z1780,(R (R Z2748 u119 119) u125 125),Z3914⟩,⟨Z782,(R (R Z2008 u111 111) u119 119),(R Z3092 u59 59),Z4003⟩,⟨(R u23 Z1038 23),(R u110 (R u98 Z2160 98) 110),Z3540,Z4129⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z1436,(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨Z536,(R u98 Z1826 98),(R Z2802 u114 114),Z3935⟩,⟨Z812,Z2039,(R u63 Z3270 63),Z4041⟩,⟨(R u23 Z1135 23),(R (R Z2222 u111 111) u123 123),Z3617,Z4155⟩⟩,⟨⟨Z344,(R u127 (R u95 Z1598 95) 127),Z2647,Z3854⟩,⟨Z558,Z1886,Z2912,(R Z3956 u14 14)⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2059,Z3333,Z4062⟩,⟨(R (R Z1233 u87 87) u96 96),(R u13 Z2294 13),Z3680,(R (R Z1233 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1334 82),(R u110 Z2377 110),Z3739⟩,⟨(R u65 Z434 65),Z1746,(R Z2699 u114 114),Z3898⟩,⟨(R u13 Z637 13),Z1959,Z2995,Z3984⟩,⟨(R u82 Z997 82),(R Z2111 u97 97),Z3488,Z4114⟩⟩,⟨⟨(R u65 Z130 65),(R Z1391 u123 123),Z2460,Z3792⟩,⟨Z519,Z1790,Z2753,Z3919⟩,⟨Z786,Z2013,Z3112,Z4008⟩,⟨Z1059,Z2174,Z3560,Z4135⟩⟩,⟨⟨(R u23 Z310 23),(R Z1443 u96 96),Z2594,Z3829⟩,⟨Z543,(R u98 Z1838 98),(R Z2880 u55 55),(R Z3940 u14 14)⟩,⟨Z821,Z2043,(R u63 (R u32 Z3274 32) 63),Z4046⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2229,Z3632,Z4160⟩⟩,⟨⟨Z372,(R u32 (R u30 Z1620 30) 32),Z2664,Z3862⟩,⟨Z564,Z1894,(R (R Z2934 u59 59) u61 61),Z3961⟩,⟨(R u82 Z906 82),Z2065,Z3341,Z4083⟩,⟨Z1251,(R u110 Z2356 110),Z3688,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1355,(R u63 Z2392 63),Z3761⟩,⟨(R u65 Z452 65),Z1764,(R (R Z2722 u55 55) u61 61),Z3904⟩,⟨(R u13 Z726 13),(R Z1982 u55 55),(R u126 Z3004 126),Z3993⟩,⟨(R u82 Z1007 82),(R Z2116 u97 97),Z3495,Z4119⟩⟩,⟨⟨Z185,Z1404,Z2499,Z3800⟩,⟨Z525,(R Z1795 u97 97),(R u126 Z2781 126),Z3924⟩,⟨(R u32 Z796 32),Z2019,(R (R Z3121 u108 108) u123 123),Z4012⟩,⟨(R Z1072 u87 87),(R Z2195 u59 59),Z3577,Z4139⟩⟩,⟨⟨(R u23 Z320 23),(R u30 (R u13 Z1453 13) 30),(R (R Z2616 u55 55) u59 59),Z3833⟩,⟨Z547,Z1854,Z2897,(R Z3945 u14 14)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2047,Z3320,Z4053⟩,⟨(R u32 (R u23 Z1191 23) 32),Z2235,Z3641,(R u32 (R u23 Z1191 23) 32)⟩⟩,⟨⟨(R Z401 u70 70),(R u34 (R u1 Z1666 1) 34),Z2678,Z3868⟩,⟨Z594,(R Z1901 u97 97),Z2947,Z3967⟩,⟨Z917,Z2086,Z3388,Z4095⟩,⟨Z1265,(R u126 (R u110 Z2361 110) 126),Z3703,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1285,(R u126 (R u110 Z2367 110) 126),Z3721⟩,⟨Z406,(R u34 Z1724 34),Z2690,Z3883⟩,⟨(R Z614 u108 108),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z3973⟩,⟨(R Z941 u20 20),Z2094,Z3460,Z4105⟩⟩,⟨⟨(R u65 Z117 65),(R u95 Z1368 95),(R u63 Z2401 63),Z3771⟩,⟨(R Z509 u66 66),Z1777,Z2736,Z3910⟩,⟨(R u95 Z767 95),Z1997,Z3086,Z3998⟩,⟨(R u82 Z1012 82),(R u110 (R u98 Z2148 98) 110),Z3536,Z4125⟩⟩,⟨⟨(R u65 Z232 65),Z1428,(R (R Z2537 u97 97) u114 114),Z3810⟩,⟨Z532,(R u34 Z1810 34),(R u126 Z2793 126),Z3931⟩,⟨Z807,Z2031,(R u63 Z3235 63),Z4038⟩,⟨(R (R Z1126 u70 70) u94 94),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3613,Z4149⟩⟩,⟨⟨Z333,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R (R Z2642 u119 119) u123 123),Z3847⟩,⟨Z555,Z1880,(R (R Z2909 u119 119) u128 128),(R Z3952 u14 14)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2055,Z3325,Z4059⟩,⟨(R (R Z1229 u87 87) u96 96),Z2242,Z3665,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1323 82),(R u126 (R u110 Z2371 110) 126),Z3733⟩,⟨(R u13 (R u1 Z423 1) 13),(R u98 Z1736 98),(R Z2695 u114 114),Z3895⟩,⟨(R u13 Z630 13),(R u98 Z1943 98),(R (R Z2991 u26 26) u62 62),Z3978⟩,⟨Z963,Z2103,Z3465,Z4110⟩⟩,⟨⟨(R u65 Z127 65),(R u95 Z1373 95),(R Z2456 u46 46),Z3787⟩,⟨Z515,Z1781,(R (R Z2750 u119 119) u125 125),Z3915⟩,⟨(R u32 Z783 32),(R (R Z2009 u111 111) u119 119),(R Z3093 u59 59),Z4005⟩,⟨(R (R Z1048 u5 5) u22 22),(R u110 (R u98 Z2161 98) 110),Z3542,Z4130⟩⟩,⟨⟨Z300,Z1440,(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨Z539,(R u98 Z1828 98),Z2859,Z3936⟩,⟨Z814,Z2040,(R u63 (R u32 Z3271 32) 63),Z4042⟩,⟨(R u23 Z1141 23),Z2224,Z3618,Z4156⟩⟩,⟨⟨(R Z347 u87 87),(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2652,Z3858⟩,⟨Z559,Z1888,Z2921,(R Z3957 u14 14)⟩,⟨(R u82 Z901 82),Z2060,Z3335,Z4063⟩,⟨Z1235,(R (R Z2297 u46 46) u61 61),Z3683,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1341,(R u63 Z2385 63),Z3756⟩,⟨(R u65 Z441 65),Z1751,Z2700,Z3899⟩,⟨(R (R u13 (R Z639 u5 5) 13) u14 14),Z1962,(R u126 Z2997 126),Z3985⟩,⟨(R u82 Z998 82),(R Z2112 u97 97),Z3489,Z4115⟩⟩,⟨⟨Z172,Z1394,(R u110 Z2476 110),Z3793⟩,⟨Z520,Z1791,Z2756,Z3920⟩,⟨(R u32 Z787 32),Z2014,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4009⟩,⟨Z1069,Z2179,Z3572,Z4136⟩⟩,⟨⟨(R u23 Z317 23),(R Z1445 u96 96),Z2598,Z3830⟩,⟨Z544,(R u98 Z1841 98),(R Z2881 u55 55),(R Z3941 u14 14)⟩,⟨(R Z824 u96 96),Z2044,Z3317,Z4047⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2230,Z3633,Z4162⟩⟩,⟨⟨Z384,(R u32 Z1623 32),(R Z2670 u20 20),Z3863⟩,⟨Z565,Z1898,(R (R Z2935 u59 59) u61 61),Z3962⟩,⟨(R u82 Z907 82),Z2076,Z3349,Z4085⟩,⟨Z1254,(R u110 Z2357 110),Z3689,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1363 u31 31) u59 59),(R u63 Z2394 63),Z3762⟩,⟨(R Z455 u77 77),Z1765,(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨(R u13 Z735 13),(R Z1983 u55 55),(R u126 Z3010 126),Z3994⟩,⟨(R u82 Z1008 82),Z2117,Z3496,Z4120⟩⟩,⟨⟨Z187,(R u32 Z1413 32),Z2511,Z3803⟩,⟨Z528,(R Z1796 u97 97),Z2782,Z3926⟩,⟨(R u32 Z797 32),Z2020,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4013⟩,⟨(R Z1075 u87 87),(R Z2196 u59 59),Z3578,Z4141⟩⟩,⟨⟨(R Z322 u5 5),(R u30 (R u13 Z1455 13) 30),(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨Z548,Z1866,Z2898,(R Z3947 u14 14)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2051,Z3321,Z4054⟩,⟨(R u23 Z1192 23),Z2236,Z3644,(R u23 Z1192 23)⟩⟩,⟨⟨(R Z402 u70 70),(R u34 (R u1 Z1668 1) 34),Z2679,Z3875⟩,⟨Z597,(R Z1903 u97 97),Z2948,Z3969⟩,⟨(R u23 Z934 23),Z2088,Z3422,Z4097⟩,⟨Z1268,(R u110 Z2362 110),Z3706,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1286,(R u110 Z2368 110),Z3722⟩,⟨(R u13 (R u1 Z417 1) 13),(R u34 Z1726 34),Z2691,Z3884⟩,⟨(R Z615 u108 108),(R u110 (R u98 Z1936 98) 110),(R (R Z2964 u123 123) u125 125),Z3975⟩,⟨Z951,Z2096,Z3462,Z4106⟩⟩,⟨⟨(R u65 Z118 65),Z1369,(R u63 Z2402 63),Z3773⟩,⟨(R Z510 u66 66),Z1778,Z2745,Z3912⟩,⟨(R (R Z772 u77 77) u111 111),(R (R Z2005 u111 111) u119 119),Z3087,Z3999⟩,⟨Z1021,(R u98 Z2151 98),Z3538,Z4127⟩⟩,⟨⟨(R u65 Z233 65),Z1429,(R (R Z2538 u97 97) u114 114),Z3813⟩,⟨Z533,(R u34 Z1811 34),(R u126 Z2794 126),Z3932⟩,⟨Z808,Z2033,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4039⟩,⟨(R u23 Z1130 23),(R (R Z2220 u108 108) u123 123),Z3614,Z4153⟩⟩,⟨⟨Z335,(R u127 (R u95 Z1592 95) 127),(R (R Z2645 u119 119) u123 123),Z3848⟩,⟨Z556,Z1881,(R (R Z2910 u119 119) u128 128),(R Z3953 u14 14)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2056,Z3327,Z4060⟩,⟨(R (R Z1230 u87 87) u96 96),Z2247,Z3668,(R (R Z1230 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1328 82),(R u126 (R u110 Z2374 110) 126),Z3735⟩,⟨(R u13 (R u1 Z424 1) 13),(R u98 Z1739 98),(R Z2696 u114 114),(R Z3896 u14 14)⟩,⟨(R u13 Z631 13),(R u110 (R u98 Z1948 98) 110),(R u126 Z2992 126),Z3979⟩,⟨(R Z964 u87 87),Z2106,Z3467,Z4111⟩⟩,⟨⟨(R u65 Z128 65),(R u95 Z1379 95),(R Z2458 u46 46),Z3789⟩,⟨Z517,Z1782,(R Z2751 u125 125),Z3916⟩,⟨Z784,(R (R Z2010 u111 111) u119 119),(R Z3094 u59 59),Z4006⟩,⟨Z1057,(R u98 Z2163 98),Z3543,Z4131⟩⟩,⟨⟨(R u23 Z308 23),(R Z1441 u96 96),(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨Z541,(R u98 Z1829 98),Z2872,Z3937⟩,⟨Z816,Z2041,(R u63 Z3272 63),Z4044⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2226,Z3619,Z4158⟩⟩,⟨⟨(R Z349 u87 87),(R u32 (R u30 Z1617 30) 32),Z2653,Z3860⟩,⟨Z560,Z1892,Z2922,(R Z3958 u14 14)⟩,⟨(R u82 Z902 82),Z2063,Z3337,Z4079⟩,⟨Z1247,(R u110 Z2307 110),Z3684,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1343,(R u63 Z2388 63),Z3758⟩,⟨(R u65 Z446 65),Z1754,Z2710,Z3901⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z1965,(R u126 Z2998 126),Z3986⟩,⟨(R u82 Z999 82),(R Z2114 u97 97),Z3491,Z4116⟩⟩,⟨⟨Z176,(R u32 Z1400 32),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3794⟩,⟨Z522,Z1792,(R (R Z2778 u22 22) u62 62),Z3921⟩,⟨(R u32 Z794 32),Z2016,(R (R Z3119 u123 123) u128 128),Z4010⟩,⟨(R Z1070 u87 87),(R Z2191 u59 59),Z3574,Z4137⟩⟩,⟨⟨Z318,Z1447,Z2604,Z3831⟩,⟨Z545,(R Z1850 u108 108),(R Z2883 u55 55),(R Z3942 u14 14)⟩,⟨(R Z827 u96 96),Z2045,Z3318,Z4048⟩,⟨Z1182,Z2231,Z3635,Z4163⟩⟩,⟨⟨Z387,(R u32 (R Z1631 u31 31) 32),(R Z2671 u20 20),Z3864⟩,⟨Z584,(R Z1899 u97 97),(R (R Z2938 u59 59) u61 61),Z3964⟩,⟨(R u82 Z910 82),Z2077,Z3382,Z4091⟩,⟨(R Z1256 u26 26),(R u126 (R u110 Z2358 110) 126),Z3691,(R Z1256 u26 26)⟩⟩⟩,⟨⟨⟨Z113,(R (R Z1364 u31 31) u59 59),(R u63 Z2396 63),Z3763⟩,⟨Z486,Z1766,(R (R Z2726 u55 55) u61 61),Z3907⟩,⟨(R Z749 u31 31),(R Z1984 u55 55),(R Z3015 u114 114),Z3995⟩,⟨(R u82 Z1009 82),(R u34 Z2119 34),Z3498,Z4121⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1418 u20 20) u26 26),Z2512,Z3805⟩,⟨Z529,Z1799,Z2783,Z3928⟩,⟨(R Z799 u14 14),Z2021,(R (R Z3123 u108 108) u128 128),Z4014⟩,⟨(R u82 Z1103 82),Z2211,Z3579,Z4143⟩⟩,⟨⟨Z328,(R u13 Z1464 13),(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨Z550,(R Z1874 u5 5),Z2904,(R Z3949 u14 14)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2052,Z3322,Z4055⟩,⟨(R u32 Z1202 32),Z2239,Z3649,(R u32 Z1202 32)⟩⟩,⟨⟨(R Z403 u70 70),(R u34 (R u1 Z1669 1) 34),Z2680,Z3880⟩,⟨Z608,Z1905,Z2958,Z3970⟩,⟨(R u23 Z935 23),Z2089,Z3424,Z4099⟩,⟨Z1277,(R u126 (R u110 Z2363 110) 126),Z3716,Z1277⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
