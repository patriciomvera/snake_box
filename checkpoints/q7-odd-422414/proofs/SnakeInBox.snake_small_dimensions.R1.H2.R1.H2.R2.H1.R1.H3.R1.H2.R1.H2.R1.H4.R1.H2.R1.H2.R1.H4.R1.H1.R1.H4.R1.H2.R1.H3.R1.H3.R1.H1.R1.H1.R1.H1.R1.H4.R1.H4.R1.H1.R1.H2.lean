import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12685107379) (lf 3547567) (lf 141838208024582)) (node (lf 1728659) (lf 15906611405) (lf 3391859) (lf 1728659)) (node (lf 11342766217) (lf 16711885001) (lf 113261912113206) (lf 11342766217)) (node (lf 132503030833297) (lf 132507057873101) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 1138699) (lf 4094107697) (lf 3522863) (lf 1138699)) (node (lf 50031738724379) (lf 14027448521) (lf 3506559) (lf 50031738724379)) (node (lf 102815948431499) (lf 14832738461) (lf 117661569302606) (lf 102815948431499)) (node (lf 1089971177462849682) (lf 1666395641519816786) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 918828891648401546) (lf 127008023060679) (lf 3547567) (lf 918828891648401546)) (node (lf 990895282651824268) (lf 133605361377491) (lf 85772107743256) (lf 990895282651824268)) (node (lf 12684992653) (lf 16242262243) (lf 128657491050586) (lf 12684992653)) (node (lf 11437260579666835947558) (lf 66528306077753) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 13892706439) (lf 120410416455883) (lf 3514795) (lf 13892706439)) (node (lf 10847144912192706764806) (lf 1540282755513507910) (lf 128653330300956) (lf 10847144912192706764806)) (node (lf 1450033) (lf 66527500754985) (lf 1966192) (lf 1450033)) (node (lf 8120639529) (lf 1794235) (lf 8120639529) (lf 8120639529)))) (node (node (node (lf 9799024774) (lf 1548349) (lf 3178789) (lf 9799024774)) (node (lf 1499289) (lf 12322848423588720590862) (lf 3252619) (lf 1499289)) (node (lf 15637815465) (lf 9150562459341049888920) (lf 128655075131446) (lf 15637815465)) (node (lf 1466419) (lf 131957301805228) (lf 1466419) (lf 1466419))) (node (node (lf 9597722763) (lf 11806195463340117327904) (lf 3424567) (lf 9597722763)) (node (lf 10537361547) (lf 132505178595473) (lf 95667175669776) (lf 10537361547)) (node (lf 1053944578930204810) (lf 6376054863) (lf 131955220676686) (lf 1053944578930204810)) (node (lf 12416622771) (lf 16443662563) (lf 12416622771) (lf 12416622771))) (node (node (lf 43433863536651) (lf 1035941177416278150) (lf 3490127) (lf 43433863536651)) (node (lf 2214830097) (lf 7852433491) (lf 117657945423896) (lf 2214830097)) (node (lf 11142112670088899674150) (lf 1612345848116068390) (lf 1785946) (lf 11142112670088899674150)) (node (lf 12416639155) (lf 136905641238745) (lf 12416639155) (lf 12416639155))) (node (node (lf 1187857) (lf 129207314800843) (lf 3408231) (lf 1187857)) (node (lf 100617059360903) (lf 14430134471) (lf 100067235512366) (lf 100617059360903)) (node (lf 7583703087) (lf 136904835915977) (lf 7583703087) (lf 7583703087)) (node (lf 136901614297241) (lf 210015311609918) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 1171591) (lf 103916399665309) (lf 3326245) (lf 1171591)) (node (lf 1499271) (lf 114363102478534) (lf 3187075) (lf 1499271)) (node (lf 32438747504683) (lf 14832853203) (lf 113262180548666) (lf 32438747504683)) (node (lf 63225878437907) (lf 13577380161131920359472) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 13624270987) (lf 11806492702015035408416) (lf 3359035) (lf 13624270987)) (node (lf 14698111123) (lf 14027399313) (lf 117657408552976) (lf 14698111123)) (node (lf 7315234859) (lf 1802456) (lf 119861129461846) (lf 7315234859)) (node (lf 16443187381) (lf 1675403390463148084) (lf 16443187381) (lf 16443187381))) (node (node (lf 96216999387275) (lf 15638012103) (lf 3473751) (lf 96216999387275)) (node (lf 1482921) (lf 16443416787) (lf 131951596797976) (lf 1482921)) (node (lf 97318524510375) (lf 127008828350631) (lf 136354877866086) (lf 97318524510375)) (node (lf 1515577) (lf 136905573990584) (lf 1515577) (lf 1515577))) (node (node (lf 936828446616682632) (lf 1053962173263995018) (lf 3539303) (lf 936828446616682632)) (node (lf 819750800968704134) (lf 14564384981) (lf 119858445107246) (lf 819750800968704134)) (node (lf 7583703081) (lf 1080992019110232232) (lf 7583703081) (lf 7583703081)) (node (lf 1116994424628641944) (lf 3162371) (lf 1116994424628641944) (lf 1116994424628641944)))) (node (node (node (lf 1630343) (lf 516155) (lf 3359023) (lf 1630343)) (node (lf 1253401) (lf 1712209) (lf 3383707) (lf 1253401)) (node (lf 10994736881380184383498) (lf 14832853205) (lf 128655343566906) (lf 10994736881380184383498)) (node (lf 102816485367955) (lf 132506990543024) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 7453250302387237781643) (lf 14228750536) (lf 3375425) (lf 7453250302387237781643)) (node (lf 8043618171440365453450) (lf 1728595) (lf 131951059927056) (lf 8043618171440365453450)) (node (lf 12684992683) (lf 194620672491619) (lf 133055269191766) (lf 12684992683)) (node (lf 9002857885867424759956) (lf 136905641074869) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 11745222795) (lf 15638143177) (lf 3391835) (lf 11745222795)) (node (lf 30239724216359) (lf 16443482325) (lf 102265050841116) (lf 30239724216359)) (node (lf 96768768688294) (lf 127558852591782) (lf 136355146301546) (lf 96768768688294)) (node (lf 8120639543) (lf 1990875) (lf 8120639543) (lf 8120639543))) (node (node (lf 1220755) (lf 15906480331) (lf 3375473) (lf 1220755)) (node (lf 3825541159) (lf 136903762043081) (lf 133052584837166) (lf 3825541159)) (node (lf 132503030849709) (lf 59930564976683) (lf 132503030849709) (lf 132503030849709)) (node (lf 11584834534455804051498) (lf 3350935) (lf 11584834534455804051498) (lf 11584834534455804051498))))) (node (node (node (node (lf 1138823) (lf 12685107371) (lf 3383707) (lf 1138823)) (node (lf 954862087250813074) (lf 1695823) (lf 3424627) (lf 954862087250813074)) (node (lf 15637749927) (lf 14564270233) (lf 117659958689846) (lf 15637749927)) (node (lf 132503030800529) (lf 132507057873069) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 2885804043) (lf 4094107681) (lf 3211569) (lf 2885804043)) (node (lf 50031738707987) (lf 132505178595529) (lf 3539327) (lf 50031738707987)) (node (lf 102816082649227) (lf 995415378645057692) (lf 119860592590926) (lf 102816082649227)) (node (lf 1089973376486105234) (lf 1666395641519816754) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 918828892453732493) (lf 127008023109831) (lf 3359055) (lf 918828892453732493)) (node (lf 1269903) (lf 981902380739747986) (lf 100065759117336) (lf 1269903)) (node (lf 15906349229) (lf 1892455) (lf 131956025983066) (lf 15906349229)) (node (lf 1396149973103861810) (lf 13872528070710125199416) (lf 1396149973103861810) (lf 1396149973103861810))) (node (node (lf 113811198697607) (lf 129206509478091) (lf 3162467) (lf 113811198697607)) (node (lf 100617059377319) (lf 1540282755446358086) (lf 131951865233436) (lf 100617059377319)) (node (lf 3288719405) (lf 136905372803303) (lf 136355683172466) (lf 3288719405)) (node (lf 8120639513) (lf 133056612221114) (lf 8120639513) (lf 8120639513)))) (node (node (node (lf 2617368583) (lf 4094124085) (lf 3195173) (lf 2617368583)) (node (lf 1761433) (lf 12322848423038629232654) (lf 3375481) (lf 1761433)) (node (lf 15637881001) (lf 12765570287955625000986) (lf 131953610063926) (lf 15637881001)) (node (lf 32439284441139) (lf 1974385) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 10403029131) (lf 11806492702015303909424) (lf 3473719) (lf 10403029131)) (node (lf 12550643867) (lf 16174948557) (lf 100065222246416) (lf 12550643867)) (node (lf 1417261) (lf 14832836817) (lf 133054732320846) (lf 1417261)) (node (lf 12148170901) (lf 16443662547) (lf 12148170901) (lf 12148170901))) (node (node (lf 43433863536647) (lf 1035945575462789254) (lf 3359063) (lf 43433863536647)) (node (lf 2214797329) (lf 7852466261) (lf 119856968712216) (lf 2214797329)) (node (lf 11142112670088899674126) (lf 1612345298024710182) (lf 128658296356966) (lf 11142112670088899674126)) (node (lf 12416639143) (lf 136904835801273) (lf 12416639143) (lf 12416639143))) (node (node (lf 44531361898505) (lf 120410416439435) (lf 3424615) (lf 44531361898505)) (node (lf 127005875364007) (lf 118761685926086) (lf 102266258800686) (lf 127005875364007)) (node (lf 62125695688721) (lf 136904835915945) (lf 62125695688721) (lf 62125695688721)) (node (lf 136901614280857) (lf 8658034801) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 11208351879) (lf 103916399599773) (lf 3162407) (lf 11208351879)) (node (lf 1761415) (lf 114363102478478) (lf 3219847) (lf 1761415)) (node (lf 32438747488267) (lf 14832853195) (lf 117660227125306) (lf 32438747488267)) (node (lf 11289920813158069854226) (lf 132506789224625) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 11476885643) (lf 1679561) (lf 3391803) (lf 11476885643)) (node (lf 12550627467) (lf 132505178546321) (lf 119856431841296) (lf 12550627467)) (node (lf 4094042157) (lf 1802448) (lf 126458199326806) (lf 4094042157)) (node (lf 12685058197) (lf 1675405039931916340) (lf 12685058197) (lf 12685058197))) (node (node (lf 9731956871) (lf 14564335817) (lf 3490135) (lf 9731956871)) (node (lf 1482925) (lf 14832836821) (lf 136349643374616) (lf 1482925)) (node (lf 97318524510351) (lf 127558852821190) (lf 1884262) (lf 97318524510351)) (node (lf 3825655861) (lf 136904768684216) (lf 3825655861) (lf 3825655861))) (node (node (lf 7674638247921714299016) (lf 7315529805) (lf 3457387) (lf 7674638247921714299016)) (node (lf 1035923583082487942) (lf 14564384969) (lf 126455514972206) (lf 1035923583082487942)) (node (lf 7583703057) (lf 1117020816129196200) (lf 7583703057) (lf 7583703057)) (node (lf 33539064487979) (lf 3187075) (lf 33539064487979) (lf 33539064487979)))) (node (node (node (lf 13356032135) (lf 516151) (lf 3408175) (lf 13356032135)) (node (lf 10330573028833030774792) (lf 62127843434513) (lf 3408255) (lf 10330573028833030774792)) (node (lf 102816082665643) (lf 14832853197) (lf 131953878499386) (lf 102816082665643)) (node (lf 102816619585683) (lf 132506722107568) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 95117487743115) (lf 1630279) (lf 3440961) (lf 95117487743115)) (node (lf 990878240020267148) (lf 63228026216531) (lf 133050571571216) (lf 990878240020267148)) (node (lf 15906218155) (lf 194621209362531) (lf 136353804124246) (lf 15906218155)) (node (lf 1499191) (lf 136355885498580) (lf 1499191) (lf 1499191))) (node (node (lf 13892706443) (lf 15638012041) (lf 3473755) (lf 13892706443)) (node (lf 30239724199943) (lf 14832803989) (lf 113260167282716) (lf 30239724199943)) (node (lf 96768768688270) (lf 127008761233574) (lf 1917034) (lf 96768768688270)) (node (lf 66524279136281) (lf 1990843) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 10403094675) (lf 14832771277) (lf 3457393) (lf 10403094675)) (node (lf 3825606697) (lf 16711885013) (lf 136351119769646) (lf 3825606697)) (node (lf 97318524493969) (lf 1630361895557480490) (lf 97318524493969) (lf 97318524493969)) (node (lf 11584834534455804051482) (lf 3449251) (lf 11584834534455804051482) (lf 11584834534455804051482))))) (node (node (node (node (lf 1204359) (lf 12685107355) (lf 3211535) (lf 1204359)) (node (lf 1253523) (lf 12322848423588720623686) (lf 3506547) (lf 1253523)) (node (lf 12416589993) (lf 16711884953) (lf 119858981978166) (lf 12416589993)) (node (lf 797232803100295312) (lf 132507057627309) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 5033287691) (lf 4094042145) (lf 3162419) (lf 5033287691)) (node (lf 50031738707979) (lf 16174948559) (lf 83572547584016) (lf 50031738707979)) (node (lf 129205167055019) (lf 6376087639) (lf 126457662455886) (lf 129205167055019)) (node (lf 3825639475) (lf 1666395641519685682) (lf 3825639475) (lf 3825639475))) (node (node (lf 1171471) (lf 127007486173319) (lf 3440975) (lf 1171471)) (node (lf 1261710) (lf 1089988771796639890) (lf 102264782405656) (lf 1261710)) (node (lf 1433647) (lf 57731273252903) (lf 133055537627226) (lf 1433647)) (node (lf 1396149973103861798) (lf 13872528070710125068344) (lf 1396149973103861798) (lf 1396149973103861798))) (node (node (lf 13892968591) (lf 113813212455051) (lf 3309923) (lf 13892968591)) (node (lf 127005338443943) (lf 14564384979) (lf 136349911810076) (lf 127005338443943)) (node (lf 3288719401) (lf 132506789404873) (lf 1982578) (lf 3288719401)) (node (lf 136901614297269) (lf 1056863) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 4765048839) (lf 4094124077) (lf 3227941) (lf 4765048839)) (node (lf 1499283) (lf 114912858300615) (lf 3424633) (lf 1499283)) (node (lf 15637749897) (lf 12765570287955624935450) (lf 136351656640566) (lf 15637749897)) (node (lf 32439284424723) (lf 13577380161132188991536) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 10403045515) (lf 11806492702015303909408) (lf 3506487) (lf 10403045515)) (node (lf 14698127515) (lf 14027432081) (lf 102264245534736) (lf 14698127515)) (node (lf 3288703019) (lf 14765719760) (lf 136353267253326) (lf 3288703019)) (node (lf 16443154611) (lf 1099011914909499570) (lf 16443154611) (lf 16443154611))) (node (node (lf 9961593089371192508422) (lf 14027399367) (lf 3408215) (lf 9961593089371192508422)) (node (lf 160532187676712) (lf 14564368595) (lf 126454038577176) (lf 160532187676712)) (node (lf 11142112670088899641358) (lf 128108608643271) (lf 131956831289446) (lf 11142112670088899641358)) (node (lf 12282388647) (lf 136905574121688) (lf 12282388647) (lf 12282388647))) (node (node (lf 114908697059469) (lf 129206509461643) (lf 3457383) (lf 114908697059469)) (node (lf 127005338427527) (lf 1777753) (lf 113261375242286) (lf 127005338427527)) (node (lf 7583703085) (lf 136905372803273) (lf 7583703085) (lf 7583703085)) (node (lf 833265998702641304) (lf 1056889) (lf 833265998702641304) (lf 833265998702641304)))) (node (node (node (lf 13355835527) (lf 103916332548252) (lf 3162411) (lf 13355835527)) (node (lf 1761463) (lf 114363102445710) (lf 3416479) (lf 1761463)) (node (lf 58827831894059) (lf 990912328639266970) (lf 119859250413626) (lf 58827831894059)) (node (lf 102816619602099) (lf 132506990739664) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 13624369291) (lf 1745097) (lf 3506491) (lf 13624369291)) (node (lf 14698111115) (lf 16174948497) (lf 126453501706256) (lf 14698111115)) (node (lf 7315365933) (lf 1769680) (lf 128657222615126) (lf 7315365933)) (node (lf 16443220149) (lf 136905641320661) (lf 16443220149) (lf 16443220149))) (node (node (lf 11745239183) (lf 15638077641) (lf 3539287) (lf 11745239183)) (node (lf 12081004712) (lf 16443449557) (lf 1245208) (lf 12081004712)) (node (lf 96218744414351) (lf 127558852821158) (lf 131957099724906) (lf 96218744414351)) (node (lf 3825655849) (lf 1121530463204868280) (lf 3825655849) (lf 3825655849))) (node (node (lf 936845489248256140) (lf 14027432139) (lf 3244397) (lf 936845489248256140)) (node (lf 1035927981128999046) (lf 16711885015) (lf 128654538260526) (lf 1035927981128999046)) (node (lf 91882494582086001678942224) (lf 1117024664621220008) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 33539064422427) (lf 3195139) (lf 33539064422427) (lf 33539064422427)))) (node (node (node (lf 900812294115631238) (lf 516143) (lf 3457327) (lf 900812294115631238)) (node (lf 972878684850651272) (lf 14027448525) (lf 3441023) (lf 972878684850651272)) (node (lf 96218878664843) (lf 14832853149) (lf 136351925076026) (lf 96218878664843)) (node (lf 133603213631667) (lf 1990771) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 112709673787531) (lf 56630687948871) (lf 3473729) (lf 112709673787531)) (node (lf 990895282651873428) (lf 63227757748243) (lf 136349106503696) (lf 990895282651873428)) (node (lf 12685025453) (lf 15705358563) (lf 1753174) (lf 12685025453)) (node (lf 31339772796967) (lf 134706416484532) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 113811198697611) (lf 1663051) (lf 3490139) (lf 113811198697611)) (node (lf 56628540203047) (lf 12617996333166656897094) (lf 119857237147676) (lf 56628540203047)) (node (lf 96768768655502) (lf 1908841) (lf 133057014022256) (lf 96768768655502)) (node (lf 8120639541) (lf 1925339) (lf 8120639541) (lf 8120639541))) (node (node (lf 1269907) (lf 15906513101) (lf 3482023) (lf 1269907)) (node (lf 11879653543) (lf 14564368537) (lf 1425454) (lf 11879653543)) (node (lf 132503030849705) (lf 1062978719843958954) (lf 132503030849705) (lf 132503030849705)) (node (lf 11584834534455803985946) (lf 3482023) (lf 11584834534455803985946) (lf 11584834534455803985946))))) (node (node (node (node (lf 1204363) (lf 846779546229620890) (lf 3522841) (lf 1204363)) (node (lf 1253511) (lf 12322848423588720623630) (lf 3342709) (lf 1253511)) (node (lf 11879653513) (lf 136903761928345) (lf 126456051843126) (lf 11879653513)) (node (lf 1080961228892078224) (lf 130307833036972) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 2885902347) (lf 3825606689) (lf 3359031) (lf 2885902347)) (node (lf 10537361555) (lf 14027448465) (lf 85771570872336) (lf 10537361555)) (node (lf 129204361715851) (lf 6376087631) (lf 128656685744206) (lf 129204361715851)) (node (lf 4094107701) (lf 1666395090623021106) (lf 4094107701) (lf 4094107701))) (node (node (lf 43433863553039) (lf 963883583378350214) (lf 3457359) (lf 43433863553039)) (node (lf 2214830105) (lf 1089990970819895442) (lf 113259898847256) (lf 2214830105)) (node (lf 26941189349391) (lf 1612345848116297798) (lf 136354072559706) (lf 26941189349391)) (node (lf 1396149973036711974) (lf 13872528070709319761976) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 7600842263877932630150) (lf 120410282221707) (lf 3342691) (lf 7600842263877932630150)) (node (lf 127005875314855) (lf 14564384967) (lf 1277980) (lf 127005875314855)) (node (lf 3288719377) (lf 132506789404841) (lf 2031736) (lf 3288719377)) (node (lf 136901614297257) (lf 778303) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 11208302727) (lf 4094124061) (lf 3309861) (lf 11208302727)) (node (lf 1761427) (lf 114912858267791) (lf 3449251) (lf 1761427)) (node (lf 1400875) (lf 12765570287405265141786) (lf 1490998) (lf 1400875)) (node (lf 63225878470707) (lf 13577380161132188794928) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 11476787339) (lf 11806492702015303843872) (lf 3522871) (lf 11476787339)) (node (lf 12550627475) (lf 16174948553) (lf 113259361976336) (lf 12550627475)) (node (lf 4094009387) (lf 14765719760) (lf 1687630) (lf 4094009387)) (node (lf 12685090997) (lf 2007157) (lf 12685090997) (lf 12685090997))) (node (node (lf 9731956875) (lf 14564270279) (lf 3424599) (lf 9731956875)) (node (lf 1417385) (lf 14832804051) (lf 128653061865496) (lf 1417385)) (node (lf 11142112669538808283150) (lf 128108608413863) (lf 133056342933606) (lf 11142112669538808283150)) (node (lf 101167352135846) (lf 136905574121656) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 792713258540826760) (lf 1053962173398221003) (lf 3506535) (lf 792713258540826760)) (node (lf 127005875298439) (lf 66526426882073) (lf 117659421818926) (lf 127005875298439)) (node (lf 3288670225) (lf 136905372803241) (lf 3288670225) (lf 3288670225)) (node (lf 1116994424628740248) (lf 1056881) (lf 1116994424628740248) (lf 1116994424628740248)))) (node (node (node (lf 1368199) (lf 103916332482716) (lf 3244331) (lf 1368199)) (node (lf 963870386017157254) (lf 113813011087502) (lf 3359103) (lf 963870386017157254)) (node (lf 10994736874783114616842) (lf 1810525) (lf 126456320278586) (lf 10994736874783114616842)) (node (lf 133602945179827) (lf 132506990739632) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 13624500363) (lf 1745101) (lf 3522875) (lf 13624500363)) (node (lf 14698373275) (lf 8855378520966094717072) (lf 128652524994576) (lf 14698373275)) (node (lf 11879686315) (lf 63229100089443) (lf 131955757547606) (lf 11879686315)) (node (lf 16443154581) (lf 136905641320629) (lf 16443154581) (lf 16443154581))) (node (node (lf 13892722831) (lf 14027399305) (lf 3359067) (lf 13892722831)) (node (lf 1368103) (lf 14564368533) (lf 100066027552796) (lf 1368103)) (node (lf 792729753094504590) (lf 1044962122311188646) (lf 133056611369066) (lf 792729753094504590)) (node (lf 3825655833) (lf 1990891) (lf 3825655833) (lf 3825655833))) (node (node (lf 3422773267) (lf 14832738507) (lf 3342701) (lf 3422773267)) (node (lf 1035927981531652230) (lf 14564384921) (lf 131953073193006) (lf 1035927981531652230)) (node (lf 97318524526737) (lf 1925227) (lf 97318524526737) (lf 97318524526737)) (node (lf 32439015923739) (lf 3293443) (lf 32439015923739) (lf 32439015923739)))) (node (node (node (lf 900812294652502150) (lf 4228309039) (lf 3506479) (lf 900812294652502150)) (node (lf 1269787) (lf 132505178595533) (lf 3473791) (lf 1269787)) (node (lf 129204361732267) (lf 14832803997) (lf 1523770) (lf 129204361732267)) (node (lf 837769598330101906) (lf 64329148424243) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 112710479093899) (lf 127007486189767) (lf 3522881) (lf 112710479093899)) (node (lf 990895282651873420) (lf 133605092925651) (lf 1179664) (lf 990895282651873420)) (node (lf 15906250925) (lf 16242229475) (lf 126458467762266) (lf 15906250925)) (node (lf 11437260579666835947558) (lf 2039929) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 11745222791) (lf 58829979639883) (lf 3318163) (lf 11745222791)) (node (lf 10847144907794660253702) (lf 1540282755513507922) (lf 126454307012636) (lf 10847144907794660253702)) (node (lf 96218677297294) (lf 66528037642343) (lf 136355548954736) (lf 96218677297294)) (node (lf 3825541145) (lf 1925307) (lf 3825541145) (lf 3825541145))) (node (node (lf 1466515) (lf 14027432077) (lf 3359091) (lf 1466515)) (node (lf 12416524455) (lf 136903762026649) (lf 102266795671606) (lf 12416524455)) (node (lf 132503030849681) (lf 1639370194860736556) (lf 132503030849681) (lf 132503030849681)) (node (lf 11584834533905444192282) (lf 3514795) (lf 11584834533905444192282) (lf 11584834533905444192282))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12a2160c2c105d5 0x8e2254c17302d2 0x934149456984a6 0x126421c456b852e) (w 0x10fe200843e8adb 0x10ec246c48f0919 0x15c60b982308adf 0xfa220cc4990831)) (q (w 0x125c1f445738942 0x15d624584038806 0x11b2218c4990861 0x40c1ba457787fa) (w 0x15ee13a85688af3 0x126423c457d852a 0x11d22c0c4970aff 0x3341bf840d0912))) (q (q (w 0x160e06e814888eb 0x128a2c2c1690461 0x138a2c3c3e90802 0x86c27f4589841e) (w 0x15f414b458b8432 0x163608a814a8afb 0x64c20484910849 0x7640e04193819a)) (q (w 0x3e007801e884b 0x10e20cfc1a9033d 0xc0c19a458f8862 0x164e15283348b23) (w 0x222cac0650189 0x8ba2cbc4fd00b2 0x11f422345998432 0xf5618283d4888f)))) (q (q (q (w 0x11222cdc2af0669 0x107e20f844988c2 0x10d21fdc3fb0851 0x1254219442987fe) (w 0x10a6214845c886b 0x16762a483250a79 0x167e05380a90011 0xa422d0c2a10471)) (q (w 0xc6c2d045a38486 0x127624e83e88b4b 0x14c22c3c587085d 0x10722d3c3270652) (w 0x10f40a685a987fa 0x16b614e82388b57 0x10e4213c499084d 0x10b22d8c1c50b5f))) (q (q (w 0x123c22743ff87fe 0x112e24c844a885b 0xfa420e847d093d 0x1082227c14d083b) (w 0x16c06244218802 0x56a2dac0b30b67 0xfe420845b780ca 0x16406243f9819a)) (q (w 0x2cc05780088823 0x16ee24c84428b73 0x113422cc49508b1 0xa942b0444d8616) (w 0x14dc1b185328b7b 0x17062bb84508b7f 0xa7414982770665 0x3ac0af45c380ca))))) (q (q (q (q (w 0x153c15d853e8b8b 0x172610784e68b8f 0xfa4117856d092d 0x145c10784de892f) (w 0x1736091815e8b97 0x1742e7c12302b5 0xe5c12a83728ba3 0x118425045d38732)) (q (w 0x94c12c839a8943 0x175e1fe847a8bab 0x7ba1c4c27d0711 0x8c20f7c1f101a2) (w 0x16ac11841f182ce 0x16ae1f383e502ce 0x9c2241c48f0905 0xa5414b827584ea))) (q (q (w 0x11fe24c847e8bb3 0xf1a24cc1050309 0x163c0fd45db8916 0xfc22eec22d0b1f) (w 0x33400084090922 0x178624a84808bbf 0x11a22f1c1610731 0x2240c481092a)) (q (w 0x92a1f8c3f307e2 0x6414a43f3849a 0xa5c1f982928bcb 0x4a22f3c26b07e7) (w 0x125420d4129826e 0x764269441b8866 0x45427d45e983ae 0xa8c11c45eb8a3a)))) (q (q (q (w 0x100620084368bdb 0x8c2215c3fd0855 0xd7c2ed443783b2 0x17be1af83c68bb7) (w 0x10f2221c57f0885 0x83c2ee43fd87fa 0x11ea21ec3e707ca 0x16bc0e143fd87fa)) (q (w 0x11f4239447b845a 0x4e409e815a88e7 0x11f607e815a8273 0x7ea215c42b08d9) (w 0x10040fc446d831e 0x17761ae83468aff 0xcb22d2c3190b49 0x18400445f1854a))) (q (q (w 0x17d60b0815c8be7 0x15c61f383e50ae1 0x17de27b81670971 0x17da2fcc14502d2) (w 0xf942f744a98952 0x112e22584788bdf 0x8e2235c48f08d5 0xb4c11c448f8636)) (q (w 0xe6408483728bef 0xbcc11c45fb872a 0xc0411c45fd85e2 0x180616782388bff) (w 0xf341e981b10779 0x181618c848e8c07 0x10ae1a4842b0389 0x181e0e8835d07a5)))))) (q (q (q (q (q (w 0xf341e8810b06e1 0x182e093815e8c13 0xa5a2d6c2a10b59 0xa94148460d80ca) (w 0x62c0c685de8c1f 0x177e15782388317 0xcc2308c04f0189 0xc24309c33504f6)) (q (w 0x148230ac233046e 0x169e2d38523064a 0x185e19982530661 0x186629383290a69) (w 0x186e2588329095d 0x1876276832909dd 0x187e29b83290a51 0xa42310c24f048d))) (q (q (w 0x42c1e8462384d2 0x16bc118410b879a 0x116424d45af8386 0x1896140838688b3) (w 0x8e2313c3630735 0x17fa181c30305fa 0xaac2ef45ff85f6 0xe5409f86248bbf)) (q (w 0x11f40af46258736 0x126e24d83e888fb 0x114a2c3c5870385 0x127c1f443ff87fe) (w 0x39c1b38354893f 0x18ae07e80f28c53 0x12861f484a108a5 0x114a24ac4950935)))) (q (q (q (w 0x1004251445388c2 0x10ba0ffc3e903fe 0x64175442f8882 0xa4c00a82908c5b) (w 0xbaa318c2a50c5f 0x92a316c62d0492 0x1822319c2910c5e 0xbd4196463585ea)) (q (w 0x73c00b80f28c6f 0x16062c083e88c73 0xf4a31dc35f068d 0x18f61b5835501fe) (w 0x39e1b580e706a9 0xd4c1aa801b048d 0x1906122835a8c7f 0x15e61a9857906b5))) (q (q (w 0x7f4219c4950865 0x190e1b183cc892b 0x18b2322c2630c65 0xbfc1e8464785ea) (w 0x1176230845c8c93 0x7ea22bc56d08ad 0x116418544338866 0xb4c19a430b87d2)) (q (w 0x8f414244598666 0x15b612182ea88c3 0x8c2325c3630729 0x404007464d83ae) (w 0x40602d85f2801f 0x10922f9c0590c15 0xfdc00044258436 0x61fa800087ef))))) (q (q (q (q (w 0x3321fac4090199 0x103406644098816 0x33620780cc8817 0x101a1f4c4a307d1) (w 0x124423144078882 0x103e2488412881b 0x2209c4910829 0x124c20440018926)) (q (w 0x102e244840a8813 0xd1a1fbc45f07ed 0x97c23044158b82 0x33c1b9839a8883) (w 0x17ec22fc387027e 0x118e0e4819e88c3 0xb0a244c20f0459 0x4404b42c38102))) (q (q (w 0x124e20184388923 0x9c2251c173071d 0x182e14a82910062 0xe541cd813f070d) (w 0x19461da86428c9f 0x20a329c4930461 0x2ec05f80790366 0xc8415683328367)) (q (w 0x8c42b783c68cab 0xd7406b83588adf 0x1405c43598476 0x19661b186248caf) (w 0x8b232dc2fb0ca1 0x92c14a465d8926 0x9c432fc0310006 0x198e04680088cc3)))) (q (q (q (w 0x23408046658122 0x4c0044101818a 0x19a615d82de8ccf 0xe42335c3630c7d) (w 0xcc21fec23107fa 0x1ec041466d85f6 0xd5203dc0c1017e 0xb1a041c35d01ae)) (q (w 0xd4a05fc2eb0102 0x9441aa466f8682 0x10e4118467186b6 0x19d62ef83328ce7) (w 0xcc233bc23d05b9 0x19ee33a867985e2 0x19f611a824d017d 0x90611a8241017d))) (q (q (w 0x19fe11983650c9d 0x45e2058417022d 0xd541a9801b01e1 0x105e17683d08817) (w 0x1a061a9824f0c7d 0xbfe18382ff0471 0x190c183c2d90c05 0x9ec2b4468386c6)) (q (w 0xdb4301456985a6 0xe041ca4685846a 0x8d412a86028d0f 0x1a2e0f283d08d13) (w 0xf4a346c1b50779 0xaec33b468f83ce 0x1a1e2ef86868cef 0x1a2a250c4a10ced))))))) (q (q (q (q (q (q (w 0x94c33f4677876e 0x1a4602b80c48d17 0x18ca349c24306a5 0x108a34ac291049e) (w 0x8e20bac1750812 0xd8c079440985a2 0x6940c9442386de 0x69613b85f68327)) (q (w 0xe522fbc26d0525 0xa7c2f6469784f2 0x191611986448bdb 0x31234cc1050735) (w 0x1a7614b869b806a 0x193a22fc27908bd 0x117c2fd46978d2e 0x182c128864e88bf))) (q (q (w 0xa8c11983d907ae 0x180613b86008bf7 0x15e22bac575078d 0x121234fc35304b2) (w 0xebc1d2448588a6 0x1a8e02b82928d43 0x1a961b581e7079d 0x176a353c2bb05b9)) (q (w 0x10a40fe45db8806 0x8fc18982908853 0xc4e127860a847f 0xe52354c2d90471) (w 0xd4a355c2390502 0xa742ff46ad86c6 0x180e1ec86028d5f 0xf3c16ac2d50779)))) (q (q (q (w 0x5c04080088d63 0xfd420981188103 0x104e0f1850c8233 0xfd2359c0330011) (w 0x8e235ac16302ca 0x56a35bc321063e 0x3d40af46b982f2 0xaec22646bb88fa)) (q (w 0x6c0af444d8d4e 0x123e169848e8d4f 0x4a60ae812902bd 0x1af617d86870bfd) (w 0xa5235fc0ab0189 0xb3416146c180ca 0x5a41af856e8587 0x2f40a080408adf))) (q (q (w 0xc1c1e640bd8176 0xc1e24083a08283 0xe8606781790ba5 0x57a240c39302b5) (w 0x75c23d46c381ae 0x11ee10783e707ca 0x8c22d7c1d70b5d 0x1fc00445b18b62)) (q (w 0x183413a82948d8b 0x57c019812884eb 0xf9c1f285ae8c1b 0x1b1e0eb85b08b5f) (w 0x3c234ec05b0d39 0xd4e1a9835b0206 0x15c220dc41b03f9 0x23c00445718196))))) (q (q (q (q (w 0x1b2e121835a8d93 0x16c2366c0b50189 0x5222d8c3e707ca 0x63c0e046cf8842) (w 0x19360b4864c8da3 0xd6a369c1d70389 0x25a00ac013002a 0x1b1236ac003000e)) (q (w 0xa52362c1cf0122 0x193e151864f04a2 0x16b236bc36306a9 0x1b661988335063e) (w 0x1b6e04280870011 0xcca36ec3250a91 0x5c00446df834a 0xcc435783328dc3))) (q (q (w 0x11ee0c7847a8dc7 0xfca372c27704e1 0x92a373c00304da 0x2a406246e984a2) (w 0x1bb619b83a28dd7 0xa22377c36d0729 0xa6c1c846f1847a 0x53e20e814e8de7)) (q (w 0xfa220ec3ef0ac1 0xb4333457f8afe 0x682333c15b02b2 0x199a0d0c20707b6) (w 0x9f41c346f582f2 0x2213ec3970736 0x1be602c86f780be 0x5640ae811d0ded)))) (q (q (q (w 0x19c412346f782f2 0x41407f81588df7 0x1bf611d835a81ff 0xe6a37fc0e902bd) (w 0x97c14247018bbe 0xccc13f80c08e07 0x24c2dc47058642 0xcc430983228e0f)) (q (w 0x81c03f81a08e13 0x1c3610d850e8e17 0x1c3e11982350645 0xbb419847118c2e) (w 0xd041aa4713862e 0xcc238ac3df07b6 0xac411c4717860a 0x5c0ae42ad855a))) (q (q (w 0xf5c19f40178022 0xd7c1c6433f86fa 0x8d42ef867e86fb 0xe5e1b183968cff) (w 0xc3238cc5df0659 0xb64384471b84be 0xc1c1a3471d8662 0x2fc0028248860f)) (q (w 0x4240ae40bf858e 0x85a124c0e506aa 0x182a10ac21501a6 0x85e319824b04ee) (w 0xb1e28e82ef0989 0x182e28682ef0985 0x1aa238fc25506e9 0xcd4309833104aa)))))) (q (q (q (q (q (w 0x95424083708e43 0x8d411b82b68903 0x22392c32d0e47 0xc52393c0b1016a) (w 0x18b2133c31b04ce 0x562128c2eb04a2 0x1fc0d14729805e 0x95c00e472b839e)) (q (w 0x95e394815c803b 0x1ca611983030b35 0xaec3348485074d 0x1ba42408294890b) (w 0x193e119864e8903 0x9c611982710ad5 0x173a2b5c36f04f9 0x17f419a45cf80b2))) (q (q (w 0x1cbe179848e8e5b 0x1a32161c2e50585 0xa8c37742e585b2 0x19a619286688547) (w 0x110208fc11f0d71 0x94c33e4441864e 0x128619384a08cfb 0x11ea326c21b0c99)) (q (w 0x33c2b5447b818e 0x1b1e10d86c68ad7 0x19322b7c21d0add 0xc94226464d87de) (w 0x9d60328274889b 0x12022b7c3ef0add 0xc32b448188fa 0xe1e11983868caf)))) (q (q (q (w 0x68e0d1800501e5 0x1cc6297823d0aa5 0x92a1b9c38706e5 0xe1e13a827184e2) (w 0xdd2399c0330ccd 0x159a1bac3550ce2 0xcb2338c55306be 0x8d411b82cf056e)) (q (w 0x1b1407480088e6b 0x1ce604880088e6f 0xd6a39dc1b5079d 0x96c00f46fb8df6) (w 0x1cf619085fc84b7 0xef239fc35f0de5 0xa6c29542d185a2 0x182c28147418976))) (q (q (w 0x182e0bf815a8a07 0x19a23a1c3df0681 0x94c1e9474585de 0x6541de474784aa) (w 0x1f410343bd833a 0xdcc13e47498336 0x1d2e0c781c286e7 0xcd211fc23f0471)) (q (w 0x374280474d85ea 0xd8c205474f8a4a 0x86410f84fe8817 0x1d4e023852a8ea3) (w 0x1b42215c0dd0855 0x107c14346d18432 0x1b3c1f4441f8296 0x143406e85508d9f))))) (q (q (q (q (w 0x93412982c08eab 0x10ce10c84328583 0xf4a3abc169045d 0xc141e887598e42) (w 0x8f412f854a8eb7 0x157a3aec289050e 0x194a3afc3ef07da 0x23439b465383b2)) (q (w 0x1d8e12b86c48ec3 0xc32305c0550c15 0x124c115430d8852 0x124e07686408853) (w 0x5240a5800b01c1 0x312070c3f5081e 0x5437d464180aa 0x1d960548610802b))) (q (q (w 0x100a040c26b0101 0xd8c1e7426b8432 0x1da618283d08ecf 0x4ee1cb813b04f9) (w 0xab23b5c2a70669 0x1db619a8331063e 0x9d23b7c6550606 0x57c35d80030036)) (q (w 0x1dc60b986f28037 0xcd23b9c65b0bbd 0x86424b4775855a 0xb2616483b28eef) (w 0x1c021d9c2190b1d 0x19b433a458f86da 0x30616b80c08cdb 0x11b2380c20f0eed)))) (q (q (q (w 0x63c219446d8432 0x1de614082388eef 0x1d2a3bdc3990baa 0x1d643b4474b8432) (w 0x86408a857e8eb3 0x1da62ff859a8aff 0x17fa3bec5ff0669 0x1dfe19983350642)) (q (w 0xce41d182c9074d 0xfd41fc840d090e 0x1e0615a83328593 0xeb23bdc2d30ef5) (w 0x4540fc42c38586 0x7e403b81928f07 0x1d8a03bc21903fa 0xcdc1d3419381d6))) (q (q (w 0xf1c16583b08ec7 0xacc1cd42cb8786 0xb1413342b386ca 0xe6e2ff833086cb) (w 0xec618f85df0efd 0x106e08a841b0b19 0x10da3c2c1e90eb5 0x57427e443782ce)) (q (w 0x50c09e83968f0f 0xe5e031815e8287 0xef2358c6b107a5 0x10e40f8478985b2) (w 0x75c252478b8806 0x5dc0ad478d8956 0x104c261478f8236 0x5a424b44138bd2)))))))) (q (q (q (q (q (q (q (w 0x113e06e844e8f23 0x6060c0818301a9 0x60e25e81d90955 0x1e4e117822d02ce) (w 0x15823cac36307a5 0x17ac2ac47978b0a 0xfb40b486528bd7 0x1e461f787908f33)) (q (w 0xf423cdc3bd07a1 0xf4a0f5c1eb076e 0x15a405d45dd8bba 0x63c15d83a68177) (w 0x28c05283f68f3b 0x14442c685268147 0x147c08a855a814b 0x90404085a28f3f))) (q (q (w 0x1a7c2bc871f0ada 0x2061ba82430d26 0x1bca120c36704f9 0x1caa121c16b0b02) (w 0x16ca0d1c6390346 0x13c366427d8152 0x2407786c486cf 0xdd6027869a81df)) (q (w 0x160625e80470a59 0x96a2d1c7530975 0x8640fd410d821a 0x7f610c81fc83f7) (w 0x16320fcc21903f1 0xca4378425b8432 0x1a6e19387028b1b 0x1612378c3ef0ee1)))) (q (q (q (w 0xfac1be458587de 0x106e10c841a86fb 0x1cd20f8c21d03e1 0x8641864703859a) (w 0x163e11a858e861b 0x113a21bc21d086d 0x87c3cc444f843e 0x7fe10c81fe8e3f)) (q (w 0x1d72215c21f0855 0x86c3294735864a 0x125610c84948ca7 0x1c6a2c2c21d0b09) (w 0x8643c1471b864e 0x94e12986888ea7 0x121221bc3ed086d 0xfb43294325864a))) (q (q (w 0x1bcc221858c890b 0xc9619b83248ca7 0xc22344c189040d 0x144a184c33508b2) (w 0x28427346f3858e 0x31401883148ebb 0xcc2018c009016a 0x19d2060c31f0182)) (q (w 0x14fa17ec33105fa 0xb843348771847a 0x1e6614c858c8f07 0xc4e19a83130611) (w 0x1604296829b0b19 0xc4a2c0c4bd0aa2 0xa6c32943138c2a 0x145c288835f008e))))) (q (q (q (q (w 0x144c28e851b095a 0x194e0cd80088a27 0x13323d0c2ef09a1 0x174a266c53305de) (w 0x174373437386e6 0xcd400e809c8a67 0xcfc0a98292803b 0x1b2c0818080813b)) (q (w 0x19fc11c40818d26 0x40e1ee83190636 0x3520a9c25f083d 0x1c9c062441f8236) (w 0x1b2e07182568d27 0xe22373c1690291 0x56c19f8293027e 0x1e8e093826d00ba))) (q (q (w 0x1e9605480890981 0x223d3c0b30011 0x8f429547a98eca 0x1e2e10e878a8f57) (w 0x1d8a021c29f0085 0x1eac2a747638576 0x1b2a3d5c66905c2 0x38c0ac46cb82fa)) (q (w 0xe0c1d0417d82fa 0xd401683f28707 0x98613085fe806b 0x4a21d0c7030589) (w 0x107a031c0e900c6 0x3a60ae815f020a 0x4a628f843d09cd 0xa4220fc5c90ea5)))) (q (q (q (w 0xbc417382918b5a 0xafc174829085cf 0xd7c0f183fc8523 0x18d2174c3e707ca) (w 0x2542ce443d876a 0x14b23a9c3d90e07 0x179a3d6c53b0652 0x244046800900b6)) (q (w 0x1ebe02d86628bcf 0x222f3c0950bcd 0x1b36048808d0d9a 0xf942a9873f0a5d) (w 0x106423c87ad0c3e 0x5ac289861904b6 0x1641f0861d07ba 0x184430d86cd008a))) (q (q (w 0x187c0468009016a 0x2542f3809107ca 0xcd412982b682d7 0x18441d082670bfe) (w 0x2440468009016a 0x2542f3816b0ea6 0x16c01a80c482d7 0xe8604a86650122)) (q (w 0x5ac1d080950b4d 0x117c12c869682d7 0x1182134c69504d2 0xccc18d862504b2) (w 0x2d41b244618b4e 0xc0411c8665000e 0xf641ee846105f6 0xcd40b583a10b4e)))))) (q (q (q (q (q (w 0xb34046803086cb 0xc62d383190122 0xd942ef83190662 0x2541d0816b0b4e) (w 0x1524193852e82d7 0xc6c11f816a864f 0x17da11fc3330632 0x8fc2ce436580b6)) (q (w 0xcd4310869e847f 0x5ac1ec83dd0682 0xe86048823f0b4e 0xe8418083690c05) (w 0xccc18d83190472 0xda611f85a702d6 0x169c1b481030665 0xbaa081c16b047e))) (q (q (w 0x254081423f8622 0x2405a83148207 0xc4046857b058a 0x2542d381030122) (w 0xf7433740318662 0xc6411c8255049a 0x5ac2d380310636 0x1a4a018c0950206)) (q (w 0x8e417d8579051e 0xa840b582a50122 0xf741a08031053a 0x8e20b5c3310206) (w 0xa840b583118632 0x16740818031053a 0xc638183d9012a 0x142c26182e90a0d)))) (q (q (q (w 0xcac11f41038062 0xc6418d8239049a 0x188c345826882d7 0x83c20d423f849e) (w 0x12ac27484ff008e 0x9a628084d70a12 0xc9a174c0c90949 0xda619a83330e5e)) (q (w 0xcca194c3290a5d 0xda42d383a18c0a 0x106e17784c686d3 0x118606380cb094d) (w 0xda419a81a505cd 0xba426042e78666 0x12e406584d085d3 0x18bc02d80088973))) (q (q (w 0xccc04281a50526 0xb9c19a83690612 0x11ec1f0851c85cf 0xbcc19a436989ca) (w 0x1b7429e847b85ce 0x13ec3aa85b08987 0x14f2263c0310a1a 0xf6426143298652)) (q (w 0x141e23d832889f7 0x164a289c5ef0aa5 0x141c26182e7047e 0x144c2b0423f88f6) (w 0x10ec06b848d06ae 0x12fc27e82310b56 0x15c1a084610952 0x15f431186c1008a))))) (q (q (q (q (w 0xf941768259049e 0x130c173823507ce 0xcd427d823f0a0e 0x158a11fc4c3063a) (w 0x104c11f850d06d2 0x130c18e84fb0062 0xb9c2c8833309aa 0xf440cf83ac847f)) (q (w 0x142a0cfc3b5057e 0xb9e28084ab0de2 0x15aa1abc3630d01 0xd8c1aa836981fa) (w 0xbd42ce43558816 0xe82205c23f066a 0x102c11f83350602 0xe8617b8330847f))) (q (q (w 0x12343688083078d 0xf9421c843b084e 0x194415f86468107 0x180414842bf85ea) (w 0x8fc19582a10ada 0x31404f81288523 0xeb41ed828f0312 0x1adc16782d905d6)) (q (w 0x8fc19582a10b5a 0x104c0658291067a 0x12fa094c0310132 0x4a6094823f054e) (w 0xa4616782d90759 0xc9a094c129064d 0xff21d6c23f0b7a 0x12fc1fec1730ce2)))) (q (q (q (w 0xf942098461075a 0xa9c14c803107ce 0x1adc04c823f064e 0xa9409483410102) (w 0x206193823f0542 0x206040808b09a9 0xa641f383e507f9 0xc404c8413047e)) (q (w 0x17f419840998196 0xc9c11f829d0253 0x18d2040c59d0102 0xbd416782d90ada) (w 0xa841d6c5ad0662 0xbd4193823f054a 0x48c35d40818102 0x1b74040853c87cf))) (q (q (w 0x19ea1fec3d90103 0x158411f82af0c0a 0x5ac11f440b8102 0x20c04c416b8102) (w 0xbc415684bf0ae2 0xe8419884d505da 0x5ac2b381d9047e 0x159428f80310a1e)) (q (w 0xf8420583fd0682 0x169411f40838102 0x181416082528133 0xbd40408331047e) (w 0x1684041c3290106 0x8fc13d80810632 0x8fc2de808282d7 0xa3c122869284a7))))))) (q (q (q (q (q (q (w 0x122c2f785530d3e 0x13540ed874b084e 0x143c2b2851f0606 0xd0419882ed0ace) (w 0x20401883d907c2 0x20c152829d02d6 0x1b8a0b5c253047e 0x5ac04080830132)) (q (w 0x20e19383dd0103 0x36c06c818b0a2d 0x11842d786c701ba 0xf7436e409987ca) (w 0x26408184c682d7 0x17e4095841308c2 0x1e8c19f84fd0712 0x31405c80330042))) (q (q (w 0x15b4175828f051a 0x16b435b808f059e 0xa9c15280810532 0xc436e853d0542) (w 0x135411f832b0106 0x8fc041829d0252 0xeb2018c6dd0a7a 0x1b7429e803105ea)) (q (w 0x8fc04182a1054a 0x2041ef808107ba 0x2040b5853d0116 0x20624285668063) (w 0x22041c08f0171 0x20c05380998126 0x40e2e4851e814f 0x6fc28741298452)))) (q (q (q (w 0x6240948439084e 0x57c06a80d70372 0xcc00386f508fa 0x162c0548215005a) (w 0x4a404082688253 0xc415a80a9013e 0x4ae0b384be8253 0x5ae0b0815b09fa)) (q (w 0x4a40dfc46105d1 0xcc05482b502d6 0x4a620981ef005a 0x4540b5c4850a11) (w 0xd440af84fd0bd6 0x7ec0fe81890522 0x10e4218851f0b92 0xf6c2c583d70462))) (q (q (w 0x15820fec0310ebe 0x5840ad84fd02d2 0x17241d9822a842b 0x131406384d8847f) (w 0x9142e48428848b 0x4a43af821503fa 0x18b4175858b0826 0x22c16782db012a)) (q (w 0xb438787090e3a 0xf5c05380a90066 0xc419a809f07b6 0x29e0188402805b) (w 0x15243cf804702a5 0xc42ad84bf0a5e 0x14bc38d85488253 0xeac17541538ab6))))) (q (q (q (q (w 0x7f612a824d079a 0xbac1a68095033d 0xafc21e83cd000e 0x8e438e8083059e) (w 0x9ec01681fd0d6e 0x262016c3db066a 0x1d742a44083811e 0x96c0b585668133)) (q (w 0x172411484390832 0x121428e416b8062 0x5ae018816b09fe 0x5ac23080c90981) (w 0x12fc209875102ce 0x22c02284fd057e 0x1c2420882b7012a 0x1c3c19a8613018a))) (q (q (w 0x20c30883db07ae 0x17e4094416b805a 0x2542ef84fd0ea2 0xc7c19a84110532) (w 0xb4041861102d6 0x143a016c3db07ae 0x1dec0b080950102 0xc4016832b05ea)) (q (w 0x8b422b871a8103 0xfbc2e481e30132 0x15842b384d50d6e 0xbdc17a8219062e) (w 0xb42ad854905e6 0x206040852f07ae 0x4a626580c709b9 0x135435b80c709cd)))) (q (q (q (w 0xb404082f305ee 0xb41ed851e805b 0x2062cd86b6805b 0x53a0b5c3b70c85) (w 0x1a3a0a7c03101ba 0x1fc231419f86de 0x7f6158833480ff 0xaca10ac03104d5)) (q (w 0x324259422982fe 0x9560b4822a84a7 0x159a134c031092d 0xc432e426b87da) (w 0xa3610e875684f7 0xcd2120c0cf0481 0xb4c316428f85ee 0xb64304429d859e))) (q (q (w 0xafe018849c8567 0xc2a167c0310909 0xa7405f42db8062 0xb7205fc02d0c5a) (w 0xc417042dd8062 0xb8e01882e285c3 0xc3a16fc03105bd 0xc414342e98062)) (q (w 0xa260188288850f 0xa2a142c0310509 0xc42c3428b8062 0xc2e01883e885d7) (w 0x15ca187c0310935 0xc424f431f8062 0x7fe01881fe864f 0x10ca194c0310e01)))))) (q (q (q (q (q (w 0xc4186433f8062 0xd36018857e861b 0x113a1a8c0310d9d 0xc424a43898062) (w 0xeae018871e8743 0x1dda1d6c0310f21 0xc42ed43b38062 0x90e018824287cb)) (q (w 0x15d21f4c0310f05 0xc43c543ed8062 0xc601887aa87fb 0x1982201c0110dfd) (w 0xa941cc863304f2 0xa04325863284f3 0x2fe30280be8817 0x11c20cc15b09f9))) (q (q (w 0x114c1704429808a 0x154c20a82dc8863 0x98434a42dd8e62 0xa2a130c2f5054a) (w 0x12fc04d844100d6 0x11440bf8407088e 0x10ac17084fd08aa 0xb0a035c25f03ae)) (q (w 0x11c25f409b832e 0xed43bc44078a5e 0x1b9220ac3cd072a 0x10ae10b86330006) (w 0xa2c1a480450d85 0x1e7c223857709fa 0x54c186845b021e 0x147c04c825f041e)))) (q (q (q (w 0x14bc11e855b09ce 0x19641ae85530856 0x1adc1eb83db082a 0x152433683170aca) (w 0xf5c312428b8a7a 0x19b42b2828b06da 0x26c035850e8517 0x3541eb833d0ab6)) (q (w 0x1354176854902f2 0x14f42a9852f047a 0x1724050830c80d7 0x156c28f879f04be) (w 0x13f427383d707b6 0x14bc27380c700d6 0x1a541ae836f0792 0xa04325877b072a))) (q (q (w 0x6942ff86b709aa 0x15941458301060a 0x1d342a4866d062e 0xa441ed807e80d7) (w 0x196c1e883d7067a 0x1ac19585df076a 0x352035c66d0aca 0x163c3778105027e)) (q (w 0xf341e983b7055e 0x1ac302830106da 0xcb2035c66d0aca 0x1cd429a407f8c0a) (w 0x6c40f6409b84be 0xf7c1b487148363 0x64c27e428b86c6 0xa3411681d102c2))))) (q (q (q (q (w 0x1d0c37d428d845e 0x64c39581370806 0x1dec19a413781d6 0xf441b684088327) (w 0x3e40a4429187a6 0x192c09f862681f3 0x52608a837e827f 0x1ae207cc0f901c1)) (q (w 0x29c21c430d80b2 0x1c399422b8456 0x1e043bd80808657 0x8741d64349856a) (w 0xdfe08a81fe86d3 0x10e14980430071 0x4fa1d6c0eb06b5 0xaec16d4409854a))) (q (q (w 0x105615d82e885b7 0x10ae1b186bd0c85 0x9ac2ff82ab0efd 0x9dc2054433883a) (w 0xbec18082f50cea 0x107413585ff0556 0x147c1ef855a84ef 0x113416e8099066e)) (q (w 0xaec2a9873106ba 0xa042a4864b072a 0xbb40358317091e 0xaac17a853d0602) (w 0x10cc20e826b0bfe 0x17fc155833304ee 0x1b1213bc41d04d6 0x99403083cb0846)))) (q (q (q (w 0x1b0430782950d2e 0x9dc2c942658556 0x9dc19a42dd883a 0x1ac1ce8140872b) (w 0xcc420e827704d6 0xb8a219c2770817 0xf742a4843b8576 0x8f42c68445085a)) (q (w 0x11421983630aa6 0x14bc29e826b00d6 0x10741ca829905ba 0x111421682e2887b) (w 0x79400b80f4889b 0x13f408f815d01aa 0xe4c226858d080e 0xa640a0810b07a2))) (q (q (w 0x177c16c843d056a 0xe743418553047a 0xaec16e852f04ee 0xe5415786050a92) (w 0x9ac20e806b0a7a 0x154a07ac2770662 0x107411d823d0d5a 0xb74297853d04d6)) (q (w 0xd1c1ae840a8217 0x11ac2ad8277066e 0xd040858289088a 0x9ac035839d01ea) (w 0x107415a84070a5e 0x47e1ca829905ba 0x35c36881cb0a1d 0x1141f0815d0a3e))))))))) (q (q (q (q (q (q (q (q (w 0x112434d82890a92 0xd1c238846f085e 0x13f4219835d0726 0xa6429781d1023e) (w 0x19ac2a983370216 0xe54157839d0682 0x1ac07a855b05ba 0x143a08fc26b083a)) (q (w 0x63c08e80b10e6e 0x147c27e80d5062a 0xf84203842904ba 0x152414482850746) (w 0x11a415d84490bc2 0xee41a3830708de 0xdbc1c983af05b2 0xf4c14883d106ba))) (q (q (w 0x19ac2a98337023e 0x14bc29e82770216 0xabc155829905ba 0xe5415a84bf0bbe) (w 0x1074035839d0682 0x2c607a855b04d6 0x177c33d86830539 0xe740588685054a)) (q (w 0x1074135827700d6 0x1912035c277066a 0xa8c2f682390c96 0x3d60ac84fc8163) (w 0xf32085c2ad0665 0x29c339411f84a2 0x8520aec06b0283 0x1ac13d421580d6)))) (q (q (q (w 0x8b6035822c84a3 0x9ae1c880a708f1 0xc7a13bc06b061d 0x1ac175427b80d6) (w 0xa7622982e2850b 0x502151c45304f5 0x26c14342af82d2 0xb6603582688137)) (q (w 0x6ca16ec447064d 0x1adc17e42eb8e46 0x1b405d43078e52 0x2ee0d7873a80db) (w 0x6c61e681b107a5 0xe22187c473064d 0xfbc157431580d6 0x29e03580a6855f))) (q (q (w 0x1e521c4c0ed072d 0xc2a16ac76705aa 0x84406a439380d6 0x97c17442118426) (w 0x141428085090576 0xe5616e844085d3 0xe5e050820f0741 0xee6035817304d1)) (q (w 0xf36064820f05b1 0x8f4203c431063d 0x107603582be8817 0xa4c14a824f0349) (w 0x18dc17a80be834b 0xa561808334849f 0x56407f813d01a9 0x173c00440ff835e))))) (q (q (q (q (w 0x414214c08d0122 0x1440c3410581aa 0x344091825702be 0x1460e581050cca) (w 0x3a407f80c3040d 0x46c06981c90396 0x16e4103405180a2 0x164201815f039a)) (q (w 0x30e20187490012 0x4f40c386110cc9 0x8140e780e30852 0x14602880c30402) (w 0x144061c1230cc9 0x11ac17685dc80a3 0x8f419b82bf0816 0x3fe187837a81d3))) (q (q (w 0x1a8a082c1d90a39 0x1ac07f413d854e 0x806035834c81ff 0x1d2a0ffc18f03fd) (w 0x1ac1a8420587fe 0x2c61c080b084af 0x1e6a187c5690ef5 0x1ac41b8823504b2)) (q (w 0x35212cc195033a 0x6540be815902f2 0x1e2439283bc82fb 0x96409b82f507a2) (w 0x5f40ca819d01aa 0x4de0e681230392 0x149c29287630a41 0x102a12cc5230a56)))) (q (q (q (w 0xb341e8434d80d6 0x194a162c2d1058a 0x19541cd42cd8122 0x8f421d42d18d6e) (w 0x5f6091817c86e3 0xdee2a286ed0a81 0x13d4279832509e1 0xb7a1cdc4f909de)) (q (w 0x96429e840b0b8e 0x87415f842d0906 0x8e413382650736 0x62417d82ed00d6) (w 0xdb40cd82c50166 0xc37481cd02fa 0x1ac416683df012a 0x6740e4819505aa))) (q (q (w 0x9962e383a48337 0xe415483e104dd 0x604027803b00e6 0xc044810d0166) (w 0xe60ca80d50242 0x163417182bb0b45 0x153a01dc23d06f6 0x14d201dc03b04ca)) (q (w 0xec2df85390dda 0x10b4241844904b2 0x8741f082bf063e 0xcb42f884fd0532) (w 0x1e241de82370072 0xf7c0cd83d1075e 0x1ac416a836f00d6 0xe2c0ca819d0312)))))) (q (q (q (q (q (w 0x2540e681c902fa 0x16d41664039859a 0x16e02d85cc8077 0x1ce035821d063d) (w 0x486091805902bd 0x19a40bec44b0de1 0x153c29f8525096a 0xd1c19b84b68303)) (q (w 0x11442eb85770de2 0x149a0cdc3e9047a 0x66e0cd8523064a 0x151425d817d0061) (w 0x5f60c0819b0a56 0x1a820cdc3e90a45 0xbb423c83d108fe 0x12d42e381810de2))) (q (q (w 0x6062a6854f0a4a 0x48c0ab8109026d 0xb340598611039a 0x1ac41e487208213) (w 0x4de0ce81950392 0x4dc1e882ed02f9 0x18440ca86b106ba 0x72401d82cd0166)) (q (w 0x3a209bc189033a 0x155427b8529043a 0x604035813700a2 0x18440ca86b106ba) (w 0xe401d82cd0166 0x1460c4819d0392 0x1d0437884430881 0x14ac2a2855d0976)))) (q (q (q (w 0x18440c080510aae 0xec358835d0166 0x6540e482cd0072 0xc37d8189033a) (w 0xb3404a803b0682 0x13ba028c19d039a 0xa1c02280470212 0x1bc414d84790b76)) (q (w 0x148429884b104be 0xd7402885350a6e 0x67401d86110d62 0x25401c81c9032a) (w 0xf841ef82cd0166 0xee3b9813e8073 0x1d9a028c29b0511 0x19da074c1e5076e))) (q (q (w 0x4260cb83b70586 0x4de2e880170011 0x19920bec07d0b29 0x13a410c84eb0166) (w 0x86c27484ed0202 0x4e40c34101843a 0x49c2e24181840e 0x19404a86650a66)) (q (w 0x11f40e68180830f 0x4dc059812300b6 0x147a09bc00700ca 0x1a5c02141818432) (w 0x5e42e28481054a 0x2cc2e78123026e 0x19940c381810d7e 0x1943868091012a))))) (q (q (q (q (w 0xc01a40438202 0xcc2e28034826f 0x24404a86650c22 0x1c34080804300ca) (w 0x1ac11540358a5e 0x8e42ea87188087 0x65601c81ce8203 0xa520cbc2370d0d)) (q (w 0x1e94332419d8542 0x47608e830c8393 0x12220e7c21f0b05 0x87437341e58432) (w 0x99632f86328457 0xf32052c0350149 0x1941c342678432 0xa361f7828c84df))) (q (q (w 0x1e5a14ac21d0f25 0x86411f42a1843a 0x5260988148847f 0xf92117c06b045d) (w 0x87c0a742a987d6 0x87e2db84fc829f 0x14c215fc2b5097d 0x26e04d82890ee2)) (q (w 0xa2626281e30a39 0x90607880fd0481 0x157a082c10509fd 0x1daa161c50b03b2) (w 0x1c44153813d0dbe 0x7fe03581fe858b 0x1af40ce86a90659 0xd8c15281970856)))) (q (q (q (w 0xb4c2b486aa832f 0xace16982b2859b 0x45a169c4a904d1 0x7ec0fc8027025a) (w 0x80e101815a825b 0xac63bf82b105a1 0x19a2168c0ed02bd 0x98403f42d58546)) (q (w 0xd8c166868280ff 0xbd42c980be861b 0xb6e03582da863f 0xa1a192c06b064d) (w 0xcdc31d432784be 0x83c26d437b847a 0xe6e0b38266870f 0x132a1d2c1150741))) (q (q (w 0xa6c25143b783ae 0xf260f184c0877b 0x2c21e6c39d0d09 0x19400d40b1846e) (w 0xf9608a81ce8037 0x1aca1f5c6b70665 0x19043058087010a 0xb7603582dc87df)) (q (w 0xa9e15382a50bf1 0x99a1ffc4a90281 0x442f2440382e6 0x18e00180628817) (w 0xf9e001805d07cd 0xdbe1b7869907a5 0xeb404a80190df5 0xd0401a828301d6))))))) (q (q (q (q (q (q (w 0x56406b81c6875b 0xc2c217850d02c2 0x12f2185c51d0432 0x10a62f5809f0c82) (w 0x9a4065808509a5 0x31402f80590012 0x9a60b082198432 0xc2c00980590cc5)) (q (w 0x9a410c815902b6 0x17ac087806b0852 0x14740fa81f7013e 0x37e00680de8027) (w 0xbf20acc7a70189 0x18120adc7290c0a 0x7d6336831b0ed2 0x5060b281df0281))) (q (q (w 0xcca0b2c06b07f9 0x77e0b081938326 0x10420fbc27308e9 0x76c0e242198152) (w 0xbf617782e084d3 0xa4a0d2c1a50669 0x1ac1d04293854a 0x4ee1b1813a8617)) (q (w 0x30216ec2dd0d35 0xc3c04040418082 0xc6e03583ec861f 0x15921f6c5f904b5) (w 0xf642b243d787ae 0xf6e1ed856487b3 0x1292160c2c10c09 0xb0401643fd82e6)))) (q (q (q (w 0xe8411283508583 0x132c177854686a3 0xb8e17082e30576 0x14f2177c4830591) (w 0xe8617682f50cd2 0x352214c0b50821 0x95209fc13f02d6 0x1ac135416b80d6)) (q (w 0x63c0e9812c84ab 0xe741dd412d81f6 0xd061ce834084d7 0x8c21d4c3a90ac9) (w 0x1ac1e2423180d6 0xf1603583c68777 0xe3a1e1c06b0785 0x1ac1c6438f80d6))) (q (q (w 0xf1e1ce83e2871b 0xe421dac3b50ac9 0x1ac2cc439180d6 0x10ae1ce868287c7) (w 0x1282218c39d0cf9 0x17ec2b2443380d6 0x10f61ce868c8877 0xca2172c39d05c9)) (q (w 0x1ac19f432980d6 0xb2e03582ca867f 0xeca0f8c06b03e1 0xe740d143b380d6) (w 0x90e03582428347 0x1592018c39d0061 0x1ac0a7402d805a 0x8fe035823e829f))))) (q (q (q (q (w 0xa520f2c06b03c9 0x1ac1ca429580d6 0x101e0358406872b 0x1ac2074c0e90ac9) (w 0xe7412c4441873a 0xee01d856484b3 0x1592150c06b0541 0x1ac16941098212)) (q (w 0xe5e035839685a7 0xdfa1dec06b0779 0x1ac0a0437f80d6 0xc361ce830c8283) (w 0xeb21d2c06b0749 0x1ac1ff439d873a 0xffe3b98564875b 0xd42160c2c10ac9))) (q (q (w 0x4fc2b2406b80d6 0x7ae0f58564827f 0x9421a8c5890a35 0x1c1c208444383ae) (w 0x5dc06a44458106 0x49c35d417782f6 0x19e20bdc00300b2 0x1c40c782ad0582)) (q (w 0x11f40b0801f047e 0xcac38882c5013e 0xd9c320802b0066 0x11840eb800900aa) (w 0x23c222824509aa 0x2211fc0930116 0x23c049823f0432 0xb06209815c847f)))) (q (q (q (w 0x4ee36b81510275 0x3a6074833d0211 0x6ca084c18f06fd 0x2f20a8c23904fe) (w 0xbc416b86d500da 0xccc0628151046e 0x1b6056831d0c2e 0x220f5c30503d5)) (q (w 0xd8c173433d810a 0x4c0fc42e786ba 0x112e02283148027 0x63c142c21b0509) (w 0x13940508546889b 0x43c36181c08143 0xfec23681ff0446 0x63c13b8435083a))) (q (q (w 0x9de092834083ff 0x1406a80ed0ded 0x10d610682c8800b 0x592168c05f05a1) (w 0xb44004444f83c6 0x7641164125824a 0x8ec15182e288a3 0x5f400442a384ea)) (q (w 0x11561a0849300b6 0x3940d882ed080d 0xa7614e827a8363 0xa0c01a80850361) (w 0x10420d8c34f0476 0xd3e004823b8166 0xd0424985670362 0xf842ec41b188aa)))))) (q (q (q (q (q (w 0xf7c03281b10d3a 0x3ac02d86648363 0xd41f082a280b7 0xf7c1df80850506) (w 0x16c29e81b1000e 0xe2413b849280b7 0xd0202dc05b069e 0x17c02d86fb07be)) (q (w 0x81c0cc80088363 0x55402c805f0b72 0x71416a83b682ab 0xb9c1768009010a) (w 0xfec2eb80bb07a2 0x14f406b841d064a 0x6bc0da83e10e1a 0x12fc06484508177))) (q (q (w 0xe4c21f850f09ce 0x84405d85670e1a 0x3ac06a81550412 0x16402a81b101ca) (w 0x104a02fc05b00be 0x21c0ac40bb867a 0x10c20980e5810a 0x1c34104820302c2)) (q (w 0x3b42dc80c482ab 0xf0c0e2850c82b3 0xd7420e848d07f6 0xebc13582350c7e) (w 0x66403c81ef0372 0x1c3405d8009010a 0x3b406b83df0682 0x1bf417140798476)))) (q (q (q (w 0x14f420e842d07c2 0xf7c1a0870d01ca 0x92406a407980f2 0x5541ef834100f2) (w 0xd6a03cc05f00b6 0xd0402d86fb0032 0x143c36984d480b7 0x19ac1ab83cc8177)) (q (w 0xf7c0ac805a81cb 0x146a02dc4fd00be 0x12a4117405f855e 0x174c1c0837281db) (w 0x19d20aac5d3070a 0x56611b82330d6e 0x79208cc12f0231 0x32c0f8412f818e))) (q (q (w 0x12c02483f08333 0x12e04887268093 0x4920d7c21d09f9 0x234075839d0be6) (w 0x6041ed8181035e 0x6c622284fc824b 0x6e61a585c106e1 0x6e20f2c761035d)) (q (w 0x14f43988553066e 0xb8a0dcc0350506 0x11bc22982e1082e 0x14c419b823d0696) (w 0x3540da81b90a7e 0xf6c103855b0272 0x794091805907c2 0x4940c0803507be))))) (q (q (q (q (w 0x38c06b8089012a 0x1cda01ac1cd035e 0x6bc04680350166 0x4840f240358302) (w 0xd60d78181006a 0x30e0d780c30301 0x57c046821d0b2d 0x72c06181af0122)) (q (w 0xd610d850f006a 0xd41c940c384f6 0x29e01a80a68243 0x49601a835104a1) (w 0x15520afc0350885 0xb6a0c0c529064e 0x75c0cc41af806a 0x4be0eb812e8333))) (q (q (w 0x52a0a6c0350299 0xd4118414b806a 0x6e601a822e836b 0x7120e1c0350385) (w 0xd411641c5806a 0x70601a81c08397 0x10720e3c035038d 0xd419241cd806a)) (q (w 0x7be01a843283cb 0x95a0f8c03505b1 0xd41544203806a 0x38601a80e08437) (w 0xc6a10ec0350485 0xd407c422d806a 0x8be01a828c81f3 0xd320aec03502b9)))) (q (q (q (w 0xd407f4231806a 0x8ce01a839481ff 0xee211ac03505a5 0xd4128423b806a) (w 0x50601a81408487 0xeb2124c035055d 0xd412a4251806a 0x1ae01a806a84ab)) (q (w 0x5aa12bc03505b9 0xd4160416b806a 0x9de01a845084d7 0xb5213dc0350539) (w 0xd40ff428d806a 0x3b601a80ec83ff 0x2ea021c0350085 0xd402f40bb806a))) (q (q (w 0xd601a826880bf 0x13f2134c0a70871 0xec4336429d8bea 0x3de12080f68547) (w 0x16ca03cc44500f1 0xf2427240b5816a 0xaa60b081f08483 0x7c40e581730305)) (q (w 0x52a0c1c121087e 0x90a0a5c167008e 0x74412142af8412 0xeec1cf81c28583) (w 0x114c06141c383b2 0x6960d2833285a7 0xb5605980a90205 0xb6600480430822)))))))) (q (q (q (q (q (q (q (w 0x22426a80c703e1 0x58416a80a909ce 0x7ac2b342db8656 0xfec0ec81bd0176) (w 0x5dc0e682d9067e 0xb541d98267097e 0x147c04f80070006 0x143c05484e70166)) (q (w 0x2ee195816105b6 0x5de26a81e30acd 0x9e0fc802703f5 0x10043a5822303f1) (w 0x63c0e6812107f6 0xbc439e81b2837b 0x86e0ed821a83d7 0xc2c08881130315))) (q (q (w 0x44e090840103f6 0x44a0fdc0d7038d 0x952089c22303aa 0x1b419842678ce2) (w 0xab4230406d863a 0x135419883350632 0x1cbc08581be85ab 0x25403682d505e2)) (q (w 0x41c00f406d8116 0x1ada00fc07100ea 0x1b64198802d0862 0x22c0df402d8bfa) (w 0x7aa16ac02d020f 0x2417b80a9007e 0x24c190808f065e 0xbaa01fc1070e5a)))) (q (q (q (w 0xb520f5c08b0cf6 0x1bac01481eb0642 0xfc04180a904fa 0x143a01fc06d020e) (w 0x10a036c095047e 0x31c0eb84e302d2 0x40c26a82b50a1e 0x1b427e80950eca)) (q (w 0x1b6045803f0106 0xbcc2fe803d003d 0x13c049828f066a 0xf601f808300da) (w 0x113201fc613056d 0x13f2036c3b30446 0x5fc27e410782ae 0xa14104868882af))) (q (q (w 0xf404a850f0086 0x135404a850f03ae 0x3142fc802f0116 0x111427e80b30c22) (w 0x1cb20bfc083007a 0x6fc0ac83e1005a 0x20c05986110116 0x13f2016c03d02fe)) (q (w 0x46c27e403d82f2 0x5e633485468237 0xb7a07cc20d01f1 0x12341fd842d0386) (w 0x70e06b81c482ff 0x4b20cdc28d0335 0x5fc0bc412d8442 0x10d40dc4179885a))))) (q (q (q (q (w 0x6e6081824282ff 0x143a0f5c30709a9 0x7642b3423f859e 0x12fc176876c851f) (w 0x5be1b0816f045a 0xdf41c8813503ed 0xd7c0ee81e10442 0xfe424382ca826b)) (q (w 0x13440f1812483bb 0x18e03184fc824b 0xa94327845f0525 0x15441b8854683ef) (w 0x4fe1b7813e8527 0x8ba0dac1710369 0x7540da422f84d2 0x9a617c83cc836b))) (q (q (w 0x14b2165c3b50c91 0x185c15b42d58836 0x1a9c35d42d98666 0x76c1e24297852e) (w 0x14541b8851083b7 0xb4e16982db8a2e 0x146c262821b0a39 0x4202421b8a2e)) (q (w 0x1b843064001809a 0x1362ca806502fa 0x6e2ca801b0066 0x5f60be817b0011) (w 0x76e26281db0a39 0xb760be86570b29 0x95a10dc6f30435 0x14bc39885490536)))) (q (q (q (w 0x20212bc561097e 0x1df2040c67b0e7a 0x13f216fc2a50162 0x51407840e381c6) (w 0x49e09384fc81e3 0x612033c14500cd 0x48c27e4185828a 0x3ae07584fc8247)) (q (w 0x13f202cc05909f9 0x17427e405580aa 0x19603284fc80bb 0x1262079c14501e5) (w 0x4e427e42e7828a 0x9d613a84fc8273 0x13f2175c14506a5 0x1be427e42f18cce))) (q (q (w 0xbde39b84fc85e7 0x13f217cc1450845 0x1b0427e4017802e 0xc662e784fc8617) (w 0x13f218dc5c509f9 0x51431c426f84de 0xc963c784fc8643 0x13f20d1c1450345)) (q (w 0x104427e409d813a 0xcbe36584fc8657 0x18aa19fc38309f9 0x5141aa434b828a) (w 0x8a611484fc869b 0x13f21a7c64109f9 0x165427e411d823a 0x61e0c384fc86a7)))))) (q (q (q (q (q (w 0x3da11ac1450469 0x51412840f7828a 0xd561f784fc84a3 0x13f21abc3e709f9) (w 0x7fc27e42198432 0x3b60a280ec83ff 0x13f209dc13b09f9 0x1427e414582f6)) (q (w 0x5ee16884fc800b 0x13f203cc07909f9 0x2ec27e42d18c1a 0xd6e2e184fc8177) (w 0x13f2026c04d09f9 0xa5c27e417d82fa 0x6e00d84fc852f 0x13f21afc42909f9))) (q (q (w 0xb429e42dd85ba 0xdb61b6823886c3 0x6e00d80b50099 0xdbe01684910189) (w 0x76c17e83590069 0x76e28e84c5058e 0x11c06b82d10189 0x13541938035008a)) (q (w 0x159c2a484bf0a5e 0x57406b829c858f 0xa76090842f0da2 0x5c40b6820b03b9) (w 0x29c16782430916 0x8240f8416d83b2 0x48421781c482e3 0x145c193c0dd03bb)))) (q (q (q (w 0x3740e2435983b2 0xdf60ec832686e7 0x12b41a780170b3d 0x5b402a829c802f) (w 0x40c00b8671097e 0xb3c121816102e6 0x45a1c1c56103b2 0x1a402041178262)) (q (w 0x5c020c30f0202 0x1040ba406982b2 0x1a4105855302de 0x824081813302b2) (w 0x764167824302c2 0x5141c1838b067e 0x1a61d580418376 0x12fa080c3490959))) (q (q (w 0x4c60b081030692 0x7640b282cf0486 0x10602080690ac2 0x1a615280650349) (w 0x21c04f806d0435 0xb40dd817d06a6 0x1d2c16941338082 0x4cc0acc121085e)) (q (w 0x764020836107ba 0x5641eb413387ae 0x764034836107ba 0x154c1be80410266) (w 0x70c3c340418ace 0x484217815d02c2 0x56606e81c68267 0xc540e780230231))))) (q (q (q (q (w 0x36416440238a2e 0x63c10686d10416 0x4660b583730a2e 0x4cc0b980550959) (w 0x10bc3a5413382ba 0x7e408b838e82df 0x7540e9812d004e 0xa641bb816f0446)) (q (w 0x8a08bc18f0802 0x5a41b481b503a6 0x29c21c851b00be 0xb22011c1210842) (w 0x74c0fc811102b2 0x63c08c822303aa 0x48421781c680bf 0x5cc02a84be8233))) (q (q (w 0x4620b7c15d053a 0x4660c7855301ba 0x1941a9809f03fd 0x10e402f856082eb) (w 0x484200842f014e 0x131202fc1cd0906 0x5f60e881d70eb6 0x10428d81338266)) (q (w 0x75c3ad84d4834b 0x5bc0ffc1d1039f 0x5be02081a50ac2 0xd6c16e85ff0db1) (w 0xf7416941a587ba 0xd8402081bb034a 0x45c2b041a582de 0x1b6c0df41178efe)))) (q (q (q (w 0x40c1d9809f069e 0x29c0908479022e 0x6ec0b78145034a 0x1abc3bf41178082) (w 0x46401141458db2 0x147a011c11706ee 0xddc08b802300be 0x8e1eb8041077e)) (q (w 0xc14064876b0959 0xa5a02fc24509b2 0x176136805d024e 0xa7c131809d0731) (w 0xdb41e9409d8702 0x92a08bc2ff0596 0xc2c387840b0106 0x6ec02e83dd028a))) (q (q (w 0x2742ff85f1054a 0xb7a02ec0230082 0x46428f4083805a 0x19b202ec3d700ba) (w 0x27617a8269017e 0xb6a05fc10302bd 0x8c04e853d03ea 0x104061845300ba)) (q (w 0x27605f84d480bb 0xa8c08180990765 0x8c020805d03ea 0x1060b284be8047) (w 0x572011c02307ad 0x5c081405d82e6 0xb3c121816102e6 0x6ec28e81050a36))))))) (q (q (q (q (q (q (w 0x24c10c86c8802f 0x74c096817e8133 0x120c22681d903aa 0x4840e684390802) (w 0x1d1208cc18f042a 0x46400b412d840a 0x466011834306ee 0x5be0c781d90509)) (q (w 0x71c13d800d0145 0x1e7419c846500da 0xf740b785470576 0x10bc1b0834306ee) (w 0x63c0e684830242 0x3628f81190046 0xd3c36a807d0171 0x1b6a05cc02d037e))) (q (q (w 0x109c3a541198432 0x15220b7c2770872 0x159c096c1eb025a 0x20420983dd0a7a) (w 0x5ba0bfc1bb060e 0x147c0bf810303b2 0x4b20b7c567001a 0xf742b381bb0826)) (q (w 0x32425f412d860e 0x94c26e417f89ce 0x1e041148310834b 0xb40df80b90c2a) (w 0x2e41aa817e8173 0x5bc1b0851f025a 0x3600680230376 0x3428e83ab0a35)))) (q (q (q (w 0x74c10682ee8173 0x9241b481cd03aa 0xeac2b0412d8abe 0x2e40c7812d001a) (w 0x34011834306ee 0x764226851e8173 0xfdc15e83a6825b 0x71c20680db0672)) (q (w 0x9c08880cd07ea 0x10bc200848303f2 0x73411181d503a6 0x14740c7844d0242) (w 0xddc05c8361025a 0x8e00680230686 0x90c0b081010205 0x147408282cf02ca))) (q (q (w 0x9e011800d0376 0xb3c13b84370261 0x9c10a84390ace 0x71a013c023001a) (w 0xc1c05040b981b6 0x17a40ec811302b6 0x48421780b9089a 0x63c0138023001a)) (q (w 0x18f2006c3d70a3e 0xe32011c36b0d02 0x514081402782d2 0x17a050c51b06d2) (w 0x7fc226405f828a 0x1b2006c00d0a3e 0x341eb406d813e 0x340dd801a801b))))) (q (q (q (q (w 0x1b603680c48173 0x406267812f09c1 0xcf2088c28f0899 0x1132089c08706be) (w 0x147c08984d503ae 0x47e17a811e8227 0x10e413b80130765 0x340908401014e)) (q (w 0xd741ea4013831e 0x11341a381d1076e 0x14f412c8763047a 0xe8c15c83af023e) (w 0x120c2358337074e 0x4442a9818f039a 0x3408980b90ab6 0x88436840b98a3e))) (q (q (w 0x63c10080dd07ca 0x44e08a81bc8223 0x152a088c1110aa5 0x147c0c7811102b2) (w 0x484210842f0172 0x4cc00b40b9801a 0x46427240178a36 0x76400985e9041e)) (q (w 0x11340ff8013889a 0x7ec00a4017802e 0x147c0c7817500da 0x341a08121085e) (w 0x5e00b802d0172 0xa3c26a831d0e2d 0x33406d80a30a92 0x6d42c2864d0456)))) (q (q (q (w 0x107c105820d0ac2 0x156c08a81090402 0x29c21c851f031e 0x5c09084010842) (w 0xc1419a406d801a 0x156a051c77f048a 0x147c0368113001a 0x70c1684017802e)) (q (w 0xa1a036c34f00aa 0xef4023829b06f2 0x19c40b640cd8296 0x147c2b080170ace) (w 0x1584147824881b7 0xbf420780de8213 0x135429e83f5006a 0x4642b38099036a))) (q (q (w 0x82c10681030ac2 0x90c21c842f08a6 0xd0c05381210186 0xd628f828f01b6) (w 0x1d6204cc2190099 0x464081824303a2 0x17425f40db860a 0x158426a82b103ae)) (q (w 0xd406d84d5017e 0xfa02ec109006b 0x5143bf83050e8e 0x40c26a81d10ede) (w 0x10e41b4864d0492 0xd601a805d014e 0x74401fc2cb0ee9 0xd42b0405d860a)))))) (q (q (q (q (q (w 0x156c06684be806b 0x12dc06484e0817f 0x12d411984ae81bf 0x136c11984de8213) (w 0x3261b081090192 0x34090842f00d9 0x42608c817e80db 0x44601a828f00da)) (q (w 0x44e25f80cb09a9 0xd4147811100da 0x1354182803e8223 0x1b40e881d7007f) (w 0x44a036c111002e 0xd403681098212 0x940c5828480db 0xfe4233833b01fe))) (q (q (w 0x96c115800b01b2 0x82c106879f07ca 0x5c0b4816b0ab6 0x108405384390a3e) (w 0x96036800d0242 0x44a036c28f0ac2 0x7440eb803f0eb6 0x1b401a8017004a)) (q (w 0xa8c06f40178ac2 0xd614c8232804b 0x64c28885150a7a 0x58404c83d90102) (w 0x146413b82cf0206 0x72a01fc017001a 0x1474151810302fa 0x10e405c8017007e)))) (q (q (q (w 0x45a01fc517014e 0x131408283050c26 0x3740ee81d103ae 0x5c0dd8517007e) (w 0x2e41ec403f8172 0xa6415a82c680db 0x40c0c9811907b2 0x159c11f827702c2)) (q (w 0x29c21c80b90376 0x30c2248121085e 0x5c00680690ab6 0xa8c06d809c81b3) (w 0x14ba04ec01701b2 0x6340fb86b50092 0x9dc21280450416 0x159c1f280dd029e))) (q (q (w 0x5c2ad81150aa6 0x10bc21080a70872 0x27401f800d0242 0x15241cb84e68093) (w 0x5c3cf806d0546 0x12404e803f001a 0x12611381dc807f 0x1b62a983e501ba)) (q (w 0x27615a81570325 0x3240d240d98212 0x5c06c803e8193 0x28c01a851481b7) (w 0xd8428c85170a22 0x36c1ac851c806b 0x3fe1be85588147 0x37407f804907c9))))) (q (q (q (q (w 0x28c09084210aa6 0x12606d803f001a 0xc9a01ac05f0069 0x152c012810100ba) (w 0x7d401a806d0546 0x29c21c80b9002e 0x12400681210842 0x14f2012c03f01b6)) (q (w 0x40c08c808103b6 0x10e4012851d04ee 0x48421780a70916 0xfe00b80c308a6) (w 0xc1c1f58299058d 0x1a404e82770206 0x1124090842f0ace 0x29c21c855b0186))) (q (q (w 0x5c1ec800d0cfe 0x4e012803f0026 0x40c25f82b507d5 0x19fc2b38277086e) (w 0x29c21c80250026 0x364009c00d002e 0xafc0c9403f802e 0x44a024c16102ce)) (q (w 0x40c18383eb056a 0x3433f80490086 0x9401f81d90026 0x1352009c567002e) (w 0xc341ff403f83ae 0x4c33f866d0cb2 0x3600b8025001a 0x4e25b80cb099d)))) (q (q (q (w 0xcaa00bc0b50cc9 0x96016804d026e 0x143a021c2d106a5 0x1360c38049801a) (w 0x9c42ec401b8036 0xdc154821e80bb 0x40c04a83f304de 0x18c0328099002e)) (q (w 0x134012804d0036 0x9603280428037 0x1240268017078d 0xf5c0758024802f) (w 0x5c006850f0036 0x9240f184d4802f 0x962cf80c48037 0xfb201bc0910091))) (q (q (w 0xa22021c04500ae 0x13628d82490112 0x5c044801b0ac1 0x4f200dc5670092) (w 0x4c004806386ea 0x1992009c089011a 0x22401281bf00c6 0x1243d780490036)) (q (w 0x198a00dc0490122 0x6c012c2a506ca 0x7dc00d40638092 0xdc02480630f5e) (w 0x95413981488037 0xce41d183c1004e 0xfe40f9846708ee 0x11e4210848301c2)))))))))) (q (q (q (q (q (w 0x734105820d03c2 0xda412480a70242 0x82c07c402782d2 0x4841b482490842) (w 0x504269406382d2 0xca415281de80d3 0x147c013856080db 0xddc1a18017001a)) (q (w 0x12404880250036 0x454031402587ae 0x3402685610ab6 0x6c0128343002e) (w 0x77c0f8404d8092 0xa9433f83eb0206 0x159c00d8025009a 0x23413e80088037))) (q (q (w 0x22426a40258122 0x20627380c7009b 0x3400d850f004a 0x961a0834c8037) (w 0xa9413083cd00fd 0x18a41d486a480ff 0x28400d409981aa 0xb1407640a1802e)) (q (w 0x2405a81450206 0x5c10a8439011a 0x28400d80490122 0x3cc16086c48143) (w 0x40c05885ff033e 0xa9400b8365012a 0x6c02480910546 0x6c03f83c70142)))) (q (q (q (w 0x1b426b407f8142 0x6c151800d09fe 0xf2c362406d8142 0x9e434b85f10696) (w 0x2543198265042e 0x2441eb83d90876 0x284152807f00da 0x1e02036c01b002e)) (q (w 0x9407381850c4a 0x10241b180170682 0x1b41528627032e 0x1b5a012c0a10036) (w 0x6143b380fd0752 0x4fc166878105ce 0xd8c2048627004a 0x1b40ce80a1054a))) (q (q (w 0x6fa012c01b002e 0x1b60a282c50f0a 0x84004407f87ba 0x72400580cb0002) (w 0x894107819104b6 0x27c1d2837f00d6 0x45402180c5011a 0xa0c09084210026)) (q (w 0x143c02f807f0122 0x5c00d8025001a 0x41ec806c8003 0x9400d800d0a1e) (w 0xc0432c82168003 0xa940fa85930cda 0x143c04880010106 0x3400d8025005a))))) (q (q (q (w 0x16409384188003 0x2e0b081d105ee 0x7942bb837b0a5d 0xf742a9855b0ace) (w 0x12404a853d0002 0x5e025834e8027 0xc200dc0950091 0xfa2010c52305aa)) (q (w 0x8411e8293099a 0x14f4044802585c6 0x4c06184530036 0x8c2009c0490002) (w 0x25429e80890f42 0x153400085290092 0x542009c0130abe 0x185c1998089046e))) (w 0xc618e80ad05b2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1695930),(2,8892371074009248358446),(5,8670793953643472494638),(6,1523767),(7,109962371203209),(9,1117024664419778675),(10,8523413693231168536719),(11,120408805351470),(13,1761466),(14,65288783417697960520188038),(15,62871522002217068389302406),(16,6937198172229635169688718655807566),(17,9187519004480456212649),(18,6937198172229635205747204971978839),(19,2454456322406953332017346023645216),(22,1761313),(24,8855423556960958783632),(26,75264266383184935740981281),(27,1523847),(28,136901748514995),(29,1121528813869965426),(30,132503030833198),(31,10201014327),(32,79168595681312),(36,1523894),(38,1499160),(40,12322933991431280402446),(42,9731956782),(44,9597706286),(45,8523359635189950996526),(46,579425459663930110096941596806),(49,34155917805646378917249056),(50,13892706350),(51,7600707155339020124207),(52,9150269673677150036000),(57,3506223),(59,6368958884011645846577117779017768),(60,74961924054142260064706606),(61,66498742345067553988214924),(64,12282200097),(76,75264524642086325446869106),(77,827014676889565655717609332750),(78,16174424110),(82,747786513489713412628992614414),(83,413),(93,10403012654),(94,66498447057536491931697290),(95,911224825362865045867638415407),(96,117110606110860),(97,428),(100,569518312129205122825842196513),(102,911224825362320089969479507985),(111,1053928084376207393),(113,100616656707630),(114,75264524642109967228846195),(116,75264524655616365983866994),(117,127005875298350),(119,1040432681274458250),(120,819747502366441519),(121,1035920284480225327),(122,96768433111086),(123,8892384585907574980655),(129,12483526717),(131,792727004046802990),(133,14765686929),(134,128103306305670),(137,10201727009),(141,102815948431406),(142,132502762119214),(144,432),(145,102815813951534),(146,72542412068318283310170144),(148,981870490875019297),(149,9664077871),(154,111225640025576760706310201),(156,103915459821614),(157,75264524655623515695046702),(161,1121528813870096557),(162,16711803037),(166,1360113478899384334),(169,12766200861180407021594),(170,9150670554527729844392),(174,3758489632),(175,32989040082969),(181,1441214007192518703),(184,12683968544),(187,16644243513),(188,127248593081348227167084599),(189,127005002620974),(192,827016490425814930981164548110),(193,9150404794864540024864),(194,797231703320035375),(201,16174940336),(202,1121499123901980838),(204,1441182120482643985),(205,103371644061222677013790807),(207,1121528812863414441),(208,56826413423925238221193362),(209,569508639911113083534466506799),(215,517964540790104090),(216,14429937710),(217,8117522241875204046988),(220,102265050824736),(223,85772108693537),(224,1396146674501828646),(226,170428060852262),(230,420),(231,136901546156087),(242,424),(245,16174522392),(247,4243215057748501389391),(248,4026925088),(250,16712081627),(254,14497161361),(257,26391433527334),(264,103916399558813),(268,10537230382),(270,508963937799495697),(278,66527433523256),(279,1040432126820319264),(282,1080943079433035808),(285,62126433763345),(288,1116978479695863836),(289,4026990624),(292,62126165450784),(295,9187514494833112236232),(296,1080943079164600352),(298,62129386946608),(299,72544035661049635005096023),(307,1117019159009034288),(309,1116992773346951200),(314,8634058125027579084846),(315,1441218405239021600),(324,1116994972370288697),(325,1121528813870080169),(326,63228026224727),(328,9187564034978970435768),(330,96723215973965194959642656),(336,1441283825912373280),(337,16712081565),(339,114912857038895),(342,14228791441),(343,12684034080),(344,16711393425),(345,9187559539076595622088),(353,1117024661197946937),(354,119860660240529),(356,7504788693721075031186426613301288),(358,1085495068377948360),(368,188022394642502),(369,103372308143979643743690822),(370,134705007009907),(372,7018293144695921571928420030791706),(373,8523413684433464639535),(376,792727003308638254),(377,9799065646),(379,828762946549137454),(380,9187564044321865908271),(385,14564294809),(387,16174522521),(388,1117010369292337304),(393,74962034874235885373218968),(396,102816149495854),(397,1040432130646196270),(399,9187564042676223008968),(400,8486331036855090610223),(402,842268247806033966),(405,10335903790),(407,1085468126852767790),(414,10268786822),(416,15705333875),(422,75264524655623515695136815),(423,10335952942),(424,1080966175620202557),(425,13892796462),(427,8486434621845811585070),(432,704545),(435,14698029195),(436,62126433886240),(439,819739804778512417),(440,12618090917005437362255),(451,927827290380279867),(459,50031738830877),(461,32438747373585),(464,1540367976321933403),(474,136905641074802),(475,981868287690743863),(483,128657491705971),(486,1121528812863561843),(491,1925234),(492,1794162),(493,1532018),(497,1441184870067208224),(500,103371644061172647422779471),(509,3449143),(510,684626315781218328),(512,3547451),(513,62126366629905),(521,136351656902713),(522,12765664862997775466522),(528,3547439),(533,9187564043225978830963),(535,3547447),(542,134704403030131),(543,3547457),(544,1121523862913581171),(547,3481935),(548,3514703),(549,644071375254192175),(551,544961395582771217),(553,3514711),(556,1745104),(558,3514715),(577,3449203),(604,1080947483117223969),(614,8486466127797655748697),(641,9150548930945954291766),(692,14832836817),(695,36574175471422334782791712),(704,6774938895399978805198602399047727),(724,3481903),(726,14228791503),(730,13893066891),(732,12550627462),(741,1035930179346415677),(747,3481969),(748,8634058125027579117706),(753,132506990542897),(764,131951059410991),(770,14832853192),(771,136903694032953),(776,10335953035),(777,1769677),(778,136353804820632),(786,1085496168627806416),(788,1085494518957400233),(790,8486475169637500305608),(792,132505044336775),(799,8560329705974331457736),(807,1085496166949920910),(818,1499274),(822,16712081628),(831,132506856513737),(840,13892796561),(859,14832697501),(874,117659959230603),(875,1121528813870399654),(876,14497210525),(885,10537255051),(888,1657386792259280913),(889,9150548933144977547322),(893,8523413693231168536710),(898,112712559599764),(900,119861264679068),(901,6936818044912748806298),(903,121510666248348),(904,14631379100),(905,761945),(913,1080981022584717456),(924,12282118282),(930,12618117945200271351833),(931,136903225057464),(935,8486430115490425069607),(941,16711614617),(946,10537279627),(950,14496800913),(959,16711811229),(960,16175038609),(962,16711606425),(966,819738704729284624),(972,12323366350190788861966),(980,86321461862534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x7c4021c173097d 0x12400b80310206 0x2ec00440178002 0x12e1a78091011a) (w 0x1bc4176860702b9 0x145425681ef02e6 0x29c23c80010a22 0x23410c800880bf)) (q (w 0x12bc1c3823a80d7 0x100c259406d8002 0x1ac036837109ba 0x25429e805f0122) (w 0x30c22980490096 0x15842a980170026 0x86439c401387b2 0x10c1f14017811a))) (q (q (w 0x10e090843f0206 0x1c44037800f020d 0xd3c044802b0066 0x10c256400f80b2) (w 0xbdc007856102e6 0x90c0b081d1011a 0x4c00b810303e2 0xd9c39c400f8092)) (q (w 0xc40814013811a 0x3c0008013046a 0x1bcc2b740318092 0xce28e85170512) (w 0xda4124820f0481 0x157a019c0330087 0x1d940448033024a 0x2440468009012a)))) (q (q (q (w 0x4d2019c00f0092 0x7942eb855304ae 0xda412484470b02 0x14f4007800103ca) (w 0xc401985610036 0xac408183688067 0xac3cc80748097 0x18440278161028e)) (q (w 0x138c00481f1072e 0x14a42a6854306a2 0x25429e804b0a36 0x3c1588091011a) (w 0x79422380490062 0x872018c0010066 0xd140a6405f868a 0x12b4378804700a2))) (q (q (w 0x1ae00085110a2e 0x9fc03d81b7079d 0x8e435b835d0e0a 0xa64391874704aa) (w 0x172a037c77f0eb6 0x11c028814d00be 0x83c03784a700da 0x7442fc85d700d6)) (q (w 0x111c11a820904a2 0xcc01881e50b52 0x3e2b08001001e 0x3c00b8103045d) (w 0xb22018c5610092 0x9240d3802700d2 0x45410681cd0906 0x9e1b4806303e6))))) (q (q (q (q (w 0x1141eb80bf0149 0x9c07786eb0eca 0x2241448043011a 0x11240e885d70b52) (w 0x34039824903ca 0x12400780010686 0x3e2b0803102d2 0x744025806f0205)) (q (w 0x5a41b482490412 0x15840008031001e 0x7f43028330801f 0xc04302810a804f) (w 0x6fa013c02705f6 0x22428740318112 0x2343d44033801a 0x143c04880810087))) (q (q (w 0x3a023c00d001e 0x3e01980470226 0x4a41468713035d 0x11e0048611013e) (w 0x43417d82ad00e1 0x7a025c3cf07a2 0x12c1da82ad0e22 0x2402786110056)) (q (w 0x2241588027011a 0x2a439c401f8122 0xadc35b827f0366 0x1c8c04687850e8e) (w 0xe6c270402b8efe 0x244021404b896e 0xa042f181f0809f 0x13c22c83230206)))) (q (q (q (w 0xad428787810026 0x132009c00d001e 0x5c081824303c6 0x7aa00bc5670092) (w 0x4c007804103c6 0x4ac0f8404d802e 0x5c009804d0206 0x8f426640138ace)) (q (w 0x5e01082e307d2 0xc1c04880430225 0x34009850f001e 0x2341b380088043) (w 0xb415a83090e22 0x6fc007800d0a1e 0xdc01080130066 0x30c229819a8027))) (q (q (w 0x4c151800e8043 0x4c0fa800e8087 0x7c40058242809b 0x10c024808d0206) (w 0x6fa005c04d078e 0x3c005804f813a 0x68a005c0330086 0x67c1e88321035a)) (q (w 0xbb40104033801e 0xb82028c0010066 0x12bc019823d05da 0x90c0b381d1096a) (w 0x6c29e810303e2 0x114c0248043004e 0x400580130186 0x90c0e880508003)))))) (q (q (q (q (q (w 0x404a853d0206 0x124009800b0086 0xdc02381be8003 0xd843c281f5011a) (w 0x3c00980490002 0x1c3c16640018086 0xd8c33681f50856 0x3c00980430002)) (q (w 0x47419780d48003 0x6e04682f68017 0x6c0e882a30371 0xf641eb80e90016) (w 0x3c00980010092 0x6c0f482a3009e 0xf5c1ec80e90016 0x4c0248001001e))) (q (q (w 0x100408a80768017 0x48402580fb02c6 0x12b2013c24303e2 0x7c40e88167003e) (w 0x1241eb80350486 0x13408180010016 0xce00780130546 0x90c01381d1003d)) (q (w 0xcd41e58624804f 0x19b401882b5003e 0xf5c0068033004e 0x40c000800b0092) (w 0x2e00780130546 0x3a4005803b0131 0x4c02483d7009a 0xf7c000c00f0002)))) (q (q (q (w 0x361f080008017 0x2007c0b70001 0x2ac00040138166 0x9e0578000803f) (w 0x2019c2070001 0x46c000403587b6 0xee0918000806f 0x2021c2130001)) (q (w 0x1c2c00040478b72 0x12e0d080008093 0x2026c3190001 0xa2c000404f864a) (w 0x17e108800080a3 0x2031c1950001 0xd5c00040398072 0x1ae0d8800080d3))) (q (q (w 0x2036c0790001 0x16c000406f8b6a 0x142c11d84aa8003 0x79c071806280b7) (w 0x17400c827480e3 0x34005806900ca 0xec332405d80d6 0x5840b880328077)) (q (w 0x312026c04d0072 0xd2034c08505e6 0x114c034800d002e 0x14f41a985670186) (w 0x21c023401780d6 0x1d60af83fc80d3 0x152429783710aa5 0x1ac29e80c308a6))))) (q (q (q (q (w 0x17601a805d001a 0x1de20a825f0ab5 0x30c22e852f0a92 0x9c39c40798a7a) (w 0x17400b807b8026 0x1340e8801a802f 0x82402f81bf0486 0xec1a780890066)) (q (w 0x6e02e801700e2 0x6c00b803900b9 0x157a00bc05d00f6 0xbc200dc50b04ee) (w 0x50c01e804900fa 0xd0409d805101aa 0xee00b800b006a 0xdc026c06d0069))) (q (q (w 0x17c0244051802e 0x4e4024405d819e 0x60c00d406d80ca 0x12200dc0a70872) (w 0x1441a7801b0412 0x1c604281be8037 0x6c1a7832b0012 0x5ec035800100ba)) (q (w 0x6e01a801700a2 0x5c00d80d30099 0xdc0bd80088037 0x1460138013002e) (w 0x6e00b801b009a 0xcb2026c055009d 0x1c8c17d83d105ca 0x7141d083b6809f)))) (q (q (q (w 0x7b4027843d07a2 0x16c02c8009010a 0x35c00682090272 0x30c22983410df6) (w 0x1b400581cd07f6 0x144026801b02f6 0x406980cf006e 0x7c2027c01700d6)) (q (w 0x12aa02ac05b00ea 0x16611081730382 0x16428781cf02b9 0x158404281ed00aa) (w 0x13c019804b0312 0x1bec0e680d707f6 0x33c00d800b0682 0xdc028806d02f6))) (q (q (w 0x1ac000804d01a6 0x10c038401b802e 0x6c19580490012 0xdc028817b009a) (w 0x1ac00b800101a6 0x140c116401b806a 0x62431f81c106ba 0x21420982af0066)) (q (w 0xd04090842f0cfe 0x159c069806d0016 0xdc01e80f501ae 0x6fa01ec06b0002) (w 0xf404280490086 0x13401d80050012 0x33c01b811d00a2 0x1ac00b800101a6))))))) (q (q (q (q (q (q (w 0x52002c0350036 0xc6c00580650682 0x3ac0358001006e 0x601a8017000a) (w 0x15242b3874509a9 0x3cc0688440800b 0x19a00ac06305f2 0x3c200bc0c50022)) (q (w 0xa8200dc6fb0046 0x342ec4023807e 0x18400c80378016 0xee07b86fa8033) (w 0xde327824b006d 0x5e201ec0530189 0x1844004403f85da 0x143c21f80228087))) (q (q (w 0x13600080498242 0xa44027c1d10081 0xf34127862d0556 0xbd402680f70dae) (w 0x10c000800b0682 0x1342098040809b 0x143a026c0010086 0x13404b40518046)) (q (w 0xcc415a82b2809b 0x8417683350e12 0x1c4412382eb004a 0x8629e80c308a6) (w 0x143c158803f0ed9 0x73400683410042 0x86000808f0a7a 0x2c0268007002e)))) (q (q (q (w 0x113c264403f8002 0xca026c53b0962 0x35c101810f0072 0x57410481d100c6) (w 0x52029c5f9046a 0xd0402980e5009e 0x2fc2b040158002 0x114c00240538a5e)) (q (w 0x1844026800d0186 0x2540048611002a 0x234000800b007e 0x1bc0044005807e) (w 0x23c00ac0050013 0xdc2258552807f 0xd343c681670a1e 0xd0400080510082))) (q (q (w 0x5400380050d22 0xfc0058121087e 0x17e41538192800f 0x4003826b02c2) (w 0x52002c0050d22 0x5a002c005011a 0xf400180010032 0x21c0214003800a)) (q (w 0x13c3ad4005810a 0x1e00180050002 0xc0c0aa80cd0585 0x104297855b0df6) (w 0x12fc078801d030a 0x6ac06880d30352 0xa5410480330096 0x112421f842108f2))))) (q (q (q (q (w 0xbc0618121014e 0x2c1a0808b00ce 0x2240628085010e 0x1c00180050002) (w 0xc04280870012 0x44010836e8007 0x1400180c500ae 0x1630886650016)) (q (w 0x6fc0b581d10055 0x824090843f0972 0xb436a80390066 0x40088067005e) (w 0x1e00180c5000a 0x1b5400382a30061 0x314000801100ce 0x1e001802d000a))) (q (q (w 0x8e40df805f0181 0x14c314867f0c2a 0xd0436a8007004a 0x19c014802d001a) (w 0x112406280050022 0x484210807308a6 0x2c00080a708f2 0x1d3a003c00306c2)) (q (w 0xcd40e282990136 0x1d6c182801b03a2 0xb40068341008a 0x48421780730892) (w 0x2c00380890a1e 0x400180c50022 0x93417582668013 0x17e42a482b70302)))) (q (q (q (w 0xa6403984490682 0xec06480de802b 0x184c14c8015060e 0x240bc82ed066a) (w 0x73400380890a1e 0xd840168001001a 0xc0628011008a 0x1e0058341000a)) (q (w 0x15a405e82d70b59 0x51436c86150626 0x34002802d037e 0x2c001800700de) (w 0x44003806f067a 0xba429e4003818a 0x10fc02380230126 0x3c039812108ba))) (q (q (w 0x1dc2974005813e 0x1e2003c3610252 0x143c0834d063e 0x27c039845d000e) (w 0x7c00787110682 0x9c00980010e72 0x1352004c00b0006 0x1043c6850f0332)) (q (w 0x6fc0008121087e 0x26001801f0012 0x2404880470005 0x1e0418b81528013) (w 0x1cc22e8007000a 0x1ce4007801f013e 0xc01380130002 0x5dc02040058016)))))) (q (q (w 0x24002801f037e 0xc03480030002 0xb140df8048800b 0x403d801f001e) (w 0x1522003c003000a 0x14f4039845d082a 0x11c318809304ba 0xc007809f0002)) (w 0xc0348005000e 0x6a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h55 h59 h61 h62 h75 h79 h80 h95 h96 h97 h112 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u125 Z1480 125),Z3339,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u75 (R u65 Z447 65) 75),(R u98 Z1948 98),Z3835,(R u75 (R u65 Z447 65) 75)⟩,⟨(R u82 Z999 82),(R u112 Z2266 112),Z4038,(R u82 Z999 82)⟩,⟨Z1224,Z2782,Z1224,Z1224⟩⟩,⟨⟨Z194,(R u32 Z1617 32),Z3543,Z194⟩,⟨Z628,(R u112 Z2042 112),Z3885,Z628⟩,⟨Z1057,(R u112 Z2370 112),Z4103,Z1057⟩,⟨(R Z1285 u81 81),(R (R Z2933 u59 59) u61 61),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),Z1780,Z3620,(R Z296 u66 66)⟩,⟨(R Z723 u80 80),Z2102,Z3918,(R Z723 u80 80)⟩,⟨(R u82 Z1119 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4128,(R u82 Z1119 82)⟩,⟨(R Z1363 u59 59),Z3086,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u79 Z344 79),Z1880,Z3763,(R u79 Z344 79)⟩,⟨(R Z941 u17 17),(R (R Z2195 u11 11) u59 59),Z3956,(R Z941 u17 17)⟩,⟨Z1182,Z2656,(R (R Z4164 u62 62) u126 126),Z1182⟩,⟨(R u32 Z1412 32),(R u127 (R u125 Z3166 125) 127),(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1500,Z3488,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u79 (R u75 Z544 75) 79),(R Z1983 u55 55),Z3854,(R u79 (R u75 Z544 75) 79)⟩,⟨(R u82 Z1009 82),Z2273,Z4045,(R u82 Z1009 82)⟩,⟨Z1235,(R (R Z2805 u114 114) u126 126),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1627 32),Z3575,(R u65 Z221 65)⟩,⟨(R u79 Z646 79),Z2047,Z3900,(R u79 Z646 79)⟩,⟨(R Z1074 u81 81),(R u63 Z2399 63),Z4110,(R Z1074 u81 81)⟩,⟨(R u82 Z1316 82),(R u125 Z2943 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z316,(R Z1795 u97 97),Z3686,Z316⟩,⟨(R u32 Z791 32),(R u34 Z2125 34),Z3929,(R u32 Z791 32)⟩,⟨(R Z1151 u55 55),(R (R Z2619 u55 55) u59 59),(R (R Z4132 u62 62) u126 126),(R Z1151 u55 55)⟩,⟨(R u75 Z1370 75),Z3111,(R u75 Z1370 75),(R u75 Z1370 75)⟩⟩,⟨⟨Z353,Z1892,Z3786,Z353⟩,⟨Z960,(R u75 Z2211 75),Z4017,Z960⟩,⟨(R u32 Z1191 32),Z2681,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1430,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z1532,Z3496,(R u75 (R u65 Z125 65) 75)⟩,⟨(R u79 (R u75 Z555 75) 79),(R (R Z2005 u111 111) u119 119),Z3866,(R u79 (R u75 Z555 75) 79)⟩,⟨Z1025,(R u125 Z2308 125),Z4053,Z1025⟩,⟨Z1254,(R Z2884 u55 55),Z1254,Z1254⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1631 32),Z3589,(R u65 Z233 65)⟩,⟨(R u79 Z657 79),(R u112 Z2055 112),Z3907,(R u79 Z657 79)⟩,⟨(R u18 Z1083 18),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z4114,(R u18 Z1083 18)⟩,⟨(R u82 Z1329 82),(R (R Z2990 u50 50) u62 62),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z329,(R u98 Z1828 98),Z3721,Z329⟩,⟨(R u82 Z907 82),(R u98 Z2151 98),Z3936,(R u82 Z907 82)⟩,⟨Z1156,Z2636,Z4156,Z1156⟩,⟨Z1394,(R (R Z3120 u123 123) u128 128),Z1394,Z1394⟩⟩,⟨⟨(R Z401 u80 80),(R Z1903 u97 97),Z3792,(R Z401 u80 80)⟩,⟨(R Z964 u81 81),(R u112 Z2250 112),Z4024,(R Z964 u81 81)⟩,⟨(R u32 Z1200 32),(R Z2696 u114 114),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z1445 u96 96),Z3317,(R Z1445 u96 96),(R Z1445 u96 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R u63 (R u32 Z1557 32) 63),Z3536,(R u75 (R u65 Z129 65) 75)⟩,⟨Z565,Z2011,Z3881,Z565⟩,⟨(R Z1048 u17 17),(R u112 Z2356 112),Z4060,(R Z1048 u17 17)⟩,⟨Z1267,(R (R Z2909 u119 119) u128 128),Z1267,Z1267⟩⟩,⟨⟨Z244,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3614,Z244⟩,⟨Z669,Z2064,Z3914,Z669⟩,⟨(R u82 Z1107 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4121,(R u82 Z1107 82)⟩,⟨Z1337,Z3007,Z1337,Z1337⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1839 98),Z3735,(R u79 Z340 79)⟩,⟨Z922,(R u98 Z2160 98),Z3945,Z922⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),Z4160,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1401 32),(R u127 (R u125 Z3162 125) 127),(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R u98 Z1937 98),Z3826,(R u75 (R u65 Z434 65) 75)⟩,⟨(R u18 Z972 18),Z2257,Z4031,(R u18 Z972 18)⟩,⟨Z1212,Z2710,Z1212,Z1212⟩,⟨(R Z1469 u61 61),Z3328,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u125 Z1482 125),Z3341,(R u65 Z24 65)⟩,⟨(R Z509 u66 66),Z1958,Z3837,(R Z509 u66 66)⟩,⟨(R u82 Z1000 82),(R u112 Z2267 112),Z4039,(R u82 Z1000 82)⟩,⟨Z1227,Z2783,Z1227,Z1227⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1618 32),Z3546,(R u1 Z206 1)⟩,⟨Z637,Z2043,Z3886,Z637⟩,⟨Z1063,(R Z2380 u126 126),Z4104,Z1063⟩,⟨(R Z1286 u81 81),(R (R Z2934 u59 59) u61 61),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R Z299 u66 66),Z1789,Z3680,(R Z299 u66 66)⟩,⟨(R u79 (R u75 Z761 75) 79),(R Z2112 u97 97),Z3923,(R u79 (R u75 Z761 75) 79)⟩,⟨(R u82 Z1120 82),Z2594,Z4129,(R u82 Z1120 82)⟩,⟨(R (R Z1364 u11 11) u59 59),(R Z3093 u59 59),(R (R Z1364 u11 11) u59 59),(R (R Z1364 u11 11) u59 59)⟩⟩,⟨⟨Z345,Z1881,Z3765,Z345⟩,⟨Z948,(R (R Z2196 u11 11) u59 59),Z3957,Z948⟩,⟨(R u32 Z1184 32),Z2678,Z4165,(R u32 Z1184 32)⟩,⟨(R u32 Z1413 32),(R (R u125 Z3175 125) u126 126),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1501 32),Z3489,(R u1 Z100 1)⟩,⟨(R u79 (R u75 Z545 75) 79),(R Z1984 u55 55),Z3858,(R u79 (R u75 Z545 75) 79)⟩,⟨(R u82 Z1011 82),(R Z2299 u61 61),Z4046,(R u82 Z1011 82)⟩,⟨Z1236,Z2859,Z1236,Z1236⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1628 32),Z3577,(R u65 Z225 65)⟩,⟨(R u79 Z647 79),(R u112 Z2051 112),Z3901,(R u79 Z647 79)⟩,⟨Z1076,(R u112 Z2472 112),Z4111,Z1076⟩,⟨(R u82 Z1322 82),(R u125 Z2944 125),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z319,(R Z1796 u97 97),Z3716,Z319⟩,⟨(R u32 Z794 32),(R u34 Z2131 34),Z3930,(R u32 Z794 32)⟩,⟨(R Z1153 u55 55),(R (R Z2620 u55 55) u59 59),Z4153,(R Z1153 u55 55)⟩,⟨(R u75 Z1375 75),Z3117,(R u75 Z1375 75),(R u75 Z1375 75)⟩⟩,⟨⟨Z360,Z1893,Z3787,Z360⟩,⟨Z961,(R (R Z2217 u111 111) u123 123),Z4018,Z961⟩,⟨Z1192,Z2682,Z1192,Z1192⟩,⟨Z1436,(R u63 Z3269 63),Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1534,Z3498,(R u65 Z126 65)⟩,⟨(R u79 (R u75 Z556 75) 79),(R (R Z2008 u111 111) u119 119),Z3868,(R u79 (R u75 Z556 75) 79)⟩,⟨Z1037,(R u125 Z2310 125),Z4054,Z1037⟩,⟨(R Z1259 u17 17),Z2904,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1735 98),Z3591,(R u65 Z237 65)⟩,⟨(R u79 Z658 79),Z2056,Z3908,(R u79 Z658 79)⟩,⟨(R u18 Z1087 18),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z4118,(R u18 Z1087 18)⟩,⟨(R u82 Z1331 82),(R (R Z2991 u50 50) u62 62),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1836 98),Z3722,(R u79 Z331 79)⟩,⟨(R u82 Z910 82),(R u98 Z2154 98),Z3938,(R u82 Z910 82)⟩,⟨Z1158,(R (R Z2641 u119 119) u123 123),(R (R Z4157 u62 62) u126 126),Z1158⟩,⟨(R u32 Z1395 32),(R (R Z3122 u123 123) u128 128),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨Z402,(R u34 Z1917 34),Z3806,Z402⟩,⟨(R Z966 u81 81),(R u112 Z2254 112),Z4028,(R Z966 u81 81)⟩,⟨(R u32 Z1202 32),(R Z2697 u114 114),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1452,Z3318,Z1452,Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u63 (R u32 Z1560 32) 63),Z3538,(R u65 Z130 65)⟩,⟨(R Z590 u11 11),Z2021,Z3882,(R Z590 u11 11)⟩,⟨Z1051,(R u112 Z2357 112),Z4061,Z1051⟩,⟨Z1273,(R (R Z2910 u119 119) u128 128),Z1273,Z1273⟩⟩,⟨⟨Z276,Z1746,Z3616,Z276⟩,⟨(R Z719 u80 80),Z2076,Z3915,(R Z719 u80 80)⟩,⟨(R u82 Z1109 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4122,(R u82 Z1109 82)⟩,⟨Z1341,(R (R Z3012 u114 114) u126 126),Z1341,Z1341⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1841 98),Z3738,(R u79 Z341 79)⟩,⟨Z934,(R u98 Z2161 98),Z3949,Z934⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R (R Z4161 u62 62) u126 126),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1404,(R u127 (R u125 Z3163 125) 127),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1942 98),Z3829,(R u65 Z437 65)⟩,⟨(R u18 Z981 18),(R u112 Z2261 112),Z4032,(R u18 Z981 18)⟩,⟨Z1214,(R (R Z2726 u55 55) u61 61),Z1214,Z1214⟩,⟨(R Z1470 u61 61),Z3333,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 Z1483 125),Z3384,(R u65 Z25 65)⟩,⟨(R u79 (R u75 Z539 75) 79),(R Z1979 u55 55),Z3840,(R u79 (R u75 Z539 75) 79)⟩,⟨(R u82 Z1007 82),(R u112 Z2268 112),Z4040,(R u82 Z1007 82)⟩,⟨(R Z1229 u96 96),Z2795,(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1620 32),Z3553,(R u1 Z207 1)⟩,⟨Z638,(R u112 Z2045 112),Z3895,Z638⟩,⟨Z1064,(R u63 Z2394 63),Z4108,Z1064⟩,⟨(R u18 Z1290 18),(R (R Z2935 u59 59) u61 61),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z300,Z1791,Z3683,Z300⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z2114 u97 97),Z3924,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1129,Z2604,Z4130,Z1129⟩,⟨(R (R Z1366 u11 11) u59 59),(R Z3094 u59 59),(R (R Z1366 u11 11) u59 59),(R (R Z1366 u11 11) u59 59)⟩⟩,⟨⟨(R u79 Z346 79),Z1882,Z3773,(R u79 Z346 79)⟩,⟨Z950,(R u75 Z2200 75),Z3959,Z950⟩,⟨(R u32 Z1187 32),Z2679,(R (R Z4166 u62 62) u126 126),(R u32 Z1187 32)⟩,⟨Z1424,(R u63 Z3235 63),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1502 32),Z3491,(R u1 Z104 1)⟩,⟨(R u79 (R u75 Z550 75) 79),Z1985,Z3860,(R u79 (R u75 Z550 75) 79)⟩,⟨(R u82 Z1012 82),(R Z2300 u61 61),Z4048,(R u82 Z1012 82)⟩,⟨Z1247,(R Z2881 u55 55),Z1247,Z1247⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1629 32),Z3578,(R u65 Z231 65)⟩,⟨(R u79 Z648 79),(R u112 Z2052 112),Z3902,(R u79 Z648 79)⟩,⟨(R u18 Z1077 18),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4112,(R u18 Z1077 18)⟩,⟨(R u82 Z1323 82),(R Z2962 u123 123),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z322 u15 15),(R u98 Z1826 98),Z3718,(R Z322 u15 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2145 98),Z3934,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1154 u55 55),Z2623,Z4154,(R Z1154 u55 55)⟩,⟨(R u75 Z1381 75),(R (R Z3118 u123 123) u128 128),(R u75 Z1381 75),(R u75 Z1381 75)⟩⟩,⟨⟨Z383,Z1894,Z3789,Z383⟩,⟨Z962,Z2223,Z4022,Z962⟩,⟨(R u32 Z1197 32),Z2690,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z1441 u96 96),(R u63 (R u32 Z3271 32) 63),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1549 u96 96) u126 126),Z3517,(R u65 Z127 65)⟩,⟨(R u79 (R u75 Z557 75) 79),(R (R Z2009 u111 111) u119 119),Z3875,(R u79 (R u75 Z557 75) 79)⟩,⟨Z1038,(R Z2324 u111 111),Z4055,Z1038⟩,⟨Z1262,(R (R Z2906 u119 119) u128 128),Z1262,Z1262⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1736 98),Z3595,(R u65 Z238 65)⟩,⟨(R u79 Z659 79),(R u112 Z2057 112),Z3912,(R u79 Z659 79)⟩,⟨(R u18 Z1094 18),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z4119,(R u18 Z1094 18)⟩,⟨(R u82 Z1332 82),Z2994,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1837 98),Z3724,(R u79 Z334 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2157 98),(R (R Z3939 u62 62) u126 126),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1167,(R (R Z2642 u119 119) u123 123),Z4158,Z1167⟩,⟨(R u32 Z1399 32),(R Z3123 u128 128),(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1932 98),Z3813,(R Z403 u80 80)⟩,⟨(R Z967 u81 81),(R u112 Z2255 112),Z4029,(R Z967 u81 81)⟩,⟨Z1205,(R Z2699 u114 114),Z1205,Z1205⟩,⟨Z1455,Z3319,Z1455,Z1455⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R u63 (R u32 Z1562 32) 63),Z3540,(R Z190 u66 66)⟩,⟨(R Z617 u80 80),(R u112 Z2039 112),Z3883,(R Z617 u80 80)⟩,⟨Z1052,(R u112 Z2359 112),Z4063,Z1052⟩,⟨Z1274,Z2912,Z1274,Z1274⟩⟩,⟨⟨Z277,Z1763,Z3617,Z277⟩,⟨(R Z720 u80 80),Z2080,Z3916,(R Z720 u80 80)⟩,⟨(R u82 Z1113 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4123 u62 62) u126 126),(R u82 Z1113 82)⟩,⟨Z1343,(R (R Z3016 u114 114) u126 126),Z1343,Z1343⟩⟩,⟨⟨Z342,Z1852,Z3739,Z342⟩,⟨Z935,(R Z2191 u59 59),Z3951,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),Z2647,Z4162,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u32 Z1407 32),(R u127 (R u125 Z3164 125) 127),(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R u98 Z1943 98),Z3830,(R u75 (R u65 Z443 65) 75)⟩,⟨(R u82 Z997 82),(R u112 Z2262 112),(R (R Z4033 u62 62) u126 126),(R u82 Z997 82)⟩,⟨Z1215,(R Z2749 u119 119),Z1215,Z1215⟩,⟨(R Z1471 u61 61),Z3335,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1494 u95 95),Z3439,(R u65 Z28 65)⟩,⟨(R u79 (R u75 Z543 75) 79),(R Z1982 u55 55),Z3849,(R u79 (R u75 Z543 75) 79)⟩,⟨(R u82 Z1008 82),Z2269,Z4044,(R u82 Z1008 82)⟩,⟨(R Z1234 u96 96),(R (R Z2804 u114 114) u126 126),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1623 32),Z3572,(R u1 Z211 1)⟩,⟨(R u79 Z645 79),(R u112 Z2046 112),Z3896,(R u79 Z645 79)⟩,⟨Z1065,(R u63 Z2396 63),Z4109,Z1065⟩,⟨(R u18 Z1299 18),(R (R Z2938 u59 59) u61 61),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z310,(R Z1794 u97 97),Z3684,Z310⟩,⟨(R u32 Z789 32),(R Z2115 u97 97),Z3928,(R u32 Z789 32)⟩,⟨Z1132,(R (R Z2615 u55 55) u59 59),Z4131,Z1132⟩,⟨(R (R Z1367 u11 11) u59 59),(R Z3096 u59 59),(R (R Z1367 u11 11) u59 59),(R (R Z1367 u11 11) u59 59)⟩⟩,⟨⟨Z349,Z1887,Z3774,Z349⟩,⟨Z952,(R u75 Z2205 75),(R (R Z3960 u62 62) u126 126),Z952⟩,⟨(R u32 Z1190 32),Z2680,(R (R Z4167 u62 62) u126 126),(R u32 Z1190 32)⟩,⟨Z1429,(R u63 Z3246 63),Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1503 32),Z3495,(R u65 Z117 65)⟩,⟨(R u79 (R u75 Z551 75) 79),Z1991,Z3861,(R u79 (R u75 Z551 75) 79)⟩,⟨Z1023,(R Z2302 u61 61),(R (R Z4049 u62 62) u126 126),Z1023⟩,⟨Z1248,(R Z2883 u55 55),Z1248,Z1248⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1630 32),Z3579,(R u65 Z232 65)⟩,⟨(R u79 Z656 79),(R u112 Z2054 112),Z3906,(R u79 Z656 79)⟩,⟨(R u18 Z1081 18),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R (R Z4113 u62 62) u126 126),(R u18 Z1081 18)⟩,⟨(R u82 Z1325 82),Z2965,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1827 98),Z3719,(R u79 Z328 79)⟩,⟨(R u82 Z906 82),(R u98 Z2148 98),Z3935,(R u82 Z906 82)⟩,⟨(R Z1155 u55 55),Z2630,Z4155,(R Z1155 u55 55)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3119 u123 123) u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z400 u80 80),(R Z1899 u97 97),Z3791,(R Z400 u80 80)⟩,⟨Z963,Z2233,Z4023,Z963⟩,⟨(R u32 Z1199 32),Z2691,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R Z1443 u96 96),(R u63 (R u32 Z3273 32) 63),(R Z1443 u96 96),(R Z1443 u96 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z1550 u96 96) u126 126),Z3521,(R u75 (R u65 Z128 65) 75)⟩,⟨(R u75 Z562 75),(R (R Z2010 u111 111) u119 119),Z3880,(R u75 Z562 75)⟩,⟨(R Z1046 u17 17),Z2329,Z4059,(R Z1046 u17 17)⟩,⟨Z1265,(R (R Z2907 u119 119) u128 128),Z1265,Z1265⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1739 98),Z3596,(R u65 Z239 65)⟩,⟨(R u79 Z660 79),Z2060,Z3913,(R u79 Z660 79)⟩,⟨(R u82 Z1103 82),Z2499,Z4120,(R u82 Z1103 82)⟩,⟨(R u82 Z1334 82),Z2995,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1838 98),Z3733,(R u79 Z335 79)⟩,⟨Z917,(R u98 Z2158 98),Z3944,Z917⟩,⟨(R Z1176 u95 95),(R Z2643 u119 119),Z4159,(R Z1176 u95 95)⟩,⟨(R u32 Z1400 32),(R u127 (R u125 Z3161 125) 127),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1936 98),Z3817,(R u1 Z423 1)⟩,⟨(R Z969 u81 81),(R u112 Z2256 112),Z4030,(R Z969 u81 81)⟩,⟨Z1211,Z2700,Z1211,Z1211⟩,⟨Z1464,Z3325,Z1464,Z1464⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R u63 Z1571 63),Z3542,(R Z191 u66 66)⟩,⟨Z618,Z2040,Z3884,Z618⟩,⟨Z1053,(R u112 Z2368 112),(R (R Z4064 u62 62) u126 126),Z1053⟩,⟨(R Z1282 u81 81),Z2922,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z282,Z1778,Z3619,Z282⟩,⟨(R Z721 u80 80),Z2093,(R (R Z3917 u62 62) u126 126),(R Z721 u80 80)⟩,⟨(R u82 Z1115 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4127,(R u82 Z1115 82)⟩,⟨(R Z1362 u11 11),Z3071,(R Z1362 u11 11),(R Z1362 u11 11)⟩⟩,⟨⟨(R u79 Z343 79),Z1866,Z3756,(R u79 Z343 79)⟩,⟨(R Z940 u17 17),(R (R Z2193 u11 11) u59 59),Z3955,(R Z940 u17 17)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2652,Z4163,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u32 Z1411 32),(R u127 (R u125 Z3165 125) 127),(R u32 Z1411 32),(R u32 Z1411 32)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R u98 Z1944 98),Z3833,(R u75 (R u65 Z446 65) 75)⟩,⟨(R u82 Z998 82),Z2265,Z4034,(R u82 Z998 82)⟩,⟨Z1218,(R (R Z2778 u50 50) u62 62),Z1218,Z1218⟩,⟨(R Z1473 u61 61),Z3337,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
