import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2575318 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 105564793733166) (lf 155655) (lf 155655)) (lf 102815948431499) (lf 1071971074416623758) (lf 1711436585663037532)) (node (node (lf 43433863536647) (lf 136353267253326) (lf 43433863536647) (lf 43433863536647)) (lf 133603213615283) (lf 1558296054712647754) (lf 3522863)) (node (lf 102814874558603) (lf 1126003273486450842) (lf 1908965) (lf 3178861)) (node (lf 123708011454623) (lf 1646787) (lf 1085498367919587536) (lf 136349643374616))) (node (node (node (lf 2617368583) (lf 113262180548666) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 123709085573321) (lf 1139544861982818492)) (node (node (lf 82209907429036952849055752) (lf 138553498501216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12148170901) (lf 68725718605909) (lf 3522881)) (node (lf 51129237069837) (lf 106115557187741) (lf 130857051930790) (lf 3309943)) (node (lf 1859747) (lf 1695943) (lf 134706483716275) (lf 133051376877596))) (node (node (node (lf 2885787659) (lf 15369502784) (lf 2885787659) (lf 2885787659)) (lf 1071953480082833550) (lf 16309182611) (lf 3178765)) (node (node (lf 46731190542357) (lf 136355548954736) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023593) (lf 139103322218709) (lf 3490127)) (node (lf 1288046537603203086) (lf 9298010295745849426076) (lf 1630362445917274154) (lf 1335312)) (node (lf 11745435815) (lf 50033081294923) (lf 68727597867061) (lf 131951999451166))) (node (node (node (lf 9887797121271134789642) (lf 1597546) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 106114751783081) (lf 1843413) (lf 3178789)) (node (lf 50029725442067) (lf 9150449853405299277976) (lf 1585320401323032608) (lf 3514795)) (node (lf 53330676293663) (lf 869298094524989600) (lf 1974511) (lf 86871619387416)) (node (lf 11879653543) (lf 14832738507) (lf 8121131065) (lf 15033172003)))) (node (node (node (node (lf 1204359) (lf 119858445107246) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 44535523155985) (lf 139105067245805)) (node (node (lf 113811198697611) (lf 15369715802) (lf 113811198697611) (lf 113811198697611)) (lf 133603213598867) (lf 121510733439179) (lf 3326259)) (node (lf 120407194820755) (lf 35738222026805) (lf 15638225095) (lf 3285391)) (node (lf 123708011454617) (lf 1745097) (lf 1085497268139327664) (lf 10940022812))) (node (node (node (lf 4765048839) (lf 15369453626) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488486540) (lf 132506252353737) (lf 3187075)) (node (node (lf 1812127763) (lf 16108003440) (lf 1812127763) (lf 1812127763)) (lf 16443187381) (lf 68725987057749) (lf 3227973)) (node (lf 121506840682651) (lf 103916399599773) (lf 13282196222757233557544) (lf 3187075)) (node (lf 1417379) (lf 1646665) (lf 138005018468531) (lf 10940039198))) (node (node (node (lf 9597722763) (lf 136352327729216) (lf 9597722763) (lf 9597722763)) (lf 26941189365777) (lf 7852433491) (lf 3490065)) (node (node (lf 17044108140551) (lf 138555109113976) (lf 17044108140551) (lf 17044108140551)) (lf 16711622837) (lf 139103322218653) (lf 3293523)) (node (lf 10738720910) (lf 35737953509409) (lf 68726792478765) (lf 548880)) (node (lf 1433767) (lf 99739700883462732043010058) (lf 139104664576213) (lf 11677319203))) (node (node (node (lf 112160656171146) (lf 16241942642) (lf 112160656171146) (lf 112160656171146)) (lf 132504104607913) (lf 2040033) (lf 3309861)) (node (lf 32437673615371) (lf 1414163272303001626) (lf 15101304993) (lf 3228003)) (node (lf 35736342732817) (lf 680003) (lf 1958063) (lf 102264782405656)) (node (lf 15637815465) (lf 15906513101) (lf 16712114361) (lf 1876131)))) (node (node (node (node (lf 1335435) (lf 11677810734) (lf 1335435) (lf 1335435)) (lf 4094042157) (lf 62128917192783) (lf 139104664527069)) (node (node (lf 113811198828687) (lf 136354072559706) (lf 113811198828687) (lf 113811198828687)) (lf 7852171315) (lf 1126020867820241050) (lf 3506491)) (node (lf 120409073868947) (lf 68723570860077) (lf 16040878279) (lf 3482023)) (node (lf 1008911880453062808) (lf 1876181) (lf 64329148424243) (lf 10469531676))) (node (node (node (lf 13356032135) (lf 136351925076026) (lf 13356032135) (lf 13356032135)) (lf 1360113478899384334) (lf 63228026200147) (lf 3293443)) (node (node (lf 5570256915) (lf 16644874360) (lf 5570256915) (lf 5570256915)) (lf 1507506) (lf 123709890977997) (lf 3211591)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 16712016073) (lf 3416479)) (node (lf 1876137) (lf 7047028745) (lf 1126034063570387122) (lf 10603749406))) (node (node (node (lf 11476787339) (lf 14630469699) (lf 11476787339) (lf 11476787339)) (lf 35737416622097) (lf 16443416787) (lf 3244315)) (node (lf 10330428900450345598984) (lf 12416524441) (lf 8265136760400524181660) (lf 3473755)) (node (lf 18144022470673) (lf 1441187618644951072) (lf 110016824868412175078228012) (lf 15033171984)) (node (lf 3288670247) (lf 120410282221707) (lf 9298276040563618513076) (lf 12885426211))) (node (node (node (lf 43431850270727) (lf 16913031292) (lf 43431850270727) (lf 43431850270727)) (lf 1080969475564880040) (lf 2039961) (lf 3309863)) (node (lf 50031738707979) (lf 103916399648923) (lf 13060808269526108487714) (lf 3178857)) (node (lf 53328528744465) (lf 1728707) (lf 1657386792527921232) (lf 113259898847256)) (node (lf 32438747504683) (lf 1695823) (lf 16980599003) (lf 16107462768)))) (node (node (node (node (lf 873787397950750854) (lf 138550143057966) (lf 873787397950750854) (lf 873787397950750854)) (lf 12684992683) (lf 62128917192777) (lf 1139548161054703836)) (node (node (lf 927837191354310794) (lf 15033253984) (lf 927837191354310794) (lf 927837191354310794)) (lf 7852236853) (lf 53332555817045) (lf 3408193)) (node (lf 8043618171440365453450) (lf 68723839311917) (lf 130857454813382) (lf 3309941)) (node (lf 811043) (lf 1468213065706651654) (lf 63228563054643) (lf 123155772080156))) (node (node (node (lf 109962438189190) (lf 113262583201856) (lf 109962438189190) (lf 109962438189190)) (lf 96218744414351) (lf 14295916691) (lf 3482023)) (node (node (lf 12013756563) (lf 16241279082) (lf 12013756563) (lf 12013756563)) (lf 1515577) (lf 121510733455517) (lf 3244363)) (node (lf 17044242358287) (lf 139100905971869) (lf 59930564976683) (lf 3383707)) (node (lf 1026919682631073954) (lf 1712329) (lf 68727597867123) (lf 123155906297886))) (node (node (node (lf 13624500363) (lf 1876035) (lf 13624500363) (lf 13624500363)) (lf 62126769446953) (lf 16443482325) (lf 3408159)) (node (lf 828750302635262088) (lf 136902151184565) (lf 9298167940976408625308) (lf 3375457)) (node (lf 35736342749209) (lf 106115490054320) (lf 139104127393965) (lf 16241278992)) (node (lf 7046832169) (lf 1679437) (lf 991347) (lf 13825064995))) (node (node (node (lf 25840603750411) (lf 15369617486) (lf 25840603750411) (lf 25840603750411)) (lf 11289920812058490978322) (lf 15101141145) (lf 3359023)) (node (lf 102815008792731) (lf 138001260109979) (lf 860261) (lf 3391851)) (node (lf 106113677910173) (lf 696387) (lf 132507192107185) (lf 15369175064)) (node (lf 58827831861259) (lf 1504245711217672206) (lf 16846119099) (lf 16644333688))))) (node (node (node (node (node (lf 548871) (lf 11677491246) (lf 548871) (lf 548871)) (lf 102816082649227) (lf 1071970524325265550) (lf 1711436585663037500)) (node (node (lf 43433863667727) (lf 138552290541646) (lf 43433863667727) (lf 43433863667727)) (lf 12550824083) (lf 1558296054712647706) (lf 3162419)) (node (lf 120407060603019) (lf 1126003273486385306) (lf 1941733) (lf 3244397)) (node (lf 106113677893785) (lf 1679555) (lf 1085498367919587504) (lf 138548666662936))) (node (node (node (lf 4764852231) (lf 119859250413626) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 132505178595529) (lf 2056431)) (node (node (lf 1204243) (lf 868453) (lf 1204243) (lf 1204243)) (lf 16443154611) (lf 51133398294557) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 139101174472891) (lf 1908841) (lf 3342711)) (node (lf 434211) (lf 13893165191) (lf 134706483585203) (lf 136349911810076))) (node (node (node (lf 1812062219) (lf 12885770304) (lf 1812062219) (lf 1812062219)) (lf 1071952929991475342) (lf 133605361344659) (lf 3195149)) (node (node (lf 99516339658901) (lf 138554572243056) (lf 99516339658901) (lf 99516339658901)) (lf 66524816023577) (lf 123709890928797) (lf 3539279)) (node (lf 88521357615247) (lf 9298023808193998979228) (lf 1630361895557480490) (lf 11677319184)) (node (lf 11342766215) (lf 58829979639883) (lf 112434528969722038816768052) (lf 133051511095326))) (node (node (node (lf 95118293049483) (lf 16107044931) (lf 95118293049483) (lf 95118293049483)) (lf 132503030849705) (lf 2040021) (lf 3195173)) (node (lf 50031738724379) (lf 1531963) (lf 193520556703776) (lf 3539297)) (node (lf 18143888220177) (lf 1597507) (lf 16175194319) (lf 10200834072)) (node (lf 12416524455) (lf 15906480331) (lf 8121032761) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 123156980039726) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 53331750412361) (lf 139105067245757)) (node (node (lf 96217938911367) (lf 14630600794) (lf 96217938911367) (lf 96217938911367)) (lf 8929061900174174208146) (lf 121510733439131) (lf 3359035)) (node (lf 102815008776331) (lf 35738222026797) (lf 15638225063) (lf 3375473)) (node (lf 864779649745649816) (lf 1876169) (lf 1990771) (lf 95667980976156))) (node (node (node (lf 9597689991) (lf 12483117114) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 1008921229322191048) (lf 3195139)) (node (node (lf 3422740499) (lf 16241279077) (lf 3422740499) (lf 3422740499)) (lf 16443220149) (lf 68725987057741) (lf 3293509)) (node (lf 121508719730843) (lf 139100906021037) (lf 16712081641) (lf 3219847)) (node (lf 1482915) (lf 5436416071) (lf 133605898215603) (lf 95668115193886))) (node (node (node (lf 10403029131) (lf 138551351017536) (lf 10403029131) (lf 10403029131)) (lf 35737416622121) (lf 5704933397) (lf 3522833)) (node (lf 1253401) (lf 12953526441) (lf 139103053717661) (lf 3342675)) (node (lf 10671571086) (lf 1441187618913452080) (lf 68727060930637) (lf 1597456)) (node (lf 11745419399) (lf 99740291179273090748661770) (lf 139104664576181) (lf 11678277678))) (node (node (node (lf 112161729912970) (lf 16643981379) (lf 112161729912970) (lf 112161729912970)) (lf 864788446912544936) (lf 1843353) (lf 3326245)) (node (lf 50029859659787) (lf 1414163272302936090) (lf 15101206689) (lf 3260771)) (node (lf 53328528777233) (lf 811075) (lf 16040714415) (lf 105563317338136)) (node (lf 12416524425) (lf 14027432077) (lf 16712016057) (lf 868387)))) (node (node (node (node (lf 1597579) (lf 131953073193006) (lf 1597579) (lf 1597579)) (lf 7315365933) (lf 53331750412305) (lf 139104664527037)) (node (node (lf 783713206178758790) (lf 138553095848026) (lf 783713206178758790) (lf 783713206178758790)) (lf 4094107701) (lf 1126020867820175514) (lf 3522875)) (node (lf 120409073868939) (lf 68723570860061) (lf 16040878247) (lf 3506545)) (node (lf 319523) (lf 1026937276964864194) (lf 7718330451) (lf 13087506460))) (node (node (node (lf 891803995215036551) (lf 138550948364346) (lf 891803995215036551) (lf 891803995215036551)) (lf 1360112928808026126) (lf 12470512450370236071954) (lf 3326211)) (node (node (lf 5570453523) (lf 16912449637) (lf 5570453523) (lf 5570453523)) (lf 12349489318) (lf 139103322218715) (lf 3293511)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 16712016041) (lf 3473789)) (node (lf 1482925) (lf 14027399367) (lf 1099011914909499570) (lf 13087522846))) (node (node (node (lf 13624270987) (lf 14631329882) (lf 13624270987) (lf 13624270987)) (lf 62126769446959) (lf 1810645) (lf 3391773)) (node (lf 12416393365) (lf 16711622825) (lf 9298167940976811344028) (lf 3490139)) (node (lf 35736342749213) (lf 106115557171377) (lf 110016824881924623227781164) (lf 1875984)) (node (lf 3825541159) (lf 120410416439435) (lf 9150688575524852891828) (lf 12886237248))) (node (node (node (lf 25840603766799) (lf 119860592590926) (lf 25840603766799) (lf 25840603766799)) (lf 1080969475564863656) (lf 16711950549) (lf 3326247)) (node (lf 85231410240267290920763402) (lf 138001394393267) (lf 1089996469384528034) (lf 3211625)) (node (lf 53330676293657) (lf 1859779) (lf 1657386792527921200) (lf 119856968712216)) (node (lf 32438747488267) (lf 1504246261309063238) (lf 16980598971) (lf 16241279011)))) (node (node (node (node (lf 1105927) (lf 105565599039546) (lf 1105927) (lf 1105927)) (lf 11611234445) (lf 62128917192721) (lf 1139548161054703804)) (node (node (lf 927837191354310790) (lf 131956428636256) (lf 927837191354310790) (lf 927837191354310790)) (lf 7852171285) (lf 53332555817037) (lf 3440961)) (node (lf 8043618172539877081226) (lf 68723839311901) (lf 130857454813350) (lf 3342709)) (node (lf 1368227) (lf 13893181639) (lf 138005152948451) (lf 15369207836))) (node (node (node (lf 109962438312073) (lf 119859653066816) (lf 109962438312073) (lf 109962438312073)) (lf 131403384971407) (lf 133605361361107) (lf 3514795)) (node (node (lf 14161240211) (lf 16643981418) (lf 14161240211) (lf 14161240211)) (lf 35737953542169) (lf 139103053766861) (lf 3359055)) (node (lf 1288047087694594070) (lf 139100905906333) (lf 58830516477995) (lf 10200743952)) (node (lf 1368103) (lf 15638077641) (lf 68727329415253) (lf 10604027934))) (node (node (node (lf 7453250302387237781643) (lf 1597541) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446929) (lf 14832803989) (lf 3473695)) (node (lf 1269787) (lf 106115288604825) (lf 1843297) (lf 3408225)) (node (lf 53328528793625) (lf 106115490054304) (lf 1135039063399366860) (lf 16643981328)) (node (lf 3825541129) (lf 7315628109) (lf 25099698290) (lf 13825761358))) (node (node (node (lf 43432789794827) (lf 13825294414) (lf 43432789794827) (lf 43432789794827)) (lf 12550840499) (lf 16711950489) (lf 3408175)) (node (lf 120407194837147) (lf 138001260044443) (lf 893029) (lf 3457387)) (node (lf 123705863954589) (lf 630857) (lf 132507057856689) (lf 10201415704)) (node (lf 90067113590792198824411146) (lf 114912858267791) (lf 1135045111048782010) (lf 16912449571))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13087653934) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 783720904639398026) (lf 1712209) (lf 1711436585662906428)) (node (node (lf 96217938911371) (lf 123159932829786) (lf 96217938911371) (lf 96217938911371)) (lf 16308986035) (lf 1558296054712582170) (lf 3277107)) (node (lf 120409073885339) (lf 1126002723126591642) (lf 2007269) (lf 3260781)) (node (lf 123705863938201) (lf 1745091) (lf 1085498367919390896) (lf 86871887822876))) (node (node (node (lf 2617434119) (lf 123157785346106) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 132506252353743) (lf 2048238)) (node (node (lf 3422724115) (lf 1876074) (lf 3422724115) (lf 3422724115)) (lf 12685090997) (lf 51133398229021) (lf 3178821)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 66528037642313) (lf 3424633)) (node (lf 434217) (lf 13893165191) (lf 138005018599635) (lf 138548935098396))) (node (node (node (lf 2885902347) (lf 131954281152576) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 8929206032956583854226) (lf 3244301)) (node (node (lf 954862087250813074) (lf 136355683172466) (lf 954862087250813074) (lf 954862087250813074)) (lf 12953526453) (lf 139103322218701) (lf 3162451)) (node (lf 10738720922) (lf 1581121) (lf 1941613) (lf 12482723856)) (node (lf 1384615) (lf 50033081278475) (lf 139104933028083) (lf 136350046027806))) (node (node (node (lf 112710479093899) (lf 16107724912) (lf 112710479093899) (lf 112710479093899)) (lf 132504104607919) (lf 1745049) (lf 3227941)) (node (lf 32437673615379) (lf 33539064422427) (lf 1585320401323032608) (lf 3162467)) (node (lf 35736342732825) (lf 581699) (lf 16175194287) (lf 10939990040)) (node (lf 15637749927) (lf 13758980237) (lf 1693419988130267192) (lf 1876003)))) (node (node (node (node (lf 1597575) (lf 11677769774) (lf 1597575) (lf 1597575)) (lf 4094009387) (lf 62127843434569) (lf 139105067180253)) (node (node (lf 113810124955783) (lf 131956025983066) (lf 113810124955783) (lf 113810124955783)) (lf 3825639475) (lf 1126020867820241098) (lf 3391803)) (node (lf 120407194820747) (lf 35738222026781) (lf 16040927399) (lf 3408241)) (node (lf 1008894837821505688) (lf 1745101) (lf 7852679267) (lf 102265050841116))) (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417126) (lf 1080987069898653896) (lf 3227907)) (node (node (lf 5570224147) (lf 16242221170) (lf 5570224147) (lf 5570224147)) (lf 12416606375) (lf 68725987057693) (lf 3342661)) (node (lf 121508719763613) (lf 139100906021021) (lf 16175145161) (lf 3375485)) (node (lf 1417385) (lf 7047028807) (lf 1126034063570518226) (lf 102265185058846))) (node (node (node (lf 13624254603) (lf 13825065027) (lf 13624254603) (lf 13624254603)) (lf 26941189333009) (lf 1745107) (lf 3375385)) (node (lf 13745439023113) (lf 12953526425) (lf 139103053652125) (lf 3359067)) (node (lf 1318945) (lf 1441187618913452064) (lf 68727060930605) (lf 13825064976)) (node (lf 1368199) (lf 120410416455883) (lf 139104933028053) (lf 12482723875))) (node (node (node (lf 1171471) (lf 16644595832) (lf 1171471) (lf 1171471)) (lf 1080961229026328744) (lf 2040009) (lf 3162407)) (node (lf 50031738740763) (lf 1414162721943142426) (lf 123709823778976) (lf 3309923)) (node (lf 53330676293661) (lf 1630403) (lf 1974385) (lf 10201096216)) (node (lf 15637881001) (lf 15906611405) (lf 136905574121656) (lf 1335402)))) (node (node (node (node (lf 1335443) (lf 133052584837166) (lf 1335443) (lf 1335443)) (lf 7315234829) (lf 62127843434513) (lf 139104664395965)) (node (node (lf 927828394254614662) (lf 15033213024) (lf 927828394254614662) (lf 927828394254614662)) (lf 3825639445) (lf 1126020317460381850) (lf 3350935)) (node (lf 6862900449933387776138) (lf 68723839311925) (lf 15235342503) (lf 3539313)) (node (lf 352291) (lf 1630279) (lf 7718330419) (lf 113260167282716))) (node (node (node (lf 13745036271623) (lf 12885450816) (lf 13745036271623) (lf 13745036271623)) (lf 97318524510351) (lf 14698586323) (lf 3350935)) (node (node (lf 10403094675) (lf 16913309820) (lf 10403094675) (lf 10403094675)) (lf 1507494) (lf 123709890977949) (lf 3342663)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 136905372803241) (lf 3506557)) (node (lf 1876141) (lf 1646791) (lf 1126033512673722546) (lf 113260301500446))) (node (node (node (lf 11476885643) (lf 15033172035) (lf 11476885643) (lf 11476885643)) (lf 62125695688721) (lf 2007253) (lf 3522845)) (node (lf 12416458905) (lf 16711622809) (lf 9298167940976811278492) (lf 3539291)) (node (lf 53328528793629) (lf 106115557171361) (lf 139104396091597) (lf 868368)) (node (lf 7046766631) (lf 927853687049044106) (lf 9298262528114529304756) (lf 1335363))) (node (node (node (lf 43432789811215) (lf 123159127523406) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 15101239449) (lf 3375401)) (node (lf 87421711769747) (lf 138001394393259) (lf 1876069) (lf 3342697)) (node (lf 53330676293649) (lf 598083) (lf 1657386792527724592) (lf 123155503644696)) (node (lf 58827831894059) (lf 1504246261309063182) (lf 16846315739) (lf 16241680498)))) (node (node (node (node (lf 4764803079) (lf 12482797626) (lf 4764803079) (lf 4764803079)) (lf 15906218155) (lf 123709085573325) (lf 1139548161054572732)) (node (node (lf 82209907429036952849072140) (lf 133055940280416) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12416622771) (lf 68725987057755) (lf 3473729)) (node (lf 1286173) (lf 106115557187765) (lf 127558517047462) (lf 3211639)) (node (lf 1400995) (lf 13893181639) (lf 138005152948403) (lf 10469851164))) (node (node (node (lf 1138699) (lf 123158187999296) (lf 1138699) (lf 1138699)) (lf 1071953480082866342) (lf 16309248211) (lf 3547567)) (node (node (lf 14161436819) (lf 16912449642) (lf 14161436819) (lf 14161436819)) (lf 66524816023605) (lf 121510733389981) (lf 3408207)) (node (lf 1288047087694594062) (lf 7084401006900703232156) (lf 1630362445917470794) (lf 10469212176)) (node (lf 1324080283297005574) (lf 1908937) (lf 68727329415221) (lf 15369224222))) (node (node (node (lf 1155085) (lf 1876163) (lf 1155085) (lf 1155085)) (lf 106114751783085) (lf 1728711) (lf 3490079)) (node (lf 32437673631771) (lf 136902151184553) (lf 193520556802128) (lf 3473761)) (node (lf 35736342749201) (lf 106115489988768) (lf 1080994217999302828) (lf 16912449552)) (node (lf 7046897705) (lf 7315496973) (lf 2039929) (lf 14630469667))) (node (node (node (lf 25840603750407) (lf 131955220676686) (lf 25840603750407) (lf 25840603750407)) (lf 12148170899) (lf 1117015867118911640) (lf 3457327)) (node (lf 102814874558611) (lf 846779546229620890) (lf 958565) (lf 3506539)) (node (lf 106113677910169) (lf 696393) (lf 132507057660081) (lf 131951596797976)) (node (lf 102816082665643) (lf 1071971074416656582) (lf 2072701) (lf 16912769148))))) (node (node (node (node (node (lf 1138823) (lf 113261375242286) (lf 1138823) (lf 1138823)) (lf 837764100167843978) (lf 62127843434573) (lf 1711436585126035516)) (node (node (lf 113810124955787) (lf 14630559834) (lf 113810124955787) (lf 113810124955787)) (lf 16308920467) (lf 1558295504352788506) (lf 3309875)) (node (lf 102815008776339) (lf 1548349) (lf 16040927459) (lf 3342701)) (node (lf 123708011454621) (lf 1679561) (lf 1085498367650955440) (lf 10469269532))) (node (node (node (lf 4764917767) (lf 12483076154) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 132506252353741) (lf 3162371)) (node (node (lf 5570207763) (lf 16107044965) (lf 5570207763) (lf 5570207763)) (lf 12416622741) (lf 68725718605853) (lf 3195205)) (node (lf 103914654638235) (lf 139100906021045) (lf 66528037642281) (lf 3449251)) (node (lf 10773348927599370633250) (lf 1630343) (lf 138005018599603) (lf 10603487262))) (node (node (node (lf 5033385995) (lf 133053792796736) (lf 5033385995) (lf 5033385995)) (lf 35737416622125) (lf 6241820755) (lf 3457297)) (node (node (lf 17044108140563) (lf 138554706460786) (lf 17044108140563) (lf 17044108140563)) (lf 12416622745) (lf 123709890863261) (lf 3277139)) (node (lf 87971601793166) (lf 35738221944865) (lf 68727060930667) (lf 12885426192)) (node (lf 11745419399) (lf 58829174300683) (lf 136905641320629) (lf 138549069316126))) (node (node (node (lf 112711552966797) (lf 16241279043) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607917) (lf 1843401) (lf 3260709)) (node (lf 50029859659795) (lf 1414163272303001642) (lf 15101305041) (lf 3195235)) (node (lf 53328528777241) (lf 614467) (lf 1958095) (lf 95667712540696)) (node (lf 12416589993) (lf 14832771277) (lf 16712114409) (lf 1335397)))) (node (node (node (node (lf 1204363) (lf 15369355310) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 44535523123217) (lf 139105067180221)) (node (node (lf 113811198697607) (lf 133055537627226) (lf 113811198697607) (lf 113811198697607)) (lf 4094074931) (lf 990912328639266970) (lf 3473723)) (node (lf 120409073901723) (lf 68723839311931) (lf 15637995687) (lf 3457393)) (node (lf 1008911880453079192) (lf 1876173) (lf 7852679219) (lf 105563585773596))) (node (node (node (lf 13355835527) (lf 133053390143546) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417102) (lf 1728595) (lf 3260675)) (node (node (lf 3422773267) (lf 16643981413) (lf 3422773267) (lf 3422773267)) (lf 12349489318) (lf 123709890978005) (lf 3162439)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 16175145129) (lf 3391869)) (node (lf 1482921) (lf 7047094345) (lf 1126034063570518194) (lf 105563719991326))) (node (node (node (lf 10403045515) (lf 13826023502) (lf 10403045515) (lf 10403045515)) (lf 62125695688745) (lf 14832804051) (lf 3522841)) (node (lf 10330428900450345598996) (lf 16711688377) (lf 9298167940976811344076) (lf 3391835)) (node (lf 18144022470681) (lf 1441187618913386528) (lf 110016382146554406048989228) (lf 14630469648)) (node (lf 1384489) (lf 113813212455051) (lf 139104933028021) (lf 12483584058))) (node (node (node (lf 17043571204103) (lf 16912449603) (lf 17043571204103) (lf 17043571204103)) (lf 1080969475564880044) (lf 1646745) (lf 3211559)) (node (lf 50031738707987) (lf 103916399648939) (lf 1859683) (lf 3342691)) (node (lf 35736342700049) (lf 1663171) (lf 62129722695761) (lf 13087473688)) (node (lf 1400875) (lf 15906480269) (lf 16980599027) (lf 16107044899)))) (node (node (node (node (lf 1597587) (lf 136351119769646) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 62128917192781) (lf 139104127525053)) (node (node (lf 927837190347636870) (lf 15369764960) (lf 927837190347636870) (lf 927837190347636870)) (lf 7852204085) (lf 1810525) (lf 3375425)) (node (lf 8043492070650799079562) (lf 35738221912093) (lf 16040648871) (lf 3277173)) (node (lf 417827) (lf 43435608825863) (lf 7718199347) (lf 119857237147676))) (node (node (node (lf 40133852274697) (lf 13087801408) (lf 40133852274697) (lf 40133852274697)) (lf 131403519221927) (lf 16309199059) (lf 3416479)) (node (node (lf 12013707411) (lf 16107044970) (lf 12013707411) (lf 12013707411)) (lf 1458342) (lf 139103053766869) (lf 3162443)) (node (lf 1302559) (lf 139101174472861) (lf 9150666052578913616040) (lf 3539325)) (node (lf 1876149) (lf 15638012103) (lf 2007157) (lf 119857371365406))) (node (node (node (lf 13624369291) (lf 15033983072) (lf 13624369291) (lf 13624369291)) (lf 62126769446957) (lf 1745045) (lf 3359007)) (node (lf 12416393353) (lf 106115288703129) (lf 9298154428528259072156) (lf 3318163)) (node (lf 18144022437905) (lf 106115288670369) (lf 139104396091565) (lf 16107044880)) (node (lf 3825606697) (lf 981896882577490058) (lf 9298276040562678857908) (lf 1597603))) (node (node (node (lf 43433863553039) (lf 13825253454) (lf 43433863553039) (lf 43433863553039)) (lf 63225878437907) (lf 16711950537) (lf 3244331)) (node (lf 87421711769739) (lf 102816351084699) (lf 827491) (lf 3359083)) (node (lf 88521357631641) (lf 630851) (lf 1657386792259289136) (lf 10201374744)) (node (lf 58827026554891) (lf 1504246261309030414) (lf 16846315707) (lf 16643981347)))) (node (node (node (node (lf 1543626759) (lf 13087752250) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 132505178595533) (lf 1139548160517701820)) (node (node (lf 82209907429036952849072136) (lf 136354475212896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685058227) (lf 53332555816989) (lf 3506497)) (node (lf 33537051025421) (lf 106115557187757) (lf 130857454583974) (lf 3252619)) (node (lf 1466531) (lf 1646791) (lf 134706483716307) (lf 131951865233436))) (node (node (node (lf 1812045835) (lf 12885729344) (lf 1812045835) (lf 1812045835)) (lf 1071953480082866318) (lf 14698569875) (lf 3383707)) (node (node (lf 15944596496403) (lf 133057014022256) (lf 15944596496403) (lf 15944596496403)) (lf 35737953443865) (lf 139103053766813) (lf 3457359)) (node (lf 1288047087694561294) (lf 9298023808194401697964) (lf 1630362445917470762) (lf 10603446288)) (node (lf 11745435815) (lf 1663051) (lf 68727597867093) (lf 10604068894))) (node (node (node (lf 9887797121270329483274) (lf 868419) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030849709) (lf 1720518) (lf 3522847)) (node (lf 50029859676187) (lf 136902151184537) (lf 193520556802080) (lf 3490145)) (node (lf 53328528793617) (lf 106115221553312) (lf 1135037413527748780) (lf 85772107743256)) (node (lf 89464347826477860678582280) (lf 14027432139) (lf 8121131113) (lf 14631067738))) (node (node (node (lf 43432789794823) (lf 133054732320846) (lf 43432789794823) (lf 43432789794823)) (lf 16308936883) (lf 1794139) (lf 3506479)) (node (lf 120407060603027) (lf 1126003273486450858) (lf 1876195) (lf 3539307)) (node (lf 123705863954585) (lf 11953940565911115726914) (lf 132506789224625) (lf 133051108442136)) (node (lf 96218878664843) (lf 1071971074416656526) (lf 68726792364093) (lf 102266258800686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x232e3a882551015 0x20022a8c4fb0aa1 0x1d1a466c25504b6 0x2336466874304a6) (w 0xe4a467c41107e5 0x1ce432b48d18772 0x1a5a469c6970caf 0x234c1a748d58e72)) (q (w 0x2366076813a91af 0x1a7a350c63d0d41 0x236e32e83510c76 0x1c9246ec0db0601) (w 0x1c9e34d87258e4e 0xe4a46fc0ed1049 0x1ce433c48e188de 0x23960b084e291c7))) (q (q (w 0x4fc473c6570db1 0x1a2e39c868a91d3 0x106c39f48eb8db2 0x19a2477c7c111db) (w 0xdfc0d386ab0dae 0x23ce0ba84e291e3 0xac247ac8d50cf1 0x79429b48f78572)) (q (w 0x23e621e848c83cb 0x1004468c3df11a1 0x23f639c870a91f7 0x16d247fc3cf0725) (w 0x18f432f49018172 0x240e076813d0cbf 0x1c2a324c6e10c91 0x94c1a8490591c6)))) (q (q (q (w 0x223424f879e920f 0x19f4388865a9213 0x2436186879e9217 0x243e20d817109c5) (w 0x584488c0ed0279 0x23ee47d84029227 0x1eb448ac1f5045d 0x5743a849178f56)) (q (w 0xa2400c491982c2 0x1ca4341491b833e 0x1a0e0d382790cc2 0xd2a48ec3cf07f9) (w 0xaa42eb491f861e 0x161c1f485829243 0x149c2b949238c46 0x188c48e424f849e))) (q (q (w 0x249620f8392923b 0x2372493c90b0279 0x196c1a6813d060e 0x19f431f86390d2e) (w 0x87430d46798cf2 0x1a2c34b48dd8432 0x24ae0c081489253 0x16c2496c1c90a35)) (q (w 0x17c4312492f8b8a 0xd3c469813e9263 0x1cbc39886da9267 0x24de2b58624926b) (w 0x51249cc1450f55 0xcdc3e3493b82fe 0x1b8436f493d8f5e 0x13844a0c69f127f))))) (q (q (q (q (w 0x1afa4a2c34f1287 0x9a41af46bf8e22 0x1b0637086c0928f 0x239c27049498cfe) (w 0x1cbc39886989297 0x3fc0818018929b 0x254639c86cc929f 0x18ec34849538db2)) (q (w 0x255e398868c92ab 0x255436949598cb2 0x1f3c4a7882292ab 0x1f7c00c494f903e) (w 0x3f408087df90a6 0x1cb24a7c94f020a 0x21c400c495b92a2 0x1f4c00c495d8ffa))) (q (q (w 0x215c00c47d3906e 0x1f3c00c47e38fc6 0xe841fe47cf903e 0x1314260839292bf) (w 0x25860fa87be8983 0xcd430f822306b9 0x12ec1e6849292c7 0x119447049658be2)) (q (w 0x259e4a0834e91c3 0x8c433ec6390cf9 0xcf430d49698d3a 0x6d40db85030a0a) (w 0x21d4048880a92d7 0x25be20e839292db 0x25c600980170229 0x12323f4c7e90031)))) (q (q (q (w 0x18624b9c36f06e2 0x23444bac5030a0a 0x17c425984ed091a 0x25e61f4861892ef) (w 0x1a024bdc2cd01b1 0x9741ae46818c7a 0x25fe0e482b692fb 0xe4a4c0c5690c49)) (q (w 0x1cc439749838976 0x261e31d865c930b 0x25163d789450f71 0x19fa4c4c25d0371) (w 0x18ee32e82310c76 0x186a32ec6a506fd 0x6e24c5c5030a0a 0x19aa3fec8b50ffa))) (q (q (w 0x189231ac1a70c6a 0x17cc312466b8bf2 0x263e0838144931b 0xbfa4c4c2611311) (w 0x264618f8359042e 0x25ea4c9c5050b5d 0x144182497b82fa 0x265e47186d8932b)) (q (w 0x21c3e949998462 0x66c0cf82b69337 0x267e2aa8580933b 0x42c4d0c0850295) (w 0x266e4cd88389347 0x26961b6837108bd 0x211a4d3c0910295 0x13924d4c8490bb2)))))) (q (q (q (q (q (w 0x17142d744e5926a 0x26b64b4834e9357 0x1b644d7c7390d75 0x1b3a4d9c3f71363) (w 0x14ac46149b58e62 0x26e61d08400936f 0x10a442788790981 0x1afc32d49bb884a)) (q (w 0xd724dfc3f7137b 0x270e19a89c184ce 0x27160cd819f055d 0x10041fe80530125) (w 0x262414f82ae938f 0x12324c4c9c50392 0x15a428f49c587a6 0x72412149c98392))) (q (q (w 0xc3c18687a49397 0x1e84186882e939b 0x1e2c18d8818939f 0xdb41b9852093a3) (w 0x275646d813e93a7 0x1f2e3e588050031 0x26944cec99d0031 0x213c3ed801893af)) (q (w 0x13fc28285ac8fb7 0x276e12f892293b3 0x2776266833b0265 0x277e18e827b05fd) (w 0x278628085050bd9 0x278e1dc83bd0b0d 0x22124f2c6390e1d 0x279e3cc88a1094e)))) (q (q (q (w 0x100239cc7390ded 0x7d417549e9874a 0x9441a849eb8626 0x27be4b4835093db) (w 0x5124f8c9050ae5 0x79c13549f382ee 0x18144a6834c93eb 0x27e607a814493ef)) (q (w 0x157a4fdc2a50681 0xa9418049fd8a06 0x24a417449ff853a 0x1ca43134a01869a) (w 0x69c00286611407 0x281e087874e940b 0x8ca504c2450b09 0x23d41a74a0b83ea))) (q (q (w 0x189c0024a0d845e 0x1bdc2a046278c52 0x1bde4c2870c8c53 0x1f8a314c63f0c51) (w 0x85c103470d8212 0x2846398867a941f 0x24a41754a138d1a 0x205a50ac34d1253)) (q (w 0xe4a50bc83103ea 0x18f43494a198846 0x1a4e18987968c7b 0x52250dc68b0e59) (w 0x12b43004a1d811a 0x1aee47e86ba943f 0x18e638786390d39 0x260a387c57506a2))))) (q (q (q (q (w 0x27c411748fd896e 0x27c622a85d29307 0x1a3c510c7110df5 0x187c15586189447) (w 0x289e0fa8540944b 0x1504511ca2305d5 0x28ae39886f89453 0xbaa516c57d0ab9)) (q (w 0x18de31b83070d1a 0xb9a346c5450c3d 0x14b42c04a2f8c7a 0x2416482822e9463) (w 0x187a37cca110df1 0xdc424a4a1188b2 0x1ca43624a3386de 0x1ada51ac6a50d8b))) (q (q (w 0xf2435286b78e52 0x2443e54a3786fe 0x9443ab4a39811a 0x8ac1298a3b9026) (w 0x28ee4668a3a947b 0xac251fc5470c0d 0x187c4254a4184ea 0x291623083929487)) (q (w 0x1252523c45f0736 0x15d2524c5f5087a 0xe842014a4b8a8e 0x159c4af4a4d8ace) (w 0x293e258839292bf 0x117a528c3130f1d 0x114c1c94a538062 0x295e1f383b914ab)))) (q (q (q (w 0x266a52cc39b07f9 0x52a4cdc839011a 0x119c1c94a5b8212 0xe8c22f4a5d88c2) (w 0x297e0bd84ec8747 0x2822530c4770725 0x9d415b4a098a8a 0x29960d682e094c7)) (q (w 0x293a533c1f51035 0x6b41374a4f895e 0x10844b7426f84e2 0x158c21283fc84e3) (w 0x1dbc3b280188843 0x18fc39686068ecb 0x1450186a48c7f 0xdc01a86a586fe))) (q (q (w 0x33c06880c1017e 0xaac2eb40c182c6 0x10a41c940d18c2a 0x280e14282b692df) (w 0x29a615c85230bd9 0x29ae31182850609 0x188c536c31f0605 0xd7c10f835a94df)) (q (w 0x29ce183861e94e3 0x137a53ac4550c31 0xe3426a4a7792ce 0x106c27144d389a6) (w 0x29e6370871289ab 0x117a53dc4590b59 0x239c26f4a7d876a 0x12541f0849094ff))))))) (q (q (q (q (q (q (w 0x2e417881149503 0x17dc14285b485e3 0x2a1639886589507 0x1244246805707a9) (w 0x2a2618d834c950f 0x2a2e15185a30ba5 0x1b322afc3ed0abd 0x160a31fc4810c7e)) (q (w 0x26c426e4a8d84d2 0x14f2547c41107ea 0x14ac2c34a918a8e 0x2a560c1835a9527) (w 0xe4a367ca850d9d 0x298223cc47908ea 0x109c4b74a6188e6 0xf0c06f848492df))) (q (q (w 0x1604111855e950b 0x1c44368455f8b0e 0x150c24086fb8df6 0x2a6647384e2952f) (w 0x1d42098a9b827a 0x2a7e06e813a953b 0x1d7a550c5f70c49 0x1862551c73b02a2)) (q (w 0xe8422f4aa58bde 0x2aa624e8484954f 0x2aae200802d138d 0x2ab602b804f07fd) (w 0x120c557c95309bd 0x1b7e53c86de9563 0x16ba53cc2590ae5 0x149c53c4ab3850a)))) (q (q (q (w 0x2ad607d814694f3 0x2ade27189b107e5 0x15c255cc3070605 0x14bc28d4abb8822) (w 0x102c2714abd838a 0x2b062088812957f 0x1e2a561c33706b5 0xb4415a4ac5865a)) (q (w 0x2a52564c1c3158f 0x1ab41bf4acb8642 0x2b36043814a8d5b 0x2a22567c94d0c0d) (w 0xc4c3c54ad18d42 0x2b560a487aa95a7 0x137256bc31305d1 0x181a56cc5710dbe))) (q (q (w 0x1ffa397c7310e5e 0x2b6e183831305fe 0x4f256ec26906b1 0xc415a48e791ce) (w 0x2b86208857495bf 0x2b8e3c5817b0f55 0x2b963a1815f0f55 0x146a573c1e70569)) (q (w 0x2bae2998ae9838a 0x1372354c6a906fd 0xe942904aed8db2 0x14640f2852095df) (w 0x2bc616782b483cb 0x17145524af39002 0x2bde2f482b095eb 0x1d0a57cc0ed05d9))))) (q (q (q (q (w 0x10543a14afb82ea 0x2bfe076848495fb 0x16b2355c6ab06fd 0xa8c2eb4b0189de) (w 0x1382581c5ad0b6a 0x2c1e1fa8b059362 0x2c26209815f00ea 0x3b406f8ac50ffd)) (q (w 0x28d651a837e958b 0x1b4a4d9c9b309c5 0x114c24646d38dc2 0x1b3646a86cc8dc3) (w 0x125c24e86191031 0x2c2e2608aa491ab 0x1602586ca1b0c09 0x13c0a44b0f8a56))) (q (q (w 0x1d409e4b11828a 0x1d44df813c9627 0xa2e0cf828a937f 0x17522e9c5050ba5) (w 0x68427945d58a0a 0x11161b8844489e7 0x812103c19d040d 0x14142e84205833a)) (q (w 0x248628289208ba3 0xf5a2ebc5050bad 0x140c2ae43d786de 0xf561b783d48abb) (w 0x14da468c36f11a1 0x140c2ad45378a02 0x28ee1a28a3a8ab7 0x27c251cc0871471)))) (q (q (q (w 0x67450749f18a0a 0x2a2e2828a8a941f 0xe62068c45901a1 0xd9c1e5439986ca) (w 0xf261b383c88797 0x170a294c4f90a51 0x65c13c45c389fa 0x154e27d855284f3)) (q (w 0x10ca2a7c4fb0a9d 0x6540fd443386d2 0x6f60c981bc83f7 0x2772278c19909e1) (w 0x140c51649dd80ce 0x1a0e0cb8682945b 0x295a4c4c3531311 0x26945234b15934a))) (q (q (w 0x18c63188004948f 0x12319c6330009 0x18b4002462b8c56 0x1631780048c5b) (w 0x69a317c661034d 0x19940d346618cc6 0x199633381a68cc7 0x77a0d3c669034d)) (q (w 0x1a9c1bf41df8cea 0x199e38e85da86ff 0x176a334c7210bb5 0x1cc432945db8e46) (w 0x191e38886468ca7 0x193a325c6a30c95 0x1a8c32a464f8d46 0x19d639486e48cab)))))) (q (q (q (q (q (w 0x19b2351c7290d5d 0x1cac373466d8e52 0x190e39586428d4f 0x1982315c72b0c55) (w 0x1cac1bf46618e56 0x1abe38f86e886ff 0x198a316c71f0c59 0x1c7c35446638e3e)) (q (w 0x1b9638486ea8d53 0x12373c7090e09 0x1c2433240058e12 0x1ace36b86b28ccb) (w 0x18c2364c6d70d91 0x1b5c35546318dae 0x19ce34a86728d57 0x18ca344c6950d11))) (q (q (w 0x66c00c46338d2a 0x6ae0d580188337 0x620d0c1a10031 0x67c00c419d833a) (w 0x6a60d48018833f 0x6234ac7d50031 0x1ea400c46d78fce 0x1bae3fa80188dd3)) (q (w 0x62382c7f10031 0x1fe400c47098f12 0x1c763f680188e23 0x6e200cc7410031) (w 0x440dc400b8016 0x5600a81b88023 0x13c20dcc7d70371 0x1fa2278c4f706d6)))) (q (q (q (w 0x13fc279471f90ba 0x1c862288a8a89e7 0x682068c50501a1 0xd8c34a41a186e6) (w 0x1b5e42d86d68d2b 0x28b20dcc85d0371 0x1ecc374472387d2 0x1bae43486ea8dd3)) (q (w 0x1c22382c8650e09 0x21b438847098f26 0x1c76430871c8e23 0x2a7200cc74b0031) (w 0xe9c0cf472982be 0x26d435e472b817a 0x1d060718ad68e63 0x67a3a5c5ef0c49))) (q (q (w 0xd323c4c0110016 0x1b2434347a9861a 0x1812364c2790866 0x1f5624b84c715a6) (w 0x8123ebc0550409 0x1f9e18283010432 0x15023f4c00f0176 0x18e42ba47ed85ca)) (q (w 0x1fd60dd82b48fe3 0x16d23fcc44f14f5 0x4f242dc5af08a2 0x21861fc885d937a) (w 0x26f603680db028d 0x1eaa516c5610c49 0x14c1eb4a7b827a 0x2912545c40107fa))))) (q (q (q (q (w 0x27f2522c805101e 0x2a762c085870446 0x1572569c6cf090d 0x18d256bc61d044a) (w 0x256c2424b178632 0xc4c25380e30c0e 0x2c6e03681489633 0x1bf43608b1d87ea)) (q (w 0x2c860e6819a963f 0x2c8e1878639069d 0x2c02592c4a71509 0x121c29e8b01885e) (w 0xe5427781e4964f 0x26bc39c83f30a7a 0x101446685750e16 0x2cae51688129653))) (q (q (w 0x233416184150e1d 0x20040c287670e86 0x2b3c1a7470f829a 0x7bc1428ada959f) (w 0x13bc5484adb8c0e 0x2cbe06d8144965b 0x13bc2da4b31890a 0x36c0f78a6a9667)) (q (w 0x197c515813d0a82 0x55c1fa86c30d7a 0x240c3614b3580ea 0x55c59a83f50ffe) (w 0x1d9c57e874300ea 0xf0c409854708d6 0x812481c6251022 0x28845964b3580a2)))) (q (q (q (w 0x1fc63f8834e965b 0x1d0c466831b082a 0x2cde0a681811002 0x28843968adb0a81) (w 0x2cdc59886d112a2 0x151c2538b190ffe 0x1eac40883c31026 0x1cc42434adb9206)) (q (w 0x117c036842f07ea 0x3d43e583a70292 0x5ec0a280db01ee 0x1eac56d878b15fa) (w 0x20441e188131206 0x2b6e2b386249207 0x201a481c903100e 0x2bf61df83c312be))) (q (q (w 0x1f2a481ca2d1205 0x2cc600880150016 0x9d459bc42f0b61 0xbfc2ac87d69673) (w 0x2cee262861f0602 0x1d442ec85d07e9 0x46259fcac5167b 0x51458880970012)) (q (w 0x58c59f87ab0292 0x11fc19183370f16 0x2c725a0c8070e86 0x2cfc34b87ab135e) (w 0x2004466816f069e 0x11ac27587671682 0x204c40383070786 0x109c20e87430c3e)))))))) (q (q (q (q (q (q (q (w 0x1314408840507d2 0x13ae52289031032 0x2c7603a841510b9 0x37c56d88071656) (w 0x61c3d587430f16 0x13b40a68afd0302 0x14943524b3f898a 0x1ec00f80c7088e)) (q (w 0x4ec24284870bca 0x195c4a88725027a 0x2b141a686970d36 0x2c2c30f85b7060e) (w 0x200c406880f100a 0x206426283d90f92 0x1a961618a451206 0x1a5c4a88739164d))) (q (q (w 0x15141838613069a 0x2c9e1428b3a958b 0x2cce13a842f1665 0x1ce417484870a7a) (w 0xd3434b868b12a2 0x2b1459387ff061a 0x1514387878b01be 0x18942b388070d4a)) (q (w 0xb0c276814d15fa 0x205c4088b3f1002 0x1314275846b0ece 0x204c4818819148a) (w 0x10bc06d84868d4b 0xe54036845f0296 0x201c20a83f307ea 0x26bc4a886250ace)))) (q (q (q (w 0x1d0c46683510d2e 0x2bf440986a50f56 0x200416184ed029a 0x1d9c40b8811167e) (w 0x291426284eb08d6 0x1792352c9031032 0xc1c291834d0e4e 0x2c2c30f85810b6e)) (q (w 0xb0c35285610aaa 0x5343b38b3f1002 0x205c27584ed08d6 0x1314408880f100a) (w 0x11a452289031032 0x1a9657e881089d7 0x77a393ca4507ce 0x33415b86830376))) (q (q (w 0x58c06081230156 0x1d0c2f0846b0ece 0x9140fc82750b82 0xbac17487d50a46) (w 0x18f4396855f0b0a 0x2544409864f0caa 0x12142a485470daa 0x203440787271632)) (q (w 0xf642c587c91006 0x125c40b86231022 0xc4c07183e707da 0x17dc3ff84c70f16) (w 0x13ac52285ef1032 0x3360ab8b1c8183 0x13bc04b802f03c9 0x5240a28a9101ee))))) (q (q (q (q (w 0x3b406641df963e 0x11ac3b381df0f56 0x2ca458c878b030e 0x204c40385470786) (w 0x1014213841d0e86 0x188c4088a45101e 0x17dc3ff85ef1032 0x109e35281df89d6)) (q (w 0x161417483571481 0x151c36a88130c7a 0xc4c58c84850a8a 0x1eac3c580ed094e) (w 0x4f2327c181030e 0x1d0c3d5800500de 0x1e2c219817b0d8e 0x7e425084a70166))) (q (q (w 0xbac1748485090e 0x1be0a687c91006 0x1bc07680e315c5 0x1a5c32b868b12a2) (w 0x200418782c3069a 0x109c23587670c9e 0x3040ef84ed029a 0x188c408858b102e)) (q (w 0x17dc3ff85ef1032 0xa1c158406f89d6 0x1be234806e8183 0x23da0efc52b0abd) (w 0x914567442784ea 0x14ac2c085870a8a 0x13ae2a38b188943 0x12c4327c5f511f1)))) (q (q (q (w 0x28ac29e46a587be 0x1f56191861e8e4f 0x291403786a51011 0x201c0668b2a8d4b) (w 0x123406d83bf079a 0x1eac3b3843d1502 0x17d40c081890e86 0x1e2a481c4b109da)) (q (w 0x2a4438786ff15a2 0x1c3e400814d0a8e 0x15842c0850908bd 0x2c0c277870f1026) (w 0x205c408880f1032 0xe542b783f28e1f 0x16d4277845f0a7a 0xe9c3e5456f85e2))) (q (q (w 0x1602562c10908be 0x15bc4098acf8ac2 0x1c942f28523158a 0x1a5c34d89af0e72) (w 0x16dc1838127069a 0x201c3878b0b0c3e 0xefc1e883cd07c6 0x1d9c540848d0586)) (q (w 0x240c400846b087a 0x203c40284ed029a 0x12c42fa838d1022 0x205c522806f1012) (w 0x117a037c4690d4a 0xe9c22f456f8882 0x914183835c8bcb 0x1a961ca83f28d37)))))) (q (q (q (q (q (w 0x1af2387c5630c49 0xf0c31f47258e4e 0x176440b463f8a8e 0x120a481c8150e4f) (w 0x291630287410b22 0x2b1609d88d30699 0x15c2568c5d91029 0x522571c6190a8a)) (q (w 0x87c1364b1f82fe 0x1f2a593c35f06b6 0xd72594c10d0212 0x15c259dc267063e) (w 0x2b5c30c4b3f8a8e 0x124a5a1c5cd1683 0x12325a2c3bf01b6 0x38c5224b47877e))) (q (q (w 0x18e42bb4a45894e 0x129c2414b4986a2 0xb2c1364b4b81be 0x2d3e15585d2969b) (w 0xd725a8c2cd1529 0x2d40624b53848a 0x2d5609a80b58262 0x117a5abc39508bd)) (q (w 0x2d3c30f4b59805e 0x2b5c46a4b4f8c32 0x203c1c985c9092e 0xb341ad4ad7900a) (w 0x56c4008767066e 0x2bec1a74b5b82c2 0x154a5aec583048a 0x23ca5afc53d041e)))) (q (q (q (w 0x2d7434f8743127e 0x2cc64078b3091e7 0x14bc2c0840511e5 0xcdc19d88011662) (w 0x235430f85cb060e 0x1e2c24b85610aaa 0x5b453b48f3893e 0x28d651a843296bb)) (q (w 0xe625b0c3c30901 0xfd44678b638046 0x24fc26e4b658822 0x8c31986b496cf) (w 0x132c266839296d3 0x2dae35086c28997 0x2d8e1fa8b6307e5 0xe545b6c42f08bd))) (q (q (w 0x2dc64678b6f8902 0x25444d788110786 0x202c20884dd0db2 0x18d43834b739026) (w 0x2d94278872496eb 0xdfc35586b10dda 0x1b45ad8ad48e4b 0x26bc49f83f509c6)) (q (w 0x14942b8870b0e26 0x151440883c30e4a 0x206440b8803101a 0x2ada56ac8130822) (w 0x7145634b5b8786 0x187c2e5833b1662 0xe3423e8ad511aa 0x1e2c393881515ae))))) (q (q (q (q (w 0x125c24d8499093e 0x2064403880b16e6 0x29d62298a7491ab 0x23564048a2d11a9) (w 0xd3253aca75169d 0x17bc5684ac782e6 0x235640b881911aa 0x1462568c5470c01)) (q (w 0x2b561cf85610a5a 0x160a56bc39f0a31 0x2d8a5b2c5850776 0x1b1c358843306fa) (w 0x8c05880050c56 0xfd424284810086 0x1b644d7895107e6 0x9fc158402389ba))) (q (q (w 0x2dde209874296e7 0x20441e18b798046 0x2dee39387c91006 0x11545bec4370b59) (w 0x17bc2e48b7c96ff 0x12743a5881896fb 0x1c9c40a856116f6 0x203439288109703)) (q (w 0x172c2d74b839006 0x2e1e1e18810970b 0x2e0e2a283a91706 0x24fc271814d11a9) (w 0x1c9429285710e26 0x15145c188110786 0x136c1f88803101a 0x126424d872708fe)))) (q (q (q (w 0x104440b8b7b093a 0x2d8a292cb811026 0x2bec1e184e31362 0xea419b88011022) (w 0xea41bf86b10c3e 0x10442f78803101a 0x23341a746b19026 0x138c40086e30d42)) (q (w 0x187c0a68307066e 0x125c23f84db11aa 0x127c3c5849d1032 0x204c20885250d62) (w 0x20643c585ef1702 0x126c24e8499093e 0x1c9c40a8b7b092e 0x5ac3a1452587e2))) (q (q (w 0x1c9608187ca8d63 0x23562468493087e 0x2ca43d587290e85 0x10f424880db0bca) (w 0x205c2ec88150bea 0x2dee2928809092e 0x28b25c0c6350de9 0x24d426f4b838bea)) (q (w 0x137a5c5c6051713 0x20525c6c34d1282 0x18025c7c5d91706 0x20442a385710bbe) (w 0x1b7436d89e5130a 0x2e3c409841109ba 0x1494404881716f6 0xefc352845e971f))))))) (q (q (q (q (q (q (w 0x29f447e4b91891a 0x137436c89af1722 0x20645c188130822 0x20542fa843d171e) (w 0x205c40788050bb2 0x14965bd85251012 0x2cc25bdc1cd056d 0xedc28d4b8f8546)) (q (w 0xcac10243b78a42 0x29ac5504b91860a 0x2e4e191830294d7 0x175a5cac30d16b9) (w 0x4041814b978556 0x2e6e05c82b09733 0x14625cec96f09d9 0x12125cfc523072a))) (q (q (w 0x2f43f44ba18fda 0x2e8e2308b9c8fd3 0xe1c2b0852d1539 0x2e9e233806e974b) (w 0x1496292880b1206 0x1c6a5d4c285055d 0x12e41c94bab8c6a 0x16dc2f644b9897a)) (q (w 0xd3430282b9175b 0x1b8c36d86a1130a 0x14ac250840509c2 0x122c2f28b288943) (w 0x24e60a68938975f 0x2ec61fa86bb0ae9 0xefc0bc806d119a 0x3ec24981450296)))) (q (q (q (w 0x2ed616783589767 0x91418389d11002 0x27944c285750c0e 0x12b427086dd0db6) (w 0x10442a38bb30f16 0x20442928a2d1026 0x2ece3d588091032 0xf8c5dbc45d091d)) (q (w 0x14ac28c8581153a 0x2eda5dcc4f30c46 0x2ca40a5809700a6 0x14ac28d85190062) (w 0x2014279852507e2 0xc3c3f84bb78c46 0x2eee0bc8801119a 0xc4c27089350c0d))) (q (q (w 0x2eec0a24935895a 0x151c49a878b01f6 0x202c5db88130822 0x17e43ff88191022) (w 0x1eac40588091766 0x2ca40168af29767 0x14940a2814915f6 0x20245d9814d0f56)) (q (w 0x155430c4af39016 0x2ece2088b2a95f7 0xa741454bb78be2 0x7345ddc2b7056a) (w 0x1afc36e84e2977b 0xefc0368bbf87ea 0x2ef25e0c4930296 0x2ca60878b290212))))) (q (q (q (q (w 0x2edc40485f11782 0x2ca40a24bb79012 0x2bcc5db814d0f56 0x2bce40487ab1016) (w 0x204c594c56103bd 0x203c2028411176f 0x24d425c878a9783 0xf1c29481fb0752)) (q (w 0x2a4429f86f50cee 0x16f42c686350cc6 0x180430381d90422 0x20142a385710aea) (w 0x1ce43e4880d101e 0x261436e89e50db2 0x7ee24b84e10db6 0x77e2b08b1503bd))) (q (q (w 0x204c0fd8baf1271 0x17744078bc103be 0x206440887ab0a4a 0x23f4236852483bf) (w 0x203c4028af303be 0x77e404880b102a 0x1d9a33bc44d11a1 0x2bce0ad893988e2)) (q (w 0x2ebe23684630725 0x2b5a5e1c5310a31 0xb7c1af4ad78a62 0x2f1e187834c978b) (w 0x12425e4c50f0569 0x1f2c21f8bcb81fe 0x1c9246ac8d507a2 0x2ee43c5872581fe)))) (q (q (q (w 0x138c26f8405095a 0xd3a5dcc819100a 0x2e3c1584bcd861e 0x200416782670bda) (w 0x2ee437186a1179a 0x17e449187ff048a 0x1d9c0ad8aeb145a 0x14645d78471074e)) (q (w 0x206440785610a56 0x2e3e40284f30a4a 0xe5422e8b47156d 0x2ee616785ec968f) (w 0x18044e885b71002 0x23543c584ad0c0e 0x148c5a3851d039a 0x27944c28571175e))) (q (q (w 0x201427186dd0db6 0x10442928819101e 0x2bce579852493a3 0x2adc1df8725091d) (w 0x14641ca845d074e 0x15c449a85230f16 0x188c2fc89e50ffe 0x2bcc27189d10dba)) (q (w 0x2e3c40984110a8e 0x2064408880509e6 0x1c960ef880b1012 0x28124e8c5f11459) (w 0xba4146807f04ee 0x197c31e834d027a 0x23442c042778d42 0x2ebc231848d0aaa)))))) (q (q (q (q (q (w 0x1584295851908ba 0x2bcc27148d18be2 0x179c5714af38822 0xb242f64ae38a46) (w 0x7e413b4b8f8b9e 0x374175834f04b2 0xcd419588010ffe 0x8242ac861f060e)) (q (w 0x23543c58b8f1662 0x2b8c28e81cd038a 0x11c43b3815b168e 0x1a8431e89e5175e) (w 0x104457986e30dba 0x203c40288d11026 0x14943e48803101a 0x202440a87250be2))) (q (q (w 0x201427981df1016 0x7ec5db42779022 0x2f04238876702b6 0x206440885250bba) (w 0x2054402880f14ae 0x1c9625d8bae83f7 0x203c402827703f6 0x77c40588090a4a)) (q (w 0x7ee291851883bf 0x77e292846903bd 0x187a13bc283056d 0x2c8c2bb48d18676) (w 0xce419d8b3091ab 0x146420286a495c7 0x117a352c5610b02 0x2dbc1f94af39792)))) (q (q (q (w 0x137436c89af12a2 0x29da5dbc49d1647 0x2e1c5db4bc1861e 0x2ede0ef8b7796ee) (w 0x1d0a591c4111645 0x15c4389893f121e 0x1e2c57186210a8a 0x10445918497093e)) (q (w 0x179c29585331026 0x2edc40c81df0a46 0x149423887671016 0x1eac07a80c49793) (w 0x5340ad8131026a 0x2cc45718ab700ce 0x1d9c28c8aeb072a 0xe5455b4bcf971e))) (q (q (w 0x20040e281730a3a 0xad25e8c33715c6 0x17a45988bd3838a 0x2f4430f861d0ab2) (w 0x127c3c58bcf0c46 0x20144078baf092e 0x2e3c238876708c6 0x26bc2aa86a4979f)) (q (w 0x137459186d91026 0x20144078baf179e 0x204c2b0899e8d4b 0x13cc35284050822) (w 0x2edc40c81df1792 0x203c2928baf1016 0x254c24246a5900a 0x77c5c386a4933f))))) (q (q (q (q (w 0x16ba0efc52508d2 0x14ac56046a595ee 0x8e3e488030046 0x1044560c54715b1) (w 0x1f244018b7895ef 0x1282591c1df0b16 0xee45d24b79861e 0x202c5bb8818970f)) (q (w 0x1874571878a96ef 0x8c2998497093e 0x2ede4a084e28047 0x10444008173069a) (w 0x1e2c4098307066e 0x125c24f88f30c3a 0x8c2f68b230572 0x20145d784710ece))) (q (q (w 0x20441e1858b101e 0x77c2f785250b8a 0x1382011c80b16ee 0xdf429448f38dbe) (w 0x198438b86f30b86 0xa641bec2110cca 0x15d4300860703b2 0x1b7436d89e5130a)) (q (w 0x10442a38af709ba 0xf8c24647178b16 0x1c5c5954af787da 0x20442ee87c9101a) (w 0x1c5e0ef85f50a4a 0x2064591c4bb15e9 0x10f45d78af70e2e 0x17d4292880f100a)))) (q (q (q (w 0x8c404880b03be 0x2ecc5a3845e8e2f 0x1d9c07d87ab02b6 0x17d421e84710922) (w 0x2d1e11081349657 0x20642568b2b0f15 0x2024405852503be 0x2cae38b84970046)) (q (w 0x17d421e8af7175d 0x125c5958af516ef 0x149440788050e2e 0x8e0ef80231012) (w 0x2cfa38bc2850601 0x2ddc5914b2b8822 0x155c30d4b23975e 0x2ece18f835896ef))) (q (q (w 0x120a5e4c6c307ed 0x11dc03741398272 0x8e29281df0046 0x1f2a0efc3131489) (w 0x73455382b1017a 0x188c1d0891d0a42 0x2b6c40284f308ef 0x204a292c023100e)) (q (w 0x1494202841f1582 0x201c4078805175e 0x17ac29188190046 0x1462292c80b1022) (w 0x1d0a48ec5670742 0x24744034a4582e2 0x149440284f30046 0xf841f186188a4b))))))))) (q (q (q (q (q (q (q (q (w 0x2ac223bc95f08ee 0x1ffc07182e90b2e 0x5c42f9863d0f16 0x1864371830715c6) (w 0xfa426e86210e86 0x13cc23b840514ae 0x202c01188070a66 0x203c5d788150a4a)) (q (w 0x17ac2388767100a 0x13cc48e4ac18bce 0x201c5608bcf900a 0x25e44af4ac18046) (w 0x2f3c25d83cd0bce 0x17c44078805175e 0x1b451c8a7a92f3 0x2b044bc880894f7))) (q (q (w 0x14962928023100e 0xf2e32e86b70795 0x148c2958b3f1025 0x25e65a183928d6f) (w 0x15d253dc0db14f5 0x14944814ac18dbe 0xffe02883fe8a4b 0xf341c98435154d)) (q (w 0x203c402895f077a 0xefc5b684809207 0x96431a4b4387fa 0x36c09e425984ae) (w 0x2f46146868296db 0x2bf420286b71771 0x202418788011742 0x151c2fb85f50ffe)))) (q (q (q (w 0x2a4458084808d6f 0x15d40ec837c9603 0x20220ecc2990ae2 0xefc5d78b01079a) (w 0x20140ec840512be 0x162c3e4880d101e 0x1b6439c8951102e 0x16dc30386dd13ca)) (q (w 0x151c36d89850c02 0x1ce44a888170d6e 0x181c36e89e50db2 0x1b6c4c286010b6e) (w 0x8c40388110a8e 0xb3c1ad41d99032 0x1aac38c85c28533 0x205c522893886fb))) (q (q (w 0x149440581d909be 0x17bc56d41d99026 0x14940ec8023100e 0x2b642028afc83b3) (w 0x180430385df1742 0x1b6c4a88739130a 0x79235bc5470db2 0x2d0c23786d1165a)) (q (w 0x2914202876715fa 0xe8435b84df09ba 0x204c0118807101e 0x1ffc40488110bba) (w 0x189431185f70bea 0x202c29281d91032 0x1d2c01188070ace 0x8c40385670a4a))))) (q (q (q (q (w 0x1ade5d585c283b3 0x14ac4af83e30b01 0x286238cc41f0ac6 0x108c52c47c9883e) (w 0x20361d08a8a8fff 0x1d0c36d815f09bd 0x120451c89b50f56 0x2024553842f0882)) (q (w 0x257c47d83bf079a 0xe3440788050742 0x7642b185251016 0x2a9a49cc023100e) (w 0x158c4068a19887a 0x201c0ec85251272 0x10dc55349398046 0x107e20f84230726))) (q (q (w 0x149440788051272 0x766011880703b2 0xd72211c39b1515 0x14bc546452582f2) (w 0x15c436f84e29273 0x148c48184050ae3 0x14ac48e4a59923a 0x2bf62ec881715b3)) (q (w 0x201a1e4c3c90a79 0x296257ec02315fa 0x201440884f30a8e 0x12744048023100e) (w 0x2064409880b03b2 0x20442798afc9023 0x150a408c815100a 0xe8c3e541f983f2)))) (q (q (q (w 0x10f44e2849101fe 0x201c256878b092e 0x202440885f50046 0x202c0ec8819093a) (w 0x20460e68aee8f97 0x204e2fa84431795 0xe960e683a50a3d 0x13cc31083e908ed)) (q (w 0x17ac2f3853315c6 0x176440b8bcf175e 0x11de40a880f100a 0x2a9a52cc44d0889) (w 0x11dc4034ae38176 0x1f2c23bc4970046 0x764404849f0f16 0xef40f24aef9016))) (q (q (w 0x15545a74afd8a32 0x29ec2014b01871a 0x10fc1c983cd12ca 0x203c4028aa7086a) (w 0xeec54c83a10ace 0x13cc48e8903080a 0x1f2c577880b100a 0x2f0a402c023100e)) (q (w 0x20121cec567073a 0x17b23e5c7cb0e96 0x1572402c53305a6 0x159c3e5480f871a) (w 0x15da3e5c023100e 0x106c26a89038dbe 0x1764238881692cb 0x1f2c5228767102a)))))) (q (q (q (q (q (w 0x2ad43d54a459016 0x28e45724a7b82be 0x1d0c0a68a7a9473 0x1e2c40987cb1472) (w 0x20245228497095a 0x202c0ec8819093a 0x9b251cc023100e 0xcdc54a835d05b6)) (q (w 0x5d43b3880112c6 0x28e216dc74302e2 0x202424f878b08ee 0x28e223bc80b03b2) (w 0x28e449884770e96 0x1ac416d878a88ef 0x28e423b86230ac6 0x76424b87cb029a))) (q (q (w 0x8e01188071016 0xc020eccba71029 0x11a439342db9236 0x8e01181d90046) (w 0xaba0ecc95505d5 0x15545d7447784ea 0x1c9e23384c08d63 0x14623a1caab0a41)) (q (w 0x179c2c0478b8a56 0x186a3e5c5550c32 0x11542ea48078446 0x2b0426a49558bda) (w 0xaac2f64a398836 0x12b40b58b8a948b 0x2ad648184e294f7 0x1aa560c1ef0a7d)))) (q (q (q (w 0x38c241406b87ca 0x2b9624e8bc087cb 0x2f32577c2030605 0x181a596c49d1286) (w 0x18e45254b438626 0x2e9e47a822e9743 0x2eae07280e90c65 0x2ee615e83150699)) (q (w 0xc541a682970c09 0x91c125862e852f 0xc3c4948bcc9783 0x39c07586309787) (w 0x131c261839281cf 0x2f3e2fb8a2c9797 0xd325eac49f1729 0x69a5ebc3090576))) (q (q (w 0xc125ecc2470496 0xc0a5edc303053e 0xf8c52e4bdd820a 0x7ee27781fa97bf) (w 0x2f860ba82511659 0x267e076899f09b9 0x90a5f1c5090b01 0x137a507c241141e)) (q (w 0xf7c1eb4be5892e 0x2f9e4a9848087af 0xcbc1ad4be989be 0x2fb60e0823c97d7) (w 0x8ba5f7c21f0b09 0x38c4f54bf184aa 0x2fd606f813c97e7 0xee06b81eb0075))))) (q (q (q (q (w 0x28fa06bc16b0f09 0x7ae18989eb1436 0x286e2f888fd0921 0x123a5fbc5f50b69) (w 0xff42018a57009e 0x139451f4bf987a6 0x15142ba44e58836 0x288e511854297f7)) (q (w 0x24961fe87ff1249 0x241652581f51209 0xd0a5fec929069d 0xb541584bff853e) (w 0x240622089009803 0x283a1ebc3d70801 0x1002601c24300aa 0x10f42da46778cee))) (q (q (w 0x8361068a04980b 0xf52502c0d508f9 0x2f32603c4951502 0xad25d0c25b1742) (w 0x5cc3b94c098392 0x303650982ea9817 0xd3a607c1f51131 0xe8a608c30d02d2)) (q (w 0x4343864c13889a 0x17e460788248e1b 0x27a62b389e8982b 0x1502509ca1305cd) (w 0xe842904c178df2 0x306e52c845e9833 0x1342479c8f31495 0x307630e861b07da)))) (q (q (q (w 0x1d1260fc4ad03d5 0x27844584c2184aa 0x3096340822c9847 0x309e27f85011239) (w 0xe845268677154d 0x113422e88fa8cef 0x23d647a822c9853 0x150a615c2671765)) (q (w 0x191402f4c2d877e 0xc4c3cf405f8c5a 0x874113805a8c8b 0x284e5098232985f) (w 0x30c6016802f0a41 0x108a619c5f90605 0x2f32211c3870772 0x12fc2494c3584a2))) (q (q (w 0xc0261bc5f101f6 0x88c2ae4b919722 0x30ee1ac861b1873 0x8b417381bb08ed) (w 0x146a61ec6810c7a 0x2344f44c3f8a56 0x31062ac861e93d3 0x42621c1bb14c5)) (q (w 0x19bc0de4c458452 0x2fc0914c478c56 0x171455940bf81c2 0x94c4c14c498be6) (w 0x1dc041873e9307 0x1ed4039874c9897 0x10542bb4c4d9896 0x15c62088570989f))))))) (q (q (q (q (q (q (w 0x1d1a5dfc411177d 0x314641e87af02be 0x512629c43d0b59 0x3743ca4c5581f2) (w 0x1e7a62bc8210f6a 0x316641687c101ba 0x17b262dc4ad09bd 0x10441fa4c5d83ce)) (q (w 0x3186129883898bf 0x318e41c80830f5d 0x1baa3eac5f30fa9 0x319645680110016) (w 0x319e130825d0f11 0x20a4008800b0f9d 0x31ae045814898d3 0x1cc6242873107e9))) (q (q (w 0x8f2275c3c309d5 0x44005819d0336 0x546344c6d8372 0x31b600a8c6c98d3) (w 0x31be245844f0889 0x1ef400580110dd1 0x292c35d83f498e3 0x31c2639c4150786)) (q (w 0x1f4a638c7bd002a 0x21040058011002a 0x16bc42d892098eb 0x31e604587d298ef) (w 0x27f263dc5650479 0x27f62c1858707d2 0x31e263ec1070295 0x22c0ce4c79810a)))) (q (q (q (w 0x31ec2b2824103fe 0x42c3e94c7f84be 0xf0c5834c81820e 0xbfa642c4131907) (w 0x78c11e4c87854a 0xe542904c8983ce 0x2a0404883d49917 0x28442e94c8d892a)) (q (w 0xfb42b2855c9423 0x237430e861b040a 0x159410248dd8c46 0x116430f821d0aba) (w 0x323e46e8623071a 0x124a648c0b9056d 0x325624b8c938bf2 0x1742643c29d190d))) (q (q (w 0x106c43e45d19422 0x127c3d24a118826 0x41c3f14c97893a 0x46264cc8250216) (w 0x11a41704c9b887a 0x25a64fc191193b 0x113423e4ca18392 0xf5424785fa9947)) (q (w 0x329e2b089e2994b 0xce019846d0075 0x13c201dc9af07e9 0xfca377c6350dde) (w 0xf0c1fa4ca98786 0x13b41f581349957 0x21400c4cad898e 0x29645294caf8116))))) (q (q (q (q (w 0x32ce045814a9963 0x67421f8c8d14b5 0x43c2fc8a331966 0x71c15b4a5b8406) (w 0xb6416e800a991b 0x32de2f5891c996b 0x179265cc4390725 0x43c4eb8cbb94b2)) (q (w 0x43c6194cbd8216 0x32fe017814a9867 0x11f2660c0970295 0x224a661c387071a) (w 0x325e64b8797095a 0x1872662c5b91171 0x114c2684cc788a6 0x51c02883029993))) (q (q (w 0x17dc60d4ccb8216 0x33362e2861a9837 0x90a667c31d06b5 0x157217dc62505f6) (w 0x16dc59b4cd187da 0xe1c1c484d6966f 0x279e64b89e689af 0x1efa64bc2dd06bd)) (q (w 0x334430e4cd38a8e 0x28e266ac61b19a3 0x72c1204cd782e2 0x13cc28d4cd99862) (w 0x31c266ec5f719b7 0x134266fc26304be 0x132c1f384c111fa 0xe342154ce188b2)))) (q (q (q (w 0x339620884e099c7 0x32241208051040d 0x339e0f381e3035a 0xd625eec32d17b9) (w 0x25bc5d24ce98646 0x31c2675c3890702 0x16042c3855703c2 0x78c0f0836099db)) (q (w 0x155c1338b6486c3 0x1ebc49e836118e2 0x5340b581750f0a 0x1a8c31743618bfa) (w 0x76c00e83990526 0x27c1fb8351069e 0x238c32486c10d2e 0x1ed462682310cfe))) (q (q (w 0x14b467684050f92 0x1ef43d983890752 0x1cfc0dd87bb0f4e 0x1584518401d8ac2) (w 0x743d741db8aae 0x91412f82670f56 0x158428f8b6506c2 0x76c1dd83b30e7e)) (q (w 0x762ab82090366 0xd8630d8ce10c3d 0xa5405385970d05 0xd3409182e903ae) (w 0x1a8432a863d1562 0x38c27089450dc6 0x1ee40b687bb093e 0xf7c1c942958f5e)))))) (q (q (q (q (q (w 0xece21e85c9091a 0xeee29585610b05 0x1eda324c5d90f8a 0xecc4b78295852a) (w 0xc1c20286150b92 0xece3d987bd06c2 0x186458588fd0529 0x1e1432487c30766)) (q (w 0xcec10f83350f5a 0x10141b083070656 0x155c10487bd0f66 0xd862b08584852b) (w 0xece14a8557043e 0x1efc3da8c4d1909 0x1eac3d7895f02d2 0x161412f82670e7e))) (q (q (w 0x1edc3c2856107c2 0x23f426583930f72 0x187c24b84590982 0x1ecc14a83b30c36) (w 0x1ee214ac5570f7a 0xe240ed801d12de 0x763de87b3052a 0x16220edc0570229)) (q (w 0x14d40f382958d62 0xece3d987bd14ae 0xecc2f68611159d 0x14d43de87b314ae) (w 0x1ecc35886188767 0x1ecc35845898f7a 0x9a467445c98f7a 0x19262f98a2c8c23)))) (q (q (q (w 0x173c351c2a50bd9 0x1604311861a927b 0x295c2e7893d0b92 0x31c22e4c7b30f7a) (w 0xece29585c90766 0x16042c3860918b9 0x16262c485c98c46 0xa563de87b30529)) (q (w 0x19ec4ab847705cd 0x187c6268307045e 0xa54122857903c2 0x15942b187ab03ea) (w 0x17a42e487ad0f7e 0x1f2c5d742958b12 0x1ef43d985c9052a 0x15f457a8cda852b))) (q (q (w 0xa5614a87b303c2 0x1ecc14a86b10b05 0x192463885610f7a 0x188214ac3b30a56) (w 0x1ac423bc5cf0d46 0x1ecc29583b3052a 0xf0c24242958f7a 0xce619c861c8767)) (q (w 0x17ac0f683bd0a6d 0x6f40d282788af3 0x2bc31886710d0e 0x8bc17382eb0042) (w 0x1a5c471868b045a 0xbaa0d2c1f50696 0x238c345822f0086 0xd2c0d286970afb))))) (q (q (q (q (w 0x7d42be41a583ea 0x16260fa853e8afb 0x146a2e4c49d0f6d 0x11042da46098a66) (w 0x1ac61678bb28d47 0x1eae265833b0c41 0xaba3e5c5ef1355 0x32440a2493d859e)) (q (w 0x168c05e828a928b 0x4340cd49ab8546 0xf0c45e4a318212 0x272e2b489ca959f) (w 0x2c2e12e833506b1 0x188262ec0510479 0xcbc6384c858aba 0x31741204cdb8666))) (q (q (w 0x11e61c3847898bb 0x3386134826718e1 0x275a676c4251899 0x33be0a5810b020e) (w 0x32d400880150e39 0x32d616e82d9114a 0x6f2666c5ef1999 0x1bcc336837f0006)) (q (w 0x13e40ea85290de2 0xdfe190835a8007 0x5d43dc42df85be 0x2972378c9190e7e) (w 0x104427149198962 0x13ce1b984f299e3 0x31ba391c2230e45 0x1340354c6f8176)))) (q (q (q (w 0x1ae2b08b0e809b 0x24e2378c6f118a1 0x17d460249398ac2 0xb7e0c182de961f) (w 0x2f723c4c0150f11 0x188c66e4bdd8be6 0x30662b38c18980b 0x2382395c3710e55)) (q (w 0x25cc5434c51801a 0x2c0e4ec8b0299bb 0x2ef251ac3691469 0x13f41be4bbd8012) (w 0xf2e1b383ca86fb 0x1eaa614c3711851 0x4c5fc47ab836a 0x327e06a8c9e97f3))) (q (q (w 0x301a650c02d1941 0x15842504cf3954e 0x264003809a8943 0x26e2b187fe8133) (w 0x2e4a3c4c1b90f11 0x17e460d47ff8be6 0x20362b3880c9727 0x31a233bc5670ced)) (q (w 0x175c2d74c1b9052 0xc6c4fb45d790b6 0x33d649f84de98d3 0xcc41ac4cf7895a) (w 0x104c3ae4cf9858a 0x104c3ca4cfb9106 0x8741034cfd8e7a 0xd62103c23d18ba)))))))) (q (q (q (q (q (q (q (w 0x5c3e94cff858a 0x17c42494d018026 0x341614f82b09a07 0x2cc616582c51661) (w 0x341e28085030b05 0x31e4684c287056d 0x31d40ff81a89a17 0x7fe680827f050e)) (q (w 0x1e3a5adc41116b5 0xedc29b4d0182ce 0x105439f4d0d8a36 0x34465cd81449a1f) (w 0x344e04280f7028d 0x27a68ac5f50c49 0x5e45614d1780e2 0x2e065c085289587))) (q (q (w 0x2faa68cc5130b5d 0x14ac2f64d1b82f2 0x1d4420a88749a3b 0x17b415182b09a3f) (w 0x4400a87109a43 0x34964588d238016 0x150a648cc910295 0x17bc5c24d278786)) (q (w 0x16041f78a9c970b 0x34a624e884a87df 0x34ae5a5895b0c09 0xc02696c2670d61) (w 0xc740d989df0fae 0x34be2fb82fe93bf 0x150a698c28518ed 0x17445bb46fb8df6)))) (q (q (q (w 0x131c52e4b778aae 0x22b42dc88b49a67 0x16e46324d359162 0x4400a871112ba) (w 0x8a269acd350016 0x682034c55b00d2 0x13fc0058011002a 0x34e613d87889a6f)) (q (w 0x4469dc0150335 0x9745d94d3d8372 0x1d6420a887e9a7f 0x1e8c25388909a83) (w 0x351606486329a87 0x1bde51f86f71495 0xc1418183291a71 0xc9413d82fc9a8f))) (q (q (w 0x34be1428d2e9a93 0xc846a5c0fd05f9 0x353e14282b09a9b 0x70c6a8cd390561) (w 0x355612c86ac9aa7 0x17446abc5f30c35 0x1c84637861c9ab3 0x26941da8a549ab7)) (q (w 0x357630e8a5588be 0x355a6afc04b0451 0x174a668c5f319a2 0x33442f98d59101e) (w 0x334601682b4901f 0x1756142827b0ba9 0x1bda6b0c2830561 0x88c6ac4d63882a))))) (q (q (q (q (w 0x95439f4d65901e 0x35a60e482ae9acf 0xad46b5c1c51a71 0x2cdc3024d6d8562) (w 0x10141fb4b378906 0x35c62e081a69adf 0x34da3c5c6230f15 0x34da643cc871912)) (q (w 0x8126b9c2c905a6 0xc026bac21d0ad2 0x29226bbc5f3064e 0x8ba6bcc05500b2) (w 0x543b24c0d981a 0x1de400587790022 0x44005871c9af7 0x6726bec8a5002a))) (q (q (w 0x175a6bfc0150016 0x360616782cb1a6e 0x54008800b0fb5 0x1dc6414d8390f2) (w 0x361606e87969907 0x18ec6c3c13d1222 0x7d460b89149b13 0x362e2f982fe982f)) (q (w 0x6e46c6c19b055d 0x54008800b04ce 0x347428285cf0f12 0x2b761ac826715ba) (w 0x36325d6c5231759 0x443c480150016 0x6e42ee8c231b1f 0x2b7419883351b23)))) (q (q (q (w 0x7d406e879c9b27 0x19644ab82e705d2 0x184c49c4d959b0e 0x364c56e85350bda) (w 0x24e62e285ec8c27 0x320a514c1f51451 0x208c3a28821093e 0x2b76415878d104a)) (q (w 0x320e43a83c31109 0x184a6c9c0ed1b09 0xc8c6c54d97859e 0x366e0f7823c9b33) (w 0x21fa6cec5650045 0x17643884d9f80ee 0x4400a800b0dd6 0x188413385050552))) (q (q (w 0x188c6cb8a8d0b06 0xb146914da18bde 0x542ec8c649a47 0x348e69182c51b47) (w 0x4400a800b0fc5 0x5ac0b3873a9b4b 0x348c0f1851a9b4f 0x17643bf4d2389e6)) (q (w 0x36ae2ec889e9b53 0x188c6914dad913a 0x3b43c24d238a06 0x17644484daf81c6) (w 0x348a6d9c88f1b63 0x17bc6cb8da10aae 0x368630785829a47 0x2a126dac62306a6)))))) (q (q (q (q (q (w 0x22243cd867b136a 0x26ec67684c1045e 0x36de24b84290992 0x36e60ab815b0ea1) (w 0x36ee117890b1221 0x1cc3a98da30eb5 0x36dc6dc8db31b76 0x17bc2f88d9719c2)) (q (w 0x7d46bd81b9048a 0x99c2f98c1b1afa 0x36de00880189b47 0x8ba6d2c8971b49) (w 0x2c6c26e8997932e 0x1cc258dc405092e 0x1d4c1e180e300ee 0x26ec26088890f36))) (q (q (w 0x2c6c6d284290992 0x6e460d81f51b46 0xb341628b311afa 0x2a3424b85f10be6) (w 0x99c1328357048a 0x18342c084050b06 0x10a63118db51a46 0x10a43118da106b1)) (q (w 0x1cc62ec889c8c1b 0x31924ddc33106b5 0x33b46064a8d802a 0xfd258dc1f51b5e) (w 0x20c2598c22f1292 0x348e4178c658bb2 0x1e34039863b17e9 0x5340c081870f5a)))) (q (q (q (w 0x1d1460d833106b6 0xbb448889608c77 0x19ec33f8957130e 0xe8462649618462) (w 0x5340c38daf12c2 0x146c0dd863b0a32 0x8c31185ef09e6 0x914134826704ca)) (q (w 0x25862f984290c1a 0x183c6be8b1b0b01 0xd6c18383370662 0x146c0dd863b12c2) (w 0x8c31185ef09e6 0x914134826704ca 0x183e2f984290c1a 0x3444198828b0561))) (q (q (w 0x10a42f9818106b6 0x2904307463b8bde 0xbaa307c4290c76 0x258618383371b0a) (w 0xd6c0a681871b0d 0x19fc4ab898712c2 0x1edc03989150cf6 0x208c3a781f50c76)) (q (w 0x17cc011860f1116 0x99412284290be2 0x1cc6dd460f8c1a 0x258652082ec8c77) (w 0x8b258dc67b12ae 0x38c58d87f58fea 0x18ec3dc8ac30f32 0x7d4198835b029a))))) (q (q (q (q (w 0x22643a88da51016 0x17cc3078885104a 0x9a412284290be2 0x183e306826504ce) (w 0x7d4347867d0fe9 0x1e823fac1f512c2 0x38c405c7a30bb2 0x176445d47f58fea)) (q (w 0x365c3fa89619172 0x99401182450bde 0x10a62148ac30c1a 0x136c410841315b9) (w 0x1fd63c6874502d6 0x17bc6cb84291a45 0x17c46cb8db30be6 0x57c31d44298bde))) (q (q (w 0x1d643e18ac383ea 0x2b0c3e24add9172 0x2b742ec88bb0eb6 0x10a46d98d23048a) (w 0x1834132860f0046 0x365c2f985f10bde 0x18362b0851a8853 0x10f45408a550921)) (q (w 0x2b0e22a89208c1f 0x14a256ec253069d 0x20c43a452983aa 0x94403989d49637) (w 0x36161ce839293ab 0x9e42e186890e35 0x12462245c38522 0x2334422468980a2)))) (q (q (q (w 0x151c2c4471b947a 0xdc41c28b02919b 0x8046974c4586e6 0x129c6954da1863e) (w 0xa142d84d2b8636 0x29960d98a649b47 0x19320ecc1d90909 0xaf40d2464d8cae)) (q (w 0x4f26dac5d90612 0x36fe0768dbd80e6 0x2b1a6e0c1f50c75 0x12a43554ac78d42) (w 0x2c5e18a8b169b87 0x371625584a90d59 0xad26e1c4ab1b85 0x17043774dc7839a))) (q (q (w 0x840de45b98b72 0x138a010c22d045e 0x104451b46ef8832 0x1bbc24e84ab0952) (w 0x279449f8a3f1496 0x1a6434e869f130a 0x19b40104a37869e 0x17843014dc98c5e)) (q (w 0x138406d88e69b97 0x373e24e84e09b9b 0x18cc6e8c6b50731 0x2e2c2f08b8c9ba7) (w 0xbac5a28542971b 0x189a5a2c68b0e72 0x7043044dd581d2 0x181c504834e8c13))))))) (q (q (q (q (q (q (w 0xeec10e89fc9413 0xd343668afe9baf 0x376e12d8c4e9bb3 0x377630385390909) (w 0x2cda6efc47312dd 0x189259bc985136a 0xb5c54a4de18aca 0x106c6e742d7865e)) (q (w 0x378e122834e9b9f 0x12b41748cf50d21 0x4ba67ac31301ba 0x105c6aa4de58442) (w 0x379e3678a849aab 0xf926f4cb6511f9 0x11cc5ce4deb893e 0x37b622b813488e7))) (q (q (w 0x37be2f785c50c39 0x37c627687230c41 0x28a26f9c65f1625 0xfb41c94df58786) (w 0x37524f1c58513c6 0xb641ad4dd581ca 0x37e624e86049bef 0x298627684c714c1)) (q (w 0x18c26fdc2450461 0x278a6fec07d00f2 0x13cc28e49e388a6 0x3806485822e9bff) (w 0x1502701c3c315fd 0x7d42a3857d146e 0x94c1a786970e72 0x7d4173457d861e)))) (q (q (q (w 0xb9c0578bd0946f 0x7b45744bd185d6 0x381613f8b8495d3 0x15ca5bacb750aa5) (w 0x946ea4e078bc6 0x382e2ef85729c13 0x289a706c0831221 0x20c6dd4a278786)) (q (w 0x30360fa8c0c9c1f 0x384624e8a7f1b7d 0xf74020821500bd 0xbac30380c70192) (w 0x18f44c28a9f024a 0x1b8c36d865f0caa 0x138a020c0dd0626 0x80c5cc405f91d2))) (q (q (w 0x19560808d46842b 0xd0a474c3950a3d 0xd0e18083050432 0x4f254fcb370cb1) (w 0xc6c3ca4b9991a6 0x89410f83ba9c27 0x1d3420887569c2b 0x14cc28f4a119422)) (q (w 0x127420988729c2f 0x90270cc4df09c6 0x6ec4744e1b83ce 0x347422a85d491d3) (w 0x3876041813e8bab 0x35fe0dc80111afd 0x355e28285031aad 0x132c1c985550c3d))))) (q (q (q (q (w 0xcac1938da49c3f 0xaf418b81a69c43 0x94c483834f0582 0x2a364568a8c862f) (w 0x30960dd8c250dc5 0x388e12880771419 0x1d1a570c25315c1 0x3392712c83900ee)) (q (w 0x38a65708e278dbe 0x38ae67286df1575 0x3392716c25318c5 0x2aa2481c4111206) (w 0x12743a74aa98786 0xf9c2154e2f8eba 0x17262e487c69c63 0x38ce3cf831b1185))) (q (q (w 0x38d63cf80df1119 0x339471bc941120d 0xc0c32f8b6c9c73 0x4f424f8de696db) (w 0x38d444688b70106 0x138271dc79f0f82 0x6ec1194e3d892e 0x17643ac4e3f83de)) (q (w 0x390e32f8bf49c83 0x223a722c5d9118d 0x17643e14e478bb2 0x2f862098be09c93) (w 0x1e526b7c3951add 0xad2725c87301c6 0xd440dd8e4d8572 0xdb428c4e4f8462)))) (q (q (q (w 0x27942b94e5186e6 0x1c00481169ca7 0x4469c8d769cab 0x44c08887da9aef) (w 0x2c00a8db69caf 0x396625687a09b6f 0x46e00380090235 0x3702061c0c301b1)) (q (w 0x3fc3ed40d984a2 0x67c6c64e5b8206 0x285e50b88ba9b1b 0x8ca72ec5d910fd) (w 0x2dca72fc1950326 0xd9c4304e61858e 0x19440794e6386ca 0x1cf2058c0b10c5a))) (q (q (w 0x682079c16d02ea 0x151c43e462d839a 0x54384465190f6 0x187a384c0110016) (w 0x543824e65897e 0x1e52733c0110016 0x21444784e6982da 0x222a478c8870fba)) (q (w 0x3472735c8bd093a 0x6ec6454e6d8b8e 0x39be0aa878e9917 0x1aa57cc1f515f1) (w 0x127c5424e718aaa 0x7d437d8afe9ce7 0x39d611285828df7 0x1c240fa80e305d5)))))) (q (q (q (q (q (w 0x35fa73bcc1b1afa 0xcd45bb4e79842e 0x39f606e813c9cf7 0x390c36a4e7f82aa) (w 0x3a0673981551c87 0x22f445b8d971175 0xf0c06f8b1c9d07 0xc1c19a8e769d0b)) (q (w 0x1efc6df87549cef 0x36fc3a64e879056 0x20c73f4e898f6a 0x20ac43d87bf0f3a) (w 0x20c0aa8d869cff 0x208c43987b70f2e 0x20c40fa88ba9d17 0x127c4a58bf49d1b))) (q (q (w 0x5540af873c9d1f 0xcd41988d249d23 0x6cc1988cd49d27 0x359e6b387c09d2b) (w 0x1a0432f8231027a 0x3a6606e89ea9d2f 0x20c446487a30f8a 0x3a765fa8e8a9d37)) (q (w 0x3a7e41681f5116d 0x3a8641989110f8d 0x1d4468f80771209 0x390c5924ea390ea) (w 0x6bc0d9826c9c87 0x3a4406b873e9d4b 0x208404187ac81af 0x1f1c48287c09d4f)))) (q (q (q (w 0x7d45094ea98f5a 0x3086610882c9427 0x3aae43e82550e99 0x1e32747c4111d1d) (w 0x3abe6c38ead9d3a 0x1cf2758c1510f31 0x316412a874501ba 0x3a743a087ac9d67)) (q (w 0x3a2c75084e119fa 0x19fc4ab8987127e 0x31341188c4d0cf6 0x3a1e743888a99fb) (w 0x384274ec72d147d 0x99c1ac4e1182be 0x29422585c29d6b 0x1d045a581df0c0a))) (q (q (w 0x255c4da89850246 0x5445fa86590ca6 0x2112052c31300e6 0x1daa225c77d02e6) (w 0x1d822e1c16102b6 0x1f7a5a5c16102e6 0x1f7e00a80110016 0x3ade0ad81550ebd)) (q (w 0x3adc3b081670f09 0x3aee0c6835a9d73 0x2a6a733c8a91ccd 0x1da4041841101ba) (w 0x3af63af877d0ee2 0x197c74583c31cfd 0x10445df84e30dc6 0x20c7474e3b9c76))))) (q (q (q (q (w 0x38ee0418e3a9cff 0x3a3e3a28e0d0e9d 0x8c42938193188d 0x2232623c2550aee) (w 0x1f7a75fc82d1c1a 0x35fc6cc47df9112 0x36da6cccd571a72 0x5c439e4ec18ea6)) (q (w 0x3ab26d3cda70ebe 0x1e8a756c7ad1d4e 0x12b44414ec3895a 0x127467d4ec58f2a) (w 0x1e7a763c4e309be 0x102764c8c3095a 0x38343ca88830fb2 0x2322020c6e30cbe))) (q (q (w 0x39744404ec39d86 0x3b2e72487c49cbb 0x35c2766c5d91519 0x1f3440e883101ce) (w 0x4fc09e89110192 0x2ea44aa40e789fa 0xb2c0d781e103d2 0x220c0418bf49ae3)) (q (w 0x5c43b04ecf8f4a 0x56c39d4ed182be 0x251a769ced10e7e 0x139445d49478596) (w 0x1d3a272c75b1182 0x8c276ac87300ee 0x1d3c76a8ed784aa 0x19444414ed5911a)))) (q (q (q (w 0x1dc40b387949db3 0x1df40b3879e9db7 0x220c328860682cf 0x3b7e1e188429dbb) (w 0x4f4367c6cf0765 0x4c422d80c49dc3 0x99c508412f825e 0x3b8e611878888b7)) (q (w 0x3b96199832f0fbd 0x17e6268a1100bd 0x632773c7890f95 0xd6c1ac82231cca) (w 0x39ee0d98e7a9ccb 0x34e46c589df1afd 0x355c2f98d971cf6 0x145c22f4e7b8646))) (q (q (w 0x10f4775c2b51dd3 0x11f2777cd151ddb 0x117c1cf851116fe 0xe3422c8cdc96ff) (w 0x1b8423e4ef19242 0x117c4eb839f00ae 0x16c414385e50c1e 0xb3c21e89d91de2)) (q (w 0x17d406584db1dde 0x1b8612a890480af 0x15a779c0730836 0x236474540579432) (w 0x3bd6371865f1d5a 0xccc1ac82210265 0x29c42678ef7831a 0x11f41c3838b0f12)))))))))) (q (q (q (q (q (w 0x3bd426f411b8236 0x3afa77ac4db13ce 0x3a2a75fce8f04aa 0x197c4a88eaf0272) (w 0x3bd426f86e30db2 0x2a6a09cc4db13ce 0x4cc06d8c4d1422 0x3be616782b09deb)) (q (w 0x17b477dc50d0569 0xb3c3128ef91356 0x3bf631282cf1dd6 0x3b1c67d8e190e9d) (w 0x279c53f4e1989c6 0x3b45584ec789b6 0x3c060ad81389dff 0x6cc155826d19fd))) (q (q (w 0xabc28985d70b5e 0x127477f4f038ac2 0x56c3ef87fd1836 0x4a41f0805a9dff) (w 0x3bd404c8217099e 0x29c4199806306b2 0x31408d819f1dfe 0x32c26d8f0304fe)) (q (w 0x3c0421b8441188a 0x8ac0ad8efd085e 0x266312856100ae 0x31dc08dc513056d) (w 0x3a8675088929e07 0x379619983571bc9 0x8bc782c3f71d55 0x8a428e81ef072a)))) (q (q (q (w 0x133c1c383ed0a6e 0x313419984db1dea 0x26bc37186811422 0x147229bce190db2) (w 0xe4c3958f07877a 0x19e0da806700c6 0x14dc09e80db1bc9 0x137c371865f189a)) (q (w 0x19c1998ef5092e 0x3c0c2d582ad1dfe 0x158404c82c5018a 0x110462286250196) (w 0x3bf42178f01086e 0x3602033c05702b6 0x2dfa04cc2c50f12 0x3bf431280cb09b6))) (q (q (w 0x3c14118406780ce 0x117a29bcc4d1422 0x16a4158472b8a2a 0x3796287845e96ff) (w 0xac42ce8af30bd9 0x39d41ac459d96fe 0x3bd25bfc62304ce 0x10273ac33300c6)) (q (w 0x3abc7568e8b00e6 0x4e476384df06d2 0x2dfc73a804193ce 0xe4422b84530f12) (w 0x275c1cf850f08fa 0x16a42f282b508be 0x1674158827f050e 0x56c02b80cb09b6))))) (q (q (q (w 0x2b5423e413980ce 0x26bc1ca85369d17 0x1b8c36c81e50d02 0x125c26784df070e) (w 0x7340cd8e8b1cea 0x3140da82b70376 0x10dc2d28f011dfe 0x136c1b8842f0882)) (q (w 0x188c0ad80570196 0x4e416782c500ce 0x11f422a85b29ceb 0xadc22f839f0a2a) (w 0x32c26d8e751d8f 0x386273ac139059e 0x4cc06d8c4d11ce 0x1e24020833300c6))) (q (q (w 0x14044eb845708a6 0xedc28d85e508fa 0xa1c2d385a9055a 0x4e416282cf1cea) (w 0x56c02b80cb09b6 0x2f4a020c0670c46 0x26ac2f640678596 0x8c475f8eaa8273)) (w 0x386437186810cbe 0x19c0204e75989a 0x20cc07688928083 0x3bd612a88f29d7f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4427691501835755520039),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,80273610948624),(14,9335178533706638016542),(16,11143157505202449629224),(17,1425454),(25,9187370363149542867079),(29,1860030631871332366),(32,41875611002848171071656438187558166553),(38,13624508557),(43,9298253508268541091865),(47,594273484366300687650821234710),(51,1581225),(52,5111761493001231498213115187921034),(53,136905372827856),(55,1094498417932353582),(76,623997346629702119525748932776),(77,132505044336841),(82,20771621551100221182406549306788233233),(88,1683603422718953213516427619811334),(90,4462655056206179564921321405194380),(95,703177750965524787600633831443),(96,16308961427),(97,6789217058629136621704),(102,34155069322960336895287313),(104,136355885326525),(107,86871888371745),(108,264946673867810079443064709137),(115,3189344154404951173100587763084652773271347214),(121,85768417058849),(141,16040878258),(151,465519862336850895076083253388),(156,9187523499831867146419),(179,8855139800492855271457),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(210,18943669321190374361728578988364128290),(211,14905419600110310195234),(212,873793445264703622),(213,873797843311214726),(220,107214464712872),(222,161630893957126),(236,27808651491857247890653210),(237,7490215850328657715346),(239,940939013525403965817992208413),(242,74962256325244460224544966),(245,309519165923766777377276010522),(252,13355924648406880313355),(253,130855172120675),(255,601696894136758918143689146432),(258,95669055742090),(259,8781717634463827353766),(262,16616688737389691836617105506075492358),(266,9224218816400803995787),(295,13577348635934796931113),(300,123616834470152191827386402),(311,131954281685166),(312,8412728724089973891266),(315,12550717587),(316,1378164161628233746),(325,1089973376486105234),(330,9335174030106943537182),(331,114859759342597481028821024),(332,136902151209120),(363,106115020071065),(365,619043469044415206315850285190),(367,1121502422637977753),(376,6973675491067398676618),(381,8781492448434473623694),(395,67132504457827065467285634022837059613),(412,9335178535359059763357),(417,623997344747949569275357003930),(432,132506990543024),(446,297140974714950986839901093940),(447,869297544769044637),(460,179225227747334),(462,136904365957321),(465,14094557319),(466,130857454657671),(473,12765628834750780792858),(475,130857051955366),(477,136905372827824),(484,7343049349592778218679346689310730),(485,262473514573395310948597170186),(490,113263389532298),(491,71939129979843309844152458),(498,12765561280206010277917),(503,9298244511517264969869),(511,8781587041621250498699),(527,8966203112691391389890),(528,1085491219147604166),(529,130856515133641),(531,466995),(532,1139548710609158337),(537,1522279351851835410),(546,1089990970819895442),(549,8855301930079440609313),(557,7600927850414807457873),(569,75264524628598618993475744),(571,9335174027362191507637),(572,1026944423589068953),(592,616566981956874076480680198176),(604,8412710713539151020189),(608,9335079445721964413122),(613,9335079443521531822237),(617,1135030266232520860),(618,1585329197751205905),(619,1135028616763613340),(626,614090799646951997815608803360),(629,37783101309053013278023709),(632,23757471843),(633,1982691),(658,869298093987979421),(660,1621361843598065703),(667,6775072595946536238342611954688038),(679,13429734148749316948012),(680,13429788191944845393964),(681,13429788193594314162220),(685,138554573168844),(686,131957301805228),(687,76171219038349435975999696),(695,16309076115),(696,4169450606599229530144),(700,16108036281),(702,20771479611373918284407259527203119136),(708,13355929156955920621615),(718,138005421383864),(732,309521584144376938896866738210),(737,864774697848676383),(740,9298140884736309698590),(744,75567014414489848808702132),(745,1117027414004367540),(746,9298280541960531280051),(747,76171551124784806201032882),(749,27381399666),(754,1720455),(772,1121527164266995881),(774,132506722255014),(775,1126033512808013978),(776,9335137974922652352681),(777,1139547611097211064),(787,14351864145614343323654),(788,1860046026913169450),(789,14499438098204019736582),(790,124805778129034),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,1878104952422088730),(796,3023169),(797,225322920576877649162462814225),(798,3547451),(799,309519165923766794971811274812),(801,3219725),(802,8855139785649448001595),(803,3481873),(804,16980517051),(805,3547409),(806,2351385),(807,133605428519114),(808,1080977168656080974),(809,3416349),(810,75566276283478535056892043),(811,3383583),(814,14315123807345938333762),(815,3547423),(816,14499591230488700059682),(817,14647165183078376472610),(818,14794739135668052885538),(819,26307657842),(820,27112964210),(821,15973703867),(822,3186983),(825,3350823),(826,3187043),(827,15302516878),(828,6146189136449948229232385472061454),(830,3481903),(832,3547439),(833,34458075442046894512341010),(836,584376614251204040031361687691),(837,3383611),(838,1139548159443697773),(841,8043483046404751335483),(842,80273610948675),(845,106113609998385),(848,3547457),(849,1126033512673460371),(850,1126036812349587634),(851,3219811),(852,14647165200672710262850),(853,14942313105852063088706),(854,15052993570294320398402),(855,3252579),(856,1121502422638133421),(857,3318087),(859,2434178864865468816020628893401122),(861,3023183),(863,3481935),(864,3514703),(866,3187027),(868,4206235996807699521554),(870,2842945),(871,10588913034053053702170),(873,3514715),(875,80273610948709),(879,3023201),(880,309519165923712734181747466254),(882,3285347),(883,3285357),(884,711649014735487006),(885,1089951383434608754),(887,1585329197751541792),(888,123158188507169),(891,37783101309053563100954672),(892,2973999),(893,264948790484262715057731133471),(898,1080944184179867760),(900,8412526040113757782044),(902,8265127720761850642528),(903,16779190479),(904,1116972981198831736),(907,1126033510123397274),(908,136905372590285),(909,1080969475362529327),(910,80273610948714),(911,125903880405126),(912,136355885244595),(913,15906513073),(914,9335174022963406790850),(915,1139536065151606978),(916,436892596644823057),(917,15235432615),(919,1878069771338743868),(920,133055940337760),(924,3383659),(928,11585118278274758623261),(929,71939425132254287847866526),(933,16980533486),(946,684627416971264024),(964,1026919683100868776),(965,1130540411842740422),(980,11806208973589243494429),(981,76473561164692741804105885),(996,8892357580805304344770),(997,1139547611231699122),(999,837749804301860922),(1001,864771402066083904),(1002,1139540462862344379),(1003,95669055742107),(1005,927821796849270862),(1007,981883686357368922),(1009,1008886590141939808),(1011,9224214307853307166858),(1012,1126015917870137491),(1014,109411771653769707727052827),(1016,34156139261156903793066016),(1018,65894058065310957464666159),(1020,1126033512673812693),(1022,1135006073687965820),(1023,1139516821147566234),(1026,16712106153),(1027,9335178535356912246957),(1029,136355683467292),(1030,119860727767244),(1031,626472622208523625060424384684),(1032,130857052004487),(1033,1094495670428213395),(1069,1126033512673747122),(1070,24181431311140196295327758),(1072,23879015370781403396653070),(1125,1008901981626695729),(1126,109412398870107956040917039),(1127,12322934001327489499206),(1128,9335178530961013186717),(1129,2629919),(1130,309519165813032273038830600224),(1131,1292568831210160160),(1132,10551947470165694996502),(1133,1292568830941724704),(1134,9335151511010368905354),(1135,8264979067335235330075),(1136,125358017364121),(1137,3383599),(1138,1585320400517603359),(1139,1589788262728417294),(1140,130857453543463),(1141,2892091),(1142,711630870041731102),(1143,1080950778497736734),(1144,539769061058762446553242501160),(1145,309519165923789313519569469472),(1146,1445681871819456550),(1147,1458233),(1148,1126033512271143114),(1149,71939498937244981195718798),(1150,9335079443522806939842),(1151,68916594069877852527411339),(1152,1126033512673271955),(1153,34155991763780352463994912),(1154,309519165923712734181814820878),(1155,11806425149669892284448),(1156,8855419025868775497821),(1157,2482463),(1158,8855139778499468304443),(1159,1585329197751148561),(1160,10551947470165694996494),(1161,86441775180659589822799886),(1162,11142315338119512449038),(1163,747772005199160331514836926478),(1164,1026944424931451074),(1165,8965991420966902775942),(1166,15571108047),(1167,11806479192865622130736),(1168,1135043461982617785),(1169,1130536013192077488),(1170,596759038434490537482842063042),(1171,1364608281359892494),(1172,1445688469694529562),(1173,123708011438222),(1174,130857454813359),(1175,9335178538109382574258),(1176,16980492507),(1177,19647258394216945615552526),(1178,37782916796570231252451357),(1179,16778911919),(1180,1139547611231748280),(1181,123705729695897),(1182,136902151127206),(1183,3514721),(1184,2892097),(1185,1445708812874547232),(1186,91270203826323),(1187,132504104542368),(1188,2744623),(1189,1292586425543950368),(1190,3121473),(1191,707150362641645626),(1192,3383643),(1193,2892123),(1194,9298280542513306992820),(1195,3416379),(1196,2580767),(1197,3121499),(1198,1134987379708313724),(1199,13960339658),(1200,16644980842),(1201,9335178522163108225184),(1202,4169432588349140631569),(1203,1589806406616612896),(1204,1445681871819423758),(1205,9335178527110843547804),(1206,8264857495984155508782),(1207,8892357587952331268290),(1208,878304192523108507),(1209,137453719216323),(1210,139105000005852),(1211,76472860111863345319526560),(1212,5132068675008003042503825859084482),(1213,869282149525782664),(1214,869298093920985248),(1215,1458351),(1216,2048175),(1217,34156139369243293977493518),(1218,3416445),(1219,3514655),(1220,1026926830597578927),(1221,139105000005820),(1222,16980492475),(1223,102815075917971),(1224,9224241334399545000109),(1225,1126033512875180210),(1226,9224214307851964899467),(1227,1589797059895312398),(1228,1589797059895279630),(1229,7084265876919165763648),(1230,106662426919046),(1231,29319845736435871566487583),(1232,96217939001483),(1233,102816082550923),(1234,195),(1235,113811198828698),(1236,136355683762240),(1237,134704335896755),(1238,19647258394225192422604814),(1239,3383631),(1240,2892111),(1241,3579028681705249832974),(1242,3416411),(1243,1135044010932404336),(1244,130855844044942),(1245,1139516820946329760),(1246,87971600752655),(1247,24181431293125797785845777),(1248,1085473625686253728),(1249,1139543209829310624),(1250,9224362949183415115915),(1251,71938761044959085263569030),(1252,15570878639),(1253,11745443982),(1254,1134992872366907451),(1255,8929061886975671803965),(1256,16980517083),(1257,15973507238),(1258,19647110815760756311769105),(1259,9799024774),(1260,137455262802130),(1261,9261351020069498773677),(1262,9334975834338937225364),(1263,9224241334399343673518),(1264,16711983288),(1265,72846562308902718558191792),(1266,3481969),(1267,1135030266030686301),(1268,114363102126215),(1269,94905289007684416478355482),(1270,11806208971939372072977),(1271,19647110820272602746191886),(1272,136355885498548),(1273,87421711761561),(1274,864792845160399020),(1275,37783211921949166198521888),(1276,87971601817747),(1277,9298010295746184970396),(1278,9298244511517264707756),(1279,1126002723596443802),(1280,19647258443769736931311642),(1281,16308986022),(1282,9150593983438124425377),(1283,842260551895302160),(1284,63144820767615710193695396619493015584),(1285,11142315338119445266446),(1286,19647258394225192691040270),(1287,8781487944834846146698),(1288,131955220553809),(1289,32340979549720044529565710),(1290,19647258443769736394440730),(1291,1116994973847191595),(1292,16309248207),(1293,76472970792326687394119834),(1294,113810192195719),(1295,14020088509751603503133),(1296,3481963),(1297,32342381569829139229523994),(1298,1139548160517701813),(1299,109411771653779054783848495),(1300,32644945066126123295170586),(1301,3416427),(1302,2048241),(1303,1950091627960090666),(1304,8080547694432385982598),(1305,137453651910810),(1306,34458075586179676921987090),(1307,11585037196439035723823),(1308,4169450602747650113553),(1309,131953072807985),(1310,131945757810735),(1311,14020088508102268911676),(1312,1507379),(1313,75566571580014598082756672),(1314,1121523863249158325),(1315,1026944424193155276),(1316,133605361270938),(1317,13577366650333239574576),(1318,13893189774),(1319,8412728729038447247554),(1320,7084252354570109820987),(1321,14094229639),(1322,125359158345932),(1323,125359158337730),(1324,133055538421906),(1325,986391134476787871),(1326,125359426732226),(1327,1013430876397363357),(1328,75264044999732556069077149),(1329,1359923),(1330,1116998273120706712),(1331,7084387452663326171179),(1332,136905573081145),(1333,133603213525146),(1334,9224241334398806737050),(1335,8818412964777196601498),(1336,106115221528736),(1337,1139548160517701693),(1338,9335178537559559864540),(1339,3579082717203525926944),(1340,13577348635934797078569),(1341,4612208489314503598097),(1342,1720521),(1343,157786428899360),(1344,1126020317460406426),(1345,133605831098555),(1346,104576031414278396255133725),(1347,75565981279710536562999490),(1348,11806479192865420607517),(1349,8781632078167615832262),(1350,1089970077414260850),(1351,4169401060405050687502),(1352,13356005721448725102666),(1353,1121528814340014256),(1354,869298094524833945),(1355,32342381650910976496189482),(1356,157786428801056),(1357,3579028655864109285390),(1358,9298244511517264969932),(1359,5821670599716483247289810708561946),(1360,16309403835),(1361,702645106968354840),(1362,1139544862452711644),(1363,1720527),(1364,104576695564622343550132250),(1365,71938761044959085263642782),(1366,1071971074416271499),(1367,190771777732640),(1368,3579082731498653351962),(1369,1126034063570518203),(1370,4169432588351288246304),(1371,3579028681705518579744),(1372,1126002722589589565),(1373,13577312604388730871887),(1374,132507124908201),(1375,1585320400450560032),(1376,1630397080600928354),(1377,138555110105273),(1378,19647258430245742634549270),(1379,15975317252734481530905),(1380,11342651527),(1381,869297544769020057),(1382,113810125045899),(1383,1134975281925840971),(1384,14020088509751939129436),(1385,1292583126337929242),(1386,16175087817),(1387,136905171419337),(1388,136905372745935),(1389,2048207),(1390,11806425149670160719904),(1391,13356171399),(1392,111225344855148633803726895),(1393,13892804755),(1394,37782510941170765541015584),(1395,11879653542),(1396,130857051824297),(1397,136905171419305),(1398,226505905635408),(1399,9224218816400803971211),(1400,16711688358),(1401,15638085816),(1402,1139547611231781084),(1403,1126030213669077197),(1404,94904624852840169098043423),(1405,9335178535360469369037),(1406,9150666055327692898502),(1407,12765561280205473407007),(1408,76473782579687914745856205),(1409,76171551124784806201295058),(1410,1508759207657734176),(1411,29319845686895725909377038),(1412,3579082724901046706193),(1413,1139516820946280621),(1414,1418702609883824188),(1415,133605831172274),(1416,10738720907),(1417,10551893412126692425745),(1418,15302631633),(1419,123617277192009961460531234),(1420,4612172457219889520669),(1421,8265069139324829949967),(1422,34155069322960886986653713),(1423,123705729687694),(1424,106663836270730),(1425,9335174031210213761218),(1426,104576695564619044209549341),(1427,8855306451275415355552),(1428,9298280541963283046608),(1429,111225787599529900205940815),(1430,309514329630138468605683433504),(1431,10738720795),(1432,24181431311148993462222862),(1433,1126033504149856307),(1434,95669055742095),(1435,8458383848191200402402953375744026),(1436,1126034063569346611),(1437,1085473625619144864),(1438,24181431311140196295327761),(1439,13577366650333239771216),(1440,9335178535360402260172),(1441,14020088505352482938909),(1442,8377254202826782809875593961103402),(1443,66497856851808571939332244),(1444,34155991687204313848217632),(1445,711652310518341665),(1446,8855306451825372545196),(1447,76473782579687914410311892),(1448,106115489833113),(1449,106115489857585),(1450,544757697290793403921059741836),(1451,1720391),(1452,14094033031),(1453,34156102444244244965670944),(1454,3579082717203525926941),(1455,7383693401798483610300883088785451),(1456,12765628834750780817487),(1457,12323893258702270578760),(1458,1085498367919333552),(1459,235851754471504),(1460,98832305488410670100766730),(1461,2744641),(1462,1072131638821683270691806502926),(1463,1558296054712582215),(1464,856755456660822032172137963594),(1465,16308961461),(1466,2515296122368525333366585419956258),(1467,626473226892803397595906343085),(1468,5050916750343899878843975983390752),(1469,1458311),(1470,139104530219221),(1471,9261351020068693541037),(1472,297137347420929252496962289698),(1473,16309428443),(1474,1139544311555596466),(1475,16913408201),(1476,209463475404832),(1477,4612208489316651335712),(1478,37783396411922745173442592),(1479,139104932921525),(1480,76473782304933148607332490),(1481,138001998373010),(1482,3579082717203458818077),(1483,1135043461982617789),(1484,1445673074652561422),(1485,12349300883),(1486,72846193360509895997669536),(1487,130857051168839),(1488,309519165923712737481087778833),(1489,8892357587952868016288),(1490,138554640040137),(1491,1445681871819456526),(1492,133603213639846),(1493,123615100291544634567647238),(1494,136901546647657),(1495,136904500150466),(1496,34156139261164601313984526),(1497,869297544769175725),(1498,136902151209136),(1499,176478126473248),(1500,11806479223652350337056),(1501,133053390569618),(1502,16241868935),(1503,4169401053257889218574),(1504,117269494144196338226946082),(1505,37781330205425513064038426),(1506,1121502421899804825),(1507,11806479192865622130720),(1508,1945599024791339022),(1509,8412728729037172129949),(1510,11806479192865622065184),(1511,16309428411),(1512,6368958896100940945220405467365416),(1513,1507497),(1514,3579078213603831447581),(1515,11806208973589042167833),(1516,122105197422654854925770786),(1517,1126002723327918234),(1518,1139531114798727325),(1519,1067478471113531586),(1520,309514329630133965006056054801),(1521,8892402629996925550791),(1522,193528878342176),(1523,1589821252104241226),(1524,3579082731498653696032),(1525,869295895300276381),(1526,1071953480082866345),(1527,8892402629995650326701),(1528,11142342353119804006414),(1529,94905289007702009469853725),(1530,10551947455322220896270),(1531,1094498968963530930),(1532,71939498968771828458766475),(1533,1657454962584191024),(1534,19647258443765338347929626),(1535,9298023808193931870364),(1536,16711565465),(1537,8781487944834846253198),(1538,1130531062839468198),(1539,9224358440635716550794),(1540,1507503),(1541,8043465016613079097377),(1542,32340979549718945017839630),(1543,1008859097048932395),(1544,11806208973588706598929),(1545,14295883911),(1546,9261274451721691979819),(1547,32644945066125572801159182),(1548,15168299174),(1549,837768498281513018),(1550,626473226745148367570164220060),(1551,309519165923789295375412863002),(1552,1080966169043017775),(1553,15369437304),(1554,1589862480904314922),(1555,1876175),(1556,1071982069801410702),(1557,1085473625619234989),(1558,1630414672719790122),(1559,8744666513181148037259),(1560,130857051480199),(1561,986391685037899935),(1562,96718677547955175890878481),(1563,1139531115805270173),(1564,131957301805233),(1565,626473226745220417466345685176),(1566,130873008645351149733797930),(1567,1121528814340161702),(1568,9335178522163913654445),(1569,417831),(1570,1135044561695826115),(1571,4103748197735740698328856430880566353256857606),(1572,1139547611231699131),(1573,86866720579599),(1574,113260301246479),(1575,13577312602188029493265),(1576,125358017028231),(1577,1126034063570518235),(1578,102815075917981),(1579,7600896314770914394139),(1580,8855274911783164182555),(1581,1585335794820972573),(1582,1071953480082833547),(1583,12322934001327489499150),(1584,7600923311624432263215),(1585,7600923336362504347663),(1586,136351925035066),(1587,564559297937638673671957897362),(1588,37783211921949165929889821),(1589,96218006151303),(1590,71939498793112749145948328),(1591,133055739748507),(1592,810742502202261534),(1593,309519165923762284772831928334),(1594,864790096045736000),(1595,76171551124784806201073842),(1596,7084337941660231131200),(1597,1085464278964977830),(1598,102815008710798),(1599,72844938756707060769087634),(1600,7084391984856363483200),(1601,8265123242997524987979),(1602,76473561182718136101077164),(1603,619041959104621292196482875562),(1604,1071958427885191337),(1605,130857050890279),(1606,11946811527),(1607,9335128978718580891786),(1608,91270136619150),(1609,990912328102273178),(1610,986399381619163229),(1611,1121502421899878560),(1612,8264857502583775559738),(1613,73450028905343130795131018),(1614,8301899626014659903640),(1615,7084382989202853470364),(1616,113260906012810),(1617,1117015867051802776),(1618,41875773351264844248509555458608152714),(1619,16174882992),(1620,12322906976431257542726),(1621,12322906976431257542670),(1622,8301958174457740894356),(1623,788217355763310608),(1624,1089990967799464071),(1625,96217939001479),(1626,1121502422503882858),(1627,136904365957305),(1628,8412665669296540106899),(1629,133055537889415),(1630,1089973924832436370),(1631,109412078534791),(1632,7600842272125008035974),(1633,136354475909272),(1634,1089939837421527146),(1635,1139548161054515388),(1636,1008927827197264028),(1637,9224218816399797379211),(1638,1139547611231781052),(1639,869297544769216672),(1640,12349202567),(1641,711637468185468958),(1642,9335178535360401997996),(1643,4169450602747650056209),(1644,1071980967940710535),(1645,7121294485151041167390),(1646,9224362949183415107788),(1647,8892141388779454971934),(1648,8892199937224012447774),(1649,1008923428546789576),(1650,12987016787981905813536),(1651,1071958978312134825),(1652,1139516821147680944),(1653,1135039612551176393),(1654,8892344068353730928655),(1655,102815008669830),(1656,1585329197751590944),(1657,1126020317459988618),(1658,37782510797047329315872797),(1659,1932112966128500765),(1660,139101174407344),(1661,1135020364117319761),(1662,23021081849611938898392740685505383669040689758240),(1663,106115490029744),(1664,7084252339176946802713),(1665,1139531666702287002),(1666,12685082805),(1667,132507124932784),(1668,16308813971),(1669,73449327879534231757643840),(1670,9150666055327558205606),(1671,711630868967972894),(1672,101165808476307),(1673,788217906391654539),(1674,16309403867),(1675,673463562802440916150167601159),(1676,9224471048770557460647),(1677,869295895300268189),(1678,136905574195384),(1679,1008919573812740177),(1680,136904768422069),(1681,136355683713082),(1682,1116991675178483832),(1683,13355924648408021327914),(1684,9298023757610624966720),(1685,37783211917454912755327005),(1686,1121528811319943341),(1687,133603280773290),(1688,76171551124784806201090233),(1689,1026944424931246237),(1690,76171477310752275358351477),(1691,124806650757288),(1692,1026923531391565992),(1693,564559297457987292910505246854),(1694,8412526040113757872262),(1695,869297544769167533),(1696,1089984367172657233),(1697,9150566931049000927325),(1698,1012654900665982928595003260938),(1699,75566276283478535056892058),(1700,842272647530389658),(1701,6936818042713054355603),(1702,7121285483450149871763),(1703,16308986040),(1704,1026923531727110312),(1705,8412557571908487667847),(1706,153824247165813226898073070772647151149090),(1707,139103590383803),(1708,626473226892803394847127330996),(1709,626473226892803381103231918235),(1710,76473782561665817574473916),(1711,71333560125763489681858699),(1712,12550865043),(1713,309519165923766788373264859153),(1714,5132068674705845428602065605001393),(1715,1080950775276232734),(1716,12349489327),(1717,1026923531391565991),(1718,125356876431532),(1719,1504317187862159374),(1720,9298280515572252156073),(1721,136904432885932),(1722,131407545720970),(1723,76472970648190606449524875),(1724,133605361016971),(1725,810742502202212376),(1726,98967590600810),(1727,1026919682631098536),(1728,623997346629544489140408959148),(1729,927840490828922958),(1730,75264045004238355592478914),(1731,86446239585456102966550542),(1732,4421951548721748129503201106059278),(1733,1139514072368562346),(1734,873799492578656390),(1735,8412589097106416173224),(1736,1121497474366013608),(1737,981870484633411611),(1738,4421951549024385426292226694307854),(1739,139104932995265),(1740,76471679380617293550944424),(1741,1071953480082833451),(1742,16175194158),(1743,8929151935873978343439),(1744,1094480824873885835),(1745,1126034063570387131),(1746,1008905284121591904),(1747,85772108308513),(1748,133051108499480),(1749,136354475171936),(1750,136355684024416),(1751,711654509138894875),(1752,136354072518746),(1753,136355683975258),(1754,2454436501159933558788927737159714),(1755,1026919682631073808),(1756,123147517157401),(1757,225322920576877649162462814222),(1758,10551749296938616569873),(1759,86441553675605619815735313),(1760,264946673646399610962649014289),(1761,122408351372412926619615298),(1762,123315045737123898500644930),(1763,1507463),(1764,6125535304028468298201679662481442),(1765,14020088512500382269497),(1766,46849454592792328503812110),(1767,106390084321065885076029457),(1768,224305204486150),(1769,21763284487978060213207046),(1770,117570471193471488694116358),(1771,76171514199768713013887147),(1772,1866207010990629628061817726304287),(1773,13577312602188029632529),(1774,7708172341677700124820318760296474),(1775,9187564041576979767490),(1776,16779190447),(1777,1441249191900184608),(1778,15638085799),(1779,86744375574962615928217629),(1780,5132046388762602327766608530391216),(1781,12765583798204147130397),(1782,8117526762517664342156),(1783,1139547611231649980),(1784,76473561115164140616687776),(1785,15975236169797300600849),(1786,267427390608980069483643527194),(1787,1121502422705283232),(1788,14020088509750865256508),(1789,1360184397399375886),(1790,122406174417886809864421391),(1791,133056477839526),(1792,1292559484488859662),(1793,104576031414278396255363103),(1794,139104530219189),(1795,13577348635934797013040),(1796,963137300016940955029874106391),(1797,13577348638134156230704),(1798,86441553765684210439553055),(1799,225328965611808598279024017439),(1800,37782510941167466200686609),(1801,7600761188634916823101),(1802,136905372442797),(1803,1121527162387898534),(1804,12987642854858214350880),(1805,8781483441235420299406),(1806,10551893420373096783894),(1807,5132068672589708609348208655040669),(1808,9335061411529963667552),(1809,23878683284360327426474001),(1810,927847080649941007),(1811,13614206086488030568480),(1812,279807093454708262015361998880),(1813,34156139369260889183739936),(1814,62266763971508573785415695),(1815,1135026959375114256),(1816,1008927826593300680),(1817,9298239962829606625341),(1818,8855419025868774957083),(1819,13023910258534722691104),(1820,279803768724178326555694850080),(1821,326707297885623003687560216493733861130271),(1822,1585388571379499040),(1823,1360181106917629966),(1824,16241336336),(1825,309517351944682983435171766286),(1826,138554706460793),(1827,133055537684570),(1828,133051511152670),(1829,8043708243427744768027),(1830,1359929),(1831,96725207695351221758197774),(1832,15973810371),(1833,1914091971288039472),(1834,981871590655615111),(1835,8080601748622762098766),(1836,8928926761944420720733),(1837,8080601732130087682126),(1838,136355683876942),(1839,166029410197518),(1840,16308936857),(1841,2914887322415409610766),(1842,42041906523762210807953139544823677080),(1843,1080962878159519856),(1844,7600761173241754034209),(1845,1135026959979126877),(1846,1121529914052772021),(1847,7084252339176946802719),(1848,1139547611097333965),(1849,104576031436796394391986205),(1850,343044507118254899760398667679343757754399),(1851,427436694312932699690832079605617425866799),(1852,1026919682966642856),(1853,76473487400230596342300840),(1854,10551803340134145040398),(1855,279803768687284828511060353053),(1856,32342344752912628957028366),(1857,869262905857409130),(1858,279806791001833856837592784913),(1859,86446239720618522579427360),(1860,708163967980528668388018741280),(1861,9150670552329981952152),(1862,1116994970222714923),(1863,708167595790951120163507003408),(1864,85768416796703),(1865,9335169500120178032760),(1866,9335178535360402038965),(1867,1072128615399699013180697296910),(1868,94905289007684416478371869),(1869,6369300612286688061334925932847151),(1870,15200680128819680215100),(1871,1080966172666880043),(1872,708177872841491411418101317646),(1873,4543769820297261060693203442073647),(1874,131953543487662),(1875,7600896314764337471503),(1876,41875550106091177529371455989481717774),(1877,1080977165501472815),(1878,47524322924691855586526018585160441888),(1879,389319253399075680964821144243586019352590),(1880,8264843959342521901073),(1881,594267439737468327983480823835),(1882,1085473625686343853),(1883,702645111263338527),(1884,711654513232846881),(1885,67706967188409581290356888),(1886,39881018510486676760595051154692628504),(1887,9298140900131283918875),(1888,98967590600720),(1889,9298275991627162722397),(1890,9298086840441269624910),(1891,9150679558428785262744),(1892,9298239962829606887517),(1893,136355683483678),(1894,1089970077414260857),(1895,5801393130689613225708247631265823),(1896,711652310518079505),(1897,86871619936289),(1898,91282754799957857779703846),(1899,11142342353119535570958),(1900,1135039061318017102),(1901,7600761203479598972961),(1902,114857251103380087652335676),(1903,864741161536413760),(1904,264946977058585738679398121486),(1905,6789212565475876470904),(1906,8043649714780571410522),(1907,626472924476817994559859818664),(1908,16040738983),(1909,16040739000),(1910,133606703587512),(1911,16309248184),(1912,623997346814246135751838908601),(1913,309519165923789295375412879377),(1914,2535581007247682056352313026805777),(1915,37222846489990919943957541051497119892),(1916,16711688370),(1917,16040927416),(1919,41875103893086548683103082900248322073),(1923,124258304442534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575318,get4 s2575318 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575318 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bf656d85a9154d 0x3c0e0208f018562 0x10dc77f81b50f91 0x4ca77fc371085e) (w 0xada031c33300c6 0x3bf41d08eff1556 0x1041158563154e 0x3bfe02b8f03058a)) (q (w 0x309c21185a503c9 0x159c56d8aa70742 0x10402b8eff03cb 0x27f2020cf03059e) (w 0x19c02040578a5e 0x108e1628d808083 0x280c16785131a61 0x2a8414285f70562))) (q (q (w 0x33fa020c0411b03 0x2c9c136818d065e 0xdcc5d74eff8366 0x7aa781cad90e32) (w 0x3492782c4ad01ba 0x3a6c45d4f099d9a 0x396672c88c69d37 0x3c2e1d08c2715f9)) (q (w 0x13cc60c4f0d8ace 0x3c462ec875a9e1f 0x40c2474f138eb2 0x3c5e1518d1c9e2b) (w 0x143c78cc0bd08bd 0xac477f89550516 0x255278dc2cf056a 0x1d6278ec2cf1a42)))) (q (q (q (w 0x3c6a78fc87f0826 0x136c1158f1d0a56 0x208474488729e37 0x3b940738df89e43) (w 0x9341248359060e 0x3c847478231048a 0x197c4c28eaf1d42 0x386437186db0d02)) (q (w 0xe4a073c15b189a 0x73456a81ab00ca 0x1342478435036e 0x36c24b89a50266) (w 0x261c49f813d09be 0x3aec12282310cfe 0xa7c13e82a119fe 0x6ec15884db0366))) (q (q (w 0x13662684f3056a 0x11f45bf83910f11 0x301c22f8ad50a1e 0xa2c007843f0172) (w 0x3c6c26d80e7009a 0x6ec15880cb02b6 0x13602084f3056a 0xf4c4af857f1239)) (q (w 0x9f467f81cd13ae 0x2a9a032c4f3053e 0x6ae14580e7887e 0x1c3c2fd806580ca) (w 0x10402682b1056a 0x2aac22687c8809b 0x269455383a1184e 0x28b460c8ca48493))))) (q (q (q (q (w 0x11f4229838d09e6 0x2e405e845f076a 0x15fe5dd82b7001e 0x10ac22f850f0b0d) (w 0x99c745838d086a 0x136c11582491e12 0x13cc56a85610196 0xb142bf8a2d0bf6)) (q (w 0x3c6c02684db0196 0x3c82026c0cb0082 0x1b6432f89af07ee 0x31345088e190dc6) (w 0x232467a87a28e1f 0x176445f4ca59062 0x138c2088ec49d1f 0x20c5df4ea189be))) (q (q (w 0x2f43118cf2977f 0x2eec15b8d0d001e 0xd946238e409d5f 0x14dc74f8045142e) (w 0x36c75781bb0466 0x197c4d789e5027a 0x1b8c36c86dd0d02 0x17c27180c70192)) (q (w 0x8ac2798c4d1422 0x56c0208f1b009a 0x2e4757405f8196 0xada29bcbbb056e) (w 0x6ec1ca8bbb1e32 0x10402f8e750e1e 0x13cc786804d02b6 0x32c0208f1b009a)))) (q (q (q (w 0x22ec77988c0809b 0x17e41888c90eb6 0x1c3e41981f51179 0x1ad425c83a90731) (w 0x3745d584930f46 0xfdc064889101b6 0x26bc09f8e0d027a 0xefc37186d90cbe)) (q (w 0x20c2088bbf09c6 0x1fdc458886b02b6 0x39060e689d6988f 0x311c4404e759776) (w 0x132623c8311182 0x1754158404d80ce 0x2dbc1fc45d5859e 0x137c36c89af12a2))) (q (q (w 0x220424e83c30106 0x2dbe45d88911192 0x22e44478f1f1955 0x1b644d785d910fe) (w 0x2dbe5b78c4d1c32 0x1042ea85f902b6 0x3062757c04d145a 0x8ac75782498492)) (q (w 0x3abe02084f30ac2 0x25524efc27b13bd 0xb3c31289df0a1a 0x143c1418b931e33) (w 0xb3c78e82b1056a 0x37ec1ac4f1b8456 0x1b8c19086811e47 0x284459384e3031a)))))) (q (q (q (q (q (w 0x3c9626d822b189a 0x1472793c2b50376 0x8044eb83a70af2 0xc041818283055a) (w 0x3ca42fc8b6e9e53 0x1b8c32f813d01b6 0x13cc6268a1109c6 0x3c9c1628f09063e)) (q (w 0x56c020804d1e36 0x14625b7ceaf0196 0x3a3c4604f278a02 0x159c2798f0a9d1f) (w 0x10478d8b6f1e57 0x2302020ceaf009a 0x6b46b64b6f8bb2 0x13402082cb0362))) (q (q (w 0x1b64209803a8083 0x13619a8eb48077 0x3952757c5610e95 0x34ea245c1290916) (w 0x34ee00881b90016 0x20c1e180ed10c1 0x176472e88b9111e 0x132a75ac5d9105e)) (q (w 0x3aec2bd86210026 0x9f467f82a313ae 0xad43c481cd0662 0x14b4280804d0562) (w 0x1d6a796ca2d0852 0x138c371865f1b7e 0x155c1338585080a 0x365c4188d251122)))) (q (q (q (w 0x117c2268e8a9e5f 0x3ad62798eb5072a 0x3ad4124c5610491 0x17c479682c51e5e) (w 0x8ac516856100ce 0x3abc2798d9709b6 0x18842bd84289d6b 0xcc467f82a30c3a)) (q (w 0x56c75a80408547 0xb2c308457b8196 0x3abc2bd86119cf6 0x24e22bdc0410456) (w 0x21b46234e7b9df6 0x3ad61e18bbe988f 0xe2c61d83350f11 0x2df44d5847d070e))) (q (q (w 0x9fc0e285131dd6 0x136c73d82b1056a 0x21ca61dc5ef0e96 0x4ec0418ea701da) (w 0x2df423e4efb827e 0x3cb622f83b50a22 0x3a5e37180db1d2d 0x63462684e300c6)) (q (w 0x18e4b184db1422 0x3b547438cab1e41 0x3134340865f135e 0x137c37186d91422) (w 0x14140088063092e 0x734289819b0b5e 0x17bc56d82b70376 0x31421e89a50596))))) (q (q (q (q (w 0x3cb422082c5086e 0x18e26d874b059e 0x33546c183371c75 0xe4c1cf8f0692c7) (w 0xcd430e861b07da 0x16ac4d58963036a 0x10dc21e8063055a 0xb3c16589a51e5a)) (q (w 0x136c56d8c3b058a 0x17bc2bd815b0196 0x3352031c0410e96 0x39fc3d14807900e) (w 0x258e44088c11122 0x30ee22f83b508f9 0x23ee526836f11f5 0x38ee05e84630889))) (q (q (w 0x2dc14c89dd0319 0xa2c3c4860b0172 0x2ebc2878b8f0bda 0x24c43128e3b08be) (w 0x278415a82b117a6 0x143409c460b934a 0x32c26d860b1dd6 0xad415880630082)) (q (w 0x157422786208273 0x330c22281b30662 0x157605e89ab0516 0x32160d983311909) (w 0x1e2405c8ef7164d 0x115c2298c850516 0x30ec1c8838d08aa 0x3a52642c2b117a6)))) (q (q (q (w 0x26ac2ae828b0be2 0xac409c8c85017a 0x18c06584db0456 0x146209cc57b0082) (w 0x35f22aec45d0af2 0x360c3ef8e671d6a 0x1576279855c990b 0x31342718e970265)) (q (w 0x88c1ae8a11031a 0x115c2298621044e 0xcd42ae8c3b13e2 0x24c468681bb190a) (w 0xb3c16284f309b6 0x14ec2c4418d8596 0x2efc45c882f0466 0x176403686810e72))) (q (q (w 0x1b8c36c8e8f1cba 0x12242a284df185e 0x187430d849718de 0x11f41c58011066a) (w 0x2eec73a85d30376 0x115e26d843f086a 0x115c22f85170a6d 0x20ba22bc62309e6)) (q (w 0x36cc2ec8ab101da 0x10bc4f8861d092e 0x27c46634489866a 0x321419a84891876) (w 0x6343118c4708ae 0x4e416282cf0596 0x15ec0ad80cb09b6 0x3c2a09cc04100c6))))))) (q (q (q (q (q (q (w 0x6362b384f30c16 0x159c0c682cf1e15 0x13cc06584db0272 0x18e2bd804100c6) (w 0x174c2ac845119b9 0x4e62f8861d0c3e 0x7340cd87e91875 0x4f40418a03109e)) (q (w 0x125c26f86e30cbe 0x35d464787d5199a 0x36c3a584db0456 0x17cc142830100aa) (w 0x56c06583231a5e 0xd74245819c831b 0x159c0c644578faa 0x63602080630e96))) (q (q (w 0x3bac73282830889 0x201c2e68d6d0562 0x17cc26d82cf176a 0x12264c683231aae) (w 0x1ffc6ad89f11ab9 0x35642ac821d1b16 0x355c244848b901e 0x8ac2f989df0646)) (q (w 0x6ec0f08f248913 0x78469c453b856a 0x355c67482b1056a 0x32c244455d8646) (w 0x63402080630af6 0x18e2f98ada8083 0x636167859d1459 0x3c72244ccf70d21)))) (q (q (q (w 0x17360c6857b8a56 0x18c40408b5707f1 0x3bc21784f10dda 0xecc240854301e2) (w 0x1b644d789510e72 0x1edc2e483c309be 0x1e9c3d88a2d0bea 0x1eb43df81f50b16)) (q (w 0x1f1472480410f6a 0x292a040c0410b9a 0x25522e6c7c11ace 0x17343df460b8a46) (w 0x1ed43e084110f8e 0x138c36e89e50082 0x1ed404087c10822 0x3b4439f40818082))) (q (q (w 0x1040658081185f 0x1043de8f028103 0x23b42e64c478102 0x172426f86dd13ca) (w 0x1f043e385f50f7e 0x3bfc30589648b9b 0x136c1158d670e7e 0x1043e082cf0196)) (q (w 0x20456d85cd17a6 0x17360208c47059e 0x1f046b38a390e7d 0x32c61785cc8c17) (w 0x9a402b45cd8082 0xf8c5454057835a 0xe842b1895f06c2 0xb14670841f06c3))))) (q (q (q (q (w 0x1ecc3de8d151e02 0x392404085630082 0x107e02085cd0f8a 0x28fc30083110b71) (w 0x27944c288cd049e 0x1b6436e86db0e72 0x1722127c54709be 0x1e9c3df824f1432)) (q (w 0x1f043e287c70f76 0xc462ec87c4849f 0x30bc188824f0f85 0x32c04085cd083e) (w 0x1d2a040c0410f5a 0x313448b424f9cf6 0x1b8c340822b1ace 0x309415a441f89c6))) (q (q (w 0x1f046b3873f121e 0x1eb43df81f50c26 0x173616780810082 0x1ed4208841f0f7d) (w 0x1d2c2b087c10ace 0x3cb2040c0410102 0x30bc040441f887a 0x1f1472480410196)) (q (w 0xc42040c0410b9a 0x151c30545cd8baa 0x1f1c3e185cd0f82 0x10404087bf1a9e) (w 0x5341bf8eb88b9b 0xdfe04080cb0b9a 0x1f142ec8d810f85 0x1041bf8081059e)))) (q (q (q (w 0x17cc56d853a86ff 0xc8c1ad814d19d2 0x2041bf8d4f0c22 0x1eda29dc22b0196) (w 0x1b644a883b3083e 0xd7424b814d09be 0x35d410b80db0faa 0xa146d08d2f0602)) (q (w 0x26343df832309b6 0x39242f98adb0f6a 0x2ec22b45cd8f8a 0x2a0c1808217043a) (w 0x17cc1428da11a5e 0x173463844578646 0x14ec16282cf0596 0x32c020808106fe))) (q (q (w 0xc4c0398c0c8083 0x22dc62c879f0eae 0x1352040c8c3105a 0x1d5406e807311ce) (w 0x1cf2065c82b0f3a 0x151c51c87451e0a 0xb5c1998e6686ff 0x1e7c24489ea8a77)) (q (w 0x20b445b853b18b2 0xccc6be44899186 0x290467a453b85ae 0x20ac45e853b0f3a) (w 0x540cd893c8a77 0x1d1460f873c8b9b 0xdfe1bf82551d66 0x37403982551819)))))) (q (q (q (q (q (w 0xdfc41987a50eba 0x1cec70887728bab 0x1cea305ca2d0bea 0x182c3be86119de6) (w 0x23ac17546138ef6 0x239e24e80ed09be 0x1043b486130f05 0x3bf40dd8cfc8c27)) (q (w 0x279c15882b504ea 0x91454a84db0bea 0x245441948eb86b2 0x32c371837f0d02) (w 0x2b6c0408ea1189a 0xd6412288eb145a 0x7d447340cb952a 0xccc7728c1b0ffa))) (q (q (w 0x3ab21bfc30705ae 0xac413a8efd146e 0x137c371865f0c7a 0xc1c26d837f13ce) (w 0x3bbc30980cb0a76 0xb5c6db40cb97a6 0xdfe0af8e910ea6 0x5341ad835f043e)) (q (w 0x32c0af873b17a6 0x9544cc40cb8082 0x33d2309c07309aa 0x88c136475384ea) (w 0x1e3406f882291cf 0x23b62ec878091d7 0x3c22487c77f0af6 0x24f616b8a950666)))) (q (q (q (w 0x1e82545ca411949 0x1764158882f0ea6 0x24f45458e450ea7 0x243c2bd893d01ae) (w 0x243e0658bd30082 0x1e0c3be86110ef5 0x243c23886118ed2 0x6ec3094a8b8082)) (q (w 0x1d4c15a875d183f 0x17e02f82450102 0xc1c29d85d50911 0x184449e805f06b2) (w 0x2f4c4878a8b0082 0x554405405f8196 0x1844545893d00be 0x32c5e98041121e))) (q (q (w 0x2304309875a80bf 0x3a3c30987588197 0x15da244c0cb0bb2 0x1b0438583f7173e) (w 0x1044118867f11c6 0x3a3c7858e5d0106 0x196431b83588a77 0x57c6e08dbf048a)) (q (w 0x2922eac0ed03ea 0x1d6c3d1889101ba 0x27aa052c8c91062 0xaac5da461392ae) (w 0x151c66246379d4a 0x1d4e20d8a4a8d83 0x30f43e0873f0e2a 0xd7c183824519c2))))) (q (q (q (q (w 0x60c0fa82d7152a 0xad40e287889017 0x1d82487c2b11cc2 0x1efc3e380411016) (w 0x1ed2405c05f0f5a 0x36bc0ec83c31e02 0x1efc51685f50f6e 0x18f45208a36927b)) (q (w 0x24f43e08a3f0e6e 0x202c3c284ad0626 0x1eb43e387bf03ea 0x11c4188480b80be) (w 0x1d84405893d8f86 0x1d8202fc05f0082 0xb343b487830c16 0x1d82305c04100be))) (q (q (w 0x17c166860b0c22 0xb3c3c08da90082 0x17e020805f059a 0x1043c08eaf1b51) (w 0xad2305c05f1b2e 0xd6c0a6873b183e 0x2d44305877d0ec2 0x1846020805f066e)) (q (w 0x1dcc1df84bf11f1 0x1dc40fa8dc11662 0x17bc03985670ef6 0x106c2ec877f0e96) (w 0x1e0439d815f04aa 0x182c3be8611059e 0xcdc5a887610ed2 0x3aea308c05f0082)))) (q (q (q (w 0x35ea405c61109b6 0x2f4c40583350662 0x3af2405c04100be 0x1d843088eb715b6) (w 0x17c2f780410c16 0x202c16787811b52 0x3abc02f460b8082 0x307419a8c849017)) (q (w 0x71421b89ab087a 0xac473082b51dd6 0x2b6c3a582cd09b6 0x17c30586110bde) (w 0x1e6c487480b9016 0x202c0a6815514e2 0x202e30582cd0c22 0x224247cc25512c9))) (q (q (w 0x20c43ad85d513a2 0x17f42b68d971d06 0x3c2c4b145d5859a 0x1754279893108e2) (w 0x2596403835892c7 0x11c47758e931356 0x2f4c4b186230562 0x182c40585d5059a)) (q (w 0x39722eac05f0c22 0x8cc03680830cee 0x6ec176868f0cfa 0x7d406e82b504ea) (w 0x20bc45c87a10562 0x18442ee85d9115a 0x1754405860b059a 0x182a2eac6111d22)))))))) (q (q (q (q (q (q (q (w 0xcd44b2461188e2 0xac44878eeb1356 0x1d2c2b085ef059a 0x1f1472487bd1017) (w 0x1754305805f0c22 0x277c4c88d7a80bf 0xb3c2fb828517a6 0x8ac020805f1e36)) (q (w 0x35422eac0410f02 0xb346118c2b00ce 0xad40dd80ca8c17 0x17543058471059a) (w 0xc8414c40cb80be 0x17560a68eb70f02 0xc7418f8d710e11 0xb7c4f08299178a))) (q (q (w 0x2b2c3d142df859a 0x5542ea82cd05be 0x17c02080cb029a 0x55620983f68197) (w 0x17c0658d811b51 0x144c2eb42df8082 0xa145d48aa113be 0x6ec24445d58bee)) (q (w 0x177416685d5056a 0x32c16f8a2d0456 0x91429d448980be 0xad46158bb30376) (w 0x13cc2ec88ad1ada 0x177416f82cd0baa 0x188c02f822b0196 0x249c11740cb8912)))) (q (q (q (w 0x14ee3cd87088913 0x32c1668acb01ad 0x3732065c05f05be 0x85c3ea87ff092e) (w 0x9b44738a11189a 0x17cc1158a2d15b6 0xc8c1ad814d19d2 0x157216fc05f0196)) (q (w 0x32c02f82df035a 0x175612a848885bf 0x1d2c22b85131405 0x35ec3c08da90ede) (w 0xb1416682cf0596 0x17c02080cb05be 0xb346a7893c8197 0x32c02f80410ec2))) (q (q (w 0x1e241c88c3a8083 0x17e158827f0b52 0xad45bf85a91bc9 0x634516805f0562) (w 0x17e26d856100ae 0x32e0bc80fb0289 0x63676185d91cb1 0xa2c340829f1e45)) (q (w 0x25c26f800f0dc6 0x1940c6806d0456 0x26940dd8a310296 0x369c5de82b1056a) (w 0x15ec02085fb0196 0x2c9a02fc05f145a 0x8ac02f806597a6 0x335a065c04102f2))))) (q (q (q (q (w 0x2eb453d42df8a8e 0x1e7418982550aee 0x20ac45e88b70eaa 0x1e7c03b86e08c17) (w 0x28442568ec50e7a 0x30f452586448c23 0x934341464583ea 0xa4405787570a92)) (q (w 0xbac51f860709fa 0xd641838605146e 0x7d43088645048a 0x2be31e8a110b16) (w 0x1e3441684ad1de9 0x2be50880af0e8a 0x220c461807717e1 0x2bc126c75d0e1e))) (q (q (w 0x1a044f289850c16 0x138c37186dd0db6 0x32c6d38adb1422 0x106c305461180be) (w 0x1e7a305c8b70eaa 0x2232384c73d0836 0x1674308490f947e 0x18462ef86048b3b)) (q (w 0x22ec47c84ad0626 0x20ac45b87550f3a 0x1b744f286e3015e 0x284427186db130a) (w 0x138c3718681049a 0x17d40f240af9422 0x2bc126cadb03cb 0x32c6d3805f0b3a)))) (q (q (q (w 0x1e7c12a8644815f 0xb7a2cec73d0f3a 0x1d14415882d04aa 0x191641982df8ed2) (w 0x18de4aa86370bd9 0x24f639e88f90f3d 0x28dc51f858f117d 0x27944c2860b0c0a)) (q (w 0x1b8c36e86db0c7a 0x182e256831309be 0x258e3ae88f91185 0x182c3a288f91059) (w 0x18dc291893d12c6 0x17c0658da70456 0x1c242ce460b815e 0x139436086068b3b))) (q (q (w 0x26142ce83130c0a 0x1b8c36e86db13ca 0xb7c747818d09be 0x391446442df9b4e) (w 0x2bc065860b05be 0x371c6c6405f80be 0x32e66889d6815f 0x5140a4804f0182)) (q (w 0xe44bd42df82fa 0xa2c150838117a6 0x34441588cd11b1a 0x5f40a28149009e) (w 0xe6020805f05be 0x1040bc89f913ad 0xa8607b814480bf 0x169c61842df82f2)))))) (q (q (q (q (q (w 0xd72272ca2d0ac2 0x133c0058333168e 0x11f406283870716 0xb1426d8b59086e) (w 0x27e416582cf059a 0x5e40a4814501f6 0x10401c82df00be 0xa1c2208ec680bf)) (q (w 0xb3c16684db13ae 0x289c3ca42df8072 0x220a2cec7970f3a 0x2d0c45e8893144e) (w 0x261436c87390b3a 0xe34745460b8db6 0x2d942c1842b0a16 0x158430585450b0a))) (q (q (w 0x21c33b450b93ce 0x10ac1c68c3a8b07 0xadc2c28b650b52 0xb34305850b0a8a) (w 0x279c2b08357059e 0x137c3fa8a2d0bea 0x17d44f382cd1b4e 0x160c02f84db145a)) (q (w 0xe41ab85611a0e 0x183a215c04105be 0x17d421e810d13b2 0x35f45f9879a8a17) (w 0x1b0600887fd0fbe 0x1a240a580551abd 0x18f42a286c1036a 0x279c70c86e30c16)))) (q (q (q (w 0x136c322824d0a16 0xb2c16782c50082 0xd54166805f1b4e 0x10ac16f803906ae) (w 0x28b42d485e485bf 0x10ae16f81cd056e 0x15e4305c5ab0a39 0xadc21583a70bca)) (q (w 0xb7e16f8039039a 0x13c04b8ae313ad 0x2464d85e48857 0x5140a4804f0856) (w 0xb7c02f80410456 0x31140d4809880bf 0x26638f82cb059e 0x1e8c46281df1121))) (q (q (w 0x25a0efc8311192 0x2954553848f00a6 0x52c745838d086a 0x2ef4279857f1462) (w 0x158468385fb134a 0xb3426d822b145a 0x17c01c8357059e 0x6ec29b42df8082)) (q (w 0x1dc37186810462 0x3c4c72e84df04aa 0x2b6c2798e8f031a 0x5340bc82df0596) (w 0x10401c82cf00be 0x95403b89988a6f 0x6347898e5d09be 0x343478581bb1d1e))))) (q (q (q (q (w 0xb2c29b862309e6 0x17c0a6817905be 0x6360208039059e 0x181441783130f41) (w 0x77c2ef8e450bb2 0x23e431e8951130a 0x3c4c37186d90db6 0x136c4f384df1d1e)) (q (w 0x1040bc82df031a 0xe4167805f029a 0x63619989c08073 0x77e4fc82a11ce9) (w 0xb7e0a2842b0291 0x1041158537977a 0x220201cc03900be 0x1d6202fc75b00ee))) (q (q (w 0xbe40a546459b3e 0xbe60e68c31056e 0xa0c1c884451875 0x17e461582b11ada) (w 0x55472e4689945a 0x275c5c98583072a 0xbf20aaccef00da 0x55414182771c7e)) (q (w 0x104677806d1e26 0x1b6434089af0072 0xd5c68384df0dc6 0x33bc0a1868906aa) (w 0x13cc2fc89e705f2 0x5e40a68a2d0ac2 0x1046c0817d0af6 0x314a0aac4db0072)))) (q (q (q (w 0x17dc6d1457b8bea 0x1b06115871a8d13 0x33aa38dc5611579 0x17dc559471f8716) (w 0x24b62b4892c927b 0x11e24b1c2c91a41 0x15a464343818702 0x25962f98b9088f3)) (q (w 0x34124bdc5f71a61 0x13e45c04991854a 0x27060d98b769357 0x16e2518c5f31ab1) (w 0x5744ea41998332 0x27560a88e848b73 0x2dd2520ceb31acd 0x68c6da4a7189f6))) (q (q (w 0x29ee2f98d648347 0xe0217cc62305f1 0x17d430743818716 0x66627e81988c1f) (w 0x2de24f1cd0713c5 0x42c4eb4a8b8ac2 0xbe64c7814505f2 0x360451684f302aa)) (q (w 0xfd20aac0410072 0xe246714a958826 0x263c65e81449567 0x2ecc10b8a6e957b) (w 0x14ec2a38a1e9597 0x35f473387fd1a6a 0xe541fb8ed88a77 0x15dc2ba85230a32))))))) (q (q (q (q (q (q (w 0x29b40e2853a943f 0x21f229dc2b502f2 0xe5412283f7143e 0x188c1798b9306b2) (w 0x26bc4f289850a76 0x9ec36c86dd0db6 0x2844028806d09e6 0xa0c668819b010e)) (q (w 0x52c4d282b50562 0x137c64a8e188a77 0x66c04380530a76 0x5344d2814b19a2) (w 0x14ee1588283056a 0x50c0878cb119dd 0xac4141853b143f 0x143c5c9453b856a))) (q (q (w 0xa0c29d86371e32 0x2cd229dc2b1056a 0x18de0a583031e52 0x12402882291e11) (w 0x2e4c2ad8cbf13ae 0x156e0a584db1986 0x240078f2b012d 0x52c31b855b0456)) (q (w 0x13cc16782c50596 0x1a4784455b8456 0x287c66182b705ee 0x136c2ad810b020e) (w 0xb14165817d02f2 0x14ec1aa82cf06ae 0x55401c80410456 0x55652c8b5880d3)))) (q (q (q (w 0x10401c80691579 0x734083809880d3 0x108c18f8da10602 0x17dc1428a030562) (w 0xe6020803900d2 0x174c2e8838d1871 0x1612034cea5100e 0x2662ab89c10c46)) (q (w 0x33fa17bc1b91b1d 0x2a521abc3311d4a 0x108e3a2882100ee 0xd7466582170409) (w 0x14ee2f783231a5e 0x29522adc2c51375 0xd641f6863718de 0x1a451884f30c3a))) (q (q (w 0xc8c6ab835713e2 0x41c72040698be6 0x280c697830100aa 0xc8c2f98069050a) (w 0x2f45538cc080d3 0x1746145800f0172 0x247411880771cb9 0x23e437185230d02)) (q (w 0x3a3c789825509aa 0x2ef42e882b70376 0x1a42798357029a 0x174e11580410072) (w 0x3b5423e838b1ced 0x168c0dd81c5183a 0x8ac1ab82b1056a 0x10dc21e85ef15b6))))) (q (q (q (q (w 0x1a3230ec74b1e5a 0x37ac1c3859d09a2 0xadc0dd8ed508fa 0x18741aa8c1d0e42) (w 0x1a0431e89510e72 0x1fd427186e30db2 0x10bc21e84371422 0x5e40a68f2d15b6)) (q (w 0x136c020806902fa 0x174c3a585ef0456 0x18f417445d38072 0x18de6518aa68c3b) (w 0xbdc1518cc31991 0x5f40bc82b1009a 0x14042b080671262 0x117a026ca2d0852))) (q (q (w 0x174415b850f1946 0x2ef41de804d058a 0x1584516874b0852 0x136c11585d30c92) (w 0x136020817d0072 0x15741418a1f1595 0xa8e15a82b1131a 0xa8c14580090ba1)) (q (w 0x365c1ab82cf0562 0x8ac02682cf049e 0x2d32026c0410072 0x28c41ad835d0446) (w 0x10aa127c55b0646 0x5140a4824f177a 0x13c68880ca849f 0xd72065c1450292)))) (q (q (q (w 0x168c19b861b11ce 0xb421e82b70232 0x52402789d716b2 0x17bc06582cb028a) (w 0x4642208f2c8233 0xb34127874b0a76 0x140400a424f8196 0x156c5168e750852)) (q (w 0xb2c0a28149009e 0x192475789c30196 0x32c167824f849e 0x136c0208039009a) (w 0x151c44c40398456 0x1eb45f987b6809b 0x115a151c5f70bea 0x12cc08b80170236))) (q (q (w 0x154102821d0faa 0xc8c1428d2f0602 0xa1c0ed411b8bde 0xbde2da8491091a) (w 0x7d474f82550ea9 0xc1c32c895705d6 0x157668880ae8a77 0x1e922e8c2c5199d)) (q (w 0x129c3c645d381c6 0xa0c6a6461b9046 0x1dec0ab87548d1b 0x201e2618dec8feb) (w 0x1edc3a781570ee5 0x26ee0ab873c91cf 0x1e84039815117e9 0x27063e18759111e)))))) (q (q (q (q (q (w 0x1d8250fc0ed1819 0x53c3d24a319546 0x53c3cf4a6d8f8e 0xc746924aa38f82) (w 0x53c4dd4abd863e 0x11d45ce49bb9462 0x2c00885cc88eb 0xc746b881b91dc6)) (q (w 0x87c16789e10bba 0xb3c1558d1c8b9b 0x2d1e4f88df095c7 0x12225a6c4151209) (w 0x38c0f54b6581ba 0xd7410b8d9883d7 0x2dd62ad83231a5e 0x34325bbc283033d))) (q (q (w 0xd6a5bcc1c90ad2 0x34dc4c48b7f858a 0x9741308b7909fe 0x1d4475887b884bb) (w 0xccc4be40d781ae 0x26266848c7e92fb 0x72412084e5056d 0x1df2272c2650ac2)) (q (w 0x29b43c14aa39546 0x604465889a94db 0x2e46652889e9703 0x1b4039892b0f89) (w 0xba459c83e49257 0x32b259cc68b12a2 0x2d652e84c7016a 0x1cc25cfc0db0c1d)))) (q (q (q (w 0x2b2c7664bad8072 0x3bac23084450226 0x275c0e2862313be 0xac414182b5039a) (w 0x261c2ec89c09597 0xd6412282310cfe 0x2b2c31285f905e6 0x313415882b50376)) (q (w 0x13cc7868bad0302 0x36c58942f38046 0x17e438a8f290cbe 0x275420a888f1496) (w 0x1e8454687c304aa 0x17647898e5d1172 0x53401c87310302 0xb2c16284f31e1a))) (q (q (w 0xbcc0118e4506aa 0xb2c60442f39d1e 0x13cc1798b7906ab 0xd6612a8b4c85e7) (w 0x3c4c72e88b9105e 0x3c347228c4d0bb2 0x1cc40c08acb89e6 0xbce17980230072)) (q (w 0xbcc5a6c4f316f1 0x3a8a179ce8f00ce 0x225c41288990b06 0x2e0405788a11136) (w 0x30606089a50302 0x1cfc3da84151d51 0x2ece62687bf1ace 0x20844ea8eed1045))))) (q (q (q (q (w 0x2f163c6882b0e8a 0x9d444584a7166d 0xc4c06e8d9513d6 0x2fc66c3865912ae) (w 0x307e3ce85470b39 0x361c32c8a2b17e2 0xc4c06e82e897e3 0x2f147768bf0984b)) (q (w 0x189456d8c4d1766 0x1edc25381ea978b 0x7ae3d687bf0f0a 0x26144f28e0b0c01) (w 0x1cc5fa86590cb6 0x1d1430d88230a8e 0x30ae3c6882b1842 0x27ac0dd8ed70ea9))) (q (q (w 0x3746ca8275055e 0x19f432c89570626 0x28ac60f8d870cb6 0x7946268d870cb2) (w 0x2f142fa81eb1856 0x8c01c80c1029a 0x36f25e2c2f31b02 0x27ac3488757130e)) (q (w 0x1e7c45b8c590f82 0x5345e28c1f905a 0x360401180390182 0x1cc2444bc585e6) (w 0x1f1c06e875d04aa 0x20cc3d2870f185f 0x5340608bc51186 0xbcc6c080230072)))) (q (q (q (w 0x22641268ea28183 0x6045c0889b104a 0x7ac50c8bb2978b 0x197c5cf8b129873) (w 0x10545258c2b0e2a 0x20ac4148adb1042 0x30aa5cfc7451842 0x30e40a68b9f0bea)) (q (w 0x144422f4b9f8046 0x16b677885ad187b 0x2b6c6268bf1087a 0x29044f54c478c4a) (w 0x31342a389150b3a 0x313c25386108b3b 0x21ec445831304aa 0x19f42ce879d0eaa))) (q (q (w 0x255c515898513ca 0x31346c386590cb6 0x2e7c62385f503ca 0x2f14060814d1872) (w 0xbcc6c080230072 0xe40a68bc5183e 0x3061798d810046 0x1c3c4508181185d)) (q (w 0x30446188330f4a 0x36040a680230072 0x169c15b40c185e6 0x30241658b7903cb) (w 0xbcc06089810392 0xbce01c8dac8183 0x87c59381b11ad9 0x3042cec35b06be))))))))) (q (q (q (q (q (q (q (q (w 0x2e7e2ec882e8c23 0x87c30889910681 0x1846060835b06be 0x5240878cbb0855) (w 0x2db2215c98f028a 0x292c44787150bf2 0x22e43d0841513aa 0x31342ec8f131cba)) (q (w 0xd4c13682171c92 0xc7c7844353848a 0x39244dd835306ba 0xb341628e8f1c8a) (w 0x10ac30880230596 0xc7e06084f31e1a 0x30429b8acb1d1d 0x1f0218fc31f0046))) (q (q (w 0x188c68c41eb83d6 0x1964309887a86a7 0x87c5b983408c23 0x2d621a0c35b06be) (w 0x184e02780091936 0x117c28a8ac30b65 0x275c2208945050e 0x5140a4804f0c26)) (q (w 0x188c2d38d0c8a2b 0x20415b8c2b17e2 0x361a2d9c1eb189a 0x3084520835d0a76) (w 0x6ec6c4453b848a 0x14ec04085b31856 0x20662681eb1376 0x220c3ae89d51125)))) (q (q (q (w 0x230c45e87a50f8e 0x17d42d640818102 0x2040f5cd15087a 0xb341658515049a) (w 0xc7c6c080230682 0x8644fd40818182 0xd7c1ae823d05ea 0x7244c0856904ba)) (q (w 0x8a040c0c10102 0x9760c380c1975a 0x11142f285d90dd5 0x4140808731100e) (w 0x88410b868d025e 0xb2c1628b5104da 0xd6c011803906ba 0x2046c0832104ba))) (q (q (w 0x370450c8884825f 0x176444e88991d46 0x1ee444d87511196 0x61c0bc88251142) (w 0x8c01c8081029a 0x36ec723425d825e 0x176445c42f583ea 0xf0c72e42f585ea)) (q (w 0x239c3fa8547182e 0xbd66268b9f05ea 0x176418fc2550eb1 0x1b8445c42f585ea) (w 0x10142ec882f0eb2 0x1cc417a84b509da 0x39140118c4d0072 0x13cc7868e491d1e))))) (q (q (q (q (w 0x194166808103be 0x31c217ac12f04ba 0xada1a0ccdb16fe 0x7341d385790c16) (w 0x3dc0a489d716b2 0x16b606589f9028a 0x22622d9cbb30f81 0x36ea305c8251d46)) (q (w 0x1e0c3ae889302ae 0x208a309c8330e1e 0x20ac3a2882118e6 0x3b9450f8d7c8d1b) (w 0x2d2370c3070666 0x8840da8807134a 0x1a34370835d04da 0x313416682c50c16))) (q (q (w 0xb2c12685b303d6 0x8c2d6803900ca 0x151c0768df4816b 0xd743aa874f060e) (w 0x9146108eab04aa 0x9342d981eb016a 0x2d601185ad00ca 0x2d43ae82550c25)) (q (w 0x16cc0f58c4d059a 0x8c2d68065049a 0xd741228dc0816b 0x1d5c446833302ae) (w 0x20b445b8e670efa 0x9340f585b3016a 0x19416282cd0596 0x97417a85ad0046)))) (q (q (q (w 0x2d32032c081025e 0x794032808186aa 0x7244c0835516f2 0x47c37b406580ca) (w 0x192c589809d0242 0x105452587150cbe 0x1f14626875b04aa 0x5340c381810f46)) (q (w 0x29bc68640b59102 0x8c458981bb01b6 0xd74340865f042e 0x349455e871502ae) (w 0xb341658a4b0f02 0x167412a8415058a 0x230445d80b50eb6 0x1f1444088170106))) (q (q (w 0x22ec78680b50856 0x2d640b88c109e6 0x9544958a170911 0x1e8c3e2875b01ba) (w 0x23040a681870302 0xe444f80b51062 0x47e03288c9102e 0x220404183590eb5)) (q (w 0x14dc45d8f0d0f8a 0x20c440b88c109e6 0x227c08f88c9016a 0x2d603288170072) (w 0x10141df895f1101 0x24ac4828c1706b2 0x145208fc54704aa 0x1d6a090c0cb0b5a)))))) (q (q (q (q (q (w 0x360445d8831023e 0x205c01c889f016a 0x19603288c11192 0x19205ac4f31a19) (w 0xd5468681e50102 0x1940e489810ad2 0x206401c88a080cb 0x4be6df8750823f)) (q (w 0x22e20f2c2c517d5 0x7ae3d0882f1d32 0x2cec55e8b7f1a49 0x604398424d928e) (w 0x26e4626425d8072 0x9b62b0806d19da 0xefc17ac3a10841 0x2a14242887f0843))) (q (q (w 0x196425380df136a 0x22e43e189c1111e 0x1cc42ec88c70f42 0xe451685f904ba) (w 0x61c398442b80ca 0x8c01c842b0b3b 0x97612e80228857 0x4f432c895703d5)) (q (w 0x1e8441787c301ba 0x10943a141eb918e 0x17640f545ad8742 0x974060826d03d7) (w 0x10ac011814d00ca 0x97601180390b3a 0x2c9424284211101 0x37c5fa8659136a)))) (q (q (q (w 0x17e445d88911a86 0x255c74d442b8f46 0x20c406e813d0cb2 0x1e8c3e2826d0856) (w 0xe444f81870302 0x53412e88c9102e 0xbe212ec065145a 0xbe629b8a2d09e6)) (q (w 0x19c59d85d11d99 0x9b44dd81ea8857 0x3042158e4908d6 0x306032825d05f2) (w 0x3040c681e51d99 0x306032825d00ce 0x12bc258871f0725 0x125c12680a483d7))) (q (q (w 0x22c44368ba303d6 0x2960328039113e 0x2940c681e51a49 0xbe401180c10f8a) (w 0x296032806704ba 0x1e343a2807317e9 0x1fe458140c19046 0x2a9c21783e483d7)) (q (w 0x7643488c830da6 0x7d418980e317e6 0x1e6444c888513ce 0x6040bc8825023e) (w 0x4ba126c0230072 0x22145f98691130e 0x47c3dc87991132 0x5340118039104a))))) (q (q (q (q (w 0xbd4744412f849a 0x7644c383bf0786 0xa8c6d784a70d22 0x1efc3db81f50626) (w 0x9763d687850f8e 0x2c9424284211041 0x30406f8659136a 0x208c30d878d1056)) (q (w 0x40de40c19066 0x65c33086830cde 0x13dc27d85888003 0x84414781d10002) (w 0x245457c82eb0466 0x1b9c342400183ea 0xf7414d82790a9e 0x2fc303860503e2))) (q (q (w 0x129c17581250246 0x1e743bd8313184a 0x4960008123917a 0x224c44589eb0f2d) (w 0x261433e8d93024a 0x196c32989571456 0x4960608d870cb2 0x4bc0c4826d04ba)) (q (w 0x534011858b0ada 0x19f4000412f849a 0x196432d89571456 0x3b40398dbf0003) (w 0x1ee444c88850ea2 0x9340978187104a 0x8c01c858b029a 0x275c69b8c30825f)))) (q (q (q (w 0x145407a804f031a 0x32c0a28149058a 0x36fa0cbc56100ae 0x1a444c3875101ae) (w 0x1e6444c888517e6 0xe4412811f0f72 0x58c12e411f8046 0x7463c287610e7e)) (q (w 0x9b40e889bb0249 0x162c2b6811f08d6 0x28b42b08d150046 0x60768000823f) (w 0x305c27885ff0df5 0xd7434282450dca 0x2ac183828f04f2 0x3b40fa8af905d6))) (q (q (w 0x8cc64583f8824b 0x494347867d0d7e 0x5041248d830786 0x7d413680ed0002) (w 0x34dc6be8da50fbe 0x79460d83410ffa 0x4bc0cb811f031a 0x15c68a80230072)) (q (w 0x162c2b08a2d1b02 0x15fa052c065014a 0x306461880950302 0x1104553411f89e6) (w 0x26240ce8095024b 0x8641ae811f09ca 0xb141668c6d03fa 0x90462e83551812))))))) (q (q (q (q (q (q (w 0x341c0e48c7b13a6 0x19405282650aca 0x17cc4ef848a80cb 0x4e2052c3231aae) (w 0x24c201411f8966 0x341b6801306de 0x4e648b87be825f 0x12220a0c4b305ed)) (q (w 0x1e8c3ad80dd1256 0x5020e8c023142e 0x7420a0c5ef087a 0x8c460875b04aa) (w 0x1e140b1873e83a3 0xeca0f2c9bb1462 0x294032421192a6 0x14442cf845e8493))) (q (q (w 0x8c01c885708ae 0x15410288dd00d2 0x9241428d2f0602 0x19419185f3131a) (w 0x92603b891480d3 0x2cc2126c2f30045 0x10f4147c0771906 0x2e0479687511a3e)) (q (w 0xa6e2b388751136 0xa8e04180011c19 0xb16151841f1109 0x159c43a829b0f72) (w 0x9342c5874b1016 0x226444b882503ea 0x53403480230072 0xb2c5ba406980ca)))) (q (q (q (w 0xc8c1ae835b14f6 0x162c162424d8ab6 0x1dd46dc856710ea 0x1ee45d6874b1016) (w 0x225c412889f049e 0x93401180391132 0x292034c06500d2 0x604032898d0236)) (q (w 0x208a052c069030e 0x20844ea8335023e 0x1eb43c687451836 0x122208dc82d1056) (w 0x47e6268c571d56 0x3c4c3d0825516c9 0x3b2c0e88e8f0bb2 0x7460118c4d03ea))) (q (q (w 0x19c786811b12c2 0xd5c0c3814d09e6 0x294034818100ca 0x36c1df80cc849f) (w 0x10f42598491091a 0x1d1441089d51046 0x20ac3d6878d0ed2 0x123214dc5ef105a)) (q (w 0xf0c3db843d0966 0x343c6b38b31077e 0x31342f787c10f6a 0x17543a742c58302) (w 0x30f40a042cb9b26 0xb2c4464141887a 0x7d4162811f0546 0x31342c58187029a))))) (q (q (q (q (w 0x19b4380411f8302 0xa42a88527037a 0xf0462785750462 0x279433e89bf03e2) (w 0x105431d8029819a 0x1d54076865b04aa 0x22ec43d87bf0ef6 0x47c4458e87116e)) (q (w 0x2b6c626829b0282 0x8c127874b0bde 0x6040c38189014a 0x1a403285fd029a) (w 0x2d1c264811a814b 0x33660d833506ba 0xd7208dc1e503a1 0x47e2648337168e))) (q (q (w 0x47c235811b12c1 0x19c7868537019a 0x9342ad806909e6 0x2512066c065014a) (w 0x46608c84411dd2 0x13b430f83e914b9 0x202c14d84c9066e 0x17bc56d8829103e)) (q (w 0x47e1e18b308237 0x1cfc6b387b7082a 0x62662687c10f6a 0x62429d8d930911) (w 0x196a0c4cc4d03ea 0x364c20a863b0052 0x1d544458e870a76 0x22ec43d87bf0ef6)))) (q (q (q (w 0x5040f28189116e 0x313408d85fd08d6 0x934011874b0232 0x17bc0348adb014a) (w 0x187a014c065019a 0xcdc276835d0e46 0x3342f780290992 0xa60328069014a)) (q (w 0xa42b4874b0101 0x1d2c6d6402980ca 0xa42b080230072 0x15842d6406980ca) (w 0x14846b780988103 0x33e418381bb1e12 0x1afc12282eb0466 0x196c24489570cfa))) (q (q (w 0x361c6c98e5d0cb2 0x348c2b081f51d96 0x61c136808112c2 0x24c40a680690302) (w 0x8c3a584f300ce 0x1940148561131a 0x6e42608ba280d3 0x1a42ad89c31b4a)) (q (w 0x140403380230072 0x19451684290a5a 0x2acc61d40698052 0x25415b8181017a) (w 0xbc0d482cd07f6 0xad419a89c30132 0x274c2908c5d0482 0x9940e48cf918da)))))) (q (q (q (q (q (w 0x19c279850100d2 0x1584516874b0852 0x3172014c0650052 0x2d2c3d74069837e) (w 0x5c43a340998b86 0x8b47168232814b 0x31e40ba8cae819b 0x206c0b987688233)) (q (w 0x50649f8cf08237 0x62624e8b891bf1 0x6a615b80bd1775 0x17cc181832b1aed) (w 0x6e41008d768373 0x7bc1838a0c8373 0x6720e8c3050602 0x93618183010506))) (q (q (w 0x241a127c8f5069d 0xb0c71b429b8d42 0x1b8c2f1829a858b 0xa6e12984e3156a) (w 0x1daa165c639120d 0x39bc3d740a5814a 0xbd608489d685e7 0x121424184490795)) (q (w 0xbe62b5840285ef 0xd061a885e30aed 0xbcc0b681610f09 0x20e40b087b485e7) (w 0x17cc196824c8783 0xa1c2218bf68797 0xf9602c83fe87bb 0x12741fdc30f1719)))) (q (q (q (w 0x1a6131806887ff 0x107e2b2826317d9 0x37a2126caef0499 0x159449844218c2e) (w 0x10ae05e82b08853 0xbd222bc4130e89 0x5cc39d42f5821a 0xecc3da448b82ea)) (q (w 0x5ac3a344af8f7e 0x2102079c0f30f1e 0x52a0b5c7bd02c2 0xba2258cc3300a2) (w 0x1a7c348834d084e 0x13960bd8148884f 0x3042293c275146d 0x283a296c1f51252))) (q (q (w 0x14de0e3808f0ad6 0xe8a29dc5f11601 0x153e0048c13088a 0xaca0aac00902a9) (w 0x159c2d5851f0af2 0x14c200455b9832 0x167606281328aff 0x25922d6c2870d45)) (q (w 0x32e452345b38506 0x12322e8c467002e 0x140c2c045d587a2 0x44c24945ff8a02) (w 0x94c4b4461387a2 0x3c9c57e4617920e 0x13cc2b781a08c77 0x17562ea8cdc8adf))))) (q (q (q (q (w 0x2652330c2530ae5 0x19b667782850216 0x1a165078055091d 0x366a346cae917a5) (w 0x7bc31446a3848a 0x22c443683928c53 0x2032370c46908ce 0xd6237dc95f07c2)) (q (w 0x43c0a2435980ee 0x1c8e0b4873a8e03 0x17d41c6843b19b9 0x5940b7873c8877) (w 0x1c8e391875e8e63 0x1d0e3ab816f0ef9 0x1bda3face4b05d5 0xc6c51f47f984b6))) (q (q (w 0x202e0b78018900f 0x20ac41688071065 0x42c38248078f1a 0x96c3a2480d820e) (w 0x206634d8a4a902f 0x237645488650725 0x52a473c6390695 0x272c01148f5811a)) (q (w 0x1c8e3988722920b 0x1cc63b481650f19 0x22f444183b31125 0x174e2e98892922f) (w 0x1d7a487c90f1115 0x7d4598492b82d2 0x120c48749538786 0x25864c289b5122e)))) (q (q (q (w 0x1992103c2070b09 0x82c27e86c703ae 0x11242198bcd052e 0x212a105c34d0c0a) (w 0x20ec421883909d6 0x1f02332c8450f1e 0x1ed43df878509d6 0x2cc10549658f6e)) (q (w 0xbac4b082e9032a 0x1a5c4c28957139a 0x364c6c386590cae 0x120c34940b392ca) (w 0x28220cac9b512c2 0x1a5c32c8985139a 0x48c44546938cae 0x48e6c9802303ea))) (q (q (w 0x25860ae81530e79 0x1dec3b884eb0ee5 0x13ae4b2814f1546 0x1d724b4c0ed0905) (w 0x7d46dd498980ea 0x9146708d7d0fbe 0x36e43dc499584d2 0x36924ddced30eea)) (q (w 0x26ec16b8ce106fe 0xf0443a437f84d2 0x22640b088428783 0x27060b0883a9377) (w 0x226c3a88d1f1741 0x5d43a649c3907a 0x1fe24e9c8751072 0x22643a8830f1a3e)))))))) (q (q (q (q (q (q (w 0x20ea3fcc83d1136 0x1a0a4fdc74f02ea 0x75c12b828d0156 0x2f341a688d905d2) (w 0x1cdc350865f0c7a 0x20e4076830f1dba 0x1ed443b887d10e6 0x2bfc4ad8a3e84af)) (q (w 0x226464187b9061e 0xa3641e889b110a 0x1eda341c6d3084d 0x26ec3df49c19382) (w 0xcbe1978df69377 0x1ee40768b1d0ea1 0x226c44288991906 0x1a6e34d8a3e9413))) (q (q (w 0x151c385872d0aea 0x28c64a88d1f143f 0x226464187b915fe 0x1d5a520c89b110a) (w 0x3772523c7c102be 0x1a5c34c8951130a 0xb0c7258a15178e 0xc3c44087711796)) (q (w 0x20e4234846b08ce 0x21ec441887910e6 0xeca50ac49710ea 0x26bc4a883f5137a) (w 0x145406549bd8786 0x17fc537cbcb0a2b 0x11a423384e914f7 0x17dc2f7862309ce)))) (q (q (q (w 0x32a42078750957b 0x28d43638005072e 0x3c407784490866 0x26141d984810c0a) (w 0x1a5c34c89af12a2 0xc3c4f18245179a 0x1f8441e83d907ce 0x133c450889510aa)) (q (w 0x162c24b83c3157a 0x17bc50a84530c46 0x119c2748a6e800b 0x2214444839788d2) (w 0x162f785f7000a 0x17bc44c88a5072d 0x1d1a002c0050bee 0x9145e687af1626))) (q (q (w 0xc341a743979b5e 0x197c1cb87a51096 0x36bc1d986d50d42 0x2c4c3a74397848a) (w 0x224c41d8d930d26 0x2c4c3aa46058f6e 0x22f4421869314df 0x18146d783970f7e)) (q (w 0x119c2ff89e31796 0x2f321cbc49709ce 0x278c36a82450d42 0x320c3dc83e715fe) (w 0x22844428899107a 0x125c0028397099e 0x17bc50a84530c46 0x51406d83b2800b))))) (q (q (q (q (w 0xeca349c9510c0b 0x19941878b2f0d06 0x25345e34abd892e 0xb0c18786071587) (w 0x1b8442087790a8e 0x2af42638bcb11ba 0x119c2358453092e 0x1b341d944c789d2)) (q (w 0x273416185d3069a 0x212c46487831796 0x11a424b84c7116a 0x2d0a263c46708d6) (w 0x151c16187971586 0x20ec44887731796 0x23764448893111a 0x11ac2348497098e))) (q (q (w 0x2fc36444c788ce 0x1a2c329819505d2 0x17042df86970d32 0x1e744fb8bc701c6) (w 0x1dec5e5830f0586 0x22f444588431176 0x11ac23384c7114a 0x17bc2c5849708d2)) (q (w 0x22844e18898817f 0x142f78a15017e 0xc3c3418afe817f 0x19944b28daf032b) (w 0x3b40ca44c78786 0x131c5e587bd1082 0x37620cac3c3092e 0x1f1c5e589cd0586)))) (q (q (q (w 0x22d442588c90f06 0x237424b83c3032a 0x1d43aa4195892e 0x22f44218bcb0166) (w 0x119c0ca88a50f7e 0x162c24b846908d6 0xa3445040b38bde 0x1405f80b3032b)) (q (w 0x162f78497142a 0x2f2c3b881650f29 0x21e441c846b08ce 0x5943ce40b390ea) (w 0x11a42338a7a817f 0x17dc2f7862309ce 0x69401144c7829a 0x32c6d282b904be))) (q (q (w 0x21542c5847d1cc2 0x228418788990fc2 0x2ca4122883d0bde 0xf9c2af89e303d2) (w 0x131c2678897070e 0x53422985ef0c46 0x28fc3a144c7800a 0x2cbc1d989510e5a)) (q (w 0x1e5a2e0c30f029a 0x17062e0877302ca 0x6dc0d882e10195 0x53424b85c11796) (w 0x1706234846708d6 0x1e0c5e581650f49 0x119c23585c1116a 0x19944208bca8b83)))))) (q (w 0x1dec5e580be8d07 0x119c34185c1114a 0x1fe445040bf88d6 0x17bc24b84c7017e) (w 0x5fc0050166 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,710612040883680386502258581518),(1,4427691501835755520039),(2,41709457540520814290509406749397049376),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,80273610948624),(14,9335178533706638016542),(16,11143157505202449629224),(17,1425454),(20,2031809),(25,9187370363149542867079),(28,12952805423),(29,13023838208638473871374),(32,106113476075567),(38,1008875043591921760),(43,1135039613222002857),(47,1117005965338992655),(49,16980238523),(50,16913465537),(51,1581225),(52,1085498363825430667),(53,136905372827856),(55,1094498417932353582),(64,8892348580752740696222),(76,864778000075071521),(77,132505044336841),(82,864774697848930337),(87,106664977121418),(88,1683603422718953213516427619811334),(89,66800752466070517507014689),(90,9150675063627129880742),(95,41709457540520814290509406753625210939),(96,41875570485078241047523603531832754207),(97,6789217058629136621704),(101,12349341855),(102,747778050492341194612722188326),(104,136355885326525),(107,123155906789409),(108,264946673867810079443064709137),(115,14698537107),(121,105563586043937),(140,58034896418080613427060769),(141,7084387477404552478753),(143,264946674421302474197661204494),(144,76171477315288861274013855),(145,284378443695781949777675871130593729507472833494908959),(146,16309149843),(151,1071970523855306910),(156,91280762353413122446049294),(160,1932106369059119136),(170,133055537864839),(179,8855139800492855271457),(181,1031429878388105249),(196,4612208489316584226848),(198,1085473624679514269),(202,41875550200192758055314366548620836923),(203,623996742166850859006384406687),(204,4612231018310374096936),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,299613830707999702000601530415),(210,18943669321190374361728578988364128290),(211,14905419600110310195234),(212,133055068455078),(213,8929210533805754319027),(220,9335079424827686338699),(222,161630893957126),(232,5071065444290491200995693122813966),(236,27808651491857247890653210),(237,7490215850328657715346),(239,1089973375143764125),(242,86871888822305),(245,76171551124784806201368786),(252,13355924648406880313355),(253,130855172120675),(255,601696894136758918143689146432),(258,95669055742090),(259,72846562218811482409656486),(261,34714232176000836032636528504545024312531860324370),(262,16616688737389691836617105506075492358),(264,13023883251782714515482),(266,9224218816400803995787),(292,91277847339953085911261201),(294,75565021909394468753326214),(295,19647258394225192691089440),(299,2810220602312744153692467390373186354983428128),(300,123616834470152191827386402),(302,2810235578891436127871028420975436709379702814),(310,1085491215857999887),(311,131954281685166),(312,8412728724089973891266),(315,12550717587),(316,1378164161628233746),(325,1089973376486105234),(326,39881383673102818053686491022726234171),(327,304929226402487328758542961326874851360785),(330,9335174030106943537182),(331,114859759342597481028821024),(332,136902151209120),(333,36574175444396339576037408),(336,87971601817739),(337,282282671080404632231871774751),(354,106692168201999357554458649),(357,13614206068893428342816),(363,106115020071065),(365,619043469044415206315850285190),(367,95668250337414),(376,6973675491067398676618),(377,864778000343506977),(378,120407194820742),(379,470970237928200221631537325737655631298570),(380,932356186829086862),(381,8781492448434473623694),(392,136350045986846),(395,67132504457827065467285634022837059613),(399,1089933789570146351),(407,1121502422235349149),(412,9335178535359059763357),(416,911220587444230069240163860512),(417,623997344747949569275357003930),(425,1099011915781652647),(426,12953444521),(427,1139542660073562286),(428,37783101309046414865981457),(432,1085487370924056752),(446,297140974714950986839901093940),(447,596754805902692155889697398817),(448,15101141145),(459,2810221966765667264509739019717463339105214496),(460,179225227747334),(462,136904365957321),(465,14094557319),(466,130857454657671),(473,12765628834750780792858),(475,130857051955366),(477,136905372827824),(480,8265069192108837552161),(484,7343049349592778218679346689310730),(485,76471716269585346923151494),(490,113263389532298),(491,71939129979843309844152458),(494,133605831172243),(498,1071971074416402571),(503,9298244511517264969869),(509,37783396411922745173434400),(511,37783396411922195417620512),(527,132502896591017),(528,5132046388762307148335130596581552),(529,100952906834102766394621999),(531,15790705694060463783962),(532,139104395944111),(533,14161477779),(537,1522279351851835410),(541,1094495670428672206),(546,1089990970819895442),(549,8855301930079440609313),(555,837722862441324602),(557,7600927850414807457873),(569,75264524628598618993475744),(570,72846193360509894789431449),(571,9335174027362191507637),(572,75566239389998634444882090),(580,14508844018487257410519054),(581,83569393803297),(592,616566981956874076480680198176),(599,104579684166843116713918490),(600,8080520683829738029195),(604,8412710713539151020189),(608,9335079445721964413122),(613,9335079443521531822237),(617,1135030266232520860),(618,1585329197751205905),(619,1135028616763613340),(626,123705729720462),(629,39881261948920126762786850284207611933),(632,23757471843),(633,1982691),(645,133605360918667),(650,76171477315259172715225244),(658,869298093987979421),(659,11585361481450796834863),(660,1621361843598065703),(662,2170378777931900061016850704842769),(667,932347389192257671),(669,76473708765689470978318541),(679,133055538389127),(680,13429788191944845393964),(681,13429788193594314162220),(685,8966198599745780891814),(686,873799493518352522),(687,76171219038349435975999696),(695,124807858438278),(696,4169450606599229530144),(700,16108036281),(701,134156727894235),(702,20771479611373918284407259527203119136),(703,8781587041621317828747),(705,125358218403979),(708,13355929156955920621615),(718,4462655056206179551408873255616652),(726,137455262777491),(729,9334894770095198986378),(732,2398328957001978265617),(737,864774697848676383),(740,9298140884736309698590),(742,9298280515572386455729),(744,1026944423991804051),(745,9298140883638609731611),(746,9224362949183415107723),(747,76171551124784806201032882),(749,27381399666),(754,1720455),(767,132507124932816),(770,104577987070900181467357263),(772,1121527164266995881),(773,554659404142312324059529347119),(774,132506722255014),(775,133605965389978),(776,710639846841555762831664848922),(777,9224362949183079407755),(779,34154552733070276633559054),(781,8043618171438351753274),(782,1950091627960090650),(787,14351864145614343323654),(788,1860080661596823626),(789,14499438098204019736582),(790,124805778129034),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,1117015866783367320),(796,3023169),(797,1117024664956977350),(798,3547451),(799,309519165923766794971811274812),(801,3219725),(802,1089984367172116495),(803,3481873),(804,16980517051),(805,3547409),(806,2351385),(807,133605428519114),(808,1080977168656080974),(809,3416349),(810,75566276283478535056892043),(811,3383583),(814,14315123807345938333762),(815,3547423),(816,13577312604388730609711),(817,14647165183078376472610),(818,623994323392716799523829579835),(819,26307657842),(820,27112964210),(821,15973703867),(822,9224466514379235483782),(825,3350823),(826,3187043),(827,15302516878),(828,6146189136449948229232385472061454),(830,3481903),(832,3547439),(833,343044507260268914860316830354917063917627),(834,39548995546995263852230228404205830286),(836,134156727763131),(837,3383611),(838,15973761193),(841,124827494549445220143685711),(842,80273610948675),(845,940892766431206530451080183857),(848,3547457),(849,1071952929722081323),(850,1126036812349587634),(851,3219811),(852,14647165200672710262850),(853,14942313105852063088706),(854,15052993570294320398402),(855,3252579),(856,1121502422638133421),(857,3318087),(859,2434178864865468816020628893401122),(861,3023183),(863,3481935),(864,131954280636463),(866,3187027),(870,2842945),(871,10588913034053053702170),(873,3514715),(875,80273610948709),(879,3023201),(880,123709286875256),(882,3285347),(883,3285357),(884,711649014735487006),(885,1089951383434608754),(887,1585329197751541792),(888,123158188507169),(891,37783101309053563100954672),(892,2973999),(893,121510666305743),(896,120409073909919),(898,1080944184179867760),(900,1080949678986108956),(902,8265127720761850642528),(903,1135009369000632363),(904,1116972981198831736),(907,1126033510123397274),(908,136905372590285),(909,16175087785),(910,80273610948714),(911,138554640179401),(912,136355885244595),(913,85772108046369),(914,9335174022963406790850),(915,1139536065151606978),(916,436892596644823057),(917,15235432615),(919,1878069771338743868),(920,6862891440529069260833),(924,3383659),(928,11585118278274758623261),(929,1080947480969355297),(933,16980533486),(937,111225787599529899735777297),(946,684627416971264024),(964,1026919683100868776),(965,1130540411842740422),(980,11806208973589243494429),(981,76473561164692741804105885),(996,8892357580805304344770),(997,1139547611231699122),(999,837749804301860922),(1001,864771402066083904),(1002,1139540462862344379),(1003,95669055742107),(1005,927821796849270862),(1007,981883686357368922),(1009,1008886590141939808),(1011,9224214307853307166858),(1012,1126015917870137491),(1014,109411771653769707727052827),(1016,34156139261156903793066016),(1018,777492238729148972721857060906),(1022,1135006073687965820),(1023,1139516821147566234),(1026,16712106153),(1027,940910601038799641240698101818),(1029,5387070839943407607833),(1030,8855279415932480438384),(1031,626472622208523625060424384684),(1032,130857052004487),(1033,1094495670428213395),(1035,837731657460432945),(1036,911182205488357403853501104189),(1069,1126033512673747122),(1070,24181431311140196295327758),(1072,23879015370781403396653070),(1125,1008901981626695729),(1126,109412398870107956040917039),(1127,12322934001327489499206),(1128,9335178530961013186717),(1129,2629919),(1130,309519165813032273038830600224),(1131,1292568831210160160),(1132,10551947470165694996502),(1133,1292568830941724704),(1135,8264979067335235330075),(1136,125358017364121),(1137,3383599),(1138,1585320400517603359),(1139,1661864000654606384),(1140,130857453543463),(1141,8043618171433854951451),(1142,136349643333656),(1143,1080950778497736734),(1144,539769061058762446553242501160),(1145,309519165923789313519569469472),(1146,113810125045895),(1147,1458233),(1148,4169432588349073522705),(1149,8781677116362912743566),(1150,9335079443522806939842),(1151,68916594069877852527411339),(1152,1126033512673271955),(1153,34155991763780352463994912),(1154,11409670190),(1155,11806425149669892284448),(1156,8855419025868775497821),(1157,2482463),(1158,8855139778499468304443),(1159,114856808282398596600119356),(1160,10551947470165694996494),(1161,86441775180659589822799886),(1162,11142315338119512449038),(1163,104581381537576550012780570),(1164,1026944424931451074),(1165,8965991420966902775942),(1166,15571108047),(1167,11806479192865622130736),(1168,1135043461982617785),(1169,1130536013192077488),(1170,596759038434490537482842063042),(1171,1364608281359892494),(1172,1445688469694529562),(1173,5756068733877083111441),(1174,15571108015),(1175,9335178538109382574258),(1176,16980492507),(1177,19647258394216945615552526),(1178,37782916796570231252451357),(1179,16778911919),(1180,1139547611231748280),(1181,123705729695897),(1182,134156727894203),(1183,3514721),(1184,2892097),(1185,1445708812874547232),(1186,91270203826323),(1187,132504104542368),(1188,2744623),(1189,1292586425543950368),(1190,3121473),(1191,707150362641645626),(1192,3383643),(1193,264946674421302480245042307086),(1194,9298280542513306992820),(1195,3416379),(1196,2580767),(1197,3121499),(1198,1134987379708313724),(1199,13960339658),(1200,85766269313055),(1201,16712007861),(1202,594277112914921742121356976158),(1203,1589806406616612896),(1204,12765561280206010277919),(1205,9335178527110843547804),(1206,8264857495984155508782),(1207,8892357587952331268290),(1208,878304192523108507),(1209,137453719216323),(1210,139105000005852),(1211,76472860111863345319526560),(1212,5132068675008003042503825859084482),(1213,9298276039463032807609),(1214,869290946961080477),(1215,1458351),(1216,2048175),(1217,34156139369243293977493518),(1218,3416445),(1219,3514655),(1220,1134975281120141327),(1221,139105000005820),(1222,16980492475),(1223,102815075917971),(1224,1548469),(1225,1126033512875180210),(1226,328068427089620583156458788537277316595726),(1227,1589797059895312398),(1228,1589797059895279630),(1229,7084265876919165763648),(1230,106662426919046),(1231,29319845736435871566487583),(1232,96217939001483),(1233,102816082550923),(1234,195),(1235,113811198828698),(1236,136355683762240),(1237,36271648728982117673140258),(1238,19647258394225192422604814),(1239,3383631),(1240,2892111),(1241,3579028681705249832974),(1242,3416411),(1243,1135044010932404336),(1244,130855844044942),(1245,1008911880251326497),(1246,1022586835349055243417073352783),(1247,24181431293125797785845777),(1248,8043645194133748531233),(1250,9224362949183415115915),(1251,71938761044959085263569030),(1252,15570878639),(1253,11745443982),(1254,1134992872366907451),(1255,8929061886975671803965),(1256,16980517083),(1257,1008919579114192929),(1258,34156102417216046910119953),(1259,9799024774),(1260,137455262802130),(1261,9261351020069498773677),(1262,9334975834338937225364),(1263,1126006022265544878),(1264,16711983288),(1265,8892402621749313159344),(1266,3481969),(1267,1135030266030686301),(1268,114363102126215),(1269,94905289007684416478355482),(1270,11806208971939372072977),(1271,19647110820272602746191886),(1272,136355885498548),(1273,87421711761561),(1274,864792845160399020),(1276,87971601817747),(1277,981890278393331745),(1278,9298244511517264707756),(1279,1126002723596443802),(1280,19647258443769736931311642),(1281,16308986022),(1282,9150593983438124425377),(1283,842260551895302160),(1284,4868332967908058691287676457803808),(1285,11142315338119445266446),(1286,19647258394225192691040270),(1287,8781487944834846146698),(1288,131955220553809),(1289,32340979549720044529565710),(1290,41875164819551380981971012509434863648),(1291,1116994973847191595),(1292,16309248207),(1293,76472970792326687394119834),(1294,113810192195719),(1295,1020120928945470868044624134224),(1296,3481963),(1297,32342381569829139229523994),(1298,1139548160517701813),(1299,109411771653779054783848495),(1300,32644945066126123295170586),(1301,3416427),(1302,2048241),(1303,1950091627960090666),(1304,57659808087011576721271790210133000284),(1305,137453651910810),(1306,34458075586179676921987090),(1307,11585037196439035723823),(1308,4169450602747650113553),(1309,131953072807985),(1310,131945757810735),(1311,14020088508102268911676),(1312,326708295050058285798105124972856332746811),(1313,75566571580014598082756672),(1314,1121523863249158325),(1315,1080950779504500769),(1316,133605361270938),(1317,13577366650333239574576),(1318,13893189774),(1319,8412728729038447247554),(1320,7084252354570109820987),(1321,14094229639),(1322,125359158345932),(1323,125359158337730),(1324,133055538421906),(1325,986391134476787871),(1326,125359426732226),(1327,1013430876397363357),(1328,75264044999732556069077149),(1329,1359923),(1330,1116998273120706712),(1331,7084387452663326171179),(1332,136905573081145),(1333,133603213525146),(1334,9297870667662847082529),(1335,10552015035155221831706),(1336,307042983687456028022492430370),(1337,1139548160517701693),(1338,9335178537559559864540),(1339,3579082717203525926944),(1340,13577348635934797078569),(1342,1720521),(1343,157786428899360),(1344,1126020317460406426),(1345,133605831098555),(1346,104576031414278396255133725),(1347,75565981279710536562999490),(1348,11806479192865420607517),(1349,616566981956874076480680189984),(1350,1089970077414260850),(1351,4169401060405050687502),(1352,13356005721448725102666),(1353,1121528814340014256),(1354,12322861933837510909966),(1355,32342381650910976496189482),(1356,157786428801056),(1357,3579028655864109285390),(1358,9298244511517264969932),(1359,5821670599716483247289810708561946),(1360,16309403835),(1361,8855148809893817745441),(1362,1139544862452711644),(1363,1720527),(1364,104576695564622343550132250),(1365,71938761044959085263642782),(1366,1071971074416271499),(1367,190771777732640),(1368,3579082731498653351962),(1369,123159598211278),(1370,4169432588351288246304),(1371,3579028681705518579744),(1372,1126002722589589565),(1373,13577312604388730871887),(1375,1585320400450560032),(1376,1630397080600928354),(1378,19647258430245742634549270),(1379,15975317252734481530905),(1380,11342651527),(1382,113810125045899),(1383,1134975281925840971),(1384,14020088509751939129436),(1385,1292583126337929242),(1386,16175087817),(1387,136905171419337),(1388,136905372745935),(1389,2048207),(1390,11806425149670160719904),(1391,13356171399),(1392,111225344855148633803726895),(1393,1121528811319959733),(1394,37782510941170765541015584),(1395,11879653542),(1396,130857051824297),(1397,136905171419305),(1398,226505905635408),(1400,16711688358),(1401,15638085816),(1402,1139547611231781084),(1403,1126030213669077197),(1404,94904624852840169098043423),(1405,9335178535360469369037),(1407,12765561280205473407007),(1409,76171551124784806201295058),(1410,1508759207657734176),(1411,29319845686895725909377038),(1412,3579082724901046706193),(1413,1139516820946280621),(1414,1418702609883824188),(1415,133605831172274),(1416,10738720907),(1417,10551893412126692425745),(1418,15302631633),(1419,123617277192009961460531234),(1420,4612172457219889520669),(1421,8265069139324829949967),(1422,34155069322960886986653713),(1423,123705729687694),(1424,106663836270730),(1425,9335174031210213761218),(1426,104576695564619044209549341),(1427,8855306451275415355552),(1428,9298280541963283046608),(1429,111225787599529900205940815),(1430,309514329630138468605683433504),(1432,24181431311148993462222862),(1433,1126033504149856307),(1434,95669055742095),(1435,8458383848191200402402953375744026),(1436,68626466488985379665682959290887020570),(1438,24181431311140196295327761),(1439,13577366650333239771216),(1440,9335178535360402260172),(1441,14020088505352482938909),(1442,8377254202826782809875593961103402),(1444,34155991687204313848217632),(1445,711652310518341665),(1447,76473782579687914410311892),(1449,106115489857585),(1450,544757697290793403921059741836),(1451,1720391),(1452,14094033031),(1453,34156102444244244965670944),(1454,3579082717203525926941),(1455,7383693401798483610300883088785451),(1456,12765628834750780817487),(1457,12323893258702270578760),(1459,235851754471504),(1460,98832305488410670100766730),(1461,2744641),(1463,136355548913776),(1464,856755456660822032172137963594),(1467,873801144060690566),(1468,1117024664151253160),(1469,1458311),(1470,139104530219221),(1473,16309428443),(1474,1139544311555596466),(1475,16913408201),(1476,209463475404832),(1477,4612208489316651335712),(1478,37783396411922745173442592),(1479,139104932921525),(1480,5111781306086415285293226949607455),(1481,138001998373010),(1482,3579082717203458818077),(1483,1135043461982617789),(1484,1445673074652561422),(1485,12349300883),(1486,72846193360509895997669536),(1489,8892357587952868016288),(1490,138554640040137),(1491,1445681871819456526),(1492,133603213639846),(1493,123615100291544634567647238),(1495,136904500150466),(1496,34156139261164601313984526),(1498,136902151209136),(1499,176478126473248),(1500,11806479223652350337056),(1501,133053390569618),(1502,16241868935),(1503,34155733428288629485338655),(1504,117269494144196338226946082),(1505,37781330205425513064038426),(1507,11806479192865622130720),(1508,1945599024791339022),(1509,8412728729037172129949),(1510,11806479192865622065184),(1511,16309428411),(1512,6368958896100940945220405467365416),(1514,3579078213603831447581),(1515,11806208973589042167833),(1516,122105197422654854925770786),(1517,1126002723327918234),(1518,1139531114798727325),(1519,1067478471113531586),(1520,309514329630133965006056054801),(1521,8892402629996925550791),(1522,193528878342176),(1523,1589821252104241226),(1524,3579082731498653696032),(1527,8892402629995650326701),(1530,10551947455322220896270),(1532,71939498968771828458766475),(1533,1657454962584191024),(1534,19647258443765338347929626),(1535,9298023808193931870364),(1536,16711565465),(1537,8781487944834846253198),(1538,1130531062839468198),(1539,9224358440635716550794),(1540,1507503),(1541,8043465016613079097377),(1542,32340979549718945017839630),(1543,1008859097048932395),(1544,11806208973588706598929),(1546,9261274451721691979819),(1548,15168299174),(1549,837768498281513018),(1550,626473226745148367570164220060),(1552,1080966169043017775),(1553,15369437304),(1555,1876175),(1556,1071982069801410702),(1558,1630414672719790122),(1560,130857051480199),(1562,96718677547955175890878481),(1563,1139531115805270173),(1567,1121528814340161702),(1568,9335178522163913654445),(1569,417831),(1570,1135044561695826115),(1572,1139547611231699131),(1573,86866720579599),(1574,113260301246479),(1575,13577312602188029493265),(1576,125358017028231),(1578,102815075917981),(1579,7600896314770914394139),(1580,8855274911783164182555),(1581,1585335794820972573),(1582,1071953480082833547),(1583,12322934001327489499150),(1584,7600923311624432263215),(1585,7600923336362504347663),(1586,136351925035066),(1587,564559297937638673671957897362),(1588,37783211921949165929889821),(1589,96218006151303),(1590,71939498793112749145948328),(1591,133055739748507),(1592,810742502202261534),(1594,864790096045736000),(1595,76171551124784806201073842),(1596,7084337941660231131200),(1597,1085464278964977830),(1598,102815008710798),(1600,7084391984856363483200),(1601,8265123242997524987979),(1604,1071958427885191337),(1606,11946811527),(1608,91270136619150),(1609,990912328102273178),(1611,1121502421899878560),(1612,8264857502583775559738),(1614,8301899626014659903640),(1615,7084382989202853470364),(1616,113260906012810),(1619,16174882992),(1620,12322906976431257542726),(1621,12322906976431257542670),(1625,96217939001479),(1626,1121502422503882858),(1627,136904365957305),(1631,109412078534791),(1632,7600842272125008035974),(1638,1139547611231781052),(1640,12349202567),(1641,711637468185468958),(1642,9335178535360401997996),(1644,1071980967940710535),(1646,9224362949183415107788),(1647,8892141388779454971934),(1650,12987016787981905813536),(1651,1071958978312134825),(1655,102815008669830),(1656,1585329197751590944),(1657,1126020317459988618),(1660,139101174407344),(1661,1135020364117319761),(1664,7084252339176946802713),(1665,1139531666702287002),(1667,132507124932784),(1669,73449327879534231757643840),(1670,9150666055327558205606),(1672,101165808476307),(1673,788217906391654539),(1674,16309403867),(1675,673463562802440916150167601159),(1677,869295895300268189),(1678,136905574195384),(1679,1008919573812740177),(1683,13355924648408021327914),(1684,9298023757610624966720),(1685,37783211917454912755327005),(1686,1121528811319943341),(1687,133603280773290),(1689,1026944424931246237),(1691,124806650757288),(1692,1026923531391565992),(1693,1026919682631073959),(1694,8412526040113757872262),(1695,869297544769167533),(1696,1089984367172657233),(1698,1012654900665982928595003260938),(1699,75566276283478535056892058),(1700,842272647530389658),(1701,6936818042713054355603),(1703,16308986040),(1705,8412557571908487667847),(1706,153824247165813226898073070772647151149090),(1707,139103590383803),(1712,12550865043),(1713,309519165923766788373264859153),(1715,1080950775276232734),(1716,12349489327),(1717,1026923531391565991),(1718,125356876431532),(1721,136904432885932),(1724,133605361016971),(1725,810742502202212376),(1726,98967590600810),(1727,1026919682631098536),(1729,927840490828922958),(1730,75264045004238355592478914),(1731,86446239585456102966550542),(1734,873799492578656390),(1736,1121497474366013608),(1737,981870484633411611),(1738,4421951549024385426292226694307854),(1739,139104932995265),(1742,16175194158),(1746,1008905284121591904),(1747,85772108308513),(1749,136354475171936),(1751,711654509138894875),(1752,136354072518746),(1757,225322920576877649162462814222),(1759,86441553675605619815735313),(1760,264946673646399610962649014289),(1761,122408351372412926619615298),(1762,123315045737123898500644930),(1764,6125535304028468298201679662481442),(1765,14020088512500382269497),(1767,106390084321065885076029457),(1768,224305204486150),(1769,21763284487978060213207046),(1770,117570471193471488694116358),(1771,76171514199768713013887147),(1773,13577312602188029632529),(1774,7708172341677700124820318760296474),(1775,9187564041576979767490),(1776,16779190447),(1777,1441249191900184608),(1778,15638085799),(1779,86744375574962615928217629),(1783,1139547611231649980),(1785,15975236169797300600849),(1788,14020088509750865256508),(1789,1360184397399375886),(1790,122406174417886809864421391),(1791,133056477839526),(1792,1292559484488859662),(1793,104576031414278396255363103),(1794,139104530219189),(1795,13577348635934797013040),(1796,963137300016940955029874106391),(1797,13577348638134156230704),(1798,86441553765684210439553055),(1799,225328965611808598279024017439),(1801,7600761188634916823101),(1802,136905372442797),(1803,1121527162387898534),(1805,8781483441235420299406),(1806,10551893420373096783894),(1807,5132068672589708609348208655040669),(1808,9335061411529963667552),(1809,23878683284360327426474001),(1810,927847080649941007),(1811,13614206086488030568480),(1812,279807093454708262015361998880),(1813,34156139369260889183739936),(1815,1135026959375114256),(1816,1008927826593300680),(1817,9298239962829606625341),(1818,8855419025868774957083),(1819,13023910258534722691104),(1820,279803768724178326555694850080),(1822,1585388571379499040),(1825,309517351944682983435171766286),(1829,8043708243427744768027),(1830,1359929),(1831,96725207695351221758197774),(1832,15973810371),(1833,1914091971288039472),(1834,981871590655615111),(1835,8080601748622762098766),(1837,8080601732130087682126),(1838,136355683876942),(1839,166029410197518),(1840,16308936857),(1841,2914887322415409610766),(1843,1080962878159519856),(1844,7600761173241754034209),(1845,1135026959979126877),(1846,1121529914052772021),(1848,1139547611097333965),(1849,104576031436796394391986205),(1852,1026919682966642856),(1854,10551803340134145040398),(1856,32342344752912628957028366),(1862,1116994970222714923),(1863,136355684155504),(1866,9335178535360402038965),(1870,15200680128819680215100),(1871,1080966172666880043),(1874,131953543487662),(1875,7600896314764337471503),(1879,16980533489),(1887,9298140900131283918875),(1888,98967590600720),(1890,9298086840441269624910),(1892,9298239962829606887517),(1895,5801393130689613225708247631265823),(1900,1135039061318017102),(1901,7600761203479598972961),(1902,114857251103380087652335676),(1903,864741161536413760),(1904,264946977058585738679398121486),(1905,6789212565475876470904),(1907,626472924476817994559859818664),(1908,16040738983),(1916,16711688370),(1917,5801308950768048777592174132060182),(1926,136355549823183),(1927,16242040998),(1928,16643940368),(1929,16644980752),(1930,8117553796212875042955),(1931,1121528810715914419),(1934,1135044011537268929),(1935,1089984367172526161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575318 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131e1e18daf03b1 0x17063db81530f2d 0x1e3c3b5814f0f5d 0x17fc5e581e4829f) (w 0x796273846b08ce 0x5643af46c98de2 0x29b427589650ff3 0x1ef40ac877889d7)) (q (w 0x119c34184eb1796 0x2fc364819508d6 0x17bc3118497000a 0x38c18981d8800b) (w 0x13a40cb40bf8786 0x6562fb85ef08d2 0x346c16b85eb08f9 0x278c1348da5032f))) (q (q (w 0x6341c383e70abe 0x134c267889702f2 0x114c2f78623032a 0x11a401444eb800a) (w 0x5e451886048d07 0x221443a88991136 0x13ac34184d31142 0x13ae00285ef092e)) (q (w 0x194c4ab89850245 0x361c6c986590912 0x994011826d04ba 0x17fc4f18bcb048a) (w 0x162c273846b08ce 0x142fb85ef0c46 0x1b52091c56d09d6 0x2bfc07687511be6)))) (q (q (q (w 0x21d444c8c830f72 0x13ac24b8123110a 0x1a0c50488748247 0x48e27580050246) (w 0x278a0f2c62303c9 0x133c0c683e706fe 0x17bc31181e509a6 0x22820f2c14d08a6)) (q (w 0x5340f286831482 0x125c00284eb0246 0x274c57240058bde 0x136c44188731072) (w 0x11f2091c2450bde 0x36c594825d93e6 0x20ec42183b304db 0x1b643508951179a))) (q (q (w 0x134c24b84df0dc6 0x133c1f3838f070e 0x20ea1bfc45309b6 0x19ec18789b50766) (w 0x1d52273c915181a 0x139c275c84302ea 0x36c07a81190046 0x5340a4814500da)) (q (w 0x17fe605883a89cf 0xdfa302cb2908f9 0x136c269849709ce 0x2324238878286ff) (w 0x150453882c1057e 0x1ce41a8891705ca 0xc2c18486a112a2 0x137c53b86e30db2))))) (q (q (q (q (w 0x1d72329c7fb117a 0x212c1e1865302ea 0x48c1bf88bd1126 0x125c2b689e3048a) (w 0x133c1f383d90c46 0x17bc002845309b6 0x24fc4e984de8247 0x20e41878edd0e6a)) (q (w 0x23ca1bfc4db1106 0x1ef657288450822 0x229c22485490d6d 0x37e430381d70fde) (w 0xc3c14b8bc7147e 0x28fc2a387ec852f 0x12043de8297108a 0x1b8c35083b30786))) (q (q (w 0x261436c873912a2 0x243a14bc4df0db6 0x972224c83b061e 0xecc14b80db0bba) (w 0x137c36c895109b6 0x2b9412d875484bb 0x112412e8843116e 0x97626f86db130a)) (q (w 0x2a3c08c8a3b1089 0x5240a2806d01ea 0x4661e1814d09ce 0x1044273cb670e69) (w 0x13aa2a4c88d0892 0x46612e85490232 0x1b644de81290295 0x104454784dd00da)))) (q (q (q (w 0x22f444988c30786 0x125c091837f0232 0x133c1c384d30b16 0x17bc002845309b6) (w 0x20e41e08ae48233 0x48e26d888310e6 0x20ec4218e030f5d 0x1b643508951179a)) (q (w 0x136c37884df0dc6 0x9762f782450246 0x1f1c1e181610ca5 0x97445e88931096) (w 0x15b44f182450246 0xf9c1ec8623092e 0x1422984db099e 0x95a091c1190bde))) (q (q (w 0x1eba12bc8830782 0xf0c14b8aff07fe 0x97626f86d912a2 0xc3c17580ad0415) (w 0x210c07688d912d2 0x261412e87bf0fd6 0x1a8432f863d12a2 0x137c37186d90db6)) (q (w 0x10442738a3e8417 0x97618781610f82 0x1ebc1bfc411133d 0x26ec1e1825d108a) (w 0x82e26d85490416 0x230c3e383c306fd 0x82c12ec8bd1126 0x125c08c812304ae)))))) (q (q (q (q (q (w 0x1426d85ef0b16 0x104c03b8b308233 0x441e181f50032 0x1f7c6be800b002a) (w 0x99401181971b06 0x278c0c681e9048a 0xe3c1c386230abe 0x5e422984cf07ce)) (q (w 0x48e2f784db09a6 0x177c6c182d91101 0x914479857308b6 0xc1c1ad835d03ce) (w 0x27944c28edd0c02 0x194426f86dd0db6 0xdfe43d887d1106 0x1d3216cc2d91a35))) (q (q (w 0x11c43b883c182e2 0x5e424b837f0052 0xc1c5a988f288b7 0x2234487841109cf) (w 0x8c2275c1790d26 0x8c03b83f711d2 0x16dc0c445df92fa 0x6261ad85ed060e)) (q (w 0x62465a85df0ea9 0x188c48185230052 0x26bc371868102f2 0x22dc20884df0db2) (w 0xb3465a847c8313 0x9141af835d0666 0x2614275888b0312 0x136c26f86d90db6)))) (q (q (q (w 0x2064487418982f2 0x5e4349888d059b 0x1dec0b887548667 0x624199802908e2) (w 0x261436e89e50db2 0x62650884dd0db6 0x62445e86931125 0x116c50884dd0db2)) (q (w 0x134c24b81790246 0x1426d84cf070e 0x48e08c84530bde 0x31344ca82d70c09) (w 0x278c13382650046 0xe1c269862303ca 0x136c26783e7071e 0x46422985ef000a))) (q (q (w 0x9145da41898246 0x11f44f2857505af 0x4b40c186dd1422 0x134c24b837f09be) (w 0x114c26d84cf070e 0x60e43e88830ca2 0x1ed40c1815f0e99 0x223470187c08307)) (q (w 0xf0c3f683b28667 0x292a1adc73912a2 0x27940968a1105ae 0x104440c42d78dba) (w 0xa41998a3f05ae 0x1b744f286d912a2 0x125c26f86db130a 0x222c0768a6e88b7))))) (q (q (q (q (w 0x1b8c32f845b0f7e 0x292a22dc49709be 0x1b6c4f289850d36 0x291c20884dd0dba) (w 0x11c401444eb829a 0x13ac3df815b0ef6 0x60c12e849708b6 0x134c08c81230312)) (q (w 0x17bc24b800509b6 0x13a42f78514800b 0x20a42338bcb08d2 0x9b424241198bee) (w 0x125c26f86d912a2 0x46441283c308a6 0x20a452b85ef1056 0x5d43a241238bee))) (q (q (w 0x205c47941839036 0x60c091882d0822 0x134c2678825070e 0x208c22984970232) (w 0x20cc40d88211056 0x4662fb85ef000a 0xb0c59286cd06a1 0x20c43b487310f1a)) (q (w 0x20a4234846b1796 0xd4415c8af28247 0x2fa4371842f0d42 0x48c412816109be) (w 0x157c4f183bd048a 0x20a452b8623092e 0x208441588230786 0x1eb42f788331036)))) (q (q (q (w 0x48e2fb8119000a 0x1e34403895b1649 0x8fa0c1c8331056 0x1b436c82450c52) (w 0x2a3c67288f30046 0x20940b084111c52 0x20b42a381831a66 0x206c08c87ad0246)) (q (w 0x20cc4148623092e 0x20ac41183c30bde 0x4662fb80051042 0x306c0ca819709a5) (w 0x278c1de81e904ce 0x114c2f786230abe 0x48e2fb882914ae 0x5e420889bd143d))) (q (q (w 0x20b434184d3104a 0x20cc41184970246 0x48e2fb882b0bde 0x157c1de8bcb0181) (w 0x137a060c82914ae 0x20940c1ca951362 0x1d1401180750182 0x125c0f289e304ca)) (q (w 0x20a452b85ef0c46 0x1eb441588230786 0x17dc41081190246 0x1d43a240c1800a) (w 0x20b43418825151e 0x46409187ad0182 0x208c410882b0786 0x26942fb8497000a))))))) (q (q (q (q (q (q (w 0x2fa060ca2d000b 0xc3c711411983ea 0x7d4263412383ea 0x383413a8a9e8313) (w 0x1e7404181531b2a 0xc3c6d781890f7e 0xe1c1c484ce8313 0x65e0fa8e22832b)) (q (w 0x28dc2a18b330901 0x254434583c303ea 0xec27041e58e72 0x1d4201dc41300ee) (w 0x8fe245877502de 0x220212ec269192d 0x2c4a132c875171a 0x2704442426d8d9e))) (q (q (w 0x122e15c8bc688b7 0x8c34b86571c19 0x104c4a58b12898f 0x7ae27781ea89d7) (w 0x9740c6832f1b49 0x20e41878edc865f 0x157e4c080228a2b 0x53409041898312)) (q (w 0xb8c2c5825704ca 0x56c26f4257861e 0x99643a87b50ee2 0x177e51f81e50e59) (w 0x151c1ad841115d9 0x20e44228843107a 0xe540fd435b861e 0x2794654853d1656)))) (q (q (q (w 0x1cb439989af0e72 0xf0c51f85470822 0x28fc4ad83b283f7 0x18a666987c08c0b) (w 0x482059c0b31429 0x11a42748653945a 0xe5a349c2e3000a 0x136c05985610d92)) (q (w 0xe5c0c48664872f 0x1405984970d26 0x28b422440b389b6 0x5945448699130a) (w 0x1dcc41d87970586 0x1424b80b31122 0x22a2059c46b08d2 0x229431f85190ac2))) (q (q (w 0x2104217845d061e 0x1404444887913b2 0x125c0598d3309fe 0x54c3fc40b3800a) (w 0x2ce34180b28313 0x125c41c8a2d04ad 0x48212bc0050166 0xa32090c2e302ee)) (q (w 0x95c06081210416 0x11f4269858b092e 0x486059819508a6 0x1dc428a81731711) (w 0x226a105c8751072 0x177c44c404d809a 0x3a7422542579136 0xa362c5829703ca))))) (q (q (q (q (w 0x210c12981731659 0xa3445b877b0822 0x2212146c35b04ae 0xa342af42978a92) (w 0x11c4594820b052e 0x1424b81210bba 0x114c26783e7071e 0x2d843df41218166)) (q (w 0x52c09481488417 0xd74122860a8253 0x21d41718257060e 0x325a12bc32f1136) (w 0x8c4be8da504c2 0x5e401482d904ae 0x8c0268a2684af 0xa444c89811652))) (q (q (w 0x1ee457f86d11442 0x22641e1849704ae 0x134c002888510ea 0x114c26783e7071e) (w 0x986014812084af 0x5e412e818d1b05 0xf041bf418d85b2 0x6360bc8771031a)) (q (w 0x9761f3838f1651 0xa361e1803b0ead 0x8c14681710ead 0xa363be88b71302) (w 0x1bca14bc547144d 0x153429480610c86 0x8c404e83c5006e 0x23e403b809f0aea)))) (q (q (q (w 0x192c34082550076 0x137436e89e50dc6 0x1dec3aa81710822 0x1ce42ee811d052e) (w 0xde20884dd0db2 0xdc04fc5690045 0x63412e8625051a 0x157a01bc3d9092e)) (q (w 0x133c26980370082 0x11c4002825708a6 0x27944c282cc806f 0x104426e86dd0db6) (w 0x125c0bc825d111a 0xb5c27340419116 0x2ca4446890f0822 0x56c26f86db130a))) (q (q (w 0x1dcc44580410f6e 0x984238803710e6 0xe3c269849704ae 0x114c05984cf07ce) (w 0x104444640378242 0xccc45b404190e6 0x4761e18a908167 0xd3434b8951122d)) (q (w 0x125c4e682c302ca 0x212a090c5d30f4a 0x23243c181210052 0x22d4234846b1a66) (w 0x2abc57f4121806e 0xb8c329417182c2 0xf0c0b887c702ee 0x22844258883117a)))))) (q (q (q (q (q (w 0x1424b847d1126 0xdc229819509a6 0x22d459441718242 0x2a3c036814a831b) (w 0x3b43e3818d1186 0x22f448b83c301b6 0x1b644a888931106 0x11c43c1817309be)) (q (w 0x22844258171092e 0xdc09088b514ae 0x245a0c6c02902e3 0x1b640a3895101b6) (w 0x104454784dd00da 0x125c0bc825d1186 0x220c44988bd0786 0x2bfc0ad8aae832b))) (q (q (w 0xf0c24b81950f8e 0x1e0c4418893117a 0x133c0b8818d08e2 0xdc09084d31142) (w 0xc340ec403788a6 0x320c0fa812181c6 0x1ee20adc8990f32 0xbcc41e879902a6)) (q (w 0x6364b4820a82e3 0x6563da84110f81 0x8fc052c0a51079 0x317c5b48b628417) (w 0xf0c65480f101de 0xda43d387bf095e 0x20f2077c411031a 0x39a441c40f182b6)))) (q (q (q (w 0x1a84122834a82b7 0x1b540f782b9047a 0x76460485690392 0x38c18680230766) (w 0x20f43cc80f11906 0x3c624b889910ea 0x3c40c6c96b0e4d 0x3c600282e3006e)) (q (w 0x95e26f893f084d 0x392c3ca815b061a 0x38c39e415b9072 0x9761e183b30076) (w 0x1e7445b825317a9 0x254412e42619086 0x211212ec4df0db2 0x2a3c0ec828d921a))) (q (q (w 0x5240a2806d01b6 0x7d41e1825d029a 0x36bc10884de84bb 0x8c130825d02e2) (w 0x125c078815b1302 0xb8c01b818d0182 0xae460440f1800a 0x8c350834d02b7)) (q (w 0x2e5426f82530dc6 0x1e5c446816d061a 0x634078883b110a 0xdc1718005092e) (w 0x347c59842118182 0x97643a812900da 0x9743dc81590545 0x2724011825303ea))))) (q (q (q (q (w 0x21d42c588991906 0x23841de83b50eea 0x225c41e889b0996 0x84426684c90182) (w 0x38dc011425d806e 0x5cc16189c909be 0x20e4440887d0ee2 0x29dc172899684c3)) (q (w 0x284411f8ab109ba 0x2954036842f0d82 0x2ca14bc4970252 0x26bc4a88e0d01de) (w 0x137c37186d90cbe 0x2ce24b82971696 0x2a3c036812918c5 0x2cc42188450786))) (q (q (w 0xed413089c90046 0x11f41c583a9077a 0x2c82059c453092e 0x14740a6816b1622) (w 0x110422e83c317d2 0x21e44ec88a5085e 0x2cc47084ff0a02 0x13240608005092e)) (q (w 0x97401b8211099a 0x38e44e480228167 0xed42ff87730586 0x223426588e1077a) (w 0x21cc448883b110a 0x132426680b31112 0xdc24b80c10422 0x7d42af40b38052)))) (q (q (q (w 0x1e6464180e303b2 0x1fd2077c4691132 0x1b8c36c863d03ca 0x3b6c26f812983ea) (w 0x38c59c41e590f6 0x4a636c81290f3a 0x137c26e841102cd 0x365c2af812903ca)) (q (w 0x11c424b80ef01e2 0x17142298c1d060e 0x140598469006e 0x3c6604802281df) (w 0x1f7c16e85331271 0x8446cb8e95066a 0x114c0028c1d01de 0xdc05985c508d2))) (q (q (w 0x210456386d481df 0xf0c18383370902 0x1de44c5842f0572 0x21e44ec89e1114a) (w 0x3bc26588971112 0x11a401b8005092e 0x2694059846d08e2 0x2c0c277811c806f)) (q (w 0x18fc396842f0e72 0x206c416831b100e 0x208441588330f1a 0x2a2459b86988167) (w 0x1df43e08e350586 0x742077c8c10f3e 0x181c06d86290106 0x1a644c28b371dba)))))))) (q (q (q (q (q (q (q (w 0x3be0778253069e 0x22f43e38de71d9d 0x1812094c8830f4a 0x210c3c787af01be) (w 0x4a40778839108a 0x4a65bd82de81df 0x6741028a651ac1 0x34bc1808e5500aa)) (q (w 0xa1409480ef060e 0xdc059898100de 0x13a426b8005092e 0x1e12077c4d30182) (w 0x53c0c4876102ca 0x3bc1428129029f 0x2cc269898109d2 0x125c00280370182))) (q (q (w 0x3be70988828167 0x1184059846b09a5 0x260403740b389a6 0x135c0a6806f95ba) (w 0x224c3cb831b09a6 0x135c03741899076 0x243c39b86a109a6 0x20ec44987970636)) (q (w 0x512037c88d092e 0x54c0b487b7140e 0x1cdc350818900de 0x125c060888d121e) (w 0xc6c01b8823000a 0x2cc41d88930f2e 0x19b44eb406580ca 0x134c234806480df)))) (q (q (q (w 0x2ce1e1803a80cb 0x62614081fd0f11 0x2c20f2c21505b5 0x12041d9804300e2) (w 0x1b644d7895107ea 0x10e1e1841309c2 0x1c618181890601 0x9b2058c28512fd)) (q (w 0x94414281d101b6 0x226441e87510f72 0x1d1a0c4cc4d10ea 0x2ce41c88430166) (w 0x280a0e8c91b0fcd 0x3f40ce4211839a 0x976697871700aa 0x84412e83071719))) (q (q (w 0x27ca130c8231122 0x29e40cc426d81f2 0x2884396811d0c02 0xc64368895113ca) (w 0x151c1e1863f0902 0x10445b386fc8333 0xa040f5811c8503 0x6642178d33104a)) (q (w 0x20cc40d882d1062 0x125c41488211056 0x7ae27f8d328333 0x84449e80d104b9) (w 0x3f40d040d183d6 0x62450680b283d7 0x8c36086f1189a 0x4b4535812903de))))) (q (q (q (q (w 0x84412e83070256 0x3444c08497050a 0xdc03280c10332 0xd1c52540d1800a) (w 0x1ce449f870b19ca 0x385a094c4110dfa 0x1482095c5690382 0x4b62b483a70396)) (q (w 0x246c07e819d05fd 0x18220c4c21503ca 0x144c041998ad2 0x104409486f683cb) (w 0x2094011811d04a6 0x20ac419881b105a 0x4040f541299042 0x856108825c83d7))) (q (q (w 0x11a40f284ef0252 0x304002806501a2 0x2282140c497006e 0x7141574297809a) (w 0xb3669b82851ae6 0x4a41408329064a 0x304032846909de 0x7940688497006e)) (q (w 0x38a4238811a8253 0x20b441280230a8e 0x208441588331036 0x13844b380b28503) (w 0xa0414286a48167 0x34423481e50252 0x30401b8005092e 0x4a64448d3281a3)))) (q (q (q (w 0x253c0e8866d1381 0x2214058821104c2 0x208c44984970252 0x270471340b19076) (w 0x1c429180f91576 0xe9c0e5812b0a3e 0x1c62b488890312 0x1ce411e84ef1581)) (q (w 0x1cb412281c10332 0xca448786f70fbe 0x15a40388307064a 0x2234208888b0a8e) (w 0x270413685fe80e3 0x221403888091c52 0x22342a380b108d2 0x224c411883b1116))) (q (q (w 0x1424b80d110e6 0x1c60608065006e 0x26bc21140b18052 0x14941228a4b0e16) (w 0x2a3a068c8210822 0x1bda094c8211d4e 0x4a406883071842 0xf0c20889810046)) (q (w 0x20ac419882d104a 0xc8410a40d19042 0x11a424b80d10253 0x344094882281a3) (w 0xdc00280710162 0x1a22032c0c100ca 0x2c4a038c44f08b2 0x38e42af40b182ba)))))) (q (q (q (q (q (w 0x3462668bae8183 0x4a63c281690e7d 0x4ae3cf816d1135 0x62644f81610f89) (w 0x5120ccc3c31611 0x27543dc41c18322 0x1e6444c889b0ea2 0x2cc41d41cb910a)) (q (w 0x1b046d38a1114ee 0x34dc77340b38396 0x26bc4a88b708397 0x28b44168ce50db2) (w 0x5b441083c3092e 0x1e340c6881b104a 0x20ac4118065000a 0xb0c060418d806e))) (q (q (w 0x20b423787690236 0x209440d8831145a 0x20840c684c90996 0xdc00284971052) (w 0x141439340c180ca 0x13fc39341d1927a 0x746060806503a2 0x21f43b882c504c9)) (q (w 0x34ba0f2c8391102 0x79210ac71700aa 0x2ea416881710166 0xc9c19583530022) (w 0x8c10a83070c2a 0x2604108806f13ae 0x2a841428065092e 0x2f3c03884d1071e)))) (q (q (q (w 0x1be00280c103a2 0x3c2d685110add 0x14550806f0012 0x3144532406f8182) (w 0x8546468d4f040a 0xcb412e8d2f1316 0x304142806f099a 0x1be0148065000a)) (q (w 0x19403780d10319 0xb32038c0371052 0x68410a83270656 0x1a242208c490422) (w 0xd5460d40b38b8a 0xe419883350046 0x2ebc41283ed199a 0x2cc41480710e4e))) (q (q (w 0xdc002806500de 0x1961b88a82800b 0xdc002881f06e6 0xde4b08128800b) (w 0x2802037cb910f89 0x302415b82b904ea 0x5ec3c740718392 0x3064b88a328167)) (q (w 0x15dc2ba82131355 0x4a629c88b881a3 0x51405d804f0dd5 0x24fc472418d8292) (w 0x1b8c27141d18d3e 0x24fc27141e58822 0x24444698bc684c3 0xa0615c80f084cb))))) (q (q (q (q (w 0xc6c4e78063118d 0xa041a640638f42 0xc8c2e6428195ba 0x20543228230858b) (w 0xfd2166c1bb0392 0x21fc322822f0252 0x238c4d789e50aea 0x96c6a086970d3a)) (q (w 0x69445c41298eb2 0x9dc15c882f05af 0x1bac4d681bb056a 0x244043808d102a) (w 0x5343f9886700da 0xb6e279852085b3 0x5ec128806305b1 0x2340c688151e26))) (q (q (w 0x22b433b8aa70122 0x18e2348029108e 0x24b20c6c4f30c19 0x22fc094802309e6) (w 0xa442381ed031a 0x4a623482b500c6 0xb82031c0630599 0xadc15a829d0252)) (q (w 0xd4434b88e300c6 0x211c235877f0586 0x18e23488c50052 0x1dfc031816f0eb1) (w 0x11a4014884708d6 0xa742978c6c80c7 0x11ac15b818d14ca 0x8c2b081c91812)))) (q (q (q (w 0x22b412d8251117e 0x9142348029108e 0x6f2031c0630eb2 0x19c45328d39039e) (w 0x6ec31882b5056e 0x4f4118822f008a 0x31c064865711c6 0x9441a885b90d2e)) (q (w 0x2ba2094c15d00e6 0x299469c818d89e6 0x7242b48c09056e 0x1dfc16181290046) (w 0x23143f98867115a 0x1f0c2348029108e 0x11a4789846b00c6 0xb8404a8e1a8253))) (q (q (w 0xa74004800f154e 0x302415b8bbb0352 0x22e2166c5690392 0x27b434b88e3122a) (w 0xb3440a807304a2 0x20bc03187c302ba 0xa4423877f0586 0x18e2348f13118a)) (q (w 0x18a166c3d31499 0x3042031c12908d6 0xe62094c0dd1732 0x26e443f42d9881a) (w 0x19da16ec06d0106 0x20c1fb42e5915a 0x227401c80f085e7 0xc8642382cf00c6))))))) (q (q (q (q (q (q (w 0xc861908029108d 0x28fa197c2cf1811 0xa0c6a54331892e 0xcde13a897e8667) (w 0xd42082c1051a8d 0x1d640ba841b176e 0xa74546825f117e 0x302415c82b703ce)) (q (w 0x18c44e823d048a 0xd1e0e485690642 0xd5609984cb118d 0x2e41db89cf061e) (w 0x2eec27982e7016e 0x7f410d8219105e 0x15a41908869115a 0xadc13a834703de))) (q (q (w 0x634546435b8392 0x15a434b868b06b6 0x72415a82b7053a 0xad42b4818c86b7) (w 0xedc1aa418d8392 0x13cc5e380b70172 0x86c4178bbb139e 0xc1c0c68a8d03fa)) (q (w 0x21a4456835b069a 0xae41a385690642 0x72415a82b7053a 0xd1e0ba8758831b) (w 0xc84031889d031a 0xd56700813e831b 0x38741adc4111531 0xdfe0e9822c86bb)))) (q (q (q (w 0x11401281d30419 0x4f4118822f0152 0xa4c32f8681027e 0x20c172887e83a7) (w 0xd441a781d300da 0xc843f988671156 0x1b8c350818d102a 0x836031889d09c6)) (q (w 0x2054172c2510eb1 0x8361068321031a 0x8321cbc5611525 0xe66031889d1e3e) (w 0x2a401280450c65 0x387409e8231045e 0xea6041865711c6 0x231c2aa84f31b09))) (q (q (w 0x88c6b6882f179a 0x1ac68e839708aa 0xd4415c8869115a 0x153c4e343b58642) (w 0xb0c3bf88e1079a 0xed4462895f0742 0x10140c68869115a 0x1f0c1cc8563041a)) (q (w 0x2fba1dac32106a2 0x2bac54643b78aae 0x14ac2ab8b8f09e6 0x6ec78743bd80d6) (w 0x63440a82dd0462 0xed434b88e30ac6 0x1f0c1cc820d080a 0x63440a832105ca))))) (q (q (q (q (w 0x1ac1118396841b 0x223c322895285bb 0xef449884051172 0x21fc2b0818d102a) (w 0x1a7c20582608733 0x231c5458bcd1b86 0x1c64122887f0732 0x2ebc51686691246)) (q (w 0x21a445685dd0a56 0x18c44e88671156 0x94416b42618642 0x27cc3bf87590586) (w 0x223c25682f50f42 0x219c18783ff171a 0xc84031889d0fe6 0x8345de818d102a))) (q (q (w 0xb5e4178261118a 0x21fc78f8645023d 0x1e840ef81770c6e 0xc84031889d17aa) (w 0x20bc0c6881503ea 0x22e44478ad505ca 0xb5c463893109e6 0x2054190882f04c2)) (q (w 0x47e1068561031a 0x12b45c684a11189 0xc84031889d0636 0x27a42c1899c83bf) (w 0x9dc27184051e3e 0x27bc34f81bb127e 0x22b446282c306a2 0x1dfc031889d10d2)))) (q (q (q (w 0x3e40a5806d04da 0x77c3d0875904a2 0x83408f8649118e 0x986190818d102a) (w 0x223c43f849d0085 0x2ebc33587191172 0x231c0ef875904c2 0x22b408f82e30c92)) (q (w 0x22743f9886710d2 0x1584106813700c6 0x7d45e685508087 0x20bc381837b023f) (w 0x35b433189ab1b92 0xae414981dd0426 0x1a843408351069e 0x135447c8a390dc6))) (q (q (w 0x22743f988ab115a 0x22fc18f832100c6 0x77e0c688150086 0xec4114805d0141) (w 0xc1c6e480d103de 0xd441a7829303ba 0x1a84340864b13ca 0x28e437186dd0a8a)) (q (w 0x82420d84d511f2 0x9bc20d829b03be 0x22743f988ab0eb2 0xc7c190834500c6) (w 0x63440a8043117e 0x1760ee89aa8087 0x3722050c5f30c3d 0x6ec4f740d186fe)))))) (q (q (q (q (q (w 0xd440e9834e831b 0x1a0472741d38d42 0xd1c02141dd8d42 0x10e031889d0642) (w 0x512031c4111365 0x5ec62a417d82fa 0x8360878c9283bf 0xbe2130c49d0901)) (q (w 0x1aec1fb42d787ae 0xc7e183833085cb 0x2ca190c3290665 0x2ce24e883d094e) (w 0x52a198c5690a41 0x37043dc42fb85f6 0x16a199c7511132 0xf4c55683e50112))) (q (q (w 0xd1e2f88cdc80b7 0xdee29585611ca1 0xe66290839507f1 0xec660485eb1259) (w 0x21721dac4970765 0x123450d83bf01b6 0x36c43043bd8be2 0x25cc2468a1b077e)) (q (w 0x155c46843c18be2 0x3b45698910878b 0xf9608581b887af 0x2eea1f6c95905d5) (w 0x94c5a443ff8012 0x112612d85748847 0x11d2227c5f70e2d 0x137a1c0c3811796)))) (q (q (q (w 0x1a5c4834453893a 0x11661528a4488ab 0x94c4838083174d 0x11be20d84e088bb) (w 0x11d60d985cf19a9 0xe02257c25b0ea5 0x1f5c17f4381830a 0x1c9c53a43018602)) (q (w 0x4ec32680ce899b 0x29e21980ad014e 0x2b620684070d59 0x27427186470db9) (w 0x12340ed8490813b 0x76e6ee82ea819f 0x399a267c1530f51 0x1c12268c3270656))) (q (q (w 0x399a269c0fd0202 0xa9411e8c89043e 0x302410181c90ad2 0xf0c4d7839889af) (w 0x22dc279888d0d2e 0x21140ae85f906a2 0x319c43e8757049a 0x1b4044804f048a)) (q (w 0x21942b48243047a 0x3c0038a031152 0x9ec4d187c10572 0x80c60484d7056e) (w 0x2bc4014424d8392 0x3a3a26bc1c90733 0x272a273c1c91406 0x280c27985691862))))) (q (q (q (q (w 0x139c1698e6703fa 0xa0c382827b1812 0x72415b81c9049a 0x139e2e0883a849b) (w 0x13a644680ed1059 0x8b2288c5c31079 0xee4216451584a6 0xdac29e885e8773)) (q (w 0x18e4570442d86ce 0x4443f48c068a43 0x148456e4525801e 0x13240c284ec8a43) (w 0x14e604183f88a67 0x14f64508c5f1105 0x152612d88d71625 0x1e222a8ca5713c5))) (q (q (w 0x107c63d856f84be 0x56428845ad84f6 0x26604c87750f72 0x14461a7894d1bf1) (w 0x31022e0c2531495 0x170e26285f30656 0x30fa2e6c2030b59 0x114422245cf8ac2)) (q (w 0x806100822888a3 0x8a646182531095 0x1ee22e9cc6110f9 0x5ac44b45df8b92) (w 0x284468f889a82d7 0x1e241698d6c8bff 0xf0c42e460584f6 0x662304c8990c0f)))) (q (q (q (w 0x1dc5094199893a 0x183641287511132 0x228443a81190f31 0x279c41288851132) (w 0x3b4000813c8233 0x6d46ef82dc8003 0x18ce20a83f68c2b 0x35fa1d7c3af00b9)) (q (w 0x39b231bc1e313fe 0xdbc20146398592 0xf7c200436f86da 0x78459344038806) (w 0x24c4450463f86be 0xbb418980e3110a 0x8b433d895705ce 0x1e642b3889903ea))) (q (q (w 0x18fc46581790072 0xac413a82b50376 0x226c4128029059e 0x5e601180390d06) (w 0x183c5da8ea50355 0x221444c8a13060e 0x261c09e8dbf01b6 0x53403982310cfe)) (q (w 0x1ee431f87511196 0x1a0c412889b02f2 0xad415881bb04ea 0xe401482cf13c2) (w 0x11a443a41798046 0x135c011803902f2 0xb3c78b41798052 0x3b8a0d5c2cf0562))))))))) (q (q (q (q (q (q (q (q (w 0x17745da82b11c2a 0x99c69d422d859e 0x6ac16789e1045a 0x15c0bc83990052) (w 0xa202bc1790ac6 0x5e402b822d9b2e 0x8b6116817880af 0xd7c57182671b05)) (q (w 0xd7e16789470532 0x315c62686111cf9 0x61c0c087950f6a 0x220c014835f029a) (w 0x20840118179045a 0xe443a417980ae 0x15e011805702f2 0x5e64b485911bf1))) (q (q (w 0x255c4da898505d2 0x127448880ed0cb2 0xa41978056845b 0xcbe2f989de80af) (w 0x17cc01c8adb10e9 0xd7e26b802300ae 0x3c7415a8a591bc9 0x17dc2fc8ef90506)) (q (w 0x8c01c887515b6 0x15c1af8029059e 0x34fc3028d6886bf 0xa416789e106be) (w 0xac202bc68300ae 0x280a1afcd2d0c0a 0x34dc4c94591805a 0x17dc53582190c6e)))) (q (q (q (w 0x181615281e3050a 0x1960ce81a100c9 0xac415b8605089d 0x144c4804605850a) (w 0xa142fb82b70c0a 0xadc2898aa08c23 0x34ac3da4637850a 0x21cc41c88830f2a)) (q (w 0x42c08985670656 0x66c69e82150202 0x2a8430880570422 0xdc415b81e30c0a) (w 0x14142db8a83085e 0x17dc31b85af0552 0xc121b8c2850562 0x184c02c8b410e42))) (q (q (w 0x44c25984910926 0x161e2b285868c27 0x18de1c484351435 0xad229ac5350b0d) (w 0x18fe0e1858785a6 0x8ca321c5631249 0x10f439546458cf2 0x5443a3464b961e)) (q (w 0xde01b878f0f5e 0x1a20a8c4610dc1 0x17dc10a40698aca 0x12ee25d853a842b) (w 0x185229dc4c914bd 0x27142ea461586f6 0x1936003866c8bab 0x2fa12ec5f704b9))))) (q (q (q (q (w 0x15ac02d40bf894e 0x4162fc810480b7 0x15422d9c00f0b65 0xe4431b45519a0e) (w 0x18de09b8efa8723 0xb5a0afc15f09d5 0x54c09442d78ad6 0x54e2fc85248253)) (q (w 0x12c2275c007138d 0x159410344b18216 0x14962ad8aa6840f 0xbda08fc20f023d) (w 0x23f41de420f89fa 0xef60e2858685ef 0x149227ec5f70c99 0x12740fd45258742))) (q (q (w 0x94446b813c83f7 0x20c011455b80e6 0x15ae29589fc8acb 0x124a2c3c0fb13e5) (w 0x17c425984cd17be 0x19360718798899b 0xfb673e80dd07d9 0x166624385991a4d)) (q (w 0x140c45680051549 0x26d41da46538a0a 0x2454202867b09da 0xb3c6c843b592a6) (w 0x6043a846658052 0x2c2c01180771896 0x19b601482cf00ae 0x1d5a33cc9890f8d)))) (q (q (q (w 0x19c332468980ee 0x1a6e2fa89808d27 0x1ac45da831d0cc9 0xcd4349431d8052) (w 0x1a4e0148bb519f2 0x187a1abc4d706ad 0x254c44285f10e4a 0x226414c8d1f0cda)) (q (w 0xd5c33283350446 0xe444d8857104a 0xfc403384d70046 0xb3c2ee8c2300ae) (w 0x1a4c12286830052 0x1f546378ee880cf 0x34bc3ff86650446 0x8dc1978e790646))) (q (q (w 0x177461185f30c4a 0x1a4c16782b503c2 0x3c72033c0670052 0x10ac03382871bca) (w 0x1f8c1588029059e 0x8c01c8399039a 0x8de3418029059e 0x8da14cc5471269)) (q (w 0x3b459e423789ae 0xc8e1f888851906 0x12b4249894f0f19 0x182a197c47f092e) (w 0x226c02b83f11196 0x72401180391142 0xcd634180670732 0x347c64180771761)))))) (q (q (q (q (q (w 0x15c1f884b10ea2 0x2264450804d1136 0x19c0e480230072 0xc7416282450d06) (w 0x8dc0148399038a 0x347c525404d866a 0x20c11888e30e16 0x2264122804d0f72)) (q (w 0x226c4508335063a 0x7140e480230072 0x1a0c03383990376 0xd7c026c05707e2) (w 0xa416785dd1846 0x8de70a856a80cf 0x1832162cef90051 0xc1c02b82c504ea))) (q (q (w 0x6ec01c8029176a 0x6ac332403980ce 0xe4026826704d2 0xb3c07883990052) (w 0x8da014c6830052 0xc8c3a840398ac2 0x15e08d8824809b 0x20ca033c1c90661)) (q (w 0x1f1c45e88930546 0xb0c418411b9106 0x2cb43a741ab8ed2 0x8de3a287470eba) (w 0x1ed443980ed1041 0x361c475813c84cf 0x110414485b484d3 0xb160f08ae68513)))) (q (q (q (w 0x20cc45e83c307ad 0xb3e44187c71126 0x21d444c804d1049 0x3c04a404d8f72) (w 0x2b3c449431d8012 0x220c461853d0647 0x6260c488488663 0x1ee4442860910e9)) (q (w 0x21d422e889a866b 0x347c59e43578f72 0x1ee443a889b0ea2 0x221443a88990786) (w 0x3134360848886bf 0x135e20282dc8733 0x14f66f7822515e9 0x8de3a88a11046d))) (q (q (w 0x220a2b5cb1b0f71 0x20c43e45b5893a 0x1b3459246098f82 0xc6c419460b9512) (w 0xce2306c9cd0f1a 0x16d443943398b96 0x172e694883a8b6b 0x37822b7c2630add)) (q (w 0x9443a746658b4e 0x15cc2088ed88cdb 0x4243e946838aee 0x94c0114693821a) (w 0x20f40b487508d4b 0x20e2079c0f30f32 0x20b20b4c8450822 0x98c29a46b18822))))) (q (q (q (q (w 0x138c2058dc48a6b 0xb0c3e2440b89be 0x15fc04d46b78ec2 0x26e2b1839b0f92) (w 0x15fe10a82051a5d 0x1a844f28e070695 0x1eda35dc7370e66 0x1e32364c7bf12a6)) (q (w 0x130206fc0df1b5e 0x1b36264879b0f26 0x37e6c980df1045 0x1b3e3ca830d1071) (w 0x152236dc1f510f5 0x239c2ba454982ba 0x112620a84488dc3 0x542375c2530ae9))) (q (q (w 0x6d452e88690bb2 0x2c7c08b46f38b86 0x164426484b314ca 0x19430f8ccd1a9e) (w 0x8542278611043a 0xcac3798aa11a5e 0x1d02032c0290be6 0x8c36a863d066e)) (q (w 0x2fc07181f50766 0xfa41cb4337894e 0x2e7437843b38776 0xa441e444f829a) (w 0x1ee412a80730252 0x230a379c89b0f32 0x195c20d86d918b6 0x1cc06e8e7d1536)))) (q (q (q (w 0x1f043148a388def 0x1bde37b8d670f8e 0x8c409f8e090c81 0x1a0432f803f00c2) (w 0x15342a5809d1536 0x95451c80730dc6 0x1e943c8878709aa 0x1bdc3cf87090f0a)) (q (w 0x25fa01fc0d70de6 0x24a42674061850e 0x247c02b409d861a 0x5943cc405786a2) (w 0x133e58682ea81af 0x29922a5cbcb14bd 0x349a2a6c0d5196e 0x26d451584810b26))) (q (q (w 0x2cc41c867b0786 0x814425854d0466 0x8c42184f30b66 0x358413b81bb0472) (w 0x20dc0f78051033a 0x162c0aa806d028a 0x25a2c9c14b08fe 0x31d40e4800f0a9a)) (q (w 0xa0c0f182fd054a 0x181427981451ac2 0x21222a6c14b005a 0x20f423486418bb2) (w 0x20ec1e180b30076 0x2ce421814d108e 0xe442286c11ac5 0xc1c10f85d91092))))))) (q (q (q (q (q (q (w 0x2cc10684b1092e 0x21040d681b91096 0x210c3028847028a 0x266c01687d300a6) (w 0x15343a38c790046 0x35ac18240398296 0x212a106c8410bf2 0x83405981c50372)) (q (w 0x266c01187470072 0xb42a687d318f2 0x52c0a286051082 0x83616986408073) (w 0x2cc3e9884b07ca 0x8c423884102aa 0x2ce3a3899b18f2 0x2cc1068105193d))) (q (q (w 0x9dc15b82b504f6 0x5140a588410072 0x1f4a01cc605108e 0x12f409940b380a6) (w 0x113453280c5175e 0x2d6466880d5193e 0xbbc0d6821b0fa6 0x1f9c59a828304f6)) (q (w 0x164c41d85f914b6 0x514423803900a2 0x20dc420814b0c0a 0x1d5c0ae87c08073) (w 0xf0c0ec41ad908a 0x17d42f785ca841b 0xbbe2b383a48437 0x20421d2c0ed090d)))) (q (q (q (w 0x1cc0e944b18ace 0x1cc3e0454d84a2 0x14ac17745938eae 0x12c450c84f285df) (w 0x734292854e8b97 0xbbe17785cb0a9f 0x1882061c2c70185 0x89e19d8135044e)) (q (w 0x2ad229bc0070a6d 0xa401b45cb84a6 0xc1c10a860c8de7 0x146c0f68d0c8def) (w 0x241c4a08cf08e13 0x1c8668a80428e2f 0x20c445d8a170419 0x1c965e78042841b))) (q (q (w 0x1c9e20a80771955 0x2eba395c4690bfd 0x1cc61bd8719184e 0x158468383b3175d) (w 0x173a39ac37b0e67 0x10a3a0cd3b1a6e 0x100c1c947539d5e 0x1d6637d80048807)) (q (w 0x141c22f85a50c49 0x96c3ae45078a12 0x14265e383511186 0x1a5438e857d0fa5) (w 0x16964ae87050dae 0x100e1d08c270805 0xcde3a783370e79 0x2e4a36bc17b13f1))))) (q (q (q (q (w 0x345a018c2fb0062 0x310c1194035806a 0x196c4ab867d05da 0x11ba176c13d0cb2) (w 0x154217dc2551332 0x125c583446f848a 0x125624a8491077e 0xefc36c8e3d0919)) (q (w 0x36c09e885d0cae 0x256473e448d892a 0x154614e897e892b 0xb5e17c805905ad) (w 0x9da17cc52b1bad 0x1d4132477f8392 0xa464080388f0f 0x33640f681fe8f43))) (q (q (w 0x7240148c09047a 0x72460c41ed8ad2 0x30242f589a883ff 0xa440084f3125a) (w 0x22409287d28f7b 0x1ef40148801011e 0x1f560148d0a8f87 0xa742b7866503d9)) (q (w 0x20043de884112fe 0x9fc4bf41ed8052 0x317412f801104ff 0x2724017809500d2) (w 0x1f542b4884103da 0x1f0c40081c90f7a 0xa44008c090052 0xbc2bc89c880d3)))) (q (q (q (w 0x15a40e48c5d0fa6 0x212a04ac0291002 0x26bc3858a4b0e96 0x15e44e483950c66) (w 0x1ef44218569048a 0x1a442284151002 0xa43a387c31072 0x1ef43ea831d012a)) (q (w 0x1f0c03488010392 0x12cc24940698052 0x20040348c08812b 0xb1413940698052) (w 0x1a412089cb042e 0xa440085690392 0x9ce13f8c7483db 0x272c10b81ed04c6))) (q (q (w 0x15a40e480690482 0x1a601488010f7a 0x72403682c50481 0x90410b82730ad2) (w 0x724034806d1396 0x1ef401488010ad2 0x7b670a833e80d3 0x2452131c0e30f1d)) (q (w 0xc0a139ce250d82 0xefc0f78493063e 0x17e42a38a910a7e 0xa7623488ec84ff) (w 0x1d8439d844f01b1 0x14dc4f4854f0046 0x4943b587690eca 0x1dbc3bc802906e2)))))) (q (q (q (q (q (w 0x10c3b987710ef6 0xf3c1e683e1053a 0x1dc41388a5d12be 0xa7623087790ede) (w 0xd3a18fc5d90085 0x1a84183832d1256 0xfd42a286c30c3e 0x94c20a80771762)) (q (w 0xc5e34b8316867f 0x1dac1e1833f0e75 0x1acc1d48316867f 0xf0218bc2530d6a) (w 0xc7c21e82f705b2 0x1d840a78083062e 0x1de43bb876d0ec6 0xb663af876b0ede))) (q (q (w 0xb64087860f0999 0x1d94102801b17ba 0xcfc3b981530c26 0xfc43c084c10b86) (w 0xa43be87670ef6 0xa744c086250ac2 0x119c3bc876f14ba 0xd4c50142d988d2)) (q (w 0x18443b28215172e 0x17640218211050a 0x1e04230862505b2 0x17dc18f42d988d2) (w 0xb66234878105b2 0x13bc18781f51445 0x2c0c3b5876701b6 0x26041df83d1180e)))) (q (q (q (w 0x17d4327843d0052 0x29742fe85d90086 0xfc4234878108c2 0xb643b4829d0ef6) (w 0x119c3bc876f149e 0xbd4093818a85ef 0x179460389770c3e 0x193c21e83d107c6)) (q (w 0x118452e85d90086 0xa741f884690f02 0x119c3bc876f149e 0xbdc3c183450be2) (w 0x49c014876a824f 0x1e042f7831e824f 0x1dc39d418b88d2 0x14b217bc4051662))) (q (q (w 0x1d7c39d830d01c6 0xc5e3b787790a96 0x53418b8e0f0ec1 0x7d412982f709da) (w 0xb643b489810ece 0xa7409387730786 0x1de43b784c10ef6 0x62c014876b08ce)) (q (w 0xedc2978d7a85ef 0x155430f8a250b02 0xbdc3be856112de 0x297423384c10316) (w 0x62e23087790ede 0xa740fa8e230e75 0x390a17bc30f0ef6 0x1cec3af876100ea))))) (q (q (q (q (w 0x6060a681870302 0x1b542c286a11bc5 0x2c6407184850a8a 0x1e1a18bc30f094e) (w 0x152c3b0873b02b6 0xbdc01183170ebe 0x2e8c0a681810ed6 0xf0c16c876908ce)) (q (w 0x1dec14e81270ee6 0x25bc2b0818b0f06 0x56e3bc876f08c2 0x25bc0ad8759063d) (w 0x1e04230876f0ef2 0x1b82093c12708d2 0xc3c12d86bb1b96 0x1cec1ac841500d2))) (q (q (w 0x1e0c093877d0a8e 0x1e0416c87690316 0x49e14e877b08d2 0x1aec35083490501) (w 0x56e2f086030e6e 0x382a04dc3890135 0x1aec34e860313ca 0x126c32e4181869e)) (q (w 0x12f45d7418b8932 0xb665878042853b 0x1dd216dc62305b5 0x1d444042f7824e) (w 0x232c14743178eb6 0x22643a8889b10ea 0x2982147c0230bfe 0x10a18fc4c312de)))) (q (q (q (w 0x1d2c021433f8bee 0xd266ab8828868b 0x10a1dbc4b312e5 0x1457a43c1925e) (w 0xf862eb8042879f 0x272a227c5af0085 0x9dc38844678112 0x272c047c08f0392)) (q (w 0x13c4e5446788ce 0x1842c88710890b 0x17fc0ae8b488937 0x1d6c291846b1182) (w 0xae423c8a650b5a 0x32346ff87c51726 0xbc618808b19a2 0x91424d82770e22))) (q (q (w 0x272c0e48069047a 0x15a411588b10052 0x4b2233c467090a 0x72413b871109e6) (w 0x2d223cc46714d6 0x17340e48569058a 0x8f44bf81c91162 0x11e42338a6b0392)) (q (w 0x8e413b40b58ad2 0x2140458711016a 0x67411a8cd888cf 0x21b405a82030476) (w 0x141c28f423589e6 0x67411c802f025a 0x2d411a82030476 0x2d6233831d10da)))))))) (q (q (q (q (q (q (w 0x23e05a8089011d 0x2d5205ac23f0ed5 0x1cea0cec221043e 0x1d82101c73f02b2) (w 0x80e101816f02ba 0x8d6076830f05d1 0x3c5211dc30f05d5 0x21f2233c3d30972)) (q (w 0x10f402144798d12 0xa2e2c5828a887b 0x10a242c5f50085 0x16c4021449b8b8e) (w 0x130e2c584f28983 0x10a279c5a10085 0x169c02145078b56 0x14fe2cd80428a5b))) (q (q (w 0x11122a7c59f0085 0x17bc02144458b16 0x166e2e280428b03 0x10a21bc4370085) (w 0x110402144438886 0x167e2d180428883 0x17ea2d0c5a90085 0xa1402145a38b16)) (q (w 0xa1e1438042850b 0x27c22d3ca490085 0x2c0c02145a98b16 0x16b655080428b57) (w 0x10a2d7caf50085 0x280c02145b1954a 0x17162c58b4e8b87 0x10a2e3cb7d0085)))) (q (q (q (w 0x162c5de45cd90b6 0x178659180428baf 0x2eea2f7c8130085 0x31dc02145f58b16) (w 0x17ee3e580428bef 0x10a2fec97b0085 0x353c021457b8af6 0x199649e80428c27)) (q (w 0x10a344cd2f0085 0x333402146b39752 0x1aee5c280428d6b 0x203a370cc450085) (w 0x35e4021473b8b16 0x183e30780428e97 0x10a3accdef0085 0x3984021475f9c0a))) (q (q (w 0x1d8e2c58e5c8ec3 0x10a285c50b0085 0xf74021435386a6 0x12ee2c584ba87bb) (w 0x6a20aac58b02a9 0x149402141a98b16 0x13f627e80428a4b 0x10a3b2c9010085)) (q (w 0x8440214005800a 0x10ee21d80428423 0x10a327c64f0085 0x9740214215842a) (w 0xffe2c583fe84bb 0x10a3b3c58b1bfd 0xdc4021476d94d6 0x18e631c804286e3))))) (q (q (q (q (w 0x255234dc69b0085 0x162c26647778b16 0x18163028042899b 0x10a3c0c58b14b1) (w 0x1844021464b8c96 0x1ef62c58f0e8c23 0x11422c8c5910085 0x49402144518b16)) (q (w 0x14f629e8042824b 0x10a0e5c1cb0085 0x15fc02143398672 0xa2614480428aff) (w 0x10a37bc6f70085 0x86c02147c39706 0x18603080428437 0xb6a3e5ca190085))) (q (q (w 0xf3c02142db8b16 0xa36146882c8087 0x223444581f50a29 0x328415a43cf9046) (w 0x32422c5c0850122 0xc840e047d58392 0xa44128c9903fa 0x2dac31943218012)) (q (w 0x27744ed889b0a12 0x17ac5d783951302 0x2f405b845f0382 0x1b400b897f0172) (w 0xae43a8822b12da 0xc84014883d047e 0x225c16982c9002a 0x2de3ea858b05aa)))) (q (q (q (w 0x19da190c017175d 0xc431245098122 0xc62b4808b0012 0x275a2c5c3c30b31) (w 0xc64d180310efe 0x38c253831303b5 0xc4e07b89a083b7 0x210c41c80bf0f1d)) (q (w 0x20ec1e78022817f 0xf3e0dd80290392 0x16662f88db10b01 0xebe2ba83af0ae5) (w 0x1dcc41d816f0e9d 0x188c2bc851a8aeb 0x8a3eac5810986 0xf3c0e488e308aa))) (q (q (w 0xae416a85750faa 0x20ec2cc888d0be6 0x221222ac5f10052 0x2474439846919e2) (w 0x151426586210bce 0xc2c18683af0f2e 0x241c56e8bd7060e 0x2b5c23887730aea)) (q (w 0x24fc34b870b04a6 0x72433f88e30046 0x16042618623079e 0x223442987dd1112) (w 0x16642ee85f31046 0xad42f880291076 0x10646aa43cf88aa 0x15d62ac87aa88ab)))))) (q (q (q (q (q (w 0xad22ccc411156d 0x130c311851b0af2 0x12b425047ab8b02 0x2e426047d58636) (w 0x1dc4a947d78176 0x1a644c286028fbf 0x12d625a80048fd7 0x14f435a821f0841)) (q (w 0x1882210c557036a 0x5943b745578d9a 0x20ea366c8370f26 0x1934442426384c6) (w 0x1e8c07188908c9b 0x8fc26480a48edf 0x35a052c4c90052 0x340441e40d782e6))) (q (q (w 0x297205ac0b501ae 0x2d426286cd1082 0x5943cd40d7814a 0x131406b8a5d0ef2) (w 0xa405286cd016a 0xe40878154814b 0xe63d0802d0b86 0x2b741298e530d39)) (q (w 0x35e3c085e4816b 0x212a262c5e90b51 0x27ec717849d02ea 0x1f8c0ba87d28b53) (w 0x294442540198032 0x176433246cd8c1a 0xe3c0a8850509fe 0xc342ab88b482a3)))) (q (q (q (w 0x14141c58307061e 0x9ac683438b8a06 0x6c427f892d0ac2 0x6921c7c501036a) (w 0x1ff4452854702b6 0x11a445885d90ca6 0x20a41c588590fca 0x6d40db81b118ea)) (q (w 0x24741c788a902a2 0x13fc280892d0046 0x22a42348b790d4a 0x6c463a84ff071e) (w 0x22d20a8c1b5036e 0x15ea0adc3070692 0x13fc0a885050bb2 0xcf20a8c4691162))) (q (q (w 0x159c3294349897e 0x16c44c5833d097e 0x6d428281b7068a 0x25d21c5c5810a06) (w 0x6d40db898b0692 0x140e24b8ce48693 0x141628084ff1259 0x104428a89491951)) (q (w 0x146443c81bb072a 0x13fc4448c270a36 0x6dc0d88c750a02 0x22a40a88897036a) (w 0xd2401181f5071e 0xd264148505114a 0xae443c80a51c71 0x22c46118c2705aa))))) (q (q (q (w 0x6dc0d88c750bb2 0x22a40a88897036a 0xe2c0118497071e 0x2961a4856912ea) (w 0x21e411f839516b5 0x308c61382d50a32 0x140427f85d91162 0x6d40db81b118ea)) (q (w 0xe3c4548151112e 0x29431183cf114a 0x3b02052c38f0716 0x1414011857d02ea) (w 0x20a405287fd114a 0x6c463a885909ea 0x54444b81b5036e 0x1e6a052c38f1152))) (q (q (w 0x5b40b5877904da 0x6dc0d88c7502e6 0x2940a88897036a 0x2b742e0815a82d7) (w 0x1b8c36e86a113ca 0x1044452816b19e2 0x140427f891d10f2 0x2941718151112e)) (w 0x6d40db81b118ea 0x1414011838f1152 0xa58052 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282282671080314553641247957006),(1,4427691501835755520039),(2,121510666289266),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,8265006116423945207841),(14,9335178533706638016542),(16,11143157505202449629224),(17,1425454),(20,193),(24,12550791327),(25,9187370363149542867079),(26,673463562802440916150704545799),(27,105563720744993),(28,864793943463813184),(29,29319845682389375690997777),(31,623994323613861535828511416337),(32,8855419053355559501905),(33,9335174027361251868786),(38,554663031657915675211717017632),(43,6490925728341436600939762757861424),(45,8080610766818475344011),(46,36271648728984866989113378),(47,1117005965338992655),(48,11745255538),(49,4169401053257620783118),(50,139103321940141),(51,15168225455),(52,524334),(53,136905372827856),(55,5111781306086415294320222111416352),(56,6456653192763430666266),(64,8892348580752740696222),(71,1116995523670302840),(74,9335178524913632362650),(76,1008911880251703329),(77,8892357578055988297867),(78,19647221536763092773609498),(79,1957934),(80,1139540462862303419),(82,229),(83,6855736721753726293639469788774425),(86,123314603015258981840576578),(87,106664977121418),(88,10551893430268634284049),(89,7490242865328479584320),(90,34156139369243294849949728),(91,9187487451241826639968),(95,510089330380865326441701007402),(96,9224358432388037197980),(97,815239504021627016),(101,12349341855),(102,747778050492341194612722188326),(103,619036518643388704525888225426),(104,6125535305539773151177804836323362),(107,119856566427763),(108,264946673867810079443064709137),(111,8043618172539943247899),(115,14698537107),(119,9298086840439994327101),(120,1507374),(121,123158188490785),(130,8412701688745696755869),(140,623989487689438337708596133935),(141,5111707024243891983220304289062944),(142,109412398870107956041179215),(143,60486364449180741304786930597185806368),(144,27808651491859996669722653),(145,309517351501898090115840081937),(146,13892739186),(147,15100739608),(148,19647221500728248306376718),(149,8855446047466539458593),(150,15168036999),(151,1071970523855306910),(156,91280762353413122446049294),(160,1932106369059119136),(167,864778000343957537),(169,986401580642582675),(170,119856365101171),(175,3579082724898160984081),(179,8855139800492855271457),(180,8855365002463449587776),(184,1008911880251736097),(188,517286689366230118061172669833153459150879),(190,106113543651481),(192,309521583996838996413585424416),(193,29319845682389374684241934),(196,9150593972440189042721),(197,117269494288334069109948482),(198,50475051297868320851886094),(202,8855364983771751915550),(203,264943047090355745753244368913),(204,37782879903088132489469969),(205,873790146729820294),(206,544757696995631995089851752600),(207,873796743799586950),(208,124804368777350),(209,299613830707999702000601530415),(210,18943669321190374361728578988364128290),(211,14905419600110310195234),(212,116010960339059),(213,9150422813657874776121),(214,1080969474289303585),(220,9335079424827686338699),(222,161630893957126),(224,8265006123571978911896),(229,76473745596093685287944306),(232,1445708812069117983),(233,71946493676246668789299004826024402958),(236,27808651491857247890653210),(237,940939013525403961419945697309),(238,15975173128199684227086),(239,123707608785053),(242,1945617167941230624),(245,1022419930287661190),(246,76171514199743421360849076),(252,13355924648406880313355),(253,589297241801150067164601507900),(255,15168299183),(256,71333560175304735051579531),(257,86871619674145),(258,95669055742090),(259,8892267494516890919078),(261,123158188458017),(262,5030498147992929212796438984491034),(263,57491484122092335728539755907505143818),(264,12550463602),(266,103366643507314),(269,9261130278809323151424),(275,76473561092620302077370516),(276,9298239982621621100591),(278,2535585955985303143781221217329166),(282,94905288935630121780789279),(283,41875550200192758055314381938561908752),(285,11585118263981107396634),(287,123155503390753),(292,91277847339953085911261201),(294,131953946124400),(295,19647258394225192691089440),(299,29319845619331285131722778),(300,123616834470152191827386402),(302,7158183480144126066802),(304,12765709902292852555850),(305,8043645193032022056987),(306,309512515282083774287235506190),(307,8043708259925788049435),(308,86446239720617418101612558),(310,102815008792729),(311,131954281685166),(312,8412728724089973891266),(313,747788326878469872114511339567),(315,12550717587),(316,1378164161628233746),(319,7708211984171665776226566818062434),(320,1441214007528095776),(322,12550824050),(323,12013690994),(324,1126024164207124594),(325,837768498751094899),(326,8855301948774091194429),(327,72543814300120752503652394),(330,9335174030106943537182),(331,1135039062525976672),(332,309519165923789306921090285597),(333,36574175444396339576037408),(334,9187505490933130477725),(336,87971601817739),(337,282282671080404632231871774751),(354,1450153),(357,13614206068893428342816),(358,120410415939723),(359,5111707024243891983220302141456398),(363,8043712770123626799246),(364,124259512238194),(365,138001998200947),(366,136905372598445),(367,95668250337414),(370,1661872248266997774),(374,17833390022427487640961038),(375,16711803015),(376,6973675491067398676618),(377,12322785372643577421855),(378,120407194820742),(379,10201333784),(380,9298280541963953766571),(381,279803768724034196522601160718),(384,9224218816401005461676),(392,136350045986846),(393,96217939026059),(395,1117005965338861583),(398,113260302065807),(399,616566985757479887344309108893),(400,136904500150419),(401,1135026961186938955),(407,5071144679707741285432487968481338),(408,827020117424715826828330106894),(409,554644893711909863164347801632),(410,4543799555340611914434281862283278),(411,65892213116157069997072400),(412,9335178522162302787698),(415,16845856882),(416,911220587444230069240163860512),(417,623997344747949569275357003930),(418,16980492402),(419,9335043413625672417484),(425,1099009712664666226),(426,14508844018487257410486286),(427,39881383643377746458808254021031510048),(428,37783101309046414865981457),(429,1292595221972508704),(430,34155733428273785071722518),(431,594278926746589195713827307546),(432,1085487370924056752),(439,130855776837774),(440,12550291534),(445,16712081603),(446,297140974714950986839901093940),(447,11142090152090762821673),(448,8892357587951122882713),(456,1139531116543754394),(459,136905372598448),(460,4868288394206855202742365730365466),(462,136904365957321),(465,14094557319),(466,12765556771658043711519),(468,8377647825138995449960361045000223),(471,7464223873909382364845528995692578),(472,16711958703),(473,136905372573872),(474,37387782831934017577006319188285014030),(475,1139548159779496131),(476,131956429430988),(477,136905372827824),(478,2039977),(480,9335178538107167719538),(482,9335178533709792256157),(484,7343049349592778218679346689310730),(485,76471716269585346923151494),(487,139105067204698),(490,113263389532298),(491,27506087995559712257204238),(494,124259511984242),(496,76171551124775457265172594),(498,9335079424827686379659),(502,18136064199188913963900942),(503,9298244511517264969869),(509,37783396411922745173434400),(511,102265722560627),(513,8781605056019625951374),(517,1010265462141132823406800551968),(527,132502896591017),(528,626472924403076050413944152178),(529,34155991687204313848209440),(531,15790705694060463783962),(532,139104395944111),(533,14161477779),(534,24294293571),(537,1522279351851835410),(539,14295916658),(541,990912328840626290),(542,14698569842),(544,14161174642),(545,120410684416114),(546,981901281160478835),(548,13577312604387052888081),(549,8855301930079440609313),(551,1126034062429274226),(552,1103501769634365555),(553,1585335794821455904),(554,18777373921608059924054163248659177506),(555,837722862441324602),(556,136904768463029),(557,8265123235304366096417),(558,279798327561762288056119066655),(563,564566854351322172346376364171),(567,1085498366912643121),(569,75264524628598618993475744),(570,9335178538109181067445),(571,9335174027362191507637),(572,1080977167783157775),(578,16846119026),(580,14508844018487257410519054),(581,11806749441829015871520),(582,5071144682122309160996953009676302),(586,11621714496409299034126),(589,136905640812658),(592,616566981956874076480680198176),(599,111225787599529899735916561),(600,15168299143),(602,1013431426018943090),(604,8412710713539151020189),(605,9335169526510470668403),(608,1126034061355532402),(609,1859699),(610,134702591017075),(611,97022716900882642953830431),(613,9335079443521531822237),(614,626472621691947254045046161523),(615,37783211921946417352228890),(616,9335133469124001595504),(617,8855279414832968810608),(618,1585329197751205905),(619,136905372311633),(626,123705729720462),(627,8043645194137707954209),(628,8855419042361449373723),(629,71938761044959085263569035),(632,23757471843),(633,134705409581170),(638,102815008645234),(641,12987503185538090393632),(643,124808731189362),(644,125358218535071),(645,120407194689650),(648,309520072249192106574746091552),(650,11142342363015744405542),(656,279807093454649707523289243680),(658,131955288227954),(659,11585361481450796834863),(660,1621361843598065703),(662,138003944464498),(665,1139534414742790297),(666,1121528812326477993),(667,113811937157255),(668,12322780866295170981919),(669,1139534414742806685),(670,1139547609687761010),(671,138005152817266),(676,34155069282443883503108113),(677,68917073689725718932742301),(678,8782530966338704681682979587874833),(679,134705409843314),(680,12416622767),(681,13429788193594314162220),(685,19647258389713345988214801),(686,873799493518352522),(687,2048046),(690,95662813470735),(693,8265069173412978876431),(695,8892357563211104788655),(696,4169450606599229530144),(698,76473561025081153355620509),(700,16108036281),(702,20771479611373918284407259527203119136),(703,846779545961201778),(704,16980598898),(705,125358218403979),(707,120407194837145),(708,13355929156955920621615),(709,7343088965789655503642497999257626),(712,102813934870642),(713,1080950779504091151),(716,4169401053257889529888),(717,139104933027954),(718,4462655056206179551408873255616652),(719,134704335839346),(720,138002870722674),(721,1135045109437907059),(722,41875550120942832367278529289457623072),(723,120410080493682),(724,9298140903428007370785),(725,76171551124775459412918386),(726,15973441650),(727,1139547610761887858),(728,1139544861982818418),(729,1139513521740136595),(730,9298140911124588765262),(732,2398328957001978265617),(736,111225787599529898595065903),(737,12550717554),(738,76473782579684614801621107),(739,139103389261938),(740,9298140884736309698590),(741,34155991763773754454695968),(742,1126024165952209010),(743,136905372745894),(744,1026944423991804051),(745,8855365002462174257199),(746,1126020867820241035),(747,12483354739),(749,27381399666),(751,9298167939323516395550),(752,9335174022963272368242),(754,1720455),(759,990912325082046578),(762,102265722650739),(763,76171551124775457600716914),(765,1139547610090455154),(766,9298276030114566709362),(767,131956429406289),(770,12550619250),(771,264946674421302465400494309390),(772,8855364983772758269967),(773,2535566147130843148933458909454365),(774,1135009371148263485),(775,125359023669362),(776,131404190081138),(777,12550865010),(778,136905372737709),(779,34154552733070276633559054),(781,8043618171438351753274),(782,1950091627960090650),(787,14351864145614343323654),(788,1080950780377014302),(789,14499438098204019736582),(790,124805778129034),(791,14315123789751604543522),(792,14942159955973048975366),(793,12322933991431280402446),(794,15089887040847405711394),(795,708167596529302768272017711126),(796,136905372377202),(797,1117024664956977350),(798,3547451),(799,16711491719),(800,136352327688256),(801,72846193301955953345216706),(802,340313441235769794453703826539964241534990),(803,3481873),(804,16980517051),(805,120408469987442),(806,8265123215508995792923),(807,120960977551474),(808,1080977168656080974),(810,75566276283478535056892043),(811,3383583),(814,14315123807345938333762),(815,3547423),(816,13577312604388730609711),(817,14647165183078376472610),(818,134155586723954),(819,26307657842),(820,27112964210),(821,15973703867),(822,981834201152495663),(825,3350823),(826,3187043),(827,15302516878),(828,1134993975838105615),(830,3481903),(832,3547439),(833,911200040096040562996972101680),(834,39548995546995263852230228404205830286),(836,103366643761266),(837,3383611),(838,15973761193),(841,8080538682834816122944),(842,80273610948675),(845,14698274930),(848,3547457),(849,1071952929722081323),(850,95665095450673),(851,3219811),(852,14647165200672710262850),(853,14942313105852063088706),(854,15052993570294320398402),(855,3252579),(856,8855274878243026100282),(857,102816686588018),(858,1139547610761625714),(859,9150296712868308394014),(861,1139534962686836850),(863,3481935),(864,131954280636463),(866,3187027),(868,4421956506829909576182367955173390),(870,9298023806543120015419),(871,7600923335263932358715),(873,3514715),(875,123705729720467),(877,927784408151613483),(879,3023201),(880,1135044561695432818),(882,3285347),(883,3285357),(884,711649014735487006),(885,13577312604387119996975),(887,1585329197751541792),(888,123158188507169),(889,10604478497),(891,9297861651115192885309),(892,2973999),(893,121510666305743),(896,120409073909919),(898,1080944184179867760),(900,9150666055327558344870),(902,8265127720761850642528),(903,1135009369000632363),(904,1116972981198831736),(907,34155733428283682287116320),(908,136905372590285),(909,16175087785),(910,80273610948714),(911,138554640179401),(912,15973703794),(913,85772108046369),(914,16174768242),(915,100949475383917387656323089),(916,436892596644823057),(917,136905305473105),(919,1878069771338743868),(920,16712081615),(921,136905372483760),(922,16712081584),(924,3383659),(925,626472622134502461034737270899),(928,9187564041573959565480),(929,1080947480969355297),(933,120407999996018),(937,16980516978),(940,1139547609687883890),(943,139103388999794),(944,12147957874),(945,136353267212366),(946,1126024162059640946),(947,127556637737075),(950,102815746965618),(951,9150566931048664883227),(955,9298280537012527595635),(959,12550791315),(960,119860928594035),(963,2535526529422292022065112981692433),(964,1026919683100868776),(965,1130540411842740422),(976,102815008604224),(980,11806208973589243494429),(981,139105067204774),(990,13892894835),(993,16175030386),(996,8892357580805304344770),(997,14698537074),(999,837749804301860922),(1001,864771402066083904),(1002,75264524164657478226935837),(1003,1126034057664290930),(1005,927821796849270862),(1007,264946674421302480245042307089),(1009,1008886590141939808),(1011,9224214307853307166858),(1012,1126015917870137491),(1013,1445724207648178236),(1016,34156139261156903793066016),(1022,1135006073687965820),(1023,1139516821147566234),(1026,16712106153),(1029,5387070839943407607833),(1030,8855279415932480438384),(1070,24181431311140196295327758),(1072,23879015370781403396653070),(1126,109412398870107956040917039),(1127,12322934001327489499206),(1130,309519165813032273038830600224),(1132,10551947470165694996502),(1133,1292568830941724704),(1135,8264979067335235330075),(1136,125358017364121),(1137,3383599),(1138,1585320400517603359),(1143,1080950778497736734),(1144,539769061058762446553242501160),(1146,113810125045895),(1147,1458233),(1148,4169432588349073522705),(1149,8781677116362912743566),(1150,9335079443522806939842),(1151,68916594069877852527411339),(1154,11409670190),(1155,11806425149669892284448),(1156,8855419025868775497821),(1157,2482463),(1160,10551947470165694996494),(1161,86441775180659589822799886),(1162,11142315338119512449038),(1164,1026944424931451074),(1166,15571108047),(1168,1135043461982617785),(1171,1364608281359892494),(1174,15571108015),(1176,16980492507),(1177,19647258394216945615552526),(1179,16778911919),(1181,123705729695897),(1183,3514721),(1184,2892097),(1185,1445708812874547232),(1186,91270203826323),(1189,1292586425543950368),(1191,707150362641645626),(1192,3383643),(1193,264946674421302480245042307086),(1195,3416379),(1198,1134987379708313724),(1199,13960339658),(1201,16712007861),(1207,8892357587952331268290),(1209,137453719216323),(1212,5132068675008003042503825859084482),(1215,1458351),(1216,2048175),(1217,34156139369243293977493518),(1218,3416445),(1219,3514655),(1222,16980492475),(1223,102815075917971),(1224,1548469),(1229,7084265876919165763648),(1230,106662426919046),(1234,195),(1235,113811198828698),(1238,19647258394225192422604814),(1239,3383631),(1242,3416411),(1243,1135044010932404336),(1247,24181431293125797785845777),(1250,9224362949183415115915),(1251,71938761044959085263569030),(1253,11745443982),(1256,16980517083),(1259,9799024774),(1266,3481969),(1267,1135030266030686301),(1269,94905289007684416478355482),(1270,11806208971939372072977),(1271,19647110820272602746191886),(1273,87421711761561),(1274,864792845160399020),(1276,87971601817747),(1277,981890278393331745),(1282,9150593983438124425377),(1285,11142315338119445266446),(1286,19647258394225192691040270),(1287,8781487944834846146698),(1288,131955220553809),(1291,1116994973847191595),(1293,76472970792326687394119834),(1294,113810192195719),(1296,3481963),(1298,1139548160517701813),(1299,109411771653779054783848495),(1300,32644945066126123295170586),(1301,3416427),(1302,2048241),(1303,1950091627960090666),(1306,34458075586179676921987090),(1307,11585037196439035723823),(1309,131953072807985),(1310,131945757810735),(1311,14020088508102268911676),(1313,75566571580014598082756672),(1317,13577366650333239574576),(1318,13893189774),(1319,8412728729038447247554),(1321,14094229639),(1322,125359158345932),(1323,125359158337730),(1326,125359426732226),(1329,1359923),(1330,1116998273120706712),(1331,7084387452663326171179),(1332,136905573081145),(1337,1139548160517701693),(1339,3579082717203525926944),(1342,1720521),(1343,157786428899360),(1344,1126020317460406426),(1346,104576031414278396255133725),(1347,75565981279710536562999490),(1349,616566981956874076480680189984),(1352,13356005721448725102666),(1355,32342381650910976496189482),(1357,3579028655864109285390),(1358,9298244511517264969932),(1361,8855148809893817745441),(1363,1720527),(1364,104576695564622343550132250),(1365,71938761044959085263642782),(1366,1071971074416271499),(1368,3579082731498653351962),(1369,123159598211278),(1370,4169432588351288246304),(1371,3579028681705518579744),(1372,1126002722589589565),(1375,1585320400450560032),(1378,19647258430245742634549270),(1380,11342651527),(1382,113810125045899),(1384,14020088509751939129436),(1386,16175087817),(1388,136905372745935),(1389,2048207),(1390,11806425149670160719904),(1391,13356171399),(1392,111225344855148633803726895),(1403,1126030213669077197),(1404,94904624852840169098043423),(1405,9335178535360469369037),(1410,1508759207657734176),(1418,15302631633),(1419,123617277192009961460531234),(1422,34155069322960886986653713),(1423,123705729687694),(1426,104576695564619044209549341),(1428,9298280541963283046608),(1430,309514329630138468605683433504),(1432,24181431311148993462222862),(1438,24181431311140196295327761),(1439,13577366650333239771216),(1441,14020088505352482938909),(1442,8377254202826782809875593961103402),(1450,544757697290793403921059741836),(1451,1720391),(1452,14094033031),(1454,3579082717203525926941),(1455,7383693401798483610300883088785451),(1461,2744641),(1463,136355548913776),(1467,873801144060690566),(1468,1117024664151253160),(1475,16913408201),(1477,4612208489316651335712),(1478,37783396411922745173442592),(1479,139104932921525),(1481,138001998373010),(1482,3579082717203458818077),(1483,1135043461982617789),(1485,12349300883),(1489,8892357587952868016288),(1490,138554640040137),(1493,123615100291544634567647238),(1495,136904500150466),(1500,11806479223652350337056),(1503,34155733428288629485338655),(1504,117269494144196338226946082),(1505,37781330205425513064038426),(1507,11806479192865622130720),(1508,1945599024791339022),(1510,11806479192865622065184),(1512,6368958896100940945220405467365416),(1516,122105197422654854925770786),(1517,1126002723327918234),(1520,309514329630133965006056054801),(1521,8892402629996925550791),(1522,193528878342176),(1523,1589821252104241226),(1530,10551947455322220896270),(1532,71939498968771828458766475),(1533,1657454962584191024),(1534,19647258443765338347929626),(1535,9298023808193931870364),(1536,16711565465),(1537,8781487944834846253198),(1538,1130531062839468198),(1540,1507503),(1542,32340979549718945017839630),(1543,1008859097048932395),(1544,11806208973588706598929),(1546,9261274451721691979819),(1548,15168299174),(1556,1071982069801410702),(1558,1630414672719790122),(1562,96718677547955175890878481),(1563,1139531115805270173),(1574,113260301246479),(1575,13577312602188029493265),(1579,7600896314770914394139),(1580,8855274911783164182555),(1581,1585335794820972573),(1582,1071953480082833547),(1585,7600923336362504347663),(1586,136351925035066),(1588,37783211921949165929889821),(1589,96218006151303),(1592,810742502202261534),(1594,864790096045736000),(1598,102815008710798),(1601,8265123242997524987979),(1608,91270136619150),(1614,8301899626014659903640),(1619,16174882992),(1620,12322906976431257542726),(1621,12322906976431257542670),(1625,96217939001479),(1627,136904365957305),(1631,109412078534791),(1632,7600842272125008035974),(1646,9224362949183415107788),(1647,8892141388779454971934),(1650,12987016787981905813536),(1651,1071958978312134825),(1655,102815008669830),(1656,1585329197751590944),(1657,1126020317459988618),(1661,1135020364117319761),(1665,1139531666702287002),(1672,101165808476307),(1673,788217906391654539),(1683,13355924648408021327914),(1689,1026944424931246237),(1691,124806650757288),(1692,1026923531391565992),(1693,1026919682631073959),(1698,1012654900665982928595003260938),(1699,75566276283478535056892058),(1700,842272647530389658),(1705,8412557571908487667847),(1712,12550865043),(1727,1026919682631098536),(1729,927840490828922958),(1734,873799492578656390),(1742,16175194158),(1746,1008905284121591904),(1749,136354475171936),(1752,136354072518746),(1757,225322920576877649162462814222),(1759,86441553675605619815735313),(1761,122408351372412926619615298),(1762,123315045737123898500644930),(1767,106390084321065885076029457),(1768,224305204486150),(1769,21763284487978060213207046),(1770,117570471193471488694116358),(1773,13577312602188029632529),(1774,7708172341677700124820318760296474),(1776,16779190447),(1789,1360184397399375886),(1790,122406174417886809864421391),(1798,86441553765684210439553055),(1802,136905372442797),(1806,10551893420373096783894),(1807,5132068672589708609348208655040669),(1808,9335061411529963667552),(1809,23878683284360327426474001),(1810,927847080649941007),(1812,279807093454708262015361998880),(1813,34156139369260889183739936),(1815,1135026959375114256),(1816,1008927826593300680),(1817,9298239962829606625341),(1818,8855419025868774957083),(1825,309517351944682983435171766286),(1829,8043708243427744768027),(1830,1359929),(1835,8080601748622762098766),(1837,8080601732130087682126),(1839,166029410197518),(1841,2914887322415409610766),(1843,1080962878159519856),(1845,1135026959979126877),(1848,1139547611097333965),(1849,104576031436796394391986205),(1852,1026919682966642856),(1854,10551803340134145040398),(1856,32342344752912628957028366),(1862,1116994970222714923),(1871,1080966172666880043),(1875,7600896314764337471503),(1887,9298140900131283918875),(1890,9298086840441269624910),(1892,9298239962829606887517),(1900,1135039061318017102),(1902,114857251103380087652335676),(1903,864741161536413760),(1904,264946977058585738679398121486),(1908,16040738983),(1926,136355549823183),(1928,16643940368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575318 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190a0a8cbe709c1 0x26e052809b11fe 0x56e3a3803f1035 0x5ae366860d1035) (w 0x106c52586df1b9d 0x6c60278a4c82e7 0x2eba0dac4450009 0x2941c941b7814a)) (q (w 0xe2e05288e08693 0x23f21c7c0a51629 0x2941384393814a 0x11160528a5c84e3) (w 0x23ea27ac0a512dd 0x29459444ff814a 0x5605280148a03 0x2a008c0a50021))) (q (q (w 0x2944bc400b814a 0x146e0528ba28a0b 0x295a2abc0a50bc1 0x29425c457b814a) (w 0x132e05284ca8973 0x19da2f0c0a517f1 0x2943c4460d814a 0x190e0528a1a8c47)) (q (w 0x1f22329c0a51851 0x29469c4677814a 0x1b7e0528d468d9b 0x29523bcc0a51aa5) (w 0x2943074789814a 0x1e4e0528d7e8c1f 0x6e22c1c0a50b05 0x2942e841b9814a)))) (q (q (q (w 0x1e6e0528a4e8ba3 0x4123e4c0a51a65 0x2941f24105814a 0xe06052838087cb) (w 0x19523f2c0a51cf1 0x29469d4655814a 0x133605284cc8fdb 0x387a0e5c0a50395)) (q (w 0x2942b747f3814a 0x1d0605287408adf 0x11ca2a5c0a50a95 0x29414e4473814a) (w 0xc7e052831e853b 0xc82233c0a508cd 0x2942844321814a 0x29605289188a13))) (q (q (w 0x6cc16487790569 0x20d455c8adc8ef3 0x7d440e85f30ffe 0x21bc06d854303de) (w 0x261c34b8a91027a 0x19ec33f88e31456 0x21aa33dc36b06ce 0x188c2ec82b505a6)) (q (w 0xc0c1828bdb0656 0xc162f981bb0c0a 0xbbc3fac5d910d5 0x44c34a884d06e2) (w 0xd9c24388510222 0x19644da8e6306d2 0x245440e80db027a 0x207411883050cf6))))) (q (q (q (q (w 0x19ec11781ef122a 0xc2ec8604860b 0x1c2c09e857301b6 0x2a4437f87390cbe) (w 0x2074182886f0a8e 0xd9c33d89150462 0xde41ba837706d6 0x16141f1838a860b)) (q (w 0xe921bac56112be 0x9821bbc36906ce 0x217a130c36906ce 0x5b458243799522) (w 0x21543c888cf0822 0xd9424b84b3097e 0x16044c043a586ce 0x20c3798e6287c7))) (q (q (w 0x1a543d8884d01fe 0x175406d82f5079a 0x11140528a810c9e 0x200c21e848506c6) (w 0xf3621e85e50d36 0x7d42c2c30d17f9 0x40c01b881d0f22 0x20d406d810d0226)) (q (w 0x1412086c85f0052 0x23943d844b7896e 0x21bc1d2849105ea 0xa441a885f1522) (w 0x1af45158411090a 0x233c2f289af0db2 0xd941b383cd10aa 0xe9621e836b10c6)))) (q (q (q (w 0x16c40182530219 0x17542d3804b071e 0x4941d1869507a6 0x218c21e83a5109a) (w 0x12e2428029106a 0x27142d3838f1559 0x12c242856307a6 0x57c3a4405b887a)) (q (w 0xf3442a87b101b6 0x16e02d884d0c1e 0x142c02d84970ba9 0x179202dc43d090a) (w 0xf7c5f1410d887a 0x15841ea845f15ee 0x43434a812507ba 0x10f402584850c9e))) (q (q (w 0x11bc5ca410d80b6 0x3fc2b0881d0f22 0x20d41b1860f0222 0x12c1e688550052) (w 0x12f408a404b892e 0x294c30785c30f12 0x43402d843d0d2a 0x642025c10d0096)) (q (w 0xbc56f814901aa 0x183c22f82f501f6 0xf34014843d0096 0xda41b381508097) (w 0x2c008869480b7 0x160419c83c5002a 0x127424f886f0f22 0x1d240ba805b092e)))))) (q (q (q (q (q (w 0x20d41b184f510aa 0x101402588510052 0xf1469b85c6802b 0x21bc3c885810672) (w 0x214424b849d093e 0x119411f410d8096 0x20d426d810d00b6 0x16e02588510052)) (q (w 0x1db440181f51039 0x150c06d81ef083e 0x1af44da8a2b090e 0xdac1b383651952) (w 0x436025885106d2 0x16b43d883771039 0x1e44369871f0a96 0x127425386fd10aa))) (q (q (w 0xd8c1b38a970a86 0x21bc2b0836906d6 0x45642f804b10a2 0x33bc3d8415183de) (w 0xdc41fc853900da 0x121c36886bf0422 0x7d440e876d01b6 0x5446f08803022a)) (q (w 0x21441b4836706ca 0x4520a8c85f0096 0x207442f880303ea 0x1ec208ac151067e) (w 0xddc42a87910a96 0x25444c2826103b6 0xd2c34b86990d16 0x302410382b9048a)))) (q (q (q (w 0x207418781150392 0xd8c0a8833f174a 0x21444378029106a 0x215208ac85f0096) (w 0x54202805b08c2 0xe844264015822a 0x14bc0e2810d0a3e 0x101442f8561002a)) (q (w 0x6da00ac753022a 0x16e2cd858115f6 0x436208823f156d 0x121c3688a2106f1) (w 0xdac1b3860501b6 0x21bc00a886306d2 0xd1208ac04b10a2 0x8520a8c5c30a26))) (q (q (w 0x1d7c34a87ed0656 0xcfc0e681510512 0xa1415881e3022a 0x5743a441158b86) (w 0x8fe3d8820787ae 0x2132130c2d71395 0x21c11f42898c1a 0xda41b3828900da)) (q (w 0x12c4288029106a 0x8fe4268115103a 0x20d41b48367040d 0x207402588510052) (w 0x49434a4207822a 0x1b410387b1011a 0x2134306823f109a 0x21bc0f7823a840f))))) (q (q (q (q (w 0xa441a83e31396 0x200c36a863d01da 0xddc36886bf0a72 0x45440e804b10a2) (w 0x8ee1b38365040e 0x1b5412d86a11821 0x5ec24387910e92 0xd9c0a5814901b6)) (q (w 0x218c014883506d2 0x214408a881d002a 0x8fe11d87b10096 0x26d424380db0295) (w 0x8fc42a88cf0d7a 0x21441b4836706ca 0x5443182070096 0x51211dc23b0f62))) (q (q (w 0x38c3c880db02f6 0xddc3d88369090e 0x1b41fc86bd136a 0xd9c1b282070476) (w 0x45440e804b10a2 0x21544f9810c847f 0x38c3d88791047e 0x26d4243837701b6)) (q (w 0x8ec03683f90d7a 0x218c08a881d040e 0xd940258851002a 0xa441a836906ce) (w 0x1d242098ab6802b 0xd9c1b28145029a 0x1a543c08a528097 0x3e407b80f50bea)))) (q (q (q (w 0x12c07dc01501f6 0x1c6426a88628097 0x1b8c2ec886b0642 0x200c34a825103ba) (w 0x21340488087011a 0x5401488350096 0x1d240a6814b00da 0x12e42a80fb028a)) (q (w 0x2461b383650b31 0x192460282ad0eed 0x2444318a2d0a56 0x3ee00a836304f6) (w 0x258c14580b90381 0x12c014852b08e2 0x2dac140410d802a 0xc340868863119e))) (q (q (w 0xd9442680fb103a 0x5b42ec886b06ce 0xa441a804b0f22 0x1a5207dc01510aa) (w 0xbbc5538583017a 0x542ec886b01f6 0x1d2412889ee817b 0x25fc306880300da)) (q (w 0xac415c8029106a 0x21ba07dc2b70376 0x24443186490faa 0x246014883502da) (w 0x233c1f984d710c5 0x20743d48697135e 0x21ac16487ed0122 0x78c07d884d0bb2))))))) (q (q (q (q (q (q (w 0x2f415882b70572 0x5b400a836706ca 0xa441a804b0f22 0x1b4306404b90aa) (w 0x2f62bd895e8123 0x94c18240fb8926 0x20d402587b102c2 0x1fd2086c8550052)) (q (w 0x1b4086886315b2 0x54261885f0c1a 0x6ec6fd83ba822b 0x218c21685cf0a8a) (w 0x43443586811456 0x20c2ec86c30d7a 0x130c08a884d0a72 0x541b3836510be))) (q (q (w 0x15da025c04b0f62 0x28ac38585430d46 0x233c20886bd135e 0x173c1d08863109a) (w 0xd9c1b285d910d6 0x15a40e4885506d6 0x130c496852300ce 0x217c0258803002a)) (q (w 0xe8423084fe8097 0x11a43fa410d8ace 0x45a00ac04b002a 0x3ac09e404b8eca) (w 0x31c6a2407b80f6 0x130c19f40eb802a 0x16e002805a822b 0xfc40fa80bf1485)))) (q (q (q (w 0x154c2b682728383 0x1abc19e87030412 0x288469384f1144a 0x76434783db0cfa) (w 0x70418382eb1452 0xf0c2c0826305c6 0x11fc0fa80bf1096 0xfc423f800507e2)) (q (w 0x1a0451682728383 0x7042a28a270dfe 0x7d405f884b0b02 0x11c6e940bf87e2) (w 0x2a6c0548027075a 0x20c5df835d00c6 0x2a013c0150822 0x70c2e140478c7e))) (q (q (w 0x3f44eb41c18016 0xc9419481c10202 0x236c09e41018d12 0x70e126882c8383) (w 0xd220ecc43f19e5 0x55c3d74207886a 0x55e101876b0e8e 0x3d400780091981)) (q (w 0x8ee0b287a88413 0x1df211fc16f13d9 0x1de4023426388e2 0xff422283b8808f) (w 0x9ee19f8ada84e7 0x3c32144c47116dd 0x44c38242d788e2 0x25fc01143058222))))) (q (q (q (q (w 0x3a7c47b809c8643 0x20b43e080b901b6 0x42442281110f3e 0xa44bf802301fe) (w 0x3fe30780b98172 0x8c74f808305d9 0x2a9c43e84c30762 0x20b407f8b6f087e)) (q (w 0xd340eb8bd08213 0x446350863d069e 0x123c1df872b156d 0x12e444d887d072a) (w 0x11b42348aa708be 0x316407f8b6f087e 0x4dc05c80170212 0x2e400781d88213))) (q (q (w 0x28ba1a5c5f903b3 0x316c5c586e30b1e 0x82474f879f1d92 0xec4187889b0046) (w 0x230c4228aa708d2 0xf3c014843f0986 0x1f0407f8b6f03b2 0xd2c416847f0212)) (q (w 0xa2423480988213 0x2e45b78029028a 0x2e607f8109029a 0x3fe43e8cab116d) (w 0x3545ae8d610519 0x2e4484879f108a 0x21144d38a3b1136 0x24ec4f9814502fa)))) (q (q (q (w 0x38c13a861c8213 0x70c4bf86e3051a 0x17fc04b84e1049a 0x226c3cf89090212) (w 0x24ec4f9814d0296 0x3c004817d028a 0x95a084c0b9111a 0x1e7c416890902da)) (q (w 0x5f6014828d108a 0x3d40be846b1135 0x2e408480db101a 0x59c26f40f58012) (w 0x250c5e341099212 0xae40c64167893a 0x1d0c51d806d02fb 0x2a9c306842b0352))) (q (q (w 0xa442285090046 0x27e20c6c2e301ea 0x63409241c3829a 0x13142ba88c2831b) (w 0xb4c0b38e67036e 0x11b460482b90592 0x5c104806116de 0xa442280b9111a)) (q (w 0x5ec2ff889b029a 0xb820b3c9f9031a 0x226a0c6c5fb0d76 0x28ec0d241098212) (w 0xb0c03088b70046 0x1fbc23488c116de 0xa34213893f0212 0x21140b280e305c6)))))) (q (q (q (q (q (w 0x22343be879f0052 0x5405c80f502ce 0x3d62348b6e80c3 0xae40dd86c113dd) (w 0xa46b082770f42 0x52c011814d00da 0x41c0048031131e 0x1112030c061105a)) (q (w 0x1f2400b84ed083a 0x18442d64109802e 0x13b420280fe82cf 0x2c432d86bf096a) (w 0x59c274875700ea 0x2e4446810910fa 0xa442280610f82 0x399c15484c08163))) (q (q (w 0xadc0f18a650882 0x3fe14380290562 0x22343c3812510f9 0x42603087c10172) (w 0x42446184c90a79 0xb4c0b38e67105a 0x61c422814d0592 0x59e15c80b10eae)) (q (w 0x70207fc33f01fd 0xf8c0118a3b00e6 0x20b427481091186 0x2e415c816701fe) (w 0x6140a680610f82 0x2c43ab8187108a 0x20b2039c2870562 0x24183830f04ba)))) (q (q (q (w 0x2c60148845002e 0x1c43ab855b0045 0xa442280610f82 0x1843e084e9061e) (w 0x2e40148845105a 0x28ec2c989ee81ff 0x9dc6b081bb0572 0x18407f824d0046)) (q (w 0xf2a07fc029108a 0x3c00b800901fa 0x28ec2c981c08213 0x32720b3c7c10046) (w 0x25fc2b4827d19ce 0xa442282b902ce 0x2e403087c109d2 0x189c3958034830b))) (q (q (w 0x18bc460864703e6 0x196c185887d0732 0x43414982bf0586 0x24c0b38dbf0ab6) (w 0x61460480231476 0x229c3f780a30012 0x20b40148845111a 0x2e403087c109d2)) (q (w 0x5400787570efa 0xd607f88c30212 0x1cc01a847b16dd 0xd60148061035a) (w 0x349a039c0710045 0x3aa07fc3c316be 0x1bfc32f813b00f6 0x1b9437384f101fe))))) (q (q (q (q (w 0x129421986c70d96 0x2c9454284870946 0x38d43cf87ef0146 0xd4551877d0f82) (w 0x3d445b83c300c2 0x1ee43e80b9111a 0x20c051c2870641 0x1ec36a865f17ea)) (q (w 0x2e43e0879f111a 0x18401a8aa301ea 0x3d4092846b10fa 0x8c3068608806b) (w 0x195c09e806d12fe 0xac415c834d0d2e 0xa44228161050e 0xd444d80610f82))) (q (q (w 0x3fe15188b680f7 0x2e4446812510fa 0x1f04014884502c2 0x8c01a889b00c2) (w 0x230c0588e328213 0x422058c029108a 0x2412e882d12fe 0x1ec1838287002e)) (q (w 0x18140a8804a8213 0x2c42c08109051a 0x18405c800f00f6 0x16041e0404b8052) (w 0x2c600a863080f7 0x1aaa084c0150d51 0x5432e413b802a 0x59e00a86ac82a3)))) (q (q (q (w 0x18aa0c2c0150c4d 0x541be4187802a 0x76600a8baa835b 0x370a0d2c0150349) (w 0x540d141f3802a 0x95e00a8dc48347 0x37f213ac0150af9 0x546ea427d802a)) (q (w 0x74e00a81d28513 0x2b2154c0150751 0x5422a40ad802a 0xd7600a840a8697) (w 0x62a1b1c0150a99 0x4043b64015802a 0x10f452985c28203 0x1c143a5876c8317))) (q (q (w 0x62e05c818b060a 0xac40e2899105c1 0xa414282b7042a 0x11a401a82110e0a) (w 0x9b43e0403588d6 0x2114095844b02c2 0x3b843e0412b9136 0x203445b86091212)) (q (w 0x181401180db09a6 0x223443e8211049a 0xd4095889b0316 0xeda01ac27b0052) (w 0x4dc06f412b8be2 0x62e09b86f281bf 0x67210ac5810671 0x158417c419d8366)))))))) (q (q (q (q (q (q (q (w 0x9ee18f8472849b 0x100a095c12b0999 0x4dc1cc42f98ace 0xc7e3c08aa6860b) (w 0x169a19cc1cd0be9 0x6c61e981b107a6 0xe8404d844d0bc1 0x4e204dc5630026)) (q (w 0x8c3d7873f04a2 0xd9602782cc8273 0x5c40a7847b0621 0x62c0a68029028e) (w 0x51c0438036828f 0x1f120a3c1b10052 0x1eb42ec803f08d2 0x4a43d1403f8e7e))) (q (q (w 0x19042ec8f111062 0x4a60d8802908d2 0xe8405e82db0925 0xf4c00989ad0376) (w 0xfc094815b0362 0x21c04480230d82 0x51c04d81b100da 0xb34014816b06ca)) (q (w 0xe1c1cd8272807f 0x4a61e9801308ce 0xac4098829f0515 0x247416b8579031e) (w 0x21c22682710986 0x2f44af81290092 0xfc0818567149a 0xa41e9800f0026)))) (q (q (q (w 0x3ea01fc09b0362 0xfc08983d30bf2 0x4c07d403f8026 0xd9401f85f107a6) (w 0x121421e8490807f 0x2f628385e48137 0xb3a07dc42f07ad 0x2182081c42f087a)) (q (w 0x1ff2094c3231d7e 0x84412e413185a6 0xb1c16887fd0432 0xdc3c181010c26) (w 0x212c09b887102b2 0x144c2d640378052 0x20cc2fe88330b86 0x53e142897e828f))) (q (q (w 0x31c0e0827d0cd1 0xb541dd87830452 0xae40a38ac50bba 0xac4014884b0ff6) (w 0x89410f834301b6 0xa1419f81b30652 0xc1c17180230052 0xaac1a985ac82b7)) (q (w 0xa1435981c50ffa 0x51c152813082e3 0x4c6171815b02e2 0x6ec322808306e1) (w 0x7bc30982b90b86 0xcfc01181310d12 0x53c014884b050a 0x18b42f486648263))))) (q (q (q (q (w 0x170c302810b020e 0xb8c0a381310f8e 0x2c7c45041318c26 0x5940b685910f06) (w 0x42c08387a512ba 0xdc3e3860501f2 0xde014884b0262 0xae436280a70f05)) (q (w 0x111c604815108d6 0xf5c20784090046 0x57459e811b1dc2 0x22f4191875d0cf2) (w 0x20cc014884b1166 0x1f1c01b8ebf1126 0xf1c0fc40a79106 0xb9c02282e88263))) (q (q (w 0x51e5338842808b 0x1eb20a7c1850c5d 0x12320adc81b02c2 0x151c715415d8822) (w 0x12744a5891082c3 0x5b624b864e82cb 0x5c64b984bf0181 0x30220c5c6d919e1)) (q (w 0x130c56a41b18aa2 0x7e61b186e28367 0x86641d80ed1035 0x228210fc5d90311) (w 0x5d6425875d02ea 0x13742d08a2d1421 0x120c4a886d9056e 0x89621789fb0b52)))) (q (q (q (w 0xc3c1288c0d1131 0x8944128751107a 0x1b40aa8b5902ea 0x2340a280db005a) (w 0x161c0a68c6b0046 0x5d601480f304da 0x167c21b81b5044d 0x17941ff80d30016)) (q (w 0x5d415a8ac9056e 0x11ac079858704da 0x23401680090052 0x30c079400b829a) (w 0xa40a6800b08d6 0x1e0422f400b8056 0x53400581488057 0xac38085d68017))) (q (q (w 0x30e1d38009029a 0x51407c87230071 0x2c014814d0292 0x3e620a895281a7) (w 0x1d1c422883b1086 0x1b04036899b1036 0x1d3c1da875482eb 0x5d40b787450e9a)) (q (w 0x49c28d80230d82 0x82c002806d0116 0xa40a68a1d0292 0x34c005800d0012) (w 0xe9c22f843d01b6 0x2e0a681450186 0x1c8c3a381630f1d 0x34e23581568187)))))) (q (q (q (q (q (w 0x1bc20adc15b1049 0x55c005846b0052 0x1f92005c00b0052 0x55e120824303ce) (w 0x18642d885f10f01 0x5be235812682c7 0x3ca05fc0bf1085 0x70c00c41758052)) (q (w 0x53415080290016 0x30c093401982ea 0xa8440587d28187 0x5344fc846b024e) (w 0x30a005c00b0052 0x64005846b0052 0x1bc401480d30017 0x1e22005c00b0052))) (q (q (w 0x15ac19a40199502 0x34e329845e8187 0x5d60f081e90a3d 0xdfa0dac43d0919) (w 0x7f401141c383ae 0x44e08981b883af 0x8a0f3c9410501 0x2c433841e98b4a)) (q (w 0x89646f888483fb 0x2282113c68d16f1 0x1c12114c2251786 0x55c60442418172) (w 0x8ea121c1c90362 0xe54430423b8586 0x130c45d80670786 0x3b4136c3f1062e)))) (q (q (q (w 0x285c2c58af884e7 0x8c41880ed1176 0x19644ab89b51456 0x9cc13ec0231c1a) (w 0x176444881891062 0x16046f04273826e 0x20ac0cc8744853f 0xa8611280ed1d7e)) (q (w 0x20cc24e815f0e89 0x2d5c094415f904a 0xfc409b82650206 0x1b412141038572) (w 0x57c0348c090206 0x1584115829f0542 0x9cc3a9410384e6 0x2094554882a8253))) (q (q (w 0x22ec73583fa82bf 0x57c15188991086 0x4f432c89b50236 0x8c04181290542) (w 0x9cc1f881370206 0x31740cf41038016 0x25fc0d882870ade 0x6e0e485610036)) (q (w 0x61417480ab1589 0x13c4098801b03b2 0x2afc0a882570cea 0x1a7c3458739127e) (w 0xae4445834d0d2e 0x214c44387dd1812 0x12ac2548823061e 0xa24175401b9126))))) (q (q (q (q (w 0x1a2c31b8a0b004a 0x2ee434b865711c6 0x1b8c55f815111e2 0x283412582470222) (w 0x8c041888b03ea 0x2e3425484ab0036 0xfc43a98893061e 0x224441188870fba)) (q (w 0x40c442845b1076 0x9b200dc13704e6 0x3b42ec827d0bb2 0xb82081c00b18ca) (w 0x207c088c3810362 0x1e32094c56119ce 0x302415c81290c16 0x3742094c82b1036))) (q (q (w 0x14e465582a90756 0x16e436186970192 0x1d141b1823f04a2 0x1e341c087690356) (w 0x4a401180831c86 0x20ac1e187531066 0x207c41387cd1036 0x1c2094c01b0206)) (q (w 0x1a40538131861e 0x1d4c11580ed026e 0xb0c0b740a787e2 0x22ec3a9811b04ca) (w 0x8c04182a31086 0xfc409b8129014e 0x29e005801b0206 0x139c0ac83810ee5)))) (q (q (q (w 0x40e41d8853026e 0x339c08880df00e1 0xc3c08185611812 0x176442987531126) (w 0x20ec411801b1122 0x388c3a740df814e 0xc3c06f802303ea 0x20ec41187531126)) (q (w 0x22442ec888b0206 0x17d200dc0a70036 0x3b409840a7863a 0x40e00d876281bf) (w 0x176445d80d91e21 0x7fc63286410046 0x3062081c4c30206 0x40c3a941118336))) (q (q (w 0x220c2da8b8c8237 0x8c2ad874c8253 0x20e4441830f01be 0x6c09b882104ce) (w 0x22413041318236 0x54629b87cf0113 0xacc0ba8a6504d5 0xd844e38aab017a)) (q (w 0x2094212808108d6 0x1d141b186e308a6 0xe8409281510046 0x1f344138561026e) (w 0x46c09888331036 0x2240d0411b8206 0x117a044c53700ce 0x10041df806d01f6))))))) (q (q (q (q (q (q (w 0x2a9a07dc3a112be 0x158407d8677086e 0x299405e82b282a3 0x18b40ba826b0126) (w 0x204235836109d6 0xe842b08425021a 0x5440984081824a 0x4ba081c11b0206)) (q (w 0x40c1b9836d00ce 0x40e0988561026e 0x22208dc7531b62 0x36c4044c3a1024a) (w 0x19b4506412f90e6 0x4c6011840100da 0x101427181f90e9d 0xe8404088850262))) (q (q (w 0x221c3ee8561026e 0x8c0fa80231076 0xc3c6d8888b025e 0x6c439811b1126) (w 0x2c081883b1046 0x376c1d6805c8037 0x704185830913ca 0x10544df85490cb6)) (q (w 0xc5c3ad891104b6 0x176446087f701da 0x36c400d8c650ec6 0x40e0368a9a80bb) (w 0x6c08dc4c31e19 0x176320800b00ba 0x8c06f83e31185 0x20b444688b70546)))) (q (q (q (w 0x4be02e801b10fa 0x25fc384852d1301 0x8c0e485691812 0x209420881318536) (w 0x90a0a8c8211062 0x57e03681598ad2 0xa8c42e816f8046 0x8a0bac0ed0786)) (q (w 0x5d445d41f98486 0x7fe440889f0822 0x317211fc2a31131 0x2f40cf86210446) (w 0x339c14384f30c46 0x25fc45e83070e12 0x37c0388c090362 0x5d401185690392))) (q (q (w 0x269407684110536 0x14076813706be 0x4ea111c15103fe 0x137c09dc1a70932) (w 0x241c20b84190582 0x16044c080230536 0xc2c18783091106 0x21dc34b86d90502)) (q (w 0x2c434341a78fb2 0x2be40d180ab04f2 0x564011825300f2 0x2364036801f10f6) (w 0x69c32b868b1222 0x7fc11187d910ea 0x104098401f82a2 0x6c00f8891110a))))) (q (q (q (q (w 0xb8200fc12f00ba 0x30240d88ce708d6 0x10543a240ab8ad2 0x94c0e986c307ea) (w 0xf0c05580231d4e 0x4dc41387cd1056 0x1d72098c01f025e 0x37c1f18323163a)) (q (w 0x4c4076805d025e 0x1dec299879c82a3 0xb0c186870f080a 0x22ec5e68dbb0682) (w 0x94c041890715ba 0x1a5c0a880230546 0x4bc32d865713ca 0x546098805d003e))) (q (q (w 0x544706816f1221 0x36401141318262 0x16044c0874d01b3 0x8a0a8c30f1106) (w 0xbac0fa816f8156 0x54414086970d16 0x4c4410826710f6 0x17400f812f026e)) (q (w 0x178c627874e8263 0x7d40e9845d0e2a 0x2ac01182530106 0x21cc41188911116) (w 0x4bc09887dd110e 0x1b4069401f803e 0x22dc04480230002 0x2ae2b3882d0742)))) (q (q (q (w 0x8c14d841b0e89 0x34e41888250112 0x285c12980d1120d 0xc2c18480890046) (w 0x195c33e86970502 0x4be3fb88af0cb6 0x227c09780911225 0x17400f80ab01a6)) (q (w 0xa6c199412f8036 0x3ec011840504a6 0x2ac069812f0112 0x159c02e801b026e) (w 0x401140ab803e 0x22dc086808900da 0x6ec29240d3905a 0x1b401181ab0c2e))) (q (q (w 0x3ee086808908d6 0x160449b80d90eb5 0x285a06cc30f1192 0x4be175806d02b2) (w 0x1a5c32b868b1222 0x3b445d80d90502 0x94c16181c081b3 0x11ac0368023024e)) (q (w 0x3b406c810d0112 0x6c05580d301f6 0x1d3a055c01f00ba 0x34e011829b0836) (w 0x74c4af86ff1859 0x434230806d04e2 0x94c0fa80d3110a 0x13bc44580890046)))))) (q (q (q (q (q (w 0x224444683a10c76 0x1f7444388531046 0x159c02e801b0156 0xa8c421401b803e) (w 0x20e440d883b00d2 0x200fc01b00ba 0x17403488430122 0x7c00d881b1076)) (q (w 0x29c0ac401b8016 0x18d41ae401f8392 0x2f644d6405d8576 0x24615f82bb037a) (w 0x2f1c34f893f06b9 0x61c058866f0122 0x24618780c901d6 0x10a4604848b1191))) (q (q (w 0x2ae2028102814f 0x2c62618ad50725 0x163c0388a17099d 0x23243d1806f01ba) (w 0x2c40b581370bb2 0x1be24b801b18ca 0xe0c06085f109b1 0x19c2b240b1870a)) (q (w 0x1e8c1cf8a7f1cfa 0x34e2ec8763113e 0x10441c982991191 0x34c44f88bb0f46) (w 0x31942ec876316de 0x2c424b84c300de 0x21c2037c1370036 0x207c436885707f6)))) (q (q (q (w 0x9d403380228163 0x227c45d88c9073e 0x130c2ec8b6f115e 0x2c425c81b318ca) (w 0x125c00d806f097e 0x81a037c137043e 0x5c425d834715aa 0x29a058c4c30be2)) (q (w 0xefc1fc86c30d42 0xe5418b81a9091e 0x1c403381c901b6 0x1b6402e8bc6814f) (w 0x388c788405d8d2e 0xc3c0538023142e 0x17643b180a79192 0x319409b84c30162))) (q (q (w 0x272c02c8a0e8163 0x6c03780b081a7 0x12ec1038cdc80df 0x39f2058c5f102e2) (w 0x1a5c32b868b025e 0x20c406e830d0502 0x3ee2b4822681b3 0x94c0c588e3045d)) (q (w 0x227c4608a170106 0x3ec2ec80231102 0x1c2037c06f0986 0x1ba081c30f01ba) (w 0x1c42037c6410016 0xfc26184b101ce 0x39c0cd410d8036 0x4be258803f1832))))) (q (q (q (q (w 0x1bc086c5d90219 0xc5c209848c80df 0x121421e88810eb6 0x62400d806f113e) (w 0x1be45054131826e 0x6c3e5813082a3 0x12b45c6413180de 0x1d4c3c6883302d6)) (q (w 0x61e412813100de 0x10f42f2894f0c1d 0x6c037818708fe 0x272c3a58a0e830f) (w 0x3a9c01185690392 0x4dc21e848d00da 0x74a0c4c821090a 0x68e011808304a6))) (q (q (w 0x61c41684110311 0x6c0378821104a 0x1b645f2864e830f 0x4f44308657077e) (w 0x5ac03880230106 0x183c06d81870ea6 0x6c21e845f072a 0x154c2c441a780de)) (q (w 0x1c0c62d84f107b2 0x288449f86750716 0x91c5e087710cc6 0xb0c15e868f0d22) (w 0x2741758bfd0582 0x1b3c038802303ea 0x21dc3ec887b0f2a 0x30430780db034e)))) (q (q (q (w 0x61c0988485026e 0x1c6037801b0ada 0x17bc2ea81a10b55 0x12e204ec4850876) (w 0x1b84060c09d14fa 0x10f42f284850ea6 0x1bc00d80710263 0x15ac24a89ea80e3)) (q (w 0x1e6406e8de10046 0x1d4c45080c1026e 0x1794038889910ae 0x1bc00d8485087a) (w 0x125c53f4071830e 0x2e43cf80cf1cfa 0x4dc041848d0822 0x7d41298bfc81bb))) (q (q (w 0x21ec62b86cf10fa 0xb6206ec13701ba 0x17bc2ea819f0342 0x69e21e8485097e) (w 0x5c421e85e501ba 0x1a6c0118137090a 0x30406e41b38036 0x1a6c011843d0bca)) (q (w 0x6c24281b30dc2 0x306038818700de 0x94c24480db0c1d 0x6ce09b856b03ea) (w 0x6cc0ffc69b0045 0x1c406088991136 0x2c037801b030e 0x12140b886e080e3))))))))) (q (q (q (q (q (q (q (q (w 0x1bc3e580708183 0xfb43c740718036 0x1bc3a9813102d6 0x210c40d81f50036) (w 0x1c4034813718c6 0x4c40b481b48263 0x20f400d806f090a 0x1a409b8c631072)) (q (w 0x1bc3e5800b00e2 0x2c4053406f8036 0x130c09b8ad50f36 0x1764418886d0ec6) (w 0x15142f885c480e3 0x36c1d788c90722 0x1c54185830f0612 0x1f240e98a0d0912))) (q (q (w 0x1e8c041825308ba 0x3ec06c8023142e 0x21b441880711182 0x17643b188af0fee) (w 0x1904037801b0986 0x192c53282b280e3 0x187c23582f1067a 0x175457b81a7144a)) (q (w 0x10f404d8a870bca 0x29e25980c1090a 0x4dc00d807100de 0x192c49082b28163) (w 0x27406782870fae 0x1794052843b0136 0x2760608485087a 0x6c038806f0162)))) (q (q (q (w 0x29c04e406f826e 0x1be005806e80e3 0x6c03787cb021a 0x1be24f81208037) (w 0x25444c281790469 0xc3c34b86990d16 0x29e3f5834c813b 0x2c606d8d030431)) (q (w 0x220c3ae8ebf0e51 0xdec0db40c19142 0x8c44858268819f 0x8c0c78c4d16aa) (w 0x1fb470a825f08e2 0xfac12281e108ee 0xecc738855507ce 0x14ac09b80cf071a))) (q (q (w 0x33e00d85cf0376 0x158406785a30c49 0x29dc08c40cf8986 0x26b206cc9e702d6) (w 0x5ac397410d861e 0x15c09a869913ce 0x11642f682b9054e 0x36401140578936)) (q (w 0x7b43a08b550a6a 0x140416e818f00ae 0x15141cb824507de 0x158454e838d00d6) (w 0x304238852b0ea6 0x15e00d8753026e 0x208c41081991055 0x1a841228bcd0e8a))))) (q (q (q (q (w 0x23941a486e30766 0x2acc0268b870182 0x4dc3a98057080a 0x13600d80cf06f6) (w 0x279c0b584a10231 0x7243d5898080af 0x1a0472f81d280d7 0x33e261892c8183)) (q (w 0xf5c4ab859715f1 0x182470683c30cb2 0x4dc43e882d116e 0x198c381811e81b3) (w 0x7c415f82bb075e 0x12240e089e50d2e 0x101c129865b0cae 0x89444d82f71222))) (q (q (w 0x1f8444a8875110a 0x102090c56b104a 0x5426f40d981b2 0x24fc46c80c7030a) (w 0x1a7c03c807d0cae 0x99c3b881c10d2e 0x241c43b88210fb2 0x4dc208841904a6)) (q (w 0x29dc0f8813a802b 0x1264558407d97fa 0xc2c31a81670862 0x5415f82bb00fa) (w 0x20843ec82670ee2 0x105c20c825310ee 0x10406c81370822 0x4dc03580230242)))) (q (q (q (w 0x6c238804d0bba 0x13a43048a9a80fb 0x1c1c08f40d9826e 0x1f643b880eb01a2) (w 0x304753808300f2 0x1bac27c82930426 0x94c2e5890715ba 0x26940db83d901b2)) (q (w 0x1a0432f89e50c6e 0x239437186dd0d42 0x30a03cc471026e 0x1ac0118079044a) (w 0x6c026807d026e 0x37c2b2822c80d7 0x1044461882d061e 0xc3c04e828080fb))) (q (q (w 0x21f441088830b6a 0x1f6020807d013b 0xc3c06f84c70501 0x21d444288a11136) (w 0x2cfc41540c3904a 0x68c06780d98a46 0x138437186dd13ca 0x208c419882d093a)) (q (w 0x159208fc8270f9a 0x230c090c16501be 0x57c54d4131911a 0xd6c706413581da) (w 0x4fa09ac1350046 0x3a40ec80eb00fe 0xc3c0e8828080ff 0x4c409a889301d7)))))) (q (q (q (q (q (w 0x274439411f823e 0x1ac061807d023e 0x1ac4410406b809a 0x27607f802280fb) (w 0x3fe43e85811302 0xc1c05a8a690029 0x1d642a2802308e2 0x166c00280431302)) (q (w 0x10403e80ff0b02 0x21d411f8884802b 0x5403c4043904a 0x16044c080230086) (w 0x230c06f809c802b 0x9d443d404390fa 0x21dc44180df0046 0x10403e80430822))) (q (q (w 0x1ce408e882a80f3 0x138435386d909e2 0x2084416849d0cce 0x27600d85dd1066) (w 0x3fe0ba81211179 0x37e06f86a51659 0x10c06f80ff1105 0x3ac4464043813a)) (q (w 0x1e402188231126 0x13403580150186 0x91406040158036 0x101417986c30e66) (w 0x173c4b187ed05ba 0xe544968023077a 0x158429584c30a32 0x24b40118ea70087)))) (q (q (q (w 0x209c40f81370986 0x13600d852b1042 0x1ae41084570311 0x166c21088050e81) (w 0x1aa03cc6390ac2 0x1b8c472404d809a 0x3a9c12981d300d7 0x4dc2f889810046)) (q (w 0xb9204ec7cd104e 0x24b403380d9072a 0x17040e987148187 0x209c061802304a6) (w 0x125c24740c38f9a 0x148c0d4805502c2 0x24b44e580d3141e 0x3a9c01185690392))) (q (q (w 0x27441980c300da 0x208409b882b0986 0x54026807d105a 0x54026807d0312) (w 0x228c0a88588809b 0x20c02184f709f6 0x173c49681bb0046 0x1341bd852b0986)) (q (w 0x91439940438036 0x7d403ec24f00ab 0x173c49681bb0046 0x220c18784c310f6) (w 0x10c1bd852b13a2 0x10e026801b002a 0x24c404ec50d0be9 0x52061c4110172))))) (q (q (q (q (w 0x123421f809d1262 0x260401180830186 0x27602180150be2 0x187c19d8c5905d9) (w 0x8c74f8e670ab2 0xe4c2828b8f077a 0x17c40b8898108da 0x6a2061c01b026e)) (q (w 0x156453940d98a2e 0x14740dd87ed135a 0x30c129862501b2 0xe4c28285ff091a) (w 0xef404e8b8f08da 0x260401180830986 0x5409b85f102e2 0x276021804d0036))) (q (q (w 0x12e4672816b03cd 0x30438a40c3892e 0x94c46a85771166 0x30403540d98106) (w 0x1ae12980d909f2 0x37e0e480b90be9 0x1b44e580d30d09 0x6a406f80c300c6)) (q (w 0x15a40e48067072a 0x37e00d85310986 0x2e605c83390481 0x2832048c0c70121) (w 0x26dc74f830f0d82 0x37c01180830036 0x540268043013a 0x31c20880d8818f)))) (q (q (q (w 0x5429180df0046 0x31e04e8043009a 0x91c70e865700b9 0xf450680910496) (w 0x230c05c877d061e 0x20c3f788a71d3e 0x24606081e480bb 0x20c02e841100d5)) (q (w 0x130c496802308e2 0x19e03381e880bb 0x341b68013002e 0x274261805d018e) (w 0x10c02680150036 0x187c2ac8d8280bb 0x165451b406b88ea 0xa0434b868b168a))) (q (q (w 0xe4c282806b060e 0x17c41de884f10fa 0x8c236887b03ea 0xd2a04ec5f11302) (w 0x2cfc34184a90b7a 0x27942918edd0c06 0x1a6434e892d130a 0x9d42a382810046)) (q (w 0x21ec04e8883061e 0x1f6443e88770986 0x5400d804300ba 0x5c42ab4043809a) (w 0x40c011405d890a 0x30c3cf80dd1186 0x17421e8485053a 0x34a04ec1370036))))))) (q (q (q (q (q (q (w 0x20c01185690392 0x1754120815d00da 0x12143e1809d0c9e 0x6c236843d0bca) (w 0x5c1bd8066813b 0x2741b9836d0026 0x4dc21e85e500ba 0x5402680430036)) (q (w 0xdec0b88066813b 0x341b68013002e 0x396a033c48506e6 0x3b1421e809b0bca) (w 0x1e44418a8b092e 0x12fc3678a768137 0x148c05a40b9892e 0x360c1838545171e))) (q (q (w 0x2e429e87590b5e 0x20144c0802304a6 0xf2205ac4850b36 0x1ae414884f1008a) (w 0x7cc08481ad0dda 0x180c37784ab0952 0x1ce44c2893f1dba 0x1a5c34c869f0d16)) (q (w 0x220c18786510502 0x21dc04d887d016a 0x10c033809d10f6 0x6c2ee8137009a) (w 0x33a021c01508fe 0x15450640458a56 0x8c2b5889903ea 0x2744450830f008a)))) (q (q (q (w 0x209400d8015026e 0x53a022c04310ae 0xc2c07480e50192 0x12241aa82bb057e) (w 0x22640fa8357141a 0x11c42b582530eea 0x4dc2f889810046 0x13644d88950fc2)) (q (w 0x2cfc2b982590159 0x180c29185bb0b7a 0x22642618297125a 0x261443a88950fc2) (w 0xa0434e89e50d32 0x5402688a1061e 0x11444d88250036 0x245444c40558086))) (q (q (w 0x154011856b04a6 0xc3c140869711c6 0x11444d804d1142 0x209400a801b026e) (w 0x388c3a840458086 0x2284011830f03ea 0x121443a80791bc2 0x5b2026c8571132)) (q (w 0x13c45488a3f077e 0x1a643538739130a 0xc3c14086670d2e 0x20942ee805d1142) (w 0x4dc026889b1132 0x6c00a8045104a 0x76c3ca40158086 0x114c020404390f6))))) (q (q (q (q (w 0x684088404189c6 0xdbc23182f8808b 0x2694022404d8ace 0x11f2022c03f01ce) (w 0x2694226867706ea 0x10a02acca7154e 0x10e4c289b512ae 0x148c02ec3950ecd)) (q (w 0x8c462786330376 0x21cc021888280cf 0x1e62b383448087 0x1d144198dcf1059) (w 0x9540b9409b9046 0x208204ec8230e8a 0x12b45a140438086 0x1f2428d40ad8a8e))) (q (q (w 0x2e60df8022816b 0x8a061c1c70045 0x8ac04b408b8116 0x24e1158092812f) (w 0x812063c23d0045 0x8ac13540c98456 0x34e0e48022819f 0x8a042c0850045)) (q (w 0x8ac13740d98472 0x37e11589f481bb 0x1fa2072c22b1555 0x337c01140e78456) (w 0x3ae62e802281d3 0xb7a07fc92d0045 0x8ac3f341038456 0x44609680228213)))) (q (q (q (w 0xc0208fc22b0b65 0x8ac0a941218456 0x4c611584ea825b 0x83209ac22b0afd) (w 0x344c01141378456 0x4fe65980228277 0xa3a0a7c77f0045 0x23c01141518456)) (q (w 0x2de05b8022811f 0x8a018c0310045 0x300c01141538626 0x5861f1802282bf) (w 0x4e20b2c22b0411 0x55c01141398456 0x59e635802282af 0x2020b6c1b10045))) (q (q (w 0x7c01140818456 0x5660ac8022803f 0x8a044c0890045 0x1428d402381f6) (w 0x2d60bd80b481f7 0xa440d80150f59 0x56e014815b02e3 0x12da02ec1bb00b9)) (q (w 0xc641d741738712 0x140c2d741758a8e 0x148434f8545127e 0x1514714417995ba) (w 0xc1c3ac86b5092e 0x954124417982f2 0x1f040bc87b4830b 0x16a0c3c7af0f72)))))) (q (q (q (q (q (w 0x5ec13d405b8aae 0x222c257874e8313 0x66606987bc831f 0x68e0db83870099) (w 0x2220b9c38d02e5 0x51a044c1990f96 0x23bc14d41478052 0x39429241998f82)) (q (w 0x6643dc8445083a 0x1f142b385d90742 0x17241fd41998f66 0x17643e587530f8e) (w 0x1eb43d781990f8a 0x69e04480290036 0x1ee42ec87cb0101 0x1f140448199034e))) (q (q (w 0x2c014801b0f5e 0x2ec50281448103 0x117c18f842b0872 0xe847868ad5025e) (w 0x20426185d910da 0x183404689d68177 0x2ec046c1250b06 0x176404640bb8102)) (q (w 0x46c04641998102 0x1dbc1228584834f 0x4bc2a583610f46 0x109443684c315aa) (w 0x212474681a7011a 0xa405d81991062 0x20600580810112 0x254410740bb88d2)))) (q (q (q (w 0x1a5c2888419082e 0xc3c596803d01da 0x1c74735888b179a 0x282a01ec899117a) (w 0x8640dd813d1216 0x68c0978c1900da 0x206c04080890986 0x6660148843106e)) (q (w 0x2b443c784970bdd 0x233439c872d015a 0x1ec260884b0b6e 0xa1c1ee844309de) (w 0xbbc01f84850fa6 0x69e03681a2815b 0x664056883b0002 0x20dc4228843107a))) (q (q (w 0x22404080291036 0x5d61498174815b 0x11418f800f0125 0xbbc261839d009a) (w 0xcba022c0890102 0x1cdc5488ad1077e 0xd8c3a2404d8dfe 0x130441985b7009a)) (q (w 0xf7422184ef00f6 0xfc24287cf050e 0x1f34044808105de 0x11403c404d904e) (w 0x1ec04e883280f7 0x1144158825009a 0x4c2026c089015a 0x159c1d081a30156))))) (q (q (q (q (w 0x2762d287e28127 0xbbc014803f024a 0x9d2055c0890102 0x24c0768ebf110e) (w 0x2740fa80130452 0xbbc1f88029007a 0x2ac04482530102 0x2b4022804d00f6)) (q (w 0x24a01ec045024a 0x204044803f09d2 0x13a4025404d90ca 0x226c02687050482) (w 0x2041778045007a 0x151437d8620807b 0x2ad44c18307080a 0x148c2f3806d049e))) (q (q (w 0x24740d1812f0376 0x94c3d984c31832 0x9d40fa87c700f2 0x1ebc3e087b90f7e) (w 0xa401e87ad0f76 0x2c05d80890102 0xf43988080807b 0x18942f8831e807b)) (q (w 0x1f3a022c567068a 0x68a025c029013a 0x1140258013010e 0x2041778089007a) (w 0x130c65b842a808b 0x114025c08d154e 0x204398803d0102 0xf6005808108d2)))) (q (q (q (w 0x116118805d07ed 0xc12026c43d02b9 0x51c3e983d10162 0x318c422815d087e) (w 0xe4c01e8839107a 0x6c2f881730692 0xce401488370f5e 0x20e42f8815d087e)) (q (w 0x1a4422846d18c6 0x1ebc00d803d107a 0x181c41d405d8052 0xa401e88390432) (w 0x151c013857080f3 0x1e402e884b004f 0x210c0b4806918c6 0x21143d78839107a))) (q (q (w 0x17601e80290fa2 0x1ee07f85eb01e1 0x1c5a040c4c30046 0x238c06681bb1c9a) (w 0x1efc04081f50316 0x543da87c10f72 0xf4014817100ba 0xa400a806880bb)) (q (w 0x1740b04081807a 0x7ec0ff87b6810f 0x27c04387c7061e 0xa43d787ad00ba) (w 0x1ee401e87b50f7e 0x132043c0810f82 0x5a46318079090a 0x211441c883d1086)))))))) (q (q (q (q (q (w 0x17401e8029002a 0x61c3e2404d810e 0x104413a829b0f8e 0x1ed43e087b90f7e) (w 0x1343d687bb0f5e 0xf4014805d010e 0xe540318762809b 0x17d4036845f00c2)) (q (w 0xf406981590352 0x17ac07f405d809a 0x130c03d805c80c7 0x1ee06985f480bb) (w 0x17403d80b71b55 0x32442fa405d809a 0x145411781bb00da 0x94c0c588e31d1a))) (q (q (w 0xa43b185d90c82 0x21e026803d00ba 0x190c249843f0165 0x1a4c2f883930296) (w 0x38945984089934a 0x22441d83c30d82 0x5a441c8843028e 0x2262368029007a)) (q (w 0x212c42183590e8d 0x206c41c85d70112 0x13401e805d0052 0x14c4eb4089810e) (w 0xe4c3218493087e 0x17fc271408d8be2 0x52c03681dd0dc6 0x94c02685d705ea)))) (q (q (q (w 0x24e02e803d0112 0x27601e86db1041 0x3394654849f0f39 0x145407b809d0822) (w 0x238c4d7893f0296 0x185c34b869f00da 0xf3c15882b9120e 0x145c4b186250516)) (q (w 0xac0dd83950a1e 0x2ae2eb85f513ae 0x392c04e86cf17f9 0x27601e80291042) (w 0x2b65cd82b90e2d 0x52c03681dd03c9 0x2ac0b2809d015a 0x2f22055c253007a))) (q (q (w 0x5ac53b40ad83ba 0x2c6129802913ce 0x1b417d80ad0b69 0x6ec07b83950296) (w 0x275c01585ff046e 0x2ac05881650bea 0x22412985d70126 0xf402e8029010e)) (q (w 0x1b040ee4087809a 0x21c5b7408980da 0x1b0408688c28127 0xbd40a5806d011a) (w 0x20b4014884510ca 0x2c651e88448157 0x21f42ff84790159 0xac1ca80b10167))))) (q (q (q (q (w 0x6ec2eb846d0156 0xa4422805d0bea 0x21c01e804d00c2 0x6424840878126) (w 0x28340dd8c150352 0x234450830f135a 0x2094386814b00da 0x66014883d10ae)) (q (w 0x17fc3a880770159 0x23644d825310ea 0x19341868c0f17f9 0xe5404640938f32) (w 0x6404981650056 0x176444f85d708da 0x94c026803d104a 0x21c44d8029107a))) (q (q (w 0x2144eb401980ba 0x6405181590116 0x2140cf405d809a 0x2160ac83210116) (w 0x10f430785e505e9 0x1a040c28746810f 0x20e44218cf10dc6 0x23601e80291036)) (q (w 0xf444085ff0535 0x108a049c05d011a 0x8428a81c303aa 0x3a340c5867311c6) (w 0x24c208829b0bb6 0x17400c808d04a6 0x1b0471289528043 0x210c043883b011b)))) (q (q (q (w 0xa440d883902d2 0x20140e54093807a 0x220c2cd853d042a 0x21dc43d809d04ea) (w 0x2ae129803d1042 0xcc404d8b2d031d 0x77436186e30e2a 0x10440bc823700ee)) (q (w 0x94c04380050156 0x13401480210126 0x8600c803d00ba 0xf441c808d1035) (w 0x11e44a9408d8052 0x223445b85ff0d82 0x21f44168029010e 0x134010805d007a))) (q (w 0x28c04240218032 0x22640fa8150810b 0x149c1574093810e 0x1a5c15c81bb0d16) (w 0x94c56e81a5049e 0x24c02e409b83ea 0x13400c8021104a 0x19807a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,282282671080314553641247957006),(1,4427691501835755520039),(2,121510666289266),(5,33),(8,98967590600843),(10,67707446821770989517668383),(12,131956429242400),(13,136352328269855),(14,9335178533706638016542),(15,927843788423847982),(17,136355549823022),(19,2535581007247681997787375056715807),(20,193),(21,119860056178803),(24,12550660142),(25,9187370363149542867079),(26,131953945624688),(27,138551015473266),(28,864793943463813184),(29,29319845682389375690997777),(30,1695930),(31,14698537099),(32,106394327545140724812750880),(33,126039814835736222025089102),(34,6775072593525326940401270450937870),(35,136901748424839),(37,136903090495635),(42,1117025213773111472),(43,23021427558808362542031196662892792464146105229344),(45,9335174030109225533554),(47,1117005965338992655),(48,131952066846832),(49,136904365776942),(50,139103321940141),(51,61151262878664294326500301203023470606),(52,524334),(53,42041906585665560628980386412434358350),(55,29319808766378283138105373),(56,614086269643503690614664577138),(57,2398346977998564229146),(60,539798076127001435043195510798),(61,102264380219438),(62,5050916737043502087136283147419680),(63,8296213653474466247241273599811609),(64,1008908574199644191),(66,106663299137582),(67,14698143858),(68,130875075275208736645701664),(69,87420772081710),(70,72542411847608363712512047),(71,1116995521522630702),(72,18777373921606548176402759913245499406),(74,9335178524913632362650),(75,927820147581829167),(76,1008911880251703329),(77,2312474501606332945941442903425056),(78,539798077934773347618306514976),(79,1957934),(80,1139540462862303419),(81,9865936942),(82,123709890977986),(83,37783211994006760236449824),(86,198094285153435163596610076686),(87,106664977121418),(89,4868332964277812848224119818674208),(90,1085491218274836637),(92,11342766126),(94,124806583345266),(95,475416127398818515905950474287),(96,1072086299564922611997035716622),(97,11208286254),(99,1071953479747289134),(100,94569476735023),(101,12349341855),(103,864788446778294319),(104,6125535305539773151177804836323362),(105,1368110),(107,119856566427763),(108,94019452526638),(110,131954281685039),(111,864792845160382511),(114,71938761044959084793806895),(115,1126015917869916207),(116,8892141388778313203742),(117,1071953479478632494),(119,9298086840439994327101),(120,1507374),(121,123158188490785),(122,131956495769712),(124,2292177231887023076820097089806350),(125,72846082648512558559133810),(127,15571107886),(128,102815746990194),(129,87971601629231),(130,986391134141218973),(132,9224214307851964858415),(136,15167709230),(137,1139531114798710923),(138,16846184635),(140,623989487689438337708596133935),(141,136355549667443),(142,109412398870107956041179215),(143,1139513520397901871),(144,9224218816401005445167),(145,309517351501898090115840081937),(147,15100739608),(148,5111707024241493631745852722085920),(149,9335169517714377228403),(150,986401580642361391),(151,124259512475842),(154,846779545826508847),(155,5030498131671397625820619418755098),(156,91280983768385202422005774),(157,720663362090917934),(159,87421510279214),(160,1932106369059119136),(163,102258876735531),(167,12550561838),(169,87421711638574),(170,119856365101171),(171,8781483443983997845550),(173,1008919578712195130),(175,8781487939886305624110),(177,9335151509363249275026),(178,927828944950026287),(179,87971601637422),(180,8855365002463449587776),(181,1135012671697158205),(182,1482798),(183,1117016415532433454),(186,61147023404446352143169496717835239458),(190,55918980662457585532928014),(192,309521583996838996413585424416),(193,29319845682389374684241934),(196,9187564039925631541405),(198,626465971271593633750669525106),(202,8855364983771751915550),(203,264943047090355745753244368913),(205,873790146729820294),(206,66498742295524109997809816),(207,873796743799586950),(208,124804368777350),(211,136903090782223),(213,9150422813657874776121),(219,16711778498),(220,1139513521337483403),(222,161630893957126),(224,19647110820264355939172366),(235,102815948431406),(238,15975173128199684227086),(239,123707608785053),(242,1945617167941230624),(245,1022419930287661190),(246,76171514199743421360849076),(252,15973072942),(254,1328580582980009990),(256,71333560175304735051579531),(257,86871619674145),(261,123158188458017),(264,12550463602),(269,9261130278809323151424),(285,11806461178467112427545),(294,1135044011469701291),(295,19647258394225192691089440),(302,7158183480144126066802),(305,136905304703000),(315,12550717587),(319,7708211984171665776226566818062434),(320,1441214007528095776),(322,12550824050),(326,8855301948774091194429),(330,9335174030106943537182),(331,1135039062525976672),(333,36574175444396339576037408),(340,1022662088029581465168818470943),(354,1450153),(357,13614206068893428342816),(364,124259512238194),(366,136905372598445),(375,16711803015),(392,136350045986846),(398,113260302065807),(399,119860660158579),(400,1458222),(401,1135026961186938955),(411,65892213116157069997072400),(415,16845856882),(418,16980492402),(430,123323420671525002857275424),(432,1085487370924056752),(433,1072086299564918101250582765585),(440,12550291534),(448,1085491218274820249),(453,13691797657),(457,1139532216458084546),(478,2039977),(496,76171551124775457265172594),(498,1139513521337524363),(529,34155991687204313848209440),(542,14698569842),(546,15101165762),(548,13577312604387052888081),(551,1126034062429274226),(552,1103501769634365555),(553,1585335794821455904),(570,9335178538109181067445),(572,1080977167783157775),(578,16846119026),(609,1859699),(613,1139532215182966941),(616,9335133469124001595504),(626,123705729720462),(638,102815008645234),(643,124808731189362),(656,279807093454649707523289243680),(660,1621361843598065703),(668,12322780866295170981919),(669,1139534414742806685),(671,138005152817266),(679,134705409843314),(686,873799493518352522),(687,2048046),(700,16108036281),(712,102813934870642),(718,4462655056206179551408873255616652),(736,111225787599529898595065903),(737,12550717554),(740,9298140884736309698590),(742,1126024165952209010),(743,136905372745894),(744,123708951330963),(745,8855365002462174257199),(746,1126020867820241035),(747,12483354739),(751,9298167939323516395550),(754,1720455),(762,102265722650739),(763,76171551124775457600716914),(767,131956429406289),(770,12550619250),(772,8855364983772758269967),(777,12550865010),(778,136905372737709),(779,34154552733070276633559054),(781,8043618171438351753274),(788,1080950780377014302),(790,124805778129034),(796,136905372377202),(800,136352327688256),(804,16980517051),(805,120408469987442),(810,9224214303454858027147),(811,3383583),(815,3547423),(816,13577312604388730609711),(818,134155586723954),(821,15973703867),(830,3481903),(832,3547439),(833,911200040096040562996972101680),(837,3383611),(848,3547457),(857,102816686588018),(859,9150296712868308394014),(864,131954280636463),(868,4421956506829909576182367955173390),(870,102816351092904),(875,123705729720467),(879,9224214303454858027162),(884,711649014735487006),(885,13577312604387119996975),(891,9297861651115192885309),(903,1135009369000632363),(907,34155733428283682287116320),(909,16175087785),(912,15973703794),(914,16174768242),(915,100949475383917387656323089),(920,16712081615),(921,136905372483760),(922,16712081584),(925,626472622134502461034737270899),(928,1121528810447405224),(937,16980516978),(944,12147957874),(945,136353267212366),(947,127556637737075),(950,102815746965618),(951,9150566931048664883227),(955,9298280537012527595635),(965,1130540411842740422),(969,98967590625448),(976,102815008604224),(993,16175030386),(1001,864771402066083904),(1003,1126034057664290930),(1005,927821796849270862),(1007,264946674421302480245042307089),(1014,98967590600871),(1016,34156139261156903793066016),(1017,626473226634413850035565854877),(1026,16712106153),(1137,3383599),(1146,113810125045895),(1147,1458233),(1148,4169432588349073522705),(1154,11409670190),(1155,11806425149669892284448),(1166,15571108047),(1168,1135043461982617785),(1171,1364608281359892494),(1176,16980492507),(1177,19647258394216945615552526),(1181,123705729695897),(1183,3514721),(1186,91270203826323),(1193,264946674421302480245042307086),(1201,16712007861),(1219,3514655),(1222,16980492475),(1230,106662426919046),(1234,195),(1238,19647258394225192422604814),(1239,3383631),(1256,16980517083),(1259,9799024774),(1266,3481969),(1267,1135030266030686301),(1270,11806208971939372072977),(1273,87421711761561),(1286,19647258394225192691040270),(1301,3416427),(1302,2048241),(1306,34458075586179676921987090),(1329,1359923),(1330,1116998273120706712),(1369,123159598211278),(1382,113810125045899),(1389,2048207),(1392,111225344855148633803726895),(1419,123617277192009961460531234),(1432,24181431311148993462222862),(1463,136355548913776),(1467,873801144060690566),(1478,37783396411922745173442592),(1481,138001998373010),(1483,1135043461982617789),(1510,11806479192865622065184),(1520,309514329630133965006056054801),(1533,1657454962584191024),(1535,9298023808193931870364),(1536,16711565465),(1544,11806208973588706598929),(1548,15168299174),(1562,96718677547955175890878481),(1563,1139531115805270173),(1574,113260301246479),(1585,7600923336362504347663),(1588,37783211921949165929889821),(1592,810742502202261534),(1594,864790096045736000),(1598,102815008710798),(1601,8265123242997524987979),(1621,12322906976431257542670),(1631,109412078534791),(1656,1585329197751590944),(1661,1135020364117319761),(1672,101165808476307),(1700,842272647530389658),(1712,12550865043),(1734,873799492578656390),(1742,16175194158),(1746,1008905284121591904),(1749,136354475171936),(1774,7708172341677700124820318760296474),(1802,136905372442797),(1808,9335061411529963667552),(1809,23878683284360327426474001),(1810,927847080649941007),(1812,279807093454708262015361998880),(1815,1135026959375114256),(1816,1008927826593300680),(1835,8080601748622762098766),(1843,1080962878159519856),(1845,1135026959979126877),(1849,104576031436796394391986205),(1856,32342344752912628957028366),(1862,1116994970222714923),(1871,1080966172666880043),(1890,9298086840441269624910),(1900,1135039061318017102),(1903,864741161536413760),(1908,16040738983),(1926,136355549823183),(1928,16643940368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575318 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1d1c421807500f1 0xf401487af1072 0x4ec0b3899c8043 0x275a026c17b0dae) (w 0x2fc41d405d827e 0x77436183f480eb 0x20843a2841500ee 0x6203cc253007a)) (q (w 0x1cfa049c02902de 0x1efc3db8c4d01f2 0x1ed42ec807104a6 0x1f143e087ad0f5e) (w 0xa400d8019007a 0x23442140718126 0x1d1c20a80871076 0xf401488390c82))) (q (q (w 0x19a046c09300e2 0x26bc4f28f1100be 0x2f3434b869d11c6 0xf43b182531192) (w 0x1e8a033c5d91062 0xc341df8891186e 0x10547118b3112a6 0x3a3445d8f1100be)) (q (w 0x17643b1883100ce 0x1e2033c253007a 0x21c411882b0786 0x147203cc03d1042) (w 0x15e42f281630a9e 0x32c017802d07d2 0x1394222853b0206 0x21c002816502f6)))) (q (q (q (w 0x6ec53182e88157 0x1dc34b89ad0d16 0x222c1868c1101c6 0x93a058c79d0eaa) (w 0x7d4129809b0326 0x1e5c20a87de8137 0x2c404d830d0e7a 0x147204dc253013a)) (q (w 0x17942bc82b70a0e 0x40c065802f005a 0x21c04d817b09ca 0x23403380790032) (w 0x230a033c0710126 0x2834146830f0156 0x2dbc36084791d3e 0x1c40338845105a))) (q (q (w 0x6401e80290126 0x210a00cc01908d2 0x1ebc631883b0002 0x601e80291036) (w 0x363200cc9a50031 0x5140a48d11009e 0xb542ae406785aa 0x3cc10589f301ee)) (q (w 0x62038c14d0052 0x2f408840198016 0x3a418e80eb033e 0x5b40fc8321003e) (w 0x34c00c8561007a 0x1fca00fc0290036 0x12141c587c7070e 0x388c3db8307061e))))) (q (q (q (q (w 0x1efc23281f512a6 0xe043dc84130bb2 0x1ed43d687c50032 0x7c128803d189a) (w 0xa400d873f0f5e 0x1a5c471813880f3 0x313403c86b713da 0x6c3d7873f003e)) (q (w 0x1cfa03cc03d0052 0x1efc0fa808d9c46 0x1e14186803d0f6a 0xa400d87ad0f5e) (w 0x6e0058079003e 0x6429584c301fd 0x104c4e88020803f 0x20f441c80190e8e))) (q (q (w 0xd72010c029007a 0x261c49f813d00fe 0x173c0dd82330cfe 0x11c43b584c3028e) (w 0x20f463180211096 0xa43e8883f1072 0x6c00f815b0032 0xa400a4021807a)) (q (w 0x860108015807a 0x20400a87c30001 0x6c23480190042 0x9442f886c88003) (w 0x1cfc6268405003a 0x1eb400c829505ba 0xf43da80290f5e 0x173c0dd807c802b)))) (q (q (q (w 0xc3c3df84c303ea 0x6400f80150f8e 0xa43d787ad0036 0x93406340158002) (w 0x158406980e9068a 0xc3c046401d8c72 0x740fa87530f8e 0x1ebc3da80150f7e)) (q (w 0xf401480010f5a 0x6005801b0032 0x5b44a280d505c1 0x130c38d807b01e2) (w 0x64000802901a6 0x6e0148640802b 0x388a00ec2510ea9 0x1d6c18780219d1a))) (q (q (w 0x176441888811192 0x1584498801b007a 0x4da03cc0150032 0x1dbc3d1830d093e) (w 0x17643b188311122 0x104c056407b807a 0x2b203ec07704a2 0x104c0b2802b072a)) (q (w 0x3c4403d805f04a2 0xf400d85d90ec6 0x36ac0008079002a 0x1e8c1868020802b) (w 0x405a80188043 0x1ca03dc01500bf 0x1343b787a3061a 0xa42ec88311092)))))) (q (q (q (q (q (w 0x56000801500f2 0x1d1403b825103b9 0x82026c03d1042 0x2124440875b00f6) (w 0xa400a85d91062 0x19a00ac00b007a 0x7c00a402182ee 0x2acc718859c803f)) (q (w 0x1243a082dd1c2a 0x11b40e2814b12c6 0x275c2fa80f70a56 0x8401e81650032) (w 0x400a80190312 0x25a010c5d7003e 0x6440814067801e 0x175c23884690052))) (q (q (w 0x7c01080150002 0x22c061815e802b 0x36740a9899d00ba 0x3ea00fc0010032) (w 0x9443ef402182f6 0x400a808680bb 0x54051801e80e7 0x127476f8182803f)) (q (w 0x20ec42587471c4a 0xf40148839107a 0x642b08015068a 0x13203cc01f00e6) (w 0x4a2026c6a1186a 0x20844408883061e 0x127401d407b807a 0x20ac41987450786)))) (q (q (q (w 0x33ec02e407f9046 0x17644988bd0eba 0x20673581971c5d 0x2e344488be10eb5) (w 0x1fc02e830f0102 0x226202ec03d00f6 0x21d445087510246 0x7c03c805d104a)) (q (w 0x158400a8345007a 0x21202ec0730032 0x20e203cc001002a 0xf4014881b00ea) (w 0x2e344194075802a 0x1c3c037407f9062 0x1be3d288930646 0x2e34448876f026d))) (q (q (w 0x46403d807f00de 0x5ac4f3807900ea 0xa41a2807300ba 0x642b08015007a) (w 0x1a4010807480bb 0x5402e8721007a 0x8600080190ac2 0x28d202fc05f00b9)) (q (w 0x120407083d9081e 0x1cdc6ee84451956 0x388c2df86c30daa 0x31a41e18077009a) (w 0x20cc30d87450356 0x2084411878d1056 0x5ac01088271062 0x1e4014834500be))))) (q (q (q (q (w 0x1c8401e80fb02fe 0x400c8561002a 0x1a6411d404d80ba 0xf444087950086) (w 0x7600e80b08087 0x7d471183370eb9 0x49c0268043003a 0x1c8401e80fb02fe)) (q (w 0x17c0b5802100ba 0x642b08015068a 0x2c03c80290002 0x1d1c10d803a803b) (w 0x1cc41d83c3145a 0x20e441e884300d2 0x6400a803d0052 0x8600e800100e2))) (q (q (w 0x7400a803d00b5 0x734019403b8032 0x3dc4eb80af074e 0x3140ce81330286) (w 0x33c11082dd1566 0x1439a8471058a 0x18e401d802903da 0x59400c801d002a)) (q (w 0x1cc000803d003e 0x20cc0378882800b 0xec03c811900ae 0x1c40108073000a) (w 0x74000803d0052 0x14fc38d40018032 0x28b430a8741100a 0x5400e80010c72)))) (q (q (q (w 0xd4000c9a50032 0x561938000800b 0x200cc3250001 0x42c000401d821e) (w 0x860838000803f 0x2019c0fd0001 0xc0c000403585fe 0xf62f980008077)) (q (w 0x2021c32d0001 0x17e4000404d85fa 0x16e19f800080af 0x202ec2850001) (w 0xa0c000405f83ae 0x1c6195800080df 0x2039c3290001 0x263400040758b86))) (q (q (w 0x1e6073800080ef 0x203dc7250001 0x31f4000407f9726 0x21613b80008103) (w 0x2043c6cd0001 0x1b7c000408b9a92 0x24e3328000811b 0x204dc6b30001)) (q (w 0x395c000409d8e76 0x2ae71080008147 0x2058c1b90001 0x84400040b59ac2) (w 0x2ee0f58000816f 0x205ec25d0001 0x192400040bf8212 0x3163b680008187))))))) (q (q (q (q (q (q (w 0x2065c66b0001 0x47c00040cd820a 0x3861f28000819f 0x2050c0a10001) (w 0x4b400040e38242 0x3a632a800081cf 0x2075c3710001 0x80400040ed8c0a)) (q (w 0x3ce2c8800081e3 0x2032c0650001 0x13f400040f7826a 0x3ee3d0800081f3) (w 0x207ec14f0001 0x23c00040ff84fe 0xc60188000811f 0x2082c1df0001))) (q (q (w 0x2ddc00040398072 0x42608a8000820f 0x2023c0470001 0x134400041018202) (w 0xde01b80008217 0x2086c6130001 0x2e415a40018226 0xb2415a40b985a6)) (q (w 0x2e402f80d90f26 0xd45cb844e81b3 0x1fb201ac5cd00b6 0x157a00cc0730032) (w 0x1d2011c0230212 0x21c15b410f81a6 0x34c02f84c30e36 0x176404740238046)))) (q (q (q (w 0x8e0878023120a 0x36406284c300c5 0x34c15a82c902ae 0x1ba202fc09f0046) (w 0x80c03681c102aa 0x1a408080cd0066 0x91416a82b90172 0x13c06d80d9018e)) (q (w 0xb2404f815700be 0xce0698023056a 0xcc07e80cb022d 0xb240ab805f009e) (w 0x27c0698023056a 0x15c24940238062 0x238c4d780448063 0x241c21186970a46))) (q (q (w 0x2a40fe403384a6 0x94c18d87f0808b 0x2140be80b4809f 0x18e2bc876680bf) (w 0x1f4c0e683a7056a 0x4f406d80cf0162 0x1a601481e50cbe 0x20f403483bd0c81)) (q (w 0x1a6014883918c6 0x23e0db85590141 0x11d46d2809f8726 0xaa054c03d0156) (w 0x2a46418539072a 0x1b0c3718cf11132 0x94c02f846d077a 0x20c0ee80230106))))) (q (q (q (q (w 0x1aa054c02304a6 0x1f6c0db804700e2 0x11e01e80010726 0x127c03580430f29) (w 0x21cc0db84df092e 0x30402f86e3008e 0x11b41de8253007a 0x212021c8770046)) (q (w 0x10a023c0791dd2 0x1a40548875189a 0x24444f40438046 0x94c04185d9115e) (w 0x1a4021806b8ec6 0x27c73340438046 0x1a601e810b08ea 0x39cc3cf84cb011d))) (q (q (w 0x223445b887d0daa 0x28410e803a80e3 0x1e7c09e84cb01b6 0x22340388e810cbe) (w 0x22dc43e846d00d2 0xf408584751cce 0x226c0118609077a 0x10e0218b6f0086)) (q (w 0x1f4442180271079 0x19fa013c0291096 0xad40dd82310282 0x20c20880330572) (w 0x5d430b403384a6 0x29a034c253135a 0x16ec37a82b9162e 0xc29481d5056a)))) (q (q (q (w 0x103420380690376 0x30438a86eb0cc2 0x225414b88991142 0x9c12980330fc2) (w 0x1d9a013c0830bba 0x3a2019c1cd074e 0x125c762803100b2 0x28c07f858d0c02)) (q (w 0x220c02b80e70fb6 0x148c019804110f6 0x1bfc38a87370d06 0x21d476c83bd0dc6) (w 0xc644180290ba6 0x7bc49f80cd0081 0xc640ba80d10e26 0xa04483831501de))) (q (q (w 0x177401886a10d02 0x220c3ec8877077a 0x8c01485d31072 0x8c013887b10ea) (w 0x1ac32040278086 0x9e01180270052 0xc644d88a706b9 0xce01180290d81)) (q (w 0xd4458b82bf04c5 0xc41548697069e 0x8c01980c10dc6 0x230c43e87ef114e) (w 0x18245b78029108a 0x9e0118043004e 0x38c00a87ed056d 0xc601e8065010e)))))) (q (q (q (q (q (w 0x180a019c469004d 0xc37a85bb162e 0x1034203852903aa 0x151c2e080690cc2) (w 0x106019801a8007 0x195c0de80450279 0x24cc34b81f7004a 0xc1c1a78a0d135a)) (q (w 0xc40d781cf013a 0x1fdc45d808300ca 0x2322012c2530bb2 0x1fdc45780250006) (w 0x176438a87371176 0x1d8c129808303ba 0xcc01380230082 0x117a001c02701ea))) (q (q (w 0x66c2f6800108a2 0xad40e6850d0a2e 0x79435089070572 0x8c01e8077008e) (w 0xef43e080290f5e 0x241c0f780d08003 0x1e143508681019a 0x1c542ef83150632)) (q (w 0x17047148521009e 0xef400087c70a8e 0x1ee40ca829b0f8a 0x1efc3da87bb0f4e) (w 0x1f0401487af04a6 0xc4423480230006 0x36c49340018006 0x85c626804d0462)))) (q (q (q (w 0x38541568733048a 0x6ec4b187410eee 0x30c29585cf077a 0xe01180010986) (w 0xe5403f401b8036 0x944361805f0a72 0x22441e1875b06c6 0x17643fb88af1176)) (q (w 0x20c51680cb0036 0x42b080030046 0x2b2001c0030ec6 0x1ccc2028245189a) (w 0xe544b18c7105ba 0x14ac1de81090f16 0x1ed401487af145a 0xc4400080230006))) (q (q (w 0x23e43a340018006 0x247441e88450a46 0xa401184690e62 0x4bc02f831e8007) (w 0xa401186c10046 0x132001c4c30006 0x69c001401b855a 0xe00087310002)) (q (w 0x15c01f8107017d 0x46c00040258046 0x114c46440278006 0x3c42018c89f1122) (w 0x30c01886e306c6 0x22bc3fb80290c82 0x109407240318bb2 0xe840978c190062))))) (q (q (q (q (w 0x158c00180230986 0xc42001c001004e 0x9c00180010e62 0x35c4eb40018016) (w 0x3c45fd80b28007 0x4403f8073072a 0x11c40c8808b011a 0x37436085ff0e2a)) (q (w 0x275c02880490112 0xef40a580fb0206 0xae430b80fa8023 0x52c15881bb00da) (w 0x440378061010a 0x52c01780628023 0x1c00481cd015e 0x4600080230022))) (q (q (w 0x7c00e80210005 0x4600080110007 0xbbc566804b13ad 0xc60088001004f) (w 0xc400f802113ad 0x2c000801105de 0x3c04b80808023 0xce07d80008063)) (q (w 0x1d8c3718cf1113d 0xfe0a580890bb2 0xcc00880010046 0x4408d801116de) (w 0xe447a803e8067 0x8c0198b6f0296 0x35a008c0110002 0x844ce801d0042)))) (q (q (q (w 0x2c0008011003e 0x7602b8a2c8023 0xce0048cbf0055 0x74008403980ae) (w 0x6400d8776803b 0x14ac028819112c6 0x275c1de84710b9e 0x8c03381450296)) (q (w 0x66000814b0022 0x36ac3b1807d1e21 0xc407d802b072a 0x130c00080230032) (w 0xcc008801d0186 0xea00cc001003a 0x91402f401b8192 0x1b401380fb00aa))) (q (q (w 0xadc0cd80230296 0x440008acd020e 0x400c88f50032 0xa400580010006) (w 0x6604b814a8023 0x6200ec03d0129 0x1c9c448400f801e 0x3c443b18b6f1176)) (q (w 0xef404486c30bb2 0x3ec070801d0186 0x52c00789d700a6 0x23042a38448801f) (w 0x22ec46488810eb6 0x6604487150bb2 0xadc15a8a65010d 0xc6c4d681bb0e36)))))))) (q (q (q (q (q (w 0x3c4446487a304a2 0x3c23480190bb2 0x52c07d810500da 0x8c00080110986) (w 0x299406f8360801f 0x174405a841d1e1a 0x8c0138acd13ae 0x9400080110986)) (q (w 0x2ffc00d400f801e 0xad415b812b14ca 0x2400380390056 0x52c016802f020a) (w 0x4011800f08d2 0x44000893b0022 0x400180290016 0xe38b87b88003))) (q (q (w 0x409e80db01d9 0x407580230106 0x141658ae0800f 0x2600080230c52) (w 0x5a2007c7530009 0x195c36c84e30186 0x264008c83d000e 0xae40dd809a8033)) (q (w 0x8c12989070462 0x4007401b8002 0x1a5c00c801b001f 0x20c32d86570cfa) (w 0x40758023000e 0x30c3e040198132 0x17401188f70006 0x1ebc04c800101d6)))) (q (q (q (w 0x28b40b440038032 0x402d883d09c6 0x26400386570db2 0x76000807a8033) (w 0x1a5c00d807b0009 0x1c32d867d0cae 0x407580230106 0x43200cc0190132)) (q (w 0x407580090572 0x401b87b900f6 0x26400180190f5e 0x260e280748007) (w 0x19407b801518ea 0x68200cc0010046 0x10f416c80e70baa 0x402d8023014a))) (q (q (w 0x13bc0f78034804b 0x16c2a3811d0a82 0x28b442240278786 0x2dc012883b004e) (w 0x210c00c803708d2 0x4075805d00b6 0x1c32c8a2b0006 0x6a00cc7af0016)) (q (w 0x196c32b867d0d2e 0x3ac01180070106 0x24638401b8002 0x6c03280f7002a) (w 0x2c000801d000a 0x2f43c240098046 0x56183831b016e 0x151c23487c50302))))) (q (q (q (q (w 0x6c3df8009006e 0x74002801904a6 0xc00080230016 0x18b40f1818c8007) (w 0x2fc03a82b10042 0xc02d802301f2 0x17da002c00100ba 0x8431680930bd2)) (q (w 0x3e405f80750562 0x402e805b0046 0x2b6a001c003000a 0xa4000800300b6) (w 0x402e8c010007 0x3ac1f88010800b 0x6c00740098002 0x192c03a40098012))) (q (q (w 0x20ea007c00100ba 0x275a008c83d08a6 0x2ec3eb834d0dee 0x119415c8921039a) (w 0xac41f0807501da 0x174001805b0ec2 0x3c00280110002 0x1a5c36c8009006e)) (q (w 0x1e00080070cae 0x30c3e081950535 0x407583f10f8a 0x545c640098046) (w 0x3c00480370b92 0x1ebc3dc80050f8a 0x160058001000e 0x16002846b0005)))) (q (q (w 0x267407980d50291 0x3b4158801f0042 0xc000800500ba 0xe00680018052) (w 0x2002c0130001 0xc4eb4001802e 0x50002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h55 h59 h61 h72 h75 h91 h95 h107 h108 h111 h115 h117 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575318 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4019,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1057,(R Z2009 u111 111),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z319,Z4112,Z319,Z319⟩,Z1268,(R (R Z2297 u47 47) u61 61),Z3543⟩,⟨Z652,(R Z1496 u95 95),(R u98 (R u82 Z2583 82) 98),Z3810⟩,⟨Z813,(R u98 Z1730 98),(R Z2906 u128 128),Z3938⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4053,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1114 82),Z2042,(R Z3229 u128 128)⟩,⟨⟨Z379,Z4140,Z379,Z379⟩,(R u82 Z1322 82),Z2335,Z3619⟩,⟨Z680,Z1529,(R (R u115 Z2646 115) u123 123),Z3856⟩,⟨(R u82 (R u65 Z866 65) 82),(R u115 (R u107 Z1789 107) 115),Z2947,Z3958⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4072,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1180 u95 95),(R u107 Z2106 107),Z3372⟩,⟨⟨Z472,Z4163,Z472,Z472⟩,Z1412,Z2367,Z3686⟩,⟨(R (R Z750 u31 31) u47 47),Z1551,(R (R Z2724 u55 55) u61 61),(R Z3899 u72 72)⟩,⟨(R u115 Z950 115),Z1854,Z2978,Z3977⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4094 u117 117),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1213,(R u108 (R u107 Z2250 107) 108),Z3488⟩,⟨Z625,Z1446,(R (R Z2459 u47 47) u64 64),Z3763⟩,⟨Z787,(R Z1658 u128 128),(R u127 (R u115 Z2837 115) 127),Z3919⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),(R u59 Z3075 59),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z2015,Z3208⟩,⟨⟨Z342,Z4126,Z342,Z342⟩,Z1280,Z2307,Z3561⟩,⟨Z657,Z1501,(R u115 Z2623 115),Z3823⟩,⟨Z822,(R u98 Z1736 98),(R Z2911 u128 128),Z3942⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1126,Z2054,Z3318⟩,⟨⟨(R u1 Z417 1),Z4146,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1329 82),Z2341,Z3635⟩,⟨Z701,Z1534,(R Z2671 u51 51),Z3866⟩,⟨(R u82 Z902 82),Z1799,Z2957,Z3962⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4077,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1185,(R u34 Z2125 34),Z3397⟩,⟨⟨Z517,Z4167,Z517,Z517⟩,(R u91 Z1424 91),Z2371,Z3704⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1623,Z2762,(R Z3904 u72 72)⟩,⟨(R u115 (R u91 Z961 91) 115),Z1874,Z2997,Z3981⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4098,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,Z1226,(R u108 (R u107 Z2255 107) 108),Z3495⟩,⟨Z632,(R (R Z1470 u31 31) u61 61),(R u108 Z2474 108),Z3769⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),(R u127 (R u115 Z2850 115) 127),Z3924⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),(R u108 Z3113 108),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4029 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1087 18),Z2019,Z3220⟩,⟨⟨Z346,Z4131,Z346,Z346⟩,(R u18 Z1297 18),(R Z2325 u111 111),Z3595⟩,⟨Z663,Z1509,(R u115 Z2632 115),Z3830⟩,⟨(R Z829 u72 72),(R u98 Z1742 98),Z2922,Z3947⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1154 u31 31) u55 55),Z2070,Z3325⟩,⟨⟨(R u1 Z424 1),Z4150,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z2357,Z3644⟩,⟨Z721,Z1539,(R u115 Z2681 115),Z3875⟩,⟨(R u82 Z909 82),(R u34 Z1815 34),(R Z2961 u123 123),Z3967⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4083,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1190,(R u98 Z2151 98),Z3445⟩,⟨(R Z590 u44 44),(R u91 Z1428 91),Z2377,Z3738⟩,⟨Z779,(R (R Z1631 u31 31) u64 64),Z2778,(R Z3909 u72 72)⟩,⟨(R u18 Z971 18),Z1887,Z3013,Z3987⟩⟩,⟨⟨⟨Z307,Z4102,Z307,Z307⟩,(R Z1233 u72 72),(R u108 (R u107 Z2259 107) 108),Z3505⟩,⟨Z638,Z1479,(R Z2512 u51 51),Z3793⟩,⟨Z795,(R u98 (R u65 Z1694 65) 98),(R (R Z2880 u55 55) u64 64),Z3928⟩,⟨Z1025,Z1958,(R u127 Z3153 127),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4033,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1107 82),Z2028,(R Z3224 u128 128)⟩,⟨⟨(R Z350 u72 72),(R Z4136 u117 117),(R Z350 u72 72),(R Z350 u72 72)⟩,(R u18 Z1306 18),Z2330,Z3615⟩,⟨Z669,Z1515,(R (R u115 Z2641 115) u123 123),Z3848⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1770 u43 43) u51 51),Z2932,Z3952⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4067,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1167,(R u107 Z2094 107),Z3335⟩,⟨⟨(R u65 Z449 65),(R Z4159 u117 117),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1394,Z2362,Z3665⟩,⟨Z735,Z1545,Z2710,Z3881⟩,⟨(R u82 (R Z916 u66 66) 82),(R u108 (R u98 Z1836 98) 108),Z2966,Z3972⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4088,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1200,(R u98 Z2160 98),Z3462⟩,⟨(R Z612 u75 75),Z1433,Z2381,Z3758⟩,⟨Z783,(R (R Z1654 u95 95) u128 128),Z2799,(R Z3915 u72 72)⟩,⟨(R u18 Z983 18),Z1905,(R u63 (R u59 Z3019 59) 63),Z3993⟩⟩,⟨⟨⟨Z314,Z4107,Z314,Z314⟩,(R Z1259 u27 27),(R u108 Z2267 108),Z3536⟩,⟨Z647,Z1492,(R u34 (R u18 Z2557 18) 34),Z3803⟩,⟨Z806,(R u34 Z1716 34),Z2889,Z3933⟩,⟨Z1043,(R (R Z1984 u47 47) u55 55),(R u127 Z3166 127),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4020,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1063,(R Z2010 u111 111),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z320,Z4113,Z320,Z320⟩,(R u91 Z1273 91),(R (R Z2299 u47 47) u61 61),Z3553⟩,⟨Z653,(R Z1497 u95 95),(R u98 (R u82 Z2586 82) 98),Z3813⟩,⟨Z815,(R u98 Z1731 98),(R Z2907 u128 128),Z3939⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4055,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),Z2043,(R u127 Z3254 127)⟩,⟨⟨Z406,(R Z4143 u117 117),Z406,Z406⟩,(R u82 Z1323 82),Z2336,Z3620⟩,⟨Z694,Z1530,Z2647,Z3857⟩,⟨(R u18 Z887 18),(R u107 Z1790 107),Z2948,Z3959⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4074 u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1181 u95 95),Z2109,Z3373⟩,⟨⟨Z497,Z4164,Z497,Z497⟩,Z1413,Z2368,Z3688⟩,⟨Z752,Z1552,(R (R Z2726 u55 55) u61 61),(R Z3900 u72 72)⟩,⟨(R u91 Z951 91),Z1866,Z2989,Z3978⟩⟩,⟨⟨⟨Z281,Z4095,Z281,Z281⟩,Z1215,(R u108 (R u107 Z2252 107) 108),Z3489⟩,⟨Z628,Z1447,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3764⟩,⟨Z788,Z1659,(R u127 Z2840 127),Z3920⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),(R u59 Z3080 59),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1077 18),Z2016,Z3210⟩,⟨⟨Z343,(R Z4128 u117 117),Z343,Z343⟩,Z1286,Z2309,Z3589⟩,⟨Z658,Z1502,(R u115 Z2624 115),Z3826⟩,⟨(R Z824 u72 72),(R u98 Z1737 98),Z2912,Z3943⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4060 u117 117),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,(R Z2059 u72 72),Z3319⟩,⟨⟨(R u1 Z420 1),Z4147,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1332 82),Z2343,Z3639⟩,⟨Z707,Z1535,(R u115 Z2678 115),Z3868⟩,⟨(R u82 Z903 82),(R u34 Z1800 34),Z2958,Z3963⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4078,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1187,(R u34 Z2126 34),Z3399⟩,⟨Z565,(R u91 Z1425 91),Z2374,Z3706⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R (R Z1628 u31 31) u64 64),Z2767,(R Z3905 u72 72)⟩,⟨(R u115 Z962 115),Z1875,Z2998,Z3982⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4099,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R Z1229 u72 72),(R u108 (R u107 Z2256 107) 108),Z3496⟩,⟨Z633,(R (R Z1471 u31 31) u61 61),(R u108 Z2479 108),Z3771⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),(R u127 Z2852 127),Z3925⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),(R u108 Z3117 108),(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4030,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1094 18),Z2020,Z3221⟩,⟨⟨(R Z347 u72 72),Z4132,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u18 Z1299 18),(R Z2326 u111 111),Z3596⟩,⟨Z664,Z1510,(R u115 Z2633 115),Z3831⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R Z1745 u66 66) 98),(R u59 Z2926 59),Z3948⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4064,(R Z139 u75 75),(R Z139 u75 75)⟩,(R (R Z1155 u31 31) u55 55),(R Z2088 u43 43),Z3327⟩,⟨⟨(R u1 Z426 1),Z4151,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2358,Z3649⟩,⟨Z722,Z1540,(R u115 Z2682 115),Z3877⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R Z2962 u123 123),Z3968⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4084,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1191,(R u108 (R u98 Z2154 98) 108),Z3452⟩,⟨(R u108 Z607 108),(R u91 Z1429 91),Z2378,Z3739⟩,⟨Z780,Z1643,Z2779,(R Z3911 u72 72)⟩,⟨(R u18 Z972 18),Z1893,Z3015,Z3988⟩⟩,⟨⟨⟨Z308,Z4104,Z308,Z308⟩,(R Z1234 u72 72),(R u108 Z2261 108),Z3506⟩,⟨Z639,Z1480,(R Z2539 u117 117),Z3794⟩,⟨Z796,(R u98 (R u65 Z1695 65) 98),(R (R Z2881 u55 55) u64 64),Z3930⟩,⟨Z1037,(R (R Z1979 u47 47) u55 55),(R u127 Z3154 127),Z4011⟩⟩⟩,⟨⟨⟨⟨Z88,Z4050,Z88,Z88⟩,(R u82 Z1108 82),Z2031,(R Z3225 u128 128)⟩,⟨⟨(R Z351 u72 72),Z4137,(R Z351 u72 72),(R Z351 u72 72)⟩,(R u18 Z1308 18),Z2331,Z3616⟩,⟨Z670,Z1516,(R (R u115 Z2642 115) u123 123),Z3849⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z1777 107),Z2943,Z3954⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z4069,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,Z1171,Z2096,Z3337⟩,⟨⟨(R u65 Z450 65),(R Z4160 u117 117),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1406,Z2363,Z3680⟩,⟨(R (R Z747 u31 31) u47 47),Z1546,Z2719,(R Z3895 u72 72)⟩,⟨Z917,(R u98 Z1837 98),Z2971,Z3973⟩⟩,⟨⟨⟨Z244,Z4089,Z244,Z244⟩,Z1202,(R u98 Z2161 98),Z3464⟩,⟨Z618,Z1437,Z2435,Z3759⟩,⟨Z784,(R (R Z1655 u95 95) u128 128),(R Z2800 u117 117),(R Z3916 u72 72)⟩,⟨(R u18 Z984 18),(R u34 Z1922 34),(R u59 (R (R (R Z3042 u27 27) u43 43) u51 51) 59),Z3994⟩⟩,⟨⟨⟨Z315,(R Z4109 u117 117),Z315,Z315⟩,(R u91 Z1262 91),(R u108 Z2268 108),Z3538⟩,⟨Z648,Z1493,(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨Z807,(R u34 Z1719 34),Z2898,(R Z3935 u117 117)⟩,⟨Z1044,Z1991,(R Z3175 u117 117),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4021,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1072 u117 117),Z2011,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z340,Z4124,Z340,Z340⟩,(R u91 Z1274 91),(R (R Z2300 u47 47) u61 61),Z3559⟩,⟨Z654,(R Z1499 u95 95),(R u98 (R u82 Z2587 82) 98),Z3814⟩,⟨Z816,(R u98 Z1732 98),(R Z2909 u128 128),Z3940⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),Z2045,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨⟨(R u1 Z414 1),(R Z4144 u117 117),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1325 82),Z2338,Z3632⟩,⟨Z695,Z1532,Z2664,Z3860⟩,⟨(R u18 Z891 18),(R u115 Z1791 115),Z2955,Z3960⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4075,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,Z2115,Z3375⟩,⟨⟨(R Z509 u66 66),Z4165,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u91 Z1421 91),Z2369,Z3697⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1606,Z2753,(R Z3902 u72 72)⟩,⟨(R u115 (R u91 Z952 91) 115),Z1867,Z2992,Z3979⟩⟩,⟨⟨⟨Z282,Z4096,Z282,Z282⟩,Z1217,(R u108 (R u107 Z2253 107) 108),Z3491⟩,⟨Z630,Z1455,(R (R Z2461 u44 44) u64 64),Z3765⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),(R u127 Z2841 127),Z3921⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),(R (R Z3097 u44 44) u64 64),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1081 18),Z2017,Z3211⟩,⟨⟨Z344,Z4129,Z344,Z344⟩,(R u18 Z1290 18),(R Z2323 u111 111),Z3591⟩,⟨Z659,Z1503,(R u115 Z2627 115),Z3827⟩,⟨(R Z825 u72 72),(R u98 Z1739 98),(R u59 Z2914 59),Z3945⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2063 u72 72),Z3321⟩,⟨⟨(R u1 Z421 1),Z4148,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u91 Z1369 91),Z2345,Z3641⟩,⟨Z713,Z1536,(R u115 Z2679 115),Z3873⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R Z2959 u123 123),Z3965⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4079,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1188,(R u108 (R u98 Z2145 98) 108),Z3432⟩,⟨Z567,(R u91 Z1426 91),Z2375,Z3733⟩,⟨Z777,(R (R Z1629 u31 31) u64 64),Z2768,(R Z3906 u72 72)⟩,⟨(R u115 (R u91 Z963 91) 115),Z1880,Z3003,Z3985⟩⟩,⟨⟨⟨Z300,Z4100,Z300,Z300⟩,(R Z1231 u72 72),(R u108 (R u107 Z2257 107) 108),Z3498⟩,⟨Z634,(R (R Z1473 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3773⟩,⟨Z793,(R u98 (R u65 Z1689 65) 98),Z2859,Z3926⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4031,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1095 18),Z2021,Z3222⟩,⟨⟨(R Z348 u72 72),Z4133,(R Z348 u72 72),(R Z348 u72 72)⟩,(R u18 Z1302 18),(R Z2328 u111 111),Z3613⟩,⟨Z665,Z1513,(R u115 Z2636 115),Z3832⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,(R u59 Z2927 59),Z3949⟩⟩,⟨⟨⟨Z146,Z4065,Z146,Z146⟩,Z1158,(R u107 Z2091 107),Z3328⟩,⟨⟨(R u65 Z437 65),Z4152,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),Z2359,Z3651⟩,⟨Z723,Z1541,Z2691,Z3878⟩,⟨(R u82 Z912 82),(R u108 (R u98 Z1827 98) 108),(R Z2964 u123 123),Z3969⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4085,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1192,(R u108 (R u98 Z2157 98) 108),Z3458⟩,⟨(R u108 Z610 108),(R u91 Z1430 91),Z2379,Z3741⟩,⟨Z781,Z1644,Z2793,(R (R Z3913 u72 72) u117 117)⟩,⟨(R u18 Z974 18),(R Z1901 u117 117),Z3016,Z3991⟩⟩,⟨⟨⟨Z309,Z4105,Z309,Z309⟩,Z1235,(R u108 Z2262 108),Z3508⟩,⟨Z645,Z1482,Z2541,Z3800⟩,⟨Z797,(R u34 Z1714 34),(R (R Z2883 u55 55) u64 64),Z3931⟩,⟨Z1038,(R (R Z1982 u47 47) u55 55),(R u127 Z3162 127),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4051,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1109 82),Z2039,(R Z3226 u128 128)⟩,⟨⟨Z377,Z4138,Z377,Z377⟩,(R u82 Z1316 82),Z2332,Z3617⟩,⟨Z671,Z1527,(R (R u115 Z2644 115) u123 123),Z3852⟩,⟨(R u82 (R u65 Z862 65) 82),(R u115 Z1778 115),Z2945,(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z194,Z4070,Z194,Z194⟩,(R Z1177 u95 95),(R u107 Z2102 107),Z3339⟩,⟨⟨(R u65 Z452 65),(R Z4161 u117 117),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1407,Z2364,Z3682⟩,⟨(R (R Z748 u31 31) u47 47),Z1547,(R (R Z2721 u55 55) u61 61),(R Z3896 u72 72)⟩,⟨(R (R Z941 u27 27) u51 51),(R u108 (R u98 Z1839 98) 108),Z2972,Z3974⟩⟩,⟨⟨⟨Z247,Z4090,Z247,Z247⟩,Z1210,(R u108 (R u107 Z2198 107) 108),Z3465⟩,⟨Z621,Z1438,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3761⟩,⟨Z785,(R (R Z1656 u95 95) u128 128),(R Z2802 u117 117),(R Z3917 u72 72)⟩,⟨(R u18 Z985 18),(R u34 Z1924 34),Z3071,Z3997⟩⟩,⟨⟨⟨Z317,Z4110,Z317,Z317⟩,(R u91 Z1264 91),(R u108 Z2275 108),Z3540⟩,⟨Z650,(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),Z3808⟩,⟨Z809,(R u34 Z1720 34),Z2901,Z3936⟩,⟨Z1051,(R Z2005 u111 111),Z3177,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4022,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1074 u117 117),Z2014,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z341,Z4125,Z341,Z341⟩,(R u91 Z1277 91),(R (R Z2302 u47 47) u61 61),Z3560⟩,⟨Z656,Z1500,(R u115 Z2621 115),Z3817⟩,⟨Z819,(R u98 Z1735 98),(R Z2910 u128 128),Z3941⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4057,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),Z2051,Z3317⟩,⟨⟨(R u1 Z415 1),Z4145,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1328 82),Z2339,Z3633⟩,⟨Z700,Z1533,Z2665,Z3861⟩,⟨(R u18 (R Z900 u2 2) 18),(R u115 (R u107 Z1792 107) 115),Z2956,Z3961⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4076,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1184,(R u34 Z2122 34),Z3395⟩,⟨⟨Z513,Z4166,Z513,Z513⟩,(R u91 Z1423 91),Z2370,Z3703⟩,⟨(R (R Z774 u95 95) u111 111),Z1620,Z2755,(R Z3903 u72 72)⟩,⟨(R u91 Z960 91),Z1868,Z2995,Z3980⟩⟩,⟨⟨⟨Z293,Z4097,Z293,Z293⟩,Z1223,(R u108 (R u107 Z2254 107) 108),Z3493⟩,⟨Z631,(R (R Z1469 u31 31) u61 61),(R u108 Z2472 108),Z3767⟩,⟨Z790,(R u34 (R u1 Z1666 1) 34),(R u127 (R u115 Z2849 115) 127),Z3922⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),(R u108 Z3111 108),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4027,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),Z2018,Z3212⟩,⟨⟨Z345,Z4130,Z345,Z345⟩,(R u18 Z1293 18),(R Z2324 u111 111),Z3594⟩,⟨Z660,Z1504,(R u115 Z2630 115),Z3829⟩,⟨(R Z828 u72 72),(R u98 Z1740 98),(R u59 Z2916 59),Z3946⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1153 u31 31) u55 55),Z2064,Z3323⟩,⟨⟨(R u1 Z423 1),Z4149,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2356,Z3642⟩,⟨Z718,Z1538,(R u115 Z2680 115),Z3874⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R Z2960 u123 123),Z3966⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4080,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1189,(R u98 Z2148 98),Z3439⟩,⟨(R Z588 u44 44),(R u91 Z1427 91),Z2376,Z3735⟩,⟨Z778,(R (R Z1630 u31 31) u64 64),Z2776,(R Z3908 u72 72)⟩,⟨Z970,Z1882,Z3004,Z3986⟩⟩,⟨⟨⟨Z305,Z4101,Z305,Z305⟩,(R Z1232 u72 72),(R u108 (R u107 Z2258 107) 108),Z3500⟩,⟨Z637,Z1478,Z2488,Z3774⟩,⟨Z794,(R u98 (R u65 Z1692 65) 98),Z2871,Z3927⟩,⟨Z1023,(R u98 Z1950 98),(R u127 Z3151 127),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4032,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1103 82),Z2025,Z3223⟩,⟨⟨(R Z349 u72 72),Z4134,(R Z349 u72 72),(R Z349 u72 72)⟩,(R u18 Z1303 18),Z2329,Z3614⟩,⟨Z666,Z1514,(R u115 Z2639 115),Z3847⟩,⟨(R u18 (R u1 Z838 1) 18),Z1753,(R u59 Z2928 59),Z3951⟩⟩,⟨⟨⟨Z159,Z4066,Z159,Z159⟩,Z1162,(R u107 Z2093 107),Z3331⟩,⟨⟨(R u65 Z440 65),(R Z4158 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),Z2361,Z3661⟩,⟨Z724,Z1542,Z2699,Z3879⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),Z2965,Z3971⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4086,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1197,(R u108 (R u98 Z2158 98) 108),Z3460⟩,⟨(R u108 Z611 108),Z1432,Z2380,Z3756⟩,⟨Z782,Z1649,Z2794,(R Z3914 u72 72)⟩,⟨(R u18 Z981 18),(R Z1903 u117 117),Z3017,Z3992⟩⟩,⟨⟨⟨Z310,Z4106,Z310,Z310⟩,Z1254,(R u108 Z2266 108),Z3521⟩,⟨Z646,Z1490,(R u34 (R u18 Z2551 18) 34),Z3801⟩,⟨Z804,(R u34 Z1715 34),(R (R Z2884 u55 55) u64 64),Z3932⟩,⟨Z1039,(R (R Z1983 u47 47) u55 55),(R u127 Z3163 127),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4052,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1113 82),Z2040,(R Z3227 u128 128)⟩,⟨⟨Z378,Z4139,Z378,Z378⟩,(R u82 Z1319 82),Z2333,Z3618⟩,⟨Z679,Z1528,(R (R u115 Z2645 115) u123 123),Z3854⟩,⟨(R u82 (R u65 Z864 65) 82),(R u115 (R u107 Z1780 107) 115),Z2946,Z3957⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4071,(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z1179 u95 95),(R u107 Z2103 107),Z3341⟩,⟨⟨Z460,Z4162,Z460,Z460⟩,Z1411,Z2365,Z3684⟩,⟨(R (R Z749 u31 31) u47 47),Z1548,(R (R Z2722 u55 55) u61 61),(R Z3897 u72 72)⟩,⟨(R u91 Z948 91),Z1852,Z2977,(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4093 u117 117),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1212,(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3467⟩,⟨Z622,Z1439,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3762⟩,⟨Z786,(R (R Z1657 u95 95) u128 128),(R Z2804 u117 117),Z3918⟩,⟨Z995,(R u98 Z1932 98),(R u59 Z3073 59),Z3998⟩⟩,⟨⟨⟨Z318,Z4111,Z318,Z318⟩,(R u91 Z1265 91),Z2276,Z3542⟩,⟨Z651,(R Z1495 u95 95),(R u98 (R u82 Z2577 82) 98),Z3809⟩,⟨Z810,(R u34 (R Z1729 u2 2) 34),Z2904,Z3937⟩,⟨Z1052,(R Z2008 u111 111),Z3197,Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
