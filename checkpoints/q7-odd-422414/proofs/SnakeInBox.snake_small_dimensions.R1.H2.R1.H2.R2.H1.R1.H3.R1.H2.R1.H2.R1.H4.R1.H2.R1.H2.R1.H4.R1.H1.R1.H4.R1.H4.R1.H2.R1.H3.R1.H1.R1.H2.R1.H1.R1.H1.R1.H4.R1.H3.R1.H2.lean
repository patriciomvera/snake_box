import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 833265998702641304) (lf 127558852591782) (lf 123155772080156)) (node (lf 1532059) (lf 15638143177) (lf 139104664576181) (lf 123159127523406)) (node (lf 127005875314855) (lf 16309199059) (lf 3473719) (lf 127005875314855)) (node (lf 401455) (lf 139103322218715) (lf 3506545) (lf 401455))) (node (node (lf 1663147) (lf 1548349) (lf 59930564976683) (lf 16241279011)) (node (lf 10805764239) (lf 6241755211) (lf 16980353213) (lf 15369764960)) (node (lf 12416524425) (lf 16443482325) (lf 3178821) (lf 12416524425)) (node (lf 92487031319405306755432466) (lf 9298154428528259072156) (lf 3416479) (lf 92487031319405306755432466))) (node (node (lf 114910844690577) (lf 175925887434800) (lf 139104127639757) (lf 12214362166)) (node (lf 10805813393) (lf 12322848423038629232654) (lf 3482023) (lf 128658296356966)) (node (lf 129205167055019) (lf 66526426767385) (lf 3211609) (lf 129205167055019)) (node (lf 12685058227) (lf 15101206689) (lf 119856431841296) (lf 12685058227))) (node (node (lf 1499287) (lf 56630151028807) (lf 134706483716275) (lf 15369453626)) (node (lf 1876141) (lf 5436416017) (lf 3162411) (lf 1876141)) (node (lf 15906349229) (lf 12765570287405265141786) (lf 3408231) (lf 15906349229)) (node (lf 101167352135830) (lf 1876195) (lf 119856968712216) (lf 101167352135830)))) (node (node (node (lf 2617434119) (lf 33539064487979) (lf 7047274569) (lf 128653330300956)) (node (lf 1286173) (lf 12175328519691929477186) (lf 2039929) (lf 128656685744206)) (node (lf 126456052383911) (lf 5973385299) (lf 3473723) (lf 126456052383911)) (node (lf 401425) (lf 139103053766813) (lf 3539315) (lf 401425))) (node (node (lf 43433863553039) (lf 4094074909) (lf 1630361895557480490) (lf 11677491246)) (node (lf 10738679950) (lf 14027432139) (lf 2072825) (lf 136354475212896)) (node (lf 32438747504683) (lf 14161600663) (lf 3342661) (lf 32438747504683)) (node (lf 102266796671155) (lf 6376087631) (lf 3441023) (lf 102266796671155))) (node (node (lf 3422740499) (lf 581699) (lf 1135037413527748780) (lf 12214640694)) (node (lf 15100813457) (lf 114363102478478) (lf 3162383) (lf 133056611369066)) (node (lf 3288703019) (lf 14564368537) (lf 3539291) (lf 3288703019)) (node (lf 16443187381) (lf 106993846205060452603936802) (lf 126453501706256) (lf 16443187381))) (node (node (lf 101715094462601) (lf 15503794375) (lf 134156727894194) (lf 136351925076026)) (node (lf 30239724216359) (lf 123709085573321) (lf 3359023) (lf 30239724216359)) (node (lf 1360113478899417126) (lf 990912328639266970) (lf 3342697) (lf 1360113478899417126)) (node (lf 3825655861) (lf 1892455) (lf 126454038577176) (lf 3825655861)))) (node (node (node (lf 1171597) (lf 1414163272303001626) (lf 108807751456828358694338600) (lf 11677319203)) (node (lf 121508719763613) (lf 129207314784459) (lf 66527500640313) (lf 123159932829786)) (node (lf 3825606697) (lf 5973385237) (lf 3350935) (lf 3825606697)) (node (lf 1466419) (lf 123709890863261) (lf 3342709) (lf 1466419))) (node (node (lf 13892722831) (lf 103916399599773) (lf 129758144512202) (lf 11677769774)) (node (lf 2214830105) (lf 15906513101) (lf 3162371) (lf 15704342629)) (node (lf 10994520702001000833058) (lf 14094483606) (lf 3342663) (lf 10994520702001000833058)) (node (lf 4094074931) (lf 12986944728738600517712) (lf 83572547584016) (lf 4094074931))) (node (node (lf 10182981059645284720658) (lf 11953940565911115726914) (lf 202317387923504) (lf 133053121708086)) (node (lf 352291) (lf 53331750412365) (lf 3178789) (lf 16913416306)) (node (lf 3288702989) (lf 16711885001) (lf 3440993) (lf 3288702989)) (node (lf 31339772796967) (lf 128658297356515) (lf 16912613392) (lf 31339772796967))) (node (node (lf 1269787) (lf 7047094345) (lf 66528306159701) (lf 15033172035)) (node (lf 56628540203047) (lf 123709085524113) (lf 3506479) (lf 56628540203047)) (node (lf 96768768688294) (lf 1810525) (lf 3457387) (lf 96768768688294)) (node (lf 66524279136281) (lf 1612345848116297766) (lf 16912678936) (lf 66524279136281)))) (node (node (node (lf 1400975) (lf 103366643826858) (lf 1049465172316979368) (lf 15033172003)) (node (lf 8117414157133615939724) (lf 15772278987) (lf 1693419987324829752) (lf 133055537627226)) (node (lf 12416524455) (lf 16443416787) (lf 3473729) (lf 12416524455)) (node (lf 32439284424723) (lf 9298167940976811344076) (lf 3449251) (lf 32439284424723))) (node (node (lf 1433743) (lf 139100905906333) (lf 1941613) (lf 133052584837166)) (node (lf 53328528744465) (lf 1695823) (lf 3293443) (lf 16643981413)) (node (lf 129204361732267) (lf 66526426865689) (lf 3457359) (lf 129204361732267)) (node (lf 7852204085) (lf 15101305049) (lf 100065222246416) (lf 7852204085))) (node (node (lf 30238247673863) (lf 1745101) (lf 1666395641519816754) (lf 113262180548666)) (node (lf 1417385) (lf 5436465169) (lf 3309861) (lf 1417385)) (node (lf 12684992683) (lf 51133398278219) (lf 3539297) (lf 12684992683)) (node (lf 1396146124410372118) (lf 827491) (lf 100065759117336) (lf 1396146124410372118))) (node (node (lf 12550643867) (lf 15638012103) (lf 139104933028083) (lf 16241279043)) (node (lf 88859811084653856798556166) (lf 1008921229187940496) (lf 3391797) (lf 88859811084653856798556166)) (node (lf 1450033) (lf 53332555702301) (lf 3285391) (lf 1450033)) (node (lf 8120639529) (lf 127008828350631) (lf 102265050841116) (lf 8120639529))))) (node (node (node (node (lf 1543626759) (lf 1116994424628740264) (lf 127008761233574) (lf 10469810204)) (node (lf 1794203) (lf 1663051) (lf 9150688575524852891828) (lf 13825253454)) (node (lf 127005875364007) (lf 133605361361107) (lf 3522871) (lf 127005875364007)) (node (lf 3288719377) (lf 123709890977949) (lf 3539313) (lf 3288719377))) (node (node (lf 909820593553129612) (lf 4094124085) (lf 1630362445917470794) (lf 16643981347)) (node (lf 87971266216078) (lf 7315497035) (lf 139104664395965) (lf 126458870415456)) (node (lf 15637881001) (lf 14832803989) (lf 3195205) (lf 15637881001)) (node (lf 102816619602099) (lf 9298167940976408625308) (lf 3359103) (lf 102816619602099))) (node (node (lf 6493974569610265067656) (lf 175925887434784) (lf 139104127639725) (lf 113261912113206)) (node (lf 15100813469) (lf 114912858300615) (lf 3514795) (lf 133056342933606)) (node (lf 15772016811) (lf 12691900403601361141784) (lf 3359067) (lf 15772016811)) (node (lf 16443154611) (lf 1013430876934635680) (lf 123154966773776) (lf 16443154611))) (node (node (lf 1253401) (lf 12027628456416746422278) (lf 134706483585203) (lf 126456320278586)) (node (lf 1876149) (lf 6510223377) (lf 3195179) (lf 1876149)) (node (lf 15906218125) (lf 121510733439179) (lf 3424615) (lf 15906218125)) (node (lf 101167352037526) (lf 1908965) (lf 123155503644696) (lf 101167352037526)))) (node (node (node (lf 4765048839) (lf 33539064422427) (lf 7047274537) (lf 133051376877596)) (node (lf 85837127663781805736280084) (lf 120410416455883) (lf 66528306077785) (lf 133054732320846)) (node (lf 1384489) (lf 7852433491) (lf 3506491) (lf 1384489)) (node (lf 97318457409680) (lf 139103322218709) (lf 3178869) (lf 97318457409680))) (node (node (lf 1216014781417381894) (lf 11658617006051033448476) (lf 130307900334283) (lf 113261375242286)) (node (lf 10738647182) (lf 14832738507) (lf 2072801) (lf 16913268832)) (node (lf 58827026571307) (lf 14497235142) (lf 3162439) (lf 58827026571307)) (node (lf 133053122248883) (lf 1843297) (lf 3473791) (lf 133053122248883))) (node (node (lf 5570224147) (lf 614467) (lf 7047094321) (lf 15369420854)) (node (lf 88521223381137) (lf 114363102445710) (lf 3277077) (lf 136355146301546)) (node (lf 4094009387) (lf 15101272265) (lf 3244381) (lf 4094009387)) (node (lf 12685058197) (lf 106994141352965631956762658) (lf 128652524994576) (lf 12685058197))) (node (node (lf 7969714099905612644488) (lf 15503843527) (lf 134156727763122) (lf 16912957498)) (node (lf 56628003282983) (lf 114912858284177) (lf 3408175) (lf 56628003282983)) (node (lf 1360113478899417102) (lf 120960977617050) (lf 3359083) (lf 1360113478899417102)) (node (lf 3825655849) (lf 57731273482311) (lf 128653061865496) (lf 3825655849)))) (node (node (node (lf 1400973) (lf 1414163272302936090) (lf 136904835915977) (lf 12214255651)) (node (lf 121506572181645) (lf 14698520779) (lf 1693419988130267224) (lf 15369715802)) (node (lf 7046832169) (lf 7852499029) (lf 3375425) (lf 7046832169)) (node (lf 32439284441139) (lf 139103322218653) (lf 3252619) (lf 32439284441139))) (node (node (lf 11745239183) (lf 139100906021037) (lf 129758144512170) (lf 15369355310)) (node (lf 2214830097) (lf 15906611405) (lf 3187075) (lf 15705350250)) (node (lf 10994736874783114616866) (lf 1777753) (lf 3244363) (lf 10994736874783114616866)) (node (lf 7852171315) (lf 12986944728738600517664) (lf 85771570872336) (lf 7852171315))) (node (node (lf 116560313385109) (lf 1679561) (lf 202317119488048) (lf 136351656640566)) (node (lf 417827) (lf 53331750412361) (lf 3195173) (lf 16913465464)) (node (lf 7315267629) (lf 14564270233) (lf 3473761) (lf 7315267629)) (node (lf 1396146674501828646) (lf 133056343867619) (lf 85772107743256) (lf 1396146674501828646))) (node (node (lf 50031738724379) (lf 7047159881) (lf 66528306159669) (lf 1876035)) (node (lf 56628003266567) (lf 941365585509941392) (lf 3522863) (lf 56628003266567)) (node (lf 96768768688270) (lf 53332555817045) (lf 3539307) (lf 96768768688270)) (node (lf 3825639449) (lf 1612345848116068390) (lf 10469269532) (lf 3825639449)))) (node (node (node (lf 1663119) (lf 103366643826842) (lf 1117020815994978472) (lf 1876003)) (node (lf 8117414155484147122316) (lf 15772377291) (lf 1121530463204868280) (lf 136354072559706)) (node (lf 15637749927) (lf 14295916693) (lf 3506497) (lf 15637749927)) (node (lf 63225878470707) (lf 8265136760400524181660) (lf 3539321) (lf 63225878470707))) (node (node (lf 1695887) (lf 1135011022027194524) (lf 7315742797) (lf 136351119769646)) (node (lf 6509830169) (lf 12322848423588720623686) (lf 3326211) (lf 16644874360)) (node (lf 12550774955) (lf 66526963769417) (lf 3490127) (lf 12550774955)) (node (lf 7852236853) (lf 15101305041) (lf 102264245534736) (lf 7852236853))) (node (node (lf 12282175639) (lf 1876173) (lf 1666395641519685682) (lf 119859250413626)) (node (lf 1482921) (lf 6510223437) (lf 3326245) (lf 1482921)) (node (lf 15906218155) (lf 12765570287955625001034) (lf 3162467) (lf 15906218155)) (node (lf 101717107957911) (lf 860261) (lf 102264782405656) (lf 101717107957911))) (node (node (lf 14698127515) (lf 13490512009) (lf 136905641320661) (lf 16643981379)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 3359031) (lf 88859811120682653817520134)) (node (lf 3288719405) (lf 12839352759550854397980) (lf 3375473) (lf 3288719405)) (node (lf 8120639513) (lf 127558852821190) (lf 10469531676) (lf 8120639513))))) (node (node (node (node (lf 2617368583) (lf 1116994424494424216) (lf 1908841) (lf 15369207836)) (node (lf 14698373275) (lf 58829979639883) (lf 9298262528114529304756) (lf 15369617486)) (node (lf 100067236446375) (lf 16309248211) (lf 3359035) (lf 100067236446375)) (node (lf 401453) (lf 139103053766869) (lf 3391859) (lf 401453))) (node (node (lf 13758603405) (lf 4094124077) (lf 1630362445917470762) (lf 2064419)) (node (lf 87971266216078) (lf 7315529805) (lf 1139544861982818492) (lf 128657893703776)) (node (lf 8560118009301034123400) (lf 14564352151) (lf 3227973) (lf 8560118009301034123400)) (node (lf 133603213615283) (lf 6510338139) (lf 3383707) (lf 133603213615283))) (node (node (lf 7674566190327676371080) (lf 175925887369248) (lf 130307900154029) (lf 119858981978166)) (node (lf 10805780625) (lf 114912858267791) (lf 3547567) (lf 136354877866086)) (node (lf 15772115115) (lf 15101272277) (lf 3391835) (lf 15772115115)) (node (lf 12685090997) (lf 1859683) (lf 9664503824) (lf 12685090997))) (node (node (lf 48932092846101) (lf 12027736542807803314182) (lf 133605898215603) (lf 128655343566906)) (node (lf 125356406571176) (lf 123709085573325) (lf 3244331) (lf 125356406571176)) (node (lf 1433647) (lf 121510733439131) (lf 3457383) (lf 1433647)) (node (lf 100617260679318) (lf 1941733) (lf 10201374744) (lf 100617260679318)))) (node (node (node (lf 109961364504713) (lf 32439015923739) (lf 8121032777) (lf 136349911810076)) (node (lf 85837127663781805736280076) (lf 129206509478091) (lf 66528306077753) (lf 136353267253326)) (node (lf 3288670247) (lf 6241853525) (lf 3522875) (lf 3288670247)) (node (lf 97318457376912) (lf 123709890928797) (lf 3277173) (lf 97318457376912))) (node (node (lf 1187983) (lf 103916399665309) (lf 130307900334251) (lf 119858445107246)) (node (lf 10335993998) (lf 15906480331) (lf 2040033) (lf 15435874405)) (node (lf 58827831877675) (lf 14497235094) (lf 3211591) (lf 58827831877675)) (node (lf 133053390684339) (lf 53332555800657) (lf 3506559) (lf 133053390684339))) (node (node (lf 5570453523) (lf 680003) (lf 202317388120144) (lf 126456051843126)) (node (lf 1008894837687255184) (lf 113813011087502) (lf 3391773) (lf 16913350762)) (node (lf 7315234859) (lf 16711950553) (lf 3318163) (lf 7315234859)) (node (lf 16443220149) (lf 106994141370980030466244642) (lf 133050571571216) (lf 16443220149))) (node (node (lf 7969822190145161576596) (lf 126457663258823) (lf 133605831098546) (lf 13825065027)) (node (lf 56628540153895) (lf 123709085573265) (lf 3440943) (lf 56628540153895)) (node (lf 1360113478899384334) (lf 120960977551514) (lf 3391851) (lf 1360113478899384334)) (node (lf 3825655833) (lf 56631493189671) (lf 133051108442136) (lf 3825655833)))) (node (node (node (lf 1663117) (lf 1414162721943142426) (lf 136904835915945) (lf 12482723875)) (node (lf 6936696433977169445004) (lf 129207314800843) (lf 1693419988130267192) (lf 126458467762266)) (node (lf 7046897705) (lf 14564368595) (lf 3408193) (lf 7046897705)) (node (lf 63225610018867) (lf 139103053717661) (lf 3375481) (lf 63225610018867))) (node (node (lf 13892722831) (lf 139100906021021) (lf 129758144315562) (lf 126455514972206)) (node (lf 6509830173) (lf 14832738445) (lf 3219847) (lf 16241279077)) (node (lf 10994736881380184383522) (lf 66526963769429) (lf 3359055) (lf 10994736881380184383522)) (node (lf 4094107701) (lf 12986944728738600452128) (lf 9663963152) (lf 4094107701))) (node (node (lf 116560313417877) (lf 1745097) (lf 1990771) (lf 16912924726)) (node (lf 811043) (lf 6510223439) (lf 3227941) (lf 811043)) (node (lf 7315365933) (lf 16711884953) (lf 3490145) (lf 7315365933)) (node (lf 1396146674501828630) (lf 133056612303075) (lf 10200834072) (lf 1396146674501828630))) (node (node (lf 50031738707987) (lf 14027399367) (lf 13724904574675183108148) (lf 15435874371)) (node (lf 56628540137479) (lf 1008921229322190992) (lf 3162419) (lf 56628540137479)) (node (lf 96768768655502) (lf 53332555817037) (lf 3244397) (lf 96768768655502)) (node (lf 8120639541) (lf 1612345298024710182) (lf 95667980976156) (lf 8120639541)))) (node (node (node (lf 1400987) (lf 103366643761306) (lf 1925227) (lf 15435874339)) (node (lf 10805797015) (lf 1679437) (lf 16980549853) (lf 16913219674)) (node (lf 12416589993) (lf 14832836821) (lf 3522881) (lf 12416589993)) (node (lf 63225610002451) (lf 9298167940976811344028) (lf 3187075) (lf 63225610002451))) (node (node (lf 13892968591) (lf 4094107697) (lf 7315742765) (lf 16912859182)) (node (lf 6509830161) (lf 12322848423588720623630) (lf 3350935) (lf 2064485)) (node (lf 129205167038635) (lf 53332287234073) (lf 3539279) (lf 129205167038635)) (node (lf 93091568025198314593337364) (lf 123709890896033) (lf 9664225296) (lf 93091568025198314593337364))) (node (node (lf 1253527) (lf 125358554317000) (lf 1666395090623021106) (lf 123157785346106)) (node (lf 1876137) (lf 5436448785) (lf 3162407) (lf 1876137)) (node (lf 12685025453) (lf 12765570287955625000986) (lf 3342691) (lf 12685025453)) (node (lf 100617327796375) (lf 893029) (lf 10201096216) (lf 100617327796375))) (node (node (lf 12550643867) (lf 14564335817) (lf 136905641320629) (lf 2064451)) (node (lf 100617059377319) (lf 12470404363979179180050) (lf 3408183) (lf 100617059377319)) (node (lf 3288719401) (lf 123709890978005) (lf 3457393) (lf 3288719401)) (node (lf 136901614297241) (lf 127558852821158) (lf 113260167282716) (lf 136901614297241))))) (node (node (node (node (lf 4764852231) (lf 1531963) (lf 8121032807) (lf 126454307012636)) (node (lf 14698373275) (lf 12175256455500821782594) (lf 9298276040562678857908) (lf 126457662455886)) (node (lf 126455515512999) (lf 133055538430163) (lf 3391803) (lf 126455515512999)) (node (lf 401449) (lf 139103053766861) (lf 3424627) (lf 401449))) (node (node (lf 1171471) (lf 4094124061) (lf 1630362445917274154) (lf 100067235512366)) (node (lf 10738679958) (lf 7315628109) (lf 3129438) (lf 133055940280416)) (node (lf 1400875) (lf 14564253847) (lf 3293509) (lf 1400875)) (node (lf 133603213631667) (lf 6510338127) (lf 3408255) (lf 133603213631667))) (node (node (lf 5570207763) (lf 175925618933792) (lf 1135037413930598572) (lf 123157516910646)) (node (lf 15100813465) (lf 114363102478534) (lf 3383707) (lf 16913317990)) (node (lf 1417261) (lf 16711885013) (lf 3490139) (lf 1417261)) (node (lf 12416622741) (lf 63229100089443) (lf 15369109520) (lf 12416622741))) (node (node (lf 101715631349911) (lf 13893181639) (lf 134156727894226) (lf 133053390143546)) (node (lf 1368103) (lf 114912858316945) (lf 3309867) (lf 1368103)) (node (lf 26941189316623) (lf 120960977617098) (lf 3309929) (lf 26941189316623)) (node (lf 1515577) (lf 2007269) (lf 15369175064) (lf 1515577)))) (node (node (node (lf 109962438246537) (lf 1414163272303001642) (lf 8121032745) (lf 16912711708)) (node (lf 121508719730843) (lf 13893214411) (lf 66528305946681) (lf 16913121358)) (node (lf 3825541159) (lf 7852466261) (lf 3277117) (lf 3825541159)) (node (lf 97318323159184) (lf 139103322218701) (lf 3309941) (lf 97318323159184))) (node (node (lf 11745239183) (lf 139100906021045) (lf 129207851638955) (lf 123156980039726)) (node (lf 1318945) (lf 14832771277) (lf 16913465568) (lf 15436914790)) (node (lf 58827831894059) (lf 14497136790) (lf 3293511) (lf 58827831894059)) (node (lf 3825639475) (lf 53332555800609) (lf 3539327) (lf 3825639475))) (node (node (lf 29139004497941) (lf 811075) (lf 202317388120112) (lf 128655075131446)) (node (lf 319523) (lf 1712209) (lf 3522845) (lf 136355683172466)) (node (lf 4094042157) (lf 15101272217) (lf 3375457) (lf 4094042157)) (node (lf 1499191) (lf 133606435250403) (lf 136349106503696) (lf 1499191))) (node (node (lf 7969822190145161576584) (lf 5973286983) (lf 2007157) (lf 14630469699)) (node (lf 30239724199943) (lf 123709085556881) (lf 3457327) (lf 30239724199943)) (node (lf 792729753094504590) (lf 120410617757850) (lf 3441003) (lf 792729753094504590)) (node (lf 8120639543) (lf 1612345848116297798) (lf 136349643374616) (lf 8120639543)))) (node (node (node (lf 1269903) (lf 102816351084699) (lf 128108608430249) (lf 13825064995)) (node (lf 8117288054694580748428) (lf 14698537163) (lf 1693419988130136120) (lf 128657491050586)) (node (lf 11879653543) (lf 14832804051) (lf 3440961) (lf 11879653543)) (node (lf 63225878454323) (lf 139103053652125) (lf 3424633) (lf 63225878454323))) (node (node (lf 113811198713999) (lf 139100905971869) (lf 129207784521898) (lf 128654538260526)) (node (lf 2214797329) (lf 8707854109071898132620) (lf 3285391) (lf 16242221170)) (node (lf 102816082665643) (lf 53332287332377) (lf 3408207) (lf 102816082665643)) (node (lf 3825639445) (lf 12986944728738332016672) (lf 95667175669776) (lf 3825639445))) (node (node (lf 1237015) (lf 1876169) (lf 1666395641519816786) (lf 12482797626)) (node (lf 10773348927599370633250) (lf 53331750412305) (lf 3260709) (lf 10773348927599370633250)) (node (lf 11879686315) (lf 9150593986187708924056) (lf 3514795) (lf 11879686315)) (node (lf 1396146674501730326) (lf 1876069) (lf 95667712540696) (lf 1396146674501730326))) (node (node (lf 1286299) (lf 14564270279) (lf 13724918087123332661300) (lf 15704342595)) (node (lf 88858040197222780681601030) (lf 1008921229322158224) (lf 3277107) (lf 88858040197222780681601030)) (node (lf 96218677297294) (lf 53332555816989) (lf 3342701) (lf 96218677297294)) (node (lf 3825541145) (lf 128108608643271) (lf 100066027552796) (lf 3825541145)))) (node (node (node (lf 1663131) (lf 102816283967642) (lf 59930565173323) (lf 15704342563)) (node (lf 10805797007) (lf 5436448843) (lf 16980484317) (lf 15033213024)) (node (lf 15637815465) (lf 16443449557) (lf 3547567) (lf 15637815465)) (node (lf 92487031301390908245950482) (lf 9298167940976811278492) (lf 3219847) (lf 92487031301390908245950482))) (node (node (lf 13892968591) (lf 4094042145) (lf 13429720636300764741676) (lf 102266795671606)) (node (lf 10805813401) (lf 12322848423588720590862) (lf 3449251) (lf 2064613)) (node (lf 12550791339) (lf 66526963769369) (lf 3162451) (lf 12550791339)) (node (lf 12416622771) (lf 15101304993) (lf 113259361976336) (lf 12416622771))) (node (node (lf 12282175639) (lf 1630279) (lf 134706483716307) (lf 12483076154)) (node (lf 1482925) (lf 6510223433) (lf 3211559) (lf 1482925)) (node (lf 15906250925) (lf 12765570287955624935450) (lf 3359079) (lf 15906250925)) (node (lf 101167352135846) (lf 958565) (lf 113259898847256) (lf 101167352135846))) (node (node (lf 14698127515) (lf 15638077641) (lf 139104664576213) (lf 119860592590926)) (node (lf 127005338443943) (lf 14698586323) (lf 3424567) (lf 127005338443943)) (node (lf 3288719377) (lf 123709890977997) (lf 3482023) (lf 3288719377)) (node (lf 136901614182553) (lf 1044962122311188646) (lf 119857237147676) (lf 136901614182553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ba36ac3050655 0x10fa36bc5c30306 0x6042db46d987ba 0xe9c15d46db8312) (w 0x93c1f746dd85aa 0x3541f846df8492 0x9f412e46e1819e 0x1b960c485ce8dc7)) (q (w 0x1aa2373c5a50abd 0x17a2374c6a3080e 0x169428946eb867e 0x1476262851c8ddb) (w 0x1bae36286eb0d45 0x145c377c5990b2d 0x1bce0c482468de3 0x97237ac3cf07f5))) (q (q (w 0x169427446f786a6 0x165c2cc855089d3 0x124a37cc3b70b2f 0x16b425346fb880e) (w 0x129a37ec4c30b5b 0x165437fc4c70b46 0x1c0e2d285948e03 0x168a382c5a50a9d)) (q (w 0x1c1e253854f0b4a 0x1b9c2ca4709876e 0x1c362d285048e17 0x1362387c2e30b91) (w 0x94406b85270a9a 0x1c4e38084968e23 0xfd438ac4c10ac9 0x1c6608c81e08e2f)))) (q (q (q (w 0x782381c70309f5 0x46c20d471b83ce 0x1c7e18283668e3b 0xb2c390c2a90dc5) (w 0x1c962d2857a8e47 0x101c25384530b46 0xb9c175825c8e4f 0x1ca62c9857485cf)) (q (w 0x1492395c43f09aa 0x10fe128843f0e52 0x91a394c0f102d1 0x1c8c166472d8302) (w 0xb3400b836c8e47 0x77a398c2970e5f 0x48e08084010246 0x114a0efc12f02d5))) (q (q (w 0x91c1db84918922 0x1cce289854f0af6 0x2aa39ac26b0d29 0x167427a47378192) (w 0x67e06b819f09a2 0x74a27ac0610159 0x724243473983de 0x9d413e832e8393)) (q (w 0x1c96392855e8e77 0x6fc0d4473d889a 0x1d0638685128e7f 0x1d0e26084ef02d9) (w 0x17c23a2c10307f9 0x15041a147478956 0x1740534343896a 0x150602e80aa896b))))) (q (q (q (q (w 0x189a3a4c0c70969 0xd4c035474b8072 0x155c2aa474d80ba 0xed43a8c51b0e9f) (w 0x14e62bf85388ea7 0x13c429dc5570a75 0x12fe25f84fe8eab 0x142a27fc5a50a85)) (q (w 0x168428344c38986 0x130e26185468a87 0x9123abc0bf0969 0x15e426b47538ea6) (w 0x14602880d70996 0xb1a265c2e904b9 0xdfc265475984d6 0x1d6e2d484a68997))) (q (q (w 0xe2e1c7838b04b9 0xe3e1c3828b06d9 0x19fa37bc3490ded 0x19fa3aec62d007e) (w 0x1304277475f8076 0x1d0e3a185188ec3 0x9723b1c03b0d01 0xe94349476585ca)) (q (w 0x169427d47678d42 0x75c3b5c5130ed3 0x1dbe2bf85aa8edb 0x13be0b684a709de) (w 0x792279c4c509e5 0xe1c12e47718206 0x131c28282108ee7 0x1dd612285058a26)))) (q (q (q (w 0x191c3bbc1ef0d51 0x1dee01f80ac8ef3 0x2043bec03b0151 0x1e0601f81728eff) (w 0x135c0d084b709ed 0x12de29082508343 0x136a27bc6bf01c9 0x5da25ec0d7097a)) (q (w 0xe405444db802e 0x1e0e1f384688a43 0xca4166478587c2 0x8623c4c36f0f0f) (w 0xed23c5c21b003a 0x6410f478d8e0e 0x1e463a882448f1f 0x2b23c9c13f0c5d))) (q (q (w 0x1e5e04087958072 0x35a3ccc1410869 0xf3c219472b8e56 0x14d62d285348f37) (w 0x16842a2479d8a9e 0x9441a185228a8b 0xb2c00d82c68687 0x1e8608184008f3f)) (q (w 0x183a3d1c10302ed 0x1bb42d147a5844e 0x181a376c4a7048a 0x199a3d3c663044e) (w 0xfca333c60b044e 0x1c9422947a9880e 0xf841f384668f57 0x1ebe09f81728f5b)))))) (q (q (q (q (q (w 0x13042be47b1807a 0xf9415884488f67 0x95412c82f88f6b 0x15ae2d2856a8f6f) (w 0x91a3dcc17f048d 0xdba3a1c17f0e86 0x16642c347bb85f6 0x162626285888b0f)) (q (w 0xd407887430b81 0xe9c1d2867f0eba 0x3c43a1475d804e 0x6fc0e2821a8e87) (w 0x141628282428f7b 0x1efe34083a90d21 0x4268859d0961 0x4ae09587c181ae))) (q (q (w 0x16123e1c471092d 0x1c0c0e945858b42 0x1f160f786ca8e07 0x12c625984b10001) (w 0x17ba259c5430ac1 0x84a2b0c1ed03de 0x4bc31d47418e82 0x7bc31347c78cd2)) (q (w 0x1a9c1d3868a8f93 0x191c1d386428f97 0x1aa41d3868c8f9b 0x1a3c1d386aa8f9f) (w 0xe941d3867e8fa3 0x3c40eb47bf8f7e 0x1f560cd82148fa7 0xfd2262c4c50a19)))) (q (q (q (w 0xf841e9450d81e2 0x1f5e260850087a7 0x6440cd821f0cb9 0x7400f84368fb3) (w 0x6400d84368fb7 0x1f7e0f782468fbb 0x14623f0c4070931 0x89c28244c18982)) (q (w 0x1306260857c8a0b 0x11722bec19b0a09 0xe143b947e38336 0xdba3f2c3670ee7) (w 0x1dac0ea47e78106 0x99c3b947e98486 0x15c62bf85708fd7 0x15fe0ac815d02e5))) (q (q (w 0x159208bc11702e5 0x12cc3ea47d78fae 0x16842b644b387ea 0x1fb6262820e8adb) (w 0x19723f7c03b0f99 0x1d7a3f8c659074e 0x1efc15c8763074a 0x196c1d2865c8ebf)) (q (w 0x1a8c1d286948fe7 0x1a941d286968feb 0x1a8c1d386868fef 0x1fee0f787ce8ff3) (w 0x132a29fc59d0a7d 0xd1412e44cb86fa 0x1ff6198832d04ce 0xdba3ffc267065d))))) (q (q (q (q (w 0x16642b14801860a 0x1c6638c81069007 0xdb2402c26b0599 0x5c164480786fe) (w 0x202e1bf825c9013 0x972406c37f06cd 0xfc164480f863a 0x140c2c4845c9023)) (q (w 0xdaa2c4c1d9078e 0x37c0c748138556 0xd141a5825c902b 0x81606c8204902f) (w 0x62a405c37d1015 0x1e1a0c5c18d01b2 0x64410f418d8076 0x20661df80a88f0f))) (q (q (w 0x2a2161c2c30655 0x1da42bd481b8782 0x207e00f82c8903b 0x1c941f948219032) (w 0x50c0bb472588a6 0x1d9617487649047 0x792412c03f0599 0x6643e048278e32)) (q (w 0x1eac1f841938326 0x1a6a0ccc40701e2 0x2a23d5c68d0752 0xea42f047c1805a) (w 0xf1423448298bbe 0x20b60d381e49057 0x18e2417c1a7043d 0x75c0cd86c301e2)))) (q (q (q (w 0x144c26384fb03aa 0x32405444c7848e 0xf42419c02d1063 0xe9c35243d187c2) (w 0xe9c31748358d12 0x1e441d948378c56 0xe7412c839e8f23 0xe7e17183b6873b)) (q (w 0x160241cc03b0155 0xc1419645818aae 0x20f619084669077 0x91a41fc2270ee9) (w 0x35a3b5c1d50ed6 0x5cc36d41a18342 0x204c1b7484182f2 0x210e38383b29027))) (q (q (w 0x129c1ad85450b4d 0x9fc13a8400908b 0xdac00f8366908f 0x70c23184829093) (w 0x70c0e682188907 0xcfc37c84989097 0x12a435446f9880e 0x9ac198484d8d56)) (q (w 0x45e08b8176909f 0x2022428c4ab0475 0x4840074809803e 0x214e22084308243) (w 0xd442ac0c50155 0x15562c0855490af 0x215a2c0c1a708d1 0x11ec20d485780ba))))))) (q (q (q (q (q (q (w 0x216e0c8846a90b3 0x28e01680c50145 0x21761db879d0575 0x113242dc46f10b5) (w 0xddc421485f85aa 0x218e03b85f490c3 0xeda432c145105d 0xcfc1d9486785a6)) (q (w 0x153c16a83b690d3 0x21ae25385a30b4a 0x9422d3c5a7094d 0x36420c45298a52) (w 0x76c24d84a90892 0x11ec1a3846b065a 0x1bf42a341db84b2 0x175c0fd86f88dfb))) (q (q (w 0xcb405782cf0692 0xec03080ab0592 0x1592436c635074a 0xfbc2b2c4a70ede) (w 0x1843fe476f880e 0x17c2eb486f8c66 0x21bc436862e90e3 0x96431981db0c76)) (q (w 0x36c20c849a83b7 0x10a436c1a90e7e 0x12b417c806700d2 0x126c40480170402) (w 0x5840b18419043a 0x12a422480d902be 0xcb4216886d034a 0x11ec1a3846708d6)))) (q (q (q (w 0x1f2424a404384b2 0xfbc2af85a50b2a 0x101c0ad8437078a 0x11fc195825f0892) (w 0x964319846f063e 0x1c2c24c40678c6a 0x1a631a840707de 0x2b2216c70509f5)) (q (w 0x97c03444fb8076 0xb32034c1f10662 0x175c03483270076 0xf1431383330692) (w 0x129a034c06708ce 0x1dbc31a41f18b56 0xcac12f83a50abf 0x19c23383c500d2))) (q (q (w 0x76c31980430c76 0x12ac31e40698c5a 0x1c1639e83ee8b57 0xb24167870b880e) (w 0x205c195825f0076 0x119c1e280690c5e 0x76c021863b00ce 0x18d412c84390c66)) (q (w 0x2ec43540438c5a 0xd2431785d70752 0x18cc1958333102e 0x13142d7406784b2) (w 0x19a034c4a7042a 0x18b4021862b04da 0xd9c1c2863c8087 0xa6413640438086))))) (q (q (q (q (w 0x119c18f80678656 0x140a021c0430856 0x7542d781db8a3e 0x2ec4214385894e) (w 0xff40ee81048857 0x1122281c3cf10b2 0x964196850301b2 0x11fc236831f0c66)) (q (w 0x10e02183cf08ce 0xc7e1648019086d 0x169a281c26d0655 0x110431e473d8b42) (w 0x18cc021825d0883 0x1dbe38086fa8087 0x110442cc30104b9 0x1262021c0430c66))) (q (q (w 0x9b419744418e02 0xfba437c06110db 0x12a431e4873880e 0x1496292825090eb) (w 0x1c761fd871d0805 0x84c283c73d0a0d 0x21de38383b08e7b 0x203243cc0bd0b6d)) (q (w 0x46c20c480d8522 0xcc402f835690f7 0x149c128487d8656 0x11bc1e284668a4f) (w 0x16542b186fb07de 0x168c2d485a50b32 0x70c2434563880e 0xb322ccc46708da)))) (q (q (q (w 0x15941f7825f0032 0xa3421a8431078a 0xe94319825d0086 0x158c25345658c5e) (w 0xcc22b1c3a50c6a 0xd5c2b1825f00ba 0x18bc2b285030666 0x18d443a863b080e)) (q (w 0x1f922b1c63d0956 0x158c31645658522 0x18cc12e863d0aca 0x15960a9843e8ac7) (w 0x2bc05a88630969 0x151e2ab85468b47 0x18d22abc08706dd 0xd1428145a58ede))) (q (q (w 0x8421845a9906e 0x8423f2c4330df7 0x7ec43845078a0e 0x97c2af48638f92) (w 0xf1443a863b0656 0x158c31e847f08ce 0x1264378824290e3 0x175c11081fb0176)) (q (w 0xccc18e86f7094a 0x12ac317840710e2 0x10c319863d08fe 0x21d431d856304b2) (w 0x206c16446f18c6a 0x19c21a801d0032 0x1f9a033c5a9068a 0x18bc1d2862d052a)))))) (q (q (q (q (q (w 0x10c37885a900ce 0x9ac19540678ac6 0x1e6c1e786fa8ac7 0x19e02180670b53) (w 0xafa378c0170155 0x7b412346fb84be 0x12161f384848f37 0x121a0e4c3e70391)) (q (w 0xf8c20c448787ce 0x106e1f1841a8833 0x111a224c3e50891 0xf9c241444787ca) (w 0x4ce06881328907 0x99223ac3df08e9 0x92c14442658492 0xa1e12582868513))) (q (q (w 0x104209ac0d10269 0xf7c23b441187b6 0x3de06780f688ef 0x4c217ec24d05f9) (w 0x33c07d413181a2 0x3e606780f881f7 0xf2a131c24904c5 0x3541e443cb81aa)) (q (w 0x35606a83cc8793 0x67a1e6c0391045 0xec410419f81a6 0x4ae068812a9037) (w 0x2410c3a710b9 0x12ec00044b98972 0x12ee26880d68003 0x35a268c4d301ad)))) (q (q (q (w 0x135c06b44d389aa 0x35e26c80d689ab 0x9420dec4f90379 0x16bc25342518a46) (w 0x13362d084cc894f 0x133a0dec5a10379 0x16742ad44cf8a3e 0x13662ce852a89af)) (q (w 0x1372264c59d0991 0x167427044dd8b3a 0x138e2cf84e289c3 0x942268c59f09a1) (w 0x164c26942518b3e 0x13e62c9852489a7 0x14ba26ac57909a9 0x153425c451f8a9a))) (q (q (w 0x148e2a685268973 0xf2a000c5110001 0x93c1e443cb849e 0x35612780d48793) (w 0xf221e5c3d90795 0xf6406a43c987b2 0xf561f083d481ab 0x2162241c3190905)) (q (w 0x90a033c0670c66 0x1bfc2894511844e 0x149e07381e28a4b 0x20f2149c29306d9) (w 0xc64236452b862e 0x9ac3cf431988d2 0x2640e580528a5f 0x14941234097812e))))) (q (q (q (q (w 0x67e0fc819e8397 0x1c6a2a6c1911055 0x97c15d455b8322 0x164e28e82428af3) (w 0xcaa2cec5250485 0xd6617d83590af2 0x10dc2bcc15b0891 0x1686297862a8b3f)) (q (w 0x16722d7c2ff1091 0x31c2a0471b844e 0x20ae17d832c9047 0x130612384c108a5) (w 0x1e4241ec63301c9 0xa144224859816a 0x9960038264908b 0x217616a82bd0dba))) (q (q (w 0xcb2438c2d510ed 0xe5c12e487f80ba 0xbec1ad4881872a 0x1b741f5844c9107) (w 0x14ec2bd842310ba 0x169c2d686ff0ada 0x10e40218637050a 0x14b413240438676)) (q (w 0xeb412882bd0576 0x2ec12143eb8676 0x22162d185d690bb 0x18ec43883b5067e) (w 0x2ec442488785aa 0x90a444c3b7110b 0x11cc0fa845b0362 0x1ccc0c2818701ae)))) (q (q (q (w 0xcec1d783590a46 0xdd41b988890666 0x14ec37f82d5110e 0x129c28e85ad0e9e) (w 0x184431d875b0b0e 0x1cca1acc6310c52 0x17d42eb80cb0db6 0xed41db8377067e)) (q (w 0xbec19540cb815e 0x1b741ad825f075f 0x222e08680d6910f 0xfea446c3070655) (w 0x168c1da488f84d2 0xcfc2eb82d50e0e 0x17419745a38c76 0xaf413282ba9123))) (q (q (w 0x224e442884284cb 0xf3c2cc45a38b46 0xa1437a8636912b 0x101c31a83eb04d2) (w 0x14ec3d9844d080a 0xeb402185ad03e2 0x18c419d82510a5a 0x10e41b983750c52)) (q (w 0x225e17d887e8087 0x10c244cc05d0149 0xa1431b889b879e 0x18c431a83eb0506) (w 0x22761b983750c52 0x225c1b080711131 0x1b6414282bd004e 0x101c226845302a6)))))))) (q (q (q (q (q (q (q (w 0x1d3c3d980cb113a 0x7c437f85450a76 0xeb419985a70b5a 0x13e42ba833f0bae) (w 0xdd431486310676 0xd6431c804306e6 0x11d2021c5a30c76 0x2222065c4990372)) (q (w 0x6e616a85ad0e9e 0xc0423340438086 0x32c249435988fe 0x124e02f832e8197) (w 0x79c431810103c5 0x8e411b8243107a 0x117c43e41018442 0x218e0fc80d68b47))) (q (q (w 0x2a4444c01b06d9 0x13e42a5837a9133 0x115c02682fc86f7 0x1fc1b6404d88b2) (w 0x152e182884885fb 0x14cc144489d86e2 0xcd419d84f907d6 0xde417e85f48513)) (q (w 0x18c420e829b0512 0xa261b8862d0c52 0xa0c17ec08306d9 0xdc4314863107d6) (w 0xde62d6853b066a 0x138c06b81970261 0x14b428f814908b6 0x109c17d848b081e)))) (q (q (q (w 0x2124226845104ca 0x18dc1bc82a70542 0xcec30886310512 0x15b43ad8587075a) (w 0x1ecc2d6853b0b4e 0xdc431d81b903e2 0x1592098c0430c5a 0x101c2268453054e)) (q (w 0x18a4318841d032f 0x97c19742898c76 0xa9c150842286f3 0x114c21e888a8543) (w 0x11cc24583f1089a 0x148c25b853f009a 0xa2431b83c70542 0x161c2b687b30262))) (q (q (w 0x1d6c2d381f11006 0x10c30886290c62 0x6e41d683350676 0xdc42a586390c76) (w 0x15a2021c0430c5a 0x9a4195404d897a 0x6e63a883b28263 0x22141da42898486)) (q (w 0x108e2d6874f07d7 0xdb2021c2d50086 0x9e41fe44278536 0x128c10d42798806) (w 0x89c42c44e388d6 0x8740e081aa89f3 0x11a229fc21f0a3f 0x872240c481034a))))) (q (q (q (q (w 0x144c123456980fa 0x220e141888290b3 0x222e12a82691119 0x164244fc1a70f15) (w 0x16ac31748a1897a 0xacc2bc40438086 0x4ca2bcc431086e 0x109a099c4d309ca)) (q (w 0xb543c644278106 0x1ec060889889cb 0x229616a83b49147 0x7940f181bf0359) (w 0x10e43a8042914f 0x22a61348351065d 0x2b419780270df5 0x1c8618a87208df7))) (q (q (w 0x22ae1a8834704b9 0x1b8a209c413111d 0x214a371c31d055e 0x6ac10c48538522) (w 0x12160e68484911f 0x20f2261c4c306b9 0xed211bc2370472 0x13fc44342398aaa)) (q (w 0xabc12e483d8a6a 0x22b60d3821a910f 0x22be23e81a508d5 0x22c601a80c10151) (w 0xb32459c26b07f5 0x6cc23b48b58532 0x20d9c45708ba 0x14c422e8627033a)))) (q (q (q (w 0xcbc13182fb00be 0x97c137800b0656 0x184431483ef07e2 0x7360e6821a8003) (w 0x115e12a82671119 0x168218fc299063d 0xc43db45318086 0x21da2d0c26b111a)) (q (w 0x10c31585a10666 0x14c63178531059e 0x18ac29882991009 0xc7c31545318086) (w 0xfaa313c3d30086 0x16b43a78627059e 0x20121f5c62f0a62 0x10c31582950076))) (q (q (w 0x221411c453187d6 0x10e431a8407089a 0xf4c218831f059e 0x18bc1f582950a62) (w 0x10c31588750c76 0xa54404836c8473 0xfae14b8758863f 0x22cc297827f0e39)) (q (w 0xeca298c63304d6 0x14c431545978b2e 0x8e41ea88750086 0x2c29682628a63) (w 0xb6c23883f104a2 0x157c2d2840705be 0x18d402186290c62 0xcc2313c75b1006)))))) (q (q (q (q (q (w 0x524212488585f6 0x43c06b843d089e 0x11cc24c83f10a46 0x101c16f82db08e2) (w 0x184431486310b4a 0x1bfc2ca857b078e 0x169c2b6875b1006 0x189c1d845a58c6a)) (q (w 0x14b2313c6ff0a9e 0x101c000425184a2 0x161c40186350086 0xcfc2eb83330eb6) (w 0x14c431a83c70c4e 0x18ec31782390c6e 0xe6a000c63910ea 0x61c25e423984aa))) (q (q (w 0x41c0f1452d830a 0xc414182c88a63 0x223612f83ee8c4f 0x13ea45bc2cf0a5d) (w 0xaac40748b980c2 0x22f6030884e9177 0xb22449c8930c5d 0x230601888bf8532)) (q (w 0x20b223dc47b08cd 0x18ea38cc1a70e32 0x189c1ad482d90ea 0xb8c2db887f05f6) (w 0x16b42a38423059e 0x18ac199833f0bae 0x1fac2a544238086 0x18b22a5c6330daa)))) (q (q (q (w 0x20b431e854b0846 0x10c31588930666 0x22ca000c0010c5e 0x2a2211c56308be) (w 0x1e7a2a5c2cd003e 0x148c2c7462784ce 0xbae17586da8f3f 0xc1a3f5c4a90c75)) (q (w 0x22dc1db482d862a 0x224e254871c90eb 0x18bc37f854f10e9 0x1faa43ac0430c56) (w 0x18da2d2c62f0b4a 0xb3c2db85a51182 0x1bfc2a783b7073e 0x10c315862f0c7a))) (q (q (w 0x22d22d2c63910ea 0xccc135852f0b42 0xeb419d81968b43 0x18d437f857b0fd6) (w 0x18a4318841d0b42 0x4317862d06e6 0x224a2d0c0430c56 0xccc319826b1116)) (q (w 0x18f42af87ea8b6f 0x6ca3f5c635078e 0x2c1f88407075e 0x148c26c858f04c6) (w 0x1fac12f826f096e 0xdcc1ba86290c62 0xccc021862f0002 0x200c2d38585078e))))) (q (q (q (q (w 0xf542db86350eb6 0x18ac2d285a10c6e 0x18b431c863d0086 0xfec140871c8367) (w 0x12de00b82cc875f 0x41b882950e5d 0x1686021862b04d6 0x97414584b7071d)) (q (w 0x22cc297827f0b5e 0x18cc13585a107aa 0x18f40d9800106e2 0x1cea145c0430c56) (w 0xc7c429825d00ba 0x10c31583710c66 0x157c12f8730863f 0x175c18f8637078e))) (q (q (w 0x12a431d833f0b5e 0x10c315863906e2 0xf4c31a863d0366 0x42d2862f0516) (w 0xac415687588367 0x11940918237094a 0x94c12c871d10fa 0x48e13584a90c66)) (q (w 0x10e412e82eb08a1 0x40445e84a50602 0x15642a9851d0f66 0x48c29782cf076e) (w 0xddc2fa83710c66 0x18ec31780010c5a 0x10c31581b30952 0x168c38e41018c7a)))) (q (q (q (w 0x9f413f84228247 0x40423f81230a5e 0x6cc13584a90c66 0x406021862b0c7a) (w 0xedc24c844b048d 0x1bfc3a786ef0a26 0x1f24091c5ad0eb6 0x12a431d862f0202)) (q (w 0x1742eb41018c7a 0x404199833f065e 0x18bc021862b04d6 0x40631e84a90c76) (w 0x148c2c787010195 0x18c438383b705be 0xdd40d984550c52 0x18bc000862d06e6))) (q (q (w 0x18ec0808635080e 0x125211bc63d0952 0x7d4121828b8376 0x1ccc0c28187097a) (w 0x1d6c37f86ef0a26 0xdd41d6833b0a52 0x18d411b840706e6 0x18b4254863b0202)) (q (w 0x18bc30886290c62 0x2080c63d0002 0x40608081b3113a 0x22420d9c55508a5) (w 0xbae13582378dee 0xddc2fa80771161 0x10c315862f0002 0x18bc316810110f2))))))) (q (q (q (q (q (q (w 0x2d445185f48087 0x41b881010086 0x40431788790c5e 0xd2c1c540018b56) (w 0x40602d80aa8087 0x4d218fc07306b9 0x2a21c5c4bb09c2 0x2184322438f80ee)) (q (w 0x108e03b80830bee 0xdb414b886b0c85 0x87223fc42306e2 0x11fc42144b78942) (w 0x16e4383839e88ff 0x3042dc4553805a 0x153c1bb839f0bee 0x154c05486ff1086))) (q (q (w 0x108e211847f0c8a 0x20c14b87890159 0x1fbc3e683a50c8a 0x108e211847f8756) (w 0x1422a9c13f0439 0x19418881b7008e 0x22c1ae811102a2 0x13fc1218245011a)) (q (w 0x15642a7851d099e 0x225c1ae4051844e 0x23616a864280cb 0x1441da82cf1012) (w 0x18fc32283770846 0x1dc04080830bee 0x11fc324861300e2 0xc46016838e82a3)))) (q (q (q (w 0x2f405a85b90bee 0x7ec329447f815e 0x15562558654899f 0x1bec2afc05d0bb1) (w 0x108c29a8333067e 0x195425486530e66 0x5fc00b87ef08fe 0x191c01d864305ae)) (q (w 0x163e01685b90aaa 0x19522d0c141043d 0x163c3a545a38952 0x169611382448b1f) (w 0x157e329833f0abd 0x10da0a8c47f02a1 0x1554323447f879e 0x51410f415182a2))) (q (q (w 0x12a42af84228b5f 0x2a405780ad0caa 0x1554323858f02a2 0xcfc0fd828882a3) (w 0x5ec0be84ba8513 0xe441c6825c82f7 0x88c0f982428847 0x15560e0821e83e7)) (q (w 0x192c072455f843a 0x16de11a821c8b1f 0x175e08b810902ed 0x3fc1fe46118286) (w 0x18c606180a88c27 0x32a31bc03f0595 0xf3c2cf40cb8f3e 0x11f4234459f9136))))) (q (q (q (q (w 0x3fc0b841a5834a 0x1de41aa85e281ff 0x1dcc1b5447d83da 0x1b8c00b83688c93) (w 0xb1e14b82c7059a 0x126a1b4c2af05f1 0x134c29946e388de 0x1c063eb83f48a67)) (q (w 0x912383c4f302d5 0x1cc6113872f8e82 0x1d060578179107d 0x1fa23a5c0830f7d) (w 0x70411d479f83da 0x1e7a0aec15d0f93 0x2bc02b8601044e 0x178c03087cd0152))) (q (q (w 0xe43a580ad00ba 0x1da428986f28faf 0x170c0f681d50fd3 0x2bc02b87d70182) (w 0x178c03087cd0152 0xe43a580ad00ba 0xdac24e87d08faf 0x66c353830508d6)) (q (w 0x1843e687d70322 0xe43a580ad0f7e 0x1e7e0c8879e8faf 0x1fae10e821f0442) (w 0x178c3eb865d0f26 0x18402e80af0f9a 0x1d2c05680a900ae 0x87a3ebc03902ca)))) (q (q (q (w 0x191c3c985e30f3e 0x15c04e806100ba 0x2b23cfc0af02ca 0xe43cf87ef8102) (w 0x1fbc32e479f8cba 0x2743c9821c8fdf 0x197401c81650fde 0x1dae0f6876a8f27)) (q (w 0x1e4e3cf82210f25 0x2a23cfc76d048d 0x20fe32e87ef8102 0x221a3c9c0390f26) (w 0x9d41b7836d062e 0x20c412881110a7 0x21863eb86a1052e 0x11b423381c30351))) (q (q (w 0x21e600e85d690eb 0x33437481fd03c1 0x1043a087250322 0x20940b9825f02f2) (w 0x202400f801d059e 0x2b403880ab0f26 0x1fd430080390fae 0x7c402472590c2)) (q (w 0x2184392887890c3 0xe43eb80e7015a 0x1c9601c80ad00ee 0x5da430c1fd0199) (w 0xe40568725003a 0x1c86390832e8e4b 0x11b4353487d8596 0x1da40ea81910336)))))) (q (q (q (q (q (w 0xf440f682470a26 0x2094057826b0652 0x5e400e80210152 0x15c0ba8177079a) (w 0x184323805d0bc6 0xe43eb87930e4a 0x7b43f481d6910f 0x2a445880af0b86)) (q (w 0x1742f1805700ee 0x1f5c39280610c8e 0x1fa644380e70072 0x7b43b6c76d0485) (w 0x15c0578893844e 0x184323805d0bc6 0x180444380e70e4a 0x175a3c9c7930fd2))) (q (q (w 0x7c00e882504d6 0x1843c987e98152 0x1c9601c87d70e4a 0x1efc3c9c0830151) (w 0x9b2443c0390faf 0x226e198832d04ee 0xc1423381c308d9 0x22740d4846c913b)) (q (w 0x4fc29f489d860a 0x1743b585de9147 0x5e400e80ad00ae 0x1c941d3817502ee) (w 0x66c01c8887015e 0x21445148b18f96 0x1c941d388b10cb2 0x5da458c1cf0f7e)))) (q (q (q (w 0x22c4400801b0042 0x224c2fe48b18f7e 0x5ca45ac0af0182 0x84289824702f2) (w 0xe240eb836d0ed2 0x221c05780cd03da 0x177c02b88b101ce 0x1d2c01c80ad00ba)) (q (w 0x1a3c3df8725074e 0x1742ef8659116a 0x39c01c80ad00ae 0xe9c443874b1162) (w 0x4fc3f548b18e4a 0x15c02e85df1162 0xe9c3a58039015a 0x221e44380af0e4a))) (q (q (w 0x1d2c458c03909e9 0x78a443c8870f9a 0x15843b648b58206 0x2b4194836e8edb) (w 0x221c14b8825007e 0x7c05648bd8106 0x1d02461c887007e 0x20432d80710322)) (q (w 0x2ac0b980770bfe 0x221c01f80ad003a 0x1d0639283a5117a 0x91c28986e70f51) (w 0x7840f388610d36 0x39c0bc80410e82 0x740bb85d702e6 0x97c39a826b00ee))))) (q (q (q (q (w 0x2bc46188251022 0x22f401f80ab015a 0x1d064438725074a 0xb2413580210bad) (w 0x11b434c48618596 0x15c3b581910336 0x196c322805d0bc2 0xca40a183d1027e)) (q (w 0x1842eb8021104a 0x22f43a08887007e 0x5e40578725074a 0x23160f6879e9187) (w 0x2094010817701ce 0xfc0bc88c304d6 0x191402e85e100ae 0xe9445e874100c2))) (q (q (w 0x230e05788870e4a 0x1c061e3870103b1 0x6a423686990336 0xca408483d101b6) (w 0x209412f873504d6 0x39c0a180210d2e 0x1ec40ba81730cb6 0x191402b803f1186)) (q (w 0xe9445e874100c2 0x1843f488870e4a 0x426443803f0e82 0x9ac236c03b0a95) (w 0x46c082454b8f7e 0x2aa392c3fb0806 0x178402e87418ebe 0x224c2ff47b183da)))) (q (q (q (w 0x2042f080770cb6 0x2ac054805700ba 0x2ec2f0475d8eba 0x1d0402e875d0fd3) (w 0x18b434880f10f62 0x1d762a587f50212 0x19123a0c0610e81 0x224a3a0c7410eba)) (q (w 0x1dc07886010162 0x17403085e30c8e 0x2ac054883f00ae 0x1d041d2862f0ebe) (w 0x152e2a587f50212 0x1d0611380b30489 0x1bca23ec47d0c8d 0x1d8c054475d816e))) (q (q (w 0x1d7e2a580830572 0x2dc3e587d90ed5 0x642e1880102fe 0x1f342f1802d0036) (w 0x29c02b806100ba 0x152c3af87d70e96 0x11223afc1090c5e 0x87c32c47638566)) (q (w 0x29a3d8c1910336 0x5fc3b547d78e96 0x200405c87cb0f62 0xb400d80190b7e) (w 0x18402e81510bbe 0x18ac3a587d700ae 0x1d7c1d3854b0212 0x100e13584028173))))))))) (q (q (q (q (q (q (q (q (w 0xb2205cc03b0171 0x152a3afc2cd10a6 0x1c9205cc0b90f26 0xf1c259454b84d6) (w 0x1a5a259c0f1025e 0xe9431684b3086e 0x6b40f044b38212 0x229c08380db0232)) (q (w 0xf4c25986450f63 0xb3412f873504d6 0x196c00f801d00e2 0x2740418081074a) (w 0x12ce22a81090172 0x1d843ebc18102d1 0xe94084862d0a12 0x142411382128a13))) (q (q (w 0x18b40388697025e 0x1a6a109c109074a 0xc04203832d068e 0x10e4158825d0e0a) (w 0xac621b8435078a 0x97c39a80f10426 0x202416682cf0e76 0x18b400f801d0ece)) (q (w 0xe9432d80770bfe 0x42405c809d0106 0xb3c15845098102 0x79c28242b18e76) (w 0x39c0f281e30322 0x97c39a82b10426 0x1c40578809059a 0x17fc00f801d0ece)))) (q (q (q (w 0x1914040865b00ee 0x2e404e80830a12 0xe942598699074a 0x6042d242138106) (w 0x64410a870d0a26 0x180403880af104e 0x18bc09783e900ee 0x27404082130cba)) (q (w 0x18ba158c1090172 0x1252259c1090302 0x11e435487770dd2 0x1a9c355846908de) (w 0x1bbc10a81910faa 0x5a427584ed0a86 0xf44158864701e2 0x18bc038841d025e))) (q (q (w 0x12cc08480810cba 0x2132158c3e90426 0x10d41e284390e16 0xb34167825f086e) (w 0x7415886a51012 0x20143fa8213003e 0x12ea109c083003e 0x94413142b189c2)) (q (w 0x60446242518492 0xb24133836884c7 0x13d40a84369859a 0x161422d44798426) (w 0x60e0c1819888b7 0x66610982970f11 0x98a259c4f302d1 0x3c405c8057015e))))) (q (q (q (q (w 0xe942f0426388f2 0xe9431644798bc6 0x11e413184e18c5e 0x66602e81090332) (w 0x2b2131c19b03a5 0x1aba0ccc2130332 0x13ae1f083e31166 0x131a276c2971009)) (q (w 0x155c331818103da 0x15c05782cd0652 0x1742f486350c9a 0x13d427682971002) (w 0x2e40cc80ad0212 0x2bc3f544c78426 0x14160c0879a89db 0x4bc21485730a3a))) (q (q (w 0xa0c05784ed0fe6 0xb2c15482eb08f2 0x8405c805709d6 0x1c9414c87f7078a) (w 0x424135821309ea 0x66426387f5100a 0x191c1d2864485d7 0x138608484e088f3)) (q (w 0x13841758721109d 0x9ac40282cb08f2 0x66427584c70fea 0x213a0ccc21309ea) (w 0x84e135880510fa 0xbae34283a70d41 0x1f3c3fd87030fc1 0x131e254868e88f3)))) (q (q (q (w 0x13860cc874b0159 0x97419982690da9 0x11ac2378321092e 0x1f3c3fd81d50322) (w 0x1843e6805705d6 0x6643df881306d6 0x142605c84e1013a 0xc84235873f0935)) (q (w 0x1b541fb826904ba 0x76c37785091156 0xf4421485730ade 0x184175889d078a) (w 0x81c141881306d6 0x20d40848837025e 0x2e404e836f0536 0x14260cc87bf09c2))) (q (q (w 0x150e2ef83a70bc5 0x9a42b7c6490fa1 0x138405c809d0f7e 0x66417588ab0656) (w 0x1fe407887008ae7 0x22ac195825f0ae6 0x15c1758109106e 0x1843e687cb0336)) (q (w 0x1efa2b9c19909c2 0x1c922b7c2eb0ade 0xf1c3fc856f04d2 0x75428085710852) (w 0xf540cd85730ff6 0x20dc09785090f96 0x1843e680570212 0xa6c41a82831026)))))) (q (q (q (q (q (w 0x138405c809d06de 0x1fc2284c1990f7e 0xdbc010850909da 0x2e404e80570f7e) (w 0x1742a180610f9a 0x1622276c19909c2 0x1c943fc450981e2 0x142641a83d50a12)) (q (w 0x6ac0e0821d028a 0x15c08488370322 0x1843e680b9013a 0x1f2c270832905f6) (w 0x6643df84ed060a 0x1da428982428357 0x70611080b9015e 0x1dcc117841701c9))) (q (q (w 0x75c07383ff0fa2 0xbac3df87fb0382 0x12162518484882f 0x105c0e087d30ff1) (w 0x70608488370ff6 0x36c0e284190935 0x94c0e087250476 0x24424284a10746)) (q (w 0x8409d83d506da 0x6ac10f821b028a 0x2e404e80570212 0xca419280610f9a) (w 0x13b418282ff09c2 0x14220d5c1990f7e 0x42441b836d0536 0xbec05c809d00ae)))) (q (q (q (w 0x6ac3f8819b0652 0x1efc27683050f96 0x66427080610f9a 0x56c0b180228383) (w 0x1fe41e388348047 0x1f4424f87250862 0x13f42c2845d078a 0x15c08487fb03aa)) (q (w 0x1fc40cd832905f6 0x1f3418287cb0356 0x7041b184e100c2 0x56e0cc87bf09da) (w 0x6640ad84a90fa1 0x58e2bc836c82b7 0xde20ccc1610891 0x11e41f981ab8666))) (q (q (w 0x74c2808715080e 0x1fe407887cf0ff6 0x1ec43e6819b106e 0x226c18287cb0212) (w 0x1efc0ad80b90142 0x4263e884a90fe2 0x6c00c84b706d9 0x1f440ad80b9013e)) (q (w 0x332084c1090f7e 0xe1c1c48269046e 0x42417587d10ee6 0x2e404f836d005a) (w 0x27e0ad801b0f7e 0x27a05cc73b0c4d 0x10da04fc15b0076 0x114a084c433055a))))) (q (q (q (q (w 0xa44403415b85b2 0x8ee18284668383 0x872156c2d50579 0x66608484330332) (w 0xbae13e827f0935 0x3921b1c7ed094d 0x5c0b943798d6e 0xc1a20bc21d070f)) (q (w 0x72220cc365062e 0x223a0e4c4690632 0x110c21944318466 0x4dc2bf821c8887) (w 0x11e61bb860e826f 0x174a242c0c70155 0x1782251c60d067e 0x17e225bc69b067e))) (q (q (w 0xaea270c65d06ee 0x20405342bb850a 0x13f604084f489db 0x2b2280c0850439) (w 0x1a72284c0610032 0x6410e447988f2 0x20022a1c0810152 0x8bc10c456f8036)) (q (w 0x94c12a83a08433 0x162623c86aa8ae7 0x4fc2d2c02f02e5 0xbbc178825c8c5f) (w 0xbd412982f685df 0xbd6203844e85e3 0x27c21542f78302 0xa141af46358756)))) (q (q (q (w 0xa0413b86f48c93 0x7260e481e08d2f 0x72a380c1650e49 0x7c2381c0bb03da) (w 0x106a382c3c70e2e 0x118c0d6470b84fe 0x96417941c38386 0xa14366446384aa)) (q (w 0x5c600c81708e2f 0x5d2390c03d10c1 0xe43d7417182e2 0x1cfe1f1887a8e6b) (w 0x16623a5c3bb1035 0xd4422b45998f5a 0xab61d382ac86a3 0x21c222bc3a71149))) (q (q (w 0xea44224767874e 0xa2605d82888ee7 0x1bb2028c07300a1 0x121c2344777844e) (w 0xdc41b543198632 0x121e0aa871088d3 0x1c423c4c3c707e1 0x17423cdc43d0876)) (q (w 0x1f923d7c68f05ae 0x741c347bf87ca 0xff413c841a870f 0x1b1c20386d28837) (w 0x1f3601c838e8f97 0x3da3e7c05b014d 0x13420840f789be 0x137e40484f4809b))))))) (q (q (q (q (q (q (w 0x1f462e182d90d01 0x11223e9c0330e6d 0x1b3a084c4330212 0x1b2a3eac6c3080e) (w 0x3923ecc6c1080e 0xa1421447eb8d76 0x165e2cb84988fdb 0x205a3f8c05f03c1)) (q (w 0xce412847f38722 0x1fde1f080e48feb 0x143a3fcc1a301c9 0x101c24a450f89aa) (w 0x201e0a084168ff7 0x14a22abc29b0aad 0x9dc407481b8a5a 0x10ca407c32d0662))) (q (q (w 0x75241ac10902be 0x8bc10d48378336 0x7360e68580907f 0x27a422c74b013d) (w 0xe042f8484d8776 0x2116422809f1052 0x190a427c5e701c9 0x1a42429c68701e2)) (q (w 0x210a430c681050a 0x27c32e85db067e 0x21ee03080aa90e3 0x39243ec6a101c9) (w 0x1d5415e48878d5e 0x12cc253488f82d6 0x194c07886c48967 0x204c407836a9127)))) (q (q (q (w 0x9f436a4813860a 0x11bc2a6427d84ea 0x200c24a873907e2 0x110a2a6c6ef097e) (w 0x604122413d827a 0x72e0f781ca8887 0x81236ac1a708d5 0x76c39c420581be)) (q (w 0x22f62968590914b 0x212a461c13502d1 0x16040d38319028a 0x212e19d88668b03) (w 0x5a40b5800501f5 0x219e00480f881f7 0x40c20d811f02e1 0x137407d441b8e8a))) (q (q (w 0xcc05440fb8976 0x10fe153843e918f 0x1f74464c14302e5 0x3f401c81769197) (w 0x233e0c4815a919b 0xc7a468c2db1035 0xc2c23b48d386ee 0x235626e84ba88ef)) (q (w 0xec246bc3770f19 0x4bc1b143b18676 0x2366289824086c7 0x11de22c847708b9) (w 0x12f426b85910792 0x4a40b448db8976 0x1f7400e875e8253 0x57c21a475f886e))))) (q (q (q (q (w 0x40c0b848dd82ae 0x1264187847491bf 0x16c2424475892a 0x238e0f785f691c3) (w 0x2472c13f0ad1 0x9c073816702ea 0x143c115416782f2 0x143e01e81168457)) (q (w 0x16fa222c4450869 0x1762473c2e305aa 0x1bb2267c561099e 0x8bc43e45d98302) (w 0x3c4277422f8466 0x1ade3d686b689df 0x23a62e781ef0b71 0x115a475c29b0869))) (q (q (w 0x1cb2476c2d50366 0x90a3a8c4570ea2 0x8a425e48ef8452 0x17f2478c2430a52) (w 0x78a479c67f00e6 0x5b412380e703ce 0x23de3d9844e91eb 0x1e342a2829f06bd)) (q (w 0x1cb214fc3750b4e 0x1fe441f435f8a4a 0xdd438847f981ca 0x1f1e3e386ca907f) (w 0x141a47cc1810395 0x15c1c248fb8336 0x2f42d948fd8322 0xb4c1d848ff816a)))) (q (q (q (w 0x238e471860c8763 0x240632181ef0d19 0x163e2c781ef0fd5 0x17f2051c0770145) (w 0x2d43bb47eb816a 0x1d603a84b89207 0x1e220abc15701c9 0x1fec334490581e2)) (q (w 0x4bc36549078cc6 0x77c34449098cd2 0x39c092490b8cb2 0x177c19f868c824b) (w 0x243e34980e4921b 0x16c2488c33f0cd1 0x171c0724913867e 0x244648885da922b))) (q (q (w 0xecc1da82d51219 0x2641918052922f 0xc4c0654095812a 0xc4e1e785808197) (w 0x1b32191c7b50869 0x222a2c0c66b025e 0xebc38e870b07d6 0xfa413584eb1166)) (q (w 0xfae12f8884875f 0x17f2385c26b065d 0x110238ec67f06ee 0x9ac3914441880e) (w 0x1386270865a910b 0x165416d82df0195 0x1bfc38488430ede 0x18405340cb880e)))))) (q (q (q (q (q (w 0x246617185b29117 0x29a3bec0770ef9 0xec45f491b80ee 0x1e4e0168792923b) (w 0x84a48fc02d10f5 0x21c433442138076 0x20c3d688129243 0x1bc40534923860a)) (q (w 0xaea492c0610de3 0xe9446942bb8752 0xc460608310874b 0x212a0d1c1a30399) (w 0xf6c02641cd874e 0x10fe1ee843e809b 0xec2069c0d30325 0xea43244193874e))) (q (q (w 0x17041bb85b2874f 0x16ec16c86588763 0x212e039860e8c93 0x1972084c1610211) (w 0x9422cbc6690b2e 0x1c42128c3f10016 0x1802469c40b0812 0x46c1d744a38946)) (q (w 0x97208dc8b30806 0xccc41541318262 0x21242958598875f 0xddc34d482b860a) (w 0x24a607387a8924f 0x6f2495c073074d 0xa14447404f809e 0xa6419188be837b)))) (q (q (q (w 0x232601788c88647 0xc62496c0bb0bb5 0x69c43283d10346 0x1ed218cc0810347) (w 0x5cc21a82c902be 0x57e0a18299007a 0x2bc02d80390155 0x68e03e81a28f6b)) (q (w 0x239c432c03310a9 0x24c616a82ba925f 0x1fe2499c3ab095d 0x223249ac21d0466) (w 0x4ec3fc488d8dce 0x8842ec47f9926a 0x642db80cc926b 0xeac05680a7005a))) (q (q (w 0x16de49980610102 0x12ca499c2350a85 0x149e10e81270a4e 0xd7a49bc6ff0e65) (w 0x24d40c0852703ce 0x2042db800100be 0x2bc3e785b686bf 0x24da1afc08106be)) (q (w 0xb401d88e70db6 0x11543d84527815a 0x7d41ee84868b6f 0xb6c36f86e103f2) (w 0x1ccc401872d05ee 0x1d6c2ec85130af6 0x121e20381810dfe 0x149a49ac181126d))))) (q (q (q (q (w 0x1f042d8452780c2 0x2bc05e80bb0f9e 0x11c43b745278a4e 0x121c1ee83350196) (w 0x200c16f82f70dbe 0x1bfc3ad87270af6 0x176217bc4070302 0x218c39644718f4e)) (q (w 0x88c1b982df0a46 0x1c2414f8513044a 0x1a5437f85d91086 0x1ab433a861d00e2) (w 0x429382f70cc6 0x1fc238448786be 0xd7c29382f7090e 0x130c34a407f8002))) (q (q (w 0x644241823b042a 0x1b0441387b1025e 0x1a1c17d88c107a2 0xb5438783ad065a) (w 0x1bac49a805f059e 0xbdc331807f0666 0x149c03880010756 0x16c2e9407f86be)) (q (w 0x2d405780ab00ee 0x149c00b807f0176 0x210a10ac8b100ff 0x181a17bc86b0e3a) (w 0x39c0bc87a91206 0x8412f817702e6 0x138401e82c90596 0x1d6c40183ab05ee)))) (q (q (q (w 0xbde38482cf1086 0x6ec1afc8bd08e9 0x79c24a8243048e 0xf6445381e308aa) (w 0x1b843d4887301ce 0x144c2ca8803080e 0xed21d6c6ff0eb6 0x3141bb870f00a2)) (q (w 0x198c37586070d2a 0x97c1d6861d0d5a 0xccc03080ab065e 0x20403b808305ee) (w 0x85403f80170756 0xbde11a88e480a3 0x1dc05a80bb0ba5 0x14403f82150f6a))) (q (q (w 0x85646e818e80ff 0x109423b843d1141 0x51436786cb078e 0x6d40c881a7024e) (w 0x884396821b043a 0x1764289856d0b0a 0x1ae431186ff0b4e 0x1aec36987f90216)) (q (w 0x20fa085c63b0d8a 0x1e34186840b0812 0x153c171839f08a6 0x1f021d6c6ff0af6) (w 0x1a6c1d685cf0182 0x89435c867b0c46 0x240c30685d90446 0xeb631d81810cd2)))))))) (q (q (q (q (q (q (q (w 0x1b7421483ed0965 0xa6c34686cb0f8e 0xe241b68283052e 0x14ec2b6860d075a) (w 0x6042d685a71206 0x1b1436986690c76 0x1b4a085c07f0216 0xbc0b780fd0ff2)) (q (w 0x1bb40bc81890b9e 0x1fc35d821d0442 0x206a07ec10b027e 0x141c16f8309035e) (w 0xe941218843053e 0xddc481807311ae 0x151c37f8513044e 0xf427a416f8b5a))) (q (q (w 0xdcc469410b8216 0xb5422b845306ea 0x894111810b0d1a 0x1ae433d86230dda) (w 0x1b1437f857b0a9e 0x1fc34d80fd0cd2 0xa7e18885ce835f 0x5bc30681af0312)) (q (w 0x1ae433d86230d36 0x3f603f80fd0cd2 0xdc41b6801b09e9 0x3f4085868d08ae) (w 0x3f603f86ff0a9e 0x151c42183af06b9 0x3f403880610b5a 0x1832085c07f0d36)))) (q (q (q (w 0x1a6c085837700ee 0x3f4041807f01fa 0x2f414f860c81fb 0x1fe03f80fd016a) (w 0x1ee207ec0bf0f9d 0xc54436410b8a4a 0x6be44d830704aa 0x50c3ee883502e5)) (q (w 0x9b613d826c853f 0x247a184c061035d 0x2ec2d843ad8182 0x14ac1cc43af817a) (w 0x11c6284850087db 0x142c121855b0421 0x30c05544838a36 0x1256255809e890f))) (q (q (w 0x1262261c7a50ee9 0x1b9c37783ef0fea 0xb7417085130a2e 0x101c0c484c10de6) (w 0xea434342dd83f6 0x20c27d42e18d2a 0x1254256882a89c3 0x1841964501813e)) (q (w 0x14041e8880d102e 0x140618287ad013e 0xd341a283250b31 0x101c0fd84c0869b) (w 0x1d9418087fc8a13 0xec26f450b85ca 0x14961e0809e89bf 0x18401d80ab09be))))) (q (q (q (q (w 0x130c324850889bf 0x7405788291082 0x121439b807100ee 0x1eac25584f50156) (w 0x1a3a261c09f095a 0x14643d985d102b6 0x31c41481fb048e 0x5c36d80a7015e)) (q (w 0x101c261802d0072 0x72418c87ab0322 0xb8404f84ab095a 0x56e28084df00c2) (w 0x23340b9801f0429 0xe43e987950286 0x56c1e88465104e 0x137c030889b013e))) (q (q (w 0x726161836682b7 0x5c210ac6bf04b9 0x222405642c381ce 0xc6603082e18106) (w 0x1f2406c82050a61 0x22c43d8882708e2 0x20c05380c70186 0x12540ad809f00c2)) (q (w 0x2042102c09f095a 0x2ac00f87b10782 0x18401d84f509fa 0x1f821b3c15b013e) (w 0x1b9c20383f30356 0x6ae28b86ef0a26 0x56c10283670611 0x816041829282b7)))) (q (q (q (w 0xa4e34e83a90d1d 0x22620b6c18102d9 0x14bc0ad43098106 0xd9e0c0844e82b7) (w 0x20c05383bf0631 0x1e3a18cc09f00c2 0xea627e81a70102 0x11c604f84ab0525)) (q (w 0x158a0adc15b0632 0x13ac3b288170602 0xf040ad431987d2 0x56e04f80610de2) (w 0x1e7a1ffc0e707fd 0x205a261c1ef01e2 0x10f438844df8d7e 0x14061dc809e89fb))) (q (q (w 0x8843d285430cd5 0x149e05985b08a13 0x11c404f820509bd 0x1efa298c09f0956) (w 0x1404298455b87c2 0x56c0f781508a03 0x1144239879a8a63 0x103c20684970f86)) (q (w 0x146426086ef0f66 0x6243ae82d90a2e 0x19f435e85d10d1e 0x2bc36886cd0c4a) (w 0x1ce2206c09f0192 0x39c29180d7032a 0x11441fe843b087a 0x1ecc20287cb081e)))))) (q (q (q (q (q (w 0x144c28c84c10ed2 0x1a3c0c4875d05b2 0x189433e86bd0ba2 0xce41a086d10d9a) (w 0x27c06480af081a 0x27c06385f107aa 0x161604e836a892f 0x54424b83051076)) (q (w 0x14c40ad809f0786 0xd9405344978a02 0xdfc1be821486cb 0x27c255809f092e) (w 0x85424a86d2842b 0x125e2c2832c842b 0x1c4042857d0cd5 0x1b44307825d0382))) (q (q (w 0x56c0a885310d7e 0x125c17f80c3015e 0x140410a809f0786 0x27c1e18497060a) (w 0x156c12e41c18a02 0x27c0e0837f06fa 0x81412e41c1842a 0x27c1e1849705fe)) (q (w 0x70435d880b0d76 0x706280809f092a 0x29a102c05d10c9 0x85602e887f0832) (w 0x16ca0e0c1c108e1 0x20e21bfc0b1016e 0x27c3ac83d1069a 0x130c02b81aa869b)))) (q (q (q (w 0x10660ad87208357 0xb7407a80591189 0x3242f385c70312 0xf5c04f80af018e) (w 0x16aa02cc15b0c96 0xb760ad809f0e42 0x3c40c081ab0e59 0x1b1c0d5c15b02a2)) (q (w 0x31c2b080af0956 0x27c297815b02a2 0x27c25582dd0da6 0x223428942dd8382) (w 0x18f41e3875d0c6e 0x6ac36885f10ba2 0x27c25586c7080e 0x6ae04f84ab0d9a))) (q (q (w 0x140604f874b0785 0x140440b828f0699 0xb7404f84ab0382 0x7bc1bf81aa869b) (w 0x2a20d5c15b02a2 0x6ac3694501903e 0x8544228501006a 0xb7425583c30846)) (q (w 0xf5404f81c10236 0x149c2e941ab869a 0x12ac3e58498842b 0x1d742e84423813e) (w 0x126604f84ab0be2 0xd1405583270e45 0x147424c4327813e 0xf5408d84230b36))))) (q (q (q (q (w 0x108e0ad81510ac2 0x1b1431d80b70e85 0xd421185ef0b9e 0x10642b08327004e) (w 0x46c0d58333069e 0x5440e0834d07aa 0x1afc16e809f02b6 0x70448e809f0956)) (q (w 0x11c40e0c6270357 0x18ec449879e85bb 0x1a3a193c15b0ca6 0x1ecc2e88407119e) (w 0x1b1a1a6c2470a32 0x5dc193863d0986 0x21043cf80e704f2 0x274050836d0042))) (q (q (w 0x133c06480af00ae 0xefc0ad8151018e 0xc1417083d5013e 0x27c1a583bf092e) (w 0xb7424a83bf084e 0x1b1a04ec09f0356 0xca439286d3069a 0x183c36d836f0162)) (q (w 0xf543c980390036 0x211404188190ade 0xe0c0ad805d099e 0xd9419640a1813e) (w 0x91c47b851884f3 0x414200840506fe 0x10d421c844901b2 0x1b6c00c832907a6)))) (q (q (q (w 0x2064400836f0af2 0x20c3c9829b0a42 0x17405084cf108a 0x2741e1838304f2) (w 0x56c04f834b092a 0x70416e81ab04a6 0x213404ec09f095a 0x208c00b80a68143)) (q (w 0xb9418c40d980ba 0x13020d5c09f013a 0x27416781890f96 0x18e0ad8063099e) (w 0x21d20e0c5250139 0x7040ad80a90102 0x205c180832b058a 0x27c04e82e50eca))) (q (q (w 0x1afc23881ab07a2 0x18e05b806284f3 0xf5408d82ed0ba2 0x27404f847104f2) (w 0x27c17284de84f3 0x31c2f842dd813a 0x9e42f842e1813e 0x8dc16288228633)) (q (w 0x11c404e82e50632 0x17403742c5813e 0x3742f38203001e 0x9e417082c501c6) (w 0xba4176815b05ba 0x12ac238809d013e 0xb3c0c1400f813e 0x12b40074183813a))))))) (q (q (q (q (q (q (w 0x202c424400f813e 0x27404f827d060a 0xc240074203801e 0x1db41ff806284f3) (w 0x142411b8057108a 0x9d439d85d10166 0x202c177860f04fe 0xef4157837d0706)) (q (w 0x1954007809d013e 0x8a4027406382b6 0x10ec29484bd032a 0x103c2458451087a) (w 0x145428c84c10f66 0x1d741a081890672 0x183c2f885d1081a 0x2bc06180c70192))) (q (q (w 0x1b3404e82cf013e 0x1b4435e867d0c4a 0x13e0ad865503de 0x13c1ea806304f1) (w 0x1e4a027c2030da6 0x96c179809f0192 0x3c04e804f04ae 0x27a027c09f0956)) (q (w 0x722031c09d0996 0xb9412e881705fe 0x18c04e809f05d2 0x2a2031c04f001e) (w 0x60c319803f10f2 0x22cc35783c700b2 0x1acc2e3823b06f2 0x3841f186bb0c96)))) (q (q (q (w 0x38c1f080dd07ce 0x13c15c82ed00c6 0x3c04e815b013e 0x1c7a007c09f095a) (w 0xf04184404f8536 0x284149809d013e 0x18e040883280b3 0x34a050c1450869)) (q (w 0x3a435686630cea 0x1dac46280f101de 0xc8c0a385f106fe 0x19c36d801d00ae) (w 0x57c05480ab071e 0x56c0a883c10076 0x27c17482ed05ca 0x1640d5800f013a))) (q (q (w 0x20141e987da80cf 0x3c01d82990152 0x16404e809f0782 0x70402c877f00ce) (w 0x27c06380d8801f 0x71c02a400f801e 0x3a02ac06b00de 0x852007c09f0956)) (q (w 0xa40de405986fe 0x1744347869d0b02 0x1a72033c00f0d9a 0x1be366868f074e) (w 0xed204ec84b0d39 0xed204fc00f015e 0x34e00786ab017a 0x51e34080bd0b7d))))) (q (q (q (q (w 0x172a0adc0bd0b81 0x3042e14183817a 0x6ae05d85ea832b 0x223a0dec00f1085) (w 0x28c2dd41c18052 0x71e49680bd00ba 0xf3c159852b0741 0x9541cc41c98b52)) (q (w 0x17448d420384a6 0x1a92114c0bf042b 0xbec3b941838306 0x178c05b85c284af) (w 0x2bc10a8275875e 0x5fc03342158622 0x19e10387af0ba2 0x9e634782570a05))) (q (q (w 0x1aac3d780d30ba1 0xf3c15983ec81a7 0x1bf4037427d8b52 0xa4e01680a480df) (w 0x1eb409842af80ba 0x2254441859e8263 0x17443642c5801e 0xb8600c80a885bb)) (q (w 0x1e32172c1fd0fe1 0x27403742e9801e 0x27600783710392 0x1dcc2a282c50d99) (w 0x72600786bf0b4e 0xe4409882fb095a 0x1a3c1b8809d071a 0x7b432a409d8d3a)))) (q (q (q (w 0x428e88b1048e 0x174403385590312 0x2fc060809f0be2 0x1a3c16a8077015e) (w 0x20f2033c00f0d56 0x1742f842c5801e 0x115c01680bb014a 0x19c162854f01a6)) (q (w 0x9f4366828500ee 0xdc404e839d0d56 0x1b4a033c69d0d1e 0x1bf418f409d895a) (w 0x183c28182fb01a7 0x19c34e83710ae6 0xc442e842ed801e 0x1bfc2bd88cf05df))) (q (q (w 0x12b4007868f0f96 0x17c2176c06705da 0xdc43c680bb05ba 0x80c35582d5001e) (w 0x19e033868f05da 0x6405542dd8772 0xbb602e80bf086a 0x1b341e882570b31)) (q (w 0x29c038806e85e7 0xbb400780bf00ba 0x22ec1ce837106ae 0xe6415986bf0406) (w 0x1be16e8067063a 0xdc41aa842b0be1 0x19c355806f0666 0x1822033c00f05ba)))))) (q (q (q (q (w 0x1be0078773063e 0xb76196806110e9 0x3c2d3854500dd 0xbb620388ce80df) (w 0x17f42ef81fb0e35 0x19a184c00f0d1a 0x21a42f543198956 0x1dcc3a786a50d96)) (q (w 0x210a191c00f0b5a 0xc9e0078691096e 0xc8a19cc42b0bbd 0x12dc215432386e2) (w 0xd0600786910bc2 0x1dcc0d5c1ab0d49 0xc8e1b883410646 0xb5c052802d0b95))) (q (q (w 0x1a941ae83b500e2 0x16b43b985450e9e 0x29600783710b4e 0xd7403882930305) (w 0x60e00783710ee6 0x19fc2fe80b502dd 0x1a04341866d0c2e 0x24ac3004293801e)) (q (w 0x1d3c48b86a50697 0x3c2d385ad0a8a 0x21fc17d806e869b 0x1a421a6c293069a) (w 0x3c149834d09ca 0x97c36e8600869b 0xbec1d3832b00e6 0x16b403785450a76)))) (q (q (w 0xd9600782850b4e 0xd9417d887f0355 0x2d4348406f80de 0xa4c1a6806f0bfe) (w 0x19fc1d285fc80df 0x1ba1a6c6810527 0xce2037c31906e2 0x22041348237121a)) (q (w 0xe5c1b886810d0a 0x8dc0d54365801e 0x1a94440845704d2 0x16b43b9874f0d66) (w 0xbec007839706e2 0xd941cb83950262 0x357 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(7,95),(17,1067464173972308110),(33,1139536065151607001),(38,297137347494716228791800496162),(39,133606435160283),(40,74961887142606173998137376),(42,65289816399338940839149704),(44,85772108693537),(49,15101026449),(50,104580053079207692347334682),(51,9298253509369731334203),(52,423370803921633306),(55,5030639291295021850192385483702331),(58,122407096840672632358789126),(63,1117019163706794078),(70,927841585306673206),(74,56826155070416369027842188),(75,66498742218954119836795020),(78,16913277048),(79,1585355586030764112),(80,129758144315579),(81,86321931665553),(82,4746638511191145896968637955825696),(92,13893181590),(101,2454453843504338828792584372502560),(105,3468402267056396263453),(106,194621209395299),(107,14905419600110310195234),(108,15100805273),(123,14462490573459618586630),(124,10847144907794660253702),(125,411078048925814595148352666896638757109794),(126,100615851294873),(127,1040428282691272873),(128,100616052613262),(132,9298226495469085237418),(133,423369154452783121),(139,96218677321870),(141,1117025763998843087),(144,109963579097225),(145,4464548966684518973472),(146,8560118009301033877543),(148,11142099159290017587238),(149,2170465435547780508135207559380998),(152,8966158070098249269452),(153,262473513392659557448776220706),(154,1342130966965354539),(155,842269349196808334),(158,1139539913509134509),(163,1008919575892967457),(168,1490998),(171,1026919682966642856),(173,981863890114265121),(174,1135011021960126620),(175,138554237378735),(177,9298217483321558515866),(179,51680335159311),(182,166029410222094),(183,2028481149145902771803269584125981),(184,11812593830),(189,14315123789751940145186),(193,57493857456208802648986623995080728609),(197,11879694480),(198,116012369920151),(201,12987052816778924777545),(202,1008894837753905168),(203,61146942240142593863819813062277922882),(204,9298217483319410770074),(207,2454453842596057850413397265711122),(208,2312442300355490579888528234397714),(209,76171477315283363783172253),(210,1121529913046163637),(213,344406966321064016866467811231788422111323),(215,1089997568292274326),(217,194070782279728),(220,11843246596168608317472),(222,53332488683552),(224,232756908816962640674497576977),(225,134704335896755),(227,837755848863727649),(228,41875712506515237991850891913439363151),(229,544987235649716256),(230,12987052816778052313120),(237,3547447),(239,11142315338119512449038),(248,3473502),(249,1441184319908610073),(257,1135030266232520905),(258,11745304721),(265,127008895525014),(266,15033671713),(268,1139513522210095274),(276,1286297),(277,247606446115881701997610811420),(279,9335061411529963667552),(283,125358017396889),(284,8265136760399987286172),(285,134156727894235),(296,59485062437019639940388342522091995207),(299,950318351422021711),(305,11437499272096421175334),(306,827042477460491789297842208840),(310,126457663250569),(314,123155504037921),(316,623991301004380791050813014107),(318,76171292811814381907845338),(323,1486237360290627659),(324,4464548966684787441689),(325,13872496536163193389109),(329,856720401243413320762238025787),(335,138554237534383),(336,1630361895557636173),(342,1504255607157899278),(343,87971266240657),(344,11031603344631304355874),(349,12322906976431257542726),(353,11812593703),(354,124829560305550052312080458),(355,8412701705241055846598),(366,1094498968762204346),(368,11476926618),(370,136901480038553),(371,1026937277300465809),(372,53332488618016),(373,1121530461661241528),(374,1657391190238683153),(375,16912719888),(376,123159329751184),(377,5111781311830584149210744425766991),(378,1657391190574424112),(379,139100771704989),(382,14765744330),(388,74961001577310487155531808),(392,1286289),(393,76171477315286115515064503),(396,8966131051249666736187),(399,104575551798932480008347677),(401,614088989911132832553182576719),(403,74961665939320318536138784),(412,62265287957252657277239374),(416,9150593986733437321306),(417,297135835857880420980431011864),(421,7018268367153132817647363280199739),(422,856722215075089812891990868027),(424,1121529362753642697),(428,139104530219221),(431,7626485626920758373605707690156066),(433,3948026603128125538351),(435,202317388120111),(436,8265136754352538648718),(445,247616118703174372530829410332),(447,85771570913305),(450,423369154989801494),(451,11812593819),(453,262473513614047507931055063074),(455,10738704526),(462,1135030266232520860),(463,12986944728738331623441),(467,12765628834750780792858),(468,16308986039),(470,12282208401),(472,8043483056850581823504),(484,194620672491619),(485,194621209362531),(486,15772016806),(488,15705358563),(489,16242229475),(490,16242262243),(501,10067009607),(513,127008761307302),(520,13282196222757367775272),(521,136904701657289),(523,846779546095444138),(525,1117019716348993711),(531,15772385499),(534,2892087),(536,76473487157030168680571050),(543,32947139713123221101887532),(544,544992186069614648),(545,175925887361056),(546,1058458625931321514),(547,138554371817644),(548,138554371571884),(555,1585320401323024416),(557,1878064824006098994),(561,117112015798416),(564,120410617364573),(566,13893157024),(570,113652751966364216383176756),(571,112443752355270242096021554),(572,1135026963334570077),(573,1121529913046376658),(574,1008925625757204537),(575,1094503917571096746),(576,1139544311555645621),(577,129361814882669232803545114),(578,123705327009934),(579,123705595445390),(584,13577348622738778431536),(585,118760544854169),(593,9150593952648576835612),(595,3539038),(600,1751936541212688390),(601,423364756406353958),(602,10738679961),(604,1823994135250616326),(605,14315123789751604543522),(606,15089887040847405711394),(607,3449143),(608,468418345470132256),(610,3547451),(611,16711794766),(612,3186959),(614,3416349),(615,136351656902713),(616,14499591230488700059682),(617,14647165183078376472610),(618,14794739135668052885538),(619,3187043),(620,3187015),(621,96218677297307),(622,3186983),(624,14698537110),(625,76473524203656097062863002),(626,436900847076106272),(628,3383599),(629,15369625702),(630,12550668438),(631,3800452647788931833870),(633,3547439),(634,12282183822),(635,138550546104488),(636,29319919527920163071852573),(637,13892796566),(638,18112901908010467600567090409097199650),(639,3383643),(641,1035946675645563080),(642,1441182120482701337),(643,423371354281492506),(645,8966144564246968131734),(646,13208332681418425950255),(647,113811198918825),(648,1441184320109936669),(654,3547457),(655,8929066404873313271962),(656,11745362074),(657,14942313105852063088706),(660,15052993570294320398402),(661,133605831188693),(662,1842027226665984034),(663,15503851727),(665,12212194965348715659298),(666,3383631),(668,3481935),(669,3514703),(671,1089973926376063130),(672,10738671758),(673,12617998496),(674,3416411),(675,3514715),(677,1040455772629549230),(678,1042418959786412277014991396902),(681,103366643802266),(682,851283146058317978),(683,129207314825403),(687,102816485294234),(688,136349642858551),(689,127008090243279),(690,269902968788159846498022473777),(692,103366643761309),(693,3383659),(694,3416427),(696,3481963),(703,103915594293390),(707,3449203),(708,1135030266030686301),(711,9150404814659709632569),(713,238048294404128),(715,41210611589628740188066691079513505824),(716,9298276039463033012434),(718,51681073496096),(720,1058448728716075162),(721,16711598134),(722,96768768688273),(723,3407966),(724,133606502392039),(726,3506270),(727,129205167079578),(731,8486340044054076768371),(747,1035927981598785678),(748,51681073422368),(776,1058472368484507790),(777,1044962122311000233),(791,102816149790865),(792,123705595478158),(794,53332488683545),(819,1089973374874959933),(843,1094503917571219657),(859,15369650290),(874,1099011913835569335),(875,1008901983707070513),(876,1639370194860736556),(877,11678122033),(878,1504255607157899334),(881,1121523865061097589),(882,136349106503729),(884,1117019166458323040),(886,51681073430560),(887,3449209),(888,1310870),(890,1094503917638443206),(891,125358889861273),(892,299612622926008835875686055961),(893,100953275624898190910292047),(895,3383390),(896,1040455772025569327),(897,436900844592824345),(898,4243233078744483151910),(899,1950085030084952078),(900,436900846807679008),(901,127008090218646),(902,3383611),(905,544999332895195192),(906,3481959),(907,1135035755065368651),(908,8966153550553756844182),(911,133605428519114),(912,114363102314671),(914,1040455772025569454),(915,544992186069549104),(916,11142297321521979711530),(917,269902968788123804504984715298),(918,175925618925600),(919,2213875027614258954266),(920,2176931996571732779034),(921,124523823969273488976773152),(922,12550799535),(923,123705125642382),(924,1396182408629731366),(925,14027399318),(926,423371354281426970),(927,128108541313191),(928,1441184319573041169),(930,1044962122311065775),(931,15100739608),(932,15100756121),(934,905311496300560520),(935,3514721),(936,3579082724899838877728),(937,29319919527915765092450336),(938,2744623),(939,10537353369),(941,3440734),(943,8670996659618042208458),(944,3481903),(945,138554371711148),(947,53332488683599),(951,544999333499224152),(952,1040432131183337622),(953,481935743771099215),(955,423370803787333661),(956,1117015865104793657),(957,113811198787734),(958,13892845725),(959,13893066912),(960,113811266068650),(961,133606032556210),(962,16309330098),(963,102815746965555),(964,13208386729564038815782),(965,12617998514),(966,436900847076114464),(968,29319919527920163138961440),(969,14698152081),(970,11745312918),(971,12550791318),(972,1062978718233223343),(974,2892111),(976,1044962120432017583),(977,1040432130981970062),(978,138548934582331),(980,1612355193964904486),(982,16309330130),(985,3481969),(987,123159598211216),(989,120410080493651),(990,102816753819802),(994,1117021357562339383),(995,9150639005139001606187),(997,138555109982313),(998,11745362077),(1000,1008919575893114961),(1002,1117025763930816617),(1003,166029410254886),(1004,1117021365884239977),(1005,15772434587),(1006,15772434575),(1007,1441218404903419936),(1009,13651108582383788974135),(1010,15839617250),(1011,14698561738),(1012,981868288160776225),(1013,927827291655487521),(1014,13355924648408021327914),(1015,12550668430),(1017,1026944424931434653),(1019,124806650757288),(1021,1693419988130259000),(1023,118761148981398),(1024,133605361270938),(1025,3449191),(1026,127007486197902),(1027,1058449279075877039),(1028,13960339611),(1031,1026942225169875094),(1033,1094500068474699926),(1034,99517681959056),(1035,125359426838732),(1038,3023159),(1040,29319698112943136233275424),(1041,15100747918),(1042,113813011087535),(1043,1035928531555958934),(1046,133055538471123),(1047,1094477526070542490),(1048,123705394077838),(1049,15100756113),(1050,1135036313881682090),(1051,11437499272096421175318),(1053,133605361385622),(1057,436900847076180000),(1059,127007620407462),(1060,14765744338),(1063,810742502202212376),(1064,1013413832088191132),(1065,8486430115490425069607),(1066,84122707042446),(1067,13892788369),(1068,226503153811488),(1069,133604756594739),(1070,1441205211099496473),(1071,1657384043480358991),(1072,8265123242997524987979),(1075,10847144907794660253719),(1077,436900846807670816),(1079,1035946675377078455),(1080,67706708771828323725033504),(1081,1612355193965133894),(1082,1094498968359354550),(1083,436900847076180048),(1084,1035927981598662798),(1085,12282232974),(1086,1008905284121591904),(1087,14497235097),(1088,1139536064882999453),(1090,8523422702080093708430),(1091,1035926881885814886),(1093,12282232986),(1095,232756908816962640674497576974),(1096,14497136793),(1097,9150620988537844391975),(1099,14496768083),(1100,120960977207450),(1101,126457931743382),(1102,1094498968963334326),(1103,133603280773303),(1105,1089973926376104090),(1106,1950125162796302374),(1107,1089973376687325334),(1108,136904701452438),(1109,136904500256972),(1110,1094478076094898330),(1111,1121529911972421813),(1112,12282355866),(1113,127558852821199),(1114,1040432681274695830),(1115,15503843409),(1116,13893034138),(1119,129206576603278),(1121,747805852612901954708832616486),(1123,96218006110353),(1124,129204428857489),(1125,129207784308911),(1127,202317119479825),(1128,2028481146123219314910669719347234),(1130,10884029392041627942946),(1132,226503422312496),(1133,503637843795665278203456558679590902759458),(1135,127005875372207),(1136,123707340300430),(1137,1116992773615460380),(1138,103366643802269),(1139,113259362132049),(1140,1116992772810154000),(1141,129758144454826),(1142,3837359667078278545440),(1143,1441182670641168413),(1144,3568255358670103675185909465260822270727946269),(1145,8043708243427744768027),(1146,792372905794208177751364730894),(1148,544987235649708064),(1149,4243174508307478405146),(1150,806227352735907895),(1151,85771571437601),(1152,1117005969499996217),(1153,436900844861259805),(1154,108203104088588605979025455),(1155,113648177664765879021682744),(1156,9150639005135377129515),(1157,747786513489713412628992614414),(1158,9150512885652569923662),(1159,981883686357368922),(1160,9150422813660022513722),(1161,5608458783281008812048),(1162,810742502202146832),(1163,871584748658466979382133751840),(1164,702640713217220636),(1165,10738704534),(1166,15772287183),(1167,12282232977),(1168,74961665795205130460020768),(1169,16309248150),(1170,1499296),(1171,9150566911255912357917),(1172,1612380483940573254),(1174,837753100084658209),(1175,7600846772425831751761),(1176,12322906979730530623558),(1177,139100771582109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8dc193c7e9064d 0x1a4c348888104d2 0xe5c18c83710356 0x245a0d5c06700de) (w 0x177a1b2c00f0eae 0x2bc0a380bb055e 0x1d3c1ae807106ca 0x1a042d385ad0a8a)) (q (w 0x60a0a3c00f06e2 0x3c2d380a50a8a 0x51c19180bf00ba 0xb7417d806f0632) (w 0x29610381ab07a2 0x56c049802d0089 0x1cec13d878d0e9a 0x8dc16a80bf00ba))) (q (q (w 0x19fc34883411102 0x1bc1cb80a50d26 0x3c18c806706e2 0x1be24f85a8808b) (w 0x3c47980650611 0x11c0f7819e80cb 0x22c18f8243036e 0x13342a2851d0292)) (q (w 0x129c283873d0dda 0x180403982270b4e 0xdc418c869f0d52 0xd7a023c00f08aa) (w 0x90c12382230dd2 0x22e35486190d3e 0x1842f180bf1235 0x1654045877903f6)))) (q (q (q (w 0x1bc25386ff0a3a 0xe4c354804508aa 0x11e023800f00ce 0xf3c15983590735) (w 0x12ac348408b8b52 0x11e03380470127 0x15143a7845700c9 0x3c1b885a70b5a)) (q (w 0x296129823880cb 0x90c28d874f08ad 0x17fc322822703de 0x21bc032867f0d36) (w 0x11404580a506e2 0x19602383ab00ce 0xdc43c6831111cd 0x11e0328047001e))) (q (q (w 0x1802032c06f00cd 0x12ac069c00f01a6 0x51e1b8850305f6 0x1bc0a384ab0149) (w 0x170a0a3c04500ce 0x15ec37488cf0622 0xe4c34080650dfe 0x3c0228067028e)) (q (w 0x114a032c0670126 0x101c19a885f0aca 0x181c0c982d50ece 0xd3430686030bf6) (w 0x153c2bd8547063e 0x3c1d586ff0b5a 0x24c05a85fe8127 0xbec18b839b053a))))) (q (q (q (q (w 0xdc403780a50a06 0x19c0228047083a 0x902022c0650756 0xeac10a40938302) (w 0x12a40238065008a 0x18d42ef404580ce 0x1eb412b86b2808f 0xd2c34040658d0a)) (q (w 0x169c02185450d4a 0x114007837100ca 0x1d9c3f5404380ce 0x10c032c00f1086) (w 0x10e022833306e2 0xbec3b7885b0a0d 0x34c3518073044e 0x19400786a90c02))) (q (q (w 0xccc1b880430116 0x10e02280670772 0x191402f88b500a1 0x147412181e703de) (w 0xecc0c085590002 0x17fc05a822709f2 0xd5c021869b0d22 0xccc1b883b9014a)) (q (w 0x10e0078045063a 0x1840c883850c8d 0x11bc407846b00ae 0xdc43b9871305f6) (w 0x3c35286810d42 0x19635485e303f6 0x19434b84410d45 0x220437b85e303f6)))) (q (q (q (w 0x11419986a10d52 0x19c02183970726 0x1d9c19c4065801e 0x1a12069c00f0666) (w 0xccc06986f70ece 0xe5c022837100ca 0xc9a032c0670086 0x19434986910dee)) (q (w 0xdc40218393072e 0x2021c04500ce 0x133c12340458f42 0x19c254804280cb) (w 0x3c267859c8087 0x2cc03185b080cf 0x20cc1bf40638162 0x18e03185d30102))) (q (q (w 0x19c069c2210a85 0xefc021866b124a 0x19ac1ce8063073a 0x17427640638086) (w 0x19ac031839d018e 0x10c33540638086 0x28615580a080cf 0x1e1c0ea41478566)) (q (w 0x60e13c86cc82b7 0x64e2e480f10b71 0x18e1ce84ad00c5 0x11e340890d008d) (w 0x225a0cfc0790a41 0x248442187730666 0x3c32e86590cca 0x6de0e3865c8357)))))) (q (q (q (q (q (w 0x67e0cf809111c9 0x4c20e3c0790ead 0x4c61c683910fe6 0x7261b881c90d1d) (w 0x4c417d8391071a 0xe440e4413187c2 0xe34098859905f6 0x19aa098c063095e)) (q (w 0x67e0318043033e 0x5ac01487510b85 0x604123851309d2 0x7fc04a8311015e) (w 0x4c230849b03ce 0x22bc3fb807d0f16 0x4ec00781270002 0xcac1fb868f0ad2))) (q (q (w 0x18c256819f0cd6 0x72609883710086 0x177c05d81b90a09 0x6e600786810c86) (w 0x1fb432785050bd5 0x15642a7851d0ad6 0x49c05786ab0766 0xf1403e821d012a)) (q (w 0xafa04ac00f0666 0x6e20ffc00f05aa 0xdc444f8001012a 0xd5419988af095a) (w 0x3c1f088ab056a 0x4c40cf866b0392 0x86a04ac04300c6 0x19ac04a846500fa)))) (q (q (q (w 0x90203ec04300c6 0x79c0ff853d0a3a 0x1184195849b04be 0x6410f818108ca) (w 0x435580a9004e 0x19ac3478415001e 0x239c43b40958086 0xccc355800f0622)) (q (w 0x2440478221012a 0x1f4118822d0fee 0x10c03184ad0cd6 0x1f60cf813106e2) (w 0x170c14287d10381 0x492047c00f0d4a 0x13cc123816903ce 0x239c04f85590a3a))) (q (q (w 0x4ec0728415011e 0x62c0c0800d024e 0x150c060821d015e 0x3c0008079038e) (w 0x12b4335868f034a 0x1d4a006c25b06e2 0x1aac4738275001e 0x40e383110302)) (q (w 0x19ac0068221001e 0x14ac1cc8371095a 0x12b4101819f00fa 0x1a7403180430262) (w 0xdc4179868e801b 0x1a7400683d10a56 0x1d9c355407d895a 0x1a3c10181830666))))) (q (q (q (q (w 0x1a741b8800d00fa 0x1f6007807e801b 0x23e32e892d10e1 0x24618b831d0a05) (w 0x90c0bc8221082d 0x25600781ef0396 0x27e15982ab0f31 0x1584170805702b5)) (q (w 0x1e40e38151014e 0x19c3ad84bf077e 0x1532092c00f00c6 0xc4c0d1413183de) (w 0x19c0068063024a 0x2440a3839880c7 0x9f4101806780ce 0x1b52031c00d00c6))) (q (q (w 0x18a092c3170642 0x9f40334063895a 0x360318203001a 0x2d40d540638956) (w 0x1bdc43f40678cba 0xbec03385f9072e 0xdc43348773011e 0x12a432c86650cc2)) (q (w 0x10c031865b001a 0xcec28e88f080cf 0x15640c28187066a 0x101c22b88ed0b2e) (w 0x196430a8371053a 0x2d433486570cbe 0x22c331865d0bf2 0x23e0078043001a)))) (q (q (q (w 0x22c04780910735 0x19c031800d014a 0x10c334863f03de 0x1be037800c811f) (w 0x90c48381bb0455 0x6140c3851d0dde 0x115c47685590aa2 0x1bc33181b7080e)) (q (w 0x197c32c861506e2 0x7bc031865d00ce 0x22402186690c7e 0x19e00684a9011e) (w 0x1e3402e892f0c55 0x1a3402387eb11f2 0x23e2023c00f0d02 0x49c3f64089801e))) (q (q (w 0x14742b883c5012a 0xbec25381f108ce 0x1cd2047c00f0ee6 0x25628e824702f2) (w 0x23c35284570ab2 0xdc40448001093a 0x29a047c00f03de 0xe9c03884e311fa)) (q (w 0x1dcc17d85a70a8a 0x1a9209dc00f06e2 0x2bc09d8609016a 0x1e32047c1ef011e) (w 0x183435482d5016a 0x254316413b801e 0x2d41da87510ab2 0x23c2ff869105aa))))))) (q (q (q (q (q (q (w 0x341b8813b03de 0x1741f5408f801e 0xdc40478046812b 0x11e0a8806300ce) (w 0xaec1ad809506ad 0x153c29a84ff058a 0x3c14282d508ae 0x34255808a811f)) (q (w 0x4ee02e8854812b 0x29404880a10735 0x3424f809500c6 0x1aa2023c067008e) (w 0x1a32048c00f11f2 0x4048808909ca 0xe4c11a837111ca 0x191a048c00f001a))) (q (q (w 0xdc4048864309ca 0x34023839300ce 0x2bc2a14091801e 0x11c03382350122) (w 0x11e00684a9001a 0x23c2a7831d0589 0x197405280b508ae 0x341b885f90956)) (q (w 0x199432d8659050a 0x124c49640678086 0x153c03f83b504d2 0x23e00782d5058a) (w 0x1be43a880450cc5 0xa0413b85db03f6 0x6dc16a808f06a6 0x19c1c988810cba)))) (q (q (q (w 0x19643348665050a 0x10c1b886610cb6 0x1160078047001a 0x1140d384a10f15) (w 0x1fa022c047001a 0x34255865d0116 0x3c0218045008e 0x1974037807e80cf)) (q (w 0x11c00680670726 0x10e0078043008a 0xe6c04f80610e31 0x3409280630116) (w 0x1160238043008a 0x10c0228235113d 0x34254800d008e 0x10e00783b6801b))) (q (q (w 0xed2022c00f06b5 0x3c1b04047801e 0x19e007873280c7 0xb02037c00f0579) (w 0x3c3c8407f801e 0x23e007839e8117 0x1bfa048c00f0709 0x3c2534095801e)) (q (w 0x286007875a813f 0x16b2052c00f0b4d 0x3c0f84125801e 0x56e0078264828f) (w 0x1bea034c00f00d1 0x3c1444183801e 0x600780008317 0x1c120cfc00f0e11))))) (q (q (q (q (w 0x3c38141a3801e 0x6ae0078776834b 0x72a0dbc00f111d 0x3c1b141b9801e) (w 0x70600786ec8377 0x13ba0e4c00f0965 0x3c0b341cb801e 0x7c6007873c82cf)) (q (w 0x240a0ffc00f122d 0x3c2ec4203801e 0x8b600788fa8437 0x1102065c00f0195) (w 0x3c0854235801e 0x14600780508217 0x48a11cc00f10d5 0x3c3934123801e))) (q (q (w 0x3e007816e84a7 0x20b7c1730001 0x12b4353425782ea 0x99625486d084b7) (w 0x9de19b833d0a51 0x114213cc4ab0da1 0x153c2bd8047054e 0xdd4023427b85b6)) (q (w 0x43c0b4427d85a2 0x5a625486ce821f 0x1b62140c79d008d 0x4540264285825e) (w 0x43e08780fa809b 0xa2628e84f311e9 0x182c05e80a30b99 0x17405d85ed016a)))) (q (q (q (w 0x16ba051c0bb0bda 0x12ac353429d8102 0x15ea051c6d10146 0x25446c42b5812a) (w 0xafe28e809e857b 0x392160c12f00d1 0x4de09f8137022e 0x5ca162c04105f1)) (q (w 0x1c43bd415d82ba 0x6de01481b685a3 0x180216dc09510b1 0x28216ec65d0a22) (w 0x62422842e18b0e 0xb6c3d9849085e7 0x116c05242f9828e 0xc4e2c9809e8613))) (q (q (w 0x51a18cc463012d 0xb8c023431d8ae2 0x6c402481a0863f 0x76c12181d303ae) (w 0x27c0c381850a3a 0xb5402141a185b6 0x6c629d81248087 0x6aa190c0350595)) (q (w 0x77426d43238166 0xc7618e842883bb 0x147a193c1ef0cd1 0x1a214ec29d028a) (w 0x50c21b40698336 0xa543af43378532 0xd0628984428673 0x95a1a5c1ed03ad)))))) (q (q (q (q (q (w 0x1a3a1a6c1790302 0x1f421a9c6ab055a 0xa641ea435791ce 0x6621acc403100a) (w 0x32448f41998fb6 0x9c6138804c86b7 0xd7608c87bd01c9 0x1061c380411011)) (q (w 0xaa616682a90595 0x1e0a1b0c715028d 0x20bc0ac835d0fee 0x22b40e28119034e) (w 0x5660d381e103ca 0x4ca06fc0df0861 0x85c0ee413381a2 0x4de0408136834f))) (q (q (w 0x3a0e2c14d0509 0x122403e400f816a 0x4de01c813683bb 0x2028c48900a1) (w 0x91c39681790f02 0xa160398600842f 0x19a21aec4490fc9 0x3fa1b1c5db03f6)) (q (w 0x62a07fc613023e 0x1c5c34e411f86ee 0xbe20c5c68f06a6 0xc9c31f43538312) (w 0x7fc3a78124864f 0xd963d2866a83ff 0xfd21bcc42d008d 0x170a1bec0a11006)))) (q (q (q (w 0x2ce47f86010166 0x4ca1bfc6db0381 0x782099c20f0292 0x2420a4c1e700c2) (w 0x1f7c365409180ae 0x89c2fe43858c9e 0xe5e0978688872b 0xbca1ccc12f03e1)) (q (w 0x604228439b85b2 0x94612883ee873f 0xe9634682390d51 0x7c6039822703e1) (w 0x14a21d3c1fb0ba5 0xc3c439843b04de 0x101c3fd83c7089a 0x12ec26e80f9046a))) (q (q (w 0x20dc11180090a5a 0x1bbc04f81db04c6 0x2542bd80a11006 0x12ea004c187030a) (w 0x7a40f5817b0252 0xc041a4832c81f3 0x17bc2b0885c8253 0x174c05a85e282f7)) (q (w 0xc3e058860084df 0xd2633283c70cc5 0x1ca21d7c03f0bad 0x202427d43b3825e) (w 0xede14c8824876b 0xad422943b984d6 0x5542998286856b 0x1aa143c3dd0546))))) (q (q (q (q (w 0x1b6c16d406b862a 0xef60c483228547 0x9ba035c31b00d5 0xefe05780bb096a) (w 0x11e21f5c4a90c1d 0x15021f6c37106da 0x2cc13783ef805a 0x5ba1fac0af0176)) (q (w 0xb6a0b7c1790302 0xe1c29043ff8302 0x9040bc81810002 0x27c189851d015e) (w 0x2052120c3eb11c6 0xefc0e0440181b6 0x1e8c0b8801702f2 0x183412081dd0206))) (q (q (w 0x183c255860107d6 0x1fb440085fe877f 0x15b420d83c507aa 0x182412080a503ba) (w 0x49c00e80210286 0x12ac30083eb0c1a 0x4021dfc3bf0c1e 0x2ec05985d3005a)) (q (w 0x90410d840d815e 0x12ac1df80010c02 0xfd404442418c1e 0xfac2fb860d0756) (w 0x1804255860e8757 0x18021d5c3ab077f 0xbe40cf440d881a 0x103420ac181081f)))) (q (q (q (w 0xeac30784ab0c02 0xefa1d5c3eb0c1a 0x22921d5c3ab05aa 0x5c0bb809f01ce) (w 0x4fc3c5821d0322 0x17dc110860d06ca 0xfd40dc441787d6 0x18041f585f70c1a)) (q (w 0xeac2fa84170956 0xdd42ff44198482 0xcec1b885290e3e 0xba4296860b066a) (w 0x841118009033e 0x23240b785f90c12 0x8fc2d9802f0c5e 0xb5420c81790312))) (q (q (w 0x238c20b84ab0c02 0x17ec2f986030bee 0x17d412083eb0c1a 0x5e420740098756) (w 0xb540ee810302e2 0x18342558601081a 0x241d585f507d6 0x69c3d181ae805f)) (q (w 0x1e2c44f8087002e 0xbc1b2813f0aa6 0x8841d585f50012 0x1052004c2b90482) (w 0xc400080b31232 0x17f41f5860d007a 0xbe25586010012 0xb6c38a89290699)))))))) (q (q (q (q (q (q (q (w 0x1f447183f5028e 0x18041f5860d0c0e 0x17f4166825f0956 0x242fe88050012) (w 0x114a017c60f005e 0x7741df403182de 0x5dc00080f10bee 0xb2c12f87a901ce)) (q (w 0x15ec38a8031059e 0x181c2038095028e 0x6c45b83eb0c1a 0x242fe802f0042) (w 0x19c05780a88013 0x5bc30784ab0c02 0xfac30680950012 0xbc00d8021003e))) (q (q (w 0xbe144809e8013 0x21d2018c1090865 0x1552054c7250652 0x4262a98137027e) (w 0x140a09bc2a904b9 0x5c612a83470602 0x69e1f0803b1109 0x4da120c1890ba1)) (q (w 0xc0409bc26b09d6 0x32446342558ac6 0x6ce0d98046869b 0x7021d5c1270b49) (w 0x5e446383bf815e 0x82c03885cf0756 0x1aa21d5c7c70cd2 0x70430680bd0c62)))) (q (q (q (w 0xc8e0bc80390646 0xeac191803902e5 0x82c03887c7024e 0x20d440341738cd2) (w 0x1fba018c1410062 0x1ec3ab420b805a 0xeae1ff86388647 0xfae2f681fb0176)) (q (w 0xfae1f582650d9d 0x67c1b982d30a51 0x1d3c13e8277037a 0x7dc16d4277824a) (w 0x28c1d5417d82fa 0x1b3c1f5825a83ef 0x7de2f681f703f6 0xe7c139811509f9))) (q (q (w 0x4560a387b3056a 0x96e31c80a30435 0xb4e254833b0d9d 0x1a9c33c8155087e) (w 0xc3412d86d104f2 0x23c18681148757 0x5fc171827b063e 0x45604a854f0216)) (q (w 0x314188820b0ccd 0x4520fbc25b03ee 0x1884364810b036a 0x1a9c31c86b50cf2) (w 0x173412d82790146 0xeac1cf411583ee 0x254174819f0af6 0x173408a841d05c6))))) (q (q (q (q (w 0x9e435380a303ee 0xd4c0b441158c72 0x48a0b4c2e3033e 0xee408a41f7867e) (w 0xbe40bc88c88417 0xb540b482390b9a 0x12ac353820b0d16 0x45425486cf0146)) (q (w 0x188411e835e8417 0xa94395425b8d6a 0xd7e0f6831285f3 0x88c25d811308e9) (w 0x6e418986ef029e 0x162c35a86210142 0x53e3ea84528227 0xb320dfc1bf0ee1))) (q (q (w 0xc4430543ab8042 0xee605182e906ee 0x173405181690da1 0xb0c1f841698772) (w 0x2242161c115083e 0x217c16186dd04be 0x28440186c30faa 0x51c29c80950af6)) (q (w 0x1b3c19f85ed0666 0x682161c0a3033e 0xab426c81670226 0x14e435a862102b6) (w 0x19c0cf833b028e 0x44e0f780950146 0x44c141838706d9 0xb0c1f4841b0ca2)))) (q (q (q (w 0xf541748371022a 0x1b3c0b486990d92 0x23ba089c0a30952 0x148c1bd80d703ea) (w 0x11340c281870876 0x1a2c08d814f0faa 0x12a4367833b0226 0x144c35a86790c42)) (q (w 0xba418680950af6 0xf540b480a3033e 0x1b0a089c6d10d92 0x12a436781970416) (w 0x2542bd86b50cf2 0x44c36882d3083a 0x28c0cf82e9061a 0x53e46f81dc8227))) (q (q (w 0x56e02f88b503b9 0x6e416d865103ce 0x17b40898179022a 0x1b3c051819f067e) (w 0x56c2f6411384ca 0x1b3c0dc81fb0ca2 0xb6c0f3811504ca 0x53c08a415b8146)) (q (w 0x456367815b02f2 0x112c145844b04b5 0x45432881ef0486 0x144c05086ef0146) (w 0x1b3c0ad8113012a 0x1a9a051c6d10952 0x77a051c0a304f2 0x6c415d41138302)))))) (q (q (q (q (q (w 0x2bc144853c822b 0x53e03080a70306 0xb9c12e82670641 0x9d4188826e82b7) (w 0x1b5c43081b682cf 0xd5c35285c30d02 0x5942a541698002 0x6862c388da8307)) (q (w 0x4ca0d8c4ab0da5 0x4ce088819b03d2 0x64e0c9802910a5 0x6b20dbc3050145) (w 0xf3c05141ad88aa 0x77e22a83d483bb 0xc1a105c45f0145 0xc04051425b88aa))) (q (q (w 0x9be18180a284cb 0xf4a13cc8010145 0x1bd4051428388aa 0xab622a83508517) (w 0x229a161c89d0145 0x115445142d388aa 0x8ee11d80a285cf 0x28a180c8750145)) (q (w 0x204c05143039076 0xc1e24080a2860b 0x46a190c47f0145 0x248c051411b88aa) (w 0xdb628580a286a3 0x28a0d7c455035d 0x34051437b8752 0x4c609880a2801b)))) (q (q (q (w 0x28a14ec4550539 0x115429f415982b2 0xee622a882c8753 0x28a1acc45506b1) (w 0x115406f43cf8f0a 0xf4e23d80a281bf 0x28a027c04f0145 0x95405140a98152)) (q (w 0x4a609480a284ab 0x1ca2051c1710145 0x159c06b8411029a 0x114c15382730a46) (w 0x188c3d98761073e 0x5360c086b90cf6 0x1aa20b8c6e9119d 0x1adc08442a7924e))) (q (q (w 0x20445882e7036e 0x1cd408b818e85cf 0x20410e82310622 0xe40ae813f0072) (w 0x20409f821d043e 0x243c08f884e82bb 0x45c08486bb045e 0x8cc25488510012)) (q (w 0xb9c110815d05ee 0xe409f821d0abe 0x4263cb805d0102 0x1e5208fc0390c21) (w 0x2c4004413f80ee 0x2014010878082bb 0x133c16d421f807e 0x8c625484ce845f))))) (q (q (q (q (w 0x113a119c4070f11 0x18fa138c45104e2 0xb9e3328663120a 0x59a1cfc2df11a1) (w 0xfae43e83d58176 0x20821f8c58d08ed 0x8e432c43f585aa 0x49c0b7440d8cba)) (q (w 0xc60ee8030881f 0x1b120b9c173041d 0xb72208c6690766 0xa1434842dd8ef2) (w 0x75443381d2850b 0x59c05d830e83ab 0xc3e1a7887e82cf 0xa2220bc22511b5))) (q (q (w 0x7b408544198052 0x9d42f186470b86 0x106e0f782428217 0xd2e32a834b0be1) (w 0x13da20fc1090001 0x12ac07080e301ba 0x10a60c482da8847 0x6a607181a9079d)) (q (w 0x2ec32580fd0bcd 0x704302819b00e2 0x1a8410181bb0732 0x1a4a07ec0010846) (w 0x22cc11d86851262 0x97c3eb84f10a76 0xf841fe83fb01ce 0x108c35083e307ce)))) (q (q (q (w 0x35c03a86928477 0x3ac07984a50712 0x88411182250c0a 0x6ec10182c10392) (w 0x1acc097823b110e 0xf5c1f383e10fca 0x1a84339861b07ca 0xf3c0c886610846)) (q (w 0x38c06e80010302 0x1f435040eb81c2 0xf841f187450846 0x3ac25481a901e7) (w 0x6a61cf82e881d7 0x88c25283710372 0x48c18983350442 0x186c1f283d707ce))) (q (q (w 0x1aec21186a10ce6 0x73c06e80e30b1e 0x81448a423b81c2 0x38c06e80bd07d6) (w 0x2f621186a101c2 0x3ca11dc4a90475 0x2f411d864b0952 0x12a403e40bd8cc2)) (q (w 0xfa40e480f10c96 0x4bc0c084230d42 0x1d5415d40f38002 0x39c12f82d50fae) (w 0x13ac1fe83fb0d0a 0xf8434980f30d5e 0x4bc21186a107c6 0xe2425240f38002))))))) (q (q (q (q (q (q (w 0x80c07e86050442 0x1f940c086b301e6 0xf9c1f080bd0002 0x198421186a107ca) (w 0x38c06e84f701d6 0x71c30240bd81c2 0x1a8405d80b50bce 0x2f205dc0bd0846)) (q (w 0x1442c740bd8212 0x1a1424d88b30d76 0xf840de84570666 0x108c35083e307ce) (w 0x38c06e83ff03ce 0x2542a780bb01c2 0x1afa028c0bd0002 0x8840288371094a))) (q (q (w 0x2ec05e80010436 0xbca028c3e507ce 0x211c12a40bb85c6 0xb3205ec3e906b2) (w 0x12a433540dd804e 0x38e19482ca81c3 0x3ae19483c108d9 0x38a079c32908d9)) (q (w 0x85a071c0eb0076 0x178c0f68021057e 0x3ae03080e30c8e 0x75c26784a90695) (w 0x14142f440fd80ae 0x133a07ec0fd01e2 0x12fc07e83ff0b46 0x3f604a85130142)))) (q (q (q (w 0x18407e85d70001 0xb1429040fd8076 0x22cc2a5827f043e 0xdc41bc81d68213) (w 0x15fc175809b0ac2 0x3340a8820100a6 0x45c2908401031e 0x994167803b043e)) (q (w 0x144c1758064822f 0x4140c080950232 0x9540ad81170002 0x4240ef820b04ca) (w 0xfa429780bd01ce 0x184071805701fa 0x84028803b064a 0xa6400f828f002a))) (q (q (w 0x560c6805d01d6 0x5600a80af01e5 0x96c00640bd8656 0x27c0c98706801b) (w 0x14412e40e38392 0x3ce02886f681d7 0x39207ec051102d 0x14445540e580a2)) (q (w 0x4260288236820b 0xc1208bc051058d 0x144109411980a2 0x636028836c82b7) (w 0x55a0c7c0510fe5 0x14419c415780a2 0x64e254867a80a3 0x92c000812f0639))))) (q (q (q (q (w 0x1c2a0dec657049e 0x4140e3c563002a 0x93412787e28403 0x92c16880628417) (w 0x9242864213849a 0x34c15e4217849e 0x19ec04481ef015e 0x34e0c0867d0952)) (q (w 0x19f210fc4ad0ce1 0x52c1c542378952 0x19d41b082168477 0x34e0698628842f) (w 0x19c403888310b79 0x1b7403180270052 0x49429c854700fe 0x92c124866f028e))) (q (q (w 0x77410b4255849a 0x18a40e782550586 0x95606981bd0cee 0x954105c2e10415) (w 0x195a12ac0d30cae 0x96e069820b8416 0x19dc10b81dd0a95 0x95433681bd04b6)) (q (w 0x34e0e7862901a6 0x49c18e811f0ced 0x93c125803f0bae 0x19ea10bc0d3039e) (w 0x14e443986dd043e 0x92405081471006 0x85c336824f0496 0x12ac33e42178cea)))) (q (q (q (w 0xb5405a8280843f 0xe2433885fb0dba 0x92c12483710702 0x4f407f80e484ab) (w 0x7740188141060e 0x3fe161866e8063 0x19b40e3826b022d 0x92425586710dba)) (q (w 0x14ec0db82170496 0x21c3374117824a 0x92c2d0807100c6 0x8640724087849a) (w 0x49c33e850f01be 0x92c0438677063a 0x4942a381cf049e 0xb8422e408781a6))) (q (q (w 0x93c043819101bf 0x19c2043c20b049a 0x49429d86dd043e 0x92c12480870cda) (w 0x1cc31885fa810f 0x934125806300e2 0x774092854701fe 0x85c04380310cae)) (q (w 0x34a018c1cf01a6 0x85c04381dd066e 0x9c018867081cb 0x394336807f0dba) (w 0x49429d824b0492 0x84c0f780908063 0x17ec17b8657041a 0x19c436e83770cda)))))) (q (q (q (q (q (w 0x114254867b0956 0x19f408b866f00c6 0x21c0188677063a 0x924092853b0a8e) (w 0x34c126824f0496 0x19f412a88488063 0x20c13c4045836e 0x116022866d052e)) (q (w 0x1902043c06106a1 0x120a048c03106f6 0x2bc2a385fb044e 0x2ac109813f00e2) (w 0x24432b80611162 0x190433680450cde 0xeac3d140d38062 0x19b401e80d281cb))) (q (q (w 0x3fe04881bc81a7 0xb2433a82cf04a5 0x3fc33b8299100a 0x60411b867b0cda) (w 0x19b401d80d30c52 0x62428e874081a7 0x18c2fd85bd0a92 0x2ac03880c30192)) (q (w 0x934125806109ea 0x11433780910cae 0x13d207fc0310c82 0x14dc2a2806300e2) (w 0x92407f86710dba 0xc4320824d0496 0x3fe06980450cde 0x17ec03880c31115)))) (q (q (q (w 0x1514126806300e6 0x3fc013807f0a6e 0x19bc125824901a6 0x19040488657008a) (w 0xcfc0c941178062 0x1d5c2ee83d507ea 0x17ec08b86710cfa 0x1514031807100e6)) (q (w 0x3fc013807f0a6e 0x19bc048865701a6 0x9341258249008a 0x18a40bf814e808b) (w 0xb5c41083331162 0x9c05780c10b7a 0x92c12484f5014e 0x1dc018864100c2))) (q (q (w 0x18a40bf802e80c7 0x9c031866d007e 0x3042de80af09ea 0x19040308077014e) (w 0x37a017c6710062 0x644022824d049e 0x93c124837c808b 0x1dc41ff862880c7)) (q (w 0x79c07380630cea 0x18402281e103ca 0x190401785fb016a 0xbe10f86710062) (w 0x6a2018c26901d5 0x8ac1bb802f047e 0x1442022c185030e 0x1f6c05640638162))))) (q (q (q (q (w 0xffa039c1dd0fba 0xc340a6407f9202 0x1de41d282d508ae 0x54404481eb0362) (w 0x1d3c0a383ff036a 0x24603f821b024a 0x29e0e383550235 0x209a058c1450331)) (q (w 0x30446340b582ca 0x34e017812a8183 0x65a06fc02f0971 0xbc29440ff805e) (w 0x4ae01784b0822f 0x1d209ec02f087d 0xbc0654075805e 0x3e017800e8197))) (q (q (w 0x9da0a0c02f0685 0x5e40ba402f805e 0x541b741458002 0x53614b808309c2) (w 0x23a20a7c3a70c19 0x14740e082430312 0x4840364193813e 0x1ae18a831b00d6)) (q (w 0x1b60bf802902d5 0x486040807706c9 0xb6c15e80af0a42 0x5fe01c887a82d7) (w 0x5fa0cbc31f0ba1 0xe1c0bc8121077e 0x2760f7809c82ff 0x19ac101816b0d56)))) (q (q (q (w 0x195403b860f0102 0x5ae1c3817902fe 0x2095c12b0975 0x774180417f840a) (w 0x50e0a188ea8333 0xe4011849f0ec5 0x109c0a1829b0106 0x6d4139804c8047)) (q (w 0x153c12282470086 0x6fc45a404d8a26 0x11440aa804c8353 0x63c04b41b188a6) (w 0xee41984097868a 0x4740ab418f865e 0x16208ec17502ee 0x55e05784b50f26))) (q (q (w 0x20c0ab83831131 0x1e4c13a4157815e 0x5d60ab8323015e 0x5d40b382af0165) (w 0x55e0418157015e 0x2ca0bac3650459 0x854057816707de 0x99c03580ea8167)) (q (w 0x1740578109065a 0xc3c02c406b81e6 0x1742084c3a1062e 0x1ac00640b7816e) (w 0xe3405b8747061e 0x12ac07e83c30212 0x9404b400d815e 0xe441e1834f00ee))))))))) (q (q (q (q (q (q (q (q (w 0x36402c4025815e 0x32035c0af00b3 0xc62006c06b004a 0xe3c00883bb0eae) (w 0x3405780770efa 0x2cc0ab80af00b2 0xc440ae8746801b 0x1cda012c0b3001a)) (q (w 0xb4059802500ba 0xdc000400d801a 0xde3908000804b 0x111a02cc4bd022d) (w 0x1c0d1406b82c2 0x8940874005800a 0x25e1128244800f 0x4ca057c26f07a5))) (q (q (w 0xb7c0cf40b3847a 0x36608e88b4816f 0xc7416d87c50c9d 0x42646a81d481fb) (w 0x36608181a901b1 0x170a031c1fb00c5 0xf4072410f8762 0xb8c033403d84d6)) (q (w 0x48c32e40678312 0x114a072c669064e 0x2026c2d5009a 0xf7422740d981b2) (w 0x37c273411787b6 0x4762bd804c81bf 0x422091c2d50829 0x4ce1128223030e)))) (q (q (q (w 0x25e28980970239 0x1aaa0abc0710e5d 0x2542a7868f08ae 0x1964091865c82bb) (w 0x7600e816e8247 0x5861ed83dd10bd 0x4aa099c1330835 0x33c3eb412b8446)) (q (w 0x5be0f786d282cf 0x241c19a84730089 0xc9c07281b90836 0xcd407f40458c7e) (w 0xb5411c8457039a 0x11432d40ff82c2 0x144c32f86150cd2 0x4ca022c0950b2a))) (q (q (w 0x66c0dc81ef0112 0x144c356861d0c9a 0x4ce05084bf012a 0x4b609681530849) (w 0xbd4229815505f1 0x101c0fa81f9047a 0x21cc00580f682a7 0x8cc096818109a2)) (q (w 0x17942ea85e9078e 0xa7c000400b8bd6 0x86c0a983fe81ef 0x1cb40988516825b) (w 0x12f42c884748263 0x5560db889a82a7 0x13e22b8371009d 0x20b0c18d117d))))) (q (q (q (q (w 0x1ffc075415f82be 0xb54347417781e6 0x6a60c382468347 0x6a20dec2d50cb1) (w 0x12a435541a983d6 0x58e3ed8162837f 0x2542bd81b10381 0xcbc17f80308363)) (q (w 0xd1c09b4031865a 0x2da09bc3e9038e 0x2f40bb40b78676 0x2f6075826701e6) (w 0xd5a00ac0150601 0x3ce0ff82e9040a 0x9420bbc9110819 0x101c1ba8373016e))) (q (q (w 0x1a0c33f868d078e 0x2de05088030d0e 0x4943a7847908ad 0x7561568136839b) (w 0x209cc1390001 0xe400041038206 0xce01980008073 0x201fc03f0001)) (q (w 0x5942db41e5879a 0x80e43c800083ff 0x2102c77b0001 0x1e54000420b9196) (w 0x41e0b28106841b 0xdfa020c0410001 0x594151421382ca 0x2a60b280a8842b)))) (q (q (q (w 0x210bc3af0001 0xd3400042198f9a 0x5960b28168843f 0x20b4c3b70001) (w 0x4fc000411f823e 0x3060608000827f 0x20b5c16b0001 0x50c00040238046)) (q (w 0x3ce07980008287 0x1972000c03d0001 0xfc12b403d808a 0x5e439c80e701e2) (w 0x27c0dc813303b6 0x73c01e819b039e 0x51201ec14d001a 0x76c13182db01ce))) (q (q (w 0x2fc3be4045813e 0xfc0228561028b 0xac21c80ba8457 0xc09384c90866) (w 0x72c39481d901f2 0x8ac0c0872d01e2 0x15ec289819b0572 0x27c0ed84f3012a)) (q (w 0x1b14007860d001a 0x1aa431186b90d36 0xa0c0a6803d0cd2 0x73c048811e807b) (w 0x173a01ec03d001a 0xb6c02281890066 0x894204813c8457 0x2cc0e082b508a2)))))) (q (q (q (q (q (w 0x8ce0bf85ba827b 0x3403389110112 0x198c32e8095046a 0x8d60e783270cd2) (w 0x4c208fc1cf023d 0x19a420381cf064e 0x198c08f800d01e2 0x88c0a9403d807a)) (q (w 0xc4c2ca8187030a 0x4c60f780950372 0x54e0068089023d 0xc0e280bb0055) (w 0x134c0ec84c90aea 0x76c112820901f2 0x7a42bd827b09e6 0x86c0e581c903d6))) (q (q (w 0x6041ff8095013e 0x3435c86230572 0x1aa4362811f1126 0xae0e7803d02a6) (w 0x24201ec2270011 0x3408f802b039e 0xa3409480bc8057 0x2f616c84c08177)) (q (w 0x87a0a9c4ab0055 0x1120c3c5bb00ee 0x1f2c2e881310066 0xd940c386250d7a) (w 0x7bc0dc83130312 0xae04481530056 0x16ec20381890179 0xaa05ec6630cb2)))) (q (q (q (w 0x54c369402b801a 0x54e254802b8056 0x1854331823b0e51 0xf7c1ec8458830f) (w 0x4d402480de846f 0x75c00180d10296 0x72c394826303a6 0x3a446d400381e2)) (q (w 0x66c11282630446 0x24c00186630c3a 0x7a40c340038302 0xffc0c0821b0352) (w 0x13cc04a85130cbe 0x10143714049813e 0x97c17d83f30612 0x76402b832f065a))) (q (q (w 0x284401809f03b6 0x37e0a9866a8127 0x17c40e0814506c9 0xfc02280b303da) (w 0x27c2628153083a 0x66c0508587046e 0xcc2e840e981be 0x4f416d80450312)) (q (w 0xb5411c8457061a 0x3a435586c70d1e 0x15ec2628587046e 0x25404f80a10a9e) (w 0x37c0cd8153083a 0x24e1aa809281bf 0x79c36385f101e2 0x25428983ff0a0a))))) (q (q (q (q (w 0x107406f80490336 0x12b400681530056 0x13c34740df8056 0x13e04a854f0d56) (w 0x14340e5825f01b9 0x28440186c70302 0x14414a83c501bb 0x54c027811f02a6)) (q (w 0x2ec06e404f81be 0x135c0ec80d500ae 0x86c07c85f10412 0x3c43eb83ff0a0a) (w 0x107431286bd0d8e 0x76c27980950a26 0xa41774051813e 0x1a7400781cb0c1e))) (q (q (w 0x1af436381810d1e 0x12402780510c4a 0x54c20e811f0d56 0x3401584ad01be) (w 0x89407684bc8057 0x7b41af81f304c6 0x76c04a8513005e 0x2842c38237013e)) (q (w 0x6942f8402f8336 0x13e1b2835e8093 0x146015826b02d1 0x3940bb83530465) (w 0x2ee32e81bd0cd2 0x8bc11581891225 0x73c0cf8229099e 0x10a42e140d58622)))) (q (q (q (w 0xc441ab80d50ef2 0xef400440d5839e 0x3761ab82e9021e 0xcc0bf84cf0089) (w 0x144c06a82dd01ba 0x73c05d8023012a 0x30c10c402380a2 0xd940b78312808b)) (q (w 0x8e01184ab008a 0x88c08680cf0211 0xc4c16d8263044a 0x161c11b809f03b6) (w 0x8a028c19b0142 0x2243344023801a 0x8a06ec02301ab 0x8940d040df8112))) (q (q (w 0x86c05081eb03d2 0x37c31186b907fe 0x8c01583e9083a 0x8e00680dd0336) (w 0x10140eb881d089d 0xa2c07381790872 0xca40f2820b0fca 0x15c02e8199099e)) (q (w 0x8c0ee81cf00e6 0x2a403940dd8056 0xac06e80a983ba 0x3da011c023039e) (w 0x12a401140dd83ba 0x58a074c35d01bf 0x3a606f80e90522 0x1a422e80710f75))))))) (q (q (q (q (q (q (w 0x3b605085870336 0xbec24d83f70655 0x116422e81e708de 0x76c1e2819b106e) (w 0x3de0508587013e 0x3e606f84490285 0x6f4084c1810361 0x3dc086c6150cb2)) (q (w 0xc402b80f90d56 0xfa40068201020a 0xac06f80230912 0x10bc076403181d2) (w 0x37c33583c5024e 0xc414880e9086a 0x3a415982fc81d3 0x752018c0310522))) (q (q (w 0xc401180e9807e 0x25c35540318056 0x161c11b80b30c4a 0x2843478051098a) (w 0x2ce0cd8095013e 0xac20e866b07d2 0x3406f80230912 0xb3c48e40318062)) (q (w 0x3de06f866a81db 0x86c0d481e9082d 0x66c11b862507fe 0x25405085130b0e) (w 0x3dc24483e9083a 0x3406f80230056 0x802018c03101ef 0x8c0158295088a)))) (q (q (q (w 0xaa018c0310272 0x3dc018802301d2 0xb5408480b28063 0x19ac20e86250d1e) (w 0x37c01883e90912 0x37c355802b0046 0xc601184ad001a 0x8c01884a901b9)) (q (w 0xac01880a90056 0x12a411a4023839e 0xf4116402b8cd6 0x8c2018c07100f6) (w 0x81402b883700ba 0x85c093806900e2 0xf604f81db039e 0x1b2c34480ff0d81))) (q (q (w 0x2542bd854f0d4a 0xbec018836a8153 0x66c050858708ba 0x2ce09986c48063) (w 0xdc41c480f305b9 0x2a405983c70062 0xf404a8513039e 0xc625480230056)) (q (w 0x3d402581850255 0x20dc16d8313019e 0x8dc04f81db04c6 0x6a405085870336) (w 0x452025c0950a26 0x7b434d814104c2 0x10c16a804b091e 0x8dc04a854f016e))))) (q (q (q (q (w 0x161c22c845d0616 0x15b4150819b0142 0x73c05983c7014a 0x1de4025404381e6) (w 0x2cc1e3845d0086 0x2842c381cf0152 0xf401884a90336 0x5d2018c02b0046)) (q (w 0x115a01ec07100f6 0xbec04a854f08d2 0x2842c383c708ba 0x1b34363868f0336) (w 0x8c018803d029a 0xf601886ab0056 0xda404d840100a5 0x8400982570f6e))) (q (q (w 0x15c0ec80e7006e 0xd9410281450182 0x1a410780710442 0x73c01f8217024e) (w 0x66c04f84c503b6 0x17c2009c0310056 0x1a740e6802f0452 0x4c31286c70d1e)) (q (w 0x1aac0158031007a 0x12ac009c00d0062 0x12a017c66b0057 0x161c1e3845d02de) (w 0x8b2018c19b0142 0x254289841b02e6 0x66c011809f098a 0x73c01880b2807b)))) (q (q (q (w 0xac3668013095a 0x4e006802f0046 0x34c26a819d07e1 0x5b43eb814b000a) (w 0x101c205844303d2 0xb9c33283ff01e2 0x185432f86630692 0x13cc04a8513039e)) (q (w 0x2842c38803013e 0x24a002c0130046 0xc2f580f103ce 0x76c04a85130d82) (w 0x142c3819b046e 0x27c27980a10026 0x141436584890046 0x4c04a85130112))) (q (q (w 0x8f413140038046 0x66c0dd80f10766 0xac25480b28057 0x13cc0e780050006) (w 0x34009809f03b6 0x1b32002c66b0007 0x1b1a017c0030046 0xc002802f0056)) (q (w 0x27c27981db0026 0x46c25580ba8007 0xc01181df039e 0x8a430640058952) (w 0x7bc01e8561044e 0x16c2009c3e900a2 0xccc23e8025011e 0x104c0e380a7026e)))))) (q (q (q (q (q (w 0x142548012804b 0x19ac002c00d0006 0x25c0bf82408057 0xbe355868f0be2) (w 0x7b40f780950c4a 0x153c0e7802500a2 0xfa402881ed012a 0x14001801303be)) (q (w 0x4a002c02b0046 0xc0158005095a 0x3440b34005801a 0x1cb425483268027) (w 0x73c33580950a26 0x6041c24025800a 0x39c201807e8057 0x2243eb8779009a))) (q (q (w 0x144c1f481810e5a 0x13cc00980950af6 0x73c10d8225013e 0x77c0e7802b025e) (w 0x12a4018c0950a26 0x8c00280030956 0x29c347403d804a 0xc4244804d0092)) (q (w 0xc1f481df0d56 0x6ec11280950af6 0x1b340cd81810026 0x27c2798025007a) (w 0x1cb404e80050046 0x1404a8513007a 0x8cc4884003801a 0x197433480e500ce)))) (q (q (q (w 0x12ac0e784a9012a 0xaa410040058cd6 0xc601f802584d6 0x71a002c0d50009) (w 0x12a4002403d834e 0x9640d38182800b 0x19aa021c201038e 0x10840374005800a)) (q (w 0x1b41cd802905b2 0x1600680048097 0x1b2a026c4070261 0x1ac430f87d90262) (w 0x80c00a820480a3 0x8c1e881cf007e 0x17142da804c802b 0x1360dc81890b92))) (q (q (w 0x180425186030195 0x1340bf83110c0e 0x25428981ef0a22 0x5040c481a4809b) (w 0x45418882610b9e 0xb5413e83730c1a 0x1a6c34680f3001e 0x1b1431186a9074a)) (q (w 0xb0c00a804d0d72 0xf4402880950a9e 0x8c0018005039e 0x1440c08410801f) (w 0x13cc00280030112 0x340078023013e 0x170c0fb85b0801f 0x62400482290622))))) (q (q (q (q (w 0x144c0f781b90a22 0x1b940324015812a 0x5ea026c2290622 0x1834113819302fe) (w 0x25428981cf009a 0x5600280150d52 0xb0407e8075050d 0x157407781d10796)) (q (w 0x25c3eb827101ae 0x24240f48225097a 0xac0d486b90d52 0x60404483ff0436) (w 0x144c2bd84f30026 0x73c00a8095013e 0xfa400280030046 0x71a007c00d001e))) (q (q (w 0x12a4007401586aa 0x1360b783fe8057 0x6140f9833d00b1 0x1242f8830d06ea) (w 0xb3c02e82e9033e 0x5ac01b820d0d3a 0x1400181cf0586 0x6a435e862507a2)) (q (w 0xac01180950a26 0xc441208048806f 0x73c16181cd0452 0x1a3c01183d10006) (w 0x3a001c02b006e 0x13a018c0030062 0x254312802f0622 0x1a3c04b81890ba2)))) (q (q (q (w 0x1431280950062 0xfa400784890056 0xe01586ab0006 0x60436683b30d8d) (w 0xac002809f09e6 0x1a3a011c0230006 0x18940248097002a 0x12240158005012a)) (q (w 0x60401183e9001e 0x3401586ab0006 0xd92002c4ab0007 0x5bc0018313008a) (w 0x3e00184ad000a 0x1600780050099 0xe00284ad0005 0x16366804b0ba1))) (q (q (w 0x1954001c00d0005 0x7c420781c0801f 0x1a4409f8009044e 0x81403e865d0106) (w 0xc01f815100c2 0x5600181508013 0xfc00a806101b1 0x3a004c0090047)) (q (w 0xae004800f8952 0xcb439f81c30935 0x7f402f835503c6 0x2e402080cd05ca) (w 0x18427a80ab027e 0x260048015007e 0x3400480010055 0x4255815e8003)))))))) (q (q (q (q (q (q (w 0xae25680008013 0xbe2dd83630851 0x2a018c4ab0001 0x4440fa81fb11c2) (w 0x19ac18986d30382 0x200c2b6803106ca 0x11401580a1014a 0x540008003007e)) (q (w 0x6341da40098012 0x400a800900c2 0x1a8a000c023001a 0x2542bd869f025a) (w 0x2604f84f30026 0x400a806103fd 0x2600486a88017 0x1f4004806102c1))) (q (q (w 0x2c00a8001083a 0x1b02004c00d0076 0x2542bd86b1025a 0x2e04f84f30026) (w 0x60410a81ab074d 0x121c24280c9005e 0x64416040238156 0x18427a80b500e2)) (q (w 0xc601381128057 0xd8a005c00b0d95 0x19741ff802300b6 0x2c03e802b0cd2) (w 0x8e00a80010012 0xbc015c05b0511 0x9c01a80310302 0x2c04f84f30046)))) (q (q (q (w 0x340008009002a 0xad415281c48013 0xf2422c848d06ce 0x12f4104855d0aee) (w 0x15ec279858701f6 0x284111822503f2 0x86c1ff8095013e 0x88c003400b8302)) (q (w 0x27c10d83ff09e6 0x5f42f740078302 0x54030815a8047 0xc2d180098012) (w 0xc62548008805f 0xd0201ac0e10011 0x4840c882110e1a 0x18427a80b500e2))) (q (q (w 0xbc01880350076 0xec01240018002 0x600680090002 0x20c10640098346) (w 0xb4c08181af00c2 0x9600a800100c2 0xffc0f3810703c5 0xb541ca402f80c2)) (q (w 0x10dc48484150246 0x7c03b818f07f2 0x6b406d802f0106 0x39c27a87d7024e) (w 0x13cc14481e3004e 0x86c04f81e70292 0x54030800107fe 0x41a00fc0250302))))) (q (q (q (q (w 0x1dc1ca402f81b6 0xbc1f4810d023a 0x39c3eb81ad0296 0x9c0f181e109ea) (w 0x86c144801303ce 0x27c279818107fe 0x1840008025012a 0x7e00f8489002a)) (q (w 0xbe00083970cb1 0x23cc01783950e5d 0x1962018c0010cb2 0xcb422b82fb0526) (w 0x146c19984ff0e9e 0xd94221808b0a26 0xd60c080010b12 0x60420a86230361))) (q (q (w 0x604144403785aa 0x180201dc061004e 0x89c0148925032a 0x60404f821b0512) (w 0x4340865d00c2 0x7c01fc0030c8e 0xe406c401f804a 0xe6030807d004b)) (q (w 0xc0c0048333033d 0x5401c80610952 0x4fc2c44041803e 0x104254800905d2) (w 0x2600a803900c2 0x400185a30121 0x106004807d0073 0x126000806102a9)))) (q (q (q (w 0x174404f84190d1d 0x12a40308035075a 0xe402080490002 0xe60048181003e) (w 0xc04684150ca5 0x55c08c40418002 0xd5c1d68031072a 0x1964346802f082a)) (q (w 0x18403981810002 0xe400f80090082 0xe41f48009006e 0x131a007c00f005f) (w 0x14f40c540318002 0xeb42e880290512 0x1cc01884a9006a 0x6040078061010e))) (q (q (w 0xe40008009005e 0x1840124009803e 0x180403185e2801f 0x5c42e183ad02fe) (w 0x51c04f87b30a3a 0x197400186470d52 0x240df80010d02 0x191a012c009007e)) (q (w 0x940018009001e 0x18041428730801f 0x1a940978165075a 0x604030808700e6) (w 0x191c32e8025001e 0x4001801f0012 0x198c17685ba8013 0x3e00086690cb2)))))) (q (q (q (q (q (w 0x91200fc4ad0011 0x27c28e83650482 0x87c019801c804b 0x12ac1b28025048a) (w 0x24022809f0a3a 0xd8c014802a803b 0x3c05e85bb0b06 0x5400086690cb2)) (q (w 0x53a007c01d0302 0x9610d83ff044e 0xa6004835b0029 0xec41184870049) (w 0x740048061013e 0x7c0148015001e 0x1d2400b8100801f 0x8c46d4029818e))) (q (q (w 0x161c1ff81b50016 0x82409782250142 0x51c3d98117000e 0x12005c21b0302) (w 0xc8404c890b0726 0x6c0088311004e 0x30c005838f002e 0xd8c0038025024e)) (q (w 0x1d8408b80130052 0x51c29d82210f66 0xc092821b07fe 0x3c00083e90012) (w 0x7c00e8181002a 0xe1038001801a 0x2002c0850001 0x1e400040078102)))) (q (q (q (w 0x2e10e80008013 0x230a007c5570001 0x150c00040038006 0x5e14e8000802b) (w 0x200ec37b0001 0xea4000401f82b2 0x9649980008047 0x2013c41f0001)) (q (w 0x2c400040298efe 0xae04880268003 0x1f5c0a582b10005 0x60410d872d03d6) (w 0x12a4000400381e2 0x1f9c19487008003 0xc62c4815c805f 0x77c0118021005e))) (q (q (w 0x12a4013802d015a 0x1a3a00bc0170622 0x72408580cf0362 0x2b402e83570302) (w 0x122401181270032 0x5c01384a907d2 0x1aac1f68456802f 0x8c18880210d1e)) (q (w 0x86092874f0952 0x604011812701c5 0x5e0138021002e 0x1600280090061) (w 0x13d2004c4a9002e 0x2400bc09f0076 0x162548005004e 0x2639681ed0be1))))) (q (q (q (q (w 0x9c27d805d0caa 0x12a4002809f0a3a 0x22e40024021800e 0x1600680070042) (w 0xffa010c0270122 0x13ec02e8023899e 0x160108005004e 0x238c0238415054d)) (q (w 0x4943a783ff0ef2 0x1600380048043 0x1c0028017004d 0x8c2568005801a) (w 0x1d240138017004e 0x16003800d000a 0x200bc4a90055 0x3a000c00503ba))) (q (q (w 0x144c004400f836e 0x1400e8151012a 0x7401184a9004e 0x260068027000a) (w 0x21243f382ab0745 0x7600280af036e 0x24002805d06a1 0x153c0cb86aa8047)) (q (w 0x174378402f812a 0x1ac00540318012 0x6c0088019056e 0x4a400380eb015a) (w 0x24002805d1152 0xe7406282f10952 0x12a40048031017e 0x9c02180230002)))) (q (q (w 0x2e05f80148003 0x4a4048803d0305 0x24002802700ba 0x4ea000c00d0002) (w 0x92008c009005a 0x2200ac009017e 0xb8c474401990ae 0x53410a80210ef2)) (q (w 0x12a400a8011002e 0x9b402a4011804e 0x8a41aa80a3065e 0x24062800500ba) (w 0x2400ac0c50052 0x2f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15503982774),(1,53175245381571359578572550772837597216),(2,115),(3,155),(4,152),(5,12617752729),(6,33),(7,15772377202),(8,139103254790176),(9,20267261987),(10,136904633950353),(11,16711991441),(12,1695889),(14,9298280533716677386396),(15,100615649935474),(19,46),(20,1695904),(21,136353267761184),(23,1135030261064106016),(35,1585320401323032608),(72,1117005969499742240),(118,15772278865),(166,1794255),(168,1490998),(217,3837359667078345654304),(265,79168864116768),(276,1286297),(427,123159127916625),(488,15705358563),(633,3547439),(654,3547457),(708,1135030266030686301),(918,175925618925600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x1b1c0da800302a1 0x13cc39682450026 0x6cc2ac83db0a3a 0x16243558027008e) (w 0x10740048229001e 0x40088181000a 0x5c1ab8003804e 0x3b4001400f8002)) (q (w 0x640484003801e 0xc257400f804e 0x5400740038022 0xba007c0010012) (w 0x8a400e80138b12 0x4400083d10012 0x22000c00f0006 0x84c11080130016))) (q (q (w 0xe013800f0022 0xc0a680010121 0x12b4000c00d004e 0x406380290056) (w 0x7a000c00d0012 0x14000805b000e 0x12 0x0)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h32 h55 h56 h59 h61 h62 h69 h79 h95 h96 h107 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z1441 u96 96),(R (R Z2645 u119 119) u123 123),Z3952⟩,⟨(R u79 (R u69 Z658 69) 79),(R u98 Z1839 98),Z2998,Z4105⟩,⟨Z952,(R u107 Z2093 107),Z3577,Z952⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2358,Z3831,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1500,Z2710,Z4011⟩,⟨(R u79 Z755 79),(R u34 Z1910 34),(R u128 Z3219 128),Z4134⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3632,(R u82 Z1010 82)⟩,⟨Z1260,Z2380,Z3875,Z1260⟩⟩,⟨⟨Z399,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2787,Z4036⟩,⟨(R u79 Z805 79),(R Z1984 u55 55),Z3335,Z4153⟩,⟨Z1064,Z2243,Z3726,Z1064⟩,⟨(R u82 Z1319 82),(R u128 Z2481 128),Z3908,(R u82 Z1319 82)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z1752,Z2947,Z4058⟩,⟨(R u82 Z912 82),(R u56 Z2030 56),Z3517,(R u82 Z912 82)⟩,⟨(R u82 Z1120 82),(R Z2302 u61 61),Z3786,(R u82 Z1120 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3930,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1452,(R u56 Z2653 56),Z3956⟩,⟨Z671,(R Z1877 u5 5),Z3071,Z4109⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z2119 34),Z3594,(R (R Z967 u67 67) u81 81)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2365,Z3841,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z310,(R u32 Z1512 32),(R (R Z2726 u55 55) u61 61),Z4020⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1932 98),(R u128 (R u127 Z3291 127) 128),Z4139⟩,⟨Z1025,(R u107 Z2211 107),Z3641,Z1025⟩,⟨(R (R Z1282 u73 73) u81 81),(R u63 Z2396 63),Z3883,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R u1 Z1663 1) 34),(R Z2805 u120 120),Z4042⟩,⟨(R u79 Z812 79),(R (R Z2008 u111 111) u119 119),Z3382,Z4159⟩,⟨(R u18 Z1077 18),(R u107 Z2253 107),Z3741,(R u18 Z1077 18)⟩,⟨(R u82 Z1329 82),Z2511,Z3912,(R u82 Z1329 82)⟩⟩,⟨⟨Z599,(R u107 Z1780 107),(R (R Z2960 u123 123) u125 125),Z4063⟩,⟨Z922,Z2042,Z3536,Z922⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2324 u111 111),Z3800,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u32 Z1395 32),Z2594,Z3934,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1470 u31 31) u61 61),Z2671,Z3981⟩,⟨Z713,Z1886,Z3091,Z4124⟩,⟨(R u18 Z981 18),(R u34 Z2132 34),Z3613,(R u18 Z981 18)⟩,⟨Z1235,Z2370,Z3849,Z1235⟩⟩,⟨⟨(R u69 Z330 69),Z1534,(R (R Z2747 u119 119) u125 125),Z4026⟩,⟨(R u32 Z789 32),(R u98 Z1943 98),Z3317,Z4143⟩,⟨(R Z1044 u5 5),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3651,(R Z1044 u5 5)⟩,⟨(R u18 Z1293 18),(R Z2456 u64 64),Z3895,(R u18 Z1293 18)⟩⟩,⟨⟨(R Z483 u2 2),(R u34 (R Z1729 u2 2) 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4047⟩,⟨(R u18 (R u1 Z836 1) 18),Z2013,Z3488,(R Z4166 u62 62)⟩,⟨(R u18 Z1088 18),(R u107 Z2257 107),Z3760,(R u18 Z1088 18)⟩,⟨Z1343,(R (R Z2537 u81 81) u97 97),(R Z3917 u62 62),Z1343⟩⟩,⟨⟨Z618,(R u34 Z1811 34),Z2968,Z4085⟩,⟨Z935,Z2055,Z3542,Z935⟩,⟨(R (R Z1177 u95 95) u119 119),Z2329,Z3806,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1404,(R (R Z2616 u55 55) u59 59),(R Z3939 u62 62),Z1404⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1495 u95 95) u125 125),(R Z2696 u120 120),Z3999⟩,⟨Z721,(R u69 Z1894 69),(R (R Z3096 u59 59) u64 64),Z4130⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3617,(R u82 Z998 82)⟩,⟨Z1247,Z2376,Z3861,Z1247⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),Z1546,Z2753,Z4031⟩,⟨Z795,Z1958,Z3325,Z4149⟩,⟨Z1053,Z2239,Z3684,Z1053⟩,⟨(R u18 Z1303 18),(R u128 Z2473 128),Z3901,(R u18 Z1303 18)⟩⟩,⟨⟨Z520,(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),Z4053⟩,⟨(R u82 Z906 82),(R u56 Z2021 56),Z3495,(R u82 Z906 82)⟩,⟨(R u82 Z1107 82),Z2281,Z3764,(R u82 Z1107 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3923,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z647 79),(R u98 Z1828 98),Z2992,Z4097⟩,⟨Z940,(R Z2063 u120 120),Z3564,Z940⟩,⟨Z1182,Z2344,Z3823,Z1182⟩,⟨(R u32 Z1412 32),Z2636,Z3945,(R u32 Z1412 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z1442 u96 96),(R (R Z2646 u119 119) u123 123),Z3953⟩,⟨(R u79 (R u69 Z659 69) 79),Z1852,Z3015,Z4106⟩,⟨Z961,Z2096,Z3579,Z961⟩,⟨(R u56 Z1192 56),Z2359,Z3832,(R u56 Z1192 56)⟩⟩,⟨⟨(R u69 Z244 69),(R u32 Z1501 32),(R (R Z2721 u55 55) u61 61),Z4013⟩,⟨(R (R u79 Z771 79) u95 95),(R u34 Z1911 34),Z3222,Z4135⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3633,(R u82 Z1011 82)⟩,⟨Z1262,Z2381,Z3880,Z1262⟩⟩,⟨⟨Z400,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2788,Z4038⟩,⟨(R u79 Z807 79),Z1985,Z3337,Z4155⟩,⟨(R u69 Z1065 69),(R Z2247 u43 43),Z3733,(R u69 Z1065 69)⟩,⟨(R u82 Z1323 82),(R Z2483 u111 111),Z3909,(R u82 Z1323 82)⟩⟩,⟨⟨Z565,(R Z1768 u43 43),Z2948,Z4059⟩,⟨(R u82 Z914 82),(R u56 Z2031 56),Z3519,(R u82 Z914 82)⟩,⟨(R u82 Z1121 82),Z2307,Z3787,(R u82 Z1121 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3931,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1455,(R u56 Z2654 56),Z3958⟩,⟨Z694,Z1880,Z3085,Z4111⟩,⟨Z970,(R u34 Z2125 34),Z3595,Z970⟩,⟨(R (R Z1232 u96 96) u120 120),Z2367,Z3842,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R Z1525 u62 62),Z2732,Z4022⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1936 98),(R u128 (R u127 Z3293 127) 128),(R Z4140 u62 62)⟩,⟨Z1027,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3642,Z1027⟩,⟨(R (R Z1285 u73 73) u81 81),Z2435,Z3884,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 (R u1 Z1666 1) 34),(R u56 Z2878 56),Z4043⟩,⟨Z814,(R (R Z2009 u111 111) u119 119),Z3417,Z4160⟩,⟨(R u18 Z1081 18),(R u107 Z2254 107),Z3745,(R u18 Z1081 18)⟩,⟨(R u82 Z1331 82),Z2512,Z3913,(R u82 Z1331 82)⟩⟩,⟨⟨Z613,(R u107 Z1789 107),(R (R Z2961 u123 123) u125 125),(R Z4064 u62 62)⟩,⟨Z924,Z2044,Z3538,Z924⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3801,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u32 Z1399 32),Z2597,Z3935,(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1471 u31 31) u61 61),Z2681,Z3983⟩,⟨Z715,(R u69 Z1887 69),(R (R Z3092 u59 59) u64 64),Z4126⟩,⟨(R u18 Z983 18),(R u34 Z2134 34),Z3614,(R u18 Z983 18)⟩,⟨Z1236,Z2371,Z3854,Z1236⟩⟩,⟨⟨(R u79 Z334 79),Z1535,(R (R Z2748 u119 119) u125 125),Z4027⟩,⟨(R u32 Z791 32),(R u98 Z1948 98),Z3318,Z4144⟩,⟨(R Z1046 u5 5),Z2223,Z3665,(R Z1046 u5 5)⟩,⟨(R u18 Z1297 18),(R Z2458 u64 64),Z3896,(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1735 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4048⟩,⟨(R u18 (R u1 Z838 1) 18),Z2016,Z3489,(R Z4167 u62 62)⟩,⟨(R u18 Z1089 18),(R u107 Z2258 107),Z3761,(R u18 Z1089 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2538 u81 81) u97 97),Z3918,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z628,(R u34 Z1813 34),Z2969,Z4088⟩,⟨Z936,(R Z2060 u120 120),Z3543,Z936⟩,⟨(R (R Z1179 u95 95) u119 119),Z2330,Z3809,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u32 Z1406 32),(R (R Z2619 u55 55) u59 59),Z3941,(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1496 u95 95) u125 125),(R Z2699 u120 120),Z4002⟩,⟨Z722,(R u69 Z1898 69),(R Z3121 u123 123),Z4131⟩,⟨(R u82 Z1000 82),(R u98 Z2152 98),Z3618,(R u82 Z1000 82)⟩,⟨Z1248,Z2377,Z3864,Z1248⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),(R Z1552 u96 96),(R u56 Z2756 56),Z4032⟩,⟨(R u32 Z796 32),(R Z1979 u55 55),Z3327,Z4150⟩,⟨(R u69 Z1057 69),Z2240,Z3686,(R u69 Z1057 69)⟩,⟨(R u18 Z1306 18),(R u128 Z2475 128),Z3902,(R u18 Z1306 18)⟩⟩,⟨⟨(R u79 Z544 79),(R u98 Z1740 98),(R (R Z2935 u59 59) u61 61),Z4055⟩,⟨(R u82 Z907 82),(R u56 Z2025 56),Z3496,(R u82 Z907 82)⟩,⟨(R u82 Z1109 82),(R Z2297 u61 61),Z3765,(R u82 Z1109 82)⟩,⟨Z1370,(R u34 (R u18 Z2557 18) 34),Z3924,Z1370⟩⟩,⟨⟨(R u79 Z648 79),(R u98 Z1829 98),Z2994,Z4099⟩,⟨Z941,Z2064,Z3572,Z941⟩,⟨(R u32 Z1184 32),(R Z2354 u62 62),Z3826,(R u32 Z1184 32)⟩,⟨(R u32 Z1413 32),(R (R Z2641 u119 119) u123 123),Z3947,(R u32 Z1413 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z1446 u96 96),Z2647,Z3954⟩,⟨(R u79 Z660 79),Z1866,Z3016,Z4107⟩,⟨(R (R Z964 u67 67) u81 81),(R u107 Z2102 107),Z3589,(R (R Z964 u67 67) u81 81)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2361,Z3835,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u69 Z282 69),(R u32 Z1502 32),(R (R Z2722 u55 55) u61 61),(R Z4015 u62 62)⟩,⟨(R (R u79 Z772 79) u111 111),(R u34 Z1917 34),(R Z3228 u125 125),Z4136⟩,⟨Z1021,(R u107 Z2200 107),Z3635,Z1021⟩,⟨Z1268,(R u63 Z2385 63),Z3881,Z1268⟩⟩,⟨⟨Z401,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2789,Z4040⟩,⟨(R u79 Z808 79),Z1991,Z3339,Z4156⟩,⟨(R u69 Z1069 69),(R u107 Z2250 107),Z3735,(R u69 Z1069 69)⟩,⟨(R u82 Z1325 82),Z2488,Z3910,(R u82 Z1325 82)⟩⟩,⟨⟨Z581,(R Z1770 u43 43),Z2958,Z4060⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2039,Z3521,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1129,Z2309,Z3789,Z1129⟩,⟨(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3932,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1464,(R u56 Z2664 56),Z3959⟩,⟨Z695,Z1881,Z3086,Z4112⟩,⟨(R u18 Z971 18),(R u34 Z2128 34),Z3596,(R u18 Z971 18)⟩,⟨(R (R Z1233 u96 96) u120 120),Z2368,Z3847,(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),Z1532,Z2733,Z4024⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1937 98),(R u128 (R u127 Z3296 127) 128),Z4141⟩,⟨Z1032,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3644,Z1032⟩,⟨(R (R Z1286 u73 73) u81 81),Z2446,Z3885,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 (R u1 Z1668 1) 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4044⟩,⟨(R Z829 u96 96),(R (R Z2010 u111 111) u119 119),Z3452,(R Z4161 u62 62)⟩,⟨(R u18 Z1083 18),(R u107 Z2255 107),Z3756,(R u18 Z1083 18)⟩,⟨(R u82 Z1332 82),Z2513,Z3915,(R u82 Z1332 82)⟩⟩,⟨⟨Z614,(R (R Z1795 u67 67) u97 97),(R (R Z2964 u123 123) u125 125),Z4079⟩,⟨Z926,Z2046,Z3539,Z926⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3803,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u32 Z1400 32),Z2610,Z3937,(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1473 u31 31) u61 61),Z2682,Z3985⟩,⟨Z718,Z1892,(R (R Z3093 u59 59) u64 64),Z4127⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3615,(R u18 Z985 18)⟩,⟨Z1239,Z2374,Z3858,Z1239⟩⟩,⟨⟨(R u79 Z335 79),Z1536,(R (R Z2750 u119 119) u125 125),Z4028⟩,⟨(R u32 Z793 32),(R u98 Z1949 98),Z3320,Z4147⟩,⟨(R Z1048 u5 5),Z2235,Z3680,(R Z1048 u5 5)⟩,⟨(R u18 Z1299 18),(R Z2459 u64 64),Z3898,(R u18 Z1299 18)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1736 98),Z2912,(R Z4049 u62 62)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u56 Z2019 56),Z3491,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1094 18),(R u107 Z2259 107),Z3762,(R u18 Z1094 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2539 u81 81) u97 97),Z3920,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z637,(R u98 Z1826 98),(R Z2990 u62 62),Z4091⟩,⟨Z937,(R Z2061 u120 120),Z3553,Z937⟩,⟨(R (R Z1180 u95 95) u119 119),Z2331,Z3813,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u32 Z1407 32),(R (R Z2620 u55 55) u59 59),Z3943,(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1497 u95 95) u125 125),Z2700,Z4005⟩,⟨(R u79 Z751 79),Z1905,(R u128 Z3215 128),(R Z4132 u62 62)⟩,⟨(R u82 Z1007 82),(R u98 Z2154 98),Z3619,(R u82 Z1007 82)⟩,⟨Z1251,Z2378,Z3866,Z1251⟩⟩,⟨⟨(R u69 Z342 69),(R u32 Z1617 32),(R u56 Z2757 56),(R Z4033 u62 62)⟩,⟨(R u32 Z797 32),(R Z1982 u55 55),Z3328,(R Z4151 u62 62)⟩,⟨Z1058,Z2241,Z3688,Z1058⟩,⟨Z1311,Z2476,Z3904,Z1311⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2938 u59 59) u61 61),Z4056⟩,⟨(R u82 Z909 82),(R u56 Z2027 56),Z3498,(R u82 Z909 82)⟩,⟨(R u82 Z1113 82),(R Z2299 u61 61),Z3774,(R u82 Z1113 82)⟩,⟨Z1381,(R u34 (R u18 Z2560 18) 34),Z3926,Z1381⟩⟩,⟨⟨(R u69 Z652 69),(R u98 Z1836 98),Z2995,(R Z4101 u62 62)⟩,⟨Z948,(R Z2086 u43 43),Z3574,Z948⟩,⟨(R u32 Z1187 32),Z2356,Z3829,(R u32 Z1187 32)⟩,⟨Z1430,(R (R Z2642 u119 119) u123 123),Z3949,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1447,(R u56 Z2652 56),Z3955⟩,⟨(R u69 Z664 69),(R Z1874 u5 5),Z3017,Z4108⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2115 u73 73) u97 97),Z3591,(R (R Z966 u67 67) u81 81)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2363,Z3837,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z300,(R u32 Z1503 32),(R (R Z2724 u55 55) u61 61),Z4017⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 Z1922 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4138⟩,⟨Z1023,(R u107 Z2205 107),Z3639,Z1023⟩,⟨Z1274,(R u63 Z2390 63),Z3882,Z1274⟩⟩,⟨⟨(R u1 Z415 1),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2801 u120 120),Z4041⟩,⟨(R u79 Z810 79),(R (R Z2005 u111 111) u119 119),Z3341,(R Z4157 u62 62)⟩,⟨Z1076,(R u107 Z2252 107),Z3739,Z1076⟩,⟨(R u82 Z1328 82),Z2499,Z3911,(R u82 Z1328 82)⟩⟩,⟨⟨Z597,(R u107 Z1777 107),(R (R Z2959 u123 123) u125 125),Z4062⟩,⟨Z917,Z2041,Z3524,Z917⟩,⟨Z1135,(R (R Z2323 u111 111) u125 125),Z3799,Z1135⟩,⟨Z1394,(R u98 (R u82 Z2587 82) 98),Z3933,Z1394⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1469 u31 31) u61 61),(R u56 Z2665 56),(R Z3960 u62 62)⟩,⟨Z707,(R u69 Z1882 69),Z3087,(R Z4113 u62 62)⟩,⟨(R u18 Z972 18),(R u34 Z2131 34),Z3602,(R u18 Z972 18)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2369,Z3848,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u69 Z329 69),Z1533,Z2745,Z4025⟩,⟨Z777,(R u98 Z1942 98),(R u128 (R (R Z3316 u96 96) u120 120) 128),Z4142⟩,⟨Z1038,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3649,Z1038⟩,⟨(R u18 Z1290 18),Z2448,Z3886,(R u18 Z1290 18)⟩⟩,⟨⟨Z471,(R u34 (R u1 Z1669 1) 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4045⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,Z3458,Z4165⟩,⟨(R u18 Z1087 18),(R u107 Z2256 107),Z3758,(R u18 Z1087 18)⟩,⟨Z1341,Z2525,Z3916,Z1341⟩⟩,⟨⟨Z616,(R u34 Z1801 34),Z2965,Z4083⟩,⟨Z934,Z2052,Z3540,Z934⟩,⟨(R Z1176 u95 95),(R (R Z2328 u111 111) u125 125),Z3805,(R Z1176 u95 95)⟩,⟨(R u32 Z1401 32),(R (R Z2615 u55 55) u59 59),Z3938,(R u32 Z1401 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1490,Z2683,Z3993⟩,⟨Z719,(R u69 Z1893 69),(R (R Z3094 u59 59) u64 64),Z4128⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3616,(R u82 Z997 82)⟩,⟨Z1242,Z2375,Z3860,Z1242⟩⟩,⟨⟨Z336,Z1545,(R (R Z2752 u119 119) u125 125),Z4029⟩,⟨(R u32 Z794 32),Z1955,Z3324,Z4148⟩,⟨Z1051,Z2236,Z3682,Z1051⟩,⟨(R u18 Z1302 18),(R Z2460 u64 64),Z3900,(R u18 Z1302 18)⟩⟩,⟨⟨Z512,(R u98 Z1737 98),(R (R Z2933 u59 59) u61 61),Z4051⟩,⟨(R u18 (R Z900 u2 2) 18),Z2020,Z3493,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1103 82),Z2275,Z3763,(R u82 Z1103 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2541,Z3922,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u79 (R u69 Z646 69) 79),(R u98 Z1827 98),(R Z2991 u62 62),Z4093⟩,⟨Z938,(R Z2062 u120 120),Z3559,Z938⟩,⟨(R (R Z1181 u95 95) u119 119),Z2333,Z3817,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u32 Z1411 32),Z2623,Z3944,(R u32 Z1411 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1499 u95 95) u125 125),Z2706,Z4007⟩,⟨(R u79 Z752 79),(R u34 Z1906 34),(R u128 Z3217 128),Z4133⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3620,(R u82 Z1009 82)⟩,⟨Z1259,Z2379,Z3868,Z1259⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1620 32),(R Z2778 u62 62),Z4034⟩,⟨(R u79 Z804 79),(R Z1983 u55 55),Z3333,(R Z4152 u62 62)⟩,⟨(R u69 Z1063 69),Z2242,Z3697,(R u69 Z1063 69)⟩,⟨(R u82 Z1316 82),(R u128 Z2477 128),Z3906,(R u82 Z1316 82)⟩⟩,⟨⟨(R u107 Z548 107),Z1746,Z2946,Z4057⟩,⟨(R u82 Z910 82),(R u56 Z2028 56),Z3500,(R u82 Z910 82)⟩,⟨(R u82 Z1115 82),(R Z2300 u61 61),Z3784,(R u82 Z1115 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3928,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u69 Z653 69),(R u98 Z1837 98),Z2997,Z4104⟩,⟨Z950,(R u107 Z2091 107),Z3575,Z950⟩,⟨(R u32 Z1190 32),Z2357,Z3830,(R u32 Z1190 32)⟩,⟨Z1440,(R Z2644 u123 123),Z3951,Z1440⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
