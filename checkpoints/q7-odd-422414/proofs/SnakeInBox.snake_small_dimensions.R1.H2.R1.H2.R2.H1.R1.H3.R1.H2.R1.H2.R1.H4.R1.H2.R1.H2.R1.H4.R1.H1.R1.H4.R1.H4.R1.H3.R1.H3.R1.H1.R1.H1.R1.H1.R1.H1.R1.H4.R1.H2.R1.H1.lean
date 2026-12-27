import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16711622839) (lf 136905573990584) (lf 141838208024582)) (node (lf 1812127763) (lf 129206509478091) (lf 131953073193006) (lf 1812127763)) (node (lf 8117414157133615939732) (lf 14564253847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 495422350444281894) (lf 138004481728715) (lf 495422350444281894) (lf 495422350444281894))) (node (node (lf 110511187435657) (lf 846779546229620890) (lf 1056889) (lf 110511187435657)) (node (lf 116558702747794) (lf 14832738445) (lf 136351925076026) (lf 116558702747794)) (node (lf 106113677893785) (lf 136903762026649) (lf 106113677893785) (lf 106113677893785)) (node (lf 62126769446929) (lf 7584211023) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 112710479093899) (lf 576496490458316848) (lf 3318163) (lf 112710479093899)) (node (lf 119309428007063) (lf 114912858316945) (lf 1966192) (lf 119309428007063)) (node (lf 127005875364007) (lf 194621209362531) (lf 127005875364007) (lf 127005875364007)) (node (lf 133603213631667) (lf 531488535422320690) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 113811198697611) (lf 13893181639) (lf 105563317338136) (lf 113811198697611)) (node (lf 483355) (lf 133055135768722) (lf 483355) (lf 483355)) (node (lf 58827831894059) (lf 136905372803303) (lf 58827831894059) (lf 58827831894059)) (node (lf 101717107859607) (lf 16443654356) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 9799024774) (lf 136902151184537) (lf 16846315707) (lf 9799024774)) (node (lf 14161191059) (lf 128656686547147) (lf 1490998) (lf 14161191059)) (node (lf 2147696662) (lf 14966907031) (lf 2147696662) (lf 2147696662)) (node (lf 97318524510375) (lf 1126029664987136170) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 9597722763) (lf 1126002723126591642) (lf 8658034753) (lf 9597722763)) (node (lf 3691175943) (lf 495439944778072134) (lf 128655746220096) (lf 3691175943)) (node (lf 105563922071704) (lf 6174687306) (lf 105563922071704) (lf 105563922071704)) (node (lf 106114751783057) (lf 7449960495) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 1171471) (lf 106115557171361) (lf 3187075) (lf 1171471)) (node (lf 6789122479188201341064) (lf 132505178579089) (lf 131956831289446) (lf 6789122479188201341064)) (node (lf 1450151) (lf 16242262243) (lf 1450151) (lf 1450151)) (node (lf 133053122240658) (lf 134706483716275) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 927837190414786698) (lf 13893165191) (lf 102265050841116) (lf 927837190414786698)) (node (lf 102265051635850) (lf 16443416787) (lf 102265051635850) (lf 102265051635850)) (node (lf 129205167055019) (lf 16712016103) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352037526) (lf 8121147447) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 10134610055) (lf 32989308665882) (lf 70376529690684) (lf 10134610055)) (node (lf 12013756563) (lf 14027432139) (lf 133053121708086) (lf 12013756563)) (node (lf 1318945) (lf 122060287819926) (lf 1318945) (lf 1318945)) (node (lf 96768768688270) (lf 1941613) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 10403045515) (lf 4094124061) (lf 3227907) (lf 10403045515)) (node (lf 12282159251) (lf 999913480378728646) (lf 1687630) (lf 12282159251)) (node (lf 30239724199943) (lf 1810525) (lf 30239724199943) (lf 30239724199943)) (node (lf 16174817457) (lf 132507057856689) (lf 16174817457) (lf 16174817457))) (node (node (lf 3154239499) (lf 106115489988768) (lf 105562780467216) (lf 3154239499)) (node (lf 7969822190145161576584) (lf 1080978823360118928) (lf 136355146301546) (lf 7969822190145161576584)) (node (lf 1515697) (lf 4353927054535982366758) (lf 1515697) (lf 1515697)) (node (lf 1499191) (lf 1126034063570518194) (lf 1499191) (lf 1499191))) (node (node (lf 114909770817679) (lf 14564270279) (lf 126454307012636) (lf 114909770817679)) (node (lf 103914386186389) (lf 16443482325) (lf 103914386186389) (lf 103914386186389)) (node (lf 128655344124075) (lf 16175145161) (lf 128655344124075) (lf 128655344124075)) (node (lf 35737953558553) (lf 66528440393785) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 13355901063) (lf 138001394393267) (lf 974959) (lf 13355901063)) (node (lf 1220629) (lf 14832771277) (lf 1523770) (lf 1220629)) (node (lf 2214797329) (lf 14564368537) (lf 2214797329) (lf 2214797329)) (node (lf 35737416622125) (lf 15906717900) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 13624369291) (lf 12886450362) (lf 3244331) (lf 13624369291)) (node (lf 101715094462613) (lf 999912930287337614) (lf 133054732320846) (lf 101715094462613)) (node (lf 15503581351) (lf 14832730268) (lf 15503581351) (lf 15503581351)) (node (lf 32439284441139) (lf 132506722107568) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 113809185431691) (lf 1745101) (lf 128652524994576) (lf 113809185431691)) (node (lf 237595) (lf 1522279351851835410) (lf 237595) (lf 237595)) (node (lf 1908873) (lf 127558852591782) (lf 1908873) (lf 1908873)) (node (lf 531455546046693398) (lf 2007157) (lf 531455546046693398) (lf 531455546046693398))) (node (node (lf 7674638256168252850316) (lf 15638143177) (lf 105564793733166) (lf 7674638256168252850316)) (node (lf 103914386137229) (lf 14564352199) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009387) (lf 495454789460115498) (lf 4094009387) (lf 4094009387)) (node (lf 12953526455) (lf 136905641238713) (lf 12953526455) (lf 12953526455))))) (node (node (node (node (lf 1138823) (lf 136901614297241) (lf 1121530463204868280) (lf 1138823)) (node (lf 10134659219) (lf 113813212455051) (lf 102266795671606) (lf 10134659219)) (node (lf 8117414157133615939724) (lf 14967005383) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 495422350444281870) (lf 129207851638955) (lf 495422350444281870) (lf 495422350444281870))) (node (node (lf 13490069641) (lf 1126003273486450858) (lf 1056881) (lf 13490069641)) (node (lf 1237015) (lf 15906480269) (lf 113262583201856) (lf 1237015)) (node (lf 106113677893777) (lf 136903761928345) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953460911) (lf 7584210991) (lf 12953460911) (lf 12953460911))) (node (node (lf 112710479126669) (lf 576496490458316832) (lf 3309923) (lf 112710479126669)) (node (lf 119307280490633) (lf 132505178595529) (lf 1982578) (lf 119307280490633)) (node (lf 127005338427527) (lf 133606435250403) (lf 127005338427527) (lf 127005338427527)) (node (lf 133602945163411) (lf 531487984525656114) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 113811198697607) (lf 15503794375) (lf 113259898847256) (lf 113811198697607)) (node (lf 102814874558611) (lf 6241820755) (lf 102814874558611) (lf 102814874558611)) (node (lf 10994520702001000833034) (lf 132506789404873) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 100617327796375) (lf 16645005524) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 2617434119) (lf 16711622809) (lf 16846250171) (lf 2617434119)) (node (lf 10403111059) (lf 113263389532298) (lf 126456051843126) (lf 10403111059)) (node (lf 2147696654) (lf 122060287918278) (lf 2147696654) (lf 2147696654)) (node (lf 97318524510351) (lf 1062978719843958954) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 10403029131) (lf 1548349) (lf 8657969217) (lf 10403029131)) (node (lf 10268893331) (lf 495439944778072078) (lf 131954281152576) (lf 10268893331)) (node (lf 105563922038928) (lf 6174687258) (lf 105563922038928) (lf 105563922038928)) (node (lf 132504104607919) (lf 7449927759) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 3154255887) (lf 869298094524989600) (lf 83572547584016) (lf 3154255887)) (node (lf 7969714099905612644488) (lf 132505178546321) (lf 133056342933606) (lf 7969714099905612644488)) (node (lf 1515687) (lf 1892455) (lf 1515687) (lf 1515687)) (node (lf 133053390676114) (lf 134706483585203) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 927837190414786694) (lf 15503777927) (lf 105563585773596) (lf 927837190414786694)) (node (lf 102264984453258) (lf 14295916693) (lf 102264984453258) (lf 102264984453258)) (node (lf 129204361715851) (lf 15638257865) (lf 129204361715851) (lf 129204361715851)) (node (lf 100617260679318) (lf 7986896999) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 11208351879) (lf 32989308600346) (lf 70376529559612) (lf 11208351879)) (node (lf 14161240211) (lf 14832738507) (lf 136351656640566) (lf 14161240211)) (node (lf 2214830105) (lf 122059885166742) (lf 2214830105) (lf 2214830105)) (node (lf 96768768655502) (lf 7584194667) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 11476787339) (lf 4362575917) (lf 3293443) (lf 11476787339)) (node (lf 12282159239) (lf 936862535504150670) (lf 126457662455886) (lf 12282159239)) (node (lf 56628540203047) (lf 761885) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174686353) (lf 132506990739664) (lf 16174686353) (lf 16174686353))) (node (node (lf 3154239495) (lf 106115221553312) (lf 113259361976336) (lf 3154239495)) (node (lf 7969822190145161560200) (lf 1080978823360086160) (lf 136355548954736) (lf 7969822190145161560200)) (node (lf 1450121) (lf 127558852821190) (lf 1450121) (lf 1450121)) (node (lf 31339772698647) (lf 1126034063570387122) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 6493974569610265067656) (lf 13490512009) (lf 128653330300956) (lf 6493974569610265067656)) (node (lf 121508719730843) (lf 14832803989) (lf 121508719730843) (lf 121508719730843)) (node (lf 128654538793098) (lf 1925227) (lf 128654538793098) (lf 128654538793098)) (node (lf 66524816023607) (lf 4722911483303528562776) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 84122371432583) (lf 138001394393259) (lf 8590901358) (lf 84122371432583)) (node (lf 86321931657363) (lf 15906513101) (lf 126456320278586) (lf 86321931657363)) (node (lf 4362346521) (lf 16711885001) (lf 4362346521) (lf 4362346521)) (node (lf 35737416622097) (lf 16108069068) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 13624500363) (lf 12685099164) (lf 3326251) (lf 13624500363)) (node (lf 119307280507029) (lf 1712209) (lf 136353267253326) (lf 119307280507029)) (node (lf 12282290311) (lf 1827023) (lf 12282290311) (lf 12282290311)) (node (lf 32439284424723) (lf 1085497268139327664) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 96216999387271) (lf 14228750536) (lf 131951059927056) (lf 96216999387271)) (node (lf 3959660571) (lf 16309199059) (lf 3959660571) (lf 3959660571)) (node (lf 1400875) (lf 127008761233574) (lf 1400875) (lf 1400875)) (node (lf 531455546046595094) (lf 8121131123) (lf 531455546046595094) (lf 531455546046595094))) (node (node (lf 7674638256168252850312) (lf 8560262142083443769480) (lf 1425454) (lf 7674638256168252850312)) (node (lf 121508719730837) (lf 14564352151) (lf 121508719730837) (lf 121508719730837)) (node (lf 1433647) (lf 130307900334283) (lf 1433647) (lf 1433647)) (node (lf 106115288719513) (lf 136905641107641) (lf 106115288719513) (lf 106115288719513))))) (node (node (node (node (lf 1204359) (lf 12953526425) (lf 136904768684216) (lf 1204359)) (node (lf 10403094675) (lf 129206375243915) (lf 105565330604086) (lf 10403094675)) (node (lf 8117414155484147122316) (lf 14967005335) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 495422350444249102) (lf 138004481532075) (lf 495422350444249102) (lf 495422350444249102))) (node (node (lf 1138699) (lf 1126003273486450842) (lf 1056833) (lf 1138699)) (node (lf 3691192343) (lf 8707854109071898132620) (lf 1572928) (lf 3691192343)) (node (lf 106113677861009) (lf 1117012018828214424) (lf 106113677861009) (lf 106113677861009)) (node (lf 11879702673) (lf 7449960551) (lf 11879702673) (lf 11879702673))) (node (node (lf 112159850864778) (lf 576496490458251296) (lf 3342691) (lf 112159850864778)) (node (lf 119309428007061) (lf 114912858284177) (lf 2031736) (lf 119309428007061)) (node (lf 127005875298439) (lf 15705358563) (lf 127005875298439) (lf 127005875298439)) (node (lf 133603213598867) (lf 138005152948435) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 783705509597364358) (lf 13490512007) (lf 1245208) (lf 783705509597364358)) (node (lf 102814874558603) (lf 14564368595) (lf 102814874558603) (lf 102814874558603)) (node (lf 10994736881380184383498) (lf 16175145191) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 101167352135846) (lf 8121147507) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 9597689991) (lf 1531963) (lf 138004951548090) (lf 9597689991)) (node (lf 12013723795) (lf 128656552321162) (lf 128655075131446) (lf 12013723795)) (node (lf 2147663886) (lf 122060287918230) (lf 2147663886) (lf 2147663886)) (node (lf 96218744414351) (lf 1126029664986939562) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 11476770955) (lf 4362575931) (lf 3162371) (lf 11476770955)) (node (lf 10268893319) (lf 495439944778039310) (lf 133053792796736) (lf 10268893319)) (node (lf 19596214316) (lf 6174621722) (lf 19596214316) (lf 19596214316)) (node (lf 132503030849681) (lf 7449927727) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 5301739535) (lf 106115490054320) (lf 95667175669776) (lf 5301739535)) (node (lf 7969822190145161576596) (lf 1080978823360118984) (lf 136354877866086) (lf 7969822190145161576596)) (node (lf 1368201) (lf 4353927054535982596166) (lf 1368201) (lf 1368201)) (node (lf 4094107701) (lf 138005018599603) (lf 4094107701) (lf 4094107701))) (node (node (lf 927837190347636870) (lf 1035941177416278150) (lf 113260167282716) (lf 927837190347636870)) (node (lf 88521223397525) (lf 14832836821) (lf 88521223397525) (lf 88521223397525)) (node (lf 129205167022219) (lf 136905372803273) (lf 129205167022219) (lf 129205167022219)) (node (lf 1515577) (lf 7986896951) (lf 1515577) (lf 1515577)))) (node (node (node (lf 13355835527) (lf 32438948806682) (lf 70375992688700) (lf 13355835527)) (node (lf 14161436819) (lf 15906480331) (lf 105565599039546) (lf 14161436819)) (node (lf 2214830097) (lf 1777753) (lf 2214830097) (lf 2214830097)) (node (lf 96218677297294) (lf 132507057873101) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 13624270987) (lf 4362575901) (lf 3178789) (lf 13624270987)) (node (lf 819738705199775878) (lf 999913480378728590) (lf 128656685744206) (lf 819738705199775878)) (node (lf 12282355879) (lf 14832795852) (lf 12282355879) (lf 12282355879)) (node (lf 132504104607889) (lf 132506990739632) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 5301985295) (lf 1679561) (lf 1179664) (lf 5301985295)) (node (lf 1269787) (lf 1080978823225868432) (lf 136355683172466) (lf 1269787)) (node (lf 1908913) (lf 127558852821158) (lf 1908913) (lf 1908913)) (node (lf 65424767508519) (lf 1099011914909499570) (lf 65424767508519) (lf 65424767508519))) (node (node (lf 7674566190327676371080) (lf 14564335817) (lf 133051376877596) (lf 7674566190327676371080)) (node (lf 103914654638229) (lf 16443416725) (lf 103914654638229) (lf 103914654638229)) (node (lf 128655344099466) (lf 495455339820105802) (lf 128655344099466) (lf 128655344099466)) (node (lf 66524279136281) (lf 4722911483303528562744) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 10268778631) (lf 138001260109995) (lf 2056415) (lf 10268778631)) (node (lf 117108525703317) (lf 14027432077) (lf 128655343566906) (lf 117108525703317)) (node (lf 4362346513) (lf 14564270233) (lf 4362346513) (lf 4362346513)) (node (lf 62126769446959) (lf 7584211051) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 7453250302387237781643) (lf 12886450332) (lf 3350935) (lf 7453250302387237781643)) (node (lf 101715094462601) (lf 62127843434513) (lf 1884262) (lf 101715094462601)) (node (lf 15503646887) (lf 1859683) (lf 15503646887) (lf 15503646887)) (node (lf 63225878470707) (lf 1990771) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 113809185431687) (lf 1630279) (lf 136349106503696) (lf 113809185431687)) (node (lf 3959644179) (lf 14295916691) (lf 3959644179) (lf 3959644179)) (node (lf 32438747504683) (lf 1908841) (lf 32438747504683) (lf 32438747504683)) (node (lf 531454995955236886) (lf 8121131061) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 7674638256168252833928) (lf 1663051) (lf 126455514972206) (lf 7674638256168252833928)) (node (lf 6936696433977169445004) (lf 14967054535) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 26941189349391) (lf 130307900334251) (lf 26941189349391) (lf 26941189349391)) (node (lf 136902151184567) (lf 136905574121688) (lf 136902151184567) (lf 136902151184567))))) (node (node (node (node (lf 1204363) (lf 16711688377) (lf 16846315755) (lf 1204363)) (node (lf 12013707411) (lf 129206509461643) (lf 113261912113206) (lf 12013707411)) (node (lf 8117414157133615890572) (lf 14161600663) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 495421800352890894) (lf 1126029664987136202) (lf 495421800352890894) (lf 495421800352890894))) (node (node (lf 2885902347) (lf 1126003273486385306) (lf 8658034801) (lf 2885902347)) (node (lf 3691175955) (lf 1695823) (lf 126456722931776) (lf 3691175955)) (node (lf 88521156264080) (lf 6241804315) (lf 88521156264080) (lf 88521156264080)) (node (lf 16174686383) (lf 7449960527) (lf 16174686383) (lf 16174686383))) (node (node (lf 112160656171146) (lf 576496490189815840) (lf 3252619) (lf 112160656171146)) (node (lf 119309428007049) (lf 132505178595473) (lf 128658296356966) (lf 119309428007049)) (node (lf 1035927981531652230) (lf 16242229475) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102266796662930) (lf 134706483716307) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 927820697673220230) (lf 15503843527) (lf 131951596797976) (lf 927820697673220230)) (node (lf 102265051635858) (lf 14832804051) (lf 102265051635858) (lf 102265051635858)) (node (lf 102816082649227) (lf 136904835915977) (lf 102816082649227) (lf 102816082649227)) (node (lf 101167352135830) (lf 8121147495) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 13355786375) (lf 32989308665898) (lf 70376529690716) (lf 13355786375)) (node (lf 14161207443) (lf 128656686538890) (lf 131953610063926) (lf 14161207443)) (node (lf 1745010702) (lf 118761350283414) (lf 1745010702) (lf 1745010702)) (node (lf 96768768688294) (lf 1126029114627145898) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 13624254603) (lf 4094124085) (lf 3187075) (lf 13624254603)) (node (lf 12282175639) (lf 495439394686681102) (lf 136352327729216) (lf 12282175639)) (node (lf 1368103) (lf 5503533082) (lf 1368103) (lf 1368103)) (node (lf 12953460881) (lf 7449731119) (lf 12953460881) (lf 12953460881))) (node (node (lf 43433863553039) (lf 106115490054304) (lf 102264245534736) (lf 43433863553039)) (node (lf 7969822186296669536392) (lf 941365585509941392) (lf 131957099724906) (lf 7969822186296669536392)) (node (lf 1908903) (lf 4353927054535982596134) (lf 1908903) (lf 1908903)) (node (lf 4279914871868140961812) (lf 1126034063570518226) (lf 4279914871868140961812) (lf 4279914871868140961812))) (node (node (lf 88520417992841) (lf 14027399367) (lf 1277980) (lf 88520417992841)) (node (lf 121506840682651) (lf 16443449557) (lf 121506840682651) (lf 121506840682651)) (node (lf 102266259726474) (lf 16712081641) (lf 102266259726474) (lf 102266259726474)) (node (lf 66524279136309) (lf 7986798647) (lf 66524279136309) (lf 66524279136309)))) (node (node (node (lf 11208417415) (lf 103916399648939) (lf 1056887) (lf 11208417415)) (node (lf 7748434236364146507923) (lf 13758980237) (lf 113262180548666) (lf 7748434236364146507923)) (node (lf 4362346525) (lf 16711885013) (lf 4362346525) (lf 4362346525)) (node (lf 1450033) (lf 16108069098) (lf 1450033) (lf 1450033))) (node (node (lf 11476885643) (lf 106115557187741) (lf 3309861) (lf 11476885643)) (node (lf 84122774184073) (lf 999913480378695822) (lf 131955220676686) (lf 84122774184073)) (node (lf 11745419399) (lf 14832795804) (lf 11745419399) (lf 11745419399)) (node (lf 1466419) (lf 132506990543024) (lf 1466419) (lf 1466419))) (node (node (lf 96216999387275) (lf 1745097) (lf 126453501706256) (lf 96216999387275)) (node (lf 3959660571) (lf 1728595) (lf 3959660571) (lf 3959660571)) (node (lf 1908921) (lf 1044962122311188646) (lf 1908921) (lf 1908921)) (node (lf 65424767508503) (lf 1126033512673722546) (lf 65424767508503) (lf 65424767508503))) (node (node (lf 7674638247921714299016) (lf 15638077641) (lf 136349911810076) (lf 7674638247921714299016)) (node (lf 121508719763613) (lf 14967054547) (lf 121508719763613) (lf 121508719763613)) (node (lf 3288703019) (lf 495455339819909162) (lf 3288703019) (lf 3288703019)) (node (lf 66524816023577) (lf 136905641238745) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 10268844169) (lf 138001260044443) (lf 2048222) (lf 10268844169)) (node (lf 116558434312338) (lf 15906611405) (lf 131953878499386) (lf 116558434312338)) (node (lf 88521223381137) (lf 16711884953) (lf 88521223381137) (lf 88521223381137)) (node (lf 62125695688721) (lf 7584211047) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 86321394720907) (lf 1581121) (lf 3293523) (lf 86321394720907)) (node (lf 119307280507017) (lf 132505178595533) (lf 1917034) (lf 119307280507017)) (node (lf 100617059360903) (lf 63229100089443) (lf 100617059360903) (lf 100617059360903)) (node (lf 102816619585683) (lf 531488535422451762) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 113811198713999) (lf 56630151012359) (lf 85772107743256) (lf 113811198713999)) (node (lf 3959644171) (lf 16309182611) (lf 3959644171) (lf 3959644171)) (node (lf 32438747488267) (lf 66528037642343) (lf 32438747488267) (lf 32438747488267)) (node (lf 101717107957911) (lf 136905641320661) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 1204243) (lf 7181295691) (lf 128654538260526) (lf 1204243)) (node (lf 8117288054694580748428) (lf 14967054487) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 216198623455920142) (lf 138004616011947) (lf 216198623455920142) (lf 216198623455920142)) (node (lf 12416639129) (lf 136905574121656) (lf 12416639129) (lf 12416639129))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x135e22a819f08f5 0x6860cf81a108f1 0x684226819d08a1 0xe7c1d084b28343) (w 0x136613a825a889b 0x11f626483a308f9 0x11f41cf83ad0901 0x136e0cd824688fb)) (q (w 0x126226ec0e10211 0xd0c1a944df81c2 0x138e18e825a89c3 0x79a272c0e10935) (w 0x106a273c1eb0296 0x4415b44e9873e 0x13b614884d889d7 0xb1412d44ef856e))) (q (q (w 0xa9412d42c58582 0x13ce141825a89e3 0x91a27ac1690329 0x28c0f344f7833a) (w 0x13ee056831089f3 0x13f61ce83a50991 0xae227fc0e10215 0xfa424544ef89de)) (q (w 0xfbc266450187ce 0x60a280c5010926 0x47422a450382c2 0x141e0e280088a0b) (w 0x902284c2830561 0x6740c0450b845a 0x9bc13a83108a1b 0x14461af83508a1f)))) (q (q (q (w 0x96a284c41d0a11 0x144e137826d057e 0x90a28ac0a50219 0xc7c2024517845a) (w 0x146e0d882528a33 0x147607180e50011 0x138a28fc2670561 0x1c07344e38632)) (q (w 0xfa424340e781d2 0x5040f540e98976 0x12940f984c48a43 0x53c20245238912) (w 0x11ec0b380088a4b 0x14a60b4818e8a4f 0x14ae20581690719 0x12b625783e50959))) (q (q (w 0x1224296c3e90989 0x14c60d5824c8a5f 0x1312299c261056d 0x109c26245358842) (w 0x129421484c48a6f 0x14ee0a081948a73 0x14f623c83af0945 0x11ba29fc33f097d)) (q (w 0x144c1dc454181b2 0xb7616e830c8a27 0x53c1dc45438632 0xe941cf84ce8a8b) (w 0x14de29b84c08a8f 0x152613a82790771 0x152e26783a90901 0x152c1d1839d08fd))))) (q (q (q (q (w 0x11ec1d484be88ff 0x1536199846e8a97 0xb522a7c29b0735 0x84a2a8c25704b2) (w 0x8422a9c23102c2 0xcc0394555837a 0xa6c1cc4557805a 0x55c2acc3b9076a)) (q (w 0x15760ab827a8ab7 0x421a84490859 0xd741fa4449825a 0x10bc21680008abf) (w 0x10be1c98414885b 0x96a2b0c3db0781 0x4cc0c345638586 0xdc01c838e8acb))) (q (q (w 0xcc01a838e8acf 0x15ae09981848ad3 0x7622b6c1690321 0x6422b7c1f5014a) (w 0xb5c1e145718292 0x15ce0fc824c8787 0x116a2bac1af00e5 0x5ec0ce84810336)) (q (w 0x15de13382b88903 0xac22bcc2ed04b5 0x5541db457b84c2 0x9a4189457d8766) (w 0x16061f083fc8aff 0x160e1fe81570801 0x6522c2c1550809 0x102c1c3458782d6)))) (q (q (q (w 0x6e40dd84488b13 0x9440a8824e8b17 0x163e0e081ea8b1b 0x104a2c8c1c10451) (w 0xccc20a43d987b2 0x8e011825a8b27 0xcde19b82590671 0x13ea19cc1c109cd)) (q (w 0xbc41e744fb89c6 0x10240e083d68b2b 0x166611682108b2f 0xd622cdc3e50835) (w 0x90a13bc27704de 0xa7c1cc44298852 0xe741c983748b3b 0x16861b083b88b3f))) (q (q (w 0xcb22d1c121049d 0x36419645a581c2 0x16741d945a784fe 0x16ae13f83788b53) (w 0x42a2d6c40705c1 0x102420f45af809a 0xcec13383128b63 0x15c62b881948b67)) (q (w 0xf422dac3e70835 0xf8c1e745b78382 0x16ee0a7835a8b73 0x13408645bd86a6) (w 0xf7c18b85828b7f 0x170e01f803c8b83 0x1716203816d0b21 0x171e09e836506a9)))))) (q (q (q (q (q (w 0xd322e4c1af04a5 0x7fc0f4434d86ba 0x173611b85a28b97 0x94a2e7c407083d) (w 0x6418645d1840a 0x3842cc40198616 0xad400a82b08ba7 0x175e00882b88bab)) (q (w 0x176600c826d0615 0x7a22edc0e10655 0x7e40f245dd82a2 0xd540a584048bbf) (w 0x4f41aa45e186d2 0xff22f2c3690bc7 0x35419545e786c2 0x17a61fd81e68657))) (q (q (w 0x79c0f282ff0a49 0x17b616483b68bd7 0xff2026c04d0555 0xec145434d869a) (w 0x9322f7c389070e 0x99c18545f182ae 0x17d619d841e8be7 0xda41a982fd0bc1)) (q (w 0x17e6211841a8bef 0x91a214c1f70851 0x21c05045fb83e2 0x147e19d851e8bfb) (w 0x150a2ffc2f107c5 0xcec2bf45438156 0x10ce21980008aff 0x4b2000c4310001)))) (q (q (q (w 0x10dc0964431886a 0x62238000825b 0x10ca21ac441087d 0x10f421d44338882) (w 0x10ee212850a886f 0xca221ec1df038d 0xa7c1db443f84fe 0x111e0b982288883)) (q (w 0x1652285c22d0489 0xba41eb459585ce 0x9fc2cf460187a2 0x18161d3841a8c07) (w 0x164a303c3990765 0xf7c2f345938462 0x169e19985a68c13 0x16a2305c3e90835))) (q (q (w 0x9ac189460d86c2 0x184608a85ae8c1f 0xeda309c3ed0835 0x104a30ac4150722) (w 0x185e1ed8333046a 0x13e2009c0130011 0x9fc15444f9836e 0x21404f42a9874e)) (q (w 0xc4a30cc1070206 0x564068461b802a 0x172e09e85ca8c3b 0x103a30fc2f7083d) (w 0xc0c2de440f87b6 0xc2c04782e08c43 0xd8c1a946238622 0x98c1a9436384c6))))) (q (q (q (q (w 0xb6421a84428c4b 0xd0c1c342d98682 0x110e2fe80ce886b 0xd0c21a82930bdd) (w 0x18a607282268c4f 0x1622315c40b083d 0x98c31145898736 0x7040f2462d84ae)) (q (w 0x18c613f82aa8c5f 0x94a319c1ed0485 0xa7c1cd4635836a 0x18e60e581ea8c6f) (w 0xe1a31dc2e509d9 0xc5c12d463d872a 0xd9c312463f8636 0xc8c190825a86cf))) (q (q (w 0xc8e17885808643 0x1366176829909b1 0x1012312c2090809 0x190e1b486418402) (w 0xcaa322c01f01a1 0x3842d7432b8662 0x17a62f483d08c8f 0xf3a324c3c70b05)) (q (w 0x704112461f8c3e 0x19360a883b88c97 0x96a1b3c34306cd 0x99c1a9464f872a) (w 0x9a4275831086a7 0x194602c82b889d7 0x188a329c15304a5 0xad232ac25704c2)))) (q (q (q (w 0xa0431e46578066 0x99c2dd83528c7b 0x19661ed84128b77 0x15e232dc1fd049d) (w 0xa1c15a465d8526 0xb7c058830c8cbf 0xb6c1ef83ce8cc3 0x199614a83b28cc7)) (q (w 0x199e15f83610a3e 0x181a2b1c2bf0ac5 0xdb612d82c306da 0x1012161c2c30af5) (w 0x1994303457b8c9a 0x19960e282288c9b 0x17ca334c2e505c1 0x99c19d8311011e))) (q (q (w 0x19b60a483588cd7 0x22e049808b0b65 0x19be1b4820b0809 0x1012338c5070449) (w 0xbbc1f04673840e 0x2233bc3ff0ceb 0xc4233cc017011e 0x5a4114467b84d2)) (q (w 0x19fe1a1838e8cfb 0x912340c0550215 0xfac20d4683833a 0xbbc17283ce8d0b) (w 0x1a2602d81928d0f 0xae2343c3430d0d 0x5d40ca468b80c2 0x1a3e09c83548d1b))))))) (q (q (q (q (q (q (w 0xa2a348c2910519 0xa2e1c78389052a 0x892349c1af0ba1 0x2140834695838a) (w 0x4e40c740858206 0x89c04882228d2f 0x1a6e14f857c8d33 0xcb234ec04501fd)) (q (w 0x364085469f84fe 0x1a8e09781848d43 0x160a191c32307f9 0x19e418843fd87c2) (w 0xa4416746a58616 0x1aa633483108d4f 0xf5a355c08d0011 0x1a4415b46ad838e))) (q (q (w 0xadc31d83108d23 0xc34138826c8c77 0x5e422446af8626 0x1ac60a081e88893) (w 0xc42359c5cf097d 0x9a6134857f05ca 0x113a35ac26706b5 0x6742fd46b7833e)) (q (w 0x15dc31d85b28bf7 0x99c1ac463b84ce 0x83e0b0820e8d73 0x12f20c3c12f030d) (w 0xd841aa46bb8266 0xe061c0828c8d7b 0xe3a327c5490c9d 0x114a35fc389052a)))) (q (q (q (w 0x432229c0550096 0x1b0e05286c180aa 0x129235dc6bb0911 0x187c2c145058a0a) (w 0x1afc1cd83888c3f 0x1b1602a84a28713 0x6440c780310025 0x88420481c88027)) (q (w 0x1a6400946c7844e 0x18041f14013844e 0xd0c1aa469987a2 0x5440a5818e8d93) (w 0x1b3616f86ae8d97 0xa2a367c13f03d5 0x102434a46d18816 0x88404686c68d2b))) (q (q (w 0x1ec14e80468da7 0x5a436846d580e6 0x1b5e13f83768da3 0x2d236cc20704a5) (w 0x1a2236dc30d0032 0x5c0c94689826e 0x794355c6ab0022 0x101c1a346dd83d2)) (q (w 0xffa1c5c38d0716 0xbbc29246df829e 0xb4a292c6df07c2 0xb3a168c2d104aa) (w 0xcc0ba42cf84b2 0x52c36582d38326 0xf241a346e182a2 0x1b9601080ca8dc7))))) (q (q (q (q (w 0x7a2373c3610769 0xb2c12d46e985fe 0x188c002826c8dd7 0x9c427046ed85c2) (w 0xda41aa427984f2 0x1bbe0ab81e889c3 0x792378c4250949 0x7f420246f383fa)) (q (w 0x1bde0fc82528deb 0x1be61e580950395 0x72a37dc033031d 0x72e0f481e5011a) (w 0x1bf600e80ad01a1 0x193a37dc6fb0325 0x10142ac83ff05de 0x187e203861e8c9f))) (q (q (w 0x1bfe0e5821903c9 0x554380c14f0325 0x1c161b785588e07 0x154a383c0d70215) (w 0x35c108455381ae 0xea428147098462 0x10d620384348e17 0x15da343c4070d0d)) (q (w 0x49434945778676 0x17ce19d85f28e1b 0x1992285c4250a15 0xcec16146658812) (w 0x9a619d82688587 0x10ba32cc4210cb1 0x2cc367442f8846 0x13ae19d84ea8d9f)))) (q (q (q (w 0x18ea32ac33b0ca9 0x53c377463b8676 0x1c3e210859a8ddf 0x189a30bc4210c2d) (w 0xe9c3184627880e 0x1c461ce85f88c63 0x1a6034800300d5 0x17ea035c31b0ca9)) (q (w 0xe9c2d5431b8856 0x13de21584f68b57 0x63a2fdc0110c35 0xe140c842d385a6) (w 0x195613683108c37 0x7a2389c09307ad 0xaf425847158dbe 0xa8c30342bd88aa))) (q (q (w 0x4d40f243b38766 0x1c6609a86fa8e2f 0x1bd238dc135031d 0x6c42b9471d8cee) (w 0x1c7e05781e68ae7 0x1962390c37d0769 0x102411143338666 0x1c8e0e086988447)) (q (w 0x18ba37fc6ff083d 0xba41f047258292 0x1ca60d1824c8e4f 0xbc41fe472b840e) (w 0x102c0b4801287fb 0x18de31b838c8e5b 0x942111c1c10445 0x5c0f3472f8246)))))) (q (q (q (q (q (w 0x15e2398c1c10c5e 0x15e6186831304e2 0x79a399c1c107c1 0x5040f247358162) (w 0x1ce60d186968e6f 0x19d61ff86750809 0xd6239dc20706d2 0xbfc18484050296)) (q (w 0x4d40f4473d86c2 0x4cc243473f83fe 0xea426347418966 0x12c0c24743875a) (w 0x5841d483768e8b 0x1d2613f84b08e8f 0x7660de83ed03b1 0x41c080802b0089))) (q (q (w 0x36606c8468808b 0x1a8208cc11908a9 0x60a3a5c4690096 0x1d361d481610096) (w 0xf8a3a7c2c70771 0x46c12142ef85de 0xa8c1cd41f183e2 0x2ac05680088ea3)) (q (w 0x1d561b486728ea7 0x6123abc0550961 0x11ba3acc3af00aa 0x12c086475b822e) (w 0x1d7e19d84b08ebb 0x68624081a10955 0x1c2c2468133098d 0x10ec2544481830a)))) (q (q (q (w 0xebc1d484b48ec3 0x1e40a980748ec7 0x1d9e0d482508ecb 0x40a3b4c1c107a5) (w 0x12427f476b8662 0x1dbe02482b68edb 0x6423b8c16b0321 0x18c346477380c2)) (q (w 0x104c1f882428d1b 0x37e06f842c87e3 0xd0c209c13909c1 0x1dd6212824289c3) (w 0xa041c64777845a 0x3841084779872a 0x10b6054842c8ef7 0xb2c190860904b5))) (q (q (w 0x142a3bec5a10592 0x1094319477f833a 0x1540c14781845a 0x152414f825a8f07) (w 0x101c33f4785876e 0x74e0e9810c8cff 0x10b206ec0dd01bd 0x14421940df814e)) (q (w 0x2540e3405180a6 0x10b6176878480a7 0x1baa1f8c3f10835 0x1bec35544338592) (w 0x1aae0a086b103ca 0x4d436ec6fb0db9 0x178e0ab85e28dd7 0x13fa3c2c1570769))))) (q (q (q (q (w 0x4d40e5478780aa 0x1e2e02781828f13 0x131a327c64f0769 0x5fa27ec4fd0a8e) (w 0x89c0f4815b025e 0x43411580d50146 0x5fe20e82450216 0xee22a3c1670c51)) (q (w 0x1842b8462986de 0x1e3e1b7864e8f1b 0x652344c1a50d11 0xe7425b406380c6) (w 0x6c43c74791874e 0xebc1d684b28f1f 0x1e561b483588f27 0x64a3cbc4230981))) (q (q (w 0x64a3ccc1a5026a 0x15aa3cdc1350bba 0x7b426d456b875a 0x79a0bfc19b02fe) (w 0x66c3c5479d83fe 0x1e7e30284be8f17 0x1e861d783a3096d 0x17f23d1c3710771)) (q (w 0x1a8423542f585ea 0x74c0c245fd8d8a 0x11541d7819b09b6 0x114c25284b10912) (w 0x1bc423d833b0222 0x12c42a0868083a7 0xcec08881d3023e 0x1a8423b41d388f6)))) (q (q (q (w 0x2bc0a781e889b7 0x74c3d2c2030a32 0x7041a186988f4f 0x56c0c347a9883a) (w 0x11520c3c2230b1e 0x5fe23d845302fe 0x5fa0c3c0af030d 0x1e9c29c81d30222)) (q (w 0x12e20bfc4a50676 0xeb425987a90c2e 0x11b411a83f10ec6 0x18ca1f8c54d0976) (w 0x7040c3871f0456 0x11bc11a8658830f 0x15426d81870986 0xfc41d7854d0a72))) (q (q (w 0x15140f441878a72 0x61a11ac1ff0366 0x1e9c23d833b0222 0x17f40bf811f03a6) (w 0xcec23d817f023e 0x57c2c5417f8222 0x74e09e81ca830f 0x13fa1f8c04b09fd)) (q (w 0x8b4285821302fa 0xdbc202417d81c2 0x4bc0f681e888db 0x12c226dc185048e) (w 0x4442a2c4990f0e 0x5fe19d817f08f6 0x162e24a86c509fd 0x1ca2fec3610809)))))))) (q (q (q (q (q (q (q (w 0x10c07f4617803e 0x1d2e3a5844e8f4f 0x1d620eac1d50eb1 0xd941dc47598266) (w 0x1eae1f284b88f53 0x1e720ffc1ff0c89 0x14409646458382 0x5740dd81b9021e)) (q (w 0x14611682130422 0x842096c03f00e9 0x1bc420d41bb89f2 0x11523d6c3af0f3b) (w 0x6740cd84c10efa 0x13e4087477d832e 0x1eb425844f98422 0xc7c33747ad8676))) (q (q (w 0x1eb41f484c50f5f 0x12c402a856b097a 0x1eb6244847b0676 0x131425e877d0985) (w 0x1df61f483ef07da 0x106a3d8c2c909c5 0xebc37887ad0efa 0x122423d833b0962)) (q (w 0x1cce39984008efb 0x13141f286450985 0xebc378841b0f4a 0x2bc23d833b0962) (w 0x18c615d86308c8b 0x19163be86450931 0x2bc0ff87b10469 0x55c0a58354846b)))) (q (q (q (w 0x1ebc291843a8efb 0x154244856b097a 0x11ec322833b0962 0x10ec0f684f88f4b) (w 0xcec2588055045a 0x19143d2847b01c2 0x844054818689f3 0x66411680510426)) (q (w 0x14411a848880a3 0x6740cd84c108aa 0x38423d817f09f2 0x107414540518c8a) (w 0x5fe105846c8153 0x106a0c3c3950bd9 0xe4c25b41998ec6 0x7cc25d4235896a))) (q (q (w 0x14c1e8428b890e 0x12c2029c41d079e 0xeb42da43cf8f3e 0x14602884a487a3) (w 0x122a10ac15b0429 0x93a236c3ed07d6 0x146227cc121040a 0x140420d45ed8412)) (q (w 0x1e7e0a483548c8b 0x1e96102825302aa 0x133a2d7c0d70b5d 0x17423d6c49f02c2) (w 0x13c38547af8362 0x114c38347b188aa 0x444090812508de 0x1a4c3d884b08e0f))))) (q (q (q (q (w 0x126438385d1032e 0x1c1e25f847b00a2 0x93c115854d085d 0x130402882050b9a) (w 0x1c1c25f80510f5e 0x4842d3846e8e0f 0x14425884bf0e0e 0x2bc221871e8b4f)) (q (w 0x1c1e090823a8887 0x7a235bc6b7093d 0xfac26347b1815e 0x4842d7846e8f67) (w 0x11a22d7c4550222 0xd0c3d244698d42 0x12f407085550986 0x122424c80550ad6))) (q (q (w 0x94c11581970962 0x14423d85a7049e 0x12c42d784988f4b 0x81402887a5024a) (w 0xc7c0bf45af80a2 0x11542a086108f4b 0x8142e684b108de 0x16be2d780510e1a)) (q (w 0x115208ac11508dd 0x12c424c86118c8e 0x52438382528c8f 0x16bc0fd80af03d2) (w 0x5243d8470780a2 0x16bc0fd8707049a 0x95c221470780a2 0x1afc1dc84e30d4e)))) (q (q (q (w 0x93410b8389071e 0x5240a7814d068e 0x1c7c0f485cb0382 0x1734386841d015e) (w 0x169c2d7870703f6 0x134a028c33b00a2 0x19620fdc48f07d2 0x48c36c44438a9a)) (q (w 0x18bc38e45a7835e 0x16be0fc814902aa 0x105228dc1f90a35 0xbcc04f4235846a) (w 0x18d2179c0fd0206 0x137424b44158246 0xa4c01e45cb8d82 0x53c37c83fe8c6b))) (q (q (w 0x1a9e14a83b687ff 0x128235fc2990669 0x113a37cc49b07ce 0x434084804b01c2) (w 0x1c3612c83248e0f 0x1ec605880b30011 0x132e1f283e70995 0x1c723dac3eb09a9)) (q (w 0xa1c328471d83fa 0x132c3da84cc8ca3 0x93409e86fe8997 0x12ea266c1f90362) (w 0xfac25c46ff8f56 0x48c12544b98966 0x99c18847ab846e 0x1ede3a1841a8f6b)))))) (q (q (q (q (q (w 0xc3418982710649 0x1ee61b2855884e3 0x196423a47bb8362 0x1ef609285c888eb) (w 0x9323dfc5250395 0x5541aa47c18b5e 0x223e2c13d0f87 0xf343e247c782da)) (q (w 0x1da62048768879b 0x16da0d0c17b0341 0x102439145b78812 0x1e2e1d7878a8e47) (w 0xe223e4c11d0eb9 0xebc0c147cb8816 0xfd621083f48f9b 0x12022fcc3a70bf1))) (q (q (w 0x95c16744818e86 0x17ec00a86a8859f 0x1bde0d786f68d53 0xcca3e7c393097d) (w 0x18ac23f43338462 0x131422184c28fa3 0x177c1e6841e8887 0x4d429443cd8292)) (q (w 0x13241d584b68a53 0x177e20d844d889a 0x1f4e25e83ab0961 0x94a08ac11508a9) (w 0x53c16947d58346 0x11ca3ecc5590faf 0x1f62238c471074a 0x173c2d8847b0356)))) (q (q (q (w 0x1f6e26b84c088e7 0x106a3eec11308dd 0xf9c25e47df89fa 0x1f7e26287df0fc3) (w 0x1f8e1c5818b0569 0x106c3f2c39f0979 0x1f7c2e784c10996 0x1f442cd84c28fbf)) (q (w 0x7e43e286aa8fa3 0x1f7c31583490fa2 0x126411884428fa3 0x7e40e9423188de) (w 0x12fa0e9c7df0fa2 0x11ec23784990aa6 0x74c2a9c5cf0b62 0x7e40d186aa8fa3))) (q (q (w 0x1f463ef87d10fcf 0x12c426083e50bf1 0x16ec31584c3097e 0x1f7c31585b10692) (w 0x166e1d1859a8bf3 0x173c3a6c74d097d 0x115426b859b0986 0x1f4409184990982)) (q (w 0x94a2cdc5f908f6 0x74c3ef81f9079a 0x13143ef87e70b36 0x18ac3db847a83a7) (w 0xfc422a43cd8996 0x1264118812307e3 0x8c61e6847b0222 0x8c6118851b03a5))))) (q (q (q (q (w 0xf3609183f10931 0x8c60e984cd0461 0x8c21f8c5950b71 0x16c423d83cd0aa6) (w 0x74c28d81110462 0xf360cb870a8463 0x1c5a266c3a70965 0x107c2b982490432)) (q (w 0x74c28d81d30462 0x9240fc87888493 0x8c40bd84730462 0x1f9426041d383a6) (w 0x92605184dc8463 0x1f3206dc0db0d3d 0x11ce22a804f809e 0x1cd228dc1bf0e69))) (q (q (w 0x15c3b845538386 0x166e0fb84f68ae7 0x2560f580950c71 0x3222fcc0590cbd) (w 0x1d232fc09b023e 0x10242c840218042 0xbbe17783d48b23 0xb8412b82e50ca9)) (q (w 0x195e01d86568cab 0x1c6232ac6550d5d 0x69c38d4717834e 0x126c1d584968e33) (w 0x131e26684c68e37 0x8e1b8802304f5 0x12d2158c5630561 0x131e26383a50756)))) (q (q (q (w 0x1c4a022c12b0089 0xb1c2fc44cd8122 0x1cd62ca83348e27 0x15fa09fc13f0d19) (w 0x9a6002826905c2 0xada346c0050d51 0xb7c1eb46a9806a 0x223dbc1c30ee3)) (q (w 0x7b40ec466b8cd6 0x15860de85608fa3 0x9ea1fec3fd0b05 0x1c123efc3b902a6) (w 0x1f961b083550292 0x12323f3c207049d 0xa4c14447e987d2 0x1e441d084ce8fd7))) (q (q (w 0x5860b087cc899f 0x120e241856b0935 0x1fb600a80110621 0x1afa2edc2d70bb5) (w 0xfbc30242cf859e 0x122430584c48fdf 0x16923f9c3a70fe3 0x11922d2c4bf0e92)) (q (w 0xcc42d247f58232 0x11923fbc4070b4b 0x12623fcc4a50236 0x11823fbc4090fee) (w 0x117a089c46b0226 0x1fa4268445f8236 0xa640d8842c88c3 0x106a216c2ed066a))))))) (q (q (q (q (q (q (w 0x114c27f446b87de 0x1fee05284dc8fd3 0xcd23fec7f7083d 0x1b623ffc25504ae) (w 0xe9c25448018362 0x142c25248038946 0x12c41d384be900b 0x142c0cb8614900f)) (q (w 0x202611686f10662 0xbc41e981b70ef5 0x202414c833505ce 0x223bdc7f7045a) (w 0x20260f5805b0386 0x9b2405c051083d 0x3e18880d1001e 0x189c1a1829f0e69))) (q (q (w 0x1cd617885828c4f 0x6b40c3880d866a 0x2bc028800e901f 0x1314244880f0406) (w 0x12f423283e707de 0x444282811b0836 0x189c37887ff0ef6 0x3e25287f70b4a)) (q (w 0x3a220c2990881 0x1fdc2d286270fa6 0xfc619e83f0801f 0x1afe30686090d7d) (w 0xd142ca85db0b71 0x176e3fb83310f76 0xcd43bdc1b10881 0x176c35f83450b2a)))) (q (q (q (w 0x1a6a2edc00f0fee 0x16d425e46bf8532 0x176c31384c50b6b 0xdbc37a480f8fee) (w 0x1bd423584888deb 0x176c313800f097a 0x20022edc80f0fee 0x1fec232480f8222)) (q (w 0x122419b88118242 0x14d440788010dea 0x131a2edc00f0bb6 0x189c3e946f58f76) (w 0xcd237ac7f70dea 0x176a35fc5950d7e 0x1902007c00f0dea 0x133c25a45db86de))) (q (q (w 0x1f842ef44b58f22 0x1fdc31384c50a6e 0x15aa2efc5a5001e 0xfbc24346f5833e) (w 0x23421e44b38966 0x160c19883d8811b 0x8b425243d98bbe 0x12aa1ecc3d9087b)) (q (w 0xf64211c423084a 0x161436c400f801e 0x44430843d9840e 0x12c41ec84258246) (w 0x3e2ef800f066e 0x113208bc11708bd 0x3a40cc445f8afa 0x16163e784c08333))))) (q (q (q (q (w 0x16d626286f10b69 0x11ea297c1d30a5d 0x12402a80790352 0x29426e8119021e) (w 0x46607084250912 0x484212c2050fa9 0x189c22f85b48bbf 0xc9402885df0b4a)) (q (w 0x1ffc3fb84d9066e 0xbb43fe8335053e 0x1b8c38a445f801e 0x145c0f685b583ce) (w 0x8b408d81f10912 0xbfc37884a508ca 0xe1c313845f063e 0x1ffc3fb865d0b4a))) (q (q (w 0xbb43fe8335053e 0x7f42da4517801e 0x12c408c84648b6b 0x189c1c385170b6a) (w 0xa8422f831f0b4a 0xcd426c865d053e 0x1ff417f83370ffe 0x3e00782ed0fee)) (q (w 0x11ba08cc26509f5 0x1d6c25240db81b6 0x13ee31986b088bf 0x145e04d80ab0195) (w 0x36e25f80db0961 0x4222d2c3ef0911 0x48c3b345b5814a 0x18ce074841a8c23)))) (q (q (q (w 0x44a371c3e30b6d 0x11343224113822e 0x114c0d08182822f 0x68402784508e2b) (w 0x129c2b28484809f 0xd942d444858d8a 0x151c33845a9859e 0x1d6e0d987b88ce3)) (q (w 0x1fcc25f45a98b52 0x1b2a3c8c4b10ecf 0x18bc058800902ce 0x7040a086cf03d6) (w 0x1f8607180088f9f 0x11ea223c507088d 0x2cc2c741998332 0x1f820a2c1450fe7))) (q (q (w 0x192e111864b006e 0x16a41a287f70d7d 0x66629c81988b53 0x12fc25e87ef0911) (w 0x12f43ac84888d7f 0x17a617d85e88eb3 0x118a3f7c7bb0689 0x12f2400c4870a2a)) (q (w 0xfc430145a58b4a 0x127424f843f05ae 0x19c21f8c331092e 0x1e422a3c5470fc2) (w 0x19c61f887cf0a72 0x662310c6210b71 0x163a0ccc5390ece 0x17fc3b4813d060a)))))) (q (q (q (q (q (w 0xfc433887fd0332 0x6663fb800f0b52 0x10dc0b180270d3d 0x167c1bb8341088a) (w 0x9fc21783930466 0x125c24e8495093e 0x8ce0bd834b096a 0xfc625f86030981)) (q (w 0x19c6105801f01a5 0x1a7e13581430f29 0xc240b380970011 0x10141ac83c90d96) (w 0x3ec09c83690b06 0x192434f854701e6 0x1a7e024810a8c93 0xbf43c8c1390f29))) (q (q (w 0xef4119841f0c92 0x50c1ad42338662 0x8cc209464984d6 0xcdc0cc85a9001e) (w 0xcf41f842338fee 0x1e562d483f18962 0x192a11ac6f10469 0xf2c2c147cf828a)) (q (w 0x19bc36dc6db0fc3 0x126428e8695044a 0xcac3f082248cdf 0x1264337801905ae) (w 0x116200cc4990f9e 0x1e2c3b2845b085e 0x1a2195c15b0066 0x8a401e86db0ce2)))) (q (q (q (w 0xcac027445b800e 0x116c0ad80330eca 0x190c115847b088e 0x1a941b48356809f) (w 0x3dc027800304d6 0x12c400c80f301f6 0xcc424c82a10532 0x13e28e84468033)) (q (w 0x119200cc5f70031 0x44407bc4890d86 0x13c28e800705e6 0xc7c325847b0962) (w 0x119408d80f6809f 0xbce25880f7894a 0xa84027814508f6 0x3dc23d404f863e))) (q (q (w 0x165a11ac235063e 0x8ac11a81c10bd2 0xcd424c8019009e 0x66411987950b2a) (w 0xcdc00787f70662 0x163200cc5a90fd6 0x940b1404f846e 0x111416f84370012)) (q (w 0x5e42ca85b90c92 0x167c1bb833d0682 0x127c13f8393085e 0xef41988497093a) (w 0x58e0bd834b096a 0x50c1ac81a30be1 0x58c11b854704d6 0x14dc25a86328287))))) (q (q (q (q (w 0x8dc32585370ece 0x1fdc00785a90932 0x89a0b1c3370032 0xc2c680ef02e6) (w 0x50c24c823702c6 0x16a419b800f0fee 0x8dc39541438032 0x130426b847282c7)) (q (w 0x3bc091822702b6 0x12c411b87e7046e 0x1264077c16308f6 0x3c3fb80190286) (w 0x127200cc5a9066e 0x50e1988497087e 0x3c0a186e30c89 0xb5c2d48537096a))) (q (q (w 0xd143fb85950b72 0x12cc20d41438032 0x1afa0b1c423096a 0x16a400c81630846) (w 0x5e6182833882c7 0x12640b185970b62 0x3bc00c8345001e 0x16a419b800f0932)) (q (w 0x106a00cc1430fee 0x1fdc313871b0df2 0x3c25084210032 0xa7c149852a81df) (w 0x15c16783b88287 0x64409b8009029e 0x45a09bc1a7031e 0x8dc00941178a72)))) (q (q (q (w 0x71409b81170346 0xb9c178876907a6 0x5a43138143066a 0x3bc00c83370fee) (w 0x45e3c986448027 0x4de17382ed0bb1 0x4c23d8535022d 0x4e3fb80190c4e)) (q (w 0xe340b687b10671 0x4dc19a829f0526 0x1fdc00c86270ffe 0xb9c1788768822f) (w 0x1da40bc8116826f 0x3bc009813707c6 0x12dc3a0850c8027 0x1cbc26b40ef8f26))) (q (q (w 0x12c42608759032e 0x18fc39a4117846e 0x5e60a18163866a 0x56c22081970f05) (w 0xcd414f8293071a 0x6663c984b10e6a 0x66431f84d90d35 0x189c24c817908f6)) (q (w 0x3c00c80130fee 0x121407b80ee82f3 0xe2c028847b02b6 0x58c14f82930286) (w 0x3c24c8179089a 0x1fdc00c86270026 0x3c24c40ef8ffa 0x10b43bd880c801f))))))))) (q (q (q (q (q (q (q (q (w 0x50c08b847a81ef 0x3bc00780f702c6 0x643138013066e 0x146c3e340ef8fee) (w 0xa4c1c582010e62 0x3c09b8335053e 0x1fdc00c86270026 0xfb426a400f81de)) (q (w 0xf94249401387d2 0x1342009c0130922 0x2200cc4bb074e 0x3be0f586cf0162) (w 0x19ca07bc19108f5 0xdbc103867706de 0x4de051810c822f 0x3620a1c4ff08d1))) (q (q (w 0x1a3206cc10909ba 0x1c9c2f341638022 0x66601f80fe82f3 0x11ea0f5c417048d) (w 0x7b40cb82278d56 0x8d6024810c8467 0x91434182330485 0x90e17482e08467)) (q (w 0x19ea150c0b105b9 0xab2167c33b0166 0x14940f442dd80aa 0xbc619d82b685db) (w 0x1122195c1510f11 0x60c04080270016 0x734086810b030a 0x1ed2005c247048a)))) (q (q (q (w 0xe8c20d40278676 0x6bc102824a8103 0x3fc26c80d2839b 0x91e070810e848b) (w 0x32c19bc4d900f9 0xd0602a810e8673 0x106a096c0590259 0x30c03e43578742)) (q (w 0xae21bbc04301fe 0x10b60c684238d22 0x5fa217c40b0cf9 0x69c23d417f8642) (w 0x10fe15d82a8886f 0x1292220c74d08a9 0x12c08544458236 0x11262408482888f))) (q (q (w 0x12fa22dc5410211 0xa442f74469874a 0x8043754473870e 0xa2e14584a28903) (w 0x1ca2241c54f08e5 0x8dc308448583f2 0x12ce16383b68923 0xb2602182c900f9)) (q (w 0x7aa26ac09b01fd 0x1f0c34b41d583aa 0xea420d41eb8272 0x8fe11f879c8a1b) (w 0x94a295c0e1093d 0x1a5a29bc1fd0b5e 0x9d416a4539834e 0x15061f584c285ab))))) (q (q (q (q (w 0x18ea2a3c04b0de9 0x47c372454f8146 0x6440a484f48b1b 0xdac13d459582d2) (w 0x33c03780cc86d7 0x14dc088810c80df 0x4da2cbc0490146 0x165c02b85050092)) (q (w 0x2cc0df80088b2f 0x120e20e8482837f 0x4443fa85c90ff1 0x14fe29f84bc8b3f) (w 0x77c0e0836f0ce9 0x59c0f181948b53 0x165e0df8597037e 0x2ec39945af88f6))) (q (q (w 0x39401f80fd013a 0x93c2cf845f0a0a 0x17260ef81bf0222 0x28c2ecc6c10961) (w 0x10022e4c5c90b5e 0xe322f4c6690486 0x202c2cf45f1850a 0x172410c80a30bb2)) (q (w 0x167e0ef85af02f6 0x117c28280e50331 0x55403945af8222 0x117c282803f02b2) (w 0xaf426045c98222 0x4440398504857b 0x141402c85c88bb3 0x6fc0ef81c10cea)))) (q (q (q (w 0x6fe08885370b3e 0x6fc051823708b5 0x15dc1438348837f 0x554126445b8d6a) (w 0x77c0e08675037e 0x1ad42a084bc837f 0x6fc37881e30836 0x18ac23f81c10692)) (q (w 0xcec2d485970b3e 0x5b43e541bf8b3e 0x70410082ec88ff 0x12c09b42ed837e) (w 0x6bc0a4845503d2 0x4de1278111049a 0x4de09b848508f5 0x4dc11582370885))) (q (q (w 0x4de17681f90382 0x79c0a782ff0c81 0x93e0fe81370de6 0x11ec26283d10979) (w 0x93c09a8535027a 0x4de0fc813703ca 0x93e20e85f5001d 0x68c09a81f90db9)) (q (w 0xbb61f384e883f3 0x92624c81110491 0x1d7a1e8c1490dd1 0x135c3a244438f0e) (w 0x1bdc3fa448588aa 0x13a60fc80510222 0x4dc24c844308f5 0x12620fcc4e903f2)))))) (q (q (q (q (q (w 0xb4a06dc54d01b6 0x1efc2e782d3826a 0x13a60d181d303fa 0x14de15c8291056d) (w 0x126426084d70881 0x8ec33a8123080e 0x524129824d029e 0x107c23d81d303fa)) (q (w 0x72c10786b28477 0x1bcc0db84990456 0x92432d81d303fa 0x72e23d81d30476) (w 0x1c22107c14904a5 0x126423781e7036e 0x7f40e586f70246 0x13041d1848503a6))) (q (q (w 0x7f40e581e9025e 0x1e5c274847b03a6 0x72e29a81d28247 0x72c08b85cf0e09) (w 0x42208bc1230362 0x7e408b41238376 0x6ee0fe87c0822f 0x1c720e9c137083d)) (q (w 0x7f410c81e5029e 0x6ec20481370396 0x45c09b81cb03a6 0x4de0df81e8822f) (w 0x99c16f80b10625 0x6ee2cd84ba8163 0x7920dfc75d08a1 0x4ec1008137826e)))) (q (q (q (w 0x74e15384ce8397 0x14ba092c1250399 0xebc16e41cd882e 0x7e61cf851083cb) (w 0x145208cc2550231 0x81c3c7411b8236 0x8661d6856483fb 0x8a11dc7a10e29)) (q (w 0x10ac119402384ae 0x92608f83768467 0xbb20fcc3e703f1 0x108420742dd884e) (w 0x8e165802285db 0x108a165c3610c9d 0xf1c18543778092 0xca406a876a878f))) (q (q (w 0x1d240264329865e 0x14fc1a7404d854e 0xa22153c4c30a82 0xa9c25e42898522) (w 0x12c402684548523 0x1f74232404d897e 0x1b442b48594854f 0x103e1d584bc869f)) (q (w 0x119a20bc3650d1d 0x21c03781b70ade 0xc0c004806707ae 0x1bec247830905fa) (w 0x55438186dd06b6 0x107434781390efa 0x11ec324833b0832 0x105c26983a1075e))))) (q (q (q (q (w 0x11ec1d0840f0686 0x138425e406f875e 0xebc23d83ab00de 0x21e0d387b880df) (w 0x11ec03784b5098e 0x1b42037c33b075e 0xe6c2f7435b88fe 0xe54239857c881f)) (q (w 0xcec03784b0882f 0x444080811280df 0x109e03786448227 0x10ae24c85d30949) (w 0x3ac073802b020d 0x39e11c81008057 0x1292220c1170fe1 0x126407084410b32))) (q (q (w 0x14d430081b700de 0x1fc2220c41d0cc6 0x704331853500de 0x110620e86010882) (w 0x17dc220841d0c41 0x11ce070849688a3 0x1fe2242c7e90e95 0x862267c1110db2)) (q (w 0x12c425e848900aa 0x10c3a885ee89af 0x13a619d880089c3 0xe24288c15b09ad) (w 0x114419d841d08f6 0x11943fd84988a2b 0x694267452f8912 0xd6c2a0c52f0fea)))) (q (q (q (w 0x1dc405045658676 0x44432340a185ea 0x33c06880a1023e 0x187c22085650ea6) (w 0x1bec20e833b06b6 0x14540aa814f02b2 0xbd630f83f707f2 0x10741518297070d)) (q (w 0xe1e267852e852f 0xcec1ad85190a81 0xfdc105856487ef 0x11ea17ac2f50a2a) (w 0x11fc1ad80a90a22 0xcec17a83e300a6 0xf8a17ac4510882 0x72e2db80090396))) (q (q (w 0x1d9411d43f788fe 0x159c2b481050252 0x103c0b78239052e 0x45c23d824f0906) (w 0x1edc1fb8051013e 0xcec22082f5083a 0x8ee20e838902b6 0xa5e05180490f35)) (q (w 0xd6c17a80d90286 0x3aa1fbc33b0476 0x138408243f98ace 0xfda073c0e70256) (w 0x93c04f80e70226 0x10743db83f90882 0x8ec19d835b0472 0x1cfa073c2f5022e))))))) (q (q (q (q (q (q (w 0x8ec073835b815e 0x1edc0e540e785ea 0x11ec22884d68397 0x2a40b781cb02b6) (w 0x2a619d841d0882 0x71616f81c507ad 0x8e408980450909 0xbdc18181fd0046)) (q (w 0x93c02986ad07c6 0x105c12d856708f6 0x27c20e833b01ce 0x5b40288441000e) (w 0x8c24240458152 0xcec0e5c2f70606 0xbd631f86408477 0x44c082823b0b72))) (q (q (w 0xb402281170472 0x159c23d824f02da 0xdc40288007013e 0x105c22080a904b6) (w 0xb6073833b083a 0x41417a81cb0b71 0x45c2e282390226 0x27c2b3847b049e)) (q (w 0x96c1b88051000e 0x39c19d84170882 0x1074016838f005e 0xaac27440458152) (w 0x1fd419d845300de 0xc0c01187df0576 0xdc4028847b05ee 0xcec20b844104b6)))) (q (q (q (w 0xb41c7827d01ce 0x144a016c045083a 0x18fc202830f02a2 0x11405a802d0b72) (w 0xc003825b06e2 0x114422080510152 0xcec073841d082e 0xf8c0bf8386805b)) (q (w 0xd3c0d3844100a6 0xcec0738417005a 0x6dc2154045883a 0x45c38b80ef013f) (w 0xb40228135069e 0xb6073833b083a 0x1c1410083d10bb5 0x2a60a485dc808b))) (q (q (w 0xc1405486ef0ab1 0x11620e80450b72 0x11ec2dc84cf0b95 0xb4c05180af060a) (w 0xcec20e862f03d2 0x1a62073c441005a 0x10741008723013e 0x6740c24113822e)) (q (w 0x1bc19d87570982 0x4d408b847b094a 0x11040168045025e 0x10140aa80e6808b) (w 0xc141eb85b903be 0x114220841d05fe 0x39c08981e881cf 0x9ec2784045808a))))) (q (q (q (q (w 0x44e01880ea81cf 0x109a0bfc5b508c9 0x72e3cb804508a2 0x72c0aa81510a31) (w 0x3d407682248397 0x1bf406783cb0142 0xc7c105830f0b06 0x2860568441083a)) (q (w 0x1404067c797079d 0x19c00680150142 0xcec0e581930df6 0x144022802d08a2) (w 0x563d28500801b 0x69c38285350c09 0x3400a84b1097e 0x11401684510676))) (q (q (w 0x16c293400d80a2 0x5ec0d28193031e 0x714028800d002b 0x7f429a400d883a) (w 0x11ea02dc6f10f2e 0x16fc3608455002a 0x111402782a6802b 0x119405280150222)) (q (w 0xcec00684b10912 0x3620e81c5008a 0x5241f78559019d 0xcec25e8489029e) (w 0x1140168451001a 0x1e5c35f84b0801b 0x114c22440158676 0x65c0d381b308f6)))) (q (q (q (w 0x14c1f180150e0a 0xcec0168045001a 0x1e8a006c4510882 0x14200ac25b0866) (w 0x40c22f402d86b6 0xa5c23d40458222 0x111422184ff09ba 0x14e08b849908ca)) (q (w 0x7ec074860308c1 0x129408d846480cf 0x8b40f840a18912 0x125c251846301db) (w 0x202207ac6f1090e 0x46e09a87990f62 0x50a0a4c0ab0cbd 0x50e11e845f0e5a))) (q (q (w 0x7160b4851d0cc9 0x56c00f86cb0cbd 0x43c10987f90146 0x1264070822d09fe) (w 0x240a181c5094a 0x50e0d285730d12 0x52c0a487f90a5d 0x27c1e941c5829a)) (q (w 0x27e20e825907c6 0x1dc187826f0599 0x146404f804709c6 0x71436a81290156) (w 0x15b40c9814b029a 0xcec0a180490e06 0x1a2400482df0236 0x145a023c1a50ae6)))))) (q (q (q (q (q (w 0x1bc20d407789c6 0x1704280809f8de2 0xd0c0238187002a 0x6942b9811b001a) (w 0xd0c2d2809e802b 0x5443174047801a 0x191a04fc1350a52 0xcec023809f0a0a)) (q (w 0xdf43c24015802a 0x69c09a87190dba 0x55c3178238813f 0x4ec3f9411b829e) (w 0x8e41be85910a3a 0x3408d83b5047a 0xdf411180528237 0x28c2e54053876a))) (q (q (w 0x55c0f4862f0253 0x11c08d8053029e 0x1fe423d800d0676 0x4a2029c01500a2) (w 0x1fe423d80a90e4a 0x14c179815100a2 0x5423d80510676 0x12dc0dd846280a7)) (q (w 0x160c36f86e88237 0x4a41e485ea8253 0x172a094c00d0402 0xe41c541438ff2) (w 0xe6c0a185c502da 0x1ec41e983e304b2 0xcec20e80a3060a 0x4a400a847b00a2)))) (q (q (q (w 0x341a18053008e 0x136a0c3c04709ce 0x28c02a84c1033a 0x61c0e081430236) (w 0x14c02384a50252 0x54028847b0ff2 0x56378806f0676 0xb4c023c54508f5)) (q (w 0x4f419d80a90b1e 0x1fe40068015068a 0x18bc0234053805a 0xd640aa81570df6) (w 0x1fe402983090f62 0xd1419d802d027a 0x1012023c00d002a 0xda4029c79105fa))) (q (q (w 0xcec03380ce8237 0x3400a8047067a 0x12c42d584be80cf 0x19c08d86cb02b6) (w 0x541a2833d0676 0x1440504067801a 0x118a067c04700ce 0x1fe402a84870636)) (q (w 0x12da08dc33b0d8a 0x11ec067811b00aa 0x11c19d806700a2 0xcec3ad845280cf) (w 0xd14033808708f6 0x11c0508015001a 0xd14033808700a2 0x3200ac015001a))))) (q (q (q (q (w 0x109a023c0150fde 0xd0c00a81fd022e 0x11e006805b008e 0x34023833b07e1) (w 0x122423584bc808f 0x45c02d80470686 0x36037800d002a 0x5637880ed0949)) (q (w 0x402023c0ab012d 0x10242fa402b8056 0x12ac1cf84a680cf 0x444212850480df) (w 0x25e0d38628810f 0x9842b186a90585 0x21e04387f48143 0x70c2a983fb07a9))) (q (q (w 0xf5c177841d0cc2 0x70c16f80b1068a 0xee2067c00d0cc2 0x7b409140ed8abe) (w 0x12402a80f68203 0xadc01a866a81ef 0x1b3208dc4eb0a3e 0x107a091c005001a)) (q (w 0xa6c2d04129801a 0x101c26641438dce 0x47422341878686 0xb6c18c830c823b) (w 0x342e741bb801a 0x716143868a8387 0x72e343827904b5 0x2a0f8c1170ff1)))) (q (q (q (w 0x79a0fdc19b0096 0x2cc2bf81e907fe 0x79c3c0849883cf 0xcec00286690b62) (w 0x129416780b30afe 0xc7c16740b3822e 0x5ba059c0b303e2 0xc09f409f813e)) (q (w 0x79e19d862a827f 0x7a614386570719 0xd520f8c4c70835 0x5a41c441fd82ae) (w 0x71c2ff83d28447 0x8ee333863e844b 0x96c13783c706c5 0x96c1b3800d0c0e))) (q (q (w 0x50c31f86090bce 0x5442fe414386c2 0x75428184a8847b 0x10643fc80f500aa) (w 0x1eec23d820d03a2 0x8ec18f81970686 0xfb42618143047a 0x130c0a183610f3e)) (q (w 0x130c0a181a707da 0x1dda07ac52d07da 0x14dc12d41d183ae 0x75e203877883ab) (w 0xe541db87e302dd 0x5be15f81d70502 0x12f20ebc36f0af5 0x12f207ac3ef01ea)))))))) (q (q (q (q (q (q (q (w 0x4a4261423b87de 0x75613381d48253 0x8f600685f305b6 0x45c3dd850103e1) (w 0x7c62ac836f0a6a 0x1a8423b806708e9 0x1c0c29880490456 0x15340f8870502ae)) (q (w 0x15642e881110242 0x1ad4133842c83e3 0x8dc0ab8530849f 0x49e0f88559024e) (w 0x18520f8c15704a5 0xdbc381853500e2 0x15342ad85310456 0x15640f881270922))) (q (q (w 0x49e205822280e3 0x1562038c1ab00e1 0x4427a42238312 0x8b41094279802e) (w 0xae401d84228427 0xa5e1b085588503 0x19b2161c7010771 0x1b2c39b42ef82aa)) (q (w 0x12bc365813685e7 0xbcc0db83bf07b6 0x14e40a08127067a 0x63a17ac11702d2) (w 0xbde0b4814102a2 0xbdc09b84ad05e9 0x45c0a081c10986 0x12520e0c16905e6)))) (q (q (q (w 0x12405181c1048e 0xbce08b85210a76 0x504179816b01dd 0x5540ab86aa82d7) (w 0xcaa179c1410d92 0x12aa17ac2f30382 0x12b420d83a1013e 0x16cc2f182010946)) (q (w 0x63c37d808d012a 0x5ac17982f50d56 0x11e40a086f10382 0x10841f9408d822e) (w 0x27e1f28710812b 0x46a050c2570141 0xc9c1e0411b84ce 0xf6c0de86590aaa))) (q (q (w 0x173c261416b87d2 0x7060708340831f 0x130a12bc4090985 0x6d425942f38b62) (w 0x70e0e184c2836b 0x106a0f8c1f10ab1 0x16c30242f580b6 0x48e09184c285ef)) (q (w 0x125a17ec42f08f5 0x6f42cc42ff82fa 0xc163b681928607 0x170a184c05b06ad) (w 0x16c309430f80ae 0xc9e02d860a8637 0x130a1a0c3d30985 0x101c261435787aa))))) (q (q (q (q (w 0xd0e1a184c286b7 0x130a1b1c3bd07c1 0xef41a443678a0e 0x90602d82408693) (w 0xb820e4c3bd0391 0xb6c26142e1877a 0xb7e16f84c285b7 0x10421b4c3c50985)) (q (w 0xef4206437180b6 0xe261ef84c2870f 0x16021a3c3bd068d 0x1714261438b877a) (w 0xe6e2c784c2871b 0x130a1dcc3bd0c45 0x16c2c943bf8c12 0xf1621a84c28783))) (q (q (w 0x1a121e3c3bd0c59 0xef403543c980b6 0xf2e1de863880d7 0x1492191c3bd0645) (w 0xef439d43cf877a 0xf4e35684c287a3 0x132a1eac67f0985 0xef425c43d7877a)) (q (w 0xf861de86fe87bf 0x58a1f8c3bd0f11 0xef41344163877a 0xfce1de865484d3) (w 0x4a1fbc05b09f5 0x3c2614013877a 0x5160a284c2801f 0x5e21fcc3bd07f9)))) (q (q (q (w 0x16c0054179877a 0xfee2c884c28017 0x1bb2195c3bd0655 0x1b2426143fd877a) (w 0x101e1de867487ff 0x19a2204c3bd0bd1 0xef4148440d877a 0x103e1de845a8523)) (q (w 0x130a121c3bd0485 0x19c26140b18162 0x3b602d80ec80cf 0x1fc21dec05b0a19) (w 0x34261441180b6 0x33e06784c2801b 0x130a0fdc05b03f5 0x72c2614187830e))) (q (q (w 0x89611284c28397 0x130a02dc05b0101 0x6ec2614081847a 0x50e0a184c28377) (w 0xb2a0b7c16f0985 0x6ac0f8423d8356 0x125c1d3849c83e3 0x106e17b84868597)) (q (w 0xf7e1ef84c705e9 0x10860ad83910dad 0x6ac37d814f0ab1 0xf7c26384208847) (w 0x1ecc17a43df86fe 0xf7e1bf83df098e 0x12343f2832709a1 0x11ec3b185c70692)))))) (q (q (q (q (q (w 0xd241c3839702ce 0x3ba210c37f07be 0x7cc1fa44278282 0x13441ed80710952) (w 0xd241aa86bd06ba 0x109c24683ed072e 0x10840b98175043a 0x5cc09c837f07be)) (q (w 0x10861bf83df0842 0x62635e8189052d 0xe1a111c22306a9 0xbdc24b429786fe) (w 0xe1e3b182f486ab 0xd243f2801308f6 0xa5c1cb816707be 0xd241cb85c706fe))) (q (q (w 0xbd214bc3df06fe 0x109c0c4842b8026 0xf7c1a48173043a 0xdfc14b8175072e) (w 0xf6c14583f4885b 0x108421683a70032 0x87421381890026 0xd240b9822306ba)) (q (w 0xa5c0ba839707be 0xf6c07643f586fe 0x9340f682f50032 0x624009829b07ea) (w 0x88c1d8821d084e 0xe5c1ef834902e6 0xa5c0ba821b0732 0x1c5c0ba401986fe)))) (q (q (q (w 0xdfc1cb825702e2 0x6260cb87d881db 0x128a111c41b0919 0xa5e3b082f70876) (w 0xa5e14b83550939 0x106423086d701d1 0x6ac21d880281d3 0xb2c1cb8171032e)) (q (w 0xb2e1bf801904ae 0xbd416581390df5 0x5c40ad839101d2 0x3b412b837f02ea) (w 0x62414b42cb8032 0x3b416584230a02 0xdfc1cb817102ea 0x12a20c4c01904ae))) (q (q (w 0x5c2145c28b05ee 0x95c1bf83970fb2 0x7cc14581ab0032 0xdfc1cb81710446) (w 0x640c480ed04ae 0xdfc0ad839101d2 0x124a074c01901da 0x128417b80f501da)) (q (w 0xe5c07484bb09a2 0x25c00c825706fe 0x5c41cc83970536 0x661bf801904ae) (w 0x3a617a86a108e1 0xafc32b809702e5 0xdfc00c8399083a 0x3a623680e8812f))))) (q (q (q (q (w 0x224041809b04e1 0x93428280e9020a 0x1674077809702ae 0x17c02482590546) (w 0x87c2ea8009031a 0x5d410e821b04ae 0xa5415a818b0ab2 0xe6415f865702e6)) (q (w 0x93c1bf8019083a 0x5d40b982570692 0x10741cc82bf0cae 0xdfc1cb801906fe) (w 0x21407581028033 0x2161c883708107 0x1d2044c2550e19 0x4c00740978186))) (q (q (w 0x3a63a182f48027 0x127a076c3a30635 0x16c26040ef8742 0x7600e80c8820b) (w 0x942094c2570251 0x1640044173846e 0xac20c4c50502eb 0x28619d80a109e6)) (q (w 0x62e02c82c50565 0x23c0ba833b0571 0x4320c6c2fb059e 0x63408b80a30a0a) (w 0x63619d82b90092 0xeb438383c905e5 0x4dc1eb421b88ae 0x1f2410d421d85e6)))) (q (q (q (w 0x86e08b81bf0676 0x28c08b8505037d 0x103c13b8080837f 0x1024214845c8103) (w 0x1c1c17982210456 0x78c3e481e10896 0xec01c81bf0102 0x45c282821b0cd6)) (q (w 0xb3c057818d056e 0xcec051808f05f6 0x2401d878c837f 0x11ec04782fb059e) (w 0x12f20dfc18d037e 0x8d40df41e388d2 0x6fe08b80a30a0a 0x2202dc3eb00b5))) (q (q (w 0x86e04782fb059e 0x16e24f805b0935 0xba42c183d70209 0xb1c040847b05b6) (w 0xcec15b8195058a 0x6fc02c81e105f6 0x63410d803b0436 0x87426e849a820b)) (q (w 0x20423e82f507d6 0xbec19d80a3032a 0xd7c148408185b6 0x100c26284c1097a) (w 0x16ec09784fd029e 0xd2417482fb0102 0xb1416387f905b6 0x2bc19d8117056e))))))) (q (q (q (q (q (q (w 0xa1c0df8059020a 0x43201dc18d0076 0xec00440818ede 0xee04782fb059e) (w 0x416017803901fd 0xea08fc11f0331 0x91c35b403b860e 0x107c0d5861a831b)) (q (w 0x4ac34e80d88333 0x28c13c80eb0332 0x2d400880030fea 0x28c38340d9811e) (w 0x36423d862b0fea 0x4427582b90aa2 0x964047803b016a 0x70c1dc82e705d6))) (q (q (w 0x36619d82fb060e 0x22075c12101fd 0x79c383847b038a 0xa407541998676) (w 0x2414382b90062 0x2b40cc8505022a 0xbac04780a301b2 0xc1c0e183b905ce)) (q (w 0x1262014c33b05f6 0x36609981dd037a 0x18c35a847b097a 0xfb42058381070a) (w 0x2d400882b9083e 0xec244808f0ea6 0xc1c1dc82590cf2 0x28c0e1833b05f6)))) (q (q (q (w 0xc1c19d80290ca2 0x18e1a485ba8053 0x1840ccc2810ae1 0xcec3528063028e) (w 0xc1c014803b002e 0x41422f401785f6 0xa040ca41058222 0x3a423d414780c2)) (q (w 0x11b419d8307028e 0xa41a480170d6a 0xcec2eb40178076 0x23c00b828d0012) (w 0xbec18383b904b2 0x19c00bc0290676 0xcec051808080cf 0x1c1c0cc847a8103))) (q (q (w 0xb6c162810d0092 0x28c03380810676 0x19e18380170052 0x1262040c3bd08b1) (w 0x12c0cf84bf0e16 0x1dca0a3c4c10102 0x65603082810346 0x14140ca814708f5)) (q (w 0x284014833b058a 0x19c183801705b6 0x13042a38080828f 0x14140ca847b097a) (w 0xbc010825a8103 0x8602c818b0506 0xcec0a3811b0102 0xb6c050802905f6))))) (q (q (q (q (w 0xc05a8307002e 0x19c2448111011e 0x13c08a402f8076 0x82027c1110a0a) (w 0xda420f4021858a 0xfa426282090802 0x84282804f005e 0x2d403381110912)) (q (w 0xcec01d808f0006 0x5c16d830705f6 0x2405687f4805f 0xec1bb810c8077) (w 0xc1c19d808f0146 0xbc2014c02f0052 0xb6c01482c5060e 0x440044017802e))) (q (q (w 0x46017808f002e 0x13ba00bc3c108dd 0xa619d83010632 0xbe008833b0615) (w 0x11b425e80d90911 0x122c07684c88077 0x127c0fc84a0809f 0x7741ae81bd0c4a)) (q (w 0x13c244813306a2 0xd5a027c11708da 0x13c02cc35b068a 0xf8c11b8117038e) (w 0x54c23e80d3013a 0x81412983d90362 0xbc12e85f509f2 0x177c23d81210146)))) (q (q (q (w 0xc00885f3016a 0xec112402f822e 0x91411b851f0a12 0x48408b80fd01d6) (w 0x13e020828308f6 0x138c02780310051 0x2ec060831f017e 0x442ef802f0602)) (q (w 0x45c00180b50146 0x71c1f18340805f 0x1042ba404f822e 0xe5c15240678062) (w 0x161417684c48103 0xd1c1c780810662 0xd242de408f85a2 0x28601b829f0be2))) (q (q (w 0x161a06cc453021d 0x20406c847b0272 0x104027808f0142 0xdc01c803101aa) (w 0xd6a027c2d101ca 0x83c04083590076 0x5540d180f308f6 0xb4402782530b46)) (q (w 0x45c01c80e500ce 0x10418c831f0242 0xec23d403989c6 0x45c129842505de) (w 0x3f411b80eb001e 0xe427180410242 0xbec05d80c1017e 0xc05a80a30602)))))) (q (q (q (q (q (w 0x11ca01cc02f022e 0x1e8422980d9055a 0x19e32980d2809f 0x2d405e81210ca5) (w 0x3a047c1170006 0x81406940a185c2 0xc05a8121011e 0xea047c039022e)) (q (w 0x45c369403b878e 0x10431a8102817b 0x30401d825a8183 0x45c0c1815b017a) (w 0x61201dc1210146 0x97413182ad0e82 0xb4415e825b04f6 0xec00781030082))) (q (q (w 0x1a402887a108a6 0x4940aa81a308f6 0xbc090824b032e 0x27405b80b90072) (w 0x45c00180b5011e 0x12f40c6856a8077 0x28c08b84890083 0x2f611b847b08a6)) (q (w 0xb4405e826306d5 0x9f415584b0817b 0x1e840348171007a 0x30615e847b08a6) (w 0xdf42de825d009d 0x304142803d054a 0xaf4168806908f6 0x2f412d84890082)))) (q (q (q (w 0x28c08b847b08a6 0xbc0908425046e 0x2d404e80b70072 0x3e407d81170006) (w 0x2e43de808f0076 0x45c00180b5011e 0x3c410280668077 0x68c0c840418242)) (q (w 0xdc17a87a108f6 0xc6017803b0062 0x2e410480130055 0xec02080e50242) (w 0xc05a802f0072 0x1042d18031022e 0xc05a80390076 0x4843d74013822e))) (q (q (w 0x45c00180b50026 0xbe12c80a08027 0xc61ad863d082d 0x1f5201cc0f505e9) (w 0x3420f82570dc2 0x45c24482f507da 0xee25f84c1073a 0xea020c1170821)) (q (w 0x1c43eb403b83e2 0x1302027c1ab0ab2 0x19e02784bf0e22 0x122403383ed0251) (w 0x204400b4067822e 0x44408b84890b0a 0xec02780670932 0xee02c8340802f))))) (q (q (q (q (w 0x147c1db829509c5 0x44013404f8236 0x9e31f80118be6 0x1c8434740598cce) (w 0x8f2033c3650d2e 0x136428f4069840e 0xa6c2c440718022 0xd22047c343078a)) (q (w 0xe6a050c2570816 0x39428e813b0f62 0xc4c1308122816b 0xb9c2bc40b985be) (w 0x4043ba40bd866a 0x36616285f88183 0x3ae0b683430f95 0x3b60e983af05f9))) (q (q (w 0x3c615d819700f9 0xfea023c2df008d 0x45c25240b5816a 0x4e003801281eb) (w 0x16ca058c33b0161 0x11ea07cc011081a 0xebc17a40fb823a 0xe540f4816e81fb)) (q (w 0xeac17a4101857e 0x4760db85d28237 0xf4a090c1110f5d 0xc8406941238686) (w 0xfb438840d38416 0x19c1a3834e8273 0x1a3c263413b883a 0x55402941478692)))) (q (q (q (w 0x19c3e9405382a2 0x130440383af08f6 0x69c19d84b10742 0xe841d784c108f6) (w 0xbfa033c33b0962 0x6f42b74153875e 0x12d41b2814682df 0x11320a3c69702d2)) (q (w 0x4ee0a384c70276 0x1ea20a3c0530d55 0x1cf405441718366 0xc5c2ed418b8b42) (w 0x51a0c5c18b0866 0x12220a3c0510406 0x34033831b0656 0x12f40a08304831b))) (q (q (w 0x19c18d848907d6 0x63403382f5001a 0x1a0423d418d8932 0x1d7c24c80e1031a) (w 0x6561e484bc831b 0x66c26084550316 0x1294033800d033a 0x120423d418b822e)) (q (w 0x1c3c262418b8316 0x19c006818b0333 0x1294033800a8317 0x12040cc419b822e) (w 0x19c006819b08f6 0x14fc1bc418b8316 0x64c25f814104fe 0x3dc23d815b02d2)))))))))) (q (q (q (q (w 0x340c5804900aa 0x3de0c6875f00ce 0x3dc0c5c31b0911 0x3d207bc067001a) (w 0x119436184890016 0xcec23d80510eae 0x3dc0cb875f00ce 0xfac02984bc831b)) (q (w 0x3dc033800d05ea 0x19c0068199031a 0x94c3e8849880a7 0x122405281af02e6) (w 0xa9c23287f5022e 0x1742033c1110ff2 0x38418140f78222 0x14c03380f7094a))) (q (q (w 0x4ec17a40f7801a 0x19c02880f70932 0x3de19d800d00a6 0x34029802d00cd) (w 0x1312016c0f70912 0xf9425e8489028e 0x14c03383eb07da 0x69404340f7801a)) (q (w 0x19c02880f7005a 0x1312006c053001a 0x7c03b402d8cb2 0x14e2aa848880a3) (w 0x70a033c2370e59 0x169c26281f503b2 0x6a4033849908ca 0x1fd415380a5002e)))) (q (q (q (w 0x19e23281170912 0x104203bc6bb03b5 0x19c08b854b099e 0x4ee0de81c281ef) (w 0x51e2d286bb03b9 0x4ec0a383d10385 0x294033847b0082 0x10608b848908ca)) (q (w 0x1041d184150981 0x19c23d87ab0932 0x1ae425e404181ee 0x4ee1d783ad0962) (w 0x45c18d83ff00ed 0x52c10381cd0276 0x3dc02081ed02ae 0x45c244800d014a))) (q (q (w 0x6bc033847b08ca 0x1e8417a4041854e 0x10602087f480cf 0x2203bc00d083d) (w 0x52e05680f78026 0x2402b806708f5 0x1cc03e82c102c6 0x3427180430592)) (q (w 0x37c0874067803e 0x444349804081bf 0x4be09781dc821f 0x4c421880dd01bd) (w 0x60c0c2815f02ba 0x18ec014801081bb 0x53 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(5,4058576456583313883150),(6,223),(7,14832746610),(8,15503917263),(9,106113409409163),(10,105557076140057),(11,15705055407),(12,16846266539),(14,6789122479188201341063),(16,64080706283422559432220811),(17,8892303533211192443025),(19,136904701501644),(20,127007485796494),(21,66497856892333821558685842),(22,136347160117308),(23,995411529951715474),(24,1085496717980835954),(28,132498533605431),(29,1099004767009914994),(32,12953255969),(34,8117432186925086769185),(35,6567734528705788272754),(38,1053955572166934608),(39,72846304027456941967409305),(40,7526992244335807979665),(41,819718358127042586),(44,136905372786895),(45,8855473085557179367471),(49,128658364293235),(51,4401718687249066687208646876512371),(52,1121528813870129327),(53,136903090839667),(55,1080990367291924544),(56,127008425763018),(59,250),(64,72544183244010527542296716),(65,66497856892333821558620298),(66,15905751100),(67,11745230881),(68,136354006147224),(69,127007485812883),(70,1058472918306521134),(71,72544220187038820416839794),(74,545000433883349080),(75,537328847096122236276697055372),(79,66528171925611),(80,16846184635),(84,12282372246),(88,1040445325658185842),(89,136903090692231),(90,842273747042017394),(92,8486502183534656118898),(94,122060623413398),(96,6751801097942783492122),(103,1053956124540297330),(105,9187397371002539376776),(108,8670969630322890776715),(109,128656686399644),(110,33247637002929570060820494),(115,39216931939441972540383522010923368584),(116,128658296455215),(117,8855495628299160346738),(118,8855279426377773604943),(119,1080966172600033338),(120,5903611202507966652465),(122,1499200),(123,869281049879920774),(124,1040445323443585139),(125,95661873905681),(126,7919493167),(128,5071199159044731563825615095677042),(130,8117481728719608438817),(135,12953198625),(137,102264984453263),(138,10470162465),(139,1581239),(140,122059280818311),(141,7919689807),(142,12013019195),(143,66496713050082214595928203),(144,132504104411169),(145,619041052557934117155933143154),(146,106115489800337),(147,1080993118353318063),(148,1532018),(150,62871780292669494613074056),(151,752166012648308758),(155,1121499123901980838),(156,63229502775351),(157,127554489802799),(159,8634008573885799587975),(161,1121528813869990002),(162,1040434330541809778),(163,8486321959278500765718),(164,6789108968389117878408),(165,869281050014179474),(169,7600896288926283980832),(176,3947959048583220944910),(177,122055388356723),(181,544998780857442359),(183,4464643553819619680281),(184,132506654998673),(186,932325396946477190),(188,9187564043225643245683),(190,35738087710752),(191,83566574960666),(195,1058472916428152946),(196,7637816817918155997217),(197,12214755438),(199,15772401778),(202,15435980910),(204,16643940462),(208,1080969473349263407),(218,1085497266461483153),(221,117108257243250),(224,43434669105174),(225,1925234),(226,8670969627573507973259),(228,100067571810419),(229,1058472920589369458),(230,136354341593207),(232,4390617855957936635927),(234,8523395677733214814350),(235,136905372664016),(241,15705358447),(242,43985767284783),(245,127008761045162),(253,495431696293036049),(254,127008761127078),(255,7969817686545534206097),(265,35738087669786),(266,94012204007450),(268,463901001343385614),(275,1040432681274703918),(280,16108011631),(281,8523219982912391184416),(285,15436013623),(287,7919747137),(288,35738154893360),(289,134704335569011),(290,4239479217460481894408915371786376),(292,4462667441652123926058495919726737),(299,16845856882),(308,113809520910451),(320,8634076139426088837262),(324,128656887890123),(336,999917878827737235),(340,58829241442374),(344,8892330559207405863110),(353,1085481871218172046),(354,116562259992721),(356,72845344589573134576918664),(361,1053944579668443311),(362,1080983221607956624),(364,4206317070399232958482),(365,14295916658),(366,8121098343),(367,14161174642),(368,116562393710707),(378,966766),(388,7919771727),(391,61057211016662830317445259),(401,1121523865396904051),(403,8121073719),(404,6936696433976229380170),(409,66528171483165),(411,66801158213357756927279240),(412,4482848325663525781442146834940040),(417,129208120270962),(419,15436898419),(420,15705333875),(422,616567892008640794358029500486),(425,127558852821199),(429,16846250098),(433,16443408499),(435,842271545871089778),(438,9187564044874642219212),(440,7785513020),(451,128656685842479),(452,136905641074802),(453,1121523865061326963),(454,8670811988389457387634),(473,1085496168627699853),(478,7919722543),(479,9187564043225643262066),(481,950324400279535666),(483,1040453574210429043),(484,7718420583),(485,6863013045421294633075),(486,797195961876471822),(487,136901547057267),(490,1058472919582457970),(491,136354877857907),(496,1117005965272440910),(504,837770698043023475),(505,69521425910033900995919987),(507,69822218379288215059660832),(508,136904030486643),(510,569519521424211857348624973939),(515,136904768422003),(518,119311172780147),(521,136904701657263),(530,106114617442457),(533,136351656599662),(537,132505379938449),(539,16174686254),(542,12885401659),(543,114906146398278),(547,25840670949393),(550,131956832059503),(559,12886179873),(566,126456051982451),(602,131957100494959),(618,66496823744058005826723980),(620,14832836817),(622,3959685142),(623,1523739),(625,14564294809),(626,126456320278555),(630,119311240405195),(635,508942495779250208),(638,131957100691567),(639,3959685134),(642,12886081569),(645,35738087718944),(647,122059818082454),(651,7969714102104837218440),(653,102816686727315),(655,127007553347786),(656,1040432131183337622),(657,136352328237113),(661,131953878499355),(665,999913480378720398),(668,132506654728362),(669,1040432130981970062),(670,927847088032440384),(673,122060086124691),(676,132505715417264),(677,15704899695),(679,127007485706263),(682,517946946456313882),(683,6494024117452704669832),(686,7969930299079227023496),(688,4464643553821163216951),(689,132505379938511),(693,463901001410535438),(699,127007486197902),(705,16712106200),(709,7600923351755667136544),(710,65289410557456870878118033),(714,129205167054990),(722,15436529783),(726,1130532713315066002),(727,8117432186374928293921),(729,127007687565462),(733,15503999183),(741,927843780974084118),(742,869297544769020057),(745,4362559538),(748,7084342435913606955041),(749,136905372663991),(751,106114617417881),(752,136904701657304),(754,136904701657271),(758,136904768495769),(760,9224435015573210218635),(764,8670969628123867521163),(765,122059884716167),(771,1085496168627699916),(774,9187564044875917402320),(775,1040453573807358087),(779,6493974574008512921740),(780,66498742345056558871937164),(782,8597155617033971507350),(786,1121523865061171353),(789,15772401851),(792,114906146398222),(795,9224453029972793704618),(797,127007485771918),(799,16711885004),(806,1085496168627699915),(812,66528171753532),(814,121510599155912),(832,43433863675930),(847,9596829722),(849,752161614132011022),(851,1085481873164558512),(855,8486502188486216564870),(856,1040432681274695830),(858,127008761307302),(867,6936818044912077586578),(893,96768768655499),(903,8121114734),(904,7919771755),(905,8892389111500119351435),(907,132503433502859),(908,132503433502890),(911,101167352135833),(924,127006546452650),(929,128658296397871),(931,486447588594638895),(935,1085495067438088337),(937,10268893322),(938,136904701575361),(939,13824811023),(945,128656685785135),(950,9597050912),(955,35738087784480),(959,508942495980576800),(976,131955220668463),(979,66498483964537087903039633),(982,8855491099955487432747),(988,132506856513712),(994,127008761110705),(998,355810761995796494),(1001,15436726383),(1005,131953073455153),(1014,122060287369351),(1020,12886147105),(1026,105557076082720),(1027,15705161839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x7605682050039 0x45402080ab01ed 0x43c04340df821e 0xfa409d82f4810f) (w 0x534066831f098a 0x45c2448159040a 0x7406f808708f6 0x322043c1110082)) (q (w 0x7406f8087040a 0x10200ec0410222 0x52c30e40878242 0x44418f86250412) (w 0x454020801d0136 0x2b406f40c9821e 0x8bc0e740cd8082 0x3740f781b907ba))) (q (q (w 0x12c26084990746 0x1f6c08b848908aa 0x444212847b098a 0x32408a80410b9a) (w 0x43c00e8099010e 0x12fc2d680768097 0x13141f4809d0e22 0x130408b84890192)) (q (w 0x454043809b061a 0x7402580c5021e 0x76066800d0082 0x1ca020c23b05e9) (w 0x1572025c07b053a 0x1ee021825b04ca 0x3400d87ed00e9 0x1fe400e85050222)))) (q (q (q (w 0x743fc4087803a 0x32c04e807a8133 0x2b4282801b01a2 0x7408880870132) (w 0x1f203dc01d08be 0x44400d80878366 0x141422f84e30086 0x20204cc01d00f6)) (q (w 0xbc04c81c3051e 0xc00685fb02c6 0x6c03a805d000a 0x117c27180430222) (w 0x1fe403d801d0a0a 0x74282402f803a 0x17400d87f880bb 0x544068401b803a))) (q (q (w 0x46412d804b00f7 0x2b4065809d0fda 0x3422f87f90036 0x6e088801d0a0a) (w 0x1c42025c01d0471 0x51425f848907d2 0x131416e84bd011e 0x141421984c1063e)) (q (w 0xbc00d831909da 0x12e00e804b0ff2 0x12c25e840d0c1d 0x1314056800505ba) (w 0xc6421984c1063e 0xbc28287f90036 0xca2025c00d003a 0xb8404784bf04fe))))) (q (q (q (q (w 0x12f4135831305ae 0x1314056800505ba 0x10cc26084ed063e 0xc6416284b1001a) (w 0xa74088804b0a0a 0x6c22f802f09c6 0x12c041801d0ff2 0x6c26c84e3053a)) (q (w 0xc01787f908be 0x1222001c01d0222 0x8e408140058272 0x3c40c2401b807e) (w 0x5aa017c3af055a 0x1354170404b845a 0x20612c8299053a 0xa8404e811f0011))) (q (q (w 0x34040825b017a 0x141422f80030222 0x20e00e87f9015e 0xdc29d81e508f5) (w 0x20c04980090226 0xaec15484bf0386 0xc136825d0962 0x12fa01bc2f904de)) (q (w 0x10fc25840838552 0xc24260408f84ba 0x12fc0e183e50133 0xc7c21984c5011e) (w 0x2bc01b830d0632 0x12c428287f9001a 0x5ac0e14037803a 0xc7c26282a9097e)))) (q (q (q (w 0x97425887f90576 0xb5c2b0408f803a 0xfa4006830d0386 0x2f61ad8122815b) (w 0x2b405583070096 0x7424484990ff2 0x2b611c802a8097 0xe2c19180c5813a)) (q (w 0x7422f87f90222 0x3241b080988193 0x2ac18380bd07da 0x23c02584c50962) (w 0x126401b8489045a 0x1fe4137800304da 0x24c1704099803a 0xb3412c80818102))) (q (q (w 0x26418681c302f2 0x444006804b098a 0xc136845f0ff2 0x1224116808f04de) (w 0x20c00e8499006e 0xde12e84b10576 0xc4a025c3a10981 0xc9c2624083801a)) (q (w 0x23e00e87f9063e 0x11ec0a081a50df5 0x2413f83930e8e 0xc0e182df097e) (w 0x23c244801d0a0a 0x131426082dd097a 0x20400e87f9063e 0x10cc22f81110106)))))) (q (q (q (q (q (w 0x1fe427183190a0a 0x65c2ec4081803a 0x7cc11581130482 0x2ec244802b01fe) (w 0x20405f80af0156 0x12c424c845f0222 0x136418f84c5006e 0x743fc84e3053a)) (q (w 0x12c428284330096 0xae00e87f90632 0x44402b81a50c2d 0x141422f803f0ff2) (w 0x2425881c108f6 0xc4405184990006 0xdc006801d0056 0x20405583108103))) (q (q (w 0x1fe400680370056 0xae00e84a5003a 0xfac24480af0375 0xe2401d403787de) (w 0xe7c17a403b85b6 0x4425e80370982 0xb0416382c509c6 0xac00e87f90a0a)) (q (w 0x7b438f85228057 0x6b402f82c2806f 0xe7c1d684c108f6 0xf9c015805d05ea) (w 0xc3202ec4bd098a 0x10f41b8408185be 0xf9c08d408387b6 0x17425884bd098a)))) (q (q (q (w 0x1242b5847a80bb 0x1f403a8197034a 0x4b204cc03f016e 0x1fe408880bb803e) (w 0x20205ec50508be 0x3c05e80090156 0x1fe418f8003001a 0xc7c1fc4081803a)) (q (w 0x206040801d0ff2 0x341f980af0315 0x16341fe40bd8006 0x2ac04d85430d5e) (w 0x3425883ab017a 0x12f4282845f0006 0x2f600e87f9063e 0xc3412d80930f4d))) (q (q (w 0x34055809b0a86 0x90c12e834c817f 0xfac006830d0622 0x32405b80ac8193) (w 0x4b425f83a5067e 0x1ac05f80090bf2 0x117c001800d017a 0x1fe418f84bd0a0a)) (q (w 0x17400e81110102 0x2ec00440bd8056 0x141422f87f90222 0x2ac05c80be8177) (w 0x26424440b9801a 0x6a064c111015e 0x9b413980750226 0xfc05680c90622))))) (q (q (q (q (w 0x2f405c80090176 0x117c001800d0102 0x1fe418f84bd0a0a 0x17400e81110056) (w 0x44400f851680bb 0x1b40d684c08103 0xbd403e80750742 0x1b62588111018e)) (q (w 0xc541dd835d0129 0xe8404740ad87ca 0x13040d680ac811f 0x12c43588489011e) (w 0x23e26283db00e2 0x23c23d83af0e1d 0xc7c26283e500da 0x1c4258800f0102))) (q (q (w 0x96c021829f0526 0x2ac003802b0006 0x1b6006805d0a86 0xb62040c31d0b19) (w 0xcb4197837505c6 0xe9c13f82a50722 0xd2c0c384bf051e 0x12c406a807f000e)) (q (w 0x741c8808280ff 0xebc3ab82ae8107 0x11ec2908052811f 0x20c152827d011e) (w 0xc4c258825d00fe 0x22c1158499098a 0xc7c06a80930122 0x10c05f80ff020e)))) (q (q (q (w 0x444040825b00da 0x1742a180ab0056 0x74282809b001a 0xf2a029c01d08be) (w 0x2bc1018405029e 0x126401685550912 0x44007833100a6 0x126411680e100ba)) (q (w 0x12c2036c01d094a 0xfb402e80110612 0x314170407f8912 0x44400680af061a) (w 0x1b400e805308be 0x20403f84c08103 0x74282802b02e2 0x6b423d407f80ba))) (q (q (w 0x7c03a40818e8e 0xac08880ff0226 0xc0298009007e 0x1b400e850508be) (w 0xf540b084be80db 0x12401a803308f6 0x1f403a8197034a 0x12640158111016e)) (q (w 0xfc02e80110962 0x141400180530012 0x7422f806d00fe 0x7c03d807c80db) (w 0xac088806d00f7 0xc0298009007e 0x1b600e845f0a0a 0x1140838113012d))))))) (q (q (q (q (q (q (w 0x1fe282845f0222 0x1c4007843d0cb1 0xac03f83310cba 0x131424c831d00ba) (w 0x14c004803f063e 0x1b4282845f0006 0xcc432c4071803a 0x141422f81110036)) (q (w 0x9241e684be8037 0x11ec00d800f07aa 0xd401980570226 0x17401580490312) (w 0xc6418e825b0932 0x14c004831f098a 0x1b4282845f0006 0x15e038822b003a))) (q (q (w 0x9fc1c88081072d 0x70c08284bf054a 0x141422f803f001e 0xa9203fc01d0962) (w 0x141422f803f020a 0x204079801a8103 0x1e4061807f0106 0x8ac02b81d500ea)) (q (w 0x96c262803f00e2 0x117c28284990012 0x1b418c831d063e 0x74088800d00a6) (w 0x1fe402e802b0006 0x26c023401b803a 0xc004836701c6 0x7422f87f90036)))) (q (q (q (w 0x5b412b82288057 0x6c22f802b01ca 0x29c0004047803a 0x59412f843903ba) (w 0x15ac10c802f02ee 0x12425e813307de 0xc3c01e83d508f6 0x117c01f80250222)) (q (w 0x51a000c3730a0a 0x143c21980a301d6 0x96c2ca807508f6 0x6dc0008285006a) (w 0x364258801f008e 0x1fe41068111001a 0x12240b68505007e 0x117c01580e5071a))) (q (q (w 0x18da000c01b003a 0x16bc00782870e26 0x340b68001013a 0xac00d82570ff2) (w 0x600e850508be 0x15ac07382630979 0x65c0aa84e304b6 0x1224088807d054a)) (q (w 0x124187847b016a 0x3c00f85af013a 0x1c001803d0312 0x117c015803f01ca) (w 0x7428287f90036 0x425f83970c62 0xf40c484b10092 0xfc07280070006))))) (q (q (q (q (w 0x117c00d85050056 0x10cc0434025803a 0x16bc04e801f004a 0x44401e8189001e) (w 0x39400387f90006 0x117c015803f0036 0x1f32007c01d0a0a 0x27416284b100aa)) (q (w 0x1d40cb8151048a 0xcc23d801f0aae 0x141401f815b02ce 0x1fe422f802b01ca) (w 0x96088801b003a 0x544162809d0489 0x7c03a80730512 0x4012800f006a))) (q (q (w 0x44401580e5007e 0x141422f87f90036 0x2a419b4001803a 0x40c36380af03fe) (w 0x3e00f81110036 0x44405780a900cd 0x13141f2845f0a0a 0x400e87f9063e)) (q (w 0xae0d982c8804b 0x36425880ed0e1d 0xac260809f097e 0x138c26280250392) (w 0x4440068319063e 0x7c07280070002 0x117c00d85050ff2 0x2142f84025803a)))) (q (q (q (w 0xf6c04f84bf0816 0xbc2c184c4805f 0x7c01584c10002 0x44422f85050ff2) (w 0x7fa015c01b003a 0xd8c015402f815e 0xb2015c00104b2 0x4442d780d30662)) (q (w 0xb628287f9003e 0x12f2010c2610041 0x9bc131807b0132 0xb404e825b0912) (w 0x8ac012802b005e 0x14140008007001e 0x6c3fc845f01ca 0xbd201ac01d0222))) (q (q (w 0x12c401a802301da 0xb404e825b0042 0x12240e483ed0056 0x3c1158025005e) (w 0x39400380010a0a 0x6c00e87f908be 0xf1c25e400f8222 0xbc24481810266)) (q (w 0x1fe4088800d04ea 0xea4000801d0a0a 0x85c38f80048043 0x8412d8299008a) (w 0x54412284c1013a 0x12fc03a81970366 0x5b4019855708f6 0x7c007815b02ce)))))) (q (q (q (q (q (w 0x1fe400d811101ca 0x400e850508be 0x5240a883388003 0x2ac04d80ff003e) (w 0x444000800901c6 0x117c3fc801b0006 0x22000c01d0a0a 0x401f804300a2)) (q (w 0x4443fc845f0a0a 0x302000c003003a 0x54c29e4003845a 0x8b4119400588f6) (w 0xe7c245400f8982 0x1bc17a401b891e 0x7e0f182f4803b 0x11ec010c1c30ec5))) (q (q (w 0x961f284c48047 0x8b426e80a307ed 0x13fc024854e8057 0xac23d402d89ba) (w 0xa0429d402f82fa 0x3409f800900c2 0x8fa019c2670162 0x1a7c01440358742)) (q (w 0xb601684948053 0xda01ec3bd08f5 0x13140fb8465023a 0x129424c87770932) (w 0xb14299825a806f 0xda01fc1bb001a 0xac07d40378002 0x122422a849909be)))) (q (q (q (w 0x1222015c2f507da 0x5c421983170bb6 0xac17a803707da 0xc40e585e08057) (w 0x186406d40318686 0xecc306812b0472 0xd84018860704b2 0x10e01b81d7063e)) (q (w 0xc402182bb0099 0x5c4018c0370056 0x10cc18b83be8087 0xdc01580310086) (w 0x12241f680348057 0x1262018c4b10982 0xac018800f801e 0x3e015800e8063))) (q (q (w 0x70c25f81d10e21 0x1264260848909ba 0x3e0158031001e 0xe26f80030931) (w 0xbd2015c46d05e9 0xe00780030b4a 0x1192007c20107e1 0x13740528755063e)) (q (w 0xbd400681cd0932 0x1222018c1170912 0xc5c0ea4035822e 0x152a021c00d0022) (w 0x4bc0c94045802e 0x12c25840478092 0x13607784968097 0x134c0b7802908cd))))) (q (q (q (q (w 0xf0c2d940298a56 0x17c16a40518832 0x14e00885770a3e 0x22402983830e71) (w 0x11ec0e280510ea6 0xd240de80290746 0x99c2dd8489067a 0xc420c81170022)) (q (w 0xdec0da4029801a 0x1c2dd80650562 0x16cc07c826905ca 0x3413380110c76) (w 0x158c0278324800f 0x442a485b305ca 0xe8c260404f801a 0x1d4a028c03108f6))) (q (q (w 0xccc232846f0026 0x106400384c502de 0xc402880350a96 0x152c01840078932) (w 0x1262003c0070386 0x28c02740138052 0x4c0d580e10212 0x5a009c499000e)) (q (w 0x340038013031e 0x177c199846e800f 0xebc0b7847b08ca 0x45c2588489098a) (w 0x126400380310832 0x340c78044800f 0x10a003c031000e 0x1264003806b0eda)))) (q (q (q (w 0xa6018804b0027 0x172c05285ed08c5 0x11608b83af090e 0x4c022806908f5) (w 0x1c018802906c2 0x12fc1ce84c08027 0x340098031031e 0x11600380590053)) (q (w 0x11401181ab0285 0xc400380130052 0x10401a40078002 0xaa009c00709fa) (w 0x4c0c78007022e 0x4e0038231001a 0x107c00c814f0769 0x42c02481910326))) (q (q (w 0x43200cc00d0356 0x8540c84023808e 0x1392014c10b0092 0x8a015c47b075a) (w 0x6ac2ef8465014a 0x8e08b84890b4a 0x11bc011802b05e9 0x6f400385a501ae)) (q (w 0x8e00981170912 0x12240de81ab0051 0xa60118013022e 0x8ac223812508a9) (w 0xa423d821102fe 0x45c24481bd0046 0x12fc00b803c8047 0x5e00381170b4a)))))))) (q (q (q (q (q (q (w 0x6600984df0031 0x42c22a8049007d 0x12c40518101088e 0x11ec340817f0212) (w 0x137c00b835b0032 0x1c08b84890046 0x1264000800d0026 0x4e0358042800f)) (q (w 0xc3200bc00d0569 0x343154019801a 0x8e09a847a801b 0x11ea014c16908f5) (w 0x1c6423d402b8282 0xd638b847a8063 0x11ea01ec41308f5 0xb4c23d403f8a72))) (q (q (w 0x11e0f5847a808b 0x12025c12708f5 0x3c23d400582f6 0xce019847a801f) (w 0x6e00d83c90915 0x7201bc007006d 0x1c252401d800e 0x12640de85d3009f)) (q (w 0xeb40be84a680a3 0x14602881c280a7 0x15617a83af0961 0x119202bc31f0021) (w 0x12640038057002a 0x8ec0018015806e 0x130425f8711073a 0x40278051000e)))) (q (q (q (w 0x176003858a80af 0x10602881e30081 0x15c00380390929 0x1c02c80028073) (w 0xdc02080570072 0x5402040398002 0x5601c8051100e 0x5400d40398912)) (q (w 0x540078036802b 0x201424c40158386 0x540038045032e 0x3c01c40158072) (w 0x10a00dc037001f 0xca013c02704aa 0x6c00a80390386 0x2200ac0350002))) (q (q (w 0x2cc0e18015019e 0x2601c801b006e 0xfac00e401580b6 0x2200dc007094e) (w 0x5400d801d82fa 0x2e024800a802b 0x1c24a849f033a 0x540e140338012)) (q (w 0x54003802c802b 0xe8c0198012805b 0x5401b8009093e 0x4c00e802c8027) (w 0x4c1a185e48027 0x401b8039002a 0x12643bf80088027 0x14ac1094015809e))))) (q (q (q (q (w 0x13c24c80150f5a 0x9a009c0130012 0x400940158092 0x1c1e484a68027) (w 0x1c24c8053003a 0x2c00b401d8012 0xb1c3a7864d032e 0x12541d481fb089e)) (q (w 0x260048007093a 0xdc00980590039 0x6200ec1c30017 0x100401d82db03be) (w 0xdbc00440198712 0x62004c0370026 0x2200cc36d0c7e 0x1a9c00b4009803a))) (q (q (w 0x42c2858049032e 0x6402780e1057e 0xdc01c801d0012 0x4c02c800b0026) (w 0x6a004c001006e 0xa005c039011a 0x2c009c009000e 0x134017844c802f)) (q (w 0x2401c800b002e 0xc027400b8386 0x2c3d08003800e 0x12d4001400b8012) (w 0x172001c0090016 0x4001400b8012 0x13c3e980128007 0x4c00540178012)))) (q (q (q (w 0xdc02e800e8017 0x1400940198012 0x24003800f0032 0x10dc0014005806e) (w 0x2a001c0030286 0x2400280030042 0xe0008017006e 0x4a400140058052)) (q (w 0x260068002800f 0xa005c51b0005 0x12c001400d826e 0xe0508002801f) (w 0x4e10080230019 0x5e00485a5003d 0x5c0188347001d 0xf5c00f8007000a))) (q (q (w 0x3e00b8013000e 0x10aa009c3490b76 0x240094017896a 0x4e0038009002e) (w 0x4c00284370f71 0xfc0094017801e 0x89a009c017001e 0x5e01581fd0f8a)) (q (w 0x4c00b800300ed 0xd2401e4003801e 0xe001800f000a 0x3c0018349008d) (w 0x2403140038012 0xe0018006800b 0x11b4001800901d1 0xfb41c38002801f)))))) (q (q (q (w 0x122400780050012 0x80409e800c800b 0x1d8c0ca400f800a 0x4e001800f0012) (w 0x4c01280fd0005 0xf8402a8002802f 0x1ad2009c0170026 0x5d200bc0030d46)) (q (w 0x5c0ab81a10016 0x45c001802706a6 0x2400a83490166 0x4c02c80050026) (w 0x7b41e7800c8017 0xc07a84c909ee 0xbd4005800507d6 0x8041b784068017))) (q (q (w 0x1d0a002c0050016 0xc002800f0012 0x252005c199000b 0x441ed835d062a) (w 0xd243a184d106a6 0x106400280130012 0x4001800b0752 0xe)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h48 h79 h84 h95 h107 h109 h112 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u84 Z1429 84),(R (R Z3120 u123 123) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z417 1),Z1881,Z4030,(R u1 Z417 1)⟩,⟨Z720,(R u107 Z2205 107),Z720,Z720⟩,⟨(R (R Z1151 u31 31) u151 151),Z2743,(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z185,(R Z1494 u95 95),(R u63 (R u62 Z3265 62) 63),Z185⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1949 98),Z4063,(R (R Z510 u66 66) u90 90)⟩,⟨Z815,Z2265,Z815,Z815⟩,⟨Z1202,(R u63 Z2814 63),Z1202,Z1202⟩⟩,⟨⟨Z282,(R (R Z1628 u31 31) u160 160),Z3756,Z282⟩,⟨Z601,Z2041,(R (R Z4137 u48 48) u112 112),Z601⟩,⟨Z961,(R (R (R Z2512 u17 17) u33 33) u50 50),Z961,Z961⟩,⟨Z1274,(R (R Z2935 u61 61) u185 185),Z1274,Z1274⟩⟩,⟨⟨Z342,(R u107 Z1777 107),Z3925,Z342⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R Z2115 u97 97) u109 109),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1038,Z2678,Z1038,Z1038⟩,⟨Z1375,(R (R (R Z3016 u90 90) u114 114) u126 126),Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1439,(R u127 Z3163 127),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z441 65),(R (R Z1899 u97 97) u109 109),(R (R Z4041 u48 48) u112 112),(R u65 Z441 65)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u107 Z2214 107),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1156,(R Z2748 u119 119),Z1156,Z1156⟩⟩,⟨⟨(R u65 Z221 65),(R Z1499 u95 95),(R u63 Z3271 63),(R u65 Z221 65)⟩,⟨(R u15 Z529 15),(R (R Z1979 u47 47) u167 167),Z4074,(R u15 Z529 15)⟩,⟨(R (R Z826 u79 79) u112 112),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨Z1216,(R u63 Z2821 63),Z1216,Z1216⟩⟩,⟨⟨Z300,Z1644,Z3866,Z300⟩,⟨Z612,Z2053,Z4154,Z612⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2947,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R Z350 u79 79),(R u107 Z1790 107),Z3945,(R Z350 u79 79)⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z2151 98),(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨Z1064,(R u84 Z2682 84),Z1064,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3025 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R u62 (R Z3199 u61 61) 62) u190 190),(R u65 Z125 65)⟩,⟨(R u65 Z449 65),(R u98 Z1932 98),Z4047,(R u65 Z449 65)⟩,⟨Z777,(R (R u107 Z2221 107) u123 123),Z777,Z777⟩,⟨(R (R Z1179 u95 95) u119 119),Z2753,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R u62 Z1510 62),Z3321,(R u65 Z231 65)⟩,⟨(R u107 Z554 107),(R Z2005 u119 119),(R (R Z4105 u48 48) u112 112),(R u107 Z554 107)⟩,⟨Z934,Z2329,Z934,Z934⟩,⟨(R u84 Z1226 84),Z2898,(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1656 u95 95) u128 128),Z3903,(R u15 Z314 15)⟩,⟨Z616,(R Z2061 u112 112),Z4160,Z616⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z2619 u179 179),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1341,(R Z2960 u123 123),Z1341,Z1341⟩⟩,⟨⟨Z388,(R u98 Z1827 98),Z3955,Z388⟩,⟨Z703,(R u98 Z2160 98),Z703,Z703⟩,⟨(R (R Z1071 u81 81) u86 86),(R u84 Z2692 84),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1400,Z3075,Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1480,(R u63 Z3241 63),(R u65 Z129 65)⟩,⟨Z459,(R u98 Z1942 98),(R (R Z4056 u48 48) u112 112),Z459⟩,⟨(R u15 Z782 15),(R u107 Z2253 107),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨Z1184,(R (R (R Z2804 u86 86) u114 114) u126 126),Z1184,Z1184⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1548 u86 86) u90 90) u126 126),Z3521,(R u65 Z238 65)⟩,⟨Z594,(R Z2010 u119 119),Z4111,Z594⟩,⟨(R u84 Z950 84),(R (R (R Z2379 u109 109) u112 112) u126 126),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1236,(R (R Z2910 u119 119) u128 128),Z1236,Z1236⟩⟩,⟨⟨Z330,(R u98 Z1739 98),Z3913,Z330⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R Z2088 u33 33) u43 43),(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z2645 u119 119) u123 123),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R (R Z1364 u31 31) u155 155),Z2965,(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨Z403,(R u98 Z1839 98),Z4019,Z403⟩,⟨Z714,(R u107 Z2198 107),Z714,Z714⟩,⟨(R u18 Z1081 18),(R (R Z2726 u61 61) u181 181),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u84 Z1425 84),Z3112,(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1430,(R Z3121 u123 123),(R u65 Z24 65)⟩,⟨(R u65 Z434 65),Z1882,Z4034,(R u65 Z434 65)⟩,⟨Z721,(R u107 Z2207 107),Z721,Z721⟩,⟨(R (R Z1153 u31 31) u151 151),Z2745,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1495 u95 95),(R u63 (R u62 Z3266 62) 63),(R u84 Z186 84)⟩,⟨Z512,(R u98 Z1950 98),Z4067,Z512⟩,⟨Z817,Z2269,Z817,Z817⟩,⟨(R u84 Z1213 84),(R u63 Z2815 63),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨Z288,(R (R Z1629 u31 31) u160 160),Z3773,Z288⟩,⟨Z606,Z2043,(R (R Z4138 u48 48) u112 112),Z606⟩,⟨Z962,Z2525,Z962,Z962⟩,⟨Z1277,(R (R Z2938 u61 61) u185 185),Z1277,Z1277⟩⟩,⟨⟨Z345,(R u107 Z1780 107),Z3928,Z345⟩,⟨Z650,(R u34 Z2122 34),Z650,Z650⟩,⟨(R Z1044 u17 17),Z2679,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1381,(R (R (R Z3017 u90 90) u114 114) u126 126),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u84 Z1440 84),(R u127 Z3165 127),(R u1 Z102 1)⟩,⟨(R u65 Z443 65),(R (R Z1900 u97 97) u109 109),Z4044,(R u65 Z443 65)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R u107 Z2217 107) u123 123),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1158,(R Z2749 u119 119),Z1158,Z1158⟩⟩,⟨⟨(R u65 Z225 65),Z1500,(R u63 Z3273 63),(R u65 Z225 65)⟩,⟨(R u107 Z542 107),(R (R Z1982 u47 47) u167 167),Z4075,(R u107 Z542 107)⟩,⟨(R (R Z828 u79 79) u112 112),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),(R (R Z828 u79 79) u112 112),(R (R Z828 u79 79) u112 112)⟩,⟨Z1217,(R u63 Z2823 63),Z1217,Z1217⟩⟩,⟨⟨(R u15 Z308 15),(R Z1653 u95 95),Z3895,(R u15 Z308 15)⟩,⟨Z613,Z2056,Z4155,Z613⟩,⟨(R u84 (R u82 Z998 82) 84),Z2594,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2948,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R Z351 u79 79),(R u107 Z1792 107),Z3946,(R Z351 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z2152 98),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨Z1065,(R u84 Z2683 84),Z1065,Z1065⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3029 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R u62 (R Z3200 u61 61) 62) u190 190),(R u65 Z126 65)⟩,⟨(R u65 Z450 65),(R u98 Z1936 98),Z4048,(R u65 Z450 65)⟩,⟨(R u15 Z778 15),(R (R u107 Z2222 107) u123 123),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u62 Z2755 62),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R u62 Z1515 62),Z3325,(R u65 Z232 65)⟩,⟨(R u107 Z558 107),(R Z2007 u119 119),Z4108,(R u107 Z558 107)⟩,⟨Z935,(R u62 (R u45 Z2339 45) 62),Z935,Z935⟩,⟨(R u84 Z1227 84),(R (R Z2906 u119 119) u128 128),(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1657 u95 95) u128 128),Z3906,(R u15 Z317 15)⟩,⟨Z617,(R Z2062 u112 112),Z4163,Z617⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2641 u119 119) u123 123),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1349,(R Z2961 u123 123),Z1349,Z1349⟩⟩,⟨⟨Z400,(R u98 Z1829 98),Z3956,Z400⟩,⟨Z707,(R u98 Z2161 98),Z707,Z707⟩,⟨(R (R Z1072 u81 81) u86 86),Z2700,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1401,(R Z3092 u188 188),Z1401,Z1401⟩⟩⟩,⟨⟨⟨Z172,Z1482,(R (R u63 (R (R (R Z3247 u31 31) u47 47) u61 61) 63) u191 191),Z172⟩,⟨Z486,(R u98 Z1943 98),Z4059,Z486⟩,⟨(R u15 Z783 15),(R u107 Z2257 107),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1190,(R (R (R Z2805 u86 86) u114 114) u126 126),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1551 u86 86) u90 90) u126 126),Z3525,(R u65 Z239 65)⟩,⟨Z595,Z2011,Z4112,Z595⟩,⟨(R u84 Z951 84),(R u127 (R u107 Z2425 107) 127),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1247,(R Z2911 u128 128),Z1247,Z1247⟩⟩,⟨⟨Z332,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3914,Z332⟩,⟨(R u45 Z628 45),(R u107 Z2093 107),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1023,(R (R Z2646 u119 119) u123 123),Z1023,Z1023⟩,⟨(R (R Z1366 u31 31) u155 155),(R u62 Z2966 62),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨Z404,Z1850,(R (R Z4025 u48 48) u112 112),Z404⟩,⟨Z716,(R u107 Z2200 107),Z716,Z716⟩,⟨Z1129,Z2732,Z1129,Z1129⟩,⟨Z1426,Z3113,Z1426,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u84 Z1437 84),(R (R Z3122 u123 123) u128 128),(R u65 Z25 65)⟩,⟨(R u65 Z437 65),Z1888,Z4035,(R u65 Z437 65)⟩,⟨Z722,(R u107 Z2209 107),Z722,Z722⟩,⟨(R (R Z1154 u31 31) u151 151),Z2746,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z194,(R Z1496 u95 95),(R u63 (R u62 Z3268 62) 63),Z194⟩,⟨(R u15 Z518 15),Z1955,(R (R Z4070 u48 48) u112 112),(R u15 Z518 15)⟩,⟨Z820,(R Z2275 u112 112),Z820,Z820⟩,⟨(R u84 Z1214 84),(R u63 Z2817 63),(R u84 Z1214 84),(R u84 Z1214 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1630 u31 31) u160 160),Z3774,(R (R Z296 u66 66) u86 86)⟩,⟨Z607,Z2044,(R (R Z4139 u48 48) u112 112),Z607⟩,⟨Z963,(R (R (R Z2537 u81 81) u97 97) u114 114),Z963,Z963⟩,⟨Z1280,Z2944,Z1280,Z1280⟩⟩,⟨⟨(R Z347 u79 79),(R u107 Z1781 107),(R (R Z3931 u48 48) u112 112),(R Z347 u79 79)⟩,⟨Z652,(R u98 Z2145 98),Z652,Z652⟩,⟨(R Z1048 u17 17),(R u84 Z2680 84),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3019 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1447,(R (R Z3175 u109 109) u126 126),(R u65 Z115 65)⟩,⟨(R u65 Z446 65),(R (R Z1903 u97 97) u109 109),Z4045,(R u65 Z446 65)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R u107 Z2219 107) u123 123),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨Z1167,(R Z2750 u119 119),Z1167,Z1167⟩⟩,⟨⟨(R u65 Z226 65),(R u62 Z1504 62),Z3317,(R u65 Z226 65)⟩,⟨(R u107 Z547 107),(R (R Z1983 u47 47) u167 167),Z4076,(R u107 Z547 107)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨Z1218,(R u63 Z2824 63),Z1218,Z1218⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1654 u95 95) u128 128),Z3900,(R u15 Z309 15)⟩,⟨Z614,(R Z2058 u112 112),Z4156,Z614⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z2615 u179 179),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u18 Z1299 18),Z2956,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R Z352 u79 79),(R Z1795 u97 97),Z3949,(R Z352 u79 79)⟩,⟨Z698,(R u98 Z2154 98),Z698,Z698⟩,⟨Z1069,Z2690,Z1069,Z1069⟩,⟨Z1394,(R u63 Z3031 63),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R u62 (R Z3201 u61 61) 62) u190 190),(R u65 Z127 65)⟩,⟨(R u65 Z452 65),(R u98 Z1937 98),Z4050,(R u65 Z452 65)⟩,⟨(R u15 Z779 15),Z2223,(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2782,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u62 Z1516 62),Z3488,(R u65 Z233 65)⟩,⟨(R Z559 u79 79),(R Z2008 u119 119),Z4109,(R Z559 u79 79)⟩,⟨(R u84 Z948 84),(R (R (R Z2376 u109 109) u112 112) u126 126),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1228,(R (R Z2907 u119 119) u128 128),Z1228,Z1228⟩⟩,⟨⟨(R u15 Z320 15),(R u98 Z1735 98),(R (R Z3909 u48 48) u112 112),(R u15 Z320 15)⟩,⟨Z618,(R Z2063 u112 112),Z4165,Z618⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z2642 u119 119) u123 123),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1350,(R Z2962 u123 123),Z1350,Z1350⟩⟩,⟨⟨Z401,(R u98 Z1836 98),Z3958,Z401⟩,⟨Z709,(R u98 Z2163 98),Z709,Z709⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2721 u61 61) u181 181),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1404,(R Z3093 u188 188),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z1491,(R u127 Z3255 127),(R u84 Z175 84)⟩,⟨Z498,(R u98 Z1944 98),Z4060,Z498⟩,⟨(R u15 Z785 15),(R u107 Z2258 107),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨Z1191,(R u63 Z2808 63),Z1191,Z1191⟩⟩,⟨⟨Z244,(R (R (R Z1552 u86 86) u90 90) u126 126),Z3613,Z244⟩,⟨Z599,Z2021,(R (R Z4135 u48 48) u112 112),Z599⟩,⟨(R u84 Z952 84),Z2488,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1248,Z2912,Z1248,Z1248⟩⟩,⟨⟨Z333,Z1746,Z3916,Z333⟩,⟨(R u15 Z630 15),(R u107 Z2094 107),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1025,Z2647,Z1025,Z1025⟩,⟨(R (R Z1367 u31 31) u155 155),(R u62 Z2978 62),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨Z405,Z1852,Z4028,Z405⟩,⟨Z718,(R u107 Z2201 107),Z718,Z718⟩,⟨Z1132,Z2733,Z1132,Z1132⟩,⟨Z1427,(R (R Z3118 u123 123) u128 128),Z1427,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u84 Z1438 84),(R u127 Z3161 127),(R u65 Z28 65)⟩,⟨(R u65 Z440 65),Z1894,Z4038,(R u65 Z440 65)⟩,⟨Z723,(R u107 Z2211 107),Z723,Z723⟩,⟨(R (R Z1155 u31 31) u151 151),(R Z2747 u119 119),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1497 u95 95),(R u63 Z3269 63),(R u1 Z211 1)⟩,⟨(R u15 Z524 15),Z1958,Z4073,(R u15 Z524 15)⟩,⟨(R (R Z825 u79 79) u112 112),(R u45 Z2283 45),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R u84 Z1215 84),(R u63 Z2820 63),(R u84 Z1215 84),(R u84 Z1215 84)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1631 u31 31) u160 160),Z3854,(R (R Z298 u66 66) u86 86)⟩,⟨Z611,Z2047,Z4153,Z611⟩,⟨(R Z969 u81 81),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2946,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R Z348 u79 79),(R u107 Z1789 107),Z3936,(R Z348 u79 79)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z2148 98),(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨Z1063,Z2681,Z1063,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3023 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R u62 (R Z3198 u61 61) 62) u190 190),(R u65 Z118 65)⟩,⟨(R u65 Z447 65),(R (R Z1904 u97 97) u109 109),Z4046,(R u65 Z447 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R u107 Z2220 107) u123 123),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2752 u119 119),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),(R u62 Z1507 62),Z3318,(R u65 Z227 65)⟩,⟨(R u107 Z548 107),(R (R Z1984 u47 47) u167 167),Z4077,(R u107 Z548 107)⟩,⟨Z917,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z917,Z917⟩,⟨(R u84 Z1225 84),(R u63 Z2826 63),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨Z310,(R (R Z1655 u95 95) u128 128),Z3902,Z310⟩,⟨Z615,(R Z2059 u112 112),Z4158,Z615⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z2616 u179 179),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R Z1311 u154 154),(R Z2959 u123 123),(R Z1311 u154 154),(R Z1311 u154 154)⟩⟩,⟨⟨Z384,(R u98 Z1826 98),(R (R Z3952 u48 48) u112 112),Z384⟩,⟨Z701,(R u98 Z2157 98),Z701,Z701⟩,⟨(R (R Z1070 u81 81) u86 86),(R u84 Z2691 84),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1398,(R u63 Z3036 63),Z1398,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1478,(R u63 Z3233 63),(R u65 Z128 65)⟩,⟨Z455,(R u98 Z1938 98),Z4053,Z455⟩,⟨(R u15 Z780 15),(R u107 Z2252 107),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1182,(R (R (R Z2801 u86 86) u114 114) u126 126),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z237 65),Z1529,Z3495,(R u65 Z237 65)⟩,⟨Z593,(R Z2009 u119 119),Z4110,Z593⟩,⟨(R u84 Z949 84),(R (R (R Z2378 u109 109) u112 112) u126 126),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1235,(R (R Z2909 u119 119) u128 128),Z1235,Z1235⟩⟩,⟨⟨Z329,(R u98 Z1736 98),Z3912,Z329⟩,⟨(R u15 Z621 15),Z2064,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z2644 u123 123),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1351,(R Z2964 u123 123),Z1351,Z1351⟩⟩,⟨⟨Z402,(R u98 Z1837 98),Z3959,Z402⟩,⟨Z713,(R u107 Z2197 107),Z713,Z713⟩,⟨(R u18 Z1077 18),(R (R Z2724 u61 61) u181 181),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1413,Z3111,Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z1493,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u84 Z184 84)⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1948 98),Z4061,(R (R Z509 u66 66) u90 90)⟩,⟨Z814,(R u107 Z2259 107),Z814,Z814⟩,⟨Z1192,(R u63 Z2811 63),Z1192,Z1192⟩⟩,⟨⟨Z275,Z1606,Z3704,Z275⟩,⟨Z600,Z2040,(R (R Z4136 u48 48) u112 112),Z600⟩,⟨Z960,Z2499,Z960,Z960⟩,⟨Z1273,(R (R Z2934 u61 61) u185 185),Z1273,Z1273⟩⟩,⟨⟨Z336,Z1765,Z3918,Z336⟩,⟨(R u15 Z632 15),(R u107 Z2106 107),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1037,Z2652,Z1037,Z1037⟩,⟨Z1370,Z2994,Z1370,Z1370⟩⟩,⟨⟨Z406,(R u45 Z1866 45),Z4029,Z406⟩,⟨Z719,(R u107 Z2203 107),Z719,Z719⟩,⟨(R (R Z1150 u31 31) u151 151),Z2735,(R (R Z1150 u31 31) u151 151),(R (R Z1150 u31 31) u151 151)⟩,⟨(R u84 Z1428 84),(R (R Z3119 u123 123) u128 128),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
