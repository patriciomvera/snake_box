import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2577352 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 92487031319405306755432466) (lf 136904835670185) (lf 113262180548666)) (node (lf 5570453523) (lf 136901614297257) (lf 1135041812513849524) (lf 15435874405)) (node (lf 10537312397) (lf 12953551032) (lf 3326245) (lf 10537312397)) (node (lf 58827026571307) (lf 14295916693) (lf 10469720092) (lf 58827026571307))) (node (node (lf 10134560903) (lf 4094107701) (lf 139104396091627) (lf 128655746220096)) (node (lf 1237015) (lf 549472143847866394) (lf 4722911483303528431672) (lf 138554572243056)) (node (lf 35736342732825) (lf 14228717762) (lf 3187075) (lf 35736342732825)) (node (lf 4094009387) (lf 118211594469526) (lf 13825064995) (lf 4094009387))) (node (node (lf 1812062219) (lf 30239992635415) (lf 1974505) (lf 16107044931)) (node (lf 963853893275631750) (lf 35738222026781) (lf 8255266875) (lf 963853893275631750)) (node (lf 98967590600866) (lf 1663051) (lf 131951059927056) (lf 98967590600866)) (node (lf 97318524510375) (lf 1859683) (lf 16912769148) (lf 97318524510375))) (node (node (lf 3154239495) (lf 66524279136309) (lf 134156727763122) (lf 138552290541646)) (node (lf 6107127827) (lf 106115557138589) (lf 8658067577) (lf 6107127827)) (node (lf 6715398561535624495238) (lf 1646737) (lf 10201374744) (lf 6715398561535624495238)) (node (lf 132504104607919) (lf 15638257891) (lf 105565330604086) (lf 132504104607919)))) (node (node (node (lf 1597575) (lf 102816485367955) (lf 549498535348551722) (lf 126456320278586)) (node (lf 10403111059) (lf 136901614280857) (lf 8121147479) (lf 16912449637)) (node (lf 423355958903881742) (lf 581699) (lf 3277107) (lf 423355958903881742)) (node (lf 90068884532266470469812234) (lf 1761367) (lf 133051376877596) (lf 90068884532266470469812234))) (node (node (lf 11208351879) (lf 16443154611) (lf 1974507) (lf 138551351017536)) (node (lf 3691175955) (lf 103916399648923) (lf 136905574121656) (lf 3691175955)) (node (lf 417827) (lf 118211393167559) (lf 10939924496) (lf 417827)) (node (lf 15906218155) (lf 549490837693218842) (lf 737315) (lf 15906218155))) (node (node (lf 11476770955) (lf 531455546046595094) (lf 65428794531891) (lf 16643981379)) (node (lf 48932092846089) (lf 68723839311925) (lf 4722929499901061333052) (lf 48932092846089)) (node (lf 56628540153895) (lf 113263322349706) (lf 85772107743256) (lf 56628540153895)) (node (lf 1450033) (lf 133606435250403) (lf 11677491246) (lf 1450033))) (node (node (lf 927820697673220230) (lf 66524279136297) (lf 68727597867123) (lf 128657222615126)) (node (lf 50031738707979) (lf 139101174472861) (lf 8658034753) (lf 50031738707979)) (node (lf 3825606697) (lf 1728595) (lf 133051108442136) (lf 3825606697)) (node (lf 106114751733905) (lf 15638257831) (lf 117659958689846) (lf 106114751733905)))) (node (node (node (lf 1335443) (lf 133602945163411) (lf 130307900334251) (lf 136351925076026)) (node (lf 14161240211) (lf 136901614182553) (lf 7986896951) (lf 136354877866086)) (node (lf 51678791516174) (lf 1630403) (lf 3342661) (lf 51678791516174)) (node (lf 129204227498123) (lf 4353854988144777674774) (lf 12214255651) (lf 129204227498123))) (node (node (lf 7305658333200028598407) (lf 12685058197) (lf 1925351) (lf 14362894422)) (node (lf 100615582834835) (lf 103366643826858) (lf 8389615731) (lf 100615582834835)) (node (lf 1466531) (lf 118211393151111) (lf 105562780467216) (lf 1466531)) (node (lf 12684992653) (lf 2072733) (lf 15704342563) (lf 12684992653))) (node (node (lf 13624369291) (lf 101717107859607) (lf 4501537042520552914994) (lf 117661569302606)) (node (lf 84122707067016) (lf 106115557187757) (lf 16980549821) (lf 84122707067016)) (node (lf 56628540137479) (lf 51682348679182) (lf 100065759117336) (lf 56628540137479)) (node (lf 62125695688721) (lf 827491) (lf 11677679662) (lf 62125695688721))) (node (node (lf 1187857) (lf 66524816023577) (lf 136905641320661) (lf 138552827412566)) (node (lf 102265051635858) (lf 35738222010417) (lf 3285391) (lf 102265051635858)) (node (lf 12416589993) (lf 133605092925651) (lf 10940022812) (lf 12416589993)) (node (lf 8855234388183685070992) (lf 1908841) (lf 128655075131446) (lf 8855234388183685070992)))) (node (node (node (lf 2617368583) (lf 8929043885775664726162) (lf 68727060930667) (lf 113262583201856)) (node (lf 99516339658901) (lf 1531963) (lf 113038991888536552793096246) (lf 136355146301546)) (node (lf 2214797329) (lf 11953940565911115726914) (lf 3342691) (lf 2214797329)) (node (lf 8633859947400709554314) (lf 118211594469526) (lf 12886237248) (lf 8633859947400709554314))) (node (node (lf 110512261243017) (lf 31339772796967) (lf 1892527) (lf 15435874371)) (node (lf 118209782161559) (lf 102816283967642) (lf 8255332459) (lf 118209782161559)) (node (lf 1417379) (lf 1646791) (lf 117657408552976) (lf 1417379)) (node (lf 26391433527334) (lf 778331) (lf 16241279011) (lf 26391433527334))) (node (node (lf 25839664226311) (lf 101167352037526) (lf 134706483585203) (lf 128656685744206)) (node (lf 1269787) (lf 139100906021045) (lf 1056887) (lf 1269787)) (node (lf 127005875314855) (lf 13893181585) (lf 13087473688) (lf 127005875314855)) (node (lf 106114751783085) (lf 531481937547378758) (lf 133052584837166) (lf 106114751783085))) (node (node (lf 792713258540826760) (lf 106115288719529) (lf 139104933028053) (lf 16107044954)) (node (lf 10537361557) (lf 576496490189815840) (lf 3277079) (lf 10537361557)) (node (lf 15637881001) (lf 963886882651390098) (lf 105563585773596) (lf 15637881001)) (node (lf 32439284424723) (lf 136904835915977) (lf 138550679928886) (lf 32439284424723))))) (node (node (node (node (lf 1138823) (lf 102816619602099) (lf 1080992019110232232) (lf 117660227125306)) (node (lf 10134659219) (lf 136901614297241) (lf 1135043461982617780) (lf 16107044965)) (node (lf 12684861589) (lf 12953551024) (lf 3162407) (lf 12684861589)) (node (lf 32438747488267) (lf 2007253) (lf 126454307012636) (lf 32438747488267))) (node (node (lf 11208302727) (lf 12416622771) (lf 139104127639725) (lf 131954281152576)) (node (lf 3691192343) (lf 549472143847800858) (lf 4722911483302723125304) (lf 136355683172466)) (node (lf 35736342732817) (lf 1630279) (lf 3219847) (lf 35736342732817)) (node (lf 11879686315) (lf 66526426882073) (lf 13825761358) (lf 11879686315))) (node (node (lf 5033287691) (lf 65424633258023) (lf 1974449) (lf 16107724912)) (node (lf 963870385950048390) (lf 68723839311931) (lf 8255135803) (lf 963870385950048390)) (node (lf 1368103) (lf 50033081294923) (lf 133050571571216) (lf 1368103)) (node (lf 11879702699) (lf 63229100089443) (lf 100067235512366) (lf 11879702699))) (node (node (lf 43433863536647) (lf 35737953558553) (lf 1099011914909499570) (lf 14362034262)) (node (lf 6107127819) (lf 139101174472885) (lf 8658067569) (lf 6107127819)) (node (lf 8486285992611741450374) (lf 16174882961) (lf 126454038577176) (lf 8486285992611741450374)) (node (lf 106114751766673) (lf 128108608643271) (lf 12214362166) (lf 106114751766673)))) (node (node (node (lf 1204363) (lf 133603213615283) (lf 549498535348355114) (lf 128655343566906)) (node (lf 12013723795) (lf 106115288604825) (lf 8121147447) (lf 128658296356966)) (node (lf 51679194202134) (lf 614467) (lf 3309875) (lf 51679194202134)) (node (lf 102816082665643) (lf 47834326425623) (lf 136349911810076) (lf 102816082665643))) (node (node (lf 11208417415) (lf 12685090997) (lf 1974503) (lf 13825065027)) (node (lf 3691175943) (lf 103916399583387) (lf 16712106168) (lf 3691175943)) (node (lf 811043) (lf 127008023060679) (lf 95667175669776) (lf 811043)) (node (lf 12685025453) (lf 4501428942383386017818) (lf 1335386) (lf 12685025453))) (node (node (lf 10403045515) (lf 531454995955236886) (lf 67627817787443) (lf 16644595832)) (node (lf 101715094462613) (lf 68723839311917) (lf 576529479968391228) (lf 101715094462613)) (node (lf 30239724199943) (lf 1695823) (lf 10200834072) (lf 30239724199943)) (node (lf 35737416622125) (lf 1053968771877191842) (lf 13087653934) (lf 35737416622125))) (node (node (lf 927837190414786698) (lf 66524279136281) (lf 68727597867093) (lf 131955757547606)) (node (lf 102814874558611) (lf 9298010295745849426076) (lf 8657969217) (lf 102814874558611)) (node (lf 11879653543) (lf 63228026200147) (lf 136349643374616) (lf 11879653543)) (node (lf 132504104607913) (lf 15504007367) (lf 12214550582) (lf 132504104607913)))) (node (node (node (lf 1597587) (lf 133603213598867) (lf 15772442795) (lf 138550948364346)) (node (lf 14161436819) (lf 7084382990303170461848) (lf 7986798679) (lf 138553901154406)) (node (lf 2214830105) (lf 1663171) (lf 3318163) (lf 2214830105)) (node (lf 102816082649227) (lf 4353854987594686316566) (lf 12215148598) (lf 102816082649227))) (node (node (lf 84122371432583) (lf 16443220149) (lf 1925327) (lf 737347)) (node (lf 118207768879251) (lf 103366643826842) (lf 8389615723) (lf 118207768879251)) (node (lf 1859747) (lf 127008023044231) (lf 9664225296) (lf 1859747)) (node (lf 15906218125) (lf 16913170588) (lf 15704809578) (lf 15906218125))) (node (node (lf 7453250302387237781643) (lf 100617327796375) (lf 4501537041969656250418) (lf 13825163342)) (node (lf 101165338640532) (lf 106115557187741) (lf 16980484285) (lf 101165338640532)) (node (lf 88859811120682653817520134) (lf 423381800648753166) (lf 102264782405656) (lf 88859811120682653817520134)) (node (lf 62126769446957) (lf 893029) (lf 126455514972206) (lf 62126769446957))) (node (node (lf 216190375440793608) (lf 106115288719541) (lf 136905641320629) (lf 827482)) (node (lf 102265051635850) (lf 576496490458316848) (lf 3293443) (lf 102265051635850)) (node (lf 11879653513) (lf 118211795902611) (lf 95667980976156) (lf 11879653513)) (node (lf 1466419) (lf 66528037642343) (lf 131953610063926) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 8929061900174174208146) (lf 62129722712109) (lf 117660629778496)) (node (lf 117108525703317) (lf 33539064422427) (lf 2039929) (lf 138554169589866)) (node (lf 4362346521) (lf 1646787) (lf 3285391) (lf 4362346521)) (node (lf 8633913990596238000266) (lf 14430126230) (lf 1597475) (lf 8633913990596238000266))) (node (node (lf 900812294115631238) (lf 31339772796951) (lf 1695919) (lf 15436636262)) (node (lf 118209782145171) (lf 1548349) (lf 8255332443) (lf 118209782145171)) (node (lf 1417385) (lf 15638012103) (lf 9664413712) (lf 1417385)) (node (lf 26391433527310) (lf 6376054863) (lf 16241680498) (lf 26391433527310))) (node (node (lf 3154255887) (lf 100617260679318) (lf 133605898215603) (lf 131955220676686)) (node (lf 3959660571) (lf 103916399599773) (lf 1007735) (lf 3959660571)) (node (lf 100617059360903) (lf 1974479) (lf 113259898847256) (lf 100617059360903)) (node (lf 97318524526737) (lf 531481937547378726) (lf 136351119769646) (lf 97318524526737))) (node (node (lf 1812127763) (lf 106115288719513) (lf 139104933028021) (lf 16241279066)) (node (lf 103914386186381) (lf 106115557171377) (lf 3178789) (lf 103914386186381)) (node (lf 15637749897) (lf 1089987672217763986) (lf 13087506460) (lf 15637749897)) (node (lf 63225878470707) (lf 136904835915945) (lf 105565599039546) (lf 63225878470707))))) (node (node (node (node (lf 1204359) (lf 100617462112403) (lf 1925227) (lf 12482986042)) (node (lf 10403094675) (lf 106115288703129) (lf 8121147507) (lf 16241279077)) (node (lf 846763051944411276) (lf 12953518256) (lf 3309867) (lf 846763051944411276)) (node (lf 58827831894059) (lf 1745045) (lf 128653330300956) (lf 58827831894059))) (node (node (lf 13355786375) (lf 12685058227) (lf 139104396091565) (lf 133053792796736)) (node (lf 5838675991) (lf 549471593488007194) (lf 136905641238713) (lf 138554706460786)) (node (lf 319523) (lf 56630687948871) (lf 83572547584016) (lf 319523)) (node (lf 12684992683) (lf 549490837693284426) (lf 14362001443) (lf 12684992683))) (node (node (lf 2885902347) (lf 531455546046693414) (lf 16175145137) (lf 16241279043)) (node (lf 31337759301641) (lf 68723570860061) (lf 2072701) (lf 31337759301641)) (node (lf 30239724216359) (lf 58829979639883) (lf 136349106503696) (lf 30239724216359)) (node (lf 11745452199) (lf 106994141352965631956762658) (lf 102266258800686) (lf 11745452199))) (node (node (lf 5301985295) (lf 66524816023607) (lf 133605831098546) (lf 14362124374)) (node (lf 6107389979) (lf 106115557073053) (lf 8658067521) (lf 6107389979)) (node (lf 1384489) (lf 1974417) (lf 128653061865496) (lf 1384489)) (node (lf 132504104607917) (lf 128108608643239) (lf 13087719478) (lf 132504104607917)))) (node (node (node (lf 1335435) (lf 102816619585683) (lf 15906726115) (lf 131953878499386)) (node (lf 14161207443) (lf 136902151184553) (lf 7986896999) (lf 131956831289446)) (node (lf 51679194202126) (lf 680003) (lf 3350935) (lf 51679194202126)) (node (lf 102815948431499) (lf 65426781003799) (lf 138548935098396) (lf 102815948431499))) (node (node (lf 13355901063) (lf 12416622741) (lf 1974479) (lf 13826023502)) (node (lf 5838921751) (lf 102816351084699) (lf 136905574121656) (lf 5838921751)) (node (lf 1368227) (lf 118210990497927) (lf 100065222246416) (lf 1368227)) (node (lf 11879686285) (lf 2072789) (lf 15435874339) (lf 11879686285))) (node (node (lf 11476787339) (lf 101717107957927) (lf 4501537042520553046098) (lf 16912449603)) (node (lf 101715094462601) (lf 68723839311901) (lf 576529479968325692) (lf 101715094462601)) (node (lf 56628540203047) (lf 51682348712006) (lf 10939990040) (lf 56628540203047)) (node (lf 35737416622097) (lf 1089997568896155810) (lf 113261375242286) (lf 35737416622097))) (node (node (lf 927837190414786694) (lf 35737953542169) (lf 68727597867061) (lf 133055269191766)) (node (lf 102814874558603) (lf 9298023808193998979228) (lf 3162371) (lf 102814874558603)) (node (lf 12416524455) (lf 63228026216531) (lf 138548666662936) (lf 12416524455)) (node (lf 132504104607889) (lf 15504007335) (lf 12214640694) (lf 132504104607889)))) (node (node (node (lf 873787397950750854) (lf 6863008549520194945170) (lf 1062978719843958954) (lf 12885450816)) (node (lf 7748434236364146507923) (lf 9150418326558640242840) (lf 7986798647) (lf 131957099724906)) (node (lf 2214830097) (lf 1728707) (lf 3195235) (lf 2214830097)) (node (lf 129205167055019) (lf 118211661586583) (lf 12482723875) (lf 129205167055019))) (node (node (lf 92919001391241) (lf 16443154581) (lf 1925295) (lf 1597530)) (node (lf 100615582834823) (lf 103366643761306) (lf 8389615707) (lf 100615582834823)) (node (lf 10773348927599370633250) (lf 8486430125394151096454) (lf 13087408144) (lf 10773348927599370633250)) (node (lf 8707709976289488486540) (lf 6376087639) (lf 16107044899) (lf 8707709976289488486540))) (node (node (lf 94568470126730) (lf 101167352135846) (lf 134706483716307) (lf 13825253454)) (node (lf 101165338640520) (lf 139101174472891) (lf 139104597409980) (lf 101165338640520)) (node (lf 100617059377319) (lf 1695943) (lf 105563317338136) (lf 100617059377319)) (node (lf 62126769446953) (lf 958565) (lf 128654538260526) (lf 62126769446953))) (node (node (lf 9731956873) (lf 101717107974297) (lf 139104664576213) (lf 15435874394)) (node (lf 102264984453258) (lf 576496490458316832) (lf 3326211) (lf 102264984453258)) (node (lf 15637815465) (lf 133605092909203) (lf 100066027552796) (lf 15637815465)) (node (lf 32439284441139) (lf 66527500754985) (lf 133053121708086) (lf 32439284441139)))) (node (node (node (lf 4764917767) (lf 3825639475) (lf 68727060930637) (lf 12885639232)) (node (lf 954862087250813074) (lf 32439015923739) (lf 4722911483303528562776) (lf 133057014022256)) (node (lf 4362346513) (lf 1745091) (lf 3211639) (lf 4362346513)) (node (lf 8633913991695749628042) (lf 118211594469526) (lf 1335363) (lf 8633913991695749628042))) (node (node (lf 900812294652502150) (lf 65424767508519) (lf 1080992568866095278) (lf 15704342595)) (node (lf 118209782145159) (lf 35738222026805) (lf 8255332411) (lf 118209782145159)) (node (lf 1482921) (lf 1908937) (lf 126453501706256) (lf 1482921)) (node (lf 26391433494542) (lf 778327) (lf 16643981347) (lf 26391433494542))) (node (node (lf 5301739535) (lf 1515577) (lf 134156727894226) (lf 133054732320846)) (node (lf 6107144219) (lf 139100906021037) (lf 974943) (lf 6107144219)) (node (lf 127005875364007) (lf 1695889) (lf 117657945423896) (lf 127005875364007)) (node (lf 106114751783081) (lf 531481937547149350) (lf 138550143057966) (lf 106114751783081))) (node (node (lf 3422740499) (lf 136902151184567) (lf 136905641074869) (lf 16643981402)) (node (lf 10537361549) (lf 106115490054320) (lf 3260709) (lf 10537361549)) (node (lf 1400875) (lf 1745107) (lf 113260167282716) (lf 1400875)) (node (lf 63225610002451) (lf 136905372803273) (lf 12482797626) (lf 63225610002451))))) (node (node (node (node (lf 1335431) (lf 133602945179827) (lf 549498535348551754) (lf 12483076154)) (node (lf 12013707411) (lf 136902151184565) (lf 8121147495) (lf 16643981413)) (node (lf 1812127759) (lf 1597507) (lf 3162419) (lf 1812127759)) (node (lf 58827026554891) (lf 16443416725) (lf 131951865233436) (lf 58827026554891))) (node (node (lf 10134610055) (lf 12148170901) (lf 131957302050988) (lf 136352327729216)) (node (lf 47832447000599) (lf 103916399648939) (lf 16712106216) (lf 138555109113976)) (node (lf 352291) (lf 56630687883271) (lf 85771570872336) (lf 352291)) (node (lf 11611234445) (lf 549490837693284378) (lf 14362632278) (lf 11611234445))) (node (node (lf 10403029131) (lf 531455546046693398) (lf 1990771) (lf 16241942642)) (node (lf 48929945346057) (lf 35738221977629) (lf 576529479968391276) (lf 48929945346057)) (node (lf 56628003282983) (lf 50033081278475) (lf 138548129792016) (lf 56628003282983)) (node (lf 792729753094504590) (lf 106994141370980030466244642) (lf 105564793733166) (lf 792729753094504590))) (node (node (lf 96216999387275) (lf 31339772715033) (lf 2007157) (lf 126458199326806)) (node (lf 50031738707987) (lf 139101174472877) (lf 8658034801) (lf 50031738707987)) (node (lf 3825541159) (lf 131955221397648) (lf 131951596797976) (lf 3825541159)) (node (lf 132503030833297) (lf 15638257863) (lf 113261912113206) (lf 132503030833297)))) (node (node (node (lf 1597579) (lf 133603213631667) (lf 15906726059) (lf 133053390143546)) (node (lf 12013756563) (lf 136902151184537) (lf 7986896983) (lf 133056342933606)) (node (lf 51679194169358) (lf 811075) (lf 3178821) (lf 51679194169358)) (node (lf 129205167038635) (lf 65426780905495) (lf 11678277678) (lf 129205167038635))) (node (node (lf 13356032135) (lf 16443187381) (lf 1974447) (lf 14362001475)) (node (lf 84023517546404981246148614) (lf 846779546229620890) (lf 16712007864) (lf 84023517546404981246148614)) (node (lf 1400995) (lf 127008023109831) (lf 102264245534736) (lf 1400995)) (node (lf 15906250925) (lf 1745053) (lf 15436374118) (lf 15906250925))) (node (node (lf 11476885643) (lf 101717107957911) (lf 4501537042520553046066) (lf 16913031292)) (node (lf 828746454143238280) (lf 106115557187765) (lf 16980549869) (lf 828746454143238280)) (node (lf 56628003266567) (lf 51682348711950) (lf 95667712540696) (lf 56628003266567)) (node (lf 62126769446959) (lf 1089999767919411362) (lf 117659421818926) (lf 62126769446959))) (node (node (lf 927837190347636870) (lf 66524816023593) (lf 139104933028083) (lf 136353804124246)) (node (lf 85772310036618) (lf 1581121) (lf 3260675) (lf 85772310036618)) (node (lf 15637749927) (lf 63228026183699) (lf 10469269532) (lf 15637749927)) (node (lf 8855301943827497320616) (lf 1044962122311188646) (lf 126456051843126) (lf 8855301943827497320616)))) (node (node (node (lf 1543626759) (lf 8929061901273753084066) (lf 1941613) (lf 13087801408)) (node (lf 86321931657363) (lf 9150449853405299277976) (lf 7986667575) (lf 133056611369066)) (node (lf 4362346525) (lf 1859779) (lf 3309923) (lf 4362346525)) (node (lf 129205167022219) (lf 14430126278) (lf 12483584058) (lf 129205167022219))) (node (node (lf 110511187435657) (lf 1499191) (lf 1892559) (lf 1597541)) (node (lf 118207768879239) (lf 846779546229620890) (lf 8389615675) (lf 118207768879239)) (node (lf 1384611) (lf 1646665) (lf 113259361976336) (lf 1384611)) (node (lf 1433647) (lf 6376087631) (lf 16107462768) (lf 1433647))) (node (node (lf 1171471) (lf 101167352135830) (lf 134706483716275) (lf 126457662455886)) (node (lf 101165338624136) (lf 103916399665309) (lf 1056891) (lf 101165338624136)) (node (lf 100616656707719) (lf 1695945) (lf 10201096216) (lf 100616656707719)) (node (lf 62126769446929) (lf 1892455) (lf 131953073193006) (lf 62126769446929))) (node (node (lf 11879456905) (lf 136901614297269) (lf 139104664576181) (lf 15704342618)) (node (lf 1286173) (lf 576496490458251296) (lf 3350935) (lf 1286173)) (node (lf 12416524425) (lf 1089988771796639938) (lf 102265050841116) (lf 12416524425)) (node (lf 63225610018867) (lf 136905372803303) (lf 136351656640566) (lf 63225610018867)))) (node (node (node (lf 9597689991) (lf 7852171315) (lf 68727060930605) (lf 126456722931776)) (node (lf 954862087519248530) (lf 549472143847866410) (lf 4722911483303528562744) (lf 136355548954736)) (node (lf 18143888220177) (lf 1745097) (lf 3342711) (lf 18143888220177)) (node (lf 3288703019) (lf 14430027926) (lf 1597603) (lf 3288703019))) (node (node (lf 1138699) (lf 65424767508503) (lf 1974385) (lf 15705071722)) (node (lf 819738705199775878) (lf 35738222026797) (lf 8255266907) (lf 819738705199775878)) (node (lf 1482925) (lf 1646729) (lf 128652524994576) (lf 1482925)) (node (lf 25841342136334) (lf 778319) (lf 16644333688) (lf 25841342136334))) (node (node (lf 43433863553039) (lf 31339772813337) (lf 134156727894194) (lf 136353267253326)) (node (lf 50031738724379) (lf 139100906021021) (lf 70376932425822) (lf 50031738724379)) (node (lf 127005875298439) (lf 1974473) (lf 10201284632) (lf 127005875298439)) (node (lf 106114751783057) (lf 531481387455791142) (lf 102266795671606) (lf 106114751783057))) (node (node (lf 3422773267) (lf 101717107875993) (lf 1117027414004367540) (lf 16912449626)) (node (lf 12684861595) (lf 106115490054320) (lf 3309861) (lf 12684861595)) (node (lf 32438747504683) (lf 16443416787) (lf 117658213859356) (lf 32438747504683)) (node (lf 92487031301390908245950482) (lf 136905372803241) (lf 13087752250) (lf 92487031301390908245950482))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aa60e881d70b8d 0x1aa429581cf0a61 0x1aae24383d88d53 0xbe2356c05b0375) (w 0x5341ef46af839a 0x1ace072810a8d63 0xbe235ac0d90565 0x39430446b783ae)) (q (w 0x130c26f46b98cea 0x1af60b682568d77 0x91235fc48709bd 0xd6419046c184ca) (w 0x1b0e0a681b886b3 0x95a362c1cf05f1 0x2dc1cf46c78142 0x12fc26086048d93))) (q (q (w 0x121c24486668d97 0x1a44249866e8d9b 0x39408646cd8d9a 0x176c24485ce8d9f) (w 0x122424b85f68da3 0x19bc24585e88da7 0x122c2f746d38da6 0x125434846d5890e)) (q (w 0x6ea36ac6d50bee 0x84c00a46d7830a 0x148428346d98262 0x141e09a81ff09f6) (w 0x120a36dc2c305e5 0x73c0dc46dd845e 0x1b8619c839e8dbf 0x852371c3f30945)))) (q (q (q (w 0x6a426a46e58446 0x11bc23046e7834a 0x1bae14281408dd3 0x1bb631885a70029) (w 0x184a377c1eb0609 0x52378c605096a 0x3b42d5c6350b56 0x52379c60501d6)) (q (w 0x522ccc6170b32 0x14422cbc5ff0b2e 0x1446280831909ee 0xeb437ac3570641) (w 0x1be61d683208def 0x198a375c28b0dd5 0x92237dc3b70776 0x2c07846fd84ba))) (q (q (w 0x10ec2e340f181e6 0xef432840f38c32 0x7cc15046fb8df6 0x19c424486a68dff) (w 0x197c24585e68e03 0x186c24b85e08e07 0x17942c980148e0b 0x1c1e0ec83028b27)) (q (w 0x994337470985ce 0x17e2385c61b0bd2 0xa0c12b470d892e 0xb542e086ea8e1f) (w 0x7640a0471185a2 0x132a389c5c10bba 0x13c428447158962 0x1772278c4fd0402))))) (q (q (q (q (w 0x50227ec71303ba 0x4c415845a78b4e 0x502375c6eb025e 0x122430845c18b82) (w 0x13dc28047138c06 0x11bc25544f7826a 0xbfc0d182b08a03 0x13c158471785a2)) (q (w 0x4b4098825a8e33 0xc4418a83a08e37 0x189c24286248e3b 0x178424586268e3f) (w 0x186c24786248e43 0x1c960f082fe8e47 0x189a393c46f08bd 0x1be2394c4e509c2))) (q (q (w 0x1cb6257872b87fa 0x35a397c36d074d 0x18b437c4731851e 0x1cd61ad873386be) (w 0x189a39bc46f094d 0x50239cc4e709d6 0x12ac257823302ea 0x794181473b8356)) (q (w 0x159a39fc2e70e7b 0x9523a0c56d09c6 0xc1439d812d0262 0x27a39dc27b0602) (w 0x1d0e11883850206 0x19da3a2c3bd0b9d 0x1d1e365860b0986 0x17323a4c0830e85)))) (q (q (q (w 0xee4331474b877e 0xdb433a474d877a 0xb042c6474f8d1e 0x12c426f47518586) (w 0x182416085828ea7 0x1d5e1dc867c8eab 0x163e2c785cb0029 0x1c6e38e871b0029)) (q (w 0x2141c280f9013d 0x18b42d180148eb3 0x89e113809e8b47 0x58a3adc3730735) (w 0x12343364163825a 0x36c2c1475d8926 0xac23b0c6090ebf 0xbd23b1c2cf0406))) (q (q (w 0x6141514765859a 0xa523b4c2c50ecf 0x12823b5c13b027e 0x7ec15044a18746) (w 0x12402680788edb 0x17ac0a686748093 0x1dbe20c84c6809b 0x6ea3b8c22b05d5)) (q (w 0x1dd618187738392 0xaca3bbc4190815 0x13323bcc2230456 0x5c42d3477b858a) (w 0x1dfe0c281be8efb 0x13ec276c52109d9 0x61c3c0c1350002 0xb3417b41818302)))))) (q (q (q (q (q (w 0x1e0e1628714830f 0x13223c2c4190999 0x9ac12444c988ce 0x1e260f982468f0f) (w 0x15aa3c5c2bb05e9 0x176a3c6c26304ca 0x171a3c7c611030a 0x9223c8c5c304ca)) (q (w 0x5340df4793829a 0x1e5e16284ca8f2b 0x6f21e6c1330799 0xb0417a4799829a) (w 0x1e7605182468f37 0xbfa3cfc1fb048d 0x7cc12247a184f2 0x1e9605382468f47))) (q (q (w 0x1e9e2eb81cd0a81 0x1e9a3d4c3a30945 0xae23d3c1b7039e 0x119c24f47ab82fa) (w 0x1ebe13586268f5b 0xe7a3d8c3b90c39 0x1af40b147b38652 0x186430b86f48d7b)) (q (w 0x1ede16285788f6b 0xa5a3dcc02f073d 0x6142fd47bb8276 0x1efe1be83208f7b) (w 0x129c257822f0901 0x1f0e0fd84508f83 0xa4a3e2c25d048d 0x5e420142938446)))) (q (q (q (w 0x12ba3e3c4a70956 0x1af412d47c982ea 0x15642a680148f97 0xd561aa83968a9b) (w 0x1f36182822b0605 0x1f3e09e813f03e2 0xc6400084ed0a1d 0x85411283008633)) (q (w 0x10d41e544ed8dca 0x7e43c0450f8872 0x8cc24141f583ea 0xeca3e9c4d10fa3) (w 0xe6a3eac2d505a6 0x4dc00a47d786fa 0xc040b88294826f 0xd7c19047d98606))) (q (q (w 0x1f761e0845e8fb7 0x6f23efc20f04b5 0x1f8e29c87e183a2 0xc023f2c20f0571) (w 0xb4415a47e784f2 0x144628881348fd3 0x1fae18281ab0601 0x129c3f6c4670995)) (q (w 0x198c06f857e8fdf 0x1fce1c1845c8fe3 0x5e625381790955 0x170c3fac05b0a59) (w 0x112c27881348fef 0x12fc33c421f843e 0xef4052810a8897 0x1fe6107846489e3))))) (q (q (q (q (w 0x1cba3fdc48509bd 0xd1c18c47fd8986 0x13943b243198686 0x8a422c847e8687) (w 0x1d9627482f4868f 0x101a3ffc4eb09bd 0xea2203c4b30832 0x3741d4480181ca)) (q (w 0xac2401c4bf068a 0x432402c2290466 0x36c085480780ba 0x149408a85489013) (w 0x203619783a09017 0x117a407c1770075 0x12d42e84811841e 0xc941d183909027))) (q (q (w 0x205602e810e8723 0x1f9240bc0ad0215 0x7a41824819832e 0x20760b581629037) (w 0xc0240fc0d909e1 0x12dc26f482185a6 0x20961f986aa9047 0x2e42a748278bae)) (q (w 0x209e41385d29053 0xf62415c4b509bd 0x2b4087482d8782 0x20c6192834c905f) (w 0x20ce16280df0541 0x20d61cb802d0735 0x171241bc25d093d 0xcd41cb48398562)))) (q (q (q (w 0x172c190483b906a 0x20fe0158162907b 0x20fa420c25504ae 0x20fe12a8257027a) (w 0xe9a421c2c3053d 0xb0c41c484581ca 0xee426f48398576 0x21261a083a4908f)) (q (w 0x95a425c27904a9 0xfdc253484d811a 0x21461bf84a6909f 0x962429c0d9074d) (w 0x2041d3485584fa 0x215e07282a48103 0x100a42cc0a30215 0x211a0b7c4af02de))) (q (q (w 0x8a42414847896a 0x1aaa42dc45d08ca 0x48417a46ab864a 0x217e02e834e90bb) (w 0x20f423884290f8d 0x2006261880090c3 0xea2431c32507b1 0x20f2432c4c301be)) (q (w 0xfcc355483d8706 0x173441d85d70b9e 0x174c2e584330852 0x11741e088610bb6) (w 0x9c441446ab907a 0xaca414c5c70f22 0xcbc1cb483d85a6 0x1aae21886aa90c3))))))) (q (q (q (q (q (q (w 0x1aaa433c4e309bd 0x1aae2e5832106fa 0xbe2434c0dd074d 0x9f4255486b84c6) (w 0xf3618b83cc90db 0xf2a113c087044d 0x4c410d43cb8266 0x58609681608437)) (q (w 0xf3a1bcc31506f1 0x4c410c43cf8266 0xdee18a837a8433 0x6620cdc12f0335) (w 0xc4c1a44199825e 0xdde18a83768693 0x85a19ac3110669 0x4c410a42178262))) (q (q (w 0x676097819c842b 0x143a372c1310dc9 0xe0c3e9450f8266 0x62609381888fa7) (w 0x7fa100c1290401 0x4940a941ff8252 0xf1609583c482a7 0x1d6a095c12b078d)) (q (w 0xee435943c78166 0x1c4638886ea8eb7 0x141a276c13109d9 0x12dc3b445078252) (w 0x87e1ea821e8ed3 0xc620c0c1270301 0x12d41d243198616 0x201e1df880687ab)))) (q (q (q (w 0x137a3a9c4e50ea5 0x4643ad486f892e 0x13ce279800090e3 0x227ac4f50001) (w 0x13ec09a400189de 0x4d627f813489df 0x126227dc51d0931 0x148428144998a3e)) (q (w 0x140e291851489ff 0x13ca000c51b0001 0x143427a44f38a26 0x4b6096801489eb) (w 0x52099c1330029 0x4c400a412f825e 0x4e609c80148263 0x52286c59d0029))) (q (q (w 0x16ec00a45138b5e 0x146e2db80148a2b 0x5228ec5710029 0x16cc00a451f8b7e) (w 0x5629480148a43 0x502003c0070281 0x440a0400d801a 0x5062cf81408023)) (q (w 0x4aa1e2c30f0789 0xf441e2412b861e 0x4ae1e8812a878b 0xd1a1e8c3170795) (w 0xc5c099434786fe 0x1436183850c8267 0x1452289c63b0a25 0x190c28d45158c8e))))) (q (q (q (q (w 0x14762bd851c8a37 0x148228fc64b0a3d 0x14d400a45218c7e 0x148e27286da802b) (w 0x1baa294c48b0d81 0xef440b457185aa 0x87e094821e8b3b 0x1ff22cfc3b91001)) (q (w 0xd1441845af876a 0x172c1e587f28b67 0x12fc26f43cb8d56 0xc841be83ca8b6f) (w 0x93c37243cb8b96 0x3400381308b77 0x1b0607284f08b7f 0x16da36dc3b90ba1))) (q (q (w 0xd141d246eb8772 0xde4049845e8ffb 0x205e02781989003 0x20c6002808d0f95) (w 0x21ce159804f01dd 0xae415981a50331 0x21de16182f690eb 0xeaa43cc0e50541)) (q (w 0x13cc285487b868a 0x21f606e859c8a17 0x11923f9c37d0fe5 0x91a43fc45f06fe) (w 0xd142034881815a 0x10ac2e685d71107 0xf842534885886e 0x174444285d487c3)))) (q (q (q (w 0x1732442c3c10bba 0x22143f9488790c2 0x1b4426f4885875a 0x172c44283208da3) (w 0x213a1e5c6ab0796 0xb9418146ab88e2 0x222640185d4910b 0x163a445c48b108d)) (q (w 0x22360068011000e 0x223e0f9836908c1 0x13c2448c34510bd 0x7cc3ee489381ba) (w 0x225608984f08fbb 0x137a44bc11b09e1 0x2f42c748998982 0x5ac12a489b8176))) (q (q (w 0x227e1ba83a0913b 0x1132450c3330741 0xaec181444d8786 0x229608a88069147) (w 0x1cba18cc36f0631 0xf0c413436f8976 0xe5c19184330baa 0x3741b785cf1076)) (q (w 0x17441d7857306fa 0x172c19083cb0bb2 0x1cbe2e883b90ba6 0x173c413c42d1075) (w 0x17641be80dd06de 0x17441d785730796 0xc842ed872f06df 0x10b42e648a78b96)))))) (q (q (q (q (q (w 0x174439788a7076e 0x1dbc2ea472f8bb6 0x11a425d8431114f 0xf2c2ec85db0bba) (w 0xc841d685d10bae 0x221a454c72f0b96 0x221e2e88745076e 0x1cbe397842b1151)) (q (w 0xc84454c3830f8d 0xf52455c72f0b96 0x17542e683d5868a 0x22b61b68431086e) (w 0x22be2e783e7072d 0x129c45788ad0bb9 0xe0c1be83ad1156 0x17642e583210ba2))) (q (q (w 0x1f1a455c72f0796 0xe0c1be88ab110e 0x221e39785cb0642 0xe0c443884f06dd) (w 0xdbe39785cb0642 0x22ae143828d1119 0x213c1b788270e89 0xe0c1be872f110e)) (q (w 0xe9a1b7c5cb0642 0x12ec26f472f81be 0x209e0f984508e8b 0x42a427c4bb0ff5) (w 0x2841cf48878142 0x22be0f986c6915b 0x137a458c0dd0219 0x12c43fd48b38972)))) (q (q (q (w 0x22de12e82f8916b 0x42245cc4bd09bd 0x1074288410981ba 0x6ac0f8441d883e) (w 0xc0a20fc3050602 0x2142288c1e505a2 0x29408748518882 0x22de45b84aa9177)) (q (w 0x12aa45ec0d90b39 0x24c41848bf88ce 0x230625d83a49063 0xc02444c4291111) (w 0x1ff42ea48c384f6 0x231e1b487fc918b 0xe92427c84f0ba1 0x2341bd48c986d2))) (q (q (w 0xe9a465c39f072e 0x7b418148cd86d2 0x234619d88ca919f 0x81c469c47708bd) (w 0x228605e88a091ab 0x1dba46bc32b072d 0x1b7441f48d988d2 0x89410c483f8906)) (q (w 0x237607682b491b7 0x68c40b48df832e 0x75417948e18566 0x11b4235841d04de) (w 0x1b42137c4cd0996 0x35a368c5dd1026 0x1d2618080d50e92 0x238e168818f0569))))) (q (q (q (q (w 0x239618f83391195 0x176c2ee88b50bb1 0xc7c19588ca916b 0x174c21888c491cf) (w 0xda440985d10d7e 0x17742ed8339072e 0x1b4636888b50796 0x213e2ed884f0bb1)) (q (w 0x17441d888890ae5 0x83c12a48898da2 0x9743c88143116b 0x1aa409182f907ba) (w 0x1e461f9852b0b8e 0x7c421187ad09a9 0xc0c180825d02e2 0x20a437047ad8faa))) (q (q (w 0x48c19285cf05f2 0x1eb42e386a90f22 0x10c429585d307e6 0xec42b9831f06c2) (w 0x17142ea85d70796 0x176c26f84c3097e 0x2224368884f0ba2 0x14ac44885d48ae7)) (q (w 0x174c1b084310a57 0x176c2e88573090e 0x27a2b9c84f0796 0x20e06a80d70106) (w 0xbd22e2c345069d 0xcb41cf46d184ba 0x1eb613e82fe8f23 0xc123eac0d90219)))) (q (q (q (w 0xe0c3e04829851e 0xc7c1fe87c0909f 0x22261fc87c087fb 0x12ba448c0db0545) (w 0x31c08748e9851e 0x9440b040c780e6 0xe7c1f7802b02da 0xad4047821891d7)) (q (w 0x10c41e648ed8562 0x23c621885d291df 0xcf43e048f3891a 0x176247bc31f11eb) (w 0x23cc3a2c5d10e8a 0x8cc24048f38bb2 0x23ee14084ae91f3 0xc7c1b748fd87f6))) (q (q (w 0x100c09e848091ff 0x15cc444836e9203 0x232c2e7436f91fe 0x1f02444c323064a) (w 0xf0c44483d907e2 0x17641b785d3091a 0x23fc2b988f30baa 0xf661fc86f886df)) (q (w 0x173c481c8e70df1 0x172c2ec8745091e 0x22241a6436f86de 0xd1447f836f0ba6) (w 0xd362e888f30baa 0xac218cc36b0631 0xaca1b5c20f031e 0x109426a436f841e)))))))) (q (q (q (q (q (q (q (w 0x1d16400845c8bab 0x20061a6833d0795 0x2102444c2d105fd 0x46c17b48f3841e) (w 0xd840c886a91072 0xe5c1cf84591136 0x171c141854f0bba 0x170c140888d04fa)) (q (w 0xf2c21885d3092a 0xd341e5833908e6 0x124c47841918ae6 0x12bc25381910b9e) (w 0x119c2ee88a70ae6 0x137c2b98801094e 0x175a0c8c5dd1026 0xd341e5819106be))) (q (q (w 0x174e19e84a68323 0xf2c0c8880188de 0x1f1a0c8c573069a 0x58a1a6c31f08f2) (w 0x13522b9c3ff07ee 0x8cc15948138846 0xc7c19488ca9073 0x1c5623487149137)) (q (w 0x5261fa814907b5 0xc021fac21d0a0d 0x2ec1cd450784fa 0x89410a48a786ea) (w 0x24161fc84a691e3 0x12ba228c46708a1 0x137a148c3fb0522 0xdd41cb49078d9a)))) (q (q (q (w 0x1b6415949098652 0x172c47f86f49217 0x9520c8c1910b9a 0x11ec25548ff83e6) (w 0x243e06f85ae921b 0x1f6a488c383094d 0x24562e58913875a 0x2442460c36d1181)) (q (w 0x175c2ed87db0882 0x6442e584e309c2 0xf2e40083ca9223 0x10c41e688490829) (w 0x17442ec836d09ae 0xdb418181a3118a 0x173c26784d11156 0xcf447284a7095e))) (q (q (w 0x171c1e585d90df2 0x172c48a85d709d6 0x64448885dd09ae 0x14aa1e5c5d10b9a) (w 0x139c2eb842906ca 0x6442e683cb0bb6 0x28412343cb8ba2 0x138c21685d68a57)) (q (w 0x1bdc0c885dd0796 0x13520c8c5cb0796 0xe0c47c43cb835e 0x12a22e3c4ab0602) (w 0x11ac20e45cb8466 0x234096441d88da 0xcc41cf446b8056 0x173625a85ea88db))))) (q (q (q (q (w 0xad22ebc4bf0be1 0x5f40dd45dd8326 0x22ae13885f69093 0x1e12462c04f025d) (w 0xd142f547858966 0x24560e782f69223 0x38607080e309e5 0xbd2071c3af0641)) (q (w 0x22e2136c2bd04da 0x342c94917891a 0x47408749198022 0x246600389189237) (w 0xc1248ec20b0561 0x24860f4891f8516 0xb84491c2850601 0x22160f18884924b))) (q (q (w 0xc02493c2130565 0xb8448c492985c2 0x11cc22f492b85ca 0xb3c48c492d8416) (w 0x23c158492f85a2 0x10c42f84931856a 0x24d606f87689267 0x246249bc3450751)) (q (w 0x43249cc2850516 0x102249dc0dd0772 0x50c0de493d830a 0x213e42784a6927f) (w 0x1f063e089010f8d 0x24061cb846b073d 0x8524a0c08b0261 0x250e232845d0452)))) (q (q (q (w 0x21da0d0c1a10f01 0x57412c494583ae 0x7c40b88300928f 0x252e0e8852e9293) (w 0x6e24a6c1cf10d5 0x5341ee494f8392 0x254e0f2888892a3 0x6f24aac33b073d)) (q (w 0x134447c495780be 0x25660c2829e91f3 0xacc207834709a9 0xcac1cf4347856a) (w 0xa7c0a188fe92b7 0xebc37a48ff8372 0x1e1e053878692bb 0x1d124afc1cd05ed))) (q (q (w 0x113a4b0c46f075a 0xb7426a49638786 0x1b9411185bf0846 0xc5404984ab02f2) (w 0x2596237845f08ba 0x14da4b3c4e31045 0x6424b4c06500b6 0x194087474b8e96)) (q (w 0x25b6275891492d7 0x15f24b7c0a70495 0x25ce300897181b6 0x25d630680db0b0d) (w 0x25de2f584970cc5 0x210a4bcc4eb0d41 0x19430c4843896e 0x150c0ef862492f7)))))) (q (q (q (q (q (w 0x34003851492fb 0x7740ec800692ff 0x7740ec85be9303 0x3400385969307) (w 0x3400385aa930b 0x26160088984930f 0x13544c4c38308fd 0x263600885989317)) (q (w 0x263e0c58193000e 0x2636003800d1319 0x264622f887f0db9 0x262a4c9c22b0561) (w 0x23b24cac2dd0846 0xdf41bc499785ba 0x109a4cdc4611333 0x1b9c26a8199085e))) (q (q (w 0x264e1118992933b 0x267e0b8816d038d 0xe6a4d0c50f08bd 0xda443d49a386ea) (w 0x26960ad825a90f7 0x269e143828d000d 0xaca1b9c3730641 0x150a4d4c7790432)) (q (w 0xf424d5c54708d2 0x13524d6c4290856 0x15403c49af88de 0x26c6167830080ab) (w 0x264c26a8195084d 0xc7c1d949b3845e 0x26de1468304936b 0x11824dcc3c10811)))) (q (q (q (w 0x1352493c9270122 0x26cc18049bb884e 0x20d405f49b3859e 0xd8419049bd8736) (w 0x120418f816e937f 0x115c1e6416f8956 0x270616a82fe879b 0x1cba4e1c3b70b89)) (q (w 0xa344e0472f8986 0x271e053879e938b 0x6ea4e4c36d0e5d 0xa3425449cb92d2) (w 0xd8e1b18320939b 0xcd24e7c37f06a9 0xcd61bd88cb000a 0x22224e8c3f90641))) (q (q (w 0x9f412a49d384fa 0x18441d1855293ab 0x275e13e84ae8747 0x7744ecc2790609) (w 0x1164049821a93b7 0xc7c1b349dd8452 0x27861a2869a93bf 0x1bb24f1c22904a9)) (q (w 0xcec41d471b8e36 0xb9c17f49e5872e 0x22c10d49e783b2 0xea4f4c25904aa) (w 0x44c42c49eb867e 0x27b6147830090b3 0x269c00680110a41 0x12ba4f7c28d050e))))) (q (q (q (q (w 0x20824f8c3970676 0x79448c49f3851e 0x44c08649f583d6 0x19408849f781b6) (w 0x27ee06d876893f3 0x27f63ed89bf03e1 0x179a4ffc0db0541 0x2840884a0180ca)) (q (w 0xf3e18b83ce9407 0x11aa287c3170a1d 0xe0c47c446b862a 0x24e613d893891f3) (w 0x16fa43bc4e510ed 0x138438a45bf8022 0x1e1627187848e2b 0x200a4d2c0bd1349))) (q (q (w 0xedc2d94803876e 0x21a61dc88688b67 0x1b3a419c4b51065 0x122c0a44a058772) (w 0x224e08988928293 0x2652417c3bd105d 0x130449e4995827e 0x1dee25b877a927b)) (q (w 0x251246cc4b911b1 0x4fc4d9494589d6 0x281e27087fa9367 0x217a504c4e3098d) (w 0x1394265485f877e 0x10761e9841c9417 0x137a1dec3bd1175 0xc03648bb877e)))) (q (q (q (w 0x5042df406b80d6 0x16fe25a886880db 0x2362493c213124d 0x13ac4a648d989ce) (w 0x281e2588a06929b 0x219a506c3b70b6d 0x123445948678966 0xed61da88c0941f)) (q (w 0x1b12445c4e11115 0x123c45948c189d6 0x28460d484269167 0x284e16a82cf0905) (w 0x117a50ac76b1111 0x282a241c87f0906 0x9741a14a0b859a 0x9cc17182fe8687))) (q (q (w 0x286613982fe942f 0x4aa50dc2c50e29 0x89412b4a1d8a32 0x86c0028162943f) (w 0x288604884648437 0x288e00681410259 0x289634983f30d4d 0x27a2513c3ed08bd)) (q (w 0xfdc2544a2982d6 0x27264e4861c9457 0x260400680110a25 0x147a516c1dd03b2) (w 0x28be003800d0022 0x5c40ec827304fa 0x28ce04480ee9463 0xaca4e9c1e513a5))))))) (q (q (q (q (q (q (w 0x205c1594a358112 0x28de167813f0ec6 0x95a3d0c1eb0f41 0x83c4c84a398172) (w 0x120c0ac83d09477 0x28fe10788b5147b 0x17523d5c0d90f55 0x5ac45a4a419312)) (q (w 0x9341584a4391e6 0x3ba523c1c7148b 0x440994a49800a 0x1b2525c007001a) (w 0x440964a4d8406 0x29460a0800d149f 0x1a72444c1d91111 0xbfa234c6a108d2))) (q (q (w 0xb3c3b18a538382 0xa340ee82fe8ec7 0xad402880ee94ab 0xe0c3e040519262) (w 0xad416d8a4c94af 0x23bc20a4a598572 0x296e10782b091df 0x297616980eb055d)) (q (w 0x95a52fc2bb0f09 0x298610788b50056 0xac0ab8a4d04ad 0x2996117845e94c7) (w 0xb440c78a5b1329 0x299e1d880ee932b 0x12ba213c4271315 0x80c2404a69867a)))) (q (q (q (w 0x22415c4481841e 0xabc044825694d7 0x6bc4c54089841a 0x2ec12b42af884e) (w 0x29be1ff89d694db 0x29c614683fb095d 0x5ce18281730e91 0x12a44e682871495)) (q (w 0x9dc1408a4a939b 0x29d616c82b294e7 0x157a41cc8391021 0x442a64a778772) (w 0x43a53cc007001a 0x1c290438f871e 0x281253dc011001a 0x62c4984a7d80ba))) (q (q (w 0x44003812e94ff 0x9e452584829503 0x1c2d14a8384fa 0x179a542c011001a) (w 0x1602543c657029a 0x4345028a8981b6 0x22344ac8a7a9517 0x7ec25e842f0852)) (q (w 0x25fc16a89850576 0x44525806d0e4e 0x223618082e305ce 0x4b444682551231) (w 0x340368011000e 0xc0417182e70282 0x2a3602d81bc911b 0x102a547c46f0951))))) (q (q (q (q (w 0xa8a548c4c1030a 0x12f43b64a938982 0x2a5627885628edb 0x26da544c0e51511) (w 0x22364468a9783d6 0x1cac25384790fb5 0xa3414382e70282 0x110c181488d911a)) (q (w 0xd142cf4443911a 0x2a6616a82b0911b 0x20d254dc2d509a9 0x6423dfc0090f7e) (w 0x17c32e4a9d885e 0x12f425c860a953f 0x2a8e24a868e9543 0x2a9605680a30ab9))) (q (q (w 0x2a9e0fd8491048d 0x2aa62ef81850be1 0x17a2555c0dd0aed 0x2ab65528551014a) (w 0x144a557c00d0029 0x2ac60068011000e 0xc0236dc6db0321 0x444bf4ab385c6)) (q (w 0x2ad602d893a92ff 0x5343484ab78aee 0x6143564ab98bee 0xd4e1df83529577) (w 0x216255ec0ad0491 0x73c179485981b6 0xf6c23387dc957f 0x234a294c49f0a52)))) (q (q (q (w 0xc941a947dd8416 0x2b0e0a687869583 0x92a562c11b05e9 0x4ba563c07b03f2) (w 0x6f2564c0b3016e 0x45c0874acb80ca 0x2b3e02d810e959b 0x19b23e1c36d0f85)) (q (w 0xea568c491092e 0x188a03ac33f00ea 0x1882354c7a70d52 0xbca3d3c69b0a46) (w 0x7ba291c52312f2 0x13a434f41ef82e2 0x77c1814ad389d6 0xc5418e885a95ab))) (q (q (w 0x63452d4ad7862e 0x83c2304ad985a2 0x2b76045839a95b7 0x2b7e28784130331) (w 0xd42570c1e30605 0x4fc3dd4ae3864a 0x2b96556810a8f77 0x2b9e072805b0219)) (q (w 0x6e40dd801902a5 0x9a413084f682a7 0x167e1a0859e89ef 0x54e27784ff02a5) (w 0x22d4277c25d05e5 0x2ba6072866289ff 0x208a575c4b50cc5 0x19a2576c74d09ca)))))) (q (q (q (q (q (w 0x21e43314aef886a 0x2bce1d789be95e3 0x17a4333849515d9 0x4744a24aed8c36) (w 0x14e4579857e95eb 0x180c21c8aec95ef 0x47408b8af695db 0x21fc1bc4af78c62)) (q (w 0x21ec3344af988ca 0x1944287843508ca 0x21ee07284b70876 0x21ea57dc2e50b4d) (w 0x169a43dc6630e9a 0xc141728afd8516 0x180a57fc9250606 0x26dc57d487b90f6))) (q (q (w 0x15fa580c3030f9a 0x27fe25b8aff13fe 0x169a581c4b715e1 0x2bfc49281dd03b2) (w 0x2c0c162857f15ca 0x7ec331874d01ca 0x2c0e301866d0bd2 0x2c0a57dc2e115f5)) (q (w 0x15fa43dcaed10f6 0x46408a855d124a 0x77c0ec85390b4e 0x2ab43cf4b0383ba) (w 0x13142878482960b 0x2c0c41487cd160f 0x2c1a584c87b15da 0x1574089857f1602)))) (q (q (q (w 0x2bb458187cd1612 0x27fc3014b0190f6 0x7ec58283030576 0x974580866d15a2) (w 0x17a443d8b03060a 0x12aa43dcaed0c06 0x1e124ffc473050e 0x1b4c26f4b01858a)) (q (w 0x76411185a6960b 0x2c1e181830103ba 0x12dc58382bb15e1 0x2bb443d81f30c06) (w 0x2bb6261866290f7 0x19c431884d11341 0x26bc5824b0790f6 0x2682582c61b09d6))) (q (q (w 0x1d342618b05099e 0x2c1c217866b0cc6 0x21ec33886030c62 0x2c1e27582f8960b) (w 0x19b2584c42f0cd5 0x180c0f981fb160a 0x130c43c4b058bd2 0xec42bf48798cc6)) (q (w 0x186c43c8b0b8582 0x21ec3388603160a 0x2c1637d84de90f3 0xc02586c22f0601) (w 0x248c5724b0f84ba 0x2c0c3a683b10fe2 0x7640ee85a705c6 0x21e443d86710c06))))) (q (q (q (q (w 0x15fc42c860295cb 0x169c48f855d05d2 0x21ec33882e305ce 0x21ee2f4887915ca) (w 0xc0c43d843b0df5 0xc0243cc87915ca 0xb9c2d3487b850e 0x2c0e0e7887695cb)) (q (w 0x2a42588c42b0cd5 0xa82548c419068a 0x922563c1f9158e 0x5141224b13955a) (w 0x2c5e0fd829e962b 0x44258ac2691629 0x199a120c1bf0482 0x2c6e24a8b198862))) (q (q (w 0x17a258ec1e50b4d 0xd7429c42418482 0x19402d8b1f8ca2 0x12dc15282411643) (w 0x7d2120c74d15d2 0x5fc0c1814b028a 0x2c96214866a9647 0x19a425b84df09c6)) (q (w 0x180c3388241030a 0x17a2593c8790b9e 0x1d345934b1b9636 0x9040c286691636) (w 0x180c43c86710b9e 0x2c6e43d85a68483 0x7d427a8a1d0291 0x7cc4ac414983f2)))) (q (q (q (w 0x28764b287270cd2 0x198a593c065037d 0x73c5884b2981d2 0xf2433481850372) (w 0x1fc250ec667143a 0x92412e82ff05d2 0x6e40df81c9020e 0x2cae0a682a30fe3)) (q (w 0xf74592c3f31649 0x2c941ed401d803a 0x92427b85190256 0x60c0bf8149003a) (w 0x199431786691656 0x2a4a095c14d0b4a 0x1e020a4c1850fe2 0x60c0bf8261003a))) (q (q (w 0xa7c58a82450496 0x5342d286650c5e 0x740fd812a803b 0x53456381490cd2) (w 0x4ae1718ae4803b 0xf1449e841b1621 0x2ca427981f50a2e 0x2c8c21882a30cd2)) (q (w 0x1694332862f03f2 0x5140a58667088e 0x7e61fd89cc8293 0x137a130c0930429) (w 0x186c27483dd8e9a 0x92220dc6d30cde 0x13de0df82a3020e 0x19a42f4801d1631))))))))) (q (q (q (q (q (q (q (q (w 0x13de0c284f6803b 0x5340fd81490cd9 0x762f4801d09ee 0x17a20a4c6f70df5) (w 0xa2c58e44f79626 0x146618089230606 0xaec28c86d309ed 0x534215866689ef)) (q (w 0xf74273866b09ee 0x17a4369866f003a 0x9744a78304803b 0x18c37d811087bb) (w 0x60c0bf829d03ea 0x1694332862f07ba 0x194411d823904d2 0x180c00e86310dee))) (q (q (w 0x90443c85cf0bd2 0x52200ec41b0cde 0x91a031c4df0c62 0x19ac28c85e9155a) (w 0x2bc415d806309ce 0x180c57882bb161e 0x106c369866f0482 0x10a4334401d803a)) (q (w 0x28720a4c2a5030a 0x11bc25383f107b6 0x8e459182a28473 0x17a42d286650c5e) (w 0x1c9c1e08b0b15d2 0x90c50e423983e6 0x2c2c2f48239092a 0x8ee39584a68473)))) (q (q (q (w 0x2ba458582390541 0x2ba40a442398c36 0x7ec03184eb0cd6 0x8e43368ad10bd2) (w 0x21e42e785e90c06 0x18e30d801d0482 0xf420a4c28f0955 0x1be41d68745120a)) (q (w 0x4ac2d389af0846 0x11bc3188287051a 0x18c00e82410a02 0x2ba43b685e88473) (w 0x2ab4587879e8483 0x17a412082bb13da 0x10c41e783ee8483 0x9a615d876c8487))) (q (q (w 0x8e43368ad10481 0x17a4301801d00c6 0x210200ec60315da 0x1fc1fa4063840e) (w 0x173a11cc2a3053e 0x8a40b742419606 0x8ac26a429d8956 0x1d7426f43db845e)) (q (w 0xfd6242866c87bb 0x12ba058c0b10dd9 0x1b5a20dc28307f2 0x8ac12a44f780ca) (w 0x1945024519844a 0x2b9c0328b1e8df7 0x2c12395c0e5021a 0x1e7e21587818d9a))))) (q (q (q (q (w 0x19a40c280e51525 0xb0c21784290b9e 0x75c57985388fe3 0x10643bd857f10ee) (w 0x139431884350cd2 0x19ac12087f10cd6 0x180c33886630fe2 0x10b43cf42418c36)) (q (w 0x13a430186630986 0x10ec3c0479f8cde 0x13a433184c30872 0x2c2c48a47818cde) (w 0x1e7c33587810b9e 0x90430d866f09d2 0x13ac1ee47818c06 0x10e433589610cce))) (q (q (w 0x198c261842f0a1e 0x1e7e1b086f887bb 0x1e041ee872b0b9d 0x198c120861b0c06) (w 0xebc3ed42418e9a 0x1cae57b861a87bb 0x2b842d342418482 0x904139827915f6)) (q (w 0x7a457d4781803a 0x9043c08301060a 0xfdc0f088408f03 0x4ac57047f184fa) (w 0x90413982790b4e 0x7a40954879803a 0x90443c8301060a 0x12cc25a86768257)))) (q (q (q (w 0x2416258867a90f3 0x253e244848f0d45 0x2372100c50b0401 0x694176450b8326) (w 0xe4a46ec2b30572 0x8024b0c309061a 0x14ea03fc12900fe 0x12d4482420180b6)) (q (w 0x12cc2588696920b 0x2876166857c939b 0x2202549c3250d61 0x11442554ac7892e) (w 0x1a9425d867e88a3 0x2ba625a861c95cb 0x149a100c201105d 0x80443e882f00b6))) (q (q (w 0x24164828ae48403 0x17ba572c3830901 0x1542576c4970926 0x1552455c78d1156) (w 0x2a023c6c78d0f5e 0x12aa3d7c141001a 0x1d12540c47b0512 0x5e45254af188de)) (q (w 0x3ba582c46f0e4e 0x1a5a585c011001a 0x2202587c4bb097e 0x994362488184ca) (w 0x194c25f86589627 0x2c660968254962b 0x2160428387013d 0x161c58ec0651275)))))) (q (q (q (q (q (w 0x2c8e1c38226963f 0x2c962c382cd0d41 0x2ca62c380dd0cf1 0x2cae03687af0571) (w 0x2cb615a893101dd 0x2cbe3198a0d0c79 0x2542598c93f04b1 0x2845984951864a)) (q (w 0x2cce0328b31821e 0x19fa598c05b1661 0x5644f44b35896e 0x2ce602d8a04966f) (w 0x96259dc74709bd 0xbe459ec14304ba 0x122c2c54b3f837a 0x281430e4b418aea))) (q (q (w 0x17aa5a1c5fb12f6 0x6e25a2c663015a 0x56445a4b4782ce 0x2d2e0998af89693) (w 0x2c3c33b84b90cf5 0x2d365268840961f 0x29225a7c90509bd 0x1b145924a498006)) (q (w 0x293453a46c585ea 0x445574b25801a 0x2c8c06b4aaf800e 0xc00280f49647) (w 0x2d4607285de81eb 0x181258cc1311631 0x2cd255bc52f156e 0x39433e4b358986)))) (q (q (q (w 0x1e3e3c7869896a7 0x2b2a11ec23d1595 0x121432e4b55829a 0x2d6616e836a96af) (w 0x2d6e13a82071471 0x2202589c4e91625 0x22f415948818912 0x23fe0c288fe917b)) (q (w 0x12aa457c8af0541 0x45c49d4b5d8902 0xd601a80ce96bf 0x33e4a783f50cdd) (w 0xe9a1fac4191411 0x12aa18cc3a90632 0x1a52144c28908e6 0x1a6a4a7c6a10966))) (q (q (w 0x21e643c867f097e 0x1a525b0c38501a1 0x175c2f5444b8896 0x2a4e24b8a928baf) (w 0x19e25b1c20b0565 0x196a5b2c6a1096a 0x19e25b3c6590832 0x1c34338482b9056)) (q (w 0x199c24a85e88e1b 0x4428e4aed95da 0x1a3a5b4c00d000e 0x1d763ae8667091e) (w 0x3400380110a35 0x117c04986e496d7 0x3a427946e588ba 0x2a4e1e18a9281d3))))) (q (q (q (q (w 0x3a25b6c3ff151d 0x12fc30e40e781ce 0x2ba6574862881d3 0x18725b7c72109bd) (w 0x61442b4b718976 0x2dce0d187ae90af 0x3400884910a29 0x17ba5bac919000e)) (q (w 0x17d25bbc491091a 0x1dfa551cb771546 0x130453d477f829a 0x130434b4b79930a) (w 0x19a25bdcaa10c1e 0x29025bec66d0972 0x19432c4b7f85ce 0x2e0e25c869a9703))) (q (q (w 0x2be25c2c34510bd 0x14fa5c3c06d0022 0x137a573c60b15ce 0xb8c5254b898daa) (w 0x122c2f54b8b85ce 0x3640884b8d8cfa 0xb9c1718b78971f 0x4fc17189ba9723)) (q (w 0x1a6425f867c9727 0x2e5e22a839c972b 0x19f25ccc06d15f1 0x1a64353858b126a) (w 0x12dc3054b9b8c22 0x13042598612973b 0x18340c28694973f 0x17e424586a69743)))) (q (q (q (w 0x4f409f81f09747 0x2e9e0328600974b 0x1a2a4a5c94b0c19 0x74429b4ba9891a) (w 0x72436b4bab8cb6 0x15dc49d8604975b 0x1bc659a86f0975f 0x2cd625e84b70d49)) (q (w 0x2cd430984b10c1d 0x2ec625a853a966b 0x151a5d9c4b50ce9 0x2bac3384bb19762) (w 0x2ed6244865e95d7 0x74429780db0a4d 0x2b9c33b497592ea 0x17362e685f895cf))) (q (q (w 0x24ea5dbc2d115c1 0x2eee02d8bb9822a 0x2ef625d84c30c1d 0x2ef430284bd0cf5) (w 0x157c2618552977b 0x17cc245869e977f 0x154424a85629783 0x17ac26185de9787)) (q (w 0x7a41398a2e978b 0x2f1e181830103c6 0x2e660088a4b1731 0x95a4c3c011130d) (w 0x25cc0854bc99466 0x2f3603283bc9797 0x24da5e7c0cf09bd 0x1bec33c4937897e))))))) (q (q (q (q (q (q (w 0x2f4e3d78a9897a3 0x25cc2784bd5949a 0x7b45b544f18ab6 0x12242d3497383c6) (w 0x2f660ba89d697af 0x42c03280dd0af9 0x9e43774bdb821e 0x2ed65da86508ddf)) (q (w 0x2f7633184930ce9 0x2f7e33e84890cc5 0x2f862c584890afd 0x24d62bf89350cd1) (w 0x1f84329805f0a75 0x24d25f1c6790a76 0x1c043898b9b0912 0x281c4bf470197be))) (q (q (w 0x19ac244869e926b 0x2f7e28c89e89737 0x2f963308b670999 0x2725f3c6fb0c31) (w 0xbf204ec105070a 0x2e7c5ce4be983c6 0x18043ad8652973b 0x2fb6036872697d7)) (q (w 0x2faa5f7c4370d99 0x25ac5e54beb92d6 0x1a54260860c9797 0x2dfe09f8b7e97e3) (w 0x10ac47989ad1475 0x2fce168836a91e7 0x1a925fac0270fbd 0x1a6a4e6c9cd1706)))) (q (q (q (w 0x1b5a5c1cb9f173a 0x2e7e02d8b9d83a2 0x69c0d983490829 0x6ce2438a0c834f) (w 0x2fde139806d1505 0x288a5fcc2e517d1 0x288e5fc830105c2 0x2fe630484870c21)) (q (w 0x16c29d80e50a5d 0x212a5fdc10f0216 0x2a0a51ec13d147a 0xfb41e84a8384e6) (w 0x95c3ef827d1476 0x2f40994bfd841e 0x24d45174bff8176 0x121c34749358b82))) (q (q (w 0x221449a4c01890a 0x301624686a29807 0x301e2a184850a89 0x30263508a070d39) (w 0x302e30981850d35 0x2d3259bc13d166d 0x1a425a6c27d13a6 0x28da600cc01180a)) (q (w 0x302434f4a378406 0x302660084de980b 0x1a7a606c9cd09bd 0x197a607c69d090a) (w 0x12343464b5796ae 0x1972609c69d1823 0x1f2a60ac657091a 0x293a3e5c06d000e))))) (q (q (q (q (w 0x293e0068141000e 0x204a1e5c3cb1375 0x130c329481385ce 0x5ac17f4c178c02) (w 0x204a60cc2551082 0x298409749899312 0x1ebc18a883104f2 0x2fcc20988d50ff2)) (q (w 0x83c159804f087a 0xc0a46ac2d514b6 0x306e16a8a5b0346 0x3076008812d13a9) (w 0x7c260fc7690a4d 0x2cd426f4c21835e 0x34c1c082269847 0x89e05c8a390736))) (q (q (w 0xc121c0c4b70d7d 0x18c1754a299452 0xc0418287eb03d2 0x210410d89e880c7) (w 0x1a5423489628437 0x1d6c2c04c258d3a 0xfb424148099012 0x10c410788b5146e)) (q (w 0x63407687e8984f 0x2fa61688be89853 0x15fa615c7850cf1 0x137a616c5830926) (w 0xfb44c84c2f9706 0x121c34c4c3184b6 0x2b5c09c8bf69867 0xf209cc27904fa)))) (q (q (q (w 0x1cba01ec079067e 0xb9439e4c3586d2 0x151402f865e8e7b 0x2a7e54f8542986f) (w 0x21200fc01f00e9 0x6dc3544075846a 0x8d60f48972810b 0x2e421ddc3bb15c5)) (q (w 0x110c5bf46a985aa 0x262609f898892e7 0x2af251ac08b1469 0x12242504abd892e) (w 0x5ce14581728943 0xe3a41cc2031071 0xffc3f8438f89ba 0x287e1158a1e8fe3))) (q (q (w 0x1e1a520c13f1481 0x12ec3e147878916 0x2566260895895c7 0x2b3a4afc11d12bd) (w 0x12fc42b4acf823a 0x218e249886290af 0x25aa094c12903e9 0x1ec44e441f5877e)) (q (w 0x272609e8a3e92d7 0x3092063c119018d 0x12ec18c4a3f890e 0x9be275826e8633) (w 0x24da5bfc3c908b9 0x125c5714937876e 0x2546249895095c7 0x28fa3b1c2730ec5)))))) (q (q (q (q (q (w 0xedc18c494f929e 0x1a7c4a7868c8633 0x253e6008b4e876f 0x2f4a51fc1a90f5d) (w 0xf0c2894b4f80da 0x261445c897e9723 0xb8c5d28a189173 0x17c2448538974b)) (q (w 0x15125dacbb5186e 0x28ba5e9c5390912 0x2e743354bd797ae 0x2e7434c4c258cd2) (w 0x2f4c61284890d3e 0x6625e9c713176a 0x7a44ec4c258346 0x2ace1398ab293b3))) (q (q (w 0x256415080df0b09 0x30e602f83ba986f 0x30ee29784c30a75 0x117261ec43717a5) (w 0x9cc4d84c3f862a 0x1ea651287a89883 0x310e47784330691 0x1632622cb37083d)) (q (w 0x3b40984c4781be 0x31263f482b11262 0x2f3a52ec20d14b9 0x4642934c4b920a) (w 0x19fc5dd858c989b 0xb3c5174bbb8a8e 0xb3c4bf4c4f85a2 0xb845174c5185a2)))) (q (q (q (w 0x313262ac88518a7 0x3072405c80b0226 0x5040368007001a 0x6ac1678bd9183b) (w 0x1c0088a22989b 0x12a2511c2eb13d2 0x8cc28c884107d2 0x6dc20f8a23044a)) (q (w 0x2f642838c4d0356 0x315e625827d060a 0x89411987f10951 0xfdc10d47f184fa) (w 0x2f6462b87f113ae 0x9f42838305189a 0x28a25ecc1b71896 0x2f6418082d51566))) (q (q (w 0x312e08a8a8a9453 0xb541738a291171 0x33c5ec8ab30602 0x28fc5268a989453) (w 0x315e4c582af0846 0xc0c62b8bbd179d 0x2f645598a2904f2 0xb5417388b898b3)) (q (w 0x2acc514827918b2 0x2612514c0cf17b2 0x2da41b68bd50e5e 0x1cfc4bf83b1130e) (w 0x261a62ccab30dde 0x61462dc2a301be 0x1bbc62c85a698bb 0x2f645598a290e7e))))) (q (q (q (q (w 0x27a40b58a4e9453 0x141c18282d505ce 0x2f645598a2904fa 0x296c0d18a829453) (w 0x259c4c24bd9841e 0x1b8c3044c5996d6 0x184430683a38746 0x1ea42b646e38c06)) (q (w 0x137c25b86710d4e 0x317e41186a08f53 0x30bc21886e30f52 0xc0412e827b17b2) (w 0x1b5a630ca290606 0x19a45f78bb5976a 0x2fbe36684310e26 0x122434c84371769))) (q (q (w 0x1b34218871317de 0x1f9c6308bd703c6 0xc0c5ec81c904e6 0x137a389ca290602) (w 0x2e0c13981e517ae 0x10a447983010606 0x28a40db87e70e26 0x1f9e6138a428e27)) (q (w 0x6dc51482fb185e 0x276461e4a438e26 0xb843804bb58d9a 0x290c5da8bd997ae) (w 0x1c4c17d87e70356 0x1802521c1b71452 0x180c29786091872 0x25864b0862e976b)))) (q (q (q (w 0x2fbe21886cd12cd 0x151c3498c390cc1 0x27645da8bef0ce2 0x1f9c52184310866) (w 0x6dc514871305f6 0x1f9c4ec8bb518be 0x10cc0db871305f6 0x28a452184310d9a)) (q (w 0x30f6103806c97df 0x290c2188bef1082 0x28a40db82fb0356 0xb445414a438e26) (w 0xc146178bef841e 0x317e51487131486 0x317c5eb82e50e01 0xc145f782790f9a))) (q (q (w 0x317e51487131486 0x1b3430183a30c21 0x2fbc13d825d0f52 0x1b343898a43060a) (w 0xe8e5148c5f0862 0xe8c35088230c19 0x2fbc62f84310d9a 0x1c4c5148a43060a)) (q (w 0x6ac5ec8c2e8747 0x23cc2148713060a 0x6dc51483a30dde 0x1bbc4798c2e8c07) (w 0x28a41d18429036e 0x2f5c39e87008e27 0x10a430182730e26 0x28a41d186ef11e6)))))))) (q (q (q (q (q (q (q (w 0x17fc37b43a3836e 0x256431f86f68c07 0xaec0db843d0c06 0x1714302460385aa) (w 0x180402f860b0b8b 0x2e1430247018a5e 0x10dc4ec87008e27 0x212c0f982d50c06)) (q (w 0x9e4180830502d6 0x30dc33b46038746 0x180c380c9590e8e 0x5ac42581f305d2) (w 0xc0415d82d5060a 0x2f52301c3a304f2 0xb5452d83030346 0x180c59d87a99566))) (q (q (w 0x2f4a411c3a31452 0x1b345eb843703c6 0x1ea455983031046 0x208e51483a30c06) (w 0x261453d8c5d16d1 0xaec17382e90d52 0x2acc30187a91046 0x194a301ca290746)) (q (w 0x198c33e86750722 0x1b3426f8bbf0986 0x9640508173176a 0x9e44ec830502d6) (w 0x180c218843311aa 0xe460db83a31452 0x19f2354c6cd0dc5 0x2efc26186630942)))) (q (q (q (w 0x7c44098467120e 0x78c5cc44a1836e 0x97413d86a90942 0x235455983010606) (w 0x28a430184310866 0x12861c881b70746 0x2e2c03687d308bd 0x28a41c884a105ce)) (q (w 0x2e1a1c8c3a31566 0xe4439f86ef135a 0xe4651483a31566 0x6421d1c9cd179d) (w 0xe441d184a1886a 0x180e21c81908747 0x35a354c1130b05 0x1d8c45a46e393d6))) (q (q (w 0x143c51d87638906 0x2e0a411c20f0322 0x64426f88f3886a 0xe8c36683911046) (w 0xe8e1c881910872 0xc040ee81d918a5 0xb943834823860a 0x13f662c84fc8e0f)) (q (w 0x28ec2178a3d1081 0x241e21483d1041e 0x30224accb310a81 0x8d44ac4a29939a) (w 0x31425149598392 0x316063810f00e6 0x1cc24f80c90939 0xf4451b848280e7))))) (q (q (q (q (w 0x1f9c18240c9841e 0x83c0648bf31506 0xfcc03940c9929e 0x127619188ac80e7) (w 0x28a451d820f0ec5 0x326064843507a2 0x1d8e4f4816b0435 0x7640ee81b709f9)) (q (w 0x3246008c2e89fb 0x22b60648c2e8fcf 0x28b44a7c8ff0321 0x160c18082bb05c2) (w 0x106424386090ef6 0xc14243868b0392 0x2e0c45684870d26 0x28443849e98192))) (q (q (w 0x150412b86790ace 0x13f40ef820716b6 0x13f634684870c1a 0x64447f82bb0601) (w 0x183434a81c909fa 0xe8c4f483051706 0xa9227ec7e70192 0x16b433a80e70102)) (q (w 0x10c28b84f30c72 0x6449e840b078a 0x16b422386d70372 0x121c20c81850c72) (w 0x18243458a2d0322 0x72445684870d26 0x9cc3f380c91706 0x1dec2c1404389fa)))) (q (q (q (w 0x10641818ab105ca 0x121c34986090d16 0x9cc0648043115a 0x1a32021c4fd04f2) (w 0x3245c180430d7e 0x18443bd858a8087 0x1a9c34f86990832 0xaec0e4894e8103)) (q (w 0x184418083051046 0x28c455d819081cf 0x22142a283030392 0x9cc13c8a2f05ca) (w 0x184434c808101ce 0x10e0648b830086 0x20660080c91845 0x18c3f587cf05d5))) (q (q (w 0x128a031c4350602 0x1bc435f40c7818e 0x1cba152c60901cf 0x132a205c2a1111e) (w 0x128e2c182c5096e 0x19d425184670815 0x121c2c182c50ebe 0x20415284b712ce)) (q (w 0x121c415440b8192 0x1a4a205c40b0d1a 0x39e064840b01ce 0x102e0508119021d) (w 0x5ac0f482590a5e 0x128e2a98985174e 0x14f227ec48712cd 0x5ac0f482590816)))))) (q (q (q (q (q (w 0x158c32b8ab100ca 0xb840c884a309fa 0x58a28bc3050602 0x9640b5875f8f72) (w 0x4644ac47e78172 0x145c11a85670a82 0xc143f582e10fce 0x27211ac1910602)) (q (w 0x17c08c88a70faa 0x2214181853d035a 0x158c32b8ab105ca 0x64421982a509fa) (w 0x10d413c827b04e6 0xe0430642a58746 0x39c11a82a50d1a 0x20421a83a30866))) (q (q (w 0x151a11ac0c90086 0x7a42b682590816 0x1942e087e702d6 0xc0418287eb05c2) (w 0x72402f80c6854b 0xb9444283030a8e 0x9ec13c8bf70ada 0x198424382a504ba)) (q (w 0x8d43508693144a 0x20421a84330322 0x31e02183a301ce 0x32430884b71811) (w 0x1bea073c0c70d4e 0x9ec2b5867d0226 0x197c308858b00c6 0x39c21a81910866)))) (q (q (q (w 0x18e06380c90086 0x15ac2a281191661 0x72451787e703d2 0xc0418287eb05c2) (w 0x46453e867c846b 0x2fdc2b588850a8a 0x18c11a827b04f2 0x10d421981910cbe)) (q (w 0x10c063861101ce 0x19ea021c3a30192 0x301c5ab8697170a 0x183a031cc0d090a) (w 0x12146038697173a 0x31e21b89691846 0x4e2064c279166d 0x2ec2418a4b15b2))) (q (q (w 0x28f451b8c27017a 0x10c4107843917fa 0x14bc389860081cf 0x74435641398c16) (w 0xfbc1958366846b 0xc1420f815902ea 0xe063fd897e854b 0xc140d582a513b2)) (q (w 0x10dc4e68301059e 0xe8c0218431079e 0x23fc5c081bc8817 0x15a4089858889fb) (w 0x10dc5e587fb0a2f 0x89450f8a390142 0x102c59a819105d6 0xe8c18083050356))))) (q (q (q (q (w 0x10dc031440b8086 0x24d2031c0430862 0x9e41398063176e 0x31c60240638816) (w 0x2a1427b8984818f 0x7240f1871394f6 0x1c743eb89be8fab 0x145c084867a8faf)) (q (w 0xf402b87150b12 0x6c43eb80a1017a 0x1f5418182bb0ee2 0x64413c827b04e6) (w 0x228c1514715886e 0x302c2e080db03c6 0x31c38a86130b1a 0x2cd413c82730086))) (q (q (w 0x18c0c883a30816 0x1802031c0430862 0x13dc2ad40c79596 0x31c5e581130aca) (w 0x31c27e8576818f 0x95c0a180a1086e 0xbac1038b5b0a32 0xc1415d81c90356)) (q (w 0x6442188b830602 0x25a45458ab6818f 0x44c08442079016 0x4262bb85530c0a) (w 0x15c0848a890221 0x1f5c05080bd007a 0x1f5418187710362 0x64413c827b04e6)))) (q (q (q (w 0x9ec21b82070213 0x10c40738191018e 0x10e402183a300c6 0x121443340638086) (w 0x1454290851b040f 0xbae1d7837b1142 0x15b42a38119100d 0x36407682eb0cc2)) (q (w 0x6b40d18a5d013a 0x9e413988c303e2 0xb4c21883010606 0xc0413982791806) (w 0xe8c07382d3086e 0x1fea175c0630086 0x81c305440b896e 0x102c34b42078c1e))) (q (q (w 0x81e4b482070dae 0x81c50381d10a85 0x2e742a342078322 0x81c205c69b0c26) (w 0x64421b8969180a 0x10c218804305d6 0xc041708a22840f 0xe0227bc8850192)) (q (w 0x81c44284f704e6 0x18c0218b350192 0xebc42d420785d6 0xe5a1c0c3ef072a) (w 0x9641c083eb08b6 0x107c0ac884b02ea 0x17143004381860a 0x256c19043958c16))))))) (q (q (q (q (q (q (w 0x2b5c4c8824f09ef 0x2ec5c7809c89fb 0x116c61845c58142 0x13f41f585c50742) (w 0xbec0f881ad075e 0x10dc4b4827b04e6 0x1b5c53d44fd84f2 0x235c19045c585ca)) (q (w 0x13de38e84f68e2b 0xe542e284fd0605 0x9e421b896904e6 0x10c21883a30702) (w 0x2a4429d43958322 0x252c5d581d10a7e 0x10c2188437072a 0x10dc4b4840b0322))) (q (q (w 0xe560c880430862 0x102e18181c91575 0x1a545b5854105ca 0x9cc13c83950c1a) (w 0x10c21881910702 0x72438943818746 0x2214180830505c2 0x2a145488986872b)) (q (w 0x26145b585c114f6 0x221421b839504e6 0x81c218838113b2 0x18c02182eb0322) (w 0x1fa2031c0430872 0xc0c0d1880701b2 0x15ac5178c4f0232 0xa94139827b04f2)))) (q (q (q (w 0x313a103c65f0a8a 0x10dc1038bc713b2 0x432103c431079e 0x16c2b580e50232) (w 0x1844622854504f6 0x10c2ed867d040e 0x89a152c0630746 0x44c2b5822784f6)) (q (w 0x10dc32f80650d9e 0x10c33e86110b16 0x2f1c62a80630746 0xe8c10380c9054a) (w 0x32603185db0086 0x151406384370211 0x10c434c8611173e 0x39c03185db0d3e))) (q (q (w 0x31541d180430192 0x2e7c2a28bc713b2 0x10c407386990c22 0x10c1d185db0192) (w 0x10c21c80630d3e 0x18e13989288087 0x162430789fb0d2d 0x3262168660818f)) (q (w 0x202073c1c9127d 0x25a2040c0430856 0x1fcc42d4109885a 0x16c0838c1e840f) (w 0x2b9c5fd8ab71516 0x89c1b2880b1776 0x10c48384290322 0x120a152c3a30102))))) (q (q (q (q (w 0x29ec4c3885703e6 0xa9439e8063130a 0x241c1e881910dde 0x10ac02180810852) (w 0x10e021842f0086 0x3104180827918ad 0x20602182d50606 0x10cc152cc1b0331)) (q (w 0x296c46a82b3009e 0x10c16a8081041e 0x29045598bd48103 0xa92175c2d50f42) (w 0x83c52d82b3009e 0xb5404082eb0852 0x310415740818086 0x20421a82d50606))) (q (q (w 0x212c5ea42a58086 0xf4446981c50316 0xa9421a820f14b6 0x10c16a8081085e) (w 0x2045bd8c088103 0x2ac448b897e854b 0x2acc1808279130a 0x10c15289890102)) (q (w 0xe063b1830485d7 0xb8c1c082791171 0x3004152898905d6 0x2102152c0810086) (w 0x1ecc37c42eb913a 0x117422f8315049e 0x93c22c839a8703 0x1844039860c872b)))) (q (q (q (w 0x292c036845e80e7 0x1cc29743a39026 0x1ce54585531296 0x195c3b088070a79) (w 0x312039c96900e6 0x154c4a5852f07e6 0x25a4308860d0c12 0x13f64b48a8a818b)) (q (w 0x2ada062c433018a 0x15dc4c2811303d2 0x2ac22e2c7010aa6 0x2a2415045db890e) (w 0x1f9c0f985c48d9f 0x1fac15d82e905d6 0x6441c88301060a 0x17160218ab30102))) (q (q (w 0xe5423283150ded 0xf4421e85c50702 0x10c15281910722 0x7a45998a848703) (w 0xc0417481c9018a 0x10cc18287eb0fce 0xe440218ab30702 0x2da2062c0810322)) (q (w 0x7a41caca790226 0x136c36745c59016 0x7cc25185c5018a 0xaec17482eb0fce) (w 0x2acc18083050fd6 0xe441c084330086 0x221a062c0810322 0x26145b487cb01b6)))))) (q (q (q (q (q (w 0x1ce0c8807303c6 0xe5640581e30729 0x13f45e381e30bb5 0xec41ca807317f2) (w 0x2acc18183a308ce 0x9e413d83810866 0x2040c882a5018a 0x1944fb40738086)) (q (w 0x2614152ca7916d2 0x1cc17482e7150a 0x10cc062827b04f2 0x10c0c88ab30702) (w 0x77418240738102 0x2ac435f8a2e818b 0x2acc38489db16f2 0xe8e02e85448703))) (q (q (w 0xe02251c0df126d 0x10c03984350102 0xe062168a8480e7 0xaec1748a890545) (w 0x19436b81c90606 0x26140c2842d150a 0x2acc39f8b7914f6 0x10c0c884290dde)) (q (w 0x1cc21780730102 0xabc13c87a880e7 0x2acc16a83030602 0x4344ba81ba8103) (w 0x2b8227ec969030a 0x27644c285c585ce 0x10dc55984310272 0x202c27e8ae68273)))) (q (q (q (w 0x6441c88139044e 0x1cc21b84310102 0xa9454244fd8086 0x89c27e89d90b8a) (w 0xe4421b81390762 0x10c455980810322 0x1cc21c804300e6 0x202209cc0730856)) (q (w 0x71440242278142 0x268451d8483116a 0xa9656b820f0a1e 0x20641e888390905) (w 0x1af43ef4391841e 0x28ec58c44fd841e 0x2be22edcad70266 0xb7459246bd87a2))) (q (q (w 0x267c45a46d7856a 0xb740258b0b02aa 0x64c52d82b905b2 0x3a43104701841e) (w 0x1b5c0c68b2481d3 0xacc106812e8daf 0x12ec3294713856a 0x2e405847618cba)) (q (w 0x180435986528163 0x1dc621987468ec7 0x1ea62cb84c30b55 0x2c3a3e5c4c30c39) (w 0xdc423047d5886a 0x3b438087d48fcf 0x1f2e3e585fa8fd3 0x30023fdc78f0545))))) (q (q (q (q (w 0x283c31048238fca 0x1192415c61f0c4a 0x2c3a418c2111062 0x177438948398852) (w 0x1c4e049884c8bbb 0x176a425c2c10545 0x2ce429e43918722 0x215e0478a20909b)) (q (w 0xefe1dc83bf0ca5 0x19fa442ca3b14c1 0x11b41df48878772 0xefa447c74d017a) (w 0x10b41df489d8866 0x228e1dc85aa9143 0x1f9a456c3b90cf1 0x22741e847e788ea))) (q (q (w 0x3c3f986f4913b 0x1d3405d88a3077e 0x1f1a44ec89d111e 0xdc41cd48b988e2) (w 0x1c7447fc6f511af 0x119244ec74d113a 0xf42483c21106ea 0x22741df49298866)) (q (w 0x4c1b9839a913b 0xee433d43738f66 0x24f61dc8676926b 0x1d3405d8373077d) (w 0x1be21b9c88f1146 0xefc44d8373001e 0x221a447c89d0e9a 0x22b43ab888f11b2)))) (q (q (q (w 0x223e49e889d126a 0x295c4a7c34d0de9 0xdcc007888f0f8e 0x22743a683bf1136) (w 0x20921b9c3bf0866 0xc441cb48258786 0x4c451488f862a 0x23dc1b3489d801e)) (q (w 0xefc21683729147 0x4cc5ff889e86e7 0x10dc1b9489f879e 0xee42f54373877e) (w 0x273c3e3437386e6 0x2276004889c8773 0x24f445088d91159 0x1be444389350eae))) (q (q (w 0x22743a683bf1136 0x1b8a443c3bf0866 0x99453b87b102e6 0x1ec61b9825d04d6) (w 0x91a450c3290df1 0xf4423181f30f62 0xe141c180a110c2 0x1bd447f87bf06e2)) (q (w 0xefc26e835d06ae 0x221c3ab889d06e6 0xdce1df84330e9a 0x1f1a231ca570f8d) (w 0x1bd41be838310c2 0x1d5e1ad84dd86ae 0x1d341df889d06e6 0xefe196839886e7)))))))))) (q (q (q (q (q (q (w 0x12ac0bc829308bd 0x1aac1b8883a8527 0x1ec619c83968e9b 0x250a3dfc6430641) (w 0x221e18b83150026 0x1be244ec2bb05e5 0x122c2f848ad91ca 0x23fe1b984de91b3)) (q (w 0x1a823c6c78d0bc1 0x19fa49ac4e709c2 0x24f634d8661126e 0x19da4accc470cfd) (w 0x200c2bb495b9856 0x259e30286010c16 0x18a249ec9591279 0x188c2bc86211602))) (q (q (w 0x20261b9880892eb 0x273e27084e30d3d 0x149a113c2270735 0x14ea4edc11d022e) (w 0xdcc359810f00ba 0x2112359c3730ec6 0x122c506476386e6 0x197c243865693d3)) (q (w 0x27ee1b4876293ef 0x281e2f084950c3d 0x283250fc3730ff9 0xb0c5f24a21892a) (w 0xb8443d4a238c32 0x25d607189749453 0x1552516c1170b01 0x1522518c5790226)))) (q (q (q (w 0xdcc4324a3d8236 0x29065c684de90cb 0x256633f8959126d 0x29061b989cf1481) (w 0x256e30e82c312b5 0x197c2f3848b10cd 0x236646c86989487 0x185a52bc3730272)) (q (w 0x30d441d4a5d8236 0x1cbe397858494ef 0x1d2a541c3690b7d 0x25c432c842f0ed2) (w 0x2a2a4b8c6610afa 0x22342c28065022e 0x24dc3104a9186e6 0x1da65448768956f))) (q (q (w 0x10ac56bc8cd1075 0x26d414c86f101ca 0x1da42c04ad986e6 0x10bc3a58ad90cee) (w 0x1da44ac869a8ed3 0x1da61ee842912e2 0x81a37fc6ff08c1 0x27ec42d43c18782)) (q (w 0x23ea4acc3d10fe6 0xdcc1ea43ff87fe 0x23ee4e78a2287ab 0x25c61d789fb0e29) (w 0xdcc301ca910c05 0x2adc14c86f112e2 0xa6437880e511f6 0x121c30f48fb8ed2))))) (q (q (q (q (w 0x23ec4ac49718c4e 0x1da44ad82990de2 0xdcc4e784de91f7 0x25663b482990de2) (w 0xebc548c8c90e29 0x1c0c1a2877b1682 0x295c36a8bc10832 0xa64378813912b2)) (q (w 0xdcc47d8769139e 0x273c09c8a408ef7 0x1bc447d877b06e6 0x160a3bdc7690532) (w 0x26d4218883b186a 0xdcc3bd8959090e 0x2906218868c91f7 0x16b431c868104dd))) (q (q (w 0x10c407183370c3e 0x23ec52082990de2 0x1da43bd8959090e 0x23ee218861e84df) (w 0x2564243826f0586 0x39437f426f8ef6 0x132c161846713f6 0x1bc413786270586)) (q (w 0x9be3b489cf0532 0x1e6237fc3750429 0x1b544ac4a4183a2 0x1da44e781390862) (w 0x9be1b9826f0ef6 0x10c433a848712b1 0x9be3bd826f0cfa 0x1dee1d789d1094d)))) (q (q (q (w 0x180c14c86f11445 0x1da44da843112ea 0x10e4475460386e6 0xcac4acc455095e) (w 0x1dec071871507f2 0x9bc3018975875e 0x195c24a85e68c07 0x1a2c24a85f09447)) (q (w 0x119404585ba94af 0x2b5a2ddc39b13e2 0xa6437889b501ca 0xcf43f74ab786e6) (w 0x1bc455b80e30fdf 0x180e13786030532 0x39407188cd0f61 0x180c16182c50af2))) (q (q (w 0x180e1b982990de2 0x188a466c2831471 0x180c51cc4e309ca 0xf843f946038ed2) (w 0x115447543e18706 0x2b5e1fc832b14d2 0xf8613783e10765 0x38c3bd8ad70e29)) (q (w 0x9bc21c83e1075e 0x117c14386fe87c3 0x2b5e43684ab08ba 0x2adc07189fb0b75) (w 0x9bc14c86f107a2 0x174c3e34ad987c2 0x2ade1f08ab695c3 0x269c0d382e50139)))))) (q (q (q (w 0x115405f800301ea 0x9f4147839706ea 0x38c53483390dc2 0x2b645708473156e) (w 0x9bc30187690532 0x12542f9409d87c2 0x1f244db40f58d1a 0x125429641a7851a)) (q (w 0x1da4218895a8c07 0x1fb43e347c9813a 0x138c14c86f1136a 0x187416187690cf2) (w 0x1f26137809d0f92 0x14ec12e81d70a45 0xebc07189bf14d2 0x1da433c826f0f92))) (q (q (w 0x75e04e861d0586 0xa6437887970b01 0x9240a684a08a47 0x17ac24a876f0cee) (w 0x29a44eb80a104ba 0x148c071833d0dc2 0xf8433a8ae108ce 0x19e427182990de2)) (w 0x9bc0eb8769013a 0x9d86e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(14,117660227911766),(15,11275460745),(26,6789163011584847675537),(30,53198934853679317580349574),(33,9298276011972355948638),(36,792727552393306248),(38,1035927975893524519),(40,914334090999971996),(42,53199082445646305766228104),(49,106115154485405),(53,113261375783055),(54,98968060395688),(57,9150620994589386866782),(58,134700644655253),(63,282270278373146871828672757766),(64,76473708756678421620678839),(65,7822248248550802792584),(66,1080969473349263407),(68,6936818046012461760659),(78,76171292721728643451035707),(88,6752197464743073595478),(98,106115221545129),(99,73148646000666862127300655),(100,138554639351886),(103,136355683942519),(112,14942272563556993163270),(113,13423362205),(115,97317986623502),(116,128655746359360),(120,12483526811),(121,105558351282222),(122,1080990366620901488),(132,132500815208463),(148,2028404386284037923462673126735878),(149,1139528365952344150),(150,873790146729820294),(151,873792345753075846),(152,873796743799586950),(153,124804368777350),(154,14905419600110310195234),(155,873791246241448070),(156,1116998822741934174),(160,107214464712872),(164,136905573802137),(169,16949685320931284596141119062757670946),(176,819750800968704134),(177,1035923583082487942),(183,623997044361407791257462669479),(185,12953395353),(188,16712106153),(192,2170465435547780508135207559380998),(195,4722929468560415916061),(196,10994736881380184383498),(200,11677712430),(204,1053937981860438154),(205,1053944578930204810),(206,1053944579064422538),(208,16616688737389691836617105506075492358),(211,16711688361),(217,4722911477255342088271),(247,8855301948225745174700),(250,43433863675926),(252,75264635322574957832405161),(255,11289920813158069854226),(256,5756032717176168636448),(259,1135043461848514770),(266,837769598330101906),(267,1089973376620331187),(268,1089971177462849682),(269,599232499111769452597506064552),(271,37178785752499914044407826),(275,7933045793385070682144),(282,62125561430033),(284,20273039378020927273554197639621591080),(285,1139547611298930882),(286,4390680905253208326191),(288,117660630597718),(289,1089998668676251814),(304,950361788171845811),(308,851243555451494426),(310,4722659249284574347289),(324,136905506594969),(328,136904701190297),(329,75264635376617603538010264),(334,623997044361407791257462661287),(338,9298276039460415529135),(343,626472622208523650349258932401),(373,8486331036855090684078),(396,284756435538791074326567403526),(410,73148498557349453742325960),(417,833234654902616093),(419,76473708734147778764562586),(420,13826089098),(422,1139547611030405333),(425,43435675926542),(426,14430126287),(428,116562125668497),(433,132505379815569),(437,8966176069101918019757),(439,1094478076094898330),(441,95),(443,133055269994707),(444,117661972979858),(445,133055135768722),(448,1085466477786890318),(455,535976189177888782),(456,5111781311830436381587432015020166),(458,58337312421501896609693729),(465,1116971880478793743),(474,63228026216522),(475,623996742129952889802278699058),(476,75264487744112172801319112),(477,56630687948814),(478,47830903496718),(479,968389382095683719),(480,1135043461848383587),(482,194621209362531),(483,118211795427475),(485,9335151511563211866289),(486,134705611301043),(487,16242262243),(488,15705358563),(490,563008783400976463),(492,1139547610560651458),(493,139104060121269),(494,16174825629),(506,563017031416160363),(510,1135044011537342665),(511,136905372393641),(515,563012083009732682),(517,7121289948009664471057),(525,1121523314298642585),(526,2535600817311215543840439949131810),(527,8855306451275415355536),(531,626472622208523650349258932396),(545,139104932995265),(549,131957099815024),(550,36876591452328371157786706),(552,75262421222333824683884594),(561,9298280542513844240584),(564,9298249016208954138736),(565,116009685147786),(566,118211392749703),(576,9298262511619103187123),(577,9298276039463032750258),(588,123314861355260900778098742),(590,14428987415),(593,481935193209790493),(612,9039481125597648617532),(622,1121528263040688322),(630,869296994879168658),(631,833236304170287152),(632,62266542601593933043187744),(633,14942159955973048975366),(634,15089733908562725388294),(635,127008023150742),(637,118479158076802384079274038),(638,73450729886136376067539078),(639,601695383127017796403838025776),(640,139104933011640),(641,3219811),(643,136902151209143),(645,846779546028187787),(646,80273610948675),(647,1859759),(648,132504104689837),(649,1035908187906162790),(650,1089951383434608754),(651,1089956881932107809),(652,103916131229862),(653,1080944184179867760),(654,702641815480746012),(655,1116972981198831736),(656,1053922586415644778),(660,40377896820013243709394736621514317862),(661,680108418677530674),(678,684627416971264024),(696,9334921798841869369497),(697,9187564044322335940742),(711,783706608773414958),(713,819735405792378934),(715,837749804301860922),(716,864771402066083904),(718,47832447057946),(719,13623844923),(721,927821796849270862),(723,963869287847886934),(725,80273610948698),(727,517963990765625370),(729,481941791085092943),(731,576525630670880859),(733,75264598406562216347771066),(735,68725584314397),(736,1135006073687965820),(738,139101174341777),(739,1135044011536949432),(741,1121523863249158325),(742,138550679920694),(745,16712106185),(746,1139544862318100653),(747,128655075270710),(749,623996742166607659126263726214),(750,58639839069354977142194310),(769,819734305005428752),(852,1035913683047555097),(853,1121529914053157077),(854,26391433527313),(855,4722659247634904252433),(856,4353895526037841174575),(857,7600896307067823063062),(858,103366643826715),(859,4722875425365424341009),(860,126456320278555),(861,576525629798441019),(862,8966171588593846730898),(863,576527830633734238),(864,409875398806208537),(865,463901001410535466),(866,623994321104969183787210891296),(867,101167352135703),(868,118210788794503),(869,12483256427),(870,136354878636151),(871,702628616106106930),(872,833236304170287136),(873,136353804632183),(874,136354878374007),(875,9334894775043940892811),(876,8965991420966902775942),(877,1425454),(878,1135043461982617785),(879,508942495175229478),(880,14430052502),(881,6789158507985086054534),(882,9003105606937009922230),(883,139104596893867),(884,1139547611231568050),(885,70376663900251),(886,963850593868234838),(887,132504104657065),(888,16912957563),(889,707150362641645626),(890,14228775106),(891,16980238530),(892,16980181186),(893,409871000759820320),(894,833230805940879382),(895,73450176591902205642440883),(896,76473524050518865519804555),(897,1117005969500332110),(898,963875885588340800),(899,106114617548957),(900,139101174358189),(901,9150548936445525671993),(902,1135024766056366199),(903,1121496924475826326),(904,7121285487298574753916),(905,116010826260627),(906,1040449725651370178),(907,869297544769192109),(908,846779546229497995),(909,6752183951195412414550),(910,14430003350),(911,1117025761380720704),(912,1116998272918937664),(913,1089988770453708864),(914,1085473625686343855),(915,1139547611231699122),(916,136352327803005),(917,117660629778465),(918,1139547611097219256),(919,70727916309040047755771963),(920,1121502420356202632),(921,139104395837518),(922,16980516942),(923,139104933011688),(924,136352327802993),(925,136902151168153),(926,132504104575133),(927,139104395731117),(928,1135039057694302232),(929,12684796050),(930,1099011914909532372),(931,15704998011),(932,106115221364872),(933,13825851438),(934,616567590699960000181830222018),(935,1089997560506671187),(936,1134992872366907451),(937,563014832325640257),(938,8486340029205837258813),(939,136903627759810),(940,12080865429),(941,50031738748950),(942,133056343752823),(943,8486470643495065673878),(944,133054732394574),(945,67076316872763),(946,544971293066723360),(947,4501487472134567878682),(948,9298244498871136305211),(949,1116994424628682904),(950,517946946456313882),(951,4722929499901061374059),(952,13893058683),(953,97309933518862),(954,869298085329977358),(955,4612235519711515328554),(956,102816753819802),(957,1121530463137579165),(958,7896039728446677811286),(959,3948067134974747598862),(960,963872585375948886),(961,4722929496602458939421),(962,68727060914236),(963,544983387358937113),(964,806209208243904534),(965,851250702679736352),(966,9150449851754151936057),(967,9150639005139001606187),(968,118210990096519),(969,4353895502947090292758),(970,463901001343385614),(972,463901001410535438),(973,4722659249284775673885),(974,531455546046693401),(975,16980131985),(976,1085473625686335657),(977,806209208243904550),(978,4353823445353052389401),(979,76170960576697540607934512),(980,837749804301860987),(981,102816282927131),(982,1121502422705299632),(983,98967590625448),(984,14430126281),(985,118211393167510),(986,116561118085184),(987,7084252354570109820987),(988,118208708395143),(989,1116998273120706712),(990,7084387452663326171179),(991,131955624050800),(992,76171514204273412018962632),(993,302093037177474007727421743159),(994,833230805940977686),(995,1121530463741853896),(997,105565599522880),(998,12953493680),(999,1080970025589129360),(1000,1135043461982617789),(1001,16645005501),(1002,16241778811),(1003,14429634705),(1004,9150454358654328406168),(1005,16174973122),(1006,1139544311555645621),(1007,1094477526070509718),(1008,508932598966394894),(1009,64682844520629929244934158),(1010,1094477526070542490),(1011,1139544310817661106),(1012,76471457997163812151713915),(1013,12953518253),(1015,9187383842609591959612),(1016,75264524470952838343073969),(1017,16309305557),(1018,819734300642893839),(1019,819750799357165583),(1020,1094498968359362743),(1021,5030616993865470451630607920750618),(1022,4501487490828413321295),(1023,549504033309311041),(1024,139104933011657),(1025,58829979639837),(1026,134702725243050),(1027,43432856993809),(1028,85765866651670),(1029,85772108693537),(1030,1040449725517127830),(1031,900821639964467334),(1032,1099011914909311159),(1033,1139544861915488429),(1034,423381797829787665),(1035,1053937981860438171),(1036,8966176068551893532811),(1037,106115221495953),(1038,1035925232752582790),(1039,85217989885977),(1040,106115422945437),(1041,74961887160654662267519095),(1042,4464630041924447559750),(1043,6604483882421530288210),(1044,136902151110809),(1045,73148646198845037142065216),(1046,1022381993579307078),(1047,47832447057934),(1048,8966153571994233585811),(1049,562999985160208413),(1050,14430126215),(1051,6825871834553210798184),(1052,16242319483),(1053,8486470663288825381058),(1054,869297544366366874),(1055,623996742240588306150480822446),(1056,8486331036855090659496),(1057,562985691509047338),(1058,549490837693284411),(1059,70377133752411),(1060,94011465785358),(1061,4501298320399321505818),(1062,69518547749551599627132960),(1063,138555177189608),(1064,136905372639443),(1065,698125018760699986),(1066,1121502422369616022),(1067,133605830647955),(1068,423370804257071129),(1069,9298276039463033012434),(1070,4722659249834531463193),(1071,5302206481),(1072,127008023134415),(1073,468430992672743503),(1074,50032745603101),(1075,563014832191529054),(1076,67076316872733),(1077,4722659247085215547417),(1078,136905573802167),(1079,576527828821663799),(1080,409860003361636369),(1081,6936818042713121456274),(1082,8633918497494601515146),(1083,562985691509030944),(1084,16913350779),(1085,136902151209141),(1086,409875398537773085),(1087,133605831123122),(1088,544983388030165042),(1089,4612194984015730270287),(1090,76171477315281164759916679),(1091,133603750527158),(1092,869297544769167533),(1093,68727597654071),(1094,58829979639867),(1095,1761475),(1096,549472143847800861),(1097,50033617772569),(1098,47830702178329),(1099,47833118097433),(1100,576525630670880827),(1101,133055337062601),(1102,851250702679736368),(1103,70730536237648054674604166),(1104,1139528917117886658),(1105,9298280542513844043920),(1106,43432655667217),(1107,133605092679827),(1108,1121528264047370440),(1109,1116992773347090489),(1110,139104463020226),(1111,55617339760076063580045335),(1112,423388394899611662),(1113,576523981403439191),(1114,1094477526137757862),(1115,9187577497389541752864),(1116,9187573055373639852232),(1117,70376932425807),(1118,6936818042707483484192),(1119,16711614581),(1120,508942495779250208),(1121,106115490046105),(1122,873792346357121158),(1123,7785075497090151047247),(1124,950326597893447754),(1125,133055337103558),(1126,1121514516997619865),(1127,132504104698001),(1128,1089999217358438601),(1129,1139544311555596466),(1130,5132051341127000919071551087108270),(1131,133605092925590),(1132,1117021362663121002),(1133,1089975025887764626),(1134,76169411027718040785748122),(1135,1058449279075721355),(1136,70729097265498520244568235),(1137,1058452027854921882),(1138,16242106569),(1139,133056410869961),(1140,136904768495769),(1141,70126220951342272520593582),(1142,8929070911221921120426),(1143,1090000867967975594),(1144,851282596369686674),(1145,138550948782203),(1146,1135044011537105097),(1147,138555177189577),(1148,16443654333),(1149,129205502001216),(1150,136904701305001),(1151,8590934134),(1152,968382784556294282),(1153,1139543762135605442),(1154,16913416315),(1155,1094498968694874259),(1156,1094492920844198035),(1157,73449401725068866288173190),(1158,139104932528309),(1159,517963990765625373),(1160,819713961355730998),(1161,16980517058),(1162,4722875425365692899360),(1163,576523981135003707),(1164,819754099772031030),(1165,423374100577263630),(1166,1094478076094881962),(1167,106114684625049),(1168,106114214731921),(1169,106115490029721),(1170,106115020071065),(1171,1099011912359174291),(1172,15436898511),(1173,7121294492848293650486),(1174,1121529913046163637),(1175,7121294495598012334134),(1176,103366643761299),(1177,127005807689782),(1178,138554572284025),(1179,58829979639834),(1180,869296444452053046),(1181,50029926785038),(1182,9298212968722586370107),(1183,91812442529806),(1184,873796744135131270),(1185,8966135548799832473746),(1186,4612194960923368357905),(1187,1040432681274695830),(1188,72542670466864250772357264),(1189,8855274904080005603375),(1190,4169256924873861890073),(1191,9335174029561080438978),(1192,3837386685927263756335),(1193,1085473625619234989),(1194,128107534688406),(1195,355810761995763729),(1196,616568195236733354881129799878),(1198,13893124253),(1199,576496490458243089),(1200,963835197752107030),(1201,36876591452328371157786674),(1202,9335174031210683580598),(1203,1053955574985883706),(1204,113259361722383),(1205,7084067686094666686493),(1206,508942496047685664),(1207,4353823444802960932889),(1208,1117019164310954048),(1209,1139543762806513837),(1210,9187573050424830738589),(1211,117659958960218),(1212,1135039056150757441),(1213,927847080649941007),(1214,8929021365024385925136),(1215,1089970077414260850),(1216,869293696008708231),(1217,58640023505268317957251218),(1218,837768498281513018),(1219,98967590600794),(1220,9335169527061300125869),(1221,9335169527061367193780),(1222,864790096045736000),(1223,58035339234529919429312576),(1224,9298276039463032791218),(1225,102816753819818),(1226,76473708734137883092770989),(1227,76473487157030168680571050),(1228,14363025554),(1229,1099011914103931026),(1230,9335151508261589835914),(1231,833262149740863630),(1232,1099011912761753775),(1233,133605092409491),(1234,968374537145409671),(1236,73146948904731627220058258),(1237,9298248963432396005392),(1238,1974499),(1239,1139547611231781052),(1240,106115422945461),(1241,9335133471323024957615),(1242,16913080476),(1243,136902151110825),(1244,1022384192871030826),(1245,9335151511563211866284),(1246,968389380820631698),(1247,14228668561),(1248,1139516821147680944),(1249,58829979639822),(1250,9335174003719671251113),(1251,35667554821614120783503385),(1252,623996742166819330510323900585),(1253,927820691297132586),(1254,138554707361915),(1255,136355549028477),(1256,1121524415823773890),(1257,9187564022332975931565),(1258,1121502422369714342),(1259,136904768495799),(1260,106115154387089),(1261,85771571175457),(1262,134704335896755),(1263,131955691208848),(1264,9298212923638247186507),(1265,1103483076057931942),(1266,8597218684474540802242),(1267,1139516820946280621),(1268,4722911477254536683575),(1269,92368641532038),(1270,136902151209113),(1271,9187532497135450030186),(1272,1121514518809747640),(1273,1121502422637977753),(1274,8892199938323725557814),(1275,1117019165250478158),(1276,423381798836453398),(1277,116006664757307),(1278,7822293282899017171112),(1279,136905506693301),(1280,927841582420713487),(1281,83019436343310),(1282,50031738748942),(1283,1035933479626268736),(1284,563017031416160364),(1285,563017031415767069),(1286,576525630670856271),(1287,576523981403512926),(1288,131957302050987),(1289,9150688559029829476539),(1290,74960522101592658407694488),(1291,1139516820879220912),(1292,869298094457921712),(1293,563016481592795165),(1294,7600761188634916823101),(1295,549497984518864975),(1296,4722848424660730241079),(1297,1035941176207663182),(1298,9298276032309361516649),(1299,1099011915244781735),(1300,136902151151773),(1301,1121530463808970936),(1302,85767947296801),(1303,1116991675178483832),(1304,864776900563173409),(1305,85772310077578),(1306,103366643605651),(1307,8633945524040772264110),(1308,131954281291901),(1309,76171477315281164759933111),(1310,702645109115854876),(1311,130304208887976),(1312,4169428061659701846030),(1313,614080525880436624665749471310),(1314,6936818046562217574567),(1315,465521978879489530049099808910),(1316,10470252679),(1317,124806650757288),(1318,842273747646120104),(1319,98967590600871),(1320,810742502202335366),(1321,7121289990348647784615),(1322,1121502422705234089),(1323,1053968768856678506),(1324,6899906535768945041562),(1325,1094478076094898346),(1326,107215268880409),(1327,103912238358635),(1328,1094477526137757831),(1329,6899911046515666509959),(1330,1094498966681591986),(1331,139098623983754),(1332,16711753912),(1333,842270998262898835),(1334,968375087236792467),(1335,1121528811319910569),(1336,136904701386921),(1337,1121521114201645228),(1338,1139513522210095258),(1339,4665486585323836192558971600986141),(1340,810742502202212376),(1341,1053941280395296874),(1342,409871000759697425),(1343,846779546028318867),(1344,139104932503705),(1345,116006866083869),(1346,927840490828922958),(1347,8486430115490425069607),(1348,10469466139),(1349,702613222875987982),(1350,26391433494545),(1351,1139547611231748280),(1352,571993285734943225978613882954),(1353,34760565381070958293868591),(1354,8486186877130685808666),(1355,136905372475561),(1356,1139516821147631786),(1357,1139544861982597307),(1358,16174006318),(1359,8929151952371149299727),(1360,128655343706227),(1361,133056343490679),(1362,117657945169943),(1363,517946396499173398),(1364,8633913996085943459883),(1365,837755298705260571),(1366,117659959230487),(1367,810742502202146832),(1368,1035926881885814886),(1369,139101174423733),(1370,409853406761689105),(1372,9150620988537844391975),(1373,481917598943272977),(1374,47832514355238),(1375,4722875425365692973103),(1376,463918595677175822),(1377,36574359938862522055385113),(1378,576496490458316825),(1379,47832514355250),(1380,7932973744041330139274),(1381,43433930907686),(1382,423374101047066638),(1383,423374102255026193),(1384,133055269232695),(1385,136355549028417),(1386,106115489980561),(1387,75264635376617605081604282),(1389,1099011913835569335),(1390,118211594313875),(1391,124806113878154),(1392,136905574187238),(1393,4280162589091381600311),(1394,1135041808822624435),(1396,138551351009344),(1397,138552827404374),(1398,126458199982199),(1399,117659489091670),(1400,9335174031210079502548),(1401,13020405905),(1402,563012080190840849),(1403,117653516066849),(1404,1094498968627724434),(1405,7896075762190894997590),(1406,64684652625860011387723862),(1407,7896075755043331186774),(1409,4612194960923368480800),(1410,9335174031206992199852),(1411,508942495779258400),(1412,117659489140822),(1413,810742502202245275),(1414,134703127953589),(1415,16242262139),(1416,127007955222614),(1417,4464621008333423632416),(1418,128656685883470),(1419,4501523500931586908202),(1421,75263528346772307533168726),(1422,409870999954391069),(1423,72541305065481939209019424),(1424,117653515919375),(1425,9039733356865877385352),(1427,43433863757862),(1428,131951865233435),(1429,842272097908883610),(1430,846779545692635274),(1431,1053912689468366915),(1436,409860004838113297),(1438,100615380738087),(1439,453131393819343972443988688910),(1441,7600923351755667136544),(1442,117659958722583),(1443,256731570193645609),(1444,8966158054153451397289),(1445,8966081488009433268358),(1446,616566985831122729758635704488),(1447,9334921798841533825192),(1448,837769592356388891),(1449,136347495391259),(1450,463914196019839023),(1451,1117025762320244814),(1452,9335147005211651268781),(1454,76171514069136283052466355),(1455,50032141377550),(1456,117108257243272),(1457,1094478076094881946),(1458,138554572234864),(1459,8855491110951476633678),(1460,810742502202245148),(1461,1080962878159519856),(1462,9335174031211085889705),(1463,74960485185556822413262912),(1464,105561371598912),(1465,98967926169768),(1466,8929043885775195013239),(1467,126456051982451),(1470,1089999767046414422),(1471,1099011915513651410),(1473,138554170097787),(1474,58829979639825),(1475,8966135550998452994216),(1476,9150620988538381877342),(1477,1139535513248047272),(1478,136351656632410),(1480,69518621698681124309262435),(1481,9335151511563211907253),(1482,136355146326136),(1483,9039999095636131102870),(1484,1094492369276207272),(1485,1117024663345487984),(1488,8855491099955487432747),(1489,1135043457754038391),(1490,76473413397076021429518480),(1491,927843781712404495),(1492,1053968764628787306),(1493,8855364976073895190575),(1494,797195961876471822),(1495,837755296490455054),(1496,138548129783824),(1497,126452226809958),(1499,106115422855313),(1500,50029725360142),(1501,1134992877669023791),(1502,16241868923),(1505,1035927980054863896),(1506,102266796204086),(1508,6789226075723928920202),(1510,391856601444909081),(1512,8854941601973519376416),(1517,62265435517692795783741462),(1518,126458199466074),(1519,8929075414271926919334),(1520,1117010365802012700),(1521,8855364976074700480550),(1522,623994323983012574695881556028),(1523,62266763669740461387800608),(1524,869297544769151121),(1525,7600896279579227062294),(1526,76473745663672969002844328),(1528,1080992565912625264),(1530,8965959893569615552647),(1532,1117019163908300858),(1535,1022435325195247754),(1536,136355684073591),(1541,9298212957725321977899),(1543,1117025764601946224),(1544,1080990362393010288),(1545,1090003066655006832),(1546,1089997567486255182),(1547,113262180917326),(1548,69520355917831526730317998),(1550,9187347844052834156712),(1552,8855504605810728960144),(1554,1053939631262097546),(1556,869297544030822539),(1558,1035945572509343772),(1561,1117021358435156071),(1564,463918595676954641),(1565,102264246067216),(1566,1094475326778867880),(1567,134156727894211),(1568,106115422937269),(1569,1090000867967713418),(1572,480379072850341992482815058054),(1573,5755807521799892246542),(1574,9187347847351838892209),(1576,8929093430319905046642),(1581,445710404151635808928454230045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577352,get4 s2577352 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577352 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2740ebc4311279 0x2834218869a84df 0x15b408d875a87c3 0xf82250c0a10172) (w 0xfe44ac43e19746 0xe7c25083e10ef6 0xebc07187150656 0x13ac33f866104de)) (q (w 0x18a43b4809d0d42 0x29dc2c6426f813a 0x9bc250c67f136a 0x29f2137c373013a) (w 0xebc4df8547023a 0x18a433f866104de 0xda4422426f813a 0xdcc09c83e08a47))) (q (q (w 0x75c4ba86a709ce 0x19843b486a10cfe 0x12820ebc26f013a 0x24d4353426f86e6) (w 0xce44fd839687c3 0xa64378826f01c6 0x2760eb809d0cfe 0x137a0ebc1171479)) (q (w 0x121c346426f8e06 0x1da60ee89b68943 0x3123bdc05f0f31 0x6cc34940c58516) (w 0x17e20d9c69b0d4e 0x28343974797892a 0xda4113472f86e6 0x1cbe1b9872f044f)))) (q (q (q (w 0x201a3e4cc330d15 0x1cbe397853b1512 0x1fb630c811d0a6d 0x211630c84e90cbd) (w 0x24f633e84e90c39 0x1ce639c8ad30c45 0x25661b986fb0321 0x11924adc32d0d91)) (q (w 0x269e1cd89430116 0x1a7a085c3730215 0x2cc06844a18942 0xdcc35d49fb812e) (w 0xdcc26183a68d77 0x3941b98227147b 0x89c1d8809c844f 0x29de050810a844f))) (q (q (w 0x30ea53ec32b073e 0x121c47f8361100e 0xec45448a7d0cea 0x194c33e893d0df2) (w 0x89e04e8299044e 0x1e4249ec0e51479 0xda449e4791817a 0xce42918396927b)) (q (w 0xdcc261809d0df2 0x26fc091853a8a47 0x18741d683b10b02 0x48e04e82270a46) (w 0x11bc253833d0df1 0x48e04e8123044f 0xd7c291c6f90139 0x11840598214947b))))) (q (q (q (q (w 0x139c32d4a7d8736 0x139c34a4ab78cbe 0x139c33c4ad38d32 0x1bfc22e4ad98cfa) (w 0x1bfe21c83d11342 0x118453e808b017d 0x27e253ec39b106a 0x1d1c3b186531512)) (q (w 0xe7c05083730532 0x85422f83d10656 0x64453e836906ea 0xdcc5c982990dfe) (w 0x1bfe38a83d0842b 0x2b624fcc31f08ba 0x27e41b48a7d8ec6 0x28f429182150272))) (q (q (w 0xa640918747013a 0x85604e83b106e6 0x14ea37fc6ff134d 0x2e341b0872f022a) (w 0x1d1c3b186530b02 0x45400a472f8532 0xda453e872e8ec7 0x1cbe14c87470dfe)) (q (w 0x2adc569888d15b1 0x28f4291872f0272 0x27410a84750246 0x85604e83b106e6) (w 0x1942c08c4b0a75 0x1b5435d83730ca6 0x139c346452386c2 0x280c1cd46bb8d22)))) (q (q (q (w 0x2b64072893d06e6 0x10c41b089690a46 0x10a421a81910df2 0xec41b9809d042a) (w 0x25a40884523813a 0xdcc1cd80a101ca 0x2b6437c8361127a 0x64429181390852)) (q (w 0x2740918215086a 0x28c085421586e6 0xc841be83968a47 0x204c1e883f907c6) (w 0x5e456b82871496 0x8542378501094e 0x27604e82990246 0x26da091c1f907a1))) (q (q (w 0x223c04e41f983d2 0x1a9c2748628813b 0x83c41f42158e52 0x200c2bc43e39022) (w 0x2dba274c6190c42 0x28c2394c373042a 0x287433041d783ae 0xe5c1f5883a8e5f)) (q (w 0x26d41d9837d0fe6 0x22361be883a907f 0x1ee63ef87b909f9 0x24f64b480850375) (w 0x269e2c681170c51 0xf824b3c09d12cd 0xdcc5c483e1939e 0x27e60898522939f)))))) (q (q (q (q (q (w 0x14b2501c5bf0af9 0x1b250ec53d029a 0x26f2518c20b0316 0x142c4854a3d95ba) (w 0xad451882b29217 0x4361b9810c9463 0x180430589e90bbd 0x1b6443a49e98c22)) (q (w 0x57c05e87de94fb 0x13c075812e95af 0xe9256eca5b06de 0xf7441f43a586e6) (w 0x2c061d7871495cf 0xf541b483c11105 0x180430586130c1a 0x214e42982b28783))) (q (q (w 0x236650f88d909bd 0x198432c8a430cb5 0xda410a88d906e6 0x12449e48d986e6) (w 0x5f44e481ef02ee 0xb6c0c882b9001a 0x227c56e80ed05ae 0xcac22d88d915ae)) (q (w 0xdcc21c80e31602 0xad44b488488093 0x1ca445582f288b7 0x116c15d810301ae) (w 0xfbc475890101da 0x26fc19e833f010a 0xebc21c8191042a 0xdcc071832b0092)))) (q (q (q (w 0x20443e98adc88b7 0x126024845b15ae 0xf0222dc0eb0265 0x21e441f809d0092) (w 0x2d9c204404995ce 0xac21e0c6610cb2 0x102636c80eb025e 0x116a394c50b1216)) (q (w 0x3ac2d1445b81da 0x3b4204484981da 0x20fc4ba80488813 0x157c08d8b128093) (w 0xcac3c886c90bd6 0x23665c68866913f 0x227c52f837315ba 0x19fc07184390ba2))) (q (q (w 0x19f433c86770c3a 0x27402489750c0a 0x27a2024cae7107e 0x634006489f87c2) (w 0x102453e82b50ef2 0xb4c181830102e2 0x1b243b589fc8813 0x10241998171075e)) (q (w 0x227c16983030602 0xdcc1f081390872 0x20fc024809d15ce 0xdcc09c88d88667) (w 0xccc33f86770cf2 0x1260248ae707c2 0x122199c0d90219 0x184a024c83f12ea))))) (q (q (q (q (w 0xf56300860b07aa 0xf8439488851711 0x1fcc42d836907aa 0x21e4573804907a2) (w 0x10261b9809d107e 0x16c434c841d0d29 0xcdc0b284cd0996 0x2cbc071806d141a)) (q (w 0x204436a8be50366 0xb5c16d87d30906 0xf441f088790576 0x10241f18b888367) (w 0xda41ea81b307c2 0x1241e887f310b6 0x20fc04e887915ce 0x219c33f41b386e6))) (q (q (w 0x19f424386790cee 0x2b9c0d9867506e6 0x23242dd41b38092 0x182c1a2837301c6) (w 0x25521eac3d10c02 0x129c0f9825d0a56 0x131c233845f0956 0x1f92204ca230bce)) (q (w 0x168c424843d0326 0x28e42048791120e 0x10261e8866116ce 0xda4149845910a5) (w 0x1ca419688350d92 0x1fba149c37307a2 0xa4e07182930576 0x1a6c3498a210bf1)))) (q (q (q (w 0x38c204843d0526 0x1240d9809d07aa 0xa4e41f887915ce 0xcb651c89790c51) (w 0x1f94204c193025d 0x241c56e843d01fe 0xa4a20ec3d10f22 0xf54071841d065a)) (q (w 0x12404e88790366 0x1ca2149c83f15ce 0xb4c181843d1302 0x2b9c1ea892d0526) (w 0x6cc04e883f10f2 0x174a024c04907a2 0x21e4071876f08ce 0x2b9c33c84e30cee))) (q (q (w 0x20fc0d980490cfe 0x137a0d9c4350093 0x10c4024429397f2 0x184427086f10526) (w 0xa4e1b9809d0c26 0x1245738431139d 0x1076132852887ab 0x17e43538a25029a)) (q (w 0x12d45b286290d26 0x1b541f0819107aa 0x1240d98ae70862 0x2b2462443d586e6) (w 0xa5437089fd12b6 0x237c18087cf02e2 0xf5416983610606 0x6cc149804901c6))))))) (q (q (q (q (q (q (w 0xf56573883f075e 0x229c3c8845b0721 0xf5421883e301c6 0xa4c024883f075e) (w 0xe0c56d42938366 0x2e9c3cc439186fa 0x644214860d039e 0xdcc2ef85fb086a)) (q (w 0x6444a5877a87ab 0x11cc14689850e0e 0x1f6c2978ae114d2 0x18242ef83d506c2) (w 0xebc024809d0c02 0xdcc41f80e312ea 0x6ec3d583a687ab 0xe5c1b4845906e6))) (q (q (w 0xce40428969094e 0x38c1d789bf067a 0xf540d984290322 0xdcc41f80490526) (w 0x17e40e78b54874f 0x2d9433086290d26 0x64421483a7096a 0x6cc41f89750092)) (q (w 0xac21d3c3730526 0x6bc0d18415079a 0xc0c57089fd0692 0xb4c3ed81a711be) (w 0x1241ea81b3074e 0xa4c41f8975075e 0x14bc050891a8693 0x17ec1b989bf0dc2)))) (q (q (q (w 0x6445d380e3075e 0x27441f8049086a 0xcf44eb43a786e6 0x1f9440c812e879b) (w 0xf341d38add01fe 0x38c1a488a70f22 0x3fe1498049107e 0xa4e346814d0be5)) (q (w 0x5341ee836117c5 0x6cc21885d10cea 0x17ac024883f01c6 0x20642d541b381fe) (w 0x38c45387910de6 0x12407f81b30c0a 0x231a024c09d107e 0x181437f860b0e8e))) (q (q (w 0x6f207fc373075a 0x14bc02f84291296 0x10d40c8809d0c02 0x10c4304814d06e6) (w 0x3fc21a83610322 0x177c30080490df2 0x9ba07fc373013a 0x6ce1b98b15108a)) (q (w 0x432137c4e90c39 0x2c742c5434980ca 0xf364898048874f 0xf561b98acd0b09) (w 0xf545068acd0b01 0x1ce4245826f00ca 0xe7c05084390322 0x1ff21eac3730656))))) (q (q (q (q (w 0xf5433e8699172a 0xeb437c871506d2 0xdcc02483cd0366 0x12fc1a28a9087ab) (w 0xeb41ea85eb0be2 0xf561b981b30092 0x45c1b086b70a7d 0x99450685850d2a)) (q (w 0x162c401869887c7 0x13341f184e8899b 0x20521f1c6d50e72 0x28f423244cd86e6) (w 0xd8435b853a89bf 0x187433c8265022e 0x1ce41f185810cfa 0xf5437c81b3079a))) (q (q (w 0x16dc2f841b38092 0xf3439c81b30bd6 0x6ce1b983d50daa 0x195c1f98a870839) (w 0x186432f85e70cb6 0x6421e6c7390daa 0xe9a1eac373163e 0xdcc0c883d51626)) (q (w 0x19f45898678874f 0x10d40c883cd074e 0xdcc0d984310852 0x14c40428956874f) (w 0xf8e05181f487ab 0x1be40a6836107a9 0x6441e683a70c3e 0x6cc2188429086a)))) (q (q (q (w 0x15d21d3c3730092 0xf341d385eb163a 0x10c421484350322 0x276a1d3c3730366) (w 0x107602483ad137e 0x26fc2f0814d07a9 0xf341d3841d0c3e 0x10c421483ad0322)) (q (w 0xdcc02481b3086a 0x4ba0d9c0490762 0x2a6415981931492 0xe9e16a837508b2) (w 0xb544dd83cb1429 0x159425f855e879b 0x13a637c8048883b 0x2fc22c8a490565))) (q (q (w 0xfba294c2d5079a 0x5841e5833d08aa 0x14a44ad81730606 0x10ac38a839f06ea) (w 0xb5418f832b0872 0xb544398a9882c3 0xf341d384de88ab 0x1c245858a30874f)) (q (w 0xd7c21e83a702e6 0x13a40b083d10fba 0x1240d980ff05aa 0x2a6422b8a9a82c3) (w 0x14b21d3c413081a 0xccc1a343cd900e 0xe9c16a880b09be 0xdcc21a819112d2)))))) (q (q (q (q (q (w 0x63c02884148667 0x5cc18181f11842 0xb5437c83610666 0x5841d38429086a) (w 0xec402480ff0366 0x5c428040ff8092 0x6ce5258bec82c3 0x3fe024822701fd)) (q (w 0xcce02483b112cd 0xdbc52d87911189 0x241c40887d30df2 0x43e1b9810e868f) (w 0xe9e1b984bf0ff9 0x75c4df8969021d 0xe7c3a580a10172 0xf4428786f90656))) (q (q (w 0x3fc1c88049068e 0x13c52d432b8666 0x256c3dd440d86de 0x269453083210332) (w 0xb7c56e8a5b081a 0xccc10783910656 0x22c2195c0ff0092 0x17ec3028ba7022e)) (q (w 0xcac21a81910aee 0x1241d88373013a 0xcce0eb810a8323 0x1ee406c80a10172) (w 0x10c421a84130fca 0x6441958049068e 0x1e449e439181fe 0x1f7c0f780230052)))) (q (q (q (w 0x2f4530817d0e96 0xdbc56e8a5b01fa 0x10a41c882df086a 0x3fc195819116b2) (w 0x244c30640238092 0xdcc308813909ce 0x27407f80230092 0xfac5ff8b96813b)) (q (w 0x2a644ce834707a2 0xb5407f840d041e 0x3f60248023013a 0x654214843111a9) (w 0x27407e820f1532 0x89c07f80490046 0x276a011c88f0092 0x223419a404986ca))) (q (q (w 0x1a8a04ec0231076 0x17da07ec48b0922 0x3fe07e85f5090a 0x4ba0c8c8e701c5) (w 0x7be12d89a50176 0xea2088c3730221 0xdcc1c9422786e6 0xd1e1b983aa8657)) (q (w 0xd421a7c373069d 0xdcc3a9435186e6 0xe4e1b9886e8723 0x219a1d4c373122d) (w 0xdcc50743ab86e6 0x115e1b988b287d7 0x2a2a26fc3731131 0xdcc42c44e986e6))))) (q (q (q (q (w 0x14ae1b98ace8a53 0x1afa2d8c3730ffd 0xdcc54e45b786e6 0x17461b98bea8b77) (w 0x4e22e9c37312c1 0xdcc021413986e6 0x1ade1b9882a8087 0x2f6a039c37300e5)) (q (w 0x3641a3437386e6 0x1974401867a8d7f 0x1b8606e810a8d93 0x25fa37fc341044d) (w 0x1c5654b873d1452 0x17d2394c0db0219 0x17645a6874b87c6 0x1c5428b4753952e))) (q (q (w 0x31444f685690ea6 0x10bc215842d0cba 0x1c540634753952e 0x1a9421785d90852) (w 0x1a9238ac7530886 0x1c5431284e51226 0xc5c61f47158c8e 0x19c4272861a8ea7)) (q (w 0x1a4c272861e8ed7 0x193c27286168edf 0x1e460a6824a8ef7 0xef23d5caad021d) (w 0x11cc5c343bd92f6 0x139430c44738e8a 0x20b43f947458cc2 0x139434d47b989b2)))) (q (q (q (w 0x1fbe06f82a289cb 0x129c1f887b90edd 0x1dac3b7832508e2 0x1f6c3a687450d56) (w 0x1dec38a835f06b6 0x1d36050810e8d57 0x8ee23787530475 0xeca274c4e9175d)) (q (w 0x1fcc01184730e7a 0x1aac54b842d135a 0x17c211dc7150476 0x1d6c5554715868a) (w 0x16c087473d8216 0x1ff63cc86668f73 0x2caa3ffc05b0a71 0x138c2e048159616))) (q (q (w 0xa34143882b96d6 0xb5414388ec905b 0x62c2d348359382 0x27044e28835050e) (w 0x8cc5ba48358ce2 0xa3c18084ab0fd6 0x3f411b8aa30522 0xe5c1bf83208523)) (q (w 0x12ac25783f907ce 0x8dc5518ad10c8e 0x2bcc2c4483f81fa 0x47408b8543108b) (w 0x10ac34e86471182 0x8dc55184390bb2 0x20fc12e82910c4a 0x73c11e88c08523)))))))) (q (q (q (q (q (q (q (w 0x127624e8350907f 0x22b227bc37d09ed 0x191c0c848538c8e 0x216e21c86da90b3) (w 0x27e2433c4d905f1 0x162433d886f81ba 0x15a43238321075e 0x19442d42918522)) (q (w 0x3f447b8290910b 0x1d7207ecad110a6 0x20ea148c42b10a6 0x191c1ad87db10a2) (w 0x10ac3ae829107fa 0x214653b839a8523 0x191c1ab83b90de9 0x118a1dcc4370522))) (q (q (w 0x1b6a231c6470df2 0x74442d48998876 0x229e02b810e913f 0x1d72458c91510b5) (w 0xee61dc88b3886e 0x1974032838f06a1 0xe1c4df43518772 0x12ac0fa80a101a6)) (q (w 0x191c5e685690506 0xee432e80fd0bea 0x45c42243878cda 0xe1e3238387071f) (w 0xe1c2a1811d06a1 0x21642c443518cda 0x61c2c44387822e 0x136442986a510b2)))) (q (q (q (w 0xe1c148869d039e 0x284266418786a2 0x61e0c3885a86a3 0xe1e13b89e30955) (w 0x724422c1431595 0x9f428383050a32 0x17d431284390bb2 0xee432e818701fa)) (q (w 0xc140d5897e90a7 0x216613e89d90a0e 0x6f40a1835104b1 0x150c44f811900ca) (w 0x10e42ec885310b2 0x1a741dc865d04fa 0x189439d85690522 0x61e07e85f5030e))) (q (q (w 0xdfc13e871306f5 0x279407e85f510da 0xee407e85f513ae 0xd460c3875d0c8e) (w 0xc82429c37f06f5 0xdfc323885994d2 0x191c25584af13ca 0x227e0c3875d0772)) (q (w 0x1d74231831f11a1 0x17620c3c291030e 0x1b2434b84351182 0x61c42783b10b12) (w 0x9741dc82910d3a 0x227c14185690236 0xd4431280fd0bea 0x2e427b839a830f))))) (q (q (q (q (w 0x17d40c380cf1802 0x10ac60040cf81fa 0x230442d4291830e 0x1894138811b1802) (w 0x3f42fa84d90272 0x33c2b481870d46 0x29b2067c2910d3a 0x2f423640fd840a)) (q (w 0xc00580c0830f 0x6c0b381a0840b 0x6f40dd807b008a 0xbdc110810f021a) (w 0x11427a416785f2 0x6f40dd807b0036 0x6e03281f5021a 0x59a03dcb4702a5))) (q (q (w 0x33c47f415380ca 0x8860f4897e8343 0xa46145828512fd 0x25fa1a8c0570221) (w 0x8841824035806a 0xee627388fe8443 0x23fa231c0650221 0x364088446d920a)) (q (w 0x13de3238af289eb 0x150a364c9d70271 0x145c2b484f70232 0x38c08a858889ef) (w 0x191c1af83650a86 0x1d663ac80d08a2f 0x34a44fc17309ed 0x6ac44f897f0462)))) (q (q (q (w 0x8c627b83050602 0xcc28a859f00a5 0x3c40688095003e 0x26fc1c2837d0cf6) (w 0x85c2c481150a86 0x6c40d282e50c1e 0x11b200fc64705a2 0x150c08a85890762)) (q (w 0x139c00f830303c6 0xa3c14282910d46 0x33c118827b0516 0x7e28b869d09ee) (w 0x16c2c484f50209 0x6b42ec8543022a 0x28417d81d903c6 0x13dc00f80cb0522))) (q (q (w 0x150c1a88078812b 0x183c2c480db022a 0xc0c16881b105ca 0x13dc14880cd012a) (w 0x197204ac01f0142 0x44406380650866 0xb8c30786a501b6 0x7a42ec897f18a2)) (q (w 0x162408a854312fa 0x6ac00f80a105de 0x7e04a83050602 0x7c492817312fd) (w 0x25418283010356 0x474312401f89ee 0x189204ac543003e 0x254323801f071e)))))) (q (q (q (q (q (w 0x25621a86da803f 0x10a063c06506a5 0x73c0b340438e76 0x73c214869c819b) (w 0x1fbc2c440f1961e 0x14602888ee820b 0x4b20d6c20d14d5 0x96412b815b041a)) (q (w 0xd46401861c8463 0x23fa1c7c28104ad 0xd2436d44f58976 0x145e1a2834689ef) (w 0x150401b828301a9 0x201c05085670be6 0x1be4085889310fa 0x10b4196459f8c86))) (q (q (w 0x139627286208fdf 0xcb43558447109d 0xfc4431484f842a 0x1dbc27283c3109e) (w 0x1fbc3a2842b0852 0x85419686ab0ed6 0x10b4215809c89cb 0x1aac22384e507fa)) (q (w 0x85619682150ef6 0x1ce2196c4370699 0x13ac3df44e5885a 0x264c47646ab8f6a) (w 0x1dae26b83468e8b 0x10b41ab832d0d55 0xcb6272834b042a 0x13962c384eb0af1)))) (q (q (q (w 0x1aae30e84eb0cf1 0x1dbe30d84eb0cd5 0x15523bdc8ab0f19 0x46c5e643bd877a) (w 0x1864275865a8f1b 0x185c3cf47b5865a 0x37445247bf842a 0x1efc29883b109ca)) (q (w 0x8c47247bf842a 0x1aaa427c6f90fdf 0x27c06847bf8f7e 0xed61a283b490c7) (w 0x1dbc59481170b3d 0x1aac3df84eb0e72 0x139610a83b109ca 0x139437c832d0fdd))) (q (q (w 0x8543df84eb0c86 0x167e447863089cb 0x18fa19ac33506ed 0x1942dd43778852) (w 0x4c00a46ab89ca 0xec40244739801e 0x1dbe27282150c2e 0x1dbc27289130429)) (q (w 0x1efe1af84e48edf 0x3c009893b0a39 0x1efc1d886f90012 0x1aae3b786ab042a) (w 0x85427286351225 0xcb439944e58d56 0x85610a84e50f6a 0x23fa196c05b0219))))) (q (q (q (q (w 0x12e447f44e5842a 0x202439e86048d57 0x12f625e88fe8e67 0x12aa39ec11b10d5) (w 0x1a4a3b7c47b1326 0xdc04147b59766 0x3ac57c47bf8df2 0x202627186608fdf)) (q (w 0xd4a1c6c38d0215 0x2be21a9c1110716 0x141c040438b90ae 0x21ae25a88ba8103) (w 0x1572449c6d311fd 0xc1413d889f8226 0x743c081ed0afe 0xa2c44f427b8482))) (q (q (w 0xb4c2d3889f8afe 0x2edc46787cd060a 0x9ee395827b03da 0x7408980430ab9) (w 0x19ac33884e30afe 0x10e13d87810256 0x2edc4ec8c410b4d 0x222c338412b8086)) (q (w 0x15fc331866f0762 0xa142ae85e90226 0x10c1678301050e 0xb4c44f412b8256) (w 0x169c0f48303060a 0x1cac0218bb70256 0xf8436988468087 0x230c4f686630ce2)))) (q (q (q (w 0x169c57d83b103ca 0x186c4928aff02e6 0x4ae0218539023a 0x14e409581150afd) (w 0x4642ae412b8086 0x10e02185390256 0x2dcc47681af135d 0x19bc33882870b4e)) (q (w 0x5c400e84e709c6 0x10c02b810c8257 0x1694332816684f7 0x27a2d2c0430c5e) (w 0xc7c431409f870a 0x172e11585ca8ccb 0x22da11fc23f10cd 0x8f4433472b8086))) (q (q (w 0x1e0621b8650847b 0x17a45768043047a 0x1cae237872a90c7 0x218e576886310b5) (w 0x10dc433c1f50ca1 0x1b6c4748aad0086 0x1b4c431861b0872 0xb442d3488b95da)) (q (w 0x10c1a4489f859e 0x5f403281ba9157 0x1b6c45580d9056a 0xfec3c0889f0872) (w 0x743698aed1116 0x186a431c8630c36 0x10ac33581cf136e 0x1b4c43181c90db6))))))) (q (q (q (q (q (q (w 0x222e576843915da 0x186a455c43915d9 0x74429c81cf176e 0x7445586db10c6) (w 0x222c57685a71622 0x227c14382fe916f 0x22dc58881cf0c36 0x72444588ab0db6)) (q (w 0x7457686d310c6 0x222e25988fe90c7 0x19c245bc4e311fd 0x230e16a88bb8756) (w 0x230c10a89150c35 0x10e42e784310cd2 0x7443180430576 0x231e43183aa918b))) (q (q (w 0x19c423783cb0605 0x231421f8669118e 0x1cac33848c58862 0x73c21886690756) (w 0x173c46282150c36 0x23fa395c43910c6 0x10c3d548c590c6 0xee425f8662918f)) (q (w 0x173a464c6690cde 0x218c46448cf9182 0x1bac331472b8e56 0x232604883788dd7) (w 0x1caa1c5c38b0565 0x73c39e472b8862 0x7a444f83008e7b 0x235602188c091a3)))) (q (q (q (w 0x173a468c8d10609 0x73c3cc48d99642 0x23442e785e90c36 0x23643f188d9003a) (w 0x1f8e2e785e9029a 0x20842bf893b0cc5 0x173c3ff801d0086 0x16922bfc01d11a2)) (q (w 0x15fc30d81cf042a 0x1943c0457f8b9e 0x1f8c33385cf0afe 0x97446a85ce8aff) (w 0x2edc38845a58afe 0x42c06c87788f03 0xc0c5db81e90b4e 0x1e0455682d50086))) (q (q (w 0x15fc26285a50c36 0x10c0874781803a 0x262a3f1c5cf0ffe 0x1ff2410c7450352) (w 0xa1438888210e56 0x7443f18aad051e 0x17a43c085390ffe 0xb54262857f0b9e)) (q (w 0x14e600e85a50c36 0x68c0d789af0e89 0x16961428afc8aff 0x2312388c53915d5) (w 0x1c4429c867109c6 0x74c10f849e8a73 0x19bc1f982f903aa 0x10c0f9807d0e4e))))) (q (q (q (q (w 0x91412481d38cda 0xf44445867111fe 0x17a412e84350cd2 0x186c10a88630532) (w 0x14e4336872b0cce 0x74c33841d5803a 0x199c33483d10966 0x23fc1228249086a)) (q (w 0x140433841d38532 0x10d433488ff0966 0x1cac0ea81d30e16 0x14e443185e90cda) (w 0x74e30d8215003a 0x10d40eacb7d11fd 0x111c10a853910c6 0x12ac23c87be843f))) (q (q (w 0x87c0e942459502 0x20d4095830083a7 0x139c338866f05aa 0x4ae00e853909c6) (w 0xc0c38489b30ef9 0x218c461421f8602 0x127e0e9801d0cd2 0x19a424f821f1175)) (q (w 0x7429c843f10c6 0x36413d41d383a6 0x14e421a81d2843f 0x9ee21a853883a7) (w 0x1ebc0ee883705fd 0x119c23b84e707e6 0x218c39389bb0cde 0x1cac1e88667087e)))) (q (q (q (w 0x74158818b04f6 0x19a443188bb0a72 0x260c0e343f384f6 0xfcc156808f0416) (w 0x50c00e85390c62 0x7520e9c21f03a6 0x218c0e9812b8256 0x1e742ae41d384f6)) (q (w 0x77417f825d0b4a 0x7cc43185e91462 0x74c15a818b0566 0x218c095801d0a72) (w 0x9ec33488c304f6 0x26ea095c01d10c6 0x1baa0e9c13f08f6 0x2bbc095821510c6))) (q (q (w 0xf6c4c5412b8a72 0x9ee0958b08843f 0x7521f9c2650ec9 0x218c095866b0852) (w 0x2a5c44f8b1a83ab 0x854270866f0a22 0x1de42108816893f 0x231a29cc3db1326)) (q (w 0x248c29c88d10ffe 0xb544b9827b0b9e 0x19ac00e849f0ce2 0x14e60ea82150256) (w 0xbfc005804f1351 0x23b421081eb0332 0xb5429c898b0b4e 0x127c338844312e6)))))) (q (q (q (q (q (w 0x7413d81d5042a 0xc0a0eac12b0cd6 0x7ac00e842185aa 0x14e62d3812b0cd6) (w 0x4ac33585110039 0x118449389988abb 0x14e4105847708c3 0x740ea82d50aba)) (q (w 0x249c105899a8a73 0x9745b6870a8abb 0xacc40b82b08b4b 0x4ac2d2866a8cdf) (w 0x19ba2d2c53903aa 0x7443185e90f46 0x5342d385a50f16 0x10a44d686670fba))) (q (q (w 0x10c13d85cf0856 0x754095866b0bd2 0x14e430d8215003a 0x119442b837884f7) (w 0x199c0a687a30566 0x173c385842b135a 0x175421789af08ea 0x17a413d82dd084a)) (q (w 0x754095866b10c6 0x23220eac539003a 0x222c334427b86fa 0x19c424f88630852) (w 0x74095866b03aa 0x4ae5b88624803b 0xc0c180817116e5 0x11d606f884a83ab)))) (q (q (q (w 0x85224fc2ef09c9 0xaec15145398fd6 0x250402581c68b4b 0x19aa2d3c0b504a6) (w 0x114c1b4836d0736 0x10d433c86950786 0x7cc34e8c130fd2 0x24c41588a5b0a36)) (q (w 0x190c2ee815d0d1a 0x112c47f445382b6 0x285c0e982150942 0x6540c581c10f5e) (w 0x114e0ae815508a6 0x114c16c82dd16d5 0x8ac12b445382aa 0x17560aa8a4d16d6))) (q (q (w 0xaa408b834304ad 0xb4431184530d42 0xd0e2ea82db0b0e 0x304c34e83910d41) (w 0x69431183430fca 0x114c0ae85d505a2 0x56c32185dc8687 0xa741f043918686)) (q (w 0x93421a869507d6 0x296c0ae869d0d1a 0xf82126c4530686 0x146a14ec21504fa) (w 0x29121f5c0eb01da 0x62c12645d58316 0x9361a185d504ae 0x249c34f84691415))))) (q (q (q (q (w 0x9cc11782770c46 0x2d9411885870d42 0x29345b587190a36 0x114c0aa8643049a) (w 0x56c1c883eb0686 0x93652980888463 0x10d460986ab0d29 0x4e21a1c69d0872)) (q (w 0xb5414e439184fa 0x10841f0429d842a 0x80c10689830272 0x108611888550c86) (w 0xd0a157c2af076d 0x8c43ef8421042a 0x9d413f8b6a876f 0x8c41db825a84eb))) (q (q (w 0x112c13c84e48463 0x2dac21a84390942 0x10860c98992876f 0x19ac08d881f0ef1) (w 0x188c210899303de 0x94432183b704e6 0x9d42b38231049e 0x9dc1408b6a84eb)) (q (w 0xaec562427584ea 0x8c4127825d0562 0x188c10a82750316 0xede141856704fa) (w 0xa7416e82a50685 0x9d40c582b1076e 0x95413ac231049e 0xd0e08b810a853b)))) (q (q (q (w 0x1c5c5b543b78c46 0xfac2c383b7059e 0x36414e815502b6 0x8c413a80a10572) (w 0x1cc16a83e0853b 0x12e460788fe80e7 0x85434e84350d2a 0xa74107843900e6)) (q (w 0x71c4c183b680e7 0x190c285804b0b0e 0xa7615a80d90562 0x250401382af038d) (w 0x94c21c8435053a 0xac452d81f30406 0x28432181ad00e6 0xf443fc40738462))) (q (q (w 0x65445a815d08d6 0x21ac33c42af8326 0xa9c21386a107c2 0x71412a865b0406) (w 0x62c1578c0f0876 0x9d41188073032a 0xabc0d6851a80e7 0xede13a823114c2)) (q (w 0xedc34a86ab0d39 0x2ec05e851a87d7 0x10d410a83ea8843 0x8c4210866b091e) (w 0x2daa1dbc3b70d3a 0x554255824d0466 0x190c4a0851b04aa 0x9d403988890462))))))))) (q (q (q (q (q (q (q (q (w 0x295415381c6849b 0x9541018a4d1306 0x934002802b004e 0x9d411886431112) (w 0x258a013c3b700e6 0x304c21a86950972 0x9540f9869d0d1a 0x93613a88b508ce)) (q (w 0x26dc311811d021d 0x71c02b80670a82 0x10e412684a902ea 0x9c0c982310142) (w 0x229a126c27500e6 0x161c31181c7022e 0x293452c88890356 0x8c405082a9049a))) (q (q (w 0x9d412a80270326 0x64c005829c849b 0x9c11880a1049a 0x93613a82550406) (w 0x36407683430b0d 0x9c0c980a10572 0x188c126823104a6 0x12ac4028b6a8463)) (q (w 0x9340aa82311112 0x9d403980270326 0x1ce516861c804f 0x8c631381170b15) (w 0x93633c80e50c19 0x267213ac49111fd 0x3134182429d881e 0x33a154c27d0a0e)))) (q (q (q (w 0x16c52042b9891a 0xfae067849e876f 0x138434e823b0d45 0x7ac4bf442189c6) (w 0x8bc4bf445383ca 0x11a6181830102e2 0x12864bf84bb130d 0x2c3a25cc4350bb1)) (q (w 0x135c0a945d58866 0x7c34286450b72 0x59a078c0f10ec2 0x1754078415380b6) (w 0x15fc10f40f18256 0xc0c18084690d92 0x135c54d86f9067a 0x2ef407882d50c8e))) (q (q (w 0x25241814469920a 0x108c2dcc3ad137e 0x3c416a842908d2 0x191c5878bbd036e) (w 0x3c658784b9120a 0x1d12234c4370d1d 0x2ef416a84d70722 0x103c10f4391920a)) (q (w 0x241416a84a1051a 0x12865878bbd031e 0x2414250840f07b5 0x2ef416a8301161e) (w 0xb541808391120a 0x54a1c8c905177a 0x135c3cf853b023a 0x16a431986730c6a))))) (q (q (q (q (w 0x20e433c81cf120a 0xe4409580f10976 0x1f02078c7d50db6 0x83c257840113be) (w 0x10bc21d8067049e 0x4ae3ae88fe80cf 0x2d7215cc2b911fd 0xe462578403063e)) (q (w 0x103e21c842f049e 0x19e207843900cd 0x123c2d5836d08a1 0x11465c88520881f) (w 0x2c2250c4350872 0x7d408d854d081e 0x10cc22840b18142 0x163c058862d086e))) (q (q (w 0x7cc233844f0942 0x4c41078515049e 0x93c255820d0b32 0x1cec44780c08163) (w 0x2c610681310162 0x3c4058848f0b3d 0x834098820f0a2a 0x4c607888fe8163)) (q (w 0x103e2b684b10ad1 0x4aa227c48f019d 0xc12095c21501e2 0x31342834451849e) (w 0x2bdc433445188a2 0x113c21c84370b9e 0x85447f87230eba 0x2c405e84510142)))) (q (q (q (w 0x90a250c20f139a 0x1284095800907b2 0xb405e8253041e 0x2162095c0b108a2) (w 0x11b2121c009069a 0x10c4121875d042a 0x2c405e84510256 0x12ba058c24f041e)) (q (w 0x2c6058824f0882 0x110c08586e303ad 0x3b403a81b503ce 0x1b5c26a80d9008e) (w 0x4ec21282dd031a 0xffc036412b8006 0x2c405082030256 0xdcc329412b849e))) (q (q (w 0x2b9425541e783ea 0x4ae127812b0487 0x160c29e82cd12bd 0xd3610a861f0d26) (w 0xdce34e85b10c49 0x12bc429843913c9 0x3c127820f0956 0x83405880030182)) (q (w 0x5d41c8420d8db6 0x12bc0338439038e 0x64c0958253049e 0x23e425540678162) (w 0x1106127820f084b 0x169c03a81750dc5 0x11042ee850b0f3e 0x64c03384ab095e)))))) (q (q (q (q (q (w 0x3c001820d0db6 0x1b8a033c24f0162 0x75c12284ab00ea 0x3c00186d701da) (w 0x1d612783010162 0x11e4257817b0105 0x1d41d881d70956 0x1d612783010406)) (q (w 0x12aa106c00f01c5 0x5ec10681d71646 0x113c098417b8802 0x8340eb80b90086) (w 0x12bc0bd839107f2 0x4ac058820f00ea 0x1d61278301042a 0x6d2028c19700a1))) (q (q (w 0x2840f3417b831a 0x12041d7807500ce 0x10f203ac24f0956 0x12bc26783f900a2) (w 0x1d41d886f90956 0x4ac058800f041e 0x19e03381b7049e 0x19a03ac8530955)) (q (w 0x19e127820f084a 0x90a095c00f0ded 0x19c058812b049e 0x2c6166852680cf) (w 0x23fa095c44f1419 0x13d432341979802 0xe342df41b5889e 0x13c5e441e781ba)))) (q (q (q (w 0x15dc1b78a5b041e 0x245412e88770576 0x13142c386c5039e 0x10ac311420d8856) (w 0x10c431042438832 0x90e249861f0486 0x1b6a122c49311f5 0x187c21c843717ce)) (q (w 0xb6c52d424f8926 0xa0413b8b99131e 0x2be21c6c15d116a 0x296c075817d1372) (w 0x83c1c484db06de 0xa045a44391889e 0x19bc16b898c8803 0x109416d8390884b))) (q (q (w 0x17ec107838d0802 0x90c1228621049e 0x189c2bc85e10c3e 0x124c22784970712) (w 0x1f7a121c1e70912 0x2be4099815f14ee 0xdbc20680d901d6 0x113c107838905b6)) (q (w 0x10e410686da848b 0x90c0f38215048a 0xf443f7420d889e 0x30b416d836b06de) (w 0x834227820f0712 0x1c5442f420d83ce 0x93e21585f2848b 0x179a1c6c4370bcd))))) (q (q (q (q (w 0x26fc1e687f70876 0x125c08683af0bca 0x28c406686da8723 0x4ec1c880d9020e) (w 0xb6c2f685910bc6 0xe24576842b0be6 0xe321c8c497089e 0x2bb41c8810f110a)) (q (w 0xe2410a820d0aea 0x83612181e7092e 0x3321c8c3891155 0x125c2f685910bc6) (w 0x2bb41c886db049e 0x179a066c4970712 0x1941c6424f885a 0xe2457683910db6))) (q (q (w 0x11ca066c0cd092e 0x23438986dd071e 0x20443fc8af910fe 0x11c456d438d841e) (w 0x116c40c835908d6 0x298412b853d0cae 0x29cc02d8065116a 0xe241e486cd185a)) (q (w 0xc5c227820f0926 0x161c515858a86b3 0x73c11582d70466 0xaec0ac82f70f5e) (w 0x81413f8b98871f 0xe3c45a87df0a32 0x12241c488750fca 0x113c107866f0db6)))) (q (q (q (w 0xe4636888b4871f 0x162c11588050959 0x5641f2845b1732 0xe3c155839102be) (w 0xd6433783d10576 0x12241c4850f0db6 0x95a1acc44f041e 0x113c107838f8e9a)) (q (w 0x162c0af845a875f 0x124c1d78a730d22 0x13141c683590912 0x1f7a0afc389089e) (w 0xe341ac815f0e9a 0x57e1c4844f098a 0xebe0b687790f5d 0x1f9415d8391071e))) (q (q (w 0xe341ac815f06de 0x85410680cd041e 0x79c262844f0712 0x10dc30440cd8486) (w 0xa0c257415f8926 0x16545d3816683cf 0x57c0e786070bfa 0x10ac30684390db6)) (q (w 0x85406684930c12 0x77c18240cd8486 0x2bb439d8a9482bf 0xe24366849301ca) (w 0xa0c363875a841b 0x2bb436686c10ac6 0xa840f984930712 0x187c16180e509b6))))))) (q (q (q (q (q (q (w 0x2932106c493041a 0x96412b888902aa 0x194424988b68487 0x196c32b839b0cc2) (w 0x1b44f388f30876 0x251c0aa822913ba 0x9f412c82570956 0x132425542298272)) (q (w 0x198415d843516ce 0x7644f382ff11e6 0x141a1acc13904fa 0x5542558a850466) (w 0xd661ac813904fa 0x22c31683871305 0xd64182813913aa 0x8a6114813904fa))) (q (q (w 0x124c5ee820d0d25 0x8a621d8228841b 0x9f421b881d0609 0x29421acc02b0272) (w 0xe1e4ec83050356 0xc145ef81ab1879 0x275413e89d90a0e 0x11bc1e5438d8272)) (q (w 0xe460d3841e871f 0x4e413e8359071a 0xe360d5806c86b3 0x141c112830502d6) (w 0x4e413e825704b2 0x8941c6416b86b2 0x9f4283830513b2 0x8a413e839086b3)))) (q (q (q (w 0x8cc436438d8272 0xc144ec81ab150a 0x8a40b5838d0a0e 0x141a0b5c13904fa) (w 0x138c3308ab3070e 0xbaa114c27d0cb6 0x9f40af8305086e 0x275412b802b0452)) (q (w 0x28ba015c16b04fa 0x1714114cb6b09ce 0xbae1f089d91566 0x5ac17583590055) (w 0x5d60ba83048057 0x8d21acc8090cb5 0x10ec1c3c6db0f1e 0xe3627385450866))) (q (q (w 0x61402d87730609 0x10cc21d8ad30db6 0x2adc1c6860d0a82 0xac0b58279034e) (w 0xb9c02d8774871b 0x10cc5b585411742 0xe461f08ba50db6 0xe4427383870a89)) (q (w 0x5ac55b843b0866 0x107a1c3c38d0056 0x140410d43918876 0xf2613e8ba5086e) (w 0x26bc32c84310435 0x1eb40dd8c21030a 0x2a145d582e712d2 0x1b6c5d283c90c02))))) (q (q (q (q (w 0xe1c13e838d0056 0x100623d8b928793 0x10ec13e89e7150a 0xe1c1c683c9086a) (w 0xf241c883588793 0xac1c6838704fa 0x1464180402b82d6 0x13842e0416b84e6)) (q (w 0x10843524387945e 0xe4655d8696871b 0x2a121e4c42d0055 0xac377873f1566) (w 0x138432f44218792 0x2a12220c139084b 0x141c18287f103ca 0x1984220827d0dde))) (q (q (w 0xae1e4802b0842 0x1f020f2c8af0215 0x22403a80c113e2 0x27fc23d847d0382) (w 0x57452882cf1432 0x9540aa84ab02b6 0x1cec444824300ce 0x10ec55b407584fa)) (q (w 0x1d601580750272 0x87c1b7883101dd 0x202044c18d0352 0xb5413c8229132a) (w 0x4e41f082eb174a 0xf8416a80750602 0x96203ac02b0272 0x9f44ea806780ce)))) (q (q (q (w 0xac15480748103 0x10a43928a3680eb 0x298c5378a51059e 0xac13e808113a6) (w 0x10a403a408180ea 0x20421684408183 0x32603a80c900ea 0xb543d08a4d0cdd)) (q (w 0xac4a980c10192 0x30603a842f00ea 0x9cc03a89730701 0x1982060c0c104f2) (w 0x1d4060842d0882 0x22433740c18102 0xec45098a991832 0x28dc22f887f0906))) (q (q (w 0x10a4215842f135a 0x1d404080c1041e 0x21fc3ed402b8056 0x83c21689ad0c5a) (w 0xdd405d83a080eb 0xb43ef4081865e 0xa45fa402d805e 0x6b40d28a348053)) (q (w 0x3061a1857c8113 0xeba064c9150db5 0x1fe20c6c7e5034a 0x7060978133062a) (w 0x1fe210fca5b146a 0x6b4046808915be 0x6341b742438016 0x636107825704b6)))))) (q (q (q (q (q (w 0x215c28783ed09f9 0x14121825b031a 0x73c44e4243841e 0x104c32d861914b6) (w 0xfb436d83d10866 0x1d401582150a1e 0x83c12d825704ba 0x90c1cf8af884e7)) (q (w 0x1982016c20f005a 0xaa616e86531406 0x294420680ed086e 0x90c016812d09fa) (w 0xc5412d816d031a 0x117c11787f906d2 0xb6107825704e6 0x296c52888490551))) (q (q (w 0xb40e2815b0876 0x1fe422f8369045e 0x95c0c6816d04e6 0x1862016c20f04b6) (w 0xb6c46e80d90182 0xac09f82dd041e 0x9ce18a86f48183 0x10dc1e887f910fe)) (q (w 0x83c05080c10866 0x268451381628183 0x4f411985190ea6 0x90c1078b4a8553) (w 0x257c3cf8536865f 0xf4436d84330c32 0x3b41768af90a1e 0xac10a832f001e)))) (q (q (q (w 0xb406082bb0486 0xcca197c20f0552 0x364050802b01da 0xd0e016832f0172) (w 0x153421d811b0191 0xd0c2cc851b0b46 0xac10a832f0172 0xaec016824300ea)) (q (w 0x10f443f86f48193 0x3c40c819307a2 0x90c06487e50382 0x13fa064c20f00ea) (w 0x186454281cf02b2 0x10e421b86db0cb6 0xac10a82a90192 0xb406082bb041e))) (q (q (w 0x2afc30c40c980ea 0x97401582150cb6 0xcbe21b86bc8553 0x83c36d82a90866) (w 0x197a154ca610486 0x156c140811b0eca 0x6dc21d80f3150a 0x2f412e822b0552)) (q (w 0x3040648a61016a 0xb403a802b0576 0x156c44b865080eb 0x6dc21d80f30183) (w 0x2d41b780d90056 0x1d4206821f017a 0x2b7c1c540c9805a 0x296c206820f0276))))) (q (q (q (q (w 0xa5c56f8a6481e7 0x10cc54242a98f76 0x83c19743438cde 0x1862197c0bd0486) (w 0xd0c1b5832f0182 0x32407982a904ee 0x87c53080b5017a 0xdbc2068a5b01b2)) (q (w 0xac107802d00ea 0x1d609f8996805b 0x14fa033c06704a9 0x73c0e6869506c6) (w 0xa0403340c18c7e 0x2b5c2ae40c982ae 0x204449383d10266 0x3ce587840d045e))) (q (q (w 0x3cc154c2af04ad 0x4fc5878a5b0cde 0x3cc16c887881e7 0xcbe16a887881e7) (w 0x97413f885d0ac9 0x2b2c016434389ae 0x5641e8887f0182 0x16141a188b50286)) (q (w 0xb7416f862114f6 0x2c3c36d887905aa 0x21e2060c2bb01e6 0x22d40aa8a7b05ba) (w 0xd0e06080f3161e 0x2c3c076870110f1 0x2c3c287885686c7 0x71c0d58a7a86d7)))) (q (q (q (w 0x1484014815b133e 0xaac1a1836306d6 0xd0e06080f3161e 0x9fc3108ac50ac9) (w 0xabc53d825d04f2 0xd0c0c687e50316 0x2c3c26b82bb0182 0x225c33440c181e6)) (q (w 0x9fc31081ef0aca 0xaa453d827902aa 0x1034079863f0316 0x3041b780d914b6) (w 0x225c31042a9961e 0x19a40ea856501b2 0xdbc10f80bd016a 0xabe5878a5b081a))) (q (q (w 0x1a54032842d0cb1 0x75431086df037e 0xabc3ef814302fa 0x30415486db14b6) (w 0x87a060cb0f01e6 0x2240cc40f3881a 0xf44099815d035a 0x226587846b0ff2)) (q (w 0x3ca0d6c11703e9 0x87e5878a61065e 0x160430e81ad0059 0x1b6c10f887905be) (w 0x28406084bf0326 0x22d412b808901e6 0x26fa0d6cb0f14c2 0x257c1e8853b10fe)))))))) (q (q (q (q (q (q (w 0x3430e86db02b2 0xb6416a82dd0e02 0x6b43f286f310f2 0x3cc15d8089001e) (w 0x135c53088b504ae 0x30425f8299161e 0x187403982f48113 0xaec43c82d509ae)) (q (w 0xcca0acc2990de6 0x22542b641ad85aa 0x12cc0d6858d0ce2 0xb7c43c41ad8182) (w 0x56405e80b5035a 0x2c3c52d87e501b2 0x22412e80c1097e 0x143c0cc41598142))) (q (q (w 0x2c3c001813f11a6 0x87e2878af8835b 0x2c3c00280030332 0x1eea154c159017a) (w 0x2d404482a903aa 0x5641558879035a 0x32451f89ae8553 0xaac43c81ad0552)) (q (w 0x21d20d6c159161e 0x1405e81ad043e 0x18720d6cb0f0006 0x135c2c0841d10ba) (w 0x30425f82d505be 0x1ebc13f82bb04ba 0x6b4079822b034a 0x21e40448b0f02b2)))) (q (q (q (w 0x264c16e898682b3 0x2c9c01641a594b6 0x6940be81430db6 0x2243ef816d10f2) (w 0x30425f8b0f02b2 0x1ebc1e888d2835b 0x1f7c0b6818b02ba 0x21e40448b0f02b2)) (q (w 0x5b443c81a5035a 0x12fc04481590fbe 0x1882044cb0f0182 0x1d1a060c5fb0982) (w 0xa2c17e40898112 0x454298415983d2 0x14fa0aec9db0af2 0x188431f811d0f3e))) (q (q (w 0x12fc1d88072834b 0x7844d941a5834a 0xacc0278c2503aa 0x69416a8a990606) (w 0x11720d2c8790e8e 0xbac10a41ad88de 0x9fe4168214843f 0x20ea154c39503ad)) (q (w 0xc7c45c42ab911e 0xbae18f888c855f 0x1cf217ec48f09e9 0xcfc332432f89d6) (w 0xd0e0d5857e8667 0x2721b1c4e70b6d 0x13ac458409d911e 0x14646f805086d7))))) (q (q (q (q (w 0xbda1c0c93511fd 0xf8217bc2ef042a 0x85435b427f84fe 0xbae18e82ea8717) (w 0x7218ec48f10d5 0xfec1e843958b3a 0x11dc0f08b92875f 0xc0c0d181d50cde)) (q (w 0x2c3c3a382d51532 0xb5423043c990f2 0x18d425f863e8843 0xb7416c8a4a8883) (w 0x9ec50882b688a3 0xf441fb8451135e 0x1c9c237873702f2 0x1d1c1c48879161e))) (q (q (w 0x1ba45ca427b972a 0x9ee43c8b0f04f6 0xb1c020801900fd 0x20bc2ce8abd158e) (w 0xb7c45e401985ea 0x69443e8585056f 0x2242eb874710f2 0x18cc00c42c7897e)) (q (w 0x2c3c22384d704ca 0x175c3a38299034a 0x9ec1e480e90112 0xadc2c04019858e) (w 0x1d1c43c81a50032 0x6616380890bae 0x214213dc8730561 0x22400c801d034a)))) (q (q (q (w 0x3dc15d827a856f 0x69426b82f50e8e 0x6400e82b706ea 0x175a13dcb0f0112) (w 0x9ee13d808904ca 0xade2c284bf0b01 0xada163c5230839 0x9ee43c827b0762)) (q (w 0x215c1e8880d0045 0x16ac51982b786ea 0x2c3c00c801d0de6 0xacc02782990112) (w 0x21e43a38a9905aa 0x7521e4c27b01d2 0xb1c22a83f7924a 0x175c0d283c9000a))) (q (q (w 0x3a416a8a990112 0xb1e3a3887904f6 0xf2616a83f71491 0x2b241e482b70a41) (w 0x2c3c0448019003a 0x2a6416a82b3009e 0xade31f88790e8e 0x2242eb81a50a45)) (q (w 0xb1c25f82b7083a 0x1cda13dc27b01d2 0x1c9c18b83d113a2 0x21e43f3827b172a) (w 0x2c3c0448019003a 0x2e5200cc7470d6a 0x175c5878265160a 0x3a416c82dd0112)))))) (q (q (q (q (q (w 0x21e43a3801905aa 0xaec0d284d705ea 0x1d1c00c82d501d2 0x17c0df401990f2) (w 0x15142738540834b 0x19f4270867e84cb 0x151c270854484f7 0xb1e052855e856f)) (q (w 0x226044820f0e8d 0x87a1e4c5bb04c9 0x17436d83c9085e 0xf2609c802b00ca) (w 0x107630884e10c25 0x11561e4834f0055 0xd1427084290d31 0x1cfc09c827b08aa))) (q (q (w 0x10a434d44618056 0x9ec22a834508c2 0x115639f802b0272 0xe1c3e680e702d5) (w 0x16ec37783c90272 0x130c15140e788aa 0x2eb4181416b81be 0x29ec0c2816b0576)) (q (w 0x2da45a789850852 0xf240738ab3130e 0x39e22a85bb0dde 0x16ec0c285a50815) (w 0x261c2618365155e 0x115437780e700c6 0x26142148a7b01ca 0x1bbc0738063130e)))) (q (q (q (w 0xe1c09c416b88aa 0x39c031816b169e 0x4e2031c6ef08aa 0x4e2073c0630452) (w 0x6bc4c5816b87c2 0xb440ea830314b6 0x5aa1e4cc4100c6 0x39c13c830105aa)) (q (w 0x39e0318c410792 0x5ae2c584e70b0d 0x18c09c83b107c1 0x1834273861084f3) (w 0x37c45282648793 0x87c1e4827902d6 0x18c56c80e70056 0x55436d402b8272))) (q (q (w 0x39e60e802a80c7 0x4e62c684e30b0d 0x151c3388c390d25 0x30e4346415589c6) (w 0x5560aa85410cd6 0x39c10fc2330955 0x141c13e83050356 0xae01581a70056)) (q (w 0x442073c3e9095d 0x1822119c06501b6 0x17e213cc493041a 0x1bec309427d896a) (w 0x18021f4c6610cfe 0x145a205c65301ca 0x180c29e445581ca 0xdd4109846488c3))))) (q (q (q (q (w 0x19d437d860888d7 0x11ce4f0867e88db 0x1a4a23bc21d00fd 0x125430444798f2e) (w 0x19432d447b8bbe 0x15dc166861288fb 0x9f402644818ea2 0x8a026c7b5029a)) (q (w 0xe5a13ec3ad04e6 0x120e1c4859f1142 0x3c413ec02304fa 0xe404144a190f2) (w 0x904015801c8073 0x11bc3a986f88483 0x200407844ad81e2 0x75a256c6f1095a))) (q (q (w 0x1f6225cc2d505be 0x7ec41944bb8056 0x2041e884648993 0x16ba040c21106ea) (w 0xa0c255421181ca 0x13ae1ad809c86eb 0x3c00987630a39 0x13f637b84f58012)) (q (w 0x1c2406281410f3d 0x26fa27fcad505c6 0x13fe1d684ff0ab2 0x44c27f8617137d) (w 0x26fa27fc3ad022e 0xeb41d884ff0af6 0x141e171892289ff 0x141c557811516d1)))) (w 0x202c0ae8709018a 0x27fc3b109fe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,15704932475),(13,123615579938423446062776352),(14,14362787926),(15,16241279009),(17,16309215438),(19,1080966727188471920),(20,1094477526070321287),(21,1581239),(22,133603213631566),(26,4908798740426169514289282929533042),(28,64080484859454276324524185),(30,53198934853679317580349574),(33,14362001441),(36,132501620662305),(38,9298194941127722131495),(40,8929287110392716681355),(42,53199082445646305766228104),(49,100616656707630),(51,1121499123901980838),(53,113261375783055),(54,98968060395688),(57,105563585986593),(58,9335142475223409205418),(61,16949685328359529442341665865445228578),(63,282270278373146871828672757766),(64,8966171580347039801491),(65,7822248248550802792584),(66,1080969473349263407),(68,133606367748219),(74,1925166),(78,126458267287752),(79,98966516703378),(88,5756032738067560767504),(96,1053947878404218944),(98,106114617516185),(99,43435675926575),(100,1121499123834757255),(102,58033051563499017048899616),(103,16241320050),(112,14942272563556993163270),(113,13423362205),(115,136904701313191),(116,128655746359360),(120,1982587),(121,8965964399369407094918),(122,1080990366620901488),(126,968375087236817043),(127,136355683680375),(130,599210131622608037963446575146),(132,132500815208463),(133,2147696662),(134,2147696654),(135,2147663886),(136,1745010702),(145,75264635336085756714516649),(148,2028404386284037923462673126735878),(149,8928800651257706111055),(150,873790146729820294),(151,873792345753075846),(152,16241393782),(153,124804368777350),(154,14905419600110310195234),(155,873791246241448070),(156,1135039057962737692),(160,107214464712872),(164,136905573802137),(169,2596396037224945206889814532816913),(170,623994323835474659699786899503),(172,869298093518168209),(174,105563586428961),(175,106115221545105),(176,1139547611231297705),(177,1035923583082487942),(179,2596396037224945206889814532816910),(181,1117024659453255708),(183,623997044361407791257462669479),(185,12953395353),(186,128106058154153),(188,16712106153),(189,71333560175304735051579531),(192,2170465435547780508135207559380998),(195,118211393020039),(196,10994736881380184383498),(198,1094477526070411414),(200,1089998117846663325),(203,1117025763930931322),(204,1053937981860438154),(205,1053944578930204810),(206,1053944579064422538),(208,133049497895026),(210,355810211904405521),(211,16711688361),(214,1139547611231699154),(217,9335174031206992150696),(218,1089978320798048343),(224,73449143448125039587704966),(233,9335174029561348718773),(234,106115490021547),(235,105563586494497),(242,55617339760076063580094490),(243,136904768413849),(247,532372856547274895651708911754),(250,43433863675926),(252,136902151053457),(255,11289920813158069854226),(256,5756032717176168636448),(258,117657945956491),(259,1135043461848514770),(262,76170813101831291438325792),(264,63228026216507),(266,1572993),(267,1089973376620331187),(268,1089971177462849682),(269,599232499111769452597506064552),(271,136901882740917),(272,73147133358658815983231090),(275,67076316807194),(276,9150666023438097121409),(280,1116998271174115361),(281,355816809309642774),(282,62125561430033),(284,20273039378020927273554197639621591080),(285,136905371951218),(286,35968458011863079627120672),(287,4390617853758443618327),(288,14362820694),(289,133603213631635),(290,8633895931661332693009),(294,131953878499355),(295,132503365599286),(304,950361788171845811),(306,1117024658647949328),(308,851243555451494426),(310,4722659249284574347289),(311,1053955575388536896),(313,14228807887),(314,70376932401207),(316,76170813101868127225569312),(317,138555109154906),(318,16980533463),(319,1135039059909247105),(324,136905506594969),(328,8929093428119875035250),(329,8855473083357954695207),(334,9335151509910857277578),(338,9298276039460415529135),(340,6641625096038930120737),(341,1035946125889749192),(343,1121529913986040021),(347,1135043455203942416),(348,133049497895015),(355,83568924221463),(373,126458267345102),(379,35738154827808),(382,70376462442583),(396,284756435538791074326567403526),(398,4722929496051092742223),(405,531472590289027094),(406,25840670949393),(407,508942495712141337),(409,7416401851336342290578),(410,8929260076152112398536),(417,76473745411448850015985837),(419,549489187821797402),(420,43433863675930),(422,76170813002772444426846255),(423,5302206478),(424,864749957629345821),(425,3210107311030209298446),(426,14430126287),(428,1135039061318180942),(433,67078330392679),(437,1040393640692121632),(439,1094478076094898330),(441,8929305101147296415858),(442,136905573720217),(443,16174833770),(444,117661972979858),(445,133055135768722),(448,1135039055680970870),(451,9298276004824792498305),(453,1089999768120721472),(454,138554706501746),(455,76473745663680669208248497),(456,73148645676354357474746385),(457,70376932171831),(458,963870379506663450),(465,1116971880478793743),(466,67076316872778),(467,58829979664463),(468,70376462540859),(469,68727396507755),(471,1121524965713928361),(474,517972787127312463),(475,508963386433069073),(476,67078330433649),(477,56630687948814),(478,62266763944472683376664608),(479,968389382095683719),(480,623994323983012571395736059946),(482,194621209362531),(483,118211795427475),(484,1117024661466521658),(485,9335151511563211866289),(486,6715263404610951577626),(487,16242262243),(488,15705358563),(490,72542633375163836296192038),(492,1139547610560651458),(493,139104060121269),(494,16174825629),(496,138555110064257),(497,355814610286411801),(500,9298086856935755604000),(501,133049095176257),(505,544971293066715168),(506,563017031416160363),(507,869298093652418713),(510,1135044011537342665),(511,136905372393641),(512,9335174029561348759733),(515,563012083009732682),(516,7158178969948368552070),(517,113262180548635),(518,1094478076094898315),(519,1135040157205880856),(525,1121523314298642585),(526,1135043458022514746),(527,8855306451275415355536),(528,76473561196225635710099634),(530,1117005965943611470),(531,626472622208523650349258932396),(544,15705071739),(545,139104932995265),(549,131957099815024),(550,36876591452328371157786706),(551,16241320023),(552,1139535512979595432),(553,8929309605300572397682),(554,4501487489178541875259),(555,70376462573655),(557,1022419930287661190),(560,1035927979517992976),(561,43433863626774),(564,133054799429734),(565,1094498968694907027),(566,8486339999517479657504),(569,1135035757279961163),(570,4501415417289308979229),(571,282270278373169389826809610246),(572,1135033562149388407),(573,1035930181091385402),(574,1080977167783157775),(576,1135009371148263485),(577,139102651039951),(588,123314861355260900778098742),(590,118202801774606),(591,8188248129),(592,15705235579),(593,481935193209790493),(598,16711630971),(604,1139514622124163105),(605,1116998823077904536),(606,70376663965755),(612,4612203982416274448413),(614,43432856961041),(622,1121528263040688322),(623,70376663900219),(626,12885901430),(628,102265050628110),(629,132506587947208),(630,869296994879168658),(631,833236304170287152),(632,62266542601593933043187744),(633,14942159955973048975366),(634,107212853870625),(635,95662813478938),(637,118479158076802384079274038),(638,1139524515648372769),(639,16979976225),(640,139104933011640),(641,3219811),(643,139101174407321),(646,80273610948675),(647,1859759),(648,132504104689837),(649,1035908187906162790),(652,103916131229862),(653,1080944184179867760),(654,702641815480746012),(655,1116972981198831736),(656,1053922586415644778),(657,30238717460505),(660,32439284244505),(661,35737282199569),(668,12349448321),(678,684627416971264024),(696,9334921798841869369497),(697,9187564044322335940742),(713,819735405792378934),(715,837749804301860922),(716,864771402066083904),(718,47832447057946),(719,1597526),(721,927821796849270862),(725,80273610948698),(728,67078129066049),(729,481941791085092943),(731,70376932450407),(732,76473413401585119084789932),(733,1974318),(738,139101174341777),(739,1135044011536949432),(741,136904768463029),(742,138550679920694),(744,927843780974084118),(745,117655663566870),(747,128655075270710),(749,623996742166607659126263726214),(823,8633923006042299809964),(852,1035913683047555097),(854,26391433527313),(855,4722659247634904252433),(856,4353895526037841174575),(857,7600896307067823063062),(860,126456320278555),(861,1117024664419311718),(863,698125018559299658),(864,409875398806208537),(865,463901001410535466),(869,12483256427),(870,136354878636151),(871,702628616106106930),(873,136353804632183),(874,136354878374007),(876,8965991420966902775942),(877,1425454),(879,508942495175229478),(880,50029926785046),(882,9003105606937009922230),(883,139104596893867),(886,963850593868234838),(888,16912957563),(890,14228775106),(891,16980238530),(892,16980181186),(893,409871000759820320),(894,833230805940879382),(895,111608618246170),(896,76473524050518865519804555),(897,1117005969500332110),(898,963875885588340800),(899,106114617548957),(900,139101174358189),(902,1135024766056366199),(903,1121496924475826326),(909,6752183951195412414550),(910,14430003350),(911,1117025761380720704),(912,1116998272918937664),(913,1089988770453708864),(915,1139547611231699122),(916,32437740740622),(918,1139547611097219256),(919,9298086840439994327101),(920,1121502420356202632),(921,102265050628118),(922,16980516942),(923,139104933011688),(924,107212048482320),(927,139104395731117),(928,1135039057694302232),(929,12684796050),(931,15704998011),(932,106115221364872),(933,73146727214981686730424345),(934,10133700622),(935,1089997560506671187),(938,8486340029205837258813),(939,136903627759810),(940,810733155346727048),(941,50031738748950),(942,133056343752823),(943,8486470643495065673878),(947,4501487472134567878682),(948,136902151102633),(949,581014385213390874),(950,517946946456313882),(951,1139547607473234090),(952,13893058683),(953,97309933518862),(955,4612235519711515328554),(956,102816753819802),(957,1116998272919207993),(959,3948067134974747598862),(961,4722929496602458939421),(962,68727060914236),(963,544983387358937113),(964,806209208243904534),(966,391856602652991513),(967,9150639005139001606187),(968,4353895502396998934550),(969,4353895502947090292758),(970,463901001343385614),(972,463901001410535438),(973,4722659249284775673885),(974,531455546046693401),(975,16980131985),(978,4353823445353052389401),(979,76170960576697540607934512),(980,837749804301860987),(981,963870386016223246),(983,98967590625448),(984,14430126281),(985,118211393167510),(986,138553901146214),(987,7084252354570109820987),(988,25840670916625),(989,1116998273120706712),(990,7084387452663326171179),(993,302093037177474007727421743159),(994,833230805940977686),(995,1121530463741853896),(996,1117021365884346474),(997,105565599522880),(998,12953493680),(999,1080970025589129360),(1000,1135043461982617789),(1001,16645005501),(1003,14429634705),(1004,9150454358654328406168),(1005,16174973122),(1007,1094477526070509718),(1008,508932598966394894),(1010,1094477526070542490),(1013,12953518253),(1014,927847086018904097),(1017,16309305557),(1018,819734300642893839),(1019,819750799357165583),(1020,1094498968359362743),(1021,5030616993865470451630607920750618),(1025,58829979639837),(1026,134702725243050),(1027,43432856993809),(1029,85772108693537),(1031,900821639964467334),(1033,1139544861915488429),(1034,842272097908883612),(1037,106115221495953),(1041,74961887160654662267519095),(1042,4464630041924447559750),(1043,6604483882421530288210),(1044,136902151110809),(1045,9298239976027773534337),(1047,47832447057934),(1049,562999985160208413),(1054,869297544366366874),(1055,35969712453515984687718432),(1056,8486331036855090659496),(1057,562985691509047338),(1058,91814522912815),(1059,70377133752411),(1062,69518547749551599627132960),(1063,139102651007170),(1067,133605830647955),(1068,136903426326712),(1069,1892398),(1071,5302206481),(1072,127008023134415),(1074,50032745603101),(1076,67076316872733),(1079,50031470288921),(1080,409860003361636369),(1082,8633918497494601515146),(1083,562985691509030944),(1084,16913350779),(1085,136902151209141),(1087,133605831123122),(1088,544983388030165042),(1089,4612194984015730270287),(1091,133603750527158),(1093,70377133752427),(1095,1761475),(1096,549472143847800861),(1097,1117010367546916986),(1099,47833118097433),(1100,1695790),(1101,133055337062601),(1105,9298280542513844043920),(1108,1121528264047370440),(1110,139104463020226),(1113,133055269953655),(1114,1094477526137757862),(1119,16711614581),(1120,508942495779250208),(1125,133055337103558),(1126,1121514516997619865),(1127,64683951325274353026138144),(1131,133605092925590),(1133,1089975025887764626),(1136,70729097265498520244568235),(1137,1058452027854921882),(1138,16242106569),(1139,133056410869961),(1142,8929070911221921120426),(1143,1090000867967975594),(1144,851282596369686674),(1146,1135044011537105097),(1150,136904701305001),(1151,8590934134),(1153,1139543762135605442),(1156,1094492920844198035),(1158,139104932528309),(1159,517963990765625373),(1160,819713961355730998),(1161,16980517058),(1164,819754099772031030),(1166,1094478076094881962),(1167,106114684625049),(1168,106114214731921),(1169,106115490029721),(1172,15436898511),(1173,7121294492848293650486),(1175,7121294495598012334134),(1176,103366643761299),(1177,127005807689782),(1179,58829979639834),(1180,869296444452053046),(1181,50029926785038),(1183,91812442529806),(1185,8966135548799832473746),(1186,4612194960923368357905),(1190,4169256924873861890073),(1191,9335174029561080438978),(1192,3837386685927263756335),(1195,355810761995763729),(1196,783676368243613728),(1197,118210990121095),(1198,13893124253),(1202,9335174031210683580598),(1204,113259361722383),(1205,7084067686094666686493),(1206,508942496047685664),(1207,4353823444802960932889),(1208,1117019164310954048),(1209,1139543762806513837),(1211,117659958960218),(1213,927847080649941007),(1215,1089970077414260850),(1218,837768498281513018),(1219,98967590600794),(1220,9335169527061300125869),(1221,9335169527061367193780),(1224,9298276039463032791218),(1225,102816753819818),(1228,14363025554),(1231,833262149740863630),(1233,133605092409491),(1234,968374537145409671),(1235,1135012669683630113),(1237,9298248963432396005392),(1239,1139547611231781052),(1240,106115422945461),(1242,16913080476),(1243,136902151110825),(1245,9335151511563211866284),(1246,968389380820631698),(1247,14228668561),(1249,58829979639822),(1250,9335174003719671251113),(1251,35667554821614120783503385),(1253,927820691297132586),(1261,85771571175457),(1263,131955691208848),(1269,92368641532038),(1270,136902151209113),(1271,9187532497135450030186),(1273,1121502422637977753),(1274,8892199938323725557814),(1275,1117019165250478158),(1277,968360241816297608),(1278,7822293282899017171112),(1279,136905506693301),(1280,927841582420713487),(1282,50031738748942),(1283,1035933479626268736),(1284,563017031416160364),(1286,576525630670856271),(1293,563016481592795165),(1294,8486322008206566809616),(1295,549497984518864975),(1297,1035941176207663182),(1309,76171477315281164759933111),(1311,130304208887976),(1315,465521978879489530049099808910),(1316,10470252679),(1318,842273747646120104),(1319,98967590600871),(1322,1121502422705234089),(1323,1053968768856678506),(1325,1094478076094898346),(1326,107215268880409),(1328,1094477526137757831),(1329,6899911046515666509959),(1331,139098623983754),(1332,16711753912),(1336,136904701386921),(1337,1121521114201645228),(1338,1139513522210095258),(1339,10133700634),(1340,810742502202212376),(1341,1053941280395296874),(1343,846779546028318867),(1345,116006866083869),(1346,927840490828922958),(1348,10469466139),(1350,26391433494545),(1351,1139547611231748280),(1353,34760565381070958293868591),(1355,136905372475561),(1356,1139516821147631786),(1359,8929151952371149299727),(1360,128655343706227),(1362,117657945169943),(1363,517946396499173398),(1364,8633913996085943459883),(1366,117659959230487),(1367,810742502202146832),(1368,1035926881885814886),(1370,409853406761689105),(1371,1117024662808698958),(1372,9150620988537844391975),(1374,47832514355238),(1376,463918595677175822),(1377,36574359938862522055385113),(1381,43433930907686),(1385,1117024664687747178),(1388,136355549028442),(1391,124806113878154),(1393,4280162589091381600311),(1396,138551351009344),(1398,126458199982199),(1400,9335174031210079502548),(1401,13020405905),(1402,563012080190840849),(1404,1094498968627724434),(1409,4612194960923368480800),(1411,508942495779258400),(1414,134703127953589),(1415,16242262139),(1417,4464621008333423632416),(1418,128656685883470),(1419,4501523500931586908202),(1430,846779545692635274),(1436,409860004838113297),(1438,100615380738087),(1439,453131393819343972443988688910),(1441,7600923351755667136544),(1442,117659958722583),(1447,9334921798841533825192),(1448,837769592356388891),(1449,136347495391259),(1451,1117025762320244814),(1455,50032141377550),(1456,117108257243272),(1457,1094478076094881946),(1458,138554572234864),(1460,810742502202245148),(1467,126456051982451),(1471,1099011915513651410),(1473,138554170097787),(1474,58829979639825),(1477,1139535513248047272),(1482,136355146326136),(1484,1094492369276207272),(1485,1117024663345487984),(1488,8855491099955487432747),(1491,927843781712404495),(1492,1053968764628787306),(1494,797195961876471822),(1495,837755296490455054),(1496,138548129783824),(1499,106115422855313),(1500,50029725360142),(1501,1134992877669023791),(1505,1035927980054863896),(1506,102266796204086),(1510,391856601444909081),(1512,8854941601973519376416),(1518,126458199466074),(1520,1117010365802012700),(1524,869297544769151121),(1528,1080992565912625264),(1535,1022435325195247754),(1536,136355684073591),(1541,9298212957725321977899),(1544,1080990362393010288),(1546,1089997567486255182),(1547,113262180917326),(1556,869297544030822539),(1564,463918595676954641),(1565,102264246067216),(1569,1090000867967713418),(1581,445710404151635808928454230045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577352 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f414580390df1 0x14da01cc3ad0762 0x160a145c53d0776 0x15f2285c1150776) (w 0x25a4145850b022a 0x13f436d884f0086 0x13f627f83b109ea 0x100e19e84450805)) (q (w 0x992122c2450a59 0x287c316444580b6 0xdb431f8635086e 0x191c31a80f10b3e) (w 0x6bc19081ab135e 0x4ec20183f9075a 0x142e465866c89ff 0x194c3008ae30bcd))) (q (q (w 0x17ac43285de8a2b 0x1d3c1d245178aea 0x145428b89510cea 0x25442fa451581e2) (w 0x1b6c28a868f0cba 0x232c028821b0482 0xcec21a8c430866 0x119c25286f907f2)) (q (w 0x23bc26a83410626 0x4ec09f83f109fe 0x26bc1d683b10346 0x162210dc1ab035e) (w 0x1a5a19dc67b10ca 0x89c1a0834511de 0x85426f8696844f 0xe421f8c1d9086a)))) (q (q (q (w 0xcec2a1834111de 0x19741f885d906ba 0xec422781a30392 0x89c0d581af135e) (w 0x19ec07881a301be 0x6bc4d783b10b12 0x113c27242278356 0xcec01580748677)) (q (w 0x3c40d182270c1e 0x89e0d581af135e 0x243c2f589c70abd 0x160457185748677) (w 0xa3c25384670676 0x113c10d83b104ba 0xac0d581af135e 0xcee113821b095e))) (q (q (w 0x86c0e484ef095d 0xd0610a896b0582 0xd042c087c30ae9 0x129c23380f10762) (w 0x6bc4d7844f0436 0xaa436043418356 0x4ec09f85810a92 0x86c1a081e70762)) (q (w 0x1874090879a8553 0x974154890f0abe 0x8541a081e7095e 0x486113821b0676) (w 0xad406c88970c39 0x6ac0d186050abe 0xaa610d802b03ce 0x3c4154836d10d1))))) (q (q (q (q (w 0xaa60d581af135e 0x1604158836d104d 0xec40d182a90aee 0x86c253846701e2) (w 0x6ac0d789af089e 0xcee03a85768553 0xcec1b680f110d1 0x68c1d881af135e)) (q (w 0x181219dc2a90356 0x484154833b00ea 0x6bc4d781a3044e 0x10c17c41218356) (w 0x74015861b042a 0x89e49b86688347 0x484257825d0345 0x1be2090c21b0392))) (q (q (w 0xe242cf88cb0672 0x6ac0d789af0242 0x223c4564121875a 0x1bdc01141a384fa) (w 0x9f619288248437 0x8b606a822d01a1 0xaa606e80e50aed 0x1be217cc6170df1)) (q (w 0x992192c3b10af6 0x181219dc5c50e7e 0x1612154ca890552 0x1f621a0c53f022a) (w 0x4fc17383030242 0x11bc0bc43918056 0x15f4160861882f3 0x12960c2865887e3)))) (q (q (q (w 0x179a0f2c25d03c9 0xf3608580ad079a 0x137e01582e90fb1 0x13be2f0811d0a59) (w 0x13fe30e811d0a75 0x6ca28acb510bd5 0x4740b3451782f2 0x190410a80850a82)) (q (w 0x157631185b50d06 0x1a5a2bfc06516bd 0x161a2c0c66905fa 0xd4c1a3458f822e) (w 0xd4e03284bf068a 0x18c225fc43909ed 0x120c31a81b5836a 0x6a4498837b0dea))) (q (q (w 0xeb416e802b042a 0xdb43ae844c8907 0x167c31f86470c76 0x3c437a8635111e) (w 0x120c26a83ad08ce 0x1136219843705ba 0x108c0c780511885 0x4840bd405185ba)) (q (w 0xad407782dd008e 0x262c21e8a7f0316 0x1441d882dd027e 0x9f433a4047889a) (w 0x19ec33e86770cc6 0x5ec49b858082f7 0x291c129839b0956 0x85421e8027038e)))))) (q (q (q (q (q (w 0xad402580d90562 0xeb4498837b165a 0x11c26781af0352 0xb741d88051089a) (w 0x2841cd40278056 0x45c17e810b0ca2 0x15f4329865d0c32 0xad41bd80d9004e)) (q (w 0x85402381a91262 0xeb41d882dd0056 0xbf43284027889a 0x197431686f911ce) (w 0x85417e40478ca6 0x233c335404b8056 0x97402580430c36 0x4fc23f83f9095e))) (q (q (w 0xac0138439075a 0xbf4113404b8df2 0x12c37382b501b2 0x144013804705ba) (w 0x12e0158215089a 0x3c402580cf06e5 0x113c47f404b8056 0x854078804b0cc6)) (q (w 0x4ac318404b8056 0x11c02586350c7e 0x8542268051004e 0x223c48140478056) (w 0x6d2013c027008e 0x9c4898635111e 0x299a013c02b042a 0x9c206836f0486)))) (q (q (q (w 0x5441ef402785ba 0x1b32023c4d9064e 0x752025cc011346 0x14615982b50416) (w 0x12aa095c2871361 0xf0c30441518dca 0x14140c4417b8c16 0x6a639485788313)) (q (w 0x24720d7c2cf16c5 0x5844e241b5859e 0x11bc21081b500da 0x188c08e854082c3) (w 0x89e21b861e8417 0x1392129c0e5068d 0x7340a9427d8056 0xd2c01688b282a7))) (q (q (w 0xb4078827c8567 0x3c2159c2b30696 0x12b413e40898112 0x2423886f485bb) (w 0x10cc1e8845c864f 0x141bc8327086e 0xc7c21687c6868f 0xc9e1938437068e)) (q (w 0xc9c21b875d05b9 0x61e0c382b3030e 0x22213cc2790481 0x10cc04442dd8852) (w 0x244046818c864f 0x23610787f915f2 0x2462af84b50ad9 0x75c05c87d702b9))))) (q (q (q (q (w 0x45c28e43478056 0xde61ae815c86e7 0xdcc2cc43df8056 0xfe6423807286e7) (w 0xe2410a8be111fd 0x15ec3cf89a7096a 0x1612210c2ef13b6 0x15d45bf84970756)) (q (w 0xdf421083750f8e 0x269c1b083b30706 0x276c0eb857b0f3e 0xbbc024858700e6) (w 0x162c24283b88093 0x22c47842ef8962 0xd7c1b882aa8773 0x1ec415543718fb6))) (q (q (w 0x125431d83708843 0x1244067842b085a 0xdc611b8497003a 0x33c24b80230039) (w 0x542226c2370922 0x33c237844f9252 0x8dc36a82990922 0x113c067447f889a)) (q (w 0x8dc36a82990922 0x1364263444f889a 0x125423f869309b6 0x295a227c44f08ce) (w 0x3d422784190866 0x11fc349844d06e2 0x149a1b8c237092a 0x4220cc53b0946)))) (q (q (q (w 0x296a170c2e105ca 0x474583444d85be 0x72403681db0a8a 0x88c31381c7133e) (w 0x235c19041db84ba 0x76c0cd87bb12b6 0x9643ef842f0d3e 0xc0ad80bd134a)) (q (w 0x19f2001c02b0c96 0x197c1cd836908aa 0x7fa0adc6990982 0x13e428480af04da) (w 0x19242de807d0002 0x189c10a82370712 0x147c150803f0056 0x600b84470982))) (q (q (w 0x20400080030ff5 0x42c02b80a102b6 0x1a642608299021a 0x13040158215032e) (w 0x2bcc1d140018d32 0xb042c5843b0cbe 0x43401586270c96 0x19ea000cb530002)) (q (w 0x1e6423440039386 0x74402d802b0bea 0xa443ce8568807f 0x114c288830504ba) (w 0x17d4067803f0d3a 0xac3a5403f8056 0x238c001869680af 0x15c2b480d30522))))))) (q (q (q (q (q (q (w 0x16c01f865d003e 0x23c0f985d90a86 0xe04382090116 0x238c3518b0f0701) (w 0xa4414785c50a22 0x2fa401a403f819e 0x2fa41104035807e 0x15a405180cf0f8a)) (q (w 0xc01a802b0bea 0x23c0458209010e 0x236c180400383e6 0xac00182190446) (w 0xd606781308007 0xb5401fc87b03a9 0x138c35186a51532 0x1a74001803509ce))) (q (q (w 0x138c37b86a480af 0x10a4337407d8c8e 0xd41c682d512e6 0x1bea001c00300ae) (w 0x10b432e867b003e 0x15e00185d90c1e 0x15a401585230be9 0xec42c480df13da)) (q (w 0x7e001801f0c1e 0xac2fa80a30465 0xc30784330cba 0x20617485890bb2) (w 0x25fc04081730ad1 0x7e00f82e305ce 0x3c415d82e90209 0x19ec00f8697030a)))) (q (q (q (w 0x139c35185d90c1e 0xe3400180570d3a 0x171454f8bac8103 0xa1c4bf807d0606) (w 0x1a5c0408301051a 0x1a7427386a3003e 0x183c2ec838d00ae 0xe01a867b0006)) (q (w 0x3c400182150341 0x7e1c688fe8007 0x23fa01ac4390005 0x1be43524057896e) (w 0x18940f0869d0756 0xc067864707d6 0x1a7203ec697161e 0x26dc21786a306c6))) (q (q (w 0xd4347870912fe 0x33c00f80030f9a 0x33c272807d161e 0x16cc285401f961e) (w 0x197401a868f0cf6 0x7c18f83570672 0x10d4001401f8d2e 0x24447f4003803e)) (q (w 0x5340e88956803f 0x1f65798524806b 0x159425985b70ac5 0x2062b5856d09c2) (w 0x202043c1cd0a49 0x8c1fe40818852 0x10ac2168081013a 0x2042ac89128103))))) (q (q (q (q (w 0x23e01180028103 0x75a057c3d90e6d 0x6440eb40cf8762 0x85425e41058ab2) (w 0x54c42d41318006 0x155c2a58af30a4a 0x155410a85590ac2 0xb041b5415b820a)) (q (w 0x158c082815b0a92 0x2042b38131091a 0x4162a980030aaa 0x15640eb811d00f9) (w 0xd74292407d8aaa 0x1f42a9855f1672 0x1f608280231132 0xb447f84371785))) (q (q (w 0x85404880230696 0x10c42b2407d80fa 0x41604085670f0a 0x85408282b90ac5) (w 0x41603e840f0ada 0xc62098c3c31105 0x51c0a7813501c2 0x153c0e78065037a)) (q (w 0x156c0988565086a 0xc0c8889b0ac6 0x38c2af833700fa 0xb3416582c90a92) (w 0x155c2a5856d020a 0x2042b385590ac2 0x5c18c407d8aaa 0x226c2ad893b0216)))) (q (q (q (w 0x33c2b0854b0006 0x3742ac86f9066e 0x1f41d885490abe 0x5e2ac807d0436) (w 0x158c2ad80350a9d 0x15442188433086a 0x2042b380170056 0x15245dc855e806b)) (q (w 0x122c1d5856d0762 0x5c01585510ad6 0x2042b3805b0aca 0x2e142af407d806a) (w 0x1f436d843b0ab6 0x7a01ac0350aca 0x139c2ac83610df2 0x154424580810ace))) (q (q (w 0x149200fc0170056 0x7e2b5801f006a 0x69c1c8876f169d 0xad201ac2d5007e) (w 0x2fc52489ff147e 0x26bc0bc89090f66 0x1f616a802b0046 0xd600f8035002d)) (q (w 0x228c1438bb714f1 0x69c26e80230b8e 0x7c00b80810ab2 0x12742664035806a) (w 0x23941b340bf80ba 0x157c264856c819f 0xd8457986f90a92 0x15640118003019e)))))) (q (q (q (q (q (w 0x154c00b802b0aa2 0xf42070c081006a 0x11bc28b81511026 0x4164ff802b015e) (w 0x2042ac84dd01c1 0x2594001401f803e 0x14b402e85e68103 0xac0ea807480bb)) (q (w 0x1f6203ac13f05aa 0xac18083030686 0x1d62070c13f05aa 0x3c06186f9067e) (w 0xec449880ef1492 0xb54015805103aa 0x1460708075027e 0x26ec4b2841102c1))) (q (q (w 0xb54015846f135e 0x23b203ac44300a2 0xb5403a802b03aa 0x1d4111830080eb) (w 0xfc158407585aa 0x17ca03ac2d500ea 0xa72061c567014e 0xf6c4c98779009e)) (q (w 0x1d401587d9045e 0xc02027c2d50602 0xb54028804f0ae2 0x4440728676809f) (w 0x19641ae853e80a3 0x171a03ac06500b6 0xa3c11d84470886 0x29c00e40e1842a)))) (q (q (q (w 0xf744da84eb0496 0x10ac2b2868b029a 0x110c11d81fb01c2 0x85401585f109b2) (w 0x244a070c6950c7e 0x244c60540ef8c7e 0x182c070878f09c2 0x4c634a863f036e)) (q (w 0x26c2077c0ef0d29 0x2a5c2888a7b13de 0x3bc34d84e10d32 0x3be10a86950262) (w 0x74c476807d0df1 0xb5402783b113da 0x28c028407d8056 0x182c01585f100ea))) (q (q (w 0x2b4c271869b00fa 0x5f431f80ef087e 0x107a028c565042a 0x144147879f0072) (w 0x10fc2718ad30d36 0x6dc10a863f01de 0x17fc48983c880a3 0x7203ac051030a)) (q (w 0x1cdc4658003076a 0x1be4302833d0672 0x1bdc30085ff075a 0x85401585ff00ea) (w 0x13a03ac051030a 0x85403a807d8346 0x193c270864a80eb 0xb3c4c9830081df))))) (q (q (q (q (w 0x1e241584131842a 0x51e2128660826b 0x1fcc001836d074e 0x3bc1e887db04f6) (w 0xd6c10a8a970856 0x1444098838681df 0x2a4c5584131842a 0x85401582871232)) (q (w 0x5462e38214829f 0x111c10a8511029e 0x4ac542414f8476 0x3bc098842b029e) (w 0x144403a805102fa 0x272077c35b042a 0x741af81318856 0x854015835b01de))) (q (q (w 0x171c5db827e81df 0x167c26e80231146 0xf8410a802b003a 0x56e168882a829f) (w 0x5862a384e30a81 0x52c0fe81f70301 0x13641248247028a 0x1a0c32080c3028b)) (q (w 0x52e10a802b09c6 0x19342b680a70289 0x17ca0a2c14b0d12 0x85401585f909c6) (w 0x97414781448297 0xf8410a80030b8e 0x15b20a2c14b029e 0x52c0a784d90f4a)))) (q (q (q (w 0x14e412e82d113da 0xf844ff81a71056 0x30c1234197842a 0x9740f9819709c6) (w 0xb4429c89ed0562 0x5144ff81a71056 0x3bc1f0814f0296 0x5f410a802b09b2)) (q (w 0x602077c07500a2 0x97c13381fd008e 0x136405382490496 0x5340c285fd0c0e) (w 0x154c1478150808f 0x8ec2238215008e 0x11e0c28609083a 0x4c61af842d0261))) (q (q (w 0x10ac0bd8047003a 0x1074271860d0476 0x1d40778aa91816 0x1440c282150056) (w 0x193c2718642808f 0x2ab4051803480a3 0x17cc27385f6806b 0x1ee203ac2150056)) (q (w 0x4240dd40ef806a 0x11c10a81ed0392 0x10ac3618ab08213 0x13842fb414593ea) (w 0x1ab40b0414f8bf2 0x5ee271856c82a3 0x5420c0c0a3003d 0x724180827f03c6)))))))) (q (q (q (q (q (q (q (w 0x5460848215008e 0xac1c7887b042d 0x1ab41324197842a 0x8a4356833a8337) (w 0x65c180822302e2 0x4240e48047042a 0x1f410a410982a2 0x85203ec1510212)) (q (w 0x1f603e81098606 0x7e051801f1559 0x5460b08115021d 0x65e34984e30d19) (w 0x5444db82e10271 0xf8410a802b11e2 0x854538882a82a3 0x1bc01e41a187c2))) (q (q (w 0x544002800b1052 0x4ec16881b111e2 0xac00e80ad0342 0xf8411281b7042a) (w 0x10dc1ac80650296 0x11641f384a6807b 0xee20a8c39b073e 0x29c4415815105a2)) (q (w 0xf8411282150056 0x29c40ad403d807a 0x854015803d042e 0x92a01ec3e1044a) (w 0x5461cd801d015a 0x854168827f0609 0x22c049815082b7 0x65c0a6815b11e2)))) (q (q (q (w 0xac26c814b007a 0xf603e81f3042a 0x22e54783af0359 0x1b44db829f0791) (w 0x135c01e82d505ce 0xaec0f98047042a 0x66a01ec07d044a 0x24c03681e90116)) (q (w 0xac16a88f1042e 0xbec0e48225008e 0x1f401e81ab042a 0xf840d3821482a3) (w 0xf40d581511056 0x1b8201ec07d044a 0x2da44c380350226 0x2a5c414892f14f2))) (q (q (w 0x111c10b82d305a2 0x89410a802b0476 0x10720a8c03d00fa 0x135c1c382d1053e) (w 0xaec0f98047042a 0x56e0a8807d044a 0xac4788093040d 0x66e10a842b07a2)) (q (w 0x53e10a802b029d 0xc1412e8035048d 0x247c0a7802b09b2 0x7cc0cd8035842a) (w 0x54401e815b00fa 0x66c01a82168337 0x854015815102b6 0xd603e822503e6))))) (q (q (q (q (w 0x7240d581eb0289 0x11c10a802b006a 0xd601e807d044a 0xb5447880131225) (w 0x85401a803d0056 0x2c5c001403580fa 0x1f626b8b16807b 0xa0a2c1c90d85)) (q (w 0x10740a8c07d1322 0x8541828829029e 0xf4415d8035008e 0x5440a7415b87ae) (w 0xf5c1e88035008e 0x17ac251824e82a3 0x38403e892b0aea 0xac0a8823b051a))) (q (q (w 0x85415d843f008e 0x180402f8bae80fb 0xb942bb811f085a 0x14bc2a9828d130a) (w 0x854115807d083a 0x1f610a830502b6 0x47c10a802b01dd 0x24bc5b48aaf14f2)) (q (w 0xb4c015828f051a 0x1f418282cf05a2 0x6940a3407d842a 0x53c15b814d085a) (w 0x1a4203ec04700fa 0x386215869309c2 0x38454b842b1561 0x3be10a82d1059e)))) (q (q (q (w 0x10ac3048b170bdd 0x85401584d70476 0x1f407782bb008e 0x85203ec07d01c2) (w 0xd9403e40e18f9a 0x724356407d8212 0x10ac50e804700fa 0x85403e81ed0056)) (q (w 0x11c03e81c90372 0x3be232800280fb 0x1dca08fc73500f9 0x128c2ff4147808e) (w 0x18d42bd81991532 0x6dc10a800f0c7e 0x53e08f807d006a 0x47c1a580471395))) (q (q (w 0x85408481ed0392 0x261426b8c5a823f 0xba417382e316d2 0x11c08f82bb05aa) (w 0x1f6a0a8c21500fa 0x54409d83ad029e 0x47c10a807d05d2 0x47e4708a9880fb)) (q (w 0x1a520a3c1470211 0x20aa0a7c69b09c6 0xb44167827f1036 0x138c33c4151842a) (w 0x53c1a2847302b7 0x65c21b8359069e 0x53e03e814b029a 0xac06180a702f5)))))) (q (q (q (q (q (w 0x6fa053c14b042a 0x852061c047029e 0x1c9c01e414f94e2 0x53c4c28b8b1232) (w 0xd4023802b09ae 0xb8c17382d50576 0xf610a81470186 0x246453d877f1561)) (q (w 0x1344254414f930a 0xac01e814f051a 0x30c17182e705aa 0x5d201ec215028e) (w 0xb54015814f051a 0x51c06182e305ce 0x2da20a7c03d042a 0x53c1fd89851122))) (q (q (w 0xaec02384d7007a 0xb8c17382e905aa 0xf610a81470186 0xa8c06fc0df15b1) (w 0xf41e4816b029f 0xaec06182d505d2 0x11c10a84d7028e 0x53c1e4403d80fa)) (q (w 0xec40b5804709ae 0x422023c07d07c2 0x30e10a82d5023e 0x85408481e30889) (w 0x30c02382bb007a 0x1f41f081b7006a 0x8545868228823f 0x8540f48444828f)))) (q (q (q (w 0x47c4dd81470606 0xf8406180470576 0x1f401a81b7042a 0x14d437b4035807a) (w 0x11e4b4805b02c2 0x85401e807d03d2 0x47e02d81608187 0x85414680c30609)) (q (w 0x1bdc54240c3806a 0x854200814100ca 0x30c01a803d00fa 0x20ac10f8300828f) (w 0x1f410a814704fe 0xd6201ac0c3006a 0x30e08f806506ba 0x30c10a85c5008d))) (q (q (w 0xd601e807d006a 0xf60b8812103e1 0x1c9c23781230365 0xb9c1718228808f) (w 0x138c309407d842a 0x13644b740c38c1a 0x18ec0fd814d0b3e 0x13b423284310006)) (q (w 0xc5418b80350bfe 0x85401585e50026 0xc5418d82aa823f 0x1441cb804e8243) (w 0xd410a811f0852 0x1462ac8311062a 0x2b8a08fc15b0cfd 0x7ec3e2814b117e))))) (q (q (q (q (w 0x48e053814b09b2 0x9742188793032d 0xd4053814b09b2 0x53e4ff8214828f) (w 0x7a40aac43102a9 0x14e4182814f1056 0xc2198359028e 0xd410a83890246)) (q (w 0x8c47a411f823e 0x10c421982eb013a 0xd40a88154813b 0xfc12e81348247) (w 0x10cc1ac81230602 0x74053811f0186 0xac26c814b013a 0x145a01fc035042a))) (q (q (w 0x854237814f1026 0x343d78c42813b 0x1f3c01a809d034e 0x6dc01f80510f3e) (w 0x134c2dc409d842a 0xfc0db8215013a 0xf4181409d80a2 0x6dc04e82e70fd6)) (q (w 0x85401f80510f3e 0xd201ec0350852 0x10c401a403f8852 0xf421483e080a3) (w 0x139c2b3409d806a 0x4fc1d689fc814f 0x38604e80e1036e 0x38432584e70c85)))) (q (q (q (w 0x190a070c03d007e 0x101432584e706ee 0x5345468264823f 0xbfc35d81c903c6) (w 0x1d403e82290862 0xac01e80e1052a 0xd42148035042a 0x38401f83e081c3)) (q (w 0x29c2b540e1807a 0x48e26f8214814f 0x4a413280590379 0x192434381c903d2) (w 0x92412e826b060a 0x5340b2821509b2 0xa8c0bf818300ea 0x53426c84d70496))) (q (q (w 0xaec03a80510d76 0x1f6416a83c901be 0x48c0b582150056 0x27401e80e1027a) (w 0x29c01e80750146 0xf601a803d0852 0xac1dd884f0039 0x2adc132805f0d76)) (q (w 0xf843cf82150dee 0xd42188035023e 0x7ac48f4035807e 0x843a180d2807f) (w 0x1dc19f803b000a 0x27b441481730e92 0x85401e8035051e 0xf2a01ac5bb0043))))))) (q (q (q (q (q (q (w 0x8a421a81c3100a 0x4240ec81e103ba 0xee10a80210db6 0xf2456c80a310e1) (w 0x8a428380a70076 0x7640ef807504ca 0x1b6c08481e103ba 0x2a9201dc2150042)) (q (w 0xa1c486403d8302 0x374405810a80a3 0x27b401e81df01ee 0x85401086db0076) (w 0x1441d88b6880b3 0x8436d803b14aa 0x1b6c0ec8059042a 0x2462028c2150042))) (q (q (w 0x76452a802b03a6 0x8436d803b0886 0x8541818051042a 0x8438486da80a3) (w 0x14452a8987042a 0x1b6c01d84430802 0x1b6c21a82150042 0x8404a403b8042)) (q (w 0x10ec534836680a3 0x7740ef82fb00fa 0xec01086db03c2 0x1a40e34059842a) (w 0x293c00680070f3e 0x8436d843b0f5e 0xb8c173814100b2 0xea006c2150076)))) (q (q (q (w 0xba40018a8904d2 0x23c202cc2150076 0x16404580470126 0xb9c015800d051a) (w 0x85401d82d505c6 0xd143b5400d80a2 0x2a2456c8ad3156e 0xec174843b085e)) (q (w 0x1b6c1b48051001a 0x1172023c2150042 0x10e41e8803b0fa6 0x11c02880210db6) (w 0x7ec367400d801a 0xaec26b800d0006 0x3610a803b05d2 0x77401a89b700e9))) (q (q (w 0xb9c48c80210db6 0xec015800d05c6 0x8442d400d842a 0x843b486da808f) (w 0x3417182e7130a 0x14610a803b05aa 0x34028842f0791 0x8436d803b05aa)) (q (w 0x10bc1f0400d842a 0xee01086db001a 0xb4409c85290185 0x20a413f87410e0e) (w 0x8436d83050606 0xd40a5803b042a 0x172c1804051801a 0x764415827f0076))))) (q (q (q (q (w 0x1440ee8035001a 0x100c01086db042a 0x1b6c02881dd008e 0x224c006c2150042) (w 0xd600688fe8043 0x1c04152403b8daa 0x3b421c86d51802 0x147c05d804a808f)) (q (w 0x3004366820f134a 0x11e02384390daa 0x1b52025c0b9052d 0x11e02384391046) (w 0x10d40238b9511fd 0x1b645874047801a 0x2e00580050032 0x1782028c00d1419))) (q (q (w 0x111c3b68723068e 0x1e7c31482c501b6 0x1662bc815d0c2e 0x8c41ba8471137d) (w 0xa641a382410912 0x1a60eb815d0c2e 0x1c14011c35d0045 0x57402c800300d2)) (q (w 0x164006805680b3 0x57430b879f0c52 0x8c024804280af 0x8c2024c15d022e) (w 0x1c8202cc0430912 0x19a02cc059068e 0x79c046861f07ca 0x10c38284930506)))) (q (q (q (w 0x15c2fd80590046 0x1260eb815d0092 0x1663cf83f9134d 0x340ae80490c2e) (w 0x1d6006884680d3 0x1a408b857b00b1 0x126006815d0092 0x1662b284b30ad9)) (q (w 0x1a633084b30cb1 0x183203ec4b30d15 0x22e309860b0756 0x149202bc0570bf5) (w 0x1812049c11d0236 0x3413a409d95ea 0x30e00684bc814f 0xa06dc0650c59))) (q (q (w 0x1b6400140df88be 0x3de22383ce81c3 0xdea084c00d05e5 0x34263411f888e) (w 0x4a600684ca8247 0xa09ac20f0005 0x84c001413988e2 0x52e00682f4828f)) (q (w 0xa0a7c4470e3d 0x1f7c00141518ff2 0x56e006839282ab 0xa0b0c00d0f05) (w 0x111c473416590fe 0x5d622388e482d7 0x5ba0bdc00d0751 0x1c9c001416f888e)))))) (q (q (q (q (q (w 0x60622389aa82ff 0x115a0c1ca3b0005 0x29840014197801a 0x68652d80028337) (w 0xa0d1c8b50005 0x111c21341a5935e 0x6ae4a18002834f 0x1aba0d8caf90005)) (q (w 0x111c3ae41b3801a 0x6fe00685b68373 0x30520e1c4471801 0x111c5ab41c7888e) (w 0x766223898883ab 0xe2a0edc5010005 0xabc00141dd888e 0x7862ed800283bf))) (q (q (w 0xa0f5c7010005 0x111c07f41ed90ae 0x7c6206800281ff 0x59a0fbc8870005) (w 0x3417e4167801a 0x7f63f2800283f7 0x2cfa0ffcb990005 0x111c19a4207801a)) (q (w 0x83e57880028413 0xc720d6c1ad0005 0xdbc0014213801a 0x85e006888a842b) (w 0x3c2016c02d0005 0x70400140f1888e 0x6360c680028383 0x2c3a079c0f30005)))) (q (q (q (w 0x90c0014219888e 0xa601480028437 0xa10fc5170005 0x11ac001417982f2) (w 0x3600681528443 0xa0a9c44d0005 0x6d400141af835e 0x2360468002836b)) (q (w 0xa0c8c4470321 0x111c06740af815e 0x4160828002819f 0xa011c0230005) (w 0x12400142238512 0x12624980348007 0x52a114c48d0069 0x3fc01a422b84c6))) (q (q (w 0x8c60788034845f 0x8c2119c79f0a59 0x464296423b891e 0x179408a82328487) (w 0x8cc1d885748467 0x91e2e680348467 0x35a127c1490da5 0x1de0f180771272)) (q (w 0x17dc5db8a1b0bbd 0x1dc182828f1272 0x179401189bf070a 0x1d203bc2330bf2) (w 0x26fc1c185eb049e 0x1dc11985f90bca 0x44c2a881150a5a 0x45c2f040778aea))))) (q (q (q (q (w 0x2bca03bc57500ee 0x93e03b81e38bca 0x13ba01bc03701c5 0x24cc2f7425f849e) (w 0x170c02f83631386 0x12d449c85f70e0e 0xcfc2f580d70e62 0x8cc2fc85f306ce)) (q (w 0x93c296825f00ee 0x179403b83dd0bce 0x17e03b85e512ba 0x177c02980e50dfd) (w 0x1c1c15a84b500d6 0x3e448c83f70bd6 0x17e40b981030202 0x13bc02f80990466))) (q (q (w 0xc2029c24f00ee 0x170c03581d1127e 0xcfc49c80cb0e0e 0x40c07183010672) (w 0xf742f984ef00ba 0x164c127852d0bca 0x1dc02f809700a6 0x26c2f286f48063)) (q (w 0xc6018807700be 0xc42a8824f0485 0x14e57680348063 0x23a02fc5e512b9) (w 0x8c2035c6d301fe 0x64400e407796ee 0x1dc2f28231091e 0x28140f1805c8133)))) (q (q (q (w 0x17ac02f85df0062 0x7406680348197 0xc44f9895d011e 0x179406582990132) (w 0x32e1d885f9096a 0x32c02f806b0069 0x17ac1d885f9096a 0x17404787aa80d7)) (q (w 0x2640f1803100be 0x12b401a405d80d6 0x1ae07880a680bf 0xe14069880f16c1) (w 0x35e3a380348197 0x156207cc3611015 0x3e419286f90226 0xac035823281f3))) (q (q (w 0x3e61d880f881ff 0x7640a180f707dd 0x10c12e828f157a 0xce419f816b0106) (w 0x4fc37c84fd067a 0x8cc27a83ad01f2 0x2612041c15d0056 0x1d2414289870422)) (q (w 0x13f40b58043009e 0x3e427a8039067e 0x13d437c808302ba 0x45c07f82f88073) (w 0xe601c8361064a 0x81a041c0f1045d 0xd1433e40f78142 0x12043db862881f3))))))))) (q (q (q (q (q (q (q (q (w 0x40612e810881ff 0xd2081c2d30605 0xdf41394109864e 0x3fc24085fa8227) (w 0x45e43c803481ff 0xe5a0a1c37108f5 0x47c04741738226 0x9dc5318066823f)) (q (w 0x101c326413f827e 0x74608988608323 0x7661858309018d 0x78e31780ad0ba5) (w 0x81e186830b04a5 0x81a108c1d90c55 0xc2435842078986 0x8be31c8495061e))) (q (q (w 0xc08e8af30a65 0x8ba119c615060e 0x17240ec862b086e 0xd4250843503b3) (w 0x10e431c41e383c6 0x7660ec81e3092a 0xe920f1c50f0305 0x178c16e830d0616)) (q (w 0x23a117c63303b2 0x7642f1802d0696 0x29cc01381908487 0x2341e883ed0346) (w 0xc3c185863d0486 0x7642f1822f0c82 0xac08086148323 0x40615d81d90bc6)))) (q (q (q (w 0x4ec0ed845b05d9 0x404420819b027a 0x23420981a103fa 0x17240e78431026a) (w 0xac30a8191086a 0x8bc32081d90bc6 0x4d442282548203 0x10d42e481cf005a)) (q (w 0x178c01586150322 0x4ee117864103b2 0x58c0178251073d 0x4040c884350862) (w 0x7642f1813b0502 0x28411981f4805f 0x10d42e4802f04b6 0x4d4015802d0322))) (q (q (w 0x632017c1d90bc6 0xcac05081018d7e 0xc3418583090912 0xbc32481d90bc6) (w 0x40209dc633096a 0x7642f1830d0616 0x406319864d096a 0xaec138811b0295)) (q (w 0x2e405e80f30aae 0x193409d862f0202 0x7642f1802b0c2a 0x1722080c02f0c92) (w 0xb7c25c81eb03ea 0x2f405d80f30a1a 0x4040ec85e30172 0x122419540bb8142))))) (q (q (q (q (w 0xc3418480bb0c5e 0xbe050802f0c92 0xbc0ec802d0bc5 0x7c40138ade805f) (w 0x90c04684510342 0x4d412b816d0202 0x7642f1802f02aa 0xbc10385fc805f)) (q (w 0x9f42f1402f8c66 0x18e4017848d03b2 0x10dc017c02f01e2 0x10e42e440bb8422) (w 0x1eba017c02f0176 0x110205dc13f0192 0x32400340bd8862 0xacc4b481108193))) (q (q (w 0x55403c80a117fe 0x55c0b881770db6 0x32400381e30306 0x29da014c0290336) (w 0xe242a6871b0236 0x16640f081b1119a 0x3b407580d908b6 0xb6c01481350056)) (q (w 0x6840a980fb05ae 0xf8a014c0ed01b2 0x3c404740798236 0x10423b40c98866) (w 0x1674417824b157a 0x46429840f3805e 0x1562049c0930aaa 0x10c443c40fb94ba)))) (q (q (q (w 0x4ee1d6820e8203 0x2fc209fc1e50295 0x54e10c8019026a 0x34a064c0c90895) (w 0x25e04b89fb02ee 0xbdc0a581690471 0x55623e882e81a7 0x4e44df86f506cd)) (q (w 0x4e6147814914d2 0x1fa0a4c02f09e5 0xbc0b3407f805e 0x6e017801a82af) (w 0xd2006c02f0019 0xa4c124402f81ea 0x59e07a85f30db6 0x23a014c02903f9))) (q (q (w 0xb4017416983a2 0x324047834b03a2 0x32614c8240805f 0x26620a1c2370285) (w 0x125c125411f823e 0x5c62438ac282db 0x253a064c20d0191 0xa64359418386b6)) (q (w 0x66e24780348323 0x43417b829b0375 0x6c6196853e8347 0xd20ddc1c30069) (w 0x29c01841d98432 0x43405387f683b7 0x1bc401a41e19542 0x796078822883c7)))))) (q (q (q (q (q (w 0x154a0f8c6cd0069 0xd2103c6010f1a 0x1b340f1420d8372 0x163c579820a83c7) (w 0x1882105c6230c86 0x125c028420f8f7a 0x10e4218819c80a3 0x14840cb859e833b)) (q (w 0x4bc0ce81c1031e 0x63c2188198831f 0x1442d5418f8872 0x10c42d185210b3e) (w 0x4bc0c78593086e 0x1c7405686ec80a3 0x12540a6824b0142 0x10d42208034831f))) (q (q (w 0x144c0e08593092a 0x1b6a0ccc12f00a2 0x164c0f98199031e 0xc5409981c101de) (w 0x7940288513025e 0x11d20c7c0510a26 0x193c19285ab0f52 0xac0f985991086)) (q (w 0xc6c09981f701de 0x165c0bd8597062a 0x144c097817d031e 0x1ea401a405180a2) (w 0x124c15586ec81df 0x4ce28983150636 0x1420c7c4350881 0x7bc4d280518026)))) (q (q (q (w 0x67624280348333 0x1940e0c1cf02ad 0x17ea0fbc6db03df 0x38a108c61d01ca) (w 0x8be4ae808f02ea 0xbbc2c34233911e 0x10cc1a042398b1a 0x15142a3818107ea)) (q (w 0x1d5c11c81150a82 0xe427a89b506ce 0xd5208ac1310466 0x452098c08f0226) (w 0x8a08ac13101e2 0xc408a806b80d6 0x50c01a41158056 0x8ce57980928303))) (q (q (w 0x38c0ae423983ae 0x90e19f8009022a 0x90c0198af303ad 0x8e2019c009022a) (w 0xefa121c009022a 0x26c37a80e3023e 0x2dc0688009000a 0x34404f80330486)) (q (w 0x1412180b7045a 0x25c4f540058066 0xce00280b313f6 0x5600a811d0b31) (w 0x5ca04bc11d0a7d 0x3ec11c409b8652 0x2ce0a78034813f 0xe242cf83c7137d))))) (q (q (q (q (w 0x2dc5798372816f 0x1408a83890b3e 0x5740198014816f 0x27c0028115016e) (w 0x25741bc4005822a 0x140078115002b 0x3c41a381da8067 0x3c1178033011e)) (q (w 0x13c43c4005800a 0xd4019c4a10e8e 0x2de10c80a6813f 0xd2068c18b0db5) (w 0x1f2c01a41158912 0x3a601980e8823f 0x27633f809d0a75 0x15d20aec1fb0085))) (q (q (w 0x6fc308417380ba 0x72c069418b8c12 0x406080803481a7 0x45600281150085) (w 0xd20e5c19d0c21 0x3c40e541d583aa 0x76e07284be8397 0x10e436d8af312d1)) (q (w 0x18b4502836b07e2 0x10ac0e581db0cb6 0x72c0ce867c8397 0x5720cec43701e2) (w 0x13fa0aec19d000a 0x18d403981cb95e6 0x14ba039c19d02ba 0x53c118415d95e6)))) (q (q (q (w 0x76c306407380e6 0x10ac32d842b0cf2 0x6765d381c0829f 0x181c2ca84390db6) (w 0x1982116c1db029e 0xdac16183f10762 0x8b60a7822d0c02 0x19cc329843903ed)) (q (w 0x10dc0a7822d0b52 0x186410884be829f 0x5720a7c437029e 0x1cc001815d8bfe) (w 0x1e9a0fbc14f023a 0x1e7c0de80a1167a 0x196431f806508c6 0x1e7c3304097812e))) (q (q (w 0x1d9c31687ed0586 0x1b6c0e7809706a6 0x394218820b0872 0x10c21581f70986) (w 0x72a04bc14f000a 0x1cc00180970c6a 0x1b4c06b4073829e 0x53c0398431000a)) (q (w 0x1f2c08a4073886e 0x1ce0a780730c4e 0x25e09286df0b69 0x16f432f81ef0d3d) (w 0x67430641158d0e 0x34a092c6070b2a 0x1a845d088770586 0x8c2069c60d0d06))))))) (q (q (q (q (q (q (w 0x676039814f8386 0x9020dec42903b1 0x1cc0c541c38b3a 0x19f40df86748317) (w 0x72e039818b01ca 0x72c15483b10de1 0x1b6c5d3810c8397 0x7663a38327086a)) (q (w 0x7642ef808f0385 0x62c0ce81cb0ee2 0x1b6c1a4865e8387 0x20ecc42f085a) (w 0x1bdc08a86db086a 0xec0f881d90c96 0x70c0e580730d4e 0x4563cf853c8003))) (q (q (w 0x27dc0e1c0650129 0x4520ecc10d006a 0x18ec33a834510be 0xd424389f70f92) (w 0x72c000807303b2 0x121c31d86f683b3 0x7640008073006a 0x7640df869283b3)) (q (w 0x305a000c0730002 0x408687470386 0x600087710396 0x426286f10315) (w 0x93401b809c8317 0x18d415483dd01aa 0x974138855f0172 0x1314072867d0296)))) (q (q (q (w 0x62c161813f0586 0xde00084c50de2 0x1cc01b84c503c5 0x1cc378803b0002) (w 0x47a000c001098a 0x6039800112e2 0x184a01bc00503e1 0x2762ff852f0f3e)) (q (w 0xde03980370001 0x2bcc04e84c30c69 0xdc3788c3b098a 0x408e819d0006) (w 0x1cc366811e806f 0x60008005006e 0x201a01bc19b0481 0x1ce29685e70a2a))) (q (q (w 0x3f204ec1e50c11 0x10d44ac40d584ee 0x126024824081fb 0xe240b5859f0df1) (w 0x8bc1be83b2823f 0xe242cf80a10736 0x5ac117873282d7 0x57a0b5c3890b3e)) (q (w 0x57e0c88aa704ba 0x20e047802b0105 0x90405685d110b5 0x177a041c0830317) (w 0x6762f585e703b6 0x5aa041c02b0106 0x57c0ae411f823e 0x174420586db099a))))) (q (q (q (q (w 0x904056859d0e66 0x1124419411f823e 0x1e7c039415d82c2 0x17ac2f2815d0bf2) (w 0x177c01a80990aea 0x20c08f84ad0056 0x223c082816a8133 0x67404c80830316)) (q (w 0x280439440838056 0x47e2ef80998aea 0x10a041c4370105 0x35a0aec0050476) (w 0xc40028043092e 0x10c4015808302bf 0x30e5bb80c28107 0x586002802b00a5))) (q (q (w 0x582061c02b0185 0x118c60b41618106 0x92410e807e82d7 0x1040a680610496) (w 0x67c0a481888083 0x41c3ca8799008a 0x1b6c1a480a90156 0x42c020810e808b)) (q (w 0x26d419880ca8083 0x1ac1d98113073a 0xf412086f712ba 0x177c2ff80a1015a) (w 0x2574399407f8056 0x11203fc5ff00fe 0x18242ca8405086a 0x11601585df0106)))) (q (q (q (w 0x180402281f50129 0x44199404580fe 0x4628383b10df2 0x1fe04180c30089) (w 0x2a6056808f0481 0x2a42f580fd0bcd 0x10cc022802b00fe 0xaa431a8af280ff)) (q (w 0x1fc085875b0322 0x584022c0450866 0x1b6c37b816a80ff 0x1bc41d882a9086a) (w 0xc40028043015a 0x11603f802b008a 0x2400780130f51 0x35c022c07f008a))) (q (q (w 0x11e423383f480ff 0x295c04d81050f8e 0x2ddc36a80f515da 0x20c015874700fe) (w 0x60402e407f808a 0x114041802b0e8e 0x2b403582408137 0x1ae04d82a90216)) (q (w 0x17c42f589370bcd 0x1fc022802b00d6 0x42035c09b0552 0x3144ef83b30e12) (w 0x284054803d03c2 0x1fc022802b0216 0x46035809b0552 0x442f582450bcd)))))) (q (q (q (q (q (w 0x1fc022802b00d6 0x114015815e8023 0x25a42dd40118022 0x1fe1ee801080d7) (w 0xe6204dc3650021 0xdf45b080cb004a 0x9041af89130766 0x42c1e680a1007a)) (q (w 0x10b403f82a90056 0x26c039809b0022 0x96008842d0056 0x2b4088836500d5) (w 0x9400280430062 0xaa4008802b085a 0x39431a401180fe 0xf4405381aa804b))) (q (q (w 0x11400983150e8e 0x44041802b0bca 0xf60a183aa8023 0x1160bf82610359) (w 0x26fa035c4ad0301 0x1ce57989b51152 0x1b6a03fc1950db5 0x6dc03740838326)) (q (w 0x26e0db843c80df 0x58a054c1c50db5 0x143c36d40ab836e 0x3164d286da8187) (w 0x21d2065c1b70ae5 0x66436d40d7836e 0x3d60db866e81cb 0x1b6a07ec1b70ebd)))) (q (q (q (w 0x7ac36d4047808e 0x41e20486da820b 0x1b6a085c1b702cd 0x3c0284111831e) (w 0x1402140518012 0x29e3a380a68087 0x177a0a1c15b0c61 0x20a4c5ef02f6)) (q (w 0xe4001415b8022 0x1ac0ad40398762 0x2fe05f853080d7 0x1aa0afc1fb0c69) (w 0x14420a41618862 0x15a028c3170626 0x15e008861712ba 0x25a053c161014d))) (q (q (w 0x8940e94097824e 0x8dc022c17f008a 0x182a093c0a702c2 0x58e01a81610d96) (w 0x184442d83630c11 0xf420b3c1610e8e 0x59c093c127015e 0x18340b085ff014e)) (q (w 0x11ea045c1610116 0x22e11b808b10b6 0x29c58981270c21 0x442fd81610bfe) (w 0x182a093c08b0c1a 0xf60b08613007a 0x740e8883f0c01 0x2e0c01e8035092e))))) (q (q (q (q (w 0x58411b808b024e 0xf630680110bf6 0xf4021849702c5 0xf40b48370807b) (w 0x22e02f815a807b 0x125c00e80a70079 0x2d0a01ec2370116 0x10ac03540a78022)) (q (w 0x1ae0a4803d807a 0x60a093c4ad0451 0x28141634149911e 0x1ca42a44161821e) (w 0x59e008820e82c7 0x18a20b5cbc50b61 0x16c20bdc621042e 0x12b41e8804516ee))) (q (q (w 0x17cc00885e102b6 0x2c0c21b803d0bf2 0xc42ef85e10866 0x226401e85f30022) (w 0x8a430f4045885a 0x6060ad84ad0022 0x17e021848f00bd 0xaf415f807b1181)) (q (w 0x6142d6868105ee 0x30445d4848d039e 0x2264219803d0116 0xda03dc181013a) (w 0xd74298403783a2 0x22640088167046a 0x12b401b807a813b 0x44c0d6403782b6)))) (q (q (q (w 0x59e21b807b87a2 0x10cc008809d0c45 0x257407f896c813b 0x3fe44c8011111e) (w 0x12b407f82790069 0x56c219803702ce 0xf404e80d3013a 0xdc0b38899095a)) (q (w 0xde21b815b0866 0x257408e835d0e71 0x1140c383df00ae 0xde216803702b6) (w 0x11601b84a50c01 0x4430083f105ed 0x3f412c4057806e 0x34e093814e813b))) (q (q (w 0x4fc29e8af30ea9 0x187c09084ad100e 0xdc32b86090022 0x53c03580d30d72) (w 0x1ae0a784ad041a 0x23a029c08f00a5 0x124069c06b006e 0x1a4a024c15b095a)) (q (w 0x1a2c09d80c90756 0x4069809507a2 0x44024868d0c12 0x251420c404980d6) (w 0x17ec4bd81a880d7 0x49207ec0370022 0x29a07fc049006e 0x4960248121806e)))))))) (q (q (q (q (q (q (q (w 0xdc246846d038d 0x3fc09241278092 0x324249811481ff 0xdc038808f0482) (w 0x1c6045812701fe 0xdc0458127011d 0x2f74249884c8193 0x3fc03880c90482)) (q (w 0x18b2038c08b0092 0x18dc30b864303de 0xdc00880710b36 0x1c642d80498092) (w 0x442f0816b0be5 0x10c406040c9807a 0x16c40248011006a 0x3fe21880488183))) (q (q (w 0x30606480c10112 0x30401a80ff02a5 0x2bcc2ae40c18192 0x177c02e80988193) (w 0x3f204cc037007a 0x2e9c27440fd95e6 0x2a241a440ff806e 0x3f40e7805701fe)) (q (w 0x33c07ec07115e6 0x30401b848f0482 0x6c02283c0819f 0x29c1e281cf012e) (w 0x126405784310a06 0xdc01e838909f6 0x30426d804907ae 0x33c038815b0936)))) (q (q (q (w 0x2f3403281628037 0x25e01b8206808b 0x3fc03582a90361 0x3f409081cf00ae) (w 0x10c401b80af07d2 0x1c4024815b019e 0x1ae20d80e280af 0xdc4b48161012d)) (q (w 0x6c120805700d6 0x1240ad80990242 0x1c200dc07101fa 0x6c306865b17a2) (w 0xb0c327401b806e 0x16c4247896d035a 0x56c256888f0482 0x185c2ff864310b6))) (q (q (w 0x12400d8317062a 0xe0c4df401b8022 0x12657981d706ea 0x24c14189df10b1) (w 0xc40ad80370022 0x44024803d0036 0xf400d803102b6 0x18fc20b80508093)) (q (w 0x193c31a89371412 0xdd4256803908ce 0x4407d8001004a 0x17fc01e801b0062) (w 0x12401b862d0c86 0x200dc42b0003 0x2e404e40258b76 0xdc01e811e8073))))) (q (q (q (q (w 0xe201ec00107ba 0x1cb404582790506 0x9401e828307fe 0xef201cc00102b6) (w 0x21a01ec0370022 0x1145e681a315e6 0x2bcc29b404580ca 0x168432a84f1001a)) (q (w 0xdc01e8207008a 0x34c1208039004a 0x17c0ad401b8036 0xf7400140258036) (w 0x4008801b004a 0x6e4cc81ac8023 0x4c004813301dd 0x10ac0088037001e))) (q (q (w 0x4614c80018002 0x2012c2030001 0xb640004037859e 0xf603f80008073) (w 0x2022c0e10001 0x3b40004049855a 0x15e169800080a3 0x202fc0eb0001)) (q (w 0xad4000406b8562 0x1fe09a800080e3 0x2043c0d10001 0x51c00040838106) (w 0x24e15380008117 0x204bc1510001 0x293400040998a22 0x29e0d08000813b)))) (q (q (q (w 0x205cca750001 0x35c00040c1976e 0x3460fe8000819f 0x2069c8150001) (w 0x3d400040d7907a 0x38e10a800081c3 0x2066c0110199 0x1144000402d805a)) (q (w 0x19e033800081d7 0x2076c18d0001 0x8840004027804e 0x3d60d7800081df) (w 0x207dc1b50001 0x13c000408d811a 0x2e0058000809f 0x207ec12b0001))) (q (q (w 0x4140004047808e 0x416083800081ff 0x2081c1030001 0xa400040bb8176) (w 0x3ce00880f28053 0x2083c21b0001 0x30a4000402f805e 0x4600880408003)) (q (w 0x10634c87770d4d 0x456140806300cd 0x6ea08fc0890069 0xfcc07441218112) (w 0x3e434c41258bae 0xe52020c0410cbe 0x25401a85d70942 0x1284005801a81f3)))))) (q (q (q (q (q (w 0x25408f400b81e2 0x48604a812081e3 0x2ee04380bb0209 0xea005c00b10f1) (w 0x24c0d341058432 0xde01b8922824f 0x175c00e81f31101 0x12845ca801901d2)) (q (w 0xbda01ec03d0076 0x1742ba85f9059a 0x1f4406f40e98bc2 0x5ca049c09301bf) (w 0x4344178b4501ba 0x179a095c01d021e 0x1742f885751006 0x49401a41338bd6))) (q (q (w 0x1b5404a80710576 0x1aa01ec03d008e 0x36407c404781be 0x41201ec6d5007a) (w 0x13c08b4071812a 0xec408b40df800a 0xf436a80df0006 0x108201ec071012a)) (q (w 0x1f1a038c1750412 0x5d4210807106fe 0x254005805280e3 0xf403b88990186) (w 0x1cbc115855a8017 0x94093807e807b 0x18c07281f0804b 0x22401280b90f5e)))) (q (q (q (w 0x20c04380950016 0x14e090800a804b 0x1fc07181650125 0x2541e8800b00a6) (w 0x6ec0684025804a 0x2c04a8089004a 0x41c06a820c804b 0x22404380bb0f5e)) (q (w 0x18e0058115012a 0x18c06880710419 0x22640058089004a 0x14640254025812a) (w 0x12e015825504b6 0x392012c5bb0049 0x2c029808d0152 0x124041809507a2))) (q (q (w 0x4dc0254049804a 0x3fc0f880c5025a 0x1fc053802903da 0x9404483d100a6) (w 0x9604a800b0092 0x14c03f8165008d 0x2541e8800b004a 0x11e03180258092)) (q (w 0x1c2024c0f10015 0x9402481b91132 0x59401483b28093 0x2541e8804902fe) (w 0x11e023800b004a 0x1c4024c1b90461 0x94023807f1132 0x1862005c5bb0016))))) (q (q (q (q (w 0x96314861d0426 0x7438680cd12ed 0x2e42d800a808f 0x12e55c8acb0cbd) (w 0x2a12029c17d0289 0x31a031c1f90182 0x2c1cf83231222 0x21e21580768107)) (q (w 0x2842f08083009d 0x17b42c8810f0382 0x17c42f985e70016 0x2dc03b8087086e) (w 0x7440cb801c8107 0x2dc2f880831402 0x1dc21880770016 0x21e0cd801c8107))) (q (q (w 0x1da046c1f50015 0x3f403140938862 0x24e04980b680c7 0x2562f5893b02e5) (w 0x252053c00d0a59 0x2a6049800b1402 0x17e425881d1010d 0x24c03b80a90106)) (q (w 0x19407b81f480ef 0x1c40a74083839e 0x10c402440718862 0x20c0ea404980e2) (w 0x1943a6825a80e3 0x38401c8a85149e 0x15e2013c027013a 0x2fc3108af306a2)))) (q (q (q (w 0x9430d40398056 0x23f4013802b0072 0x20c00580770092 0x1cba012c00b00ee) (w 0x341b5853715e6 0x9432a85a10c32 0x2c01588fd004e 0x2c04d80770092)) (q (w 0xac05940258092 0x1dc01280490432 0x864005807700e2 0x161a012c0250092) (w 0xac33c88030192 0x11f434a865b0016 0x1240058077004a 0x772013c42b004b))) (q (q (w 0x3429e40398056 0x12342d6868106ca 0x2c2148039037a 0x360128077004e) (w 0x89a012c0770212 0x32013c48d0056 0x5240064039886e 0x5bc09e80aa8093)) (q (w 0x1a34460825d00ce 0x123400580270092 0x6e40068077030e 0x3421680250072) (w 0xc9c01c81ba804b 0x5740128077001a 0x961418066801b 0x6cc0a580b10a8d))))))) (q (q (q (q (w 0x187c61c8530804f 0xf8c30c40398c32 0xa024c5550bc2 0x3b2033c00d0762) (w 0x7d408680a101b2 0x194006802d0016 0x1c6006802d0016 0x2a03bc0110cad)) (q (w 0x15fc2f540838092 0x7d400f805d0aea 0x7c00840878016 0x21c2f386571446) (w 0x10c4041800b001a 0x24c11980028127 0x24e11c8071001a 0x125c04eca01021d))) (q (q (w 0x1a603480348153 0xd2055c0a30021 0x7c04640b180b2 0x2de2bf85748167) (w 0x2534017842b00ed 0x3404385e7003e 0x21e04180170016 0x19404a80790015)) (q (w 0x2bc38140798016 0x20c04380791446 0x7d200bc017001a 0x2bcc01e4079803e) (w 0x7c03c852b0a6e 0x2c04980490266 0x2c5424f4017802e 0x2ab40498083011a)))) (q (w 0x7455680a9002e 0x5ea00bc00b002e 0x46c058401f892e 0xc424b8067003e) (w 0x5e04980170086 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,106114483200139),(1,105563586183201),(2,1761313),(3,98967590600839),(5,1589294),(6,1589363),(8,35667518000181367774904342),(10,113812474167329),(11,927848188752609432),(12,15704932475),(13,9335174021863424802930),(14,14362787926),(16,136353804632186),(17,14429593714),(18,136901479940249),(19,76168082668426719614328864),(20,100616723734642),(21,1581239),(22,12281856078),(23,131955824672880),(24,12214255649),(25,15705055355),(26,999542),(27,12953493657),(28,69520835551169845012201519),(29,136354878374010),(31,132504104542361),(32,623996741834651800655562154026),(33,704545),(34,873796743262683250),(35,9298122889035202355232),(37,74961887246222502075433007),(38,9298194941127722131495),(39,16980295873),(40,10537361547),(41,797231149201416239),(42,53199082445646305766228104),(43,12953559197),(44,1135035759159369752),(46,12215099446),(47,10537361555),(49,1121509569866113102),(51,139101241606177),(52,1135035762783207502),(53,12617924778),(54,98968060395688),(55,927820147581829167),(56,13020618784),(57,9298280541413661229201),(58,8389574747),(59,4665464275803587661772503325605910),(60,6715299433408037773344),(61,9335174026262545555570),(62,1053968765031506022),(63,12282388594),(64,9335174026812032729202),(66,1080969473349263407),(68,15704973435),(69,12013690994),(70,106657929756694),(71,14430093426),(72,138548666654744),(73,1058459175150420120),(75,124258908299378),(76,16174817453),(77,1080992568866095151),(78,7600878243190485024790),(79,15705055350),(83,450653699319026125121228390432),(85,35667518000181367774904345),(87,1139547610426130546),(89,7158156439299673219104),(91,55011880586487625991766063),(94,15503745147),(96,12953428113),(101,9187564044321865908271),(103,1053940179675463727),(105,98967590600860),(107,106114818744474),(109,113262784274447),(115,136904701313191),(116,9298023804337251549216),(117,139103456174248),(118,100615649935474),(119,124259243548786),(121,292188306867189949505508392966),(122,106115020046450),(125,106115020177522),(126,16711688373),(128,16913326198),(129,12953452701),(133,72544035498868365467181078),(135,2147663886),(136,13087236142),(137,1728719),(139,16913350774),(143,15704973430),(145,68727664967788),(148,68727664967740),(149,117659958247438),(151,873792345753075846),(152,1761394),(153,128656686366774),(156,9187559519283506782322),(157,1139547610090750066),(160,107214464712872),(161,117660831399991),(170,72543149739887109530312736),(171,30225543783293934528364558),(172,869298093518168209),(175,13087170647),(180,15503908978),(182,391843407506751510),(184,4464575984431777832985),(188,139104932405362),(191,1139547610090455154),(193,1139547610359128258),(205,8188223575),(210,1139547610761625714),(214,1139547610090717298),(224,34155844045687832680071182),(232,15503909071),(239,1121528264047370354),(243,136904768413849),(250,43433863675926),(252,136902151053457),(255,963869287847886962),(256,5756032717176168636448),(258,117657945956491),(271,1139547607003398258),(273,136901345615986),(284,106665514041377),(286,35968458011863079627120672),(287,4390617853758443618327),(291,138550679879734),(311,1053955575388536896),(325,8486430094600307867662),(329,8855473083357954695207),(406,25840670949393),(407,508942495712141337),(420,43433863675930),(422,76170813002772444426846255),(425,3948013107173992554522),(475,508963386433069073),(488,15705358563),(490,72542633375163836296192038),(494,16174825629),(544,15705071739),(560,1035927979517992976),(561,43433863626774),(591,8188248129),(592,15705235579),(605,1116998823077904536),(653,1080944184179867760),(733,1974318),(747,128655075270710),(852,1035913683047555097),(870,136354878636151),(873,136353804632183),(874,136354878374007),(894,833230805940879382),(897,1117005969500332110),(903,1121496924475826326),(924,107212048482320),(957,1116998272919207993),(963,544983387358937113),(968,4353895502396998934550),(972,463901001410535438),(975,16980131985),(986,138553901146214),(998,12953493680),(1008,508932598966394894),(1014,927847086018904097),(1018,819734300642893839),(1029,85772108693537),(1069,1892398),(1079,50031470288921),(1084,16913350779),(1095,1761475),(1120,508942495779250208),(1168,106114214731921),(1190,4169256924873861890073),(1198,13893124253),(1204,113259361722383),(1246,968389380820631698),(1247,14228668561),(1283,1035933479626268736),(1294,8486322008206566809616),(1297,1035941176207663182),(1345,116006866083869),(1350,26391433494545),(1355,136905372475561),(1366,117659959230487),(1370,409853406761689105),(1376,463918595677175822),(1396,138551351009344),(1398,126458199982199),(1401,13020405905),(1417,4464621008333423632416),(1458,138554572234864),(1485,1117024663345487984),(1496,138548129783824),(1501,1134992877669023791),(1505,1035927980054863896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577352 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x7e00b800500e1 0x2c0768205019d 0x118a01ec00d00fe 0x2c2aa861b014a) (w 0xf406c800d005a 0x1260498017003e 0x3401683490015 0x15941a9855e8107)) (q (w 0x2c04180430236 0xf406c800d005a 0x1240498017003e 0x7e006808e802f) (w 0x187c05184950021 0x5a01ec5550bc2 0x2ac30f40498866 0xa4c3c340838bc2))) (q (q (w 0x21e2f985670d3e 0x178430f81710c4d 0x743bd88c10aaa 0x25621b80168127) (w 0xd2c016803d0015 0x5a01ec00d002e 0x34024809500f6 0x2c041855480f7)) (q (w 0x5c1a5802d0daa 0x1dec00588c1001a 0x3400b834b005a 0x34017809500f6) (w 0x4ea03dc017085a 0x3404a804907a2 0x24c043408380f6 0x7400580950106)))) (q (q (q (w 0x5c1a5802d00f6 0x10b400b407b801a 0xf2033c06700f6 0x442b1403d812a) (w 0x91c006800b065e 0x159c131810a80f7 0x2ab4576807b0be6 0x2534005407b8016)) (q (w 0x2c0e780e88107 0xb408b8bc30106 0x12400680170696 0xb401e807b005e) (w 0x19c00680170696 0x8e400b842d012a 0x34047804e802f 0x7d403b403d802e))) (q (q (w 0x25a2024c00b001a 0x2ab4024406380c6 0x10c4015801f15da 0x2ab4005809d002e) (w 0x19e00b802b003e 0x43a03bc0a30119 0x2c051807700c6 0x1e42ad4063802e)) (q (w 0x5c005802b00c6 0x5c033802b0266 0x1de03e869280c7 0x1e600b802b0165) (w 0xac03c870300d1 0x5c0318067007a 0x5c033802b0266 0xca031c437007b))))) (q (q (q (q (w 0xd400b803d0866 0x60c01586d500cf 0x1a601e801700c6 0x28c0f9879100ed) (w 0x2c26d801900b2 0xf4219806900c6 0x21bc33a4059806a 0x1645e184950b06)) (q (w 0x5c01e802b12ba 0x2a0c2f5405980c6 0x15d400680ef137a 0x2bb400b802b00ba) (w 0xf4402c85f900ce 0xf400b802b0866 0x2a01ec06900c6 0x7fa008c00d0022))) (q (q (w 0x464048405983f2 0x1cc4b480350516 0x2c21884330852 0xc40218497009e) (w 0x5c015803d000a 0x3f4060805880c7 0x125c027810080b3 0xf400280310086)) (q (w 0x34a033c0170056 0x3f454b809907ba 0x25744054069802e 0x19c034809b00b2) (w 0x14006800b00c6 0x158a02cc017007a 0x1bf418240638d52 0x14c07d406783d2)))) (q (q (q (w 0xf4018800d0f9a 0x14e00580170056 0x534029806701a5 0x2c40580630182) (w 0x2ab40188043092e 0x10c4015803d000a 0x1ed401a4063802e 0x18c02b84bb00a6)) (q (w 0x125c002804f0862 0xac01e80310086 0x125c04f8059002e 0xac01e80310086) (w 0x108c0d24017802e 0x88c0bc821f01d6 0x2a01ec017001a 0x2c4c025405382aa))) (q (q (w 0x1d4314404b839e 0x20202cc61d140e 0x2ec201ec00d007a 0x2d940e78a8d137e) (w 0xf4026800d03be 0x2ba421484310016 0x281c01a4063807a 0x1a6031843100cf)) (q (w 0x73c01a823d1445 0x10cc005800d005e 0xd32017c4290862 0x124008895d06ba) (w 0xbc00e8047015a 0x18c01e84310016 0xd940ef401180d2 0x374196852d0766)))))) (q (q (q (q (q (w 0x442f5805d0aea 0x340058431007a 0x2c02580528023 0x1e7c21483d4805f) (w 0x187c0a680590c32 0x10cc00585e10862 0x74214802e807b 0xf40088431003e)) (q (w 0x17405b85e68023 0xf400580110bd6 0xa2a008c0710866 0x1fb40328039023a) (w 0x2c00a843115e6 0x3400880030086 0x56023849e8023 0x23a017c0470069))) (q (q (w 0x6b4045801b0226 0x43a00dc00d02fe 0x340574039847e 0x175c100801c807b) (w 0x2c3cf83b10942 0x11e00888790022 0x1262c885ed014d 0x14c42bc8ab50c39)) (q (w 0x12e1d8879f0016 0x25a401a80850071 0x11c00581d10856 0x127a029c04b0f3e) (w 0xf402380530da6 0x2c02580490096 0x6c01d403d8f3e 0x11c008803d07a2)))) (q (q (q (w 0x2bcc1ae826e8037 0x8c00a403d8022 0x5600d8047001a 0x11c017800d02d1) (w 0x5401e40238036 0x8c0238066802b 0x15bc02d8156805f 0xf4c16682f10a4e)) (q (w 0x12ac23381230252 0x25740138bbb04ba 0x6c023801f0016 0x3a200fc02f002a) (w 0x118402d81cd0072 0x287405680f2804f 0x4ac02d87f500c2 0xbc013801f003a))) (q (q (w 0x8c00d800d002a 0x11c011803b0016 0xec424b8100802b 0x5402180310006) (w 0x5340b6401b801a 0x2c00c807703e6 0x3400183b10022 0x540218031015a)) (q (w 0xc424b80350036 0x26a00ac0150086 0x79c05a80cb01ce 0x2c3878283004a) (w 0xb41a5807f002e 0x1c400a4019801a 0x54008811e8037 0x2e6c2448040803b))))) (q (q (q (q (w 0xec4014817d003a 0x6c00280430006 0x641a580890856 0x3400a802d0022) (w 0x14366801c8007 0x5400c80030036 0xdc06940038022 0x5c00189210182)) (q (w 0x2ec402687e0800b 0x46001802b0016 0x1c0018037002d 0x5c00189210182) (w 0x3d403680d6800f 0xc00680510002 0x1ac02f812e8003 0x15c006804501ae))) (q (q (w 0x56400080070006 0xc00b800500ae 0x10c40088b648003 0x13c5d8805b0066) (w 0xc00680010262 0x26406940018016 0xc01b83dd007e 0x60008005802e)) (q (w 0x400281390041 0xac00b800d0262 0xe18b80018006 0x2002c0090001) (w 0xc440004007862a 0x2e00780008013 0x2006c0130001 0x18dc000400f8b36)))) (q (q (q (w 0x4e05e80008023 0x4c0a1888f0001 0x10c0e040158002 0x66c007c00f0022) (w 0x179401580970c2e 0x4c28d80db002a 0x2c0068001000a 0x4642d80070006)) (q (w 0x123424a80970bc9 0x4e0008003000e 0xc1402a81770281 0x185c06081030f9a) (w 0x1e6439c81c9039e 0x140058001076e 0x185c0af800e802b 0x542f2802b012e))) (q (q (w 0x18ec28d80db00de 0xc00380010022 0xe00680050016 0x4c01a81110001) (w 0x400180110c76 0x43c05083a08007 0x2400386310086 0x16ec00140058002)) (q (w 0x406d8004800f 0x2b04215863a800b 0x36c0028635068a 0x18b400184290c7e) (w 0x10cc001c0070002 0x4c01a80010882 0xc00084370c76 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h31 h79 h80 h95 h108 h109 h112 h114 h119 h123 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112) u128 128)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u102 := (R u110 (R u104 (R u98 Z1942 98) 104) 110)
  have u40 := (R u104 Z2011 104)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2577352 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1260,Z2693,Z4053⟩,⟨(R u1 Z426 1),Z1429,(R Z3016 u114 114),Z4141⟩,⟨(R u110 Z715 110),(R (R (R Z1655 u80 80) u95 95) u128 128),Z3496,(R u110 Z715 110)⟩,⟨Z1027,(R u98 Z2152 98),(R Z3951 u109 109),Z1027⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1299 18),Z2781,Z4074⟩,⟨Z512,(R (R Z1470 u31 31) u157 157),(R Z3094 u188 188),Z4164⟩,⟨Z789,(R (R (R u98 (R Z1745 u66 66) 98) u102 102) u114 114),Z3866,Z789⟩,⟨(R u18 Z1081 18),(R (R Z2222 u111 111) u123 123),Z3993,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1355,(R u119 (R u104 Z2891 104) 119),Z4095⟩,⟨(R Z560 u79 79),Z1503,(R u63 Z3139 63),(R Z560 u79 79)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1852,Z3914,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1156,Z2488,Z4016,Z1156⟩⟩,⟨⟨(R u15 Z317 15),Z1398,(R (R Z2961 u123 123) u125 125),Z4113⟩,⟨(R u15 Z631 15),Z1538,(R u63 Z3265 63),(R u15 Z631 15)⟩,⟨Z964,(R u112 (R u104 Z2055 104) 112),Z3932,Z964⟩,⟨Z1217,(R u119 Z2621 119),Z4035,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1267,(R (R Z2722 u55 55) u181 181),Z4059⟩,⟨(R u65 Z443 65),Z1436,(R u63 Z3024 63),Z4151⟩,⟨(R (R u15 Z746 15) u143 143),(R u34 (R u1 Z1663 1) 34),Z3559,(R (R u15 Z746 15) u143 143)⟩,⟨Z1048,Z2170,Z3958,Z1048⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1323 82),(R u127 (R u119 Z2834 119) 127),Z4078⟩,⟨(R u15 Z524 15),Z1479,(R (R Z3119 u123 123) u128 128),(R u15 Z524 15)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,Z3899,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1109 82),(R (R Z2300 u46 46) u173 173),(R Z3997 u109 109),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1366 u31 31) u155 155),Z2916,Z4099⟩,⟨Z585,Z1513,(R Z3199 u190 190),Z585⟩,⟨Z926,(R (R Z1900 u102 102) u109 109),Z3918,Z926⟩,⟨Z1182,Z2525,Z4020,Z1182⟩⟩,⟨⟨(R Z348 u79 79),Z1403,Z2966,Z4119⟩,⟨Z638,Z1542,(R u63 Z3271 63),Z638⟩,⟨(R u18 Z981 18),Z2064,Z3937,(R u18 Z981 18)⟩,⟨Z1225,(R u119 Z2627 119),Z4039,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1277,Z2733,Z4063⟩,⟨(R u65 Z450 65),Z1440,(R u63 Z3031 63),Z4156⟩,⟨(R (R (R u15 Z750 15) u31 31) u143 143),(R u98 (R u65 Z1689 65) 98),Z3641,(R (R (R u15 Z750 15) u31 31) u143 143)⟩,⟨Z1059,(R Z2195 u171 171),Z3983,Z1059⟩⟩,⟨⟨Z139,(R u82 Z1331 82),(R u127 (R u119 Z2843 119) 127),Z4082⟩,⟨Z541,(R (R Z1495 u95 95) u125 125),(R u63 Z3125 63),Z541⟩,⟨(R u82 (R u65 Z864 65) 82),Z1790,Z3903,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1119 82),(R u112 (R u110 Z2371 110) 112),Z4007,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1375,(R Z2935 u185 185),Z4103⟩,⟨(R (R Z613 u80 80) u108 108),Z1528,(R u110 Z3222 110),(R (R Z613 u80 80) u108 108)⟩,⟨Z937,(R (R (R Z1983 u40 40) u55 55) u167 167),Z3923,Z937⟩,⟨Z1192,(R u34 (R u18 Z2551 18) 34),(R Z4024 u109 109),Z1192⟩⟩,⟨⟨Z353,Z1413,Z2994,Z4123⟩,⟨(R (R Z667 u79 79) u109 109),Z1617,Z3324,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1007 82),Z2093,Z3942,(R u82 Z1007 82)⟩,⟨Z1231,Z2647,Z4045,Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1285,Z2755,Z4067⟩,⟨Z497,Z1447,Z3042,Z4160⟩,⟨(R u15 Z782 15),(R u34 (R Z1729 u2 2) 34),Z3774,(R u15 Z782 15)⟩,⟨Z1072,(R (R Z2218 u108 108) u111 111),Z3988,Z1072⟩⟩,⟨⟨Z187,Z1343,(R u127 (R u119 Z2850 119) 127),Z4091⟩,⟨Z548,(R (R Z1499 u95 95) u125 125),(R u63 Z3135 63),Z548⟩,⟨(R u82 Z902 82),(R u104 (R u98 Z1826 98) 104),Z3907,(R u82 Z902 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u63 (R u15 Z2398 15) 63),Z4011,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z306,(R (R Z1392 u95 95) u123 123),Z2948,Z4109⟩,⟨Z618,Z1533,(R u63 Z3233 63),Z618⟩,⟨Z952,(R u104 Z2044 104),Z3927,Z952⟩,⟨Z1210,(R (R Z2615 u55 55) u179 179),Z4031,Z1210⟩⟩,⟨⟨(R Z400 u80 80),Z1425,Z3003,(R Z4129 u109 109)⟩,⟨(R u110 Z704 110),(R (R Z1631 u31 31) u160 160),Z3427,(R u110 Z704 110)⟩,⟨(R u82 Z1011 82),(R Z2112 u109 109),Z3946,(R u82 Z1011 82)⟩,⟨Z1247,Z2681,Z4049,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1262,(R Z2696 u114 114),Z4054⟩,⟨(R u65 Z434 65),Z1430,(R Z3017 u114 114),Z4145⟩,⟨(R u110 Z716 110),(R (R (R Z1656 u80 80) u95 95) u128 128),Z3498,(R u110 Z716 110)⟩,⟨Z1037,(R u110 (R u98 Z2160 98) 110),Z3955,Z1037⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1316 82),Z2788,Z4075⟩,⟨(R u15 Z518 15),(R (R Z1471 u31 31) u157 157),(R Z3096 u188 188),Z4165⟩,⟨Z791,Z1746,Z3868,Z791⟩,⟨(R u82 Z1103 82),Z2233,Z3994,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1356,(R u119 (R u104 Z2895 104) 119),Z4096⟩,⟨(R Z564 u79 79),Z1504,(R u63 Z3140 63),(R Z564 u79 79)⟩,⟨Z917,Z1854,Z3915,Z917⟩,⟨(R u119 Z1159 119),Z2499,Z4017,(R u119 Z1159 119)⟩⟩,⟨⟨Z319,Z1400,(R Z2962 u123 123),(R Z4114 u109 109)⟩,⟨(R u15 Z633 15),Z1539,(R u63 Z3266 63),(R u15 Z633 15)⟩,⟨Z966,(R u104 Z2056 104),Z3934,Z966⟩,⟨Z1222,Z2623,Z4036,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1268,(R (R Z2724 u55 55) u181 181),Z4060⟩,⟨(R u65 Z446 65),Z1437,(R u63 Z3025 63),Z4153⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),(R u34 (R u1 Z1666 1) 34),Z3560,(R (R (R u15 Z747 15) u31 31) u143 143)⟩,⟨Z1051,Z2185,Z3959,Z1051⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1325 82),(R u127 (R u119 Z2837 119) 127),Z4079⟩,⟨(R u15 Z529 15),Z1481,(R (R (R Z3120 u108 108) u123 123) u128 128),(R u15 Z529 15)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,Z3900,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1113 82),(R Z2302 u173 173),(R Z3998 u109 109),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1367 u31 31) u155 155),Z2919,Z4100⟩,⟨Z594,Z1515,(R (R Z3200 u46 46) u190 190),Z594⟩,⟨Z934,Z1958,Z3920,Z934⟩,⟨Z1184,(R Z2537 u114 114),Z4021,Z1184⟩⟩,⟨⟨(R Z350 u79 79),Z1404,Z2977,Z4120⟩,⟨Z650,Z1551,(R u63 Z3273 63),Z650⟩,⟨(R u82 Z997 82),Z2070,Z3938,(R u82 Z997 82)⟩,⟨Z1226,(R u119 Z2632 119),(R Z4040 u109 109),Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1280,(R u119 Z2739 119),Z4064⟩,⟨(R u65 Z452 65),Z1441,(R u63 Z3035 63),Z4157⟩,⟨(R u15 Z778 15),(R u98 (R u65 Z1692 65) 98),Z3756,(R u15 Z778 15)⟩,⟨Z1063,(R Z2196 u171 171),Z3984,Z1063⟩⟩,⟨⟨Z172,(R u82 Z1332 82),(R u127 (R u119 Z2846 119) 127),(R Z4083 u109 109)⟩,⟨Z542,(R (R Z1496 u95 95) u125 125),(R u63 Z3126 63),Z542⟩,⟨(R u82 (R u65 Z866 65) 82),Z1792,Z3904,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1121 82),(R u110 (R (R Z2380 u102 102) u109 109) 110),Z4008,(R u82 Z1121 82)⟩⟩,⟨⟨Z244,Z1381,(R Z2938 u185 185),(R Z4104 u109 109)⟩,⟨(R (R Z614 u80 80) u108 108),Z1529,(R u110 Z3223 110),(R (R Z614 u80 80) u108 108)⟩,⟨Z941,(R (R Z1984 u55 55) u167 167),Z3924,Z941⟩,⟨Z1197,(R u34 (R u18 Z2560 18) 34),Z4028,Z1197⟩⟩,⟨⟨(R (R Z378 u40 40) u136 136),Z1421,Z2995,(R Z4125 u109 109)⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1628 u31 31) u160 160),Z3325,(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z1008 82),Z2094,Z3943,(R u82 Z1008 82)⟩,⟨Z1235,Z2652,Z4046,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1286,Z2757,Z4068⟩,⟨Z498,Z1455,Z3071,Z4161⟩,⟨(R u15 Z783 15),(R u98 Z1730 98),Z3823,(R u15 Z783 15)⟩,⟨Z1074,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3990,Z1074⟩⟩,⟨⟨(R Z190 u66 66),Z1344,(R u127 (R u119 Z2852 119) 127),Z4092⟩,⟨Z554,Z1500,(R u63 Z3136 63),Z554⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),(R Z3908 u109 109),(R u82 Z906 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u63 Z2399 63),Z4012,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1393 u95 95) u123 123),Z2958,Z4110⟩,⟨(R u15 Z621 15),Z1534,(R u63 Z3237 63),(R u15 Z621 15)⟩,⟨Z960,(R u112 (R u104 Z2045 104) 112),Z3928,Z960⟩,⟨Z1211,(R (R Z2616 u55 55) u179 179),Z4032,Z1211⟩⟩,⟨⟨(R u1 Z417 1),Z1426,Z3004,(R Z4130 u109 109)⟩,⟨Z705,Z1643,Z3488,Z705⟩,⟨(R u82 Z1012 82),(R Z2115 u109 109),Z3948,(R u82 Z1012 82)⟩,⟨Z1248,Z2682,Z4050,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1264,Z2700,(R Z4055 u109 109)⟩,⟨(R u65 Z437 65),Z1432,(R u63 Z3019 63),Z4147⟩,⟨(R Z718 u80 80),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3524,(R Z718 u80 80)⟩,⟨Z1038,(R u110 (R u98 Z2161 98) 110),Z3956,Z1038⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1319 82),Z2794,Z4076⟩,⟨(R u15 Z519 15),(R (R Z1473 u31 31) u157 157),Z3112,Z4166⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,Z3895,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1107 82),(R (R Z2297 u46 46) u173 173),Z3995,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u155 155),(R u104 Z2904 104),Z4097⟩,⟨Z573,Z1510,Z3177,Z573⟩,⟨Z922,Z1866,Z3916,Z922⟩,⟨(R u119 Z1168 119),Z2512,Z4018,(R u119 Z1168 119)⟩⟩,⟨⟨(R u15 Z320 15),Z1401,(R (R Z2964 u123 123) u125 125),Z4116⟩,⟨(R u15 Z634 15),Z1540,(R u63 Z3268 63),(R u15 Z634 15)⟩,⟨Z970,(R u112 (R u104 Z2057 104) 112),Z3935,Z970⟩,⟨Z1223,Z2624,Z4037,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1273,(R u119 Z2727 119),Z4061⟩,⟨(R u65 Z447 65),Z1438,(R u63 Z3029 63),Z4154⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),(R u34 (R u1 Z1668 1) 34),Z3613,(R (R (R u15 Z748 15) u31 31) u143 143)⟩,⟨Z1057,Z2186,Z3960,Z1057⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1328 82),(R u127 (R u119 Z2840 119) 127),Z4080⟩,⟨(R u15 Z531 15),Z1490,(R (R Z3121 u108 108) u123 123),(R u15 Z531 15)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1781,Z3901,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1114 82),(R u112 (R u110 Z2367 110) 112),Z4005,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1369,(R Z2933 u185 185),Z4101⟩,⟨Z599,Z1516,(R (R Z3201 u46 46) u190 190),Z599⟩,⟨Z935,(R (R (R Z1979 u40 40) u55 55) u167 167),Z3921,Z935⟩,⟨Z1190,(R Z2538 u114 114),Z4022,Z1190⟩⟩,⟨⟨(R Z351 u79 79),Z1406,Z2978,Z4121⟩,⟨Z652,Z1552,Z3317,Z652⟩,⟨(R u82 Z998 82),Z2076,Z3939,(R u82 Z998 82)⟩,⟨Z1228,(R u119 Z2633 119),Z4042,Z1228⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1282,(R Z2751 u125 125),Z4065⟩,⟨Z455,Z1444,(R u63 Z3036 63),Z4158⟩,⟨(R u15 Z779 15),(R u98 (R u65 Z1694 65) 98),Z3767,(R u15 Z779 15)⟩,⟨Z1064,Z2211,Z3985,Z1064⟩⟩,⟨⟨Z184,(R u82 Z1334 82),(R u127 (R u119 Z2847 119) 127),(R Z4084 u109 109)⟩,⟨Z546,(R (R Z1497 u95 95) u125 125),(R u63 Z3127 63),Z546⟩,⟨(R u18 (R Z900 u2 2) 18),Z1795,Z3905,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1126,(R u63 Z2394 63),Z4009,Z1126⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R (R Z1389 u95 95) u123 123),Z2946,Z4106⟩,⟨(R (R Z616 u80 80) u108 108),Z1530,(R (R Z3225 u125 125) u128 128),(R (R Z616 u80 80) u108 108)⟩,⟨Z948,(R u119 (R u104 Z1990 104) 119),Z3925,Z948⟩,⟨Z1200,(R u34 (R u18 Z2561 18) 34),Z4029,Z1200⟩⟩,⟨⟨(R u104 Z386 104),Z1423,Z2997,(R Z4127 u109 109)⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1629 u31 31) u160 160),Z3327,(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z1009 82),Z2106,Z3944,(R u82 Z1009 82)⟩,⟨Z1236,Z2656,Z4047,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1290 18),Z2767,(R Z4069 u109 109)⟩,⟨(R Z509 u66 66),Z1464,(R Z3092 u188 188),Z4162⟩,⟨(R u15 Z785 15),(R u98 Z1732 98),Z3852,(R u15 Z785 15)⟩,⟨Z1075,(R (R Z2220 u108 108) u123 123),Z3991,Z1075⟩⟩,⟨⟨(R Z191 u66 66),Z1350,(R u119 Z2855 119),Z4093⟩,⟨Z558,Z1501,(R u63 Z3137 63),Z558⟩,⟨(R u82 Z907 82),(R u104 (R u98 Z1837 98) 104),Z3912,(R u82 Z907 82)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u63 (R u15 Z2401 15) 63),Z4013,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u15 Z309 15),Z1394,(R (R Z2959 u123 123) u125 125),Z4111⟩,⟨(R u15 Z622 15),Z1535,(R u63 Z3242 63),(R u15 Z622 15)⟩,⟨Z961,(R u112 (R u104 Z2046 104) 112),Z3929,Z961⟩,⟨Z1213,(R (R Z2619 u55 55) u179 179),Z4033,Z1213⟩⟩,⟨⟨(R u1 Z420 1),Z1427,Z3007,(R Z4131 u109 109)⟩,⟨(R u110 Z706 110),(R (R Z1653 u80 80) u95 95),Z3493,(R u110 Z706 110)⟩,⟨Z1023,(R u110 (R u98 Z2148 98) 110),Z3949,Z1023⟩,⟨Z1251,Z2690,Z4051,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1265,(R (R Z2721 u55 55) u181 181),Z4057⟩,⟨(R u65 Z440 65),Z1433,(R u63 Z3023 63),Z4149⟩,⟨(R u15 Z735 15),Z1659,Z3553,(R u15 Z735 15)⟩,⟨Z1039,(R u98 Z2163 98),Z3957,Z1039⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1322 82),(R (R Z2802 u102 102) u114 114),Z4077⟩,⟨Z522,Z1478,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4167⟩,⟨(R u18 (R u1 Z836 1) 18),Z1766,Z3896,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1108 82),(R (R Z2299 u46 46) u173 173),Z3996,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1364 u31 31) u155 155),Z2912,Z4098⟩,⟨Z574,Z1512,(R (R Z3198 u46 46) u190 190),Z574⟩,⟨Z924,Z1867,Z3917,Z924⟩,⟨(R Z1176 u95 95),Z2513,Z4019,(R Z1176 u95 95)⟩⟩,⟨⟨Z329,Z1402,Z2965,Z4118⟩,⟨Z637,Z1541,(R u63 Z3269 63),Z637⟩,⟨(R u18 Z972 18),(R u104 (R Z2060 u102 102) 104),Z3936,(R u18 Z972 18)⟩,⟨Z1224,(R u119 Z2626 119),Z4038,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1274,(R u119 Z2730 119),Z4062⟩,⟨(R u65 Z449 65),Z1439,(R u63 Z3030 63),Z4155⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),(R u34 (R u1 Z1669 1) 34),Z3632,(R (R (R u15 Z749 15) u31 31) u143 143)⟩,⟨Z1058,Z2190,Z3982,Z1058⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1329 82),(R u127 (R u119 Z2841 119) 127),Z4081⟩,⟨Z536,(R Z1494 u95 95),(R (R (R Z3122 u108 108) u123 123) u128 128),Z536⟩,⟨(R u82 (R u65 Z862 65) 82),Z1789,Z3902,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1115 82),(R u112 (R u110 Z2368 110) 112),Z4006,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1370,(R Z2934 u185 185),Z4102⟩,⟨(R Z612 u80 80),Z1527,(R u110 Z3220 110),(R Z612 u80 80)⟩,⟨Z936,(R (R (R Z1982 u40 40) u55 55) u167 167),Z3922,Z936⟩,⟨Z1191,(R Z2539 u114 114),Z4023,Z1191⟩⟩,⟨⟨(R Z352 u79 79),Z1412,Z2992,Z4122⟩,⟨(R (R Z666 u79 79) u109 109),Z1606,Z3323,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1000 82),Z2083,Z3941,(R u82 Z1000 82)⟩,⟨Z1230,(R Z2644 u123 123),Z4044,Z1230⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1283,Z2753,Z4066⟩,⟨Z486,Z1446,(R u63 Z3037 63),Z4159⟩,⟨(R u15 Z780 15),(R u98 (R u65 Z1695 65) 98),Z3773,(R u15 Z780 15)⟩,⟨Z1069,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3986,Z1069⟩⟩,⟨⟨Z185,Z1341,(R u127 (R u119 Z2849 119) 127),Z4089⟩,⟨Z547,(R Z1498 u125 125),(R u63 Z3128 63),Z547⟩,⟨(R u82 Z901 82),Z1799,Z3906,(R u82 Z901 82)⟩,⟨Z1129,(R u63 Z2396 63),Z4010,Z1129⟩⟩,⟨⟨Z300,(R (R Z1390 u95 95) u123 123),Z2947,Z4108⟩,⟨(R (R Z617 u80 80) u108 108),Z1532,(R u63 Z3232 63),(R (R Z617 u80 80) u108 108)⟩,⟨Z951,(R u112 (R u104 Z2042 104) 112),Z3926,Z951⟩,⟨Z1202,Z2594,Z4030,Z1202⟩⟩,⟨⟨(R u104 Z398 104),Z1424,Z2998,(R Z4128 u109 109)⟩,⟨Z671,(R (R Z1630 u31 31) u160 160),Z3328,Z671⟩,⟨(R u82 Z1010 82),(R Z2111 u109 109),Z3945,(R u82 Z1010 82)⟩,⟨Z1239,Z2678,Z4048,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1297 18),Z2768,Z4073⟩,⟨(R Z510 u66 66),(R (R Z1469 u31 31) u157 157),(R Z3093 u188 188),Z4163⟩,⟨Z788,(R u98 Z1736 98),Z3857,Z788⟩,⟨(R u18 Z1077 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3992,(R u18 Z1077 18)⟩⟩,⟨⟨Z194,Z1351,Z2859,Z4094⟩,⟨(R Z559 u79 79),Z1502,(R u63 Z3138 63),(R Z559 u79 79)⟩,⟨(R u82 Z910 82),(R u104 (R u98 Z1838 98) 104),Z3913,(R u82 Z910 82)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u63 (R u15 Z2402 15) 63),Z4014,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z310,Z1397,(R (R Z2960 u123 123) u125 125),Z4112⟩,⟨Z628,Z1536,(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191),Z628⟩,⟨Z963,(R u112 (R u104 Z2054 104) 112),(R Z3930 u109 109),Z963⟩,⟨Z1216,(R (R Z2620 u55 55) u179 179),Z4034,Z1216⟩⟩,⟨⟨(R u1 Z423 1),Z1428,(R Z3015 u114 114),(R Z4132 u109 109)⟩,⟨(R u110 Z707 110),(R (R Z1654 u95 95) u128 128),Z3495,(R u110 Z707 110)⟩,⟨Z1025,(R u98 Z2151 98),Z3950,Z1025⟩,⟨Z1259,Z2691,Z4052,Z1259⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
