import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s1303842 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 59930564976683) (lf 131956428636256) (lf 9518817198302440800262)) (node (lf 1302682) (lf 3547567) (lf 1302682) (lf 1302682)) (node (lf 680003) (lf 3187075) (lf 680003) (lf 680003)) (node (lf 8120967257) (lf 131951999451166) (lf 8120967257) (lf 8120967257))) (node (node (lf 10403045515) (lf 139104396091565) (lf 15704457322) (lf 10403045515)) (node (lf 1859747) (lf 3178821) (lf 1859747) (lf 1859747)) (node (lf 8560262142083443769480) (lf 10939924496) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 120960977617050) (lf 1335416) (lf 120960977617050) (lf 120960977617050))) (node (node (lf 1812127763) (lf 66528306159669) (lf 1812127763) (lf 1812127763)) (node (lf 1417357) (lf 3440987) (lf 1417357) (lf 1417357)) (node (lf 7584096337) (lf 11677319192) (lf 7584096337) (lf 7584096337)) (node (lf 139103322218709) (lf 13087752250) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 120407194837147) (lf 16980476124) (lf 120407194837147) (lf 120407194837147)) (node (lf 131953073684624) (lf 3457387) (lf 131953073684624) (lf 131953073684624)) (node (lf 116562394103954) (lf 13087506460) (lf 116562394103954) (lf 116562394103954)) (node (lf 63229100089443) (lf 16107724912) (lf 63229100089443) (lf 63229100089443)))) (node (node (node (lf 1335443) (lf 129758144512202) (lf 1876070) (lf 1335443)) (node (lf 18144022470681) (lf 3522847) (lf 18144022470681) (lf 18144022470681)) (node (lf 1859779) (lf 3416479) (lf 1859779) (lf 1859779)) (node (lf 66526963769429) (lf 11677319203) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 13624500363) (lf 1657395039200706664) (lf 138554572243056) (lf 13624500363)) (node (lf 10847144904496058220550) (lf 3359055) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 981896882577490058) (lf 119856431841296) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 53332555817037) (lf 13087653934) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 14228299922) (lf 16443539668) (lf 14228299922) (lf 14228299922)) (node (lf 1360121175480811558) (lf 3318163) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 132506252353741) (lf 14630469656) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298167940976811344028) (lf 15369453626) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 120409073885339) (lf 8658067577) (lf 120409073885339) (lf 120409073885339)) (node (lf 33539064422427) (lf 3457393) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832836821) (lf 10469818396) (lf 14832836821) (lf 14832836821)) (node (lf 860261) (lf 123159932829786) (lf 860261) (lf 860261)))) (node (node (node (lf 2617368583) (lf 68727060930667) (lf 1876088) (lf 2617368583)) (node (lf 53328528793617) (lf 3162407) (lf 53328528793617) (lf 53328528793617)) (node (lf 1745101) (lf 3408255) (lf 1745101) (lf 1745101)) (node (lf 14564360392) (lf 1597603) (lf 14564360392) (lf 14564360392))) (node (node (lf 2080514063) (lf 132506990739664) (lf 2080514063) (lf 2080514063)) (node (lf 129205167038635) (lf 3490127) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832771277) (lf 131951059927056) (lf 14832771277) (lf 14832771277)) (node (lf 68725718605853) (lf 15369355310) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 50029859676187) (lf 1693423836756508760) (lf 50029859676187) (lf 50029859676187)) (node (lf 11745443982) (lf 3490145) (lf 11745443982) (lf 11745443982)) (node (lf 1080987069898653840) (lf 15704342552) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 12987084341976316444752) (lf 12483182650) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 120409073901723) (lf 8657969249) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550750362) (lf 3424627) (lf 12550750362) (lf 12550750362)) (node (lf 14832803989) (lf 10940039198) (lf 14832803989) (lf 14832803989)) (node (lf 57731273482311) (lf 131956025983066) (lf 57731273482311) (lf 57731273482311)))) (node (node (node (lf 5033287691) (lf 139104396091627) (lf 933990) (lf 5033287691)) (node (lf 319523) (lf 3457327) (lf 319523) (lf 319523)) (node (lf 581639) (lf 3539327) (lf 581639) (lf 581639)) (node (lf 1558296054712582170) (lf 1335398) (lf 1558296054712582170) (lf 1558296054712582170))) (node (node (lf 96217938911371) (lf 1666395641519685682) (lf 96217938911371) (lf 96217938911371)) (node (lf 1417261) (lf 3424599) (lf 1417261) (lf 1417261)) (node (lf 183623811153934) (lf 10469212184) (lf 183623811153934) (lf 183623811153934)) (node (lf 123709890977997) (lf 11677876270) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 50031738740763) (lf 14020102025498824769596) (lf 50031738740763) (lf 50031738740763)) (node (lf 1974447) (lf 3457383) (lf 1974447) (lf 1974447)) (node (lf 7718264915) (lf 16912449560) (lf 7718264915) (lf 7718264915)) (node (lf 106390194929469984315408416) (lf 15033983072) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 18144022421519) (lf 3350935) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 3424633) (lf 68723570810909) (lf 68723570810909)) (node (lf 188022394601494) (lf 123155906297886) (lf 188022394601494) (lf 188022394601494)) (node (lf 66528037642343) (lf 15033213024) (lf 66528037642343) (lf 66528037642343))))) (node (node (node (node (lf 1335431) (lf 1630362445917470794) (lf 15033319520) (lf 1335431)) (node (lf 10671571086) (lf 3383707) (lf 10671571086) (lf 10671571086)) (node (lf 811075) (lf 3219847) (lf 811075) (lf 811075)) (node (lf 6510288921) (lf 10604134430) (lf 6510288921) (lf 6510288921))) (node (node (lf 11476787339) (lf 8855504637150434525356) (lf 138554169589866) (lf 11476787339)) (node (lf 10773348927599370633250) (lf 3227973) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1663051) (lf 95667175669776) (lf 1663051) (lf 1663051)) (node (lf 120960977551514) (lf 16912769148) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 5570224147) (lf 68727597867093) (lf 5570224147) (lf 5570224147)) (node (lf 1941677) (lf 3490139) (lf 1941677) (lf 1941677)) (node (lf 6510223377) (lf 12482723864) (lf 6510223377) (lf 6510223377)) (node (lf 123709890928797) (lf 119859250413626) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 102814874558611) (lf 139104597410012) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074931) (lf 3375473) (lf 4094074931) (lf 4094074931)) (node (lf 119860928987282) (lf 119857237147676) (lf 119860928987282) (lf 119860928987282)) (node (lf 106993846205060452603936802) (lf 1597554) (lf 106993846205060452603936802) (lf 106993846205060452603936802)))) (node (node (node (lf 873787397950750854) (lf 129758144512170) (lf 15705350250) (lf 873787397950750854)) (node (lf 18144022470673) (lf 3178789) (lf 18144022470673) (lf 18144022470673)) (node (lf 11953940565911115726914) (lf 3441021) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 66526963769417) (lf 11678277678) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 1171471) (lf 1657395039200706640) (lf 983154) (lf 1171471)) (node (lf 1400875) (lf 3408207) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 123154966773776) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68725987057755) (lf 119858445107246) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 2080579607) (lf 13872528070710125199448) (lf 2080579607) (lf 2080579607)) (node (lf 1360121175480811534) (lf 3375457) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 132506252353737) (lf 15033171992) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298167940976811278492) (lf 12483084346) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 102815008776339) (lf 8658067569) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550750362) (lf 3482023) (lf 12550750362) (lf 12550750362)) (node (lf 16443449557) (lf 131951865233436) (lf 16443449557) (lf 16443449557)) (node (lf 1876195) (lf 15369715802) (lf 1876195) (lf 1876195)))) (node (node (node (lf 2617434119) (lf 62129722712141) (lf 16913309820) (lf 2617434119)) (node (lf 53328528777241) (lf 3211559) (lf 53328528777241) (lf 53328528777241)) (node (lf 1026937276964864194) (lf 3441023) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 15034163400) (lf 14631067738) (lf 15034163400) (lf 15034163400))) (node (node (lf 3154255887) (lf 64329148555347) (lf 3154255887) (lf 3154255887)) (node (lf 129205167055019) (lf 3342675) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906513101) (lf 9664610320) (lf 15906513101) (lf 15906513101)) (node (lf 68725987057693) (lf 11677777966) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 50031738724379) (lf 2072701) (lf 50031738724379) (lf 50031738724379)) (node (lf 1433773) (lf 3514795) (lf 1433773) (lf 1433773)) (node (lf 1080987069898621072) (lf 16107044888) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 12987084341976316444704) (lf 12483231802) (lf 12987084341976316444704) (lf 12987084341976316444704))) (node (node (lf 86321998758028) (lf 3162371) (lf 86321998758028) (lf 86321998758028)) (node (lf 12550750362) (lf 3252619) (lf 12550750362) (lf 12550750362)) (node (lf 16443416725) (lf 95668115193886) (lf 16443416725) (lf 16443416725)) (node (lf 1612345848116297798) (lf 14630666330) (lf 1612345848116297798) (lf 1612345848116297798)))) (node (node (node (lf 2885902347) (lf 132507057873101) (lf 983142) (lf 2885902347)) (node (lf 352291) (lf 3506479) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 9663873040) (lf 1646665) (lf 1646665)) (node (lf 1558295504352788506) (lf 15704809578) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 96217938911367) (lf 2007157) (lf 96217938911367) (lf 96217938911367)) (node (lf 7315365933) (lf 3490135) (lf 7315365933) (lf 7315365933)) (node (lf 183623811121166) (lf 10603446296) (lf 183623811121166) (lf 183623811121166)) (node (lf 139103322218715) (lf 11677925422) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 87421711769747) (lf 139104597410012) (lf 87421711769747) (lf 87421711769747)) (node (lf 1417361) (lf 3359083) (lf 1417361) (lf 1417361)) (node (lf 6107586579) (lf 10940022812) (lf 6107586579) (lf 6107586579)) (node (lf 15101296856) (lf 1876163) (lf 15101296856) (lf 15101296856))) (node (node (lf 10551816850933027127318) (lf 3449251) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4228341807) (lf 3449251) (lf 4228341807) (lf 4228341807)) (node (lf 188022394503190) (lf 15369224222) (lf 188022394503190) (lf 188022394503190)) (node (lf 66528037642313) (lf 15369764960) (lf 66528037642313) (lf 66528037642313))))) (node (node (node (node (lf 1597575) (lf 1630362445917470762) (lf 15033368672) (lf 1597575)) (node (lf 1302670) (lf 3440927) (lf 1302670) (lf 1302670)) (node (lf 1663171) (lf 3375485) (lf 1663171) (lf 1663171)) (node (lf 8120901705) (lf 10604183582) (lf 8120901705) (lf 8120901705))) (node (node (lf 11476885643) (lf 9298240007367613317292) (lf 16107061360) (lf 11476885643)) (node (lf 1876141) (lf 3293509) (lf 1876141) (lf 1876141)) (node (lf 7181393995) (lf 102264245534736) (lf 7181393995) (lf 7181393995)) (node (lf 1810525) (lf 102266258800686) (lf 1810525) (lf 1810525))) (node (node (lf 14161240211) (lf 68727597867061) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 3244381) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 548888) (lf 7583965201) (lf 7583965201)) (node (lf 139103322218701) (lf 123157785346106) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 120407060603027) (lf 1056831) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 3408241) (lf 1531963) (lf 1531963)) (node (lf 7852499029) (lf 123155772080156) (lf 7852499029) (lf 7852499029)) (node (lf 125359560868002) (lf 1597560) (lf 125359560868002) (lf 125359560868002)))) (node (node (node (lf 1105927) (lf 129758144315562) (lf 16108003440) (lf 1105927)) (node (lf 18144022437905) (lf 3309861) (lf 18144022437905) (lf 18144022437905)) (node (lf 1679561) (lf 3359103) (lf 1679561) (lf 1679561)) (node (lf 66526963769369) (lf 12482723875) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 1140973579) (lf 1657395039200673872) (lf 16912449656) (lf 1140973579)) (node (lf 58827831894059) (lf 3440975) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241755211) (lf 15369109520) (lf 6241755211) (lf 6241755211)) (node (lf 53332555816989) (lf 123156980039726) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 1269787) (lf 1693423836756607080) (lf 1269787) (lf 1269787)) (node (lf 1360121175480778766) (lf 3440993) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 132506252353681) (lf 1875992) (lf 132506252353681) (lf 132506252353681)) (node (lf 9298154428528259072156) (lf 128655343566906) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 120407194820755) (lf 8658034801) (lf 120407194820755) (lf 120407194820755)) (node (lf 1532074) (lf 3506545) (lf 1532074) (lf 1532074)) (node (lf 14564368533) (lf 10469965852) (lf 14564368533) (lf 14564368533)) (node (lf 1941733) (lf 14630568026) (lf 1941733) (lf 1941733)))) (node (node (node (lf 9597689991) (lf 68727060930637) (lf 15704342630) (lf 9597689991)) (node (lf 53328528777233) (lf 3195179) (lf 53328528777233) (lf 53328528777233)) (node (lf 598087) (lf 3473791) (lf 598087) (lf 598087)) (node (lf 1558296054712647754) (lf 15033172003) (lf 1558296054712647754) (lf 1558296054712647754))) (node (node (lf 3154370575) (lf 1666395641519816786) (lf 3154370575) (lf 3154370575)) (node (lf 6862972516324592599178) (lf 3359063) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906611405) (lf 9664659472) (lf 15906611405) (lf 15906611405)) (node (lf 105181121517887267174711324) (lf 128654538260526) (lf 105181121517887267174711324) (lf 105181121517887267174711324))) (node (node (lf 32437673615379) (lf 14020102025498824900700) (lf 32437673615379) (lf 32437673615379)) (node (lf 16174669997) (lf 3309923) (lf 16174669997) (lf 16174669997)) (node (lf 1728595) (lf 933912) (lf 1728595) (lf 1728595)) (node (lf 12987084341976316379168) (lf 138550948364346) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 120956816408716) (lf 3195139) (lf 120956816408716) (lf 120956816408716)) (node (lf 68723570860085) (lf 3375481) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003002018649834406036) (lf 102265185058846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1612345848116297766) (lf 14630715482) (lf 1612345848116297766) (lf 1612345848116297766)))) (node (node (node (lf 5033517067) (lf 139104127639725) (lf 16912449638) (lf 5033517067)) (node (lf 811043) (lf 3522863) (lf 811043) (lf 811043)) (node (lf 14564335817) (lf 85771570872336) (lf 14564335817) (lf 14564335817)) (node (lf 121510733373595) (lf 16107462768) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 9731956877) (lf 68727597867123) (lf 9731956877) (lf 9731956877)) (node (lf 1417387) (lf 3359067) (lf 1417387) (lf 1417387)) (node (lf 183623408467982) (lf 286744) (lf 183623408467982) (lf 183623408467982)) (node (lf 123709890977949) (lf 138550143057966) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 87421711769739) (lf 16980541676) (lf 87421711769739) (lf 87421711769739)) (node (lf 1974445) (lf 3391851) (lf 1974445) (lf 1974445)) (node (lf 7718199315) (lf 95667980976156) (lf 7718199315) (lf 7718199315)) (node (lf 15101296848) (lf 1597542) (lf 15101296848) (lf 15101296848))) (node (node (lf 10551816850933027127310) (lf 3482023) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4228341791) (lf 3473785) (lf 4228341791) (lf 4228341791)) (node (lf 1777753) (lf 10604036126) (lf 1777753) (lf 1777753)) (node (lf 66528037642281) (lf 15033221216) (lf 66528037642281) (lf 66528037642281))))) (node (node (node (node (lf 1335435) (lf 1630362445917274154) (lf 138553498501216) (lf 1335435)) (node (lf 10671571086) (lf 3490079) (lf 10671571086) (lf 10671571086)) (node (lf 1728707) (lf 3391869) (lf 1728707) (lf 1728707)) (node (lf 8120901657) (lf 138549069316126) (lf 8120901657) (lf 8120901657))) (node (node (lf 13624369291) (lf 13577380161132188991568) (lf 16107110512) (lf 13624369291)) (node (lf 15302230178) (lf 3342661) (lf 15302230178) (lf 15302230178)) (node (lf 129207314784459) (lf 13087408144) (lf 129207314784459) (lf 129207314784459)) (node (lf 53332555817045) (lf 11677491246) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 10470203538) (lf 16913440996) (lf 10470203538) (lf 10470203538)) (node (lf 34637770743847) (lf 3342685) (lf 34637770743847) (lf 34637770743847)) (node (lf 62128917192721) (lf 1597464) (lf 62128917192721) (lf 62128917192721)) (node (lf 139103322218653) (lf 12483076154) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 102814874558603) (lf 25636634686) (lf 102814874558603) (lf 102814874558603)) (node (lf 33539064487963) (lf 3441009) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368595) (lf 15369207836) (lf 14564368595) (lf 14564368595)) (node (lf 827491) (lf 16913031292) (lf 827491) (lf 827491)))) (node (node (node (lf 1543626759) (lf 1941613) (lf 1876082) (lf 1543626759)) (node (lf 53328528793625) (lf 3326245) (lf 53328528793625) (lf 53328528793625)) (node (lf 1745097) (lf 3383707) (lf 1745097) (lf 1745097)) (node (lf 15034163412) (lf 12483584058) (lf 15034163412) (lf 15034163412))) (node (node (lf 25840603766799) (lf 16175177937) (lf 25840603766799) (lf 25840603766799)) (node (lf 90068884532266470469812234) (lf 3457359) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14027432139) (lf 9664512016) (lf 14027432139) (lf 14027432139)) (node (lf 68725718605901) (lf 11677769774) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 32437673631771) (lf 1693423836756607064) (lf 32437673631771) (lf 32437673631771)) (node (lf 11745452175) (lf 3473761) (lf 11745452175) (lf 11745452175)) (node (lf 1080978823225868432) (lf 835608) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1843297) (lf 131953878499386) (lf 1843297) (lf 1843297))) (node (node (lf 102815008776331) (lf 8658034785) (lf 102815008776331) (lf 102815008776331)) (node (lf 1532058) (lf 3359091) (lf 1532058) (lf 1532058)) (node (lf 16443482325) (lf 138548935098396) (lf 16443482325) (lf 16443482325)) (node (lf 2007269) (lf 128657491050586) (lf 2007269) (lf 2007269)))) (node (node (node (lf 13355835527) (lf 68727060930605) (lf 16107044966) (lf 13355835527)) (node (lf 53328528744465) (lf 3408175) (lf 53328528744465) (lf 53328528744465)) (node (lf 843847) (lf 3506559) (lf 843847) (lf 843847)) (node (lf 1558296054712647706) (lf 15033720928) (lf 1558296054712647706) (lf 1558296054712647706))) (node (node (lf 87420906365063) (lf 1666395641519816754) (lf 87420906365063) (lf 87420906365063)) (node (lf 8633859947400709554314) (lf 3408215) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 183623811153990) (lf 138548129792016) (lf 183623811153990) (lf 183623811153990)) (node (lf 123709890978005) (lf 131953073193006) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 32437673615371) (lf 14020102025498824900668) (lf 32437673615371) (lf 32437673615371)) (node (lf 1433745) (lf 3359079) (lf 1433745) (lf 1433745)) (node (lf 6107603027) (lf 983064) (lf 6107603027) (lf 6107603027)) (node (lf 12987084341976047943712) (lf 14631329882) (lf 12987084341976047943712) (lf 12987084341976047943712))) (node (node (lf 120956816359564) (lf 3326211) (lf 120956816359564) (lf 120956816359564)) (node (lf 68723570860061) (lf 3408249) (lf 68723570860061) (lf 68723570860061)) (node (lf 188022394601542) (lf 13087522846) (lf 188022394601542) (lf 188022394601542)) (node (lf 1908841) (lf 138553095848026) (lf 1908841) (lf 1908841)))) (node (node (node (lf 9597722763) (lf 130307900154029) (lf 131957099724906) (lf 9597722763)) (node (lf 1400995) (lf 3350935) (lf 1400995) (lf 1400995)) (node (lf 15638143177) (lf 86871082516496) (lf 15638143177) (lf 15638143177)) (node (lf 120960977617098) (lf 1335410) (lf 120960977617098) (lf 120960977617098))) (node (node (lf 14026940559) (lf 66528306159701) (lf 14026940559) (lf 14026940559)) (node (lf 15906218155) (lf 3391835) (lf 15906218155) (lf 15906218155)) (node (lf 1712209) (lf 1335320) (lf 1712209) (lf 1712209)) (node (lf 139103053766813) (lf 12482797626) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 102815008792731) (lf 16980541660) (lf 102815008792731) (lf 102815008792731)) (node (lf 1974417) (lf 3441003) (lf 1974417) (lf 1974417)) (node (lf 102158438020455122562727954) (lf 102265050841116) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 15101264080) (lf 15705071722) (lf 15101264080) (lf 15101264080))) (node (node (lf 10551816850933027094542) (lf 3514795) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4228243487) (lf 3506553) (lf 4228243487) (lf 4228243487)) (node (lf 8120901717) (lf 128653464518686) (lf 8120901717) (lf 8120901717)) (node (lf 59930565173323) (lf 128657893703776) (lf 59930565173323) (lf 59930565173323))))))
set_option maxRecDepth 65536 in
private def p1303842 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5a217c11d0225 0x13407742d7861e 0x10ce17d82f88863 0x10d617c82fb05cd) (w 0xbec1664437845a 0x10ee0eb843985f2 0x7e4125443d849e 0xa0c1868266887f)) (q (w 0x110618782f48507 0xc32221c30f0595 0x99c1658445861e 0xcba224c1d7088f) (w 0xbd220bc417028e 0x112e1338445888a 0xb8a217c12f085d 0xbfa226c30d061e))) (q (q (w 0xa04144444f84fe 0xc5e18b82668513 0x75a228c28704fe 0x32a229c147012e) (w 0x10d41144455815a 0x9a410881f904a2 0x116610c823088af 0x76c0ee8167085d)) (q (w 0xb42217c1a30342 0xbac157445b85a6 0xac616982b0855f 0xc3c15e429b8536) (w 0x2a22ec2cb057b 0x2a1c9c3d70726 0x2a1ebc3a307ce 0x2a1cbc39707b2)))) (q (q (q (w 0xa9a1c7c3c1071e 0x9e6147810b04f2 0x44a147c31304cd 0x9820e2c1c50382) (w 0x9f414c43138186 0x414083819e8533 0xf66227824e8783 0x113e0f681ef04b5)) (q (w 0xa1415cc2fb0571 0xad222fc17b050b 0x118617a82b5861e 0x44c124813304b5) (w 0x1196175831488c7 0xaea140c2810539 0xae4156429d87b2 0x119e184830687b3))) (q (q (w 0x29a13fc27f050d 0x104c1d183bd01a6 0x7b40f7825c850f 0x104c1d180a688d3) (w 0x1bc03583928747 0x1b4005446b80e2 0x11be18782a888db 0xadc15fc309057d)) (q (w 0x9c420242b7832e 0x117c03f447184da 0xdcc07e83a488bf 0x3fc07d837488e7) (w 0x7841bf447388e6 0x114403f44758706 0x1004137842688a3 0x9f4174447188e2))))) (q (q (q (q (w 0xba60c083ba84fb 0xd9420381b107d1 0xb6e18782da86cb 0xbc221ac43504a1) (w 0xc3c17742f185f6 0xbee17a825085df 0xbe412c827b0615 0x9ce180827284f7)) (q (w 0xe1217cc23f049d 0x20a185c387047a 0x119c172430f80c2 0xf4c05683ba85cb) (w 0x2840f581e488ef 0x11e611d825e83cb 0x11ee0fc81470459 0x96a21ac4350459))) (q (q (w 0x5ac124447d8432 0x4860fb812088ff 0xb82240c0d90701 0x9406842e185d6) (w 0xb7618482dc804b 0x982175c20f04c1 0xf94236448382de 0x844115446d87ea)) (q (w 0xaa622082a8890b 0x2a220c187049d 0xa8219fc347067e 0x9ce085800104e6) (w 0x76a150c14b0225 0x644098c1df0262 0x28a1a3c10d0222 0x4740ed427984f2)))) (q (q (q (w 0x5ac12d448783ba 0x72408881ca8913 0x72e0a381d68393 0x1ea176c2d305d9) (w 0x1114127448b8096 0x123611e844584ce 0xc42223c44703a5 0x123e1338195057e)) (q (w 0x6840cf80270255 0x1c603880ee804f 0x1ee02c80fd00f5 0x4ae0ad815704e5) (w 0x9420abc1490541 0x56e0fc818d0876 0x22e18d808b0671 0x9ce0cb845d03a5))) (q (q (w 0x8aa150c2ed05a1 0xc5413342d18282 0x5e4142807e85db 0xc561888266850b) (w 0xc4221dc1b3088d 0xc1e13383070612 0xa9c085430984aa 0x99c23282d8854f)) (q (w 0xb661db81f903e6 0xc36186844303a1 0x77a15dc2d30575 0x3dc1ae4311827e) (w 0xe2e1c580a68887 0x5f40ed445d8762 0x1246225843e88cb 0x99a249c11702ed)))))) (q (q (q (q (q (w 0x37c191444d889a 0xa8e151810a892b 0x125e11382e504a9 0x126609381b9033d) (w 0x99a085c2a50215 0xb4c16142a5861a 0xb4e16c83b28587 0x82c10480290251)) (q (w 0x7740b481de85b3 0x3be02f80ee861b 0x5da24dc117026d 0x4240f2446188c2) (w 0x9260f7824883cb 0x2da05ac09f0169 0x41409440b7813e 0x4a60838160820b))) (q (q (w 0x91a083c10702c5 0x7b4111416183de 0x7b60f6822482c7 0x10fa0f7c1ef08fd) (w 0x26c057422384da 0x2be080815e8137 0x78a054c0990151 0x9c4229409d813a)) (q (w 0x78e1d0846c82bf 0x4aa0e5c2710395 0x9bc0ad41018202 0x56e22784628257) (w 0x203dc08d00f5 0x9d4000422584ee 0x91e14580a28003 0x99a051c28d0145)))) (q (q (q (w 0xc0414842678632 0x9de181829484eb 0xa8a000c3030001 0xb24085428b85e6) (w 0x89614f82248217 0x2a050c0a10015 0xdc4005409f813e 0xa461cc800a851b)) (q (w 0x2a14ac39f0015 0xd6c005429f873a 0xb261d0800a8547 0x2a179c39b0015) (w 0xc053400b8642 0x1e00380a68007 0x29a004c009014d 0x40c04e40a78722))) (q (q (w 0x424050409d83ce 0x29e1ed80a68143 0xa42081c3770519 0xf8c14a410987ba) (w 0xa361f0829e83cf 0xb22148c3610545 0xf7c179429587ca 0x2e193800a853f)) (q (w 0x6160c2817f0215 0x126a151c4610445 0xafc15542c9824a 0xb2609f82c88557) (w 0xc52179c1a503b9 0x4942474301857e 0xc6622182588607 0x8aa190c431032d))))) (q (q (q (q (w 0x3a41034327889a 0xafc16e82570336 0x3a61418315060a 0x4f2011c02301e1) (w 0x6bc080413d87b2 0x20c02681990336 0xac018802d06e6 0x4e41918119022a)) (q (w 0x77409f814d026e 0x122a016c389075e 0x83c16c403180a2 0x7e424b8211076a) (w 0x8f40db81a5076e 0x44c0e083bd0772 0x7941d983a90762 0x8bc16c4101827e))) (q (q (w 0x6520a6c1e50752 0x4940ac82c90556 0xee40d2814d076a 0xeac1dd81010766) (w 0xea41d88113036e 0xec418681128203 0x962080c1010752 0x9520a6c0f7060e)) (q (w 0x119c0ca823503fe 0xbd417b82bd05de 0xec4189838a832b 0x6de107822a835f) (w 0x93a0ffc10103b5 0x234142422f84f6 0x5da13dc1870096 0xa161d98117053a)))) (q (q (q (w 0x8f40d7c1af0779 0x5640be8101050a 0x11f41de42858772 0xa140ff429d847a) (w 0xaa409b42858776 0x48c1d981170446 0x4fc1db823d033e 0xde01b80848553)) (q (w 0xee40ee82a9035d 0x44c0ff816702fa 0xeec08083a90762 0x93a0d7c2850756) (w 0x4dc1568433053a 0x77409f8027022e 0x67c09183b30752 0x76c0be816702d6))) (q (q (w 0xea41d88113035e 0xeac1dc83bb0202 0x2342454101850a 0x4dc08b83b2835f) (w 0x77409f83170562 0x9e20ffc19f0246 0x1142142c217042a 0x4c4080429d8096)) (q (w 0xa8e08b82a28263 0x982154c3470201 0x112c12541338266 0x8f410d823103ee) (w 0x86e0be844483ef 0x66c00d80410449 0xb4200dc125040e 0x694175828305c6))))))) (q (q (q (q (q (q (w 0x66e0a082a48083 0x1252103c2330889 0x116c0e882ad8286 0x5a424442c9862e) (w 0xb660fe822c82d3 0x8dc12681f90139 0xb5416c80a301c6 0x96410b82150216)) (q (w 0x9f40c5818904aa 0x66c178843308ce 0x8f4147831505da 0x84412a409d8282) (w 0x6ac11e809d01c7 0x66a04ec31508ce 0x6dc130410b85d2 0xef4020810a8313))) (q (q (w 0xe9c1c483bb013a 0xba41644041875e 0xed204ec041076e 0xe9c10782190036) (w 0x45415382610712 0x5640bc81770232 0xc5415d82c305ba 0x6941d383af062e)) (q (w 0x6ac1de81a70352 0xba402083b7013a 0x3c112401b8772 0x3e09d81370032) (w 0x661de848d0771 0x3a020c0950929 0x4540bb817b02ba 0x6d416282c70516)))) (q (q (q (w 0xe9c1d783b905f2 0xa3c21982b90712 0x75c02082530562 0xdca04ec31708b6) (w 0x81c0bc8079061e 0x4e4101802b0772 0x1041ae809d025a 0xae41d58219076a)) (q (w 0xac418a82dd051e 0xc5c22d81d7041e 0x2bc00782b280f3 0x3e0bb817b0086) (w 0xeec15680790031 0xef200cc2e90036 0xeec1dc8261091a 0x6600c82e9034a))) (q (q (w 0xb4c0bb8233001d 0xe9c1d981170446 0xba400d83bb0712 0xa3c21982b90282) (w 0x641db83170562 0x3c0b28444801f 0x93a007c3bb05d2 0x10cc24683bd08f2)) (q (w 0xd7200cc3bb051e 0x12341de81bf0082 0xeac1dd8019088e 0x3c0cd83b70036) (w 0x88412e400f8772 0x3e174800e8033 0x116200dc23d01c5 0x4a2020c11d023e))))) (q (q (q (q (w 0x49c24c81a3008a 0xeb2021c1110372 0xd7203cc00f03fe 0x8f40d281bd029a) (w 0x27600783ad0776 0xeb41d883a9085d 0x1160948045001e 0x404087809d00f2)) (q (w 0xee400783ad0086 0x5f40fb4043877a 0x4041dd81490262 0xeb203cc00f075a) (w 0x77204ec00f0552 0x121c04e40af82ae 0x962071c00f075a 0x119c11c819701ce))) (q (q (w 0xa3c18a82f1057e 0xeac0ac80e3034a 0xef41dc823d0086 0x44405740438776) (w 0xeb4071c3b10752 0x43c02240e7801e 0xea40738101004e 0x67a022c00f075a)) (q (w 0x4bc03281110252 0x121c0ee842f0202 0x84412b80f706ba 0xec41d48045076e) (w 0x119c1dd83b9047a 0x3c1d683b5062a 0x6940de8318808b 0x8f400783ad008a)))) (q (q (q (w 0xc5423383bb0772 0x84401683b6808b 0x49418180e9034a 0xac402283ab02b2) (w 0xed418a8317057e 0x8f400783ad0086 0xe941dd83bd0772 0x10e03c83b8805b)) (q (w 0xc0a022c0e30201 0x6940dc83ab02b2 0x40402183b5008a 0x10e1dc800f075a) (w 0x11611e821b03bd 0xeb40a583bb0772 0x10e1de8043001e 0xbe2022c0450779))) (q (q (w 0x8540518285030a 0x9541ae80bb01f2 0x121c0d281bd04b2 0xebc022813f05b2) (w 0x10cc1db8389074e 0x9f418a8467051e 0xef41dc823d05da 0x69419040458236)) (q (w 0x1141d58159090e 0xb400783ad013a 0xee40218315057e 0x4cc080402d8776) (w 0xdca021c48703ba 0x65c02680510102 0xeac0ac8315057e 0x6940e381bb06ba)))))) (q (q (q (q (q (w 0x3c1d6802d0086 0x874130400f8772 0x10e0ac8492805b 0x962022c2a10455) (w 0x10e40e94051847a 0x1040b4811280cb 0xa8411640418432 0x5e203cc1470396)) (q (w 0x5640bb409d82b2 0xeb413783ba8147 0x3c13483ba8177 0x9b41dd40e3877a) (w 0x772073c00f076e 0xec41d4811f038a 0x8c4110845c81d3 0x3c05d81df01d2))) (q (q (w 0x97a074c0e701c6 0xea40ab81c102d6 0x55c0e081db0762 0xea407180e701d2) (w 0x3e00780bb0762 0x97205dc1bb03b9 0x1140e540e38186 0x36c1914045828e)) (q (w 0x39e1a0815f08ba 0x3a6132823d045d 0x914121828505a1 0x94412781fd03f6) (w 0xb3c166827d0866 0x9941c483a7075e 0x14c0cb40f7801e 0xeec07b80e680a7)))) (q (q (q (w 0xeb41de82e9076e 0x3de092819881cf 0x3e60fd81fd0509 0x28e0518159056d) (w 0xbea085c04b08bd 0x4f40214115856a 0x43c0c94119822e 0x27c068411b831e)) (q (w 0x121415081d881a3 0x8fc1208278823b 0x414980a8823f 0xcc01a831e8003) (w 0x4a60a2822c824f 0xcaa01ac03508a1 0x6cc0e9412d828a 0x1c00181e6825f))) (q (q (w 0x34c0014131881e 0x1c001838e8267 0xec04241378792 0x52e0c08272827b) (w 0x40a09bc009026d 0x241bd8003000e 0x5bc124414d86f6 0x576130815784ba)) (q (w 0x93a0afc145063d 0x55c016406580ca 0x5640a5402d843a 0x9220abc2650297) (w 0xdba0b2c1610906 0x1120b4c1ab035a 0x24c1af416b84ca 0x63419c416f8686))))) (q (q (q (q (w 0x514095417986da 0x94043412b812e 0x6cc1fb40258072 0xcca043c16906c6) (w 0x1920b4c337047a 0x8c041406584ca 0x4d40b1402380de 0x43408781cc826b)) (q (w 0x21e043836482c7 0x97a0b1c163090d 0x119209ac25d026a 0x4340a94185834a) (w 0x7e4114410d82a2 0x54e03481a082a3 0xd0a0c5c0ad0409 0xeea0c7c3d3030e))) (q (q (w 0x65a0c9c341030e 0x56408b813b0556 0x78c0d2841b0856 0xec01c813f009a) (w 0x77c04081db0056 0x61c2028385010a 0x14a01cc17d0306 0xce409d81590556)) (q (w 0x45c09f81a50692 0x77c0ed806d00b6 0xd3c1aa834b067e 0x604010802b0076) (w 0xcec1ab8081010a 0x64c07e817d0072 0x61c1a5402181f6 0x60c20240398302)))) (q (q (q (w 0x4a201cc03906ae 0x4440a7412984fa 0x6041c2410f821e 0x4ee06e814c8223) (w 0x66c17181a50311 0x12120c1c1410506 0x9a4028418984d6 0xc6044803080a3)) (q (w 0x12320c9c26d0921 0x9c4022419b84d2 0x3e60f480f8808b 0xbea08ec26b0239) (w 0x9b400d419f84da 0x60e13881828037 0xcda09bc3c9026d 0x50c18e41a18286))) (q (q (w 0x46609281188347 0x2020d3c2510775 0x8cc0f9405b80b6 0x4540bd417782ee) (w 0x456132811703f2 0x5ee20e81f90859 0x82c10480290169 0x8413281a68053)) (q (w 0x37422e40b581f6 0x4a417e41a781f6 0x36c0fc8323016a 0x69c1db845d0776) (w 0x2d607d83b304ca 0x28c19440fb804a 0x2040368117009a 0x514005832f0666)))))))) (q (q (q (q (q (q (q (w 0x7740d280850076 0x35c07d813f0042 0x2d406b812d016a 0x35c0af406d8282) (w 0x1b605a80fd00da 0x35e1be81f90709 0x35a07dc11706f9 0x3ec0bb40d781fa)) (q (w 0xdf41c183850446 0xb5c15a80fd0042 0x8b4173843305c6 0x35e132806d01ae) (w 0x3ee20c81f90855 0x4cc003800901a1 0x422068c0d3014e 0x34c09980070012))) (q (q (w 0xa540fc84348253 0x1b401082650212 0x4f406b80b5004a 0x10d2012c0d7016a) (w 0x86036802104ca 0x82036c4090251 0x8605a806d03f2 0x8420880d30011)) (q (w 0xa52010c0b5004a 0x104400180070012 0x11206bc0d3004b 0x2741f440458422) (w 0x2414641298806 0x1034069803b025b 0x2d4010808501b2 0x364069840d000e)))) (q (q (q (w 0x842408021016a 0x192010c0fd016a 0x3fc22e403b831a 0x2d606c80dd0276) (w 0x3f611081650031 0x1960c681b300c9 0x117423980bd01d9 0x3b406780d08267)) (q (w 0x103c11e8412819f 0x8f409840d18822 0x1c004829507ae 0x4ca068c0d10006) (w 0x24050413b81a6 0x2860f58003000e 0x452067c0cf0265 0x53420481870096))) (q (q (w 0x2d4206813b01ae 0x33e0678133069a 0x456214823d0849 0x4ce1b681b107e9) (w 0x62209dc30b0705 0x18c075413d85ca 0xb7c219824c80c7 0x99423a81f9040a)) (q (w 0x4ec1c2837f0422 0x2fc0b2825d070e 0x2d41c0814d0162 0x2ac010837506fa) (w 0x2d6010837501da 0x10f204ec1870139 0x4ee132818d028e 0x146134830700a1))))) (q (q (q (q (w 0xd340038009067d 0xa7a0a2c34d0006 0x102c00480070006 0x24001809e82bf) (w 0x3c01083a482cb 0xf2c08c83c282ef 0xe5a08cc3cd07a2 0x69e00380090006)) (q (w 0x25604a80930635 0x69a0d4c0070015 0xc08441a787f6 0x6b620480070012) (w 0x4e2098c0090261 0xbb20dac0cb0536 0x4a20dbc02104d6 0x3fc05a41298576))) (q (q (w 0x32c00880a8816b 0x4612382750192 0xa0a064c2e10409 0x50422440ff8042) (w 0x84406481b68373 0x6fe01c84448193 0x420b6c16d00ed 0x7840644011815a)) (q (w 0x1dc0b982488193 0x5ce0a3842880ef 0x5060a181410661 0x596053800702c9) (w 0xca2098c40f0261 0x6a20e2c3370356 0x10820d4c0030012 0x3e411641cb88ee)))) (q (q (q (w 0xc004829081f3 0xc09641d9800e 0x6ac1f7412d800e 0x10c20a41e38846) (w 0x7a60c084448087 0x11240d0843b0345 0x62e0f0818a8343 0xe4a0d1c0db0049)) (q (w 0x7ae00480070006 0x2096c40d0259 0x8b406681fd0132 0x2661f581ea8003) (w 0x50c19a818d0635 0x3b20a1c1d303aa 0x7ae23481d582ca 0xc720d4c32d0351))) (q (q (w 0x25604a8339012e 0x7ce0a2809303b1 0x7de1ac818d0859 0x4b203fc02f00fd) (w 0x1fa0ffc0db01be 0xbc18d407f8096 0x1082101c07d0916 0xca208ec427023a)) (q (w 0x6ac1ac42078066 0xa940e280970692 0x8260e780390282 0xd9a105c19b0261) (w 0x7ce0f981450126 0x4e60cc82070271 0x1cc03a81710091 0x78c02283f08093)))))) (q (q (q (q (q (w 0x11612981ab038a 0x12c04780b50069 0x1ce08b810a806b 0x794014c2190051) (w 0x3f40ea407581fa 0x1140b9408f88d2 0x1160eb81d3038a 0x42e1d1820b0049)) (q (w 0x10840e580c9084d 0xf4c216842b0836 0x45e0dc812c8193 0x105c19881690445) (w 0xa0c17d4171866a 0x38e071813482e7 0xf2c1e7812b0649 0x66c1c1412b87a6))) (q (q (w 0xd41c380b5070a 0xe02088c0350222 0x5340fc823b0032 0x6341be8173088a) (w 0xd405a8111070a 0xd606180e08033 0x207cc0f90455 0x2d40f440018026)) (q (w 0xd5c1ac8355047a 0x15400040138032 0x114403e80cd00ae 0x9fc048802f028e) (w 0x3f40a24001862e 0x202ac0130032 0x99c171828108f6 0x51406d831b0506)))) (q (q (q (w 0xd0c02a835306ae 0x6405a83450676 0x1561b381d88003 0xd4c1078147064d) (w 0x405a808f02ba 0xc6a000c0190026 0x640a2800101b6 0x7dc0d981788003)) (q (w 0xb2c04a81a10286 0x51c1b540138506 0x8242244019863a 0x10ec00c40578282) (w 0x1e421440198892 0x1f6214817b066e 0x4ac1a1408f8032 0x73c01c808e8123))) (q (q (w 0x840b9408f812a 0x66a088c1f901fb 0xa541c783d70042 0x8f4032412b83ce) (w 0xf541e883d306be 0x122032c0210686 0x4ac02e8083003e 0x634222401f80b6)) (q (w 0x4dc01280d10042 0x15a095c0dd028a 0x84047808100c2 0x73c01c812b0122) (w 0x5bc03240578002 0xe400f40618042 0x36c085401f806e 0x15c00f80610072))))) (q (q (q (q (w 0xea00fc1cf0002 0xee0a2802501a2 0x54202bc02108a9 0x2d4067406184da) (w 0x23e04b813a80cb 0x3e203cc27100f1 0x7cc097409184d2 0xbfc22d80ef00aa)) (q (w 0x940688039049e 0x3740e780010746 0x51c08e40cf803e 0x51c0b840f9866a) (w 0x8b40fc8414823b 0x9f407c811d0312 0x1f41668433059e 0x109c08a844080fb))) (q (q (w 0x55c18440f986a6 0xf5c0f38211047a 0x11ac14a829f051a 0x204026806f00d6) (w 0x55c00c4115806e 0x11ac14a83d703ce 0x604035806f009a 0x66035806f052a)) (q (w 0x11ac14a814b03cd 0x204026806f00d6 0x1f407c411d806e 0x21c02282cd0866) (w 0x1160e78039012a 0x16c02480c101c1 0x314022807d80be 0x400f8071019e)))) (q (q (q (w 0xa44049833e808b 0x454040806f00d6 0xdc03881cf010e 0x20c01e804880df) (w 0x114037805f00b6 0xf6067801f0002 0x87c11381210225 0x294058820d041e)) (q (w 0x5c09c803b0246 0x43400980f9002a 0x10cc0ba80850282 0x1423782bd04fa) (w 0xb3c1668107008e 0x13403580190596 0x21c0e4808103a6 0x33c062807d012a))) (q (q (w 0x5840e780390236 0x7c01e800100e2 0x47406d81f28027 0x7c03881cf010e) (w 0x407780010026 0x2dc0764013803e 0x59200ac15d0186 0xb40ea4017817e)) (q (w 0x3142348023002a 0x4da000c0130002 0x47a00ac1170042 0x2e410981fb03fa) (w 0x4dc0b58079011e 0xf1c1e983250686 0xf3c1df83d1071a 0x2a00cc021079a))))))) (q (q (q (q (q (q (w 0x240038003028e 0x7e189844f025a 0x7a01dc07704c5 0x642238449034a) (w 0x6406d80148033 0xd0a00ac1cf0072 0x74200cc325012e 0xb2c01d81a50282)) (q (w 0x30400c80210506 0x6604a80e1006a 0x840f4823b0269 0x6406d8137004a) (w 0x73c0628039002a 0x60a00ac0010026 0x4b409b80390042 0x4c0e78015005a))) (q (q (w 0x62c08440158002 0x240038003041e 0xb740d2844f04b6 0x7a418a84470476) (w 0x94098815f0042 0x31403a8039026e 0x73c0098001002a 0xcbc107818a8007)) (q (w 0xb7404b825d01be 0x7a418a80030476 0x4c40af81450042 0x1d406e8137004a) (w 0x400980c5002a 0x92c0f882348003 0x28c160843305e2 0xd62001c159032e)))) (q (q (q (w 0x5a411e802f053a 0xe02009c0b50616 0x2d41a9833100fe 0x66017829c802b) (w 0xd5a00fc32f069e 0x2d41c283350032 0x7e400f837c8033 0xbd4144824b002a)) (q (w 0x2d414182670026 0xbc03940158032 0xe0c19983550832 0x63a00ac0b5002a) (w 0x2ac026804f01e6 0xa6414480cb0406 0xc6c01782ed04ce 0x2d40c383390676))) (q (q (w 0x7d200ac019002a 0xa0c0f08205018e 0x18417182d705b6 0x564151401f8422) (w 0x1c401c840307d2 0x64a01dc401080a 0xec1e280210072 0x10142018407047a)) (q (w 0xee00083fd0802 0xec00080dd034d 0x7e0fc801e8077 0x10c1f7403d86a2) (w 0x6a021c2b508ae 0xda420a83ed0362 0xbd417b84670086 0xd3a021c23d049e))))) (q (q (q (q (w 0xf60218187007a 0x3e40ac81b10329 0xf420f836b07e2 0x134075403d847a) (w 0x8ac17182bd032e 0x564108830d027e 0xfd409984210226 0x29401e83e5084e)) (q (w 0x58c1a380e1017a 0x31401d807100fa 0x8340118104807b 0x38405e8035007a) (w 0x31401d834700e2 0x94409f8436807b 0x44c0c38043861a 0x10b41ac842902f6))) (q (q (w 0x10a022c41307ce 0x1094089818701f6 0x103c1f183550856 0x1f40b18045007a) (w 0xec1a380c500e2 0x77c1868190807b 0x7c14f4043829e 0xd1c02140458212)) (q (w 0x6e09e801a8087 0xd441f781870005 0xe11e801b082a 0x8417381890799) (w 0x5f40cd824f0866 0x8f400181a503b6 0x6e0b180428007 0x462023c1850335)))) (q (q (q (w 0xac0be819b0042 0xc09f808503be 0x3e407f82f48007 0x134001402b879e) (w 0x32401d802b0102 0x3f2001c03d018a 0xd641ea817b030e 0xac0648003009f)) (q (w 0x832001c0c5007a 0x12402e8061820a 0x38401a80c1017a 0xd1c001801b00b6) (w 0xf32001c0c50076 0x62200dc3cb003e 0x5f40c383510622 0x840db844504fa))) (q (q (w 0x324027823d0036 0x20200dc0c50056 0xd405e820d033a 0x63c074401f81c2) (w 0x121a015c0510042 0xc00d8043003e 0xe01e80c50076 0x61c01080fb02e5)) (q (w 0xd5421583d1084a 0xc02001c03d0006 0x24022401b8042 0x61c22b8409000e) (w 0xe8c0a2802502be 0x27a003c0db03fe 0x8c040806100d6 0x36c00381ed014e)))))) (q (q (q (q (q (w 0x1c401b83470262 0x1e01d800301b6 0x1112004c01b00a5 0x3440128021030e) (w 0x36c00dc137028a 0x152001c003000e 0x13402f81970362 0x56417a82bd0102)) (q (w 0x34401280990882 0x1c409883a3028a 0x37400d400781ba 0xaa001c003000e) (w 0x4a418b4007808e 0xde401c834b0096 0x23400c401f816a 0x6619a8357070a))) (q (q (w 0x66c18581af06b1 0xd540d783828047 0x13422281690046 0x5f40e680630092) (w 0xd1c0ef81dd061a 0x53a011c31704fe 0x80a015c34702c6 0x40c19f800b011a)) (q (w 0x2e033804d016a 0xd60e1816d03b5 0x80414982770135 0x33409c80a9003a) (w 0x121c09381a50196 0x1400680350226 0x18c024804d0016 0x8ac0fe81f90056)))) (q (q (q (w 0x64011813f045a 0x29405c80c1017a 0xd1c07280c501c2 0xa6418a82bf05c6) (w 0xc5c13f82ed055e 0x2d414182f501f2 0x160008003003e 0x514012804b0139)) (q (w 0x36c0a680990262 0x2d414782b9000a 0x4fc04840058006 0x3d40ef8345067a) (w 0x5f40c7818702fe 0x1ea003c19b000e 0xf541fb800b8096 0x1c1c3833706b2))) (q (q (w 0x2c1f9400d816a 0xd541c1833307a2 0x6c06d8019001a 0x400f800501f2) (w 0x9fc14182f505c6 0x1600180b5062e 0x8f400081bf0809 0x42028403080e)) (q (w 0xcea005c003016a 0x2241b7400d8116 0x61c0cd401d870e 0x1a400a800d003a) (w 0x31407080bd01e2 0xc00c8005016a 0x42c0c38144801b 0x68c00fc0db003b))))) (q (q (q (q (w 0x3600180b5001a 0x9ec0de815502a5 0xccc046802f002a 0xe0c2158355016a) (w 0x2d4006842b003e 0x1600580050006 0xe411e819307f9 0x420284070802)) (q (w 0x4c220400b816a 0xe1c19b8359011a 0xbd417180f9000e 0x2c00c80b50506) (w 0x7a002c003000a 0x68c0028003016a 0x3ec0cf4005800a 0xd542158425030e))) (q (q (w 0xc05a8283000a 0x37400e8024800b 0xe00180b5000a 0x694042803f03b9) (w 0xc40a6815900a6 0x5c07640058042 0x42003c46902ba 0x90414c81fd03f2)) (q (w 0x6fc176817307fe 0xe401080b9005a 0x100c20083c5034e 0x2e202839507f2) (w 0x1412f81c700a9 0x111413f82c30476 0x2640c38021062e 0x3840988145026e)))) (q (q (q (w 0x7bc12f4005804a 0x924071400d83b6 0x314002802d0382 0x4005800d0376) (w 0x4da002c003000e 0x1540ac81eb0012 0x6940dd81c70132 0x4c400081a7001a)) (q (w 0x6001800501ba 0x57a001c0b301d9 0xa1c001812d08ae 0x35c069806d0072) (w 0x6a002c00101ce 0x39c002800981a6 0x1c403240058002 0x4007810102c6))) (q (q (w 0x115a002c005068e 0xa1c0a2812d030e 0xc06b806d02be 0x4002800381a6) (w 0x19406d807c800b 0x14001800f08ba 0x240bb40038002 0x1172001c0010006)) (q (w 0xc06e800581b2 0x1e00380038002 0x6003800102ed 0x940d681870221) (w 0x34c0a28137025a 0x12003c001000e 0x1c00080c501aa 0x9b413484288003))))))))) (q (q (q (q (w 0x9a41358426800f 0x1e003842c8013 0x2e0d3826f0049 0x6d2003c009000d) (w 0xa004c125015a 0x9b40124003800e 0x4606d800d825a 0x4e01282690745)) (q (w 0x22005c0dd0015 0x2c23840098042 0x374009400b8002 0x40dd8007800e) (w 0x1c00040158016 0xcd41368330800f 0x59c0208026802f 0xf0422780af0292))) (q (q (w 0x43c0ad40198176 0x76c24380190022 0x1c1e080010176 0x42003c0150016) (w 0xcc0d4401181be 0x5606e8011000a 0xcc00780d30019 0x9940088015002e)) (q (w 0xbcc07b400f8002 0x15c09f8297057e 0x264002800f0012 0x2606e80070016) (w 0xa4005c0130001 0x3740508005018a 0x164040814c800b 0x140af8009009a)))) (q (w 0x3740038099026e 0x140f5800a800b 0x34000400581ba 0x5740014001800a) (w 0x80050186 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1303842 : (runProg 5 (evenMask 217) (s1303842,get4 s1303842 0) p1303842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h43 h55 h59 h61 h80 h91 h94 h95 h96 h107 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u89 := (R u123 (R u92 (R u91 Z1371 91) 92) 123)
  have u83 := (R u123 (R u92 (R u91 Z1376 91) 92) 123)
  have u75 := (R u123 (R u92 (R u91 Z1377 91) 92) 123)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have good : Claims4 f s1303842 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2710,Z4137,(R (R u1 Z18 1) u2 2)⟩,⟨(R (R (R (R Z773 u75 75) u80 80) u95 95) u111 111),Z3339,(R (R (R (R Z773 u75 75) u80 80) u95 95) u111 111),(R (R (R (R Z773 u75 75) u80 80) u95 95) u111 111)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3866,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R u43 Z2229 43),Z3977,(R u43 Z2229 43),(R u43 Z2229 43)⟩⟩,⟨⟨(R u65 Z231 65),Z2794,(R Z4160 u124 124),(R u65 Z231 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z3632,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1850,Z3899,Z1850,Z1850⟩,⟨(R (R Z2325 u111 111) u125 125),(R Z4014 u124 124),(R (R Z2325 u111 111) u125 125),(R (R Z2325 u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z417 1),Z2969,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u88 (R u82 Z1114 82) 88),Z3737,(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u39 Z2019 39),(R Z3922 u76 76),(R u39 Z2019 39),(R u39 Z2019 39)⟩,⟨Z2367,Z4052,Z2367,Z2367⟩⟩,⟨⟨Z648,(R (R (R Z3227 u94 94) u125 125) u128 128),Z648,Z648⟩,⟨(R u88 (R Z1231 u84 84) 88),Z3806,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R (R Z2114 u107 107) u121 121),Z3948,(R (R Z2114 u107 107) u121 121),(R (R Z2114 u107 107) u121 121)⟩,⟨Z2499,Z4096,Z2499,Z2499⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2747 u119 119) u125 125),(R Z4142 u115 115),(R u65 Z31 65)⟩,⟨Z778,Z3467,Z778,Z778⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3875,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2235,Z3981,Z2235,Z2235⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2881 u24 24) u55 55),Z4164,(R u65 Z239 65)⟩,⟨(R Z941 u27 27),Z3680,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1900 u103 103),Z3908,(R Z1900 u103 103),(R Z1900 u103 103)⟩,⟨Z2331,Z4021,Z2331,Z2331⟩⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z3015 u90 90) u121 121) u124 124),(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨(R (R Z1151 u24 24) u55 55),Z3756,(R (R Z1151 u24 24) u55 55),(R (R Z1151 u24 24) u55 55)⟩,⟨Z2051,(R Z3930 u76 76),Z2051,Z2051⟩,⟨Z2378,Z4058,Z2378,Z2378⟩⟩,⟨⟨Z654,(R u63 Z3265 63),Z654,Z654⟩,⟨Z1455,Z3829,Z1455,Z1455⟩,⟨(R u98 Z2154 98),(R Z3955 u115 115),(R u98 Z2154 98),(R u98 Z2154 98)⟩,⟨(R u34 (R u18 Z2557 18) 34),Z4124,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2755,(R Z4150 u124 124),(R u1 Z100 1)⟩,⟨Z786,Z3498,Z786,Z786⟩,⟨(R u98 Z1739 98),Z3882,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R (R (R Z2273 u76 76) u107 107) u124 124),Z3992,(R (R (R Z2273 u76 76) u107 107) u124 124),(R (R (R Z2273 u76 76) u107 107) u124 124)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z2906 u119 119) u128 128),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1058,Z3686,Z1058,Z1058⟩,⟨(R u98 Z1942 98),Z3914,(R u98 Z1942 98),(R u98 Z1942 98)⟩,⟨Z2339,Z4027,Z2339,Z2339⟩⟩,⟨⟨Z622,(R (R Z3096 u28 28) u59 59),Z622,Z622⟩,⟨(R (R (R Z1181 u83 83) u95 95) u119 119),Z3762,(R (R (R Z1181 u83 83) u95 95) u119 119),(R (R (R Z1181 u83 83) u95 95) u119 119)⟩,⟨(R Z2061 u103 103),(R Z3935 u76 76),(R Z2061 u103 103),(R Z2061 u103 103)⟩,⟨(R Z2456 u47 47),(R Z4062 u121 121),(R Z2456 u47 47),(R Z2456 u47 47)⟩⟩,⟨⟨Z660,(R u63 Z3272 63),Z660,Z660⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3837,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u98 Z2161 98),Z3962,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2597,Z4129,Z2597,Z2597⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z2781,(R (R Z4155 u115 115) u121 121),(R u1 Z207 1)⟩,⟨(R u18 (R u1 Z833 1) 18),Z3540,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u43 (R u39 Z1764 39) 43),Z3886,(R u43 (R u39 Z1764 39) 43),(R u43 (R u39 Z1764 39) 43)⟩,⟨(R (R Z2300 u47 47) u61 61),(R Z4006 u115 115),(R (R Z2300 u47 47) u61 61),(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨Z340,(R (R Z2935 u59 59) u61 61),Z340,Z340⟩,⟨Z1076,Z3719,Z1076,Z1076⟩,⟨(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3918 u76 76),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R (R u39 Z1982 39) u47 47) u55 55)⟩,⟨Z2357,(R Z4031 u121 121),Z2357,Z2357⟩⟩,⟨⟨Z634,(R Z3200 u61 61),Z634,Z634⟩,⟨(R u96 (R u88 Z1217 88) 96),Z3789,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u43 Z2076 43),(R Z3939 u76 76),(R u43 Z2076 43),(R u43 Z2076 43)⟩,⟨Z2461,Z4086,Z2461,Z2461⟩⟩,⟨⟨Z729,Z3328,Z729,Z729⟩,⟨Z1519,Z3860,Z1519,Z1519⟩,⟨(R (R (R u43 Z2193 43) u47 47) u59 59),Z3972,(R (R (R u43 Z2193 43) u47 47) u59 59),(R (R (R u43 Z2193 43) u47 47) u59 59)⟩,⟨Z2652,Z4133,Z2652,Z2652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2721 u55 55) u61 61),(R Z4138 u121 121),(R u65 Z26 65)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z3341,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3868,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨(R u43 Z2230 43),(R Z3978 u121 121),(R u43 Z2230 43),(R u43 Z2230 43)⟩⟩,⟨⟨(R u65 Z232 65),Z2802,Z4161,(R u65 Z232 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z3635,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1852,Z3900,Z1852,Z1852⟩,⟨(R (R Z2326 u111 111) u125 125),Z4016,(R (R Z2326 u111 111) u125 125),(R (R Z2326 u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z421 1),Z2977,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u88 (R u82 Z1115 82) 88),Z3739,(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u39 Z2020 39),(R Z3924 u76 76),(R u39 Z2020 39),(R u39 Z2020 39)⟩,⟨Z2368,Z4055,Z2368,Z2368⟩⟩,⟨⟨Z650,(R (R Z3229 u94 94) u128 128),Z650,Z650⟩,⟨(R u18 Z1293 18),Z3826,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R Z2116 u107 107) u121 121),Z3951,(R (R Z2116 u107 107) u121 121),(R (R Z2116 u107 107) u121 121)⟩,⟨Z2511,(R Z4098 u121 121),Z2511,Z2511⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z2748 u119 119) u125 125),Z4144,(R (R u65 Z34 65) u66 66)⟩,⟨Z779,Z3488,Z779,Z779⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3876,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨Z2240,Z3982,Z2240,Z2240⟩⟩,⟨⟨Z300,(R (R Z2883 u24 24) u55 55),(R (R Z4165 u121 121) u124 124),Z300⟩,⟨Z1023,Z3682,Z1023,Z1023⟩,⟨(R Z1901 u103 103),Z3909,(R Z1901 u103 103),(R Z1901 u103 103)⟩,⟨Z2332,Z4024,Z2332,Z2332⟩⟩,⟨⟨(R u43 Z519 43),(R Z3092 u59 59),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1153 u24 24) u55 55),Z3758,(R (R Z1153 u24 24) u55 55),(R (R Z1153 u24 24) u55 55)⟩,⟨Z2054,(R Z3931 u76 76),Z2054,Z2054⟩,⟨Z2379,(R Z4059 u115 115),Z2379,Z2379⟩⟩,⟨⟨Z656,(R u63 Z3266 63),Z656,Z656⟩,⟨(R (R (R Z1494 u89 89) u94 94) u95 95),Z3830,(R (R (R Z1494 u89 89) u94 94) u95 95),(R (R (R Z1494 u89 89) u94 94) u95 95)⟩,⟨(R u98 Z2157 98),Z3957,(R u98 Z2157 98),(R u98 Z2157 98)⟩,⟨(R u98 (R u82 Z2577 82) 98),Z4126,(R u98 (R u82 Z2577 82) 98),(R u98 (R u82 Z2577 82) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2756,Z4152,(R u1 Z102 1)⟩,⟨Z790,Z3500,Z790,Z790⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3883,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩,⟨(R (R (R Z2274 u76 76) u107 107) u124 124),Z3998,(R (R (R Z2274 u76 76) u107 107) u124 124),(R (R (R Z2274 u76 76) u107 107) u124 124)⟩⟩,⟨⟨(R u39 Z310 39),Z2920,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1064,Z3706,Z1064,Z1064⟩,⟨(R u98 Z1943 98),(R Z3915 u121 121),(R u98 Z1943 98),(R u98 Z1943 98)⟩,⟨Z2345,(R Z4028 u115 115),Z2345,Z2345⟩⟩,⟨⟨Z628,Z3177,Z628,Z628⟩,⟨(R u96 (R u88 Z1210 88) 96),Z3763,(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨(R Z2062 u103 103),(R Z3936 u76 76),(R Z2062 u103 103),(R Z2062 u103 103)⟩,⟨(R Z2458 u47 47),(R Z4063 u124 124),(R Z2458 u47 47),(R Z2458 u47 47)⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z3317,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),Z3854,(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z1499 u89 89) u95 95) u125 125)⟩,⟨(R u98 Z2163 98),Z3963,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R (R Z2615 u55 55) u59 59),(R Z4130 u121 121),(R (R Z2615 u55 55) u59 59),(R (R Z2615 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z2782,(R (R Z4156 u115 115) u124 124),(R u1 Z211 1)⟩,⟨(R u18 (R u1 Z836 1) 18),Z3542,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1799,(R Z3895 u76 76),Z1799,Z1799⟩,⟨(R (R Z2302 u47 47) u61 61),Z4008,(R (R Z2302 u47 47) u61 61),(R (R Z2302 u47 47) u61 61)⟩⟩,⟨⟨Z343,Z2965,Z343,Z343⟩,⟨(R u18 Z1094 18),Z3722,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3919 u76 76),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R (R u39 Z1983 39) u47 47) u55 55)⟩,⟨Z2358,(R Z4032 u124 124),Z2358,Z2358⟩⟩,⟨⟨Z645,(R (R Z3224 u125 125) u128 128),Z645,Z645⟩,⟨(R u96 (R u88 Z1222 88) 96),Z3801,(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R u43 Z2077 43),Z3942,(R u43 Z2077 43),(R u43 Z2077 43)⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),Z4090,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R Z747 u47 47),Z3333,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u63 Z1568 63),Z3861,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R (R u43 Z2195 43) u47 47) u59 59),Z3974,(R (R (R u43 Z2195 43) u47 47) u59 59),(R (R (R u43 Z2195 43) u47 47) u59 59)⟩,⟨Z2664,Z4134,Z2664,Z2664⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2722 u55 55) u61 61),(R Z4139 u124 124),(R u65 Z27 65)⟩,⟨(R (R (R (R Z775 u75 75) u80 80) u95 95) u111 111),Z3463,(R (R (R (R Z775 u75 75) u80 80) u95 95) u111 111),(R (R (R (R Z775 u75 75) u80 80) u95 95) u111 111)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3873,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u43 Z2231 43),(R Z3979 u124 124),(R u43 Z2231 43),(R u43 Z2231 43)⟩⟩,⟨⟨(R u65 Z237 65),Z2805,(R Z4162 u121 121),(R u65 Z237 65)⟩,⟨(R u82 Z912 82),Z3639,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u39 Z1866 39),Z3902,(R u39 Z1866 39),(R u39 Z1866 39)⟩,⟨Z2329,Z4018,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z450 65),Z2978,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1129,Z3745,Z1129,Z1129⟩,⟨(R u39 Z2021 39),(R Z3926 u76 76),(R u39 Z2021 39),(R u39 Z2021 39)⟩,⟨Z2369,Z4056,Z2369,Z2369⟩⟩,⟨⟨Z651,(R u63 Z3236 63),Z651,Z651⟩,⟨Z1447,Z3827,Z1447,Z1447⟩,⟨(R u34 Z2134 34),Z3952,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R (R Z2538 u115 115) u121 121),(R Z4100 u124 124),(R (R Z2538 u115 115) u121 121),(R (R Z2538 u115 115) u121 121)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z2750 u119 119) u125 125),Z4146,Z88⟩,⟨Z782,Z3495,Z782,Z782⟩,⟨(R u98 Z1735 98),Z3880,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2242,Z3985,Z2242,Z2242⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z2884 u24 24) u55 55),(R Z4167 u124 124),(R u39 Z304 39)⟩,⟨Z1038,Z3683,Z1038,Z1038⟩,⟨(R u34 Z1910 34),Z3911,(R u34 Z1910 34),(R u34 Z1910 34)⟩,⟨Z2333,Z4025,Z2333,Z2333⟩⟩,⟨⟨Z618,(R (R Z3093 u28 28) u59 59),Z618,Z618⟩,⟨(R (R Z1154 u24 24) u55 55),Z3760,(R (R Z1154 u24 24) u55 55),(R (R Z1154 u24 24) u55 55)⟩,⟨Z2057,(R Z3933 u76 76),Z2057,Z2057⟩,⟨Z2380,Z4060,Z2380,Z2380⟩⟩,⟨⟨Z657,(R u63 Z3269 63),Z657,Z657⟩,⟨(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z3831,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125)⟩,⟨(R u98 Z2158 98),(R Z3959 u124 124),(R u98 Z2158 98),(R u98 Z2158 98)⟩,⟨(R u98 (R u82 Z2586 82) 98),(R Z4127 u115 115),(R u98 (R u82 Z2586 82) 98),(R u98 (R u82 Z2586 82) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2767,(R Z4153 u115 115),(R u65 Z115 65)⟩,⟨Z792,Z3519,Z792,Z792⟩,⟨(R u43 (R u39 Z1751 39) 43),Z3884,(R u43 (R u39 Z1751 39) 43),(R u43 (R u39 Z1751 39) 43)⟩,⟨(R (R Z2297 u47 47) u61 61),Z3999,(R (R Z2297 u47 47) u61 61),(R (R Z2297 u47 47) u61 61)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z2933 u59 59) u61 61),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1070,Z3716,Z1070,Z1070⟩,⟨(R u98 Z1948 98),(R Z3916 u124 124),(R u98 Z1948 98),(R u98 Z1948 98)⟩,⟨Z2354,Z4029,Z2354,Z2354⟩⟩,⟨⟨Z630,(R Z3198 u61 61),Z630,Z630⟩,⟨(R u88 Z1212 88),Z3773,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2064,(R (R Z3937 u76 76) u121 121),Z2064,Z2064⟩,⟨(R Z2459 u47 47),Z4064,(R Z2459 u47 47),(R Z2459 u47 47)⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z3319,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1507,Z3858,Z1507,Z1507⟩,⟨Z2166,Z3965,Z2166,Z2166⟩,⟨(R (R Z2616 u55 55) u59 59),(R Z4131 u124 124),(R (R Z2616 u55 55) u59 59),(R (R Z2616 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z2788,(R Z4157 u115 115),(R u1 Z213 1)⟩,⟨(R u18 (R u1 Z840 1) 18),Z3543,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u98 Z1836 98),Z3896,(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨Z2311,Z4010,Z2311,Z2311⟩⟩,⟨⟨(R u88 Z382 88),Z2966,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 (R u82 Z1103 82) 88),Z3733,(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3920 u76 76),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R (R u39 Z1984 39) u47 47) u55 55)⟩,⟨Z2359,Z4033,Z2359,Z2359⟩⟩,⟨⟨Z646,(R (R (R Z3225 u94 94) u125 125) u128 128),Z646,Z646⟩,⟨(R u96 (R u88 Z1223 88) 96),Z3803,(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R u43 Z2080 43),Z3943,(R u43 Z2080 43),(R u43 Z2080 43)⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z4092 u115 115),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R Z748 u47 47),Z3335,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u63 Z1569 63),Z3862,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2223,(R Z3975 u115 115),Z2223,Z2223⟩,⟨Z2665,(R Z4135 u115 115),Z2665,Z2665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z2724 u55 55) u61 61),Z4140,(R u65 Z29 65)⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z3465,(R (R (R Z776 u75 75) u95 95) u111 111),(R (R (R Z776 u75 75) u95 95) u111 111)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3874,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u43 Z2233 43),Z3980,(R u43 Z2233 43),(R u43 Z2233 43)⟩⟩,⟨⟨(R u65 Z238 65),(R Z2880 u55 55),(R Z4163 u124 124),(R u65 Z238 65)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),Z3641,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90)⟩,⟨Z1886,Z3905,Z1886,Z1886⟩,⟨Z2330,Z4020,Z2330,Z2330⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z3013 u90 90) u121 121) u124 124),(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨Z1140,Z3749,Z1140,Z1140⟩,⟨Z2031,(R Z3927 u76 76),Z2031,Z2031⟩,⟨Z2371,Z4057,Z2371,Z2371⟩⟩,⟨⟨Z652,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),Z652,Z652⟩,⟨Z1453,Z3828,Z1453,Z1453⟩,⟨(R u98 Z2145 98),Z3954,(R u98 Z2145 98),(R u98 Z2145 98)⟩,⟨(R u34 (R u18 Z2551 18) 34),Z4102,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2753,(R Z4148 u121 121),(R u1 Z99 1)⟩,⟨Z784,Z3496,Z784,Z784⟩,⟨(R u98 Z1736 98),Z3881,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R (R (R Z2272 u76 76) u107 107) u124 124),Z3986,(R (R (R Z2272 u76 76) u107 107) u124 124),(R (R (R Z2272 u76 76) u107 107) u124 124)⟩⟩,⟨⟨Z308,(R u88 Z2901 88),Z308,Z308⟩,⟨Z1048,Z3684,Z1048,Z1048⟩,⟨(R u98 Z1932 98),(R Z3912 u115 115),(R u98 Z1932 98),(R u98 Z1932 98)⟩,⟨Z2337,Z4026,Z2337,Z2337⟩⟩,⟨⟨Z621,(R (R Z3094 u28 28) u59 59),Z621,Z621⟩,⟨(R u88 Z1158 88),Z3761,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2060 u103 103),(R (R Z3934 u76 76) u115 115),(R Z2060 u103 103),(R Z2060 u103 103)⟩,⟨Z2435,Z4061,Z2435,Z2435⟩⟩,⟨⟨Z658,(R u63 Z3270 63),Z658,Z658⟩,⟨(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z3833,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125)⟩,⟨(R u98 Z2160 98),Z3960,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u98 (R u82 Z2587 82) 98),Z4128,(R u98 (R u82 Z2587 82) 98),(R u98 (R u82 Z2587 82) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2768,(R Z4154 u115 115),(R u65 Z127 65)⟩,⟨Z795,Z3538,Z795,Z795⟩,⟨(R u43 (R u39 Z1763 39) 43),Z3885,(R u43 (R u39 Z1763 39) 43),(R u43 (R u39 Z1763 39) 43)⟩,⟨(R (R Z2299 u47 47) u61 61),Z4000,(R (R Z2299 u47 47) u61 61),(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨Z331,(R (R Z2934 u59 59) u61 61),Z331,Z331⟩,⟨Z1072,Z3718,Z1072,Z1072⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),Z3917,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩,⟨Z2356,Z4030,Z2356,Z2356⟩⟩,⟨⟨Z632,(R Z3199 u61 61),Z632,Z632⟩,⟨(R u96 (R u88 Z1216 88) 96),Z3784,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u43 Z2065 43),(R (R Z3938 u76 76) u124 124),(R u43 Z2065 43),(R u43 Z2065 43)⟩,⟨(R Z2460 u47 47),Z4084,(R Z2460 u47 47),(R Z2460 u47 47)⟩⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z3327,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨Z1510,Z3859,Z1510,Z1510⟩,⟨(R (R (R u43 Z2191 43) u47 47) u59 59),Z3968,(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R (R u43 Z2191 43) u47 47) u59 59)⟩,⟨Z2647,Z4132,Z2647,Z2647⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z2789,Z4158,(R u65 Z221 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z3613,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u98 Z1839 98),Z3897,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨(R (R Z2323 u111 111) u125 125),(R Z4012 u121 121),(R (R Z2323 u111 111) u125 125),(R (R Z2323 u111 111) u125 125)⟩⟩,⟨⟨(R u88 Z389 88),Z2968,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u82 Z1109 82),Z3735,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2011,(R Z3921 u76 76),Z2011,Z2011⟩,⟨Z2365,Z4051,Z2365,Z2365⟩⟩,⟨⟨Z647,(R (R (R Z3226 u94 94) u125 125) u128 128),Z647,Z647⟩,⟨(R u96 (R u88 Z1228 88) 96),Z3805,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2089,Z3945,Z2089,Z2089⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),Z4094,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R Z749 u47 47),Z3337,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u63 Z1573 63),Z3863,(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨(R u43 Z2226 43),Z3976,(R u43 Z2226 43),(R u43 Z2226 43)⟩,⟨Z2706,Z4136,Z2706,Z2706⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1303842 ok1303842)
