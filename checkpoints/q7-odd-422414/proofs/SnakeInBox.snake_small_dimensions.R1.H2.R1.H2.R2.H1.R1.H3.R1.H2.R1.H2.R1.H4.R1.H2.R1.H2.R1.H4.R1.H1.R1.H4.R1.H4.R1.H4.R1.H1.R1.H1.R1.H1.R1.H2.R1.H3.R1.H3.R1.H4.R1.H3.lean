import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s2575554 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15638012103) (lf 139104597410012) (lf 9518817198302440800262)) (node (lf 5838921751) (lf 16443482325) (lf 3539297) (lf 5838921751)) (node (lf 3825606697) (lf 14832803997) (lf 10469531676) (lf 3825606697)) (node (lf 136902151184537) (lf 68727060930605) (lf 16912449603) (lf 136902151184537))) (node (node (lf 13355901063) (lf 15906480331) (lf 3490079) (lf 13355901063)) (node (lf 1269787) (lf 53332287348809) (lf 3482023) (lf 1269787)) (node (lf 1071952929991475342) (lf 1013431976714764496) (lf 13087653934) (lf 1071952929991475342)) (node (lf 12953559227) (lf 1085498367919587536) (lf 138554572243056) (lf 12953559227))) (node (node (lf 1171471) (lf 7583965201) (lf 3522871) (lf 1171471)) (node (lf 990895282651873420) (lf 136904298930389) (lf 83572547584016) (lf 990895282651873420)) (node (lf 133602945163411) (lf 1612345298024710182) (lf 131953610063926) (lf 133602945163411)) (node (lf 12953551024) (lf 2007157) (lf 12953551024) (lf 12953551024))) (node (node (lf 10403111059) (lf 16309199059) (lf 3490127) (lf 10403111059)) (node (lf 4362313753) (lf 14161633435) (lf 100065759117336) (lf 4362313753)) (node (lf 101167352135846) (lf 16040960227) (lf 123158187999296) (lf 101167352135846)) (node (lf 1745097) (lf 1693419987324829752) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1204363) (lf 14027399305) (lf 1958111) (lf 1204363)) (node (lf 118207768879239) (lf 1540279456911474710) (lf 3359079) (lf 118207768879239)) (node (lf 10994520700901422022666) (lf 139103322218709) (lf 126454307012636) (lf 10994520700901422022666)) (node (lf 3959840811) (lf 16980484301) (lf 126458199326806) (lf 3959840811))) (node (node (lf 109960827576454) (lf 14027432077) (lf 3326245) (lf 109960827576454)) (node (lf 102814874558603) (lf 66526963769429) (lf 3342709) (lf 102814874558603)) (node (lf 62125695688721) (lf 123709823844560) (lf 126455514972206) (lf 62125695688721)) (node (lf 16980091067) (lf 1990771) (lf 16980091067) (lf 16980091067))) (node (node (lf 3288473615) (lf 132505178579089) (lf 3547567) (lf 3288473615)) (node (lf 157231907782670) (lf 123709622395033) (lf 102264245534736) (lf 157231907782670)) (node (lf 1466517) (lf 1071983720075411622) (lf 12482797626) (lf 1466517)) (node (lf 614467) (lf 136905641320661) (lf 614467) (lf 614467))) (node (node (lf 14161240211) (lf 8929188018558074372242) (lf 3359063) (lf 14161240211)) (node (lf 6510092313) (lf 120960373571738) (lf 13087473688) (lf 6510092313)) (node (lf 1515577) (lf 15906660523) (lf 133053792796736) (lf 1515577)) (node (lf 5839069255) (lf 136905573990584) (lf 5839069255) (lf 5839069255)))) (node (node (node (lf 1543626759) (lf 1486229663507824650) (lf 3350935) (lf 1543626759)) (node (lf 963870385950048390) (lf 119311441748167) (lf 3539303) (lf 963870385950048390)) (node (lf 102266259726474) (lf 139103322218653) (lf 11677319203) (lf 102266259726474)) (node (lf 103916399583387) (lf 1958119) (lf 138552827412566) (lf 103916399583387))) (node (node (lf 10403045515) (lf 183623811153934) (lf 3440943) (lf 10403045515)) (node (lf 12550627467) (lf 136903762043093) (lf 3449251) (lf 12550627467)) (node (lf 1466419) (lf 133056343859394) (lf 138550143057966) (lf 1466419)) (node (lf 139101174472861) (lf 13651113095330339110962) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 114910844559501) (lf 132506252353681) (lf 3293509) (lf 114910844559501)) (node (lf 794653) (lf 9150562459341049888920) (lf 117657408552976) (lf 794653)) (node (lf 2007225) (lf 66527500754985) (lf 126456320278586) (lf 2007225)) (node (lf 1663171) (lf 16443662549) (lf 1663171) (lf 1663171))) (node (node (lf 117108257235091) (lf 6241853525) (lf 3539287) (lf 117108257235091)) (node (lf 1315106069726691362) (lf 68725987057741) (lf 131951596797976) (lf 1315106069726691362)) (node (lf 12953526455) (lf 15235375275) (lf 14362894422) (lf 12953526455)) (node (lf 118210990497927) (lf 942139) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 10134610055) (lf 6241755211) (lf 3547567) (lf 10134610055)) (node (lf 972861642219094152) (lf 999917878962077846) (lf 3375473) (lf 972861642219094152)) (node (lf 1360113478899417102) (lf 1827031) (lf 100067235512366) (lf 1360113478899417102)) (node (lf 103366643761306) (lf 1657386792527921232) (lf 136354475212896) (lf 103366643761306))) (node (node (lf 13624369291) (lf 6510223437) (lf 3359031) (lf 13624369291)) (node (lf 121506572181645) (lf 123709622509721) (lf 3187075) (lf 121506572181645)) (node (lf 12550824083) (lf 1892455) (lf 13087719478) (lf 12550824083)) (node (lf 106115557171377) (lf 134156727894194) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 936845489248256136) (lf 12470512450370236071954) (lf 3342667) (lf 936845489248256136)) (node (lf 532497) (lf 14832787659) (lf 133050571571216) (lf 532497)) (node (lf 1396146674501828646) (lf 136905372803273) (lf 138550948364346) (lf 1396146674501828646)) (node (lf 11953940565911115726914) (lf 66528306077753) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 47830433718291) (lf 14295916693) (lf 3440993) (lf 47830433718291)) (node (lf 127005338427527) (lf 15101305037) (lf 95667980976156) (lf 127005338427527)) (node (lf 136901614297241) (lf 129757540335786) (lf 16107044931) (lf 136901614297241)) (node (lf 1035937878814244998) (lf 68727329366109) (lf 1035937878814244998) (lf 1035937878814244998))))) (node (node (node (node (lf 1138823) (lf 13490512009) (lf 139104597409980) (lf 1138823)) (node (lf 100615582834835) (lf 16443416725) (lf 3162467) (lf 100615582834835)) (node (lf 1400875) (lf 16980353229) (lf 13087506460) (lf 1400875)) (node (lf 1531963) (lf 13429788191944442740780) (lf 16913031292) (lf 1531963))) (node (node (lf 13356032135) (lf 13758980237) (lf 3522847) (lf 13356032135)) (node (lf 3959660571) (lf 66526963769431) (lf 3506545) (lf 3959660571)) (node (lf 1450033) (lf 123709958095064) (lf 117659421818926) (lf 1450033)) (node (lf 106115557187741) (lf 1085498367919587504) (lf 138554706460786) (lf 106115557187741))) (node (node (lf 139279) (lf 62128917192777) (lf 3350935) (lf 139279)) (node (lf 8117414155484147122316) (lf 123709622493337) (lf 85771570872336) (lf 8117414155484147122316)) (node (lf 133603213598867) (lf 1071984270166999238) (lf 136351656640566) (lf 133603213598867)) (node (lf 12953518256) (lf 68727597867093) (lf 12953518256) (lf 12953518256))) (node (node (lf 12013723795) (lf 16309215443) (lf 3539279) (lf 12013723795)) (node (lf 6509797401) (lf 122060556353738) (lf 102264782405656) (lf 6509797401)) (node (lf 101167352135830) (lf 16040960203) (lf 12885729344) (lf 101167352135830)) (node (lf 1745101) (lf 136904835801273) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1597579) (lf 15638143177) (lf 1949918) (lf 1597579)) (node (lf 118209782145171) (lf 1540279456911376406) (lf 3424615) (lf 118209782145171)) (node (lf 12550791339) (lf 123709890928797) (lf 131951865233436) (lf 12550791339)) (node (lf 3959840795) (lf 138554573168844) (lf 131955757547606) (lf 3959840795))) (node (node (lf 5033287691) (lf 15906611405) (lf 3326251) (lf 5033287691)) (node (lf 10537361547) (lf 66526963769417) (lf 3252619) (lf 10537361547)) (node (lf 62126769446929) (lf 1859683) (lf 131953073193006) (lf 62126769446929)) (node (lf 139100906021021) (lf 7852679267) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 97316511015053) (lf 132506252353737) (lf 3178821) (lf 97316511015053)) (node (lf 237593) (lf 136904298930329) (lf 105562780467216) (lf 237593)) (node (lf 2007219) (lf 1908841) (lf 13087752250) (lf 2007219)) (node (lf 680003) (lf 16712114419) (lf 680003) (lf 680003))) (node (node (lf 14161436819) (lf 1744981) (lf 3424599) (lf 14161436819)) (node (lf 352291) (lf 122059885199514) (lf 117657945423896) (lf 352291)) (node (lf 66524816023607) (lf 15906463915) (lf 136352327729216) (lf 66524816023607)) (node (lf 6912811079) (lf 136904768684216) (lf 6912811079) (lf 6912811079)))) (node (node (node (lf 4764917767) (lf 1679563) (lf 3449251) (lf 4764917767)) (node (lf 3825410071) (lf 122609976631495) (lf 3244397) (lf 3825410071)) (node (lf 7315267629) (lf 9298167940976408625308) (lf 12885426211) (lf 7315267629)) (node (lf 102816351084699) (lf 1958063) (lf 126458870415456) (lf 102816351084699))) (node (node (lf 11476787339) (lf 183623811121166) (lf 3457327) (lf 11476787339)) (node (lf 837755303000948874) (lf 119311441764505) (lf 3473785) (lf 837755303000948874)) (node (lf 32439284424723) (lf 827491) (lf 102266795671606) (lf 32439284424723)) (node (lf 16980091037) (lf 134706483716307) (lf 16980091037) (lf 16980091037))) (node (node (lf 792713258540826760) (lf 1080978823225868432) (lf 3162443) (lf 792713258540826760)) (node (lf 204817) (lf 14967087315) (lf 123154966773776) (lf 204817)) (node (lf 1548437) (lf 136905372803303) (lf 131953878499386) (lf 1548437)) (node (lf 1728707) (lf 139104933028053) (lf 1728707) (lf 1728707))) (node (node (lf 10537345173) (lf 14564368595) (lf 3244381) (lf 10537345173)) (node (lf 1368103) (lf 68725987057693) (lf 133051108442136) (lf 1368103)) (node (lf 12416639129) (lf 130857723248842) (lf 15033172035) (lf 12416639129)) (node (lf 127007083520135) (lf 2072701) (lf 127007083520135) (lf 127007083520135)))) (node (node (node (lf 11208351879) (lf 6241787981) (lf 3359007) (lf 11208351879)) (node (lf 972878684850667668) (lf 999917328870719638) (lf 3408241) (lf 972878684850667668)) (node (lf 1360113478899384334) (lf 1843297) (lf 102266258800686) (lf 1360113478899384334)) (node (lf 846779546229620890) (lf 1657386792527921200) (lf 138553498501216) (lf 846779546229620890))) (node (node (lf 13624500363) (lf 7583965261) (lf 3424567) (lf 13624500363)) (node (lf 846763051944411276) (lf 136903762043081) (lf 3391869) (lf 846763051944411276)) (node (lf 16308986035) (lf 1612345848116297798) (lf 117659958689846) (lf 16308986035)) (node (lf 106115490054320) (lf 134156727763122) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 5570224147) (lf 14430150867) (lf 3359055) (lf 5570224147)) (node (lf 794641) (lf 14832787611) (lf 138548129792016) (lf 794641)) (node (lf 1396146674501828630) (lf 131957033582792) (lf 12885450816) (lf 1396146674501828630)) (node (lf 1646787) (lf 1693419988130267224) (lf 1646787) (lf 1646787))) (node (node (lf 3691192343) (lf 14832836821) (lf 3473761) (lf 3691192343)) (node (lf 127005875298439) (lf 16980386013) (lf 100066027552796) (lf 127005875298439)) (node (lf 12953526425) (lf 130857051963562) (lf 16107724912) (lf 12953526425)) (node (lf 1646665) (lf 14020088509751603462204) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 1204359) (lf 14564335817) (lf 139104597278908) (lf 1204359)) (node (lf 118207768879251) (lf 1761367) (lf 3309923) (lf 118207768879251)) (node (lf 32438747504683) (lf 14832738461) (lf 117658213859356) (lf 32438747504683)) (node (lf 4094124083) (lf 16980517101) (lf 123159664394326) (lf 4094124083))) (node (node (lf 84122371432583) (lf 14832771277) (lf 3178789) (lf 84122371432583)) (node (lf 102814874558611) (lf 53332287348761) (lf 3539313) (lf 102814874558611)) (node (lf 35737416622097) (lf 123709958095056) (lf 123156980039726) (lf 35737416622097)) (node (lf 139101174472891) (lf 1085498367919390896) (lf 138555109113976) (lf 139101174472891))) (node (node (lf 3154255887) (lf 132506252353741) (lf 3375425) (lf 3154255887)) (node (lf 990895282651824268) (lf 136903762026649) (lf 95667175669776) (lf 990895282651824268)) (node (lf 1515699) (lf 1071984270166999206) (lf 138550679928886) (lf 1515699)) (node (lf 1597507) (lf 13724936101522781798484) (lf 1597507) (lf 1597507))) (node (node (lf 14161207443) (lf 14430134419) (lf 3277139) (lf 14161207443)) (node (lf 4362313745) (lf 122060556353690) (lf 105563317338136) (lf 4362313745)) (node (lf 101167352037526) (lf 16040960171) (lf 126456722931776) (lf 101167352037526)) (node (lf 116561924391106) (lf 136905574121688) (lf 116561924391106) (lf 116561924391106)))) (node (node (node (lf 1597587) (lf 14564270217) (lf 3162371) (lf 1597587)) (node (lf 118209782145159) (lf 1540278906820018198) (lf 3457383) (lf 118209782145159)) (node (lf 11745452171) (lf 139103322218701) (lf 133051376877596) (lf 11745452171)) (node (lf 3959775259) (lf 1974511) (lf 133055269191766) (lf 3959775259))) (node (node (lf 5033517067) (lf 15906480269) (lf 3359023) (lf 5033517067)) (node (lf 12550643867) (lf 66526963769369) (lf 3375481) (lf 12550643867)) (node (lf 106114751783057) (lf 13060808269526108487714) (lf 133052584837166) (lf 106114751783057)) (node (lf 12953559197) (lf 7852679219) (lf 12953559197) (lf 12953559197))) (node (node (lf 114908697059469) (lf 123709085524113) (lf 3227973) (lf 114908697059469)) (node (lf 237585) (lf 136903761928345) (lf 9664225296) (lf 237585)) (node (lf 1548473) (lf 66528037642343) (lf 117660227125306) (lf 1548473)) (node (lf 811075) (lf 139104664576213) (lf 811075) (lf 811075))) (node (node (lf 7748434236364146507923) (lf 6241820755) (lf 3473751) (lf 7748434236364146507923)) (node (lf 811043) (lf 1810525) (lf 123155503644696) (lf 811043)) (node (lf 66524279136297) (lf 16040878283) (lf 138551351017536) (lf 66524279136297)) (node (lf 6912925767) (lf 1024115) (lf 6912925767) (lf 6912925767)))) (node (node (node (lf 11208302727) (lf 1663115) (lf 3482023) (lf 11208302727)) (node (lf 119309428007061) (lf 999917878962176198) (lf 3342701) (lf 119309428007061)) (node (lf 1433647) (lf 1843423) (lf 14362001443) (lf 1433647)) (node (lf 103366643826858) (lf 16040911023) (lf 131956428636256) (lf 103366643826858))) (node (node (lf 13624270987) (lf 183623408467982) (lf 3506479) (lf 13624270987)) (node (lf 1286173) (lf 123709622509769) (lf 3506553) (lf 1286173)) (node (lf 12550856883) (lf 893029) (lf 105565330604086) (lf 12550856883)) (node (lf 4362543153) (lf 134706483585203) (lf 4362543153) (lf 4362543153))) (node (node (lf 936828446616682632) (lf 1728595) (lf 3244363) (lf 936828446616682632)) (node (lf 532505) (lf 14967087307) (lf 126453501706256) (lf 532505)) (node (lf 2007229) (lf 132506789404873) (lf 133053390143546) (lf 2007229)) (node (lf 1859779) (lf 16980582645) (lf 1859779) (lf 1859779))) (node (node (lf 117108525703317) (lf 14832804051) (lf 3318163) (lf 117108525703317)) (node (lf 56628540153895) (lf 12839492372788570325020) (lf 136349643374616) (lf 56628540153895)) (node (lf 16711622839) (lf 130857723248810) (lf 15033983072) (lf 16711622839)) (node (lf 127008023044231) (lf 8389566557) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 13355835527) (lf 14027432139) (lf 3440927) (lf 13355835527)) (node (lf 972878684850667656) (lf 1777753) (lf 3441009) (lf 972878684850667656)) (node (lf 1360112928808026126) (lf 1585320401323098192) (lf 105564793733166) (lf 1360112928808026126)) (node (lf 102816283967642) (lf 1657386792527724592) (lf 16912449637) (lf 102816283967642))) (node (node (lf 86321394720907) (lf 7584096337) (lf 3473719) (lf 86321394720907)) (node (lf 990878240020267148) (lf 119311441666201) (lf 3416479) (lf 990878240020267148)) (node (lf 102816619585683) (lf 1612345848116297766) (lf 123157516910646) (lf 102816619585683)) (node (lf 106115490054320) (lf 1099011914909499570) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 5570453523) (lf 133605092925651) (lf 3440975) (lf 5570453523)) (node (lf 794689) (lf 14967005387) (lf 85772107743256) (lf 794689)) (node (lf 1396146674501730326) (lf 136355080093896) (lf 13087801408) (lf 1396146674501730326)) (node (lf 1679555) (lf 1693419988130267192) (lf 1679555) (lf 1679555))) (node (node (lf 5838675991) (lf 16443449557) (lf 3490145) (lf 5838675991)) (node (lf 100067236438150) (lf 15101304989) (lf 102265050841116) (lf 100067236438150)) (node (lf 16711688377) (lf 1941613) (lf 16241942642) (lf 16711688377)) (node (lf 14027399367) (lf 139104664527069) (lf 14027399367) (lf 14027399367))))) (node (node (node (node (lf 1597575) (lf 15638077641) (lf 139104060407996) (lf 1597575)) (node (lf 100615582834823) (lf 1540279456911474758) (lf 3342691) (lf 100615582834823)) (node (lf 32438747488267) (lf 16980353181) (lf 123155772080156) (lf 32438747488267)) (node (lf 4094124075) (lf 16175177933) (lf 14362124374) (lf 4094124075))) (node (node (lf 110511187435657) (lf 15906513101) (lf 3309861) (lf 110511187435657)) (node (lf 10537361555) (lf 66526426882073) (lf 3391859) (lf 10537361555)) (node (lf 62126769446959) (lf 123709958062288) (lf 11677769774) (lf 62126769446959)) (node (lf 12685107357) (lf 1085498367650955440) (lf 12685107357) (lf 12685107357))) (node (node (lf 385039) (lf 123709085556881) (lf 3440961) (lf 385039)) (node (lf 221199) (lf 136904298930377) (lf 100065222246416) (lf 221199)) (node (lf 1548467) (lf 1071984270166769830) (lf 105565599039546) (lf 1548467)) (node (lf 581699) (lf 139104933028083) (lf 581699) (lf 581699))) (node (node (lf 12013756563) (lf 16309182611) (lf 3342675) (lf 12013756563)) (node (lf 6510092317) (lf 122060556288154) (lf 10201096216) (lf 6510092317)) (node (lf 100617260679318) (lf 15906660555) (lf 131954281152576) (lf 100617260679318)) (node (lf 1630279) (lf 136905574121656) (lf 1630279) (lf 1630279)))) (node (node (node (lf 106662426919046) (lf 1663051) (lf 3326211) (lf 106662426919046)) (node (lf 819738705199775878) (lf 122610110882003) (lf 3506535) (lf 819738705199775878)) (node (lf 12550758539) (lf 123709890863261) (lf 138548935098396) (lf 12550758539)) (node (lf 103916399648923) (lf 16175194343) (lf 136353804124246) (lf 103916399648923))) (node (node (lf 11476770955) (lf 183623811153990) (lf 3408175) (lf 11476770955)) (node (lf 12550627475) (lf 123709622509781) (lf 3424633) (lf 12550627475)) (node (lf 132504104607889) (lf 16309346531) (lf 136351119769646) (lf 132504104607889)) (node (lf 16980123837) (lf 63228563054643) (lf 16980123837) (lf 16980123837))) (node (node (lf 97316510998665) (lf 132505178546321) (lf 3260741) (lf 97316510998665)) (node (lf 532509) (lf 8265118743802991411352) (lf 13087408144) (lf 532509)) (node (lf 1515669) (lf 62129454243913) (lf 123157785346106) (lf 1515669)) (node (lf 1630403) (lf 16980549875) (lf 1630403) (lf 1630403))) (node (node (lf 86321931657363) (lf 7852433491) (lf 3490135) (lf 86321931657363)) (node (lf 827437) (lf 68725987057749) (lf 126454038577176) (lf 827437)) (node (lf 66524279136281) (lf 16040681643) (lf 14362001475) (lf 66524279136281)) (node (lf 127008023060679) (lf 1024059) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 13355786375) (lf 1679437) (lf 3514795) (lf 13355786375)) (node (lf 828746454143238280) (lf 999917878962176150) (lf 3285391) (lf 828746454143238280)) (node (lf 1360113478899417126) (lf 15101321431) (lf 16912449571) (lf 1360113478899417126)) (node (lf 103366643826842) (lf 1974385) (lf 133055940280416) (lf 103366643826842))) (node (node (lf 11476885643) (lf 1712209) (lf 3522863) (lf 11476885643)) (node (lf 121506572230797) (lf 136904298930391) (lf 3539321) (lf 121506572230797)) (node (lf 16308953267) (lf 958565) (lf 12214362166) (lf 16308953267)) (node (lf 1441187618913452080) (lf 134156727894226) (lf 1441187618913452080) (lf 1441187618913452080))) (node (node (lf 936845489248256140) (lf 47834460741651) (lf 3293515) (lf 936845489248256140)) (node (lf 794649) (lf 14967087259) (lf 131951059927056) (lf 794649)) (node (lf 30239992635415) (lf 136904835915977) (lf 136351925076026) (lf 30239992635415)) (node (lf 696397) (lf 16980549845) (lf 696397) (lf 696397))) (node (node (lf 1237015) (lf 16443416787) (lf 3375457) (lf 1237015)) (node (lf 56628540203047) (lf 15101305045) (lf 138548666662936) (lf 56628540203047)) (node (lf 106115288719513) (lf 130857723052202) (lf 15435874371) (lf 106115288719513)) (node (lf 963880284776317062) (lf 8389501021) (lf 963880284776317062) (lf 963880284776317062)))) (node (node (node (lf 11208417415) (lf 14832738507) (lf 3473695) (lf 11208417415)) (node (lf 972878684850651272) (lf 53332287348821) (lf 3457393) (lf 972878684850651272)) (node (lf 97318524510375) (lf 123709890961617) (lf 11677491246) (lf 97318524510375)) (node (lf 1548349) (lf 1657386792259289136) (lf 138553901154406) (lf 1548349))) (node (node (lf 112710479126669) (lf 6510223377) (lf 3506487) (lf 112710479126669)) (node (lf 990895282651873428) (lf 136903762043033) (lf 3383707) (lf 990895282651873428)) (node (lf 133603213631667) (lf 1612345848116068390) (lf 126456051843126) (lf 133603213631667)) (node (lf 12953551032) (lf 133605831098546) (lf 12953551032) (lf 12953551032))) (node (node (lf 14161191059) (lf 118211795902611) (lf 3457359) (lf 14161191059)) (node (lf 1946361873) (lf 14967005339) (lf 95667712540696) (lf 1946361873)) (node (lf 1396146124410372118) (lf 136355549880520) (lf 117660629778496) (lf 1396146124410372118)) (node (lf 1679561) (lf 1693419988130136120) (lf 1679561) (lf 1679561))) (node (node (lf 47832447000599) (lf 14564368533) (lf 3514795) (lf 47832447000599)) (node (lf 126455515504774) (lf 16980353237) (lf 105563585773596) (lf 126455515504774)) (node (lf 16711622809) (lf 68727060930637) (lf 16643981379) (lf 16711622809)) (node (lf 14564270279) (lf 139104127525053) (lf 14564270279) (lf 14564270279))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0a2d3c2630529 0x4ac28e4335866a 0x49c265412b8252 0x8ba095c12b098a) (w 0x8140f245a9847a 0x16b625f84888b57 0x10c220dc4bf0835 0x12fc22245af8962)) (q (w 0x16ce25884ae8b63 0x12c424e4447888e 0xcbc1a1449d895e 0x16de15e81e48b6b) (w 0xf6a2dcc4bf0859 0x12fc25645bb869a 0x104c25783de8b7b 0x16fe2d684ac895f))) (q (q (w 0x17061a685bb0676 0x10b22e1c4150919 0x8742d5442d8b62 0x171625f84988b63) (w 0x124a211c4190845 0x7641c1844d0956 0x48608581208707 0xdca249c0f7022d)) (q (w 0x16e424c45c78766 0x10cc250841e8b93 0x173604482988b97 0x173e06e80d909a5) (w 0x5620a1c143001d 0x171424445d182d6 0x17561c283a08ba7 0x16c22ebc1b10181)))) (q (q (q (w 0xb94191832504e6 0xeea2ecc31505ce 0xe141b945db878e 0x177e23f847c8bbb) (w 0xc9a2f0c4a108bd 0x11fc23045e38496 0x10ea2f2c43508c3 0x2ac00744138826)) (q (w 0x6c406245e7814e 0x160c00745e98622 0x17b62ae800e8bd7 0x3a2f7c575001d) (w 0xc240f245f18a96 0xacc2db430d861a 0x10ce20a84328b6f 0x17ce005800d0165))) (q (q (w 0x17d60e881d305c5 0x10fa21cc4bf0871 0x16c41714417882e 0x10fe18a82fb064a) (w 0x11a22fbc4b108d5 0x17ee25685f9897e 0x105e210841702bd 0x10da210c539001d)) (q (w 0x17dc22e44198832 0x17f611984378516 0x157c29d816b0b1d 0x180618181e48bff) (w 0x12ea301c5f908ed 0x112c0ec44bb897a 0x3c420884288c0b 0x10a61e383e88823))))) (q (q (q (q (w 0xfa2303c3170815 0xdc0ca46098796 0x74c14d460b832e 0xcbc1ba460d839e) (w 0x184625f845a8c1f 0x11b2309c3c707c9 0x16bc21d46158b86 0x16be258845c8877)) (q (w 0x157a30bc521001d 0x97c14b45fd8bfa 0x81c1ae46198566 0x142230dc3a50746) (w 0x58a30ec5510146 0x127a09ec083027a 0xa8c297449f882a 0x5340cb461f8a46))) (q (q (w 0x10ec08e4621828a 0x109425c840c8c47 0xf72206c0f10002 0xab41ef44258696) (w 0x129e25e84a68c4b 0xd0225ec16f0c49 0x105421e462581ee 0xdc01c837a882b)) (q (w 0x17262e4811a8c4f 0x116a314c38506e9 0xf0420045c58b8a 0x18b61c284008c57) (w 0xb8c300c2ff0c01 0x2bc13282ea8c5f 0x18ce05782e48c63 0x18d620381550801)))) (q (q (q (w 0x56220ac4150919 0x74c175463781ee 0xd2c19d463983a2 0x114e25c84528c77) (w 0x135a31ec1a50809 0x454093852b024a 0x19062fc84988c7f 0x122a321c26305d5)) (q (w 0xbe40f246458962 0x192613d81e48c8f 0xe822dec5bd08b5 0x9f40f2435d86ba) (w 0xabc15a81e48c97 0x193e21d81168c9b 0xfaa328c2c703c9 0x191a329c3e502a2))) (q (q (w 0x10540ae465585ee 0xd6c1f24415867e 0x196607f81668caf 0x196e0e1814d0381) (w 0x103232ec147037d 0x9d4191440d8266 0x92c0f2465f852e 0x59e09f81668497)) (q (w 0x198619382250645 0x672331c34b07cd 0x8141914665827e 0x9f42004667864a) (w 0x19ae0ff81f68cd3 0xb9a336c47f0945 0x1732337c3030426 0xbec20245cd8b6e)))))) (q (q (q (q (q (w 0x183e1c8860e8ce3 0x87e175821f05c9 0x63e033818f0165 0xc92339c13f077d) (w 0xcbc1db4675848e 0x19e60a683e88cef 0x19ee16482c303c9 0x92a328c2c10ca1)) (q (w 0x5540ca424b848a 0x33426e467d8296 0xe241b9467f8982 0x19b6336847c8d03) (w 0xe62341c13f0771 0x14b2121c34f0486 0xeda1a7c3ed04c6 0x5141f4468587a2))) (q (q (w 0x1a2606884f88d0f 0xba4292868b8602 0x8f41cc468d862a 0x3442f384f88d1f) (w 0xc5429245e78a42 0x179e34685e70d23 0x14c2346c10f0cc9 0xba417f869387de)) (q (w 0x35c26f46958a36 0x30e06184f88d2f 0x6722f3c2150bcd 0x1a540a183bf06d2) (w 0xfbc28d46958a42 0xf3429880af0d33 0x3c34a80670776 0x1a62033c5210bce)))) (q (q (q (w 0xf3429883bf0286 0x19c2908367076e 0x68c0df40678bce 0x26e04d84de8bcf) (w 0x1a2234ac1370775 0x6c40df469b815a 0x14c434fc17b0d3b 0x3741f784df0a3a)) (q (w 0x1a6c28d80b301ae 0x14001868b05d2 0x1a12033c0670d22 0xd12033c06706ce) (w 0xcac1bd40b38046 0xcec2df83e08d0b 0x16fe294852b069a 0xedc1b0c3610815))) (q (q (w 0xe642e9833a8d17 0x11ba2e9c34d047a 0x5ec0e1446f88fe 0x1a8e0fc82948d43) (w 0xe621b1c3630815 0x14ac1a685bb093a 0x112422046a58a52 0xa5401082968883)) (q (w 0xb8c140868a8893 0x8f4352468b80ce 0xd8c34546a58a56 0x1284236406780ce) (w 0x19b418e468b8516 0x1a9e11e866d8732 0x1312351c4490d45 0x104024812300ae))))) (q (q (q (q (w 0x58c00f80fe8093 0x1a2c246405782c2 0x1a2e05684f881ff 0x1aa61f780d10a36) (w 0xf2c1dd46ab8a4a 0xba418a86aa8d5b 0x14c4115822105c6 0x148403381e50712)) (q (w 0xedc0a583be80cf 0x195a357c32f0d57 0x190414346b184ee 0x190611e81ed0732) (w 0x1902049c0930135 0x26e297861f069a 0x8ca320c1ed050d 0x126422e839d0092))) (q (q (w 0x11a423584bf0962 0x195a024c23d050e 0x12c614e846b8796 0x9541be81ed0092) (w 0xe1c295852900ce 0x9840f28227045a 0x19c13185230a42 0xe1c295809b0a4a)) (q (w 0x98c130852303ca 0x9541be85210a4a 0xc92359c52900ce 0x1ac235ac22b044e) (w 0x14c2358c1e50ca2 0x12e422546b7869e 0x1aca225c1d90906 0x9840f244838d6a)))) (q (q (q (w 0x19c29084830973 0x1ace1c6840a8907 0x9740f283890d6d 0x187a12ec0670a42) (w 0x7b4024829d08d6 0x9541be8227045a 0x148c295852900ce 0x195c04d446b84ba)) (q (w 0x11ac0f2827304ee 0xdf4290825d0a46 0x14ac294806704aa 0x9761a6833a8137) (w 0x26e241809b0d21 0x131426f812f0d41 0x37406d80d70a3a 0x120e1c384b888d7))) (q (q (w 0x26e03385210136 0x1a461e581370771 0x9d433cc6790809 0xe241e381e504e6) (w 0x1ad611e831c84eb 0x26c35bc3910815 0x113622681d88d73 0xee40a481470185)) (q (w 0xd2c33683cb05e6 0xdf402481e70686 0x26c1c8832f04aa 0x148403382750a62) (w 0x5fc26f4049847a 0x12414e82a50c12 0x7942928227045a 0x98416983150a46))))))) (q (q (q (q (q (q (w 0x148435c82df04c6 0x7da024c52b00ce 0x30e1a183450046 0xe620fbc35f0685) (w 0x1264061823d0696 0x187c1438469097e 0x148435c82930a46 0x14ac033825506fa)) (q (w 0xe4402481f703ce 0x2ca116c09b065e 0xb9c01b800f06be 0x794110822b06f6) (w 0x14941308267062a 0x148402481f7045a 0x26c1c8832f00ce 0x26e1a983e48093))) (q (q (w 0x19c29084830091 0x19e1e384008093 0x148400780850d2d 0x8b607184de8167) (w 0x13e429086a3057e 0x79410982e3060a 0xadc35142758a42 0xc6429082750a4a)) (q (w 0x794354821e84eb 0xbe417142938a42 0xa4c29284838426 0x19a149c52103ca) (w 0x1ae629886a98c02 0xa4e02485210526 0xc7234ac3cb0d29 0x12c4301c28b0c06)))) (q (q (q (w 0xbcc34582e88963 0xfbc28d84b105da 0x7b4295823d0102 0x4fc35642f38a52) (w 0x149417985190d32 0x14840f283150426 0x1ae414982750a46 0x76213ac5210092)) (q (w 0xcec23a81eb08a2 0xedc078832b084e 0xe7c1e083c30202 0x123c25185bb07c2) (w 0xe0423e847f096a 0x8f41a6866d063a 0xbb410982e281e3 0x1494351829d01e2))) (q (q (w 0x14a429385110a3e 0x14ac29081e5042e 0x79424182750a5e 0x187c07841eb8a42) (w 0xb8c17682f90a4a 0x144428f81eb0426 0x79410b85290a4e 0x9d4297852b0a42)) (q (w 0xc74176840083d7 0x12241e084bf08ee 0x14a41a6833b0b82 0x18aa149c52b047a) (w 0x12b418e85bb05da 0x84c31742f388ee 0x14840f281eb0a62 0xaa4089838283d7))))) (q (q (q (q (w 0xbcc1cc839f0556 0xd34293851f0932 0xfe418e42a98a62 0x122425f84770552) (w 0x8f419d85d30b82 0xdcc30f832b03da 0x148c18a82130a4a 0xd340f584090632)) (q (w 0x12429582750a5e 0x14840f282170a52 0x137a13ac6b303d7 0xa741568297010a) (w 0xaae0a384028553 0x1a62179c3c70776 0x14c41e583bb0276 0x36c26242f385e6))) (q (q (w 0xc541ae85250492 0x7ac1c682f304ea 0x7ae024852103ca 0x36c28e812f0989) (w 0x9ec171427581ba 0xbce1c6836d0cae 0x102a1c1c2ff00cd 0x7ac1e483b705e6)) (q (w 0xf0e162869685e7 0x4fc28c808102b5 0x10f409883ef0a36 0x5a419d848d0942) (w 0xf0c1f283e90696 0x14c4291852503da 0xbcc1c18319062a 0xf241db83bb0656)))) (q (q (q (w 0xbce0f585290092 0xe0e2d485bd0b75 0xa2c0b480770125 0x1284256846d07be) (w 0x8bc22d845f097e 0x14ac1c6835d046e 0x148c30f81ed0706 0x1484171820f0d46)) (q (w 0x14a4179852f0092 0xa04141827d0782 0xc8c292409383d6 0x7ac140827d0126) (w 0xa061bf866c8127 0x9ec1db836d05c5 0xa0e04981eb0816 0xbdc292861f0d69))) (q (q (w 0x12fc23b82e305da 0xd340f6833b0912 0xdb4351852b0a46 0x7ac2948521071a) (w 0xedc19582f30a5e 0x24e20582830126 0xa0e294825d0a55 0xd34078823d0501)) (q (w 0x174c1fc85c081e3 0x122a078c1ed01e2 0x14ac14185a90b5e 0xf3418484008503) (w 0x3c414985308613 0x149c288851f0a56 0x14a40f683b70656 0x3c413a861a81e3)))))) (q (q (q (q (q (w 0x14bc18a85250c3e 0xbcc04985230812 0xc640f583d10092 0x9ec19340938126) (w 0x68c0cb40f1864a 0xa4e186840083d7 0x102a179c1ed0b51 0xe0e1c8835d862a)) (q (w 0x24a1e1c063001d 0x191c13080938d5e 0xa7419143c98a42 0x1234250846d050e) (w 0x98c29181ed0506 0x102429482550792 0xf261c680930656 0x146c05680cb09f1))) (q (q (w 0xbe417383d187de 0x195c35882cb09be 0xa4c29883c90a5e 0x12429083b306da) (w 0xdb61c684090126 0x64c14986930a35 0x5820c9c521076a 0x137a1dac163003e)) (q (w 0xf1c165853107a2 0x12fc25685bb0a5e 0x198414e828708d2 0xb9c0c983b90782) (w 0x7b410982f906f2 0x98c130852303ca 0x24c12a80490a42 0xe3429584090a52)))) (q (q (q (w 0x754198419386da 0x9a60e982688663 0x16c20fcc1cf03f1 0xc64321436d83a2) (w 0xf460e7866a8793 0x84219bc3370789 0x3ac08442118392 0x4260e5825881d7)) (q (w 0x1862076c0ed0659 0x103c0004259810a 0x76622781d88003 0x762196c4ab0899) (w 0x11d422b41d9892e 0x103e221842a878b 0x3b2000c4430001 0x3a076c333039a))) (q (q (w 0x714007433383aa 0x10ae281800e884f 0xcea221c4cf001d 0x12e4049444d8c2a) (w 0x64c1ae444f8a42 0x114610983728327 0x64e18a86b70325 0x19600280650cb1)) (q (w 0x115e1dc8277077d 0x19d222dc0fb02c9 0x694203445f861e 0x148417b81e488d3) (w 0xe642e2822e88eb 0x30402881c088fb 0xdf41b940c18346 0x9de13b840488ff))))) (q (q (q (q (w 0xa5c22480610c2d 0x122617182e50072 0x11d4245c3150645 0xd761c6835c88eb) (w 0x146a246c3ed0a59 0x14c433881a507e2 0x137c06a851d07da 0x79423a82c304fa)) (q (w 0x11d60c9852d0a42 0xf640e18123073d 0x126425683e102d2 0x6fa24bc4ad07b6) (w 0x534202419f833e 0x19603580648943 0xe82255c01d0535 0x5dc0df44b18696))) (q (q (w 0x35c28e84df0362 0x9ec33444b581ba 0x12fe0a581968973 0x12d606884b509f1) (w 0x16be10081fd0741 0xdca2d8c3910b69 0x16f61c885b5865e 0xee219bc33707b5)) (q (w 0x86411745c1879e 0x44000421b8436 0x1716119822f0056 0xa1c145805b0211) (w 0x4242e284668ba7 0x16e143828b00b6 0x119e02483550b61 0x76230cc3850c69)))) (q (q (q (w 0x954232809303f6 0x147c29382870ba6 0x7cc30b41fb8a5a 0xe641fc83da8ba7) (w 0x186e0d781be87f3 0xbd2315c0e70a3a 0x114217ac32d08e6 0xc642054387870e)) (q (w 0x11ce09781c288a3 0x8cc117802b0421 0x88e11180548057 0x18ac28e817b09bd) (w 0x1752315c0e701c6 0x22434b45d5871a 0x98c24440b38166 0x84c22744898632))) (q (q (w 0x119c1aa85b50c5f 0x15426246438b62 0x185c11f802f0066 0x80c0fe81f3063a) (w 0xdec2fb804908f2 0x99c16c82870b6a 0xce0f3832f04aa 0x80e1e480ab0625)) (q (w 0x7bc2d8820b0529 0x78410146598126 0x98c049821503be 0x18ae31584f88407) (w 0xb92055c0ab0791 0x85417346698d36 0x5ec0df466b8162 0x1474349c1a50d17)))))))) (q (q (q (q (q (q (q (w 0x6a4202469981ba 0x1ac62e284588d5b 0x146c1f686990a61 0x35c26f852d07e2) (w 0x35c34c84de8d6b 0xa2412a86688d33 0x1ae623b85f90102 0xdec024810f0ba5)) (q (w 0x1aee1c8832f0b6a 0x84c10a85d3089d 0xfbc133851b0d76 0x190c30c85310d5e) (w 0x77c1c545d38722 0x1aee1c885b50092 0xfd414485fb07b5 0x146435c831d0102))) (q (q (w 0x16c41a4834b01f6 0x854227861703e6 0x146c35d82dd0426 0x1abc1f7825504ce) (w 0x187c291852f0a62 0x14ac11e8391065e 0x13e20f9c6b50ba6 0x374068851d0bae)) (q (w 0xb7c1bd8111005e 0xcbc35b86af05ba 0x1ad40f986990722 0x16d423386ba805f) (w 0x148c35782d90066 0x7ce17683910c3e 0xfd61a482010689 0xff42da82d50815)))) (q (q (q (w 0xb561978391076e 0xdf41a586a70a55 0xcc2da85b10c86 0xbb40f982d505b2) (w 0x187c2918391005e 0xf3c316402f8d6a 0x125a019c23d0a56 0x11ac2fc852b069a)) (q (w 0x146428e80810516 0x14c401984b501ba 0x14a40f6851b07de 0x1ad4017866903e7) (w 0xb5629785230c3e 0x4fc1dd815100ad 0x187c35a802f03e6 0xcea1fec52f0a46))) (q (q (w 0x1aac19583670962 0xbcc117852b046e 0x170c34d82e9041e 0x204145846d0bc2) (w 0xb5420483fd0a32 0x1ad430f852f03e6 0x148c017852903da 0xa1c13785ba83e7)) (q (w 0x18442fc85b300b6 0x8f418e847708f2 0x2b40cb426f83da 0x7841dd831302aa) (w 0x146c049813f03be 0x14aa16ac53107de 0xbb4174c26f0d66 0x187c1d4802f0a52))))) (q (q (q (q (w 0x147c288852f0a46 0x17521fec1f30d6a 0x9d41d344678c76 0x170c195833b0696) (w 0x180c23682370d56 0xb5428c80810516 0xbb430f85230636 0xb56183868884eb)) (q (w 0x14ac1fe840904ea 0x147c0f982ed04de 0xea430f852f0a22 0xbc29481ed0d6a) (w 0x5541dc41f38a46 0xd341fc826e84eb 0x14c4235852b047a 0xea429785110a3e))) (q (q (w 0x12b4236849f0d6a 0x7cc12a82870bf2 0xbc29481ed0c3e 0xcc11743a78a46) (w 0xce0f682e7041e 0xe341c285c70c59 0x12141e2802a87f3 0x8f413780ed0436)) (q (w 0xb841fc852b0506 0xea4288851f0066 0xa1c23685c30bc2 0xce29481ed04aa) (w 0xd34195847f0731 0xfe42958283047a 0xcc20482dd0a52 0x170c35a852f074e)))) (q (q (q (w 0x954143846d093e 0x14a40f6861f03e6 0xba2019c523005e 0x7cc01982ed05a6) (w 0x1ad41d4802f0a52 0x148c29785110a3e 0x6ac315402f8c3e 0xdf435283c1080a)) (q (w 0x186435b852f0c6a 0x14c418c83f10a36 0xce017852d07da 0xa620f9c3190cd1) (w 0x51c0cc421b83ea 0xa62141c19d04df 0xe240f282e983e2 0xa741f685310a42))) (q (q (w 0xfc428d866b0c2e 0x22431a852d0632 0x7cc132825b0c2e 0x19ac01982ad09be) (w 0xfb41f885310a36 0xbc18c852f0a5a 0x2ce059829a8067 0xb8c01c809303fe)) (q (w 0xcc131848905ca 0xa52019c02f0632 0x75c19b40398b5e 0x104424a84a9066a) (w 0xe7c1f081130202 0x11ec23c849f0b66 0x4061a6831d0cda 0xfbc0f9c2d50a61)))))) (q (q (q (q (q (w 0x81410585d4855b 0x14b41f681f2866f 0x50c0ce41f38066 0x82c1d0414383e2) (w 0xd9c0a18295040a 0xc4c05683c906e2 0x80c0ef81e10d56 0xc6c2908093071a)) (q (w 0xe20a1c2630632 0x18041c68385066e 0x98c18c85210286 0xa040f380b28073) (w 0xcac05683c9041e 0x77c0f086ab0626 0x14bc04986590406 0x2ce13183190636))) (q (q (w 0x50e14a82bd0459 0x8f428885270201 0xf22080c52b0a52 0xaa430b80b1042a) (w 0x50c0f881ef0202 0xfcc300830709f2 0xea413180390166 0xbb4156851b03e6)) (q (w 0x14bc29083190066 0x4ec1dc402f805e 0x1a41344033879e 0x84c241803985ce) (w 0x1a618a81e305f2 0xa1a059c24b0649 0x38427c410184aa 0x13e4072851c8287)))) (q (q (q (w 0xd7429241f3898a 0xb643574203805e 0x50c26f422d8d76 0x9340f941438592) (w 0x92c0a183268497 0x64c18a866705fa 0x17e408041438a3a 0xf8419584ad0d56)) (q (w 0x14ac294834d0b7e 0xe2c1b941018a5e 0xfb40a1852c8497 0x50e01785250a62) (w 0x5ec0df8153013d 0x1844021823282a7 0x54c26f82a7092e 0x8dc1268209098a))) (q (q (w 0x149418a852f064e 0x6840df4153805e 0xa7408081690503 0x14a40f6834d02a6) (w 0x14bc0a18667045a 0xc541f7851b0a46 0x14c41f6852d0326 0x80c295802f0a4a)) (q (w 0x8ec1bf83988203 0x54e24685308287 0xc5c0fe834f0529 0xad41938193056a) (w 0x4040a983170326 0x406298802f0a4a 0x11d40a9c2270c69 0x40417d8667064a))))) (q (q (q (q (w 0x18d2080c02f0a4a 0xc5408042038712 0x582017c02f0a4a 0xc040f24101827e) (w 0x114c302422d860a 0x864154c02b0477 0x8f417982a103da 0xd642ea427184e2)) (q (w 0xab611b823d0a56 0xd141a1802301f9 0xaec15881e485b3 0xc0601b81108563) (w 0xbbe177829f0639 0x30e1a181ff0185 0xb1616682c503c9 0x89613d82250b55))) (q (q (w 0x1ada01cc03905c5 0xe240f243138632 0x5d41f34343880e 0x84c340434f87aa) (w 0xdc61ea86ac86bb 0xe24203819106f1 0xba0c8c2130cde 0xe861f8851b06e2)) (q (w 0xb5429683ed0a62 0x14b41f685310a4a 0xd74204819085ab 0xe9e1c883308323) (w 0x1a5a1fcc1910816 0xbec1d043fd859a 0xb5429683ed0a62 0x30c148809285ab)))) (q (q (q (w 0x16c4197839103fe 0x80414a42918a42 0x98c18c80930743 0xd5c31786ba88a7) (w 0x99e13383be88eb 0x11ee29080490d51 0x180222dc08708b5 0x122413183190742)) (q (w 0xaec04943a18a42 0x11fe16a802f04c6 0xf14295823d0055 0x3b41b98485071a) (w 0x17842e1833b0656 0x14a40f6828708da 0x95410b82130b7a 0xea40498049089e))) (q (q (w 0x14941a5820b0093 0x11fc29182d5053a 0xff61fe8092878b 0xfdc01582430475) (w 0xbcc18e82ef0432 0x17dc2f0849f08f2 0xff412a828708da 0x149428f8527047a)) (q (w 0xa4429481ed053a 0x148c16a802f078a 0x11ac295423b88fe 0x16a11dc5250476) (w 0x8ec298424385de 0xbc15d847a8477 0xaa179c2d50476 0x171402d845903ae))))))) (q (q (q (q (q (q (w 0x11dc03c86110bf2 0x128203cc31d0c06 0x7b403c81d785da 0x137c1f382910a52) (w 0x11ec166820b055a 0x144428f82f30a46 0xf1c14e85250752 0x1e616a823b005e)) (q (w 0xac14382570d61 0xdfc30885f903f6 0xc74301866d08ee 0xae11e85110a3e) (w 0xcec0a1844b01d9 0x117430886450932 0xf040cf83fa83f7 0x126c0c084bb07d2))) (q (q (w 0x3741bf81430a3a 0xa9426f81fb0552 0x7b401582a1053e 0xe5c11e84750a52) (w 0x14c41d4851f0a4e 0xae22985230696 0x137c0a1c17f07d1 0x24c1c382a50766)) (q (w 0xd641c6844f0092 0x12622985230696 0x17e42ef82710485 0xe6424c84a30c22) (w 0xac29483f703da 0x1242958475047a 0x149c1a584530a46 0x14c41d485110a3e)))) (q (q (q (w 0xac1e583e48057 0xbc16a80790a4a 0x1260a684028057 0x13e2049c66d06fa) (w 0x534202830701ce 0xa9426f81810a3a 0x8f41d085230126 0xf941a583e90a4a)) (q (w 0xac16a8079078e 0xd6423d4093805e 0xb5403c83c707ca 0x24c295802f0056) (w 0xac1e383e903ae 0xae01782d500f2 0x81c03cc315064d 0xbc16a8193058e))) (q (q (w 0x5f40f940938056 0x75e17e8322833f 0xfac03c824d033e 0xb540c982c70126) (w 0xae0158315005e 0x195a017c2fb0641 0xb9a03cc1e107a6 0x80c0f24093845a)) (q (w 0x1b6038806c8327 0x1c61a880f50679 0x79207ac0b10d19 0x67e1c283370972) (w 0x194415b82f90071 0x64e186819283e7 0x10120fdc3d507d1 0x5540df4203879e))))) (q (q (q (q (w 0xcbc1dc423b87d2 0x95e04a80c48487 0x14ca138c32f03ed 0xc2c0f2429187de) (w 0x2b40cc42a9861e 0x9f413983b6855b 0x101216ac32f056f 0x9ec32342f3828e)) (q (w 0xd6609d819486a3 0x6fa1d0c1ad0d15 0xe2c2da43c5835a 0xf9610581e487a7) (w 0xcbc1c882d50186 0xff630082e487f7 0xb92225c35b0ca5 0x7e2227c1e504f6))) (q (q (w 0x114e14d829703fe 0x98c355446b84ca 0x113e10f844e88eb 0xdea07ec0fd0691) (w 0x10b408b44798222 0x111421c8158822f 0x6c00e8348885b 0xa5c0f7844e8037)) (q (w 0x164a00ec60d0536 0x9dc1fe41ef81ee 0x9de31c81e105fe 0xbfe0a283e507cd) (w 0xf9a155c3890555 0x74c17f43e5828a 0xf1c1dc83b70556 0xf1c1dc8687056e)))) (q (q (q (w 0xdd4110837a8557 0x113e0f6823287fb 0xd6a23dc241073d 0x7bc29e447f8416) (w 0x158406d84ca83df 0x84c17c82e6890b 0x11fc1f24489862a 0x18dc01543e58772)) (q (w 0xc1e880fc88ff 0xfbc2cd40038222 0x25a246c54f07a3 0x3e41a48021002e) (w 0x524001810d001e 0x77c1f182cf0276 0xc541e9837b0186 0x1adc1c8828f05ba))) (q (q (w 0xedc03581d30556 0xe1f282b70772 0xc1c6838705fd 0xee41db81d3056e) (w 0x5e2e784848007 0xe1dc80030d0d 0xdd2061c23d0461 0xee207cc3fd0716)) (q (w 0xcbc1a4410d82a2 0x15940f6855e8293 0xade0a68194851f 0xada16ec1e70691) (w 0xe141d142b7828a 0xc9411480c485ff 0xf1c2014375861e 0xf4e08582b68747)))))) (q (q (q (q (q (w 0x180a090c3930241 0xf4c0df43e3854a 0x10b40db43d38342 0x91c12681e487cb) (w 0x19f401b819687fb 0xe6a216c14b02aa 0x9c04c4485869a 0xab60d582ac892f)) (q (w 0x79224dc1a50379 0x100a22bc13b08ae 0x93c0f24403870a 0x127e05682e4849f) (w 0x128610581ff0b61 0x46a00ec3190039 0x4dc00144a98bca 0xcbc15544b18772))) (q (q (w 0x155c15384e2896b 0x7840f182528973 0x12ee1c9840a84a7 0x178a014c2090051) (w 0x65a262c1df0cf6 0xe5420544f98272 0xc741fb839c8a23 0x146e30884770932)) (q (w 0x11621fbc3f70639 0xb410880eb081e 0x120420c811907de 0xe741bf838107ee) (w 0x103c07780ea86ff 0x84422a8459065a 0xbbc18e802d05e2 0x10642ef811907de)))) (q (q (q (w 0x7a41bf84a50946 0x146c11882330392 0x42c33e402d847a 0x3be17e85d881d7) (w 0xd42108c64d064d 0xc642d342ef856a 0xcb61c6838685e3 0x173217fc38d05fd)) (q (w 0xb040f94351800e 0xb0618a848283e7 0x9c20c8c3030321 0xc0c1fc42718722) (w 0x7ce18a81f286ff 0xe062cd80d10a1d 0x3b21c3c0190955 0xfbc2c840ed890e))) (q (q (w 0xfde0f6859e873b 0xfe61a283f506bd 0x103e0f6823d0465 0x11562cf834d0b49) (w 0x183c2de803b0221 0x11660aa83e68077 0x65a241c31505cd 0x4fc086448780c2)) (q (w 0x128e187864c821b 0xb9a252c2630891 0xe9c1bc44ab815a 0x7c0b1437786ee) (w 0x58a080c13f0202 0x192209fc01f026a 0xa5c14d860d03fe 0x16e0f6805a83ff))))) (q (q (q (q (w 0xb621d3c3c707cd 0x1ec27542d9871e 0x3dc20a438f8102 0x138403e853a882b) (w 0x35c269438f871e 0x82c178451b81a6 0x81417842018402 0x11c11a420583fa)) (q (w 0x572292c1ed0a43 0x45c0db45278102 0xcf61d5833c822f 0x2b41d5c0cf0a0d) (w 0xd0410786848a53 0x46a295c1ed0a4a 0x224007452d808e 0xf3c2cb452f810a))) (q (q (w 0x14c61f783f10b36 0x6fa293c4410a4d 0x16ae0aa85a782a2 0x5540cb85290ac1) (w 0x16ac298854f0296 0x14a6183840482ab 0x4ae31f812b0acd 0x141418785710cf5)) (q (w 0xe4c18045318572 0x6461b983790322 0x6da180c27d05a1 0x42c1564373888e) (w 0x5b60b68410855b 0xde6191830b07f9 0x117c33d8411864e 0x16142688505088f)))) (q (q (q (w 0x15c406e80d9019e 0x14122d5c0d509d6 0x15c405080a301de 0x14141d084ea8b5f) (w 0xfa22dac0d101ae 0xc9a2dec3cb02fa 0xf3c29445bf87fa 0x10961e084248a53)) (q (w 0xc8a294c1b30a51 0x90c2c445c58cf6 0xc542e24243869a 0xe2414945c58712) (w 0x100e1e784028b8f 0x17122e6c2d30775 0x89c33d45c58ae2 0x174e0d982028b9f))) (q (q (w 0xb122ebc31505c9 0xc542c245e58606 0x180e2af80dd0b56 0xff2302c27f0189) (w 0x183e19183250586 0x180a30fc3c70809 0xc542dac5850b6a 0x55c064462b8976)) (q (w 0x3b40384157823a 0x6099840d0002 0xc94193830f0ca1 0x3b61ce854c80e3) (w 0x162a099c0dd0b09 0xe2435442ff85fe 0xd121cec2cd058a 0xe4419783b9084a))))))))) (q (q (q (q (q (q (q (q (w 0xee632785d0868b 0x48c1a5834d05fd 0x44009811b067e 0x4e0d784028023) (w 0x148a17fc1230235 0x14a4282433f808e 0xfc42c6858501a2 0xe92201c54d01da)) (q (w 0x10361c283a5871a 0x4942c584d104a2 0x572212c123024e 0x10e42d680010022) (w 0x111408381050b72 0x15bc21281b7022e 0x607b85150b0e 0x4621283730689))) (q (q (w 0xc9419185cf0c69 0xc34191410585f6 0x16240798010820f 0x4c40c48001022e) (w 0x621283f10b1a 0x14ec07b86b70b11 0x100c18a862b0a46 0x109400083e48023)) (q (w 0x6140c383b88003 0x163c2ff80110002 0x15342af84250a76 0x18ac29180ed0806) (w 0xaac1b080668003 0xbec1f8858d0002 0x100c2a6831501da 0x462e581188003)))) (q (q (q (w 0xf7c1f083c10485 0xcfc0ab41178b1a 0x45c25b84190846 0x4c40c48323053a) (w 0xbec31585230a76 0x1634009858b062a 0x42d7858f07e2 0x4e2a680ed0806)) (q (w 0xf7c1e081af0ce1 0x45e07684030002 0x19ec197839106b9 0x56c23f838f0b12) (w 0xa7408b84b70882 0x14ec2b880130646 0xbec1f8858d0c56 0x3b4201858f062a))) (q (q (w 0xecc0c840138a9a 0xa4c33d836d087e 0xc8c33383250612 0x16342b885c50bb2) (w 0x45e18a82fb07e2 0x14ec2c7816f0025 0x3b4201811709d6 0xe2432840138a9a)) (q (w 0x4c0be80670852 0xfc42c682fb0002 0x15342b880ed0806 0x4e124824e8003) (w 0x122076c13700ad 0xf3c2e6404982a2 0x82c1f44117826e 0xcbc09b85c082af))))) (q (q (q (q (w 0x51c0a6816082b7 0x61e17e8324830b 0xc8a0a0c14104cd 0x5c430141b78ca2) (w 0x90e30183c50002 0xa32124c5cb0239 0x18920e5c1c70396 0x49c015424f83da)) (q (w 0xac085828284cf 0xd1621685ec867f 0x166c1f6813b0b2d 0x83c081868486c3) (w 0x7b4292811d0682 0x82c167437381ee 0x9ee1f483e704f6 0x13ca1dcc3ed09ed))) (q (q (w 0x50a1efc4f707da 0x5cc0b1414387aa 0x108e162814287cb 0xdc61b885e50285) (w 0x6ac05684bf0809 0x10ec2e84425860e 0x12a4227442d823a 0xfbc26d443981ee)) (q (w 0xe761ce8428888b 0x154a1a9c35307d5 0x2f223fc5a107de 0x6cc05f40bd807e) (w 0x111426444a980e6 0x17c41f785ea888b 0x12fe003800b001a 0x17ba28ac3ed0aa9)))) (q (q (q (w 0x15a292c0a9014a 0x57a294c13502e6 0x10941b0453b8c46 0x141c0d380ad032e) (w 0x1521b0c0dd019e 0x10242954553807a 0x4600880c88a57 0x6cc18381550809)) (q (w 0xfbc2cd80cf0a0e 0x55606e83610a9e 0x16a1b0c17f0c11 0x65a02dc6110bf2) (w 0x1d404f41978276 0x15560f6855080eb 0xdce204804706e5 0x18a410780c30acd))) (q (q (w 0x108a1bdc40906f6 0x170c1b944238aba 0x11c423684190bc2 0x10241ae842286e7) (w 0x12440b485268847 0xcac198824f0852 0xa74151856b0846 0x158414783730516)) (q (w 0x204142856501ee 0xc642af44238a6a 0x14aa211c42308e3 0x10f408185e10b86) (w 0x20407b815f0a76 0x8e4230844e887b 0x119412781d9091e 0x1741df81090656)))))) (q (q (q (q (q (w 0xa7c12a843d0262 0xa3c145828d0542 0x157c02383730102 0x15b41f685690632) (w 0x15842ad85630846 0x55429a85650a3a 0x3cc17f805880bb 0x3f41a4801b002a)) (q (w 0x8dc11f84cb0812 0x147411a823103ce 0x6e1e583e6802b 0xfb42a383710ad9) (w 0x4262ae80fd87e2 0x4242b483cb0005 0x3f42b4410982aa 0x1742ae8109065e))) (q (q (w 0x34427f40fd82aa 0x151c0ecc4250213 0xea11cc3f10463 0x3cc1fc403b870a) (w 0x3240c6818b0a76 0x20428e80470812 0xbd211fc3190abe 0x7a4068826d0432)) (q (w 0xa241458015063a 0x17dc21985e108ee 0x8fc20e841f0836 0x60c01d8567047a) (w 0xcbc1f9855b0ac6 0xc642af82a30102 0x147402382390ad2 0x8c42b0856b0a6a)))) (q (q (q (w 0xd5416c40158ac2 0xcb4197855d08ae 0x77c138403b865e 0x8cc10781e70496) (w 0x30e11e832f0186 0x47414580f305b9 0x118c22e84190bee 0x159c07c81030186)) (q (w 0x157c04082a30076 0x15a42a3832f0632 0x542b683ed07de 0x102402380fd0ad6) (w 0x55429a851d0ac2 0x14a42a3401580ba 0x55400a856907e2 0x4f407a85ec8077))) (q (q (w 0x15b41f785470202 0x5e42ae839d00bb 0x159a061c01502aa 0x17b411e82150bba) (w 0x1dc04380830bfa 0x40c1bd40fd8812 0x40621985e1023a 0xcdc2ea82090139)) (q (w 0xf6c0f285670696 0xedc1e083cd0b76 0x12cc236828704aa 0x3f40b280f30202) (w 0xa142ae840906ba 0x3f6151856503da 0x8f42e184670acd 0xa2c2fe846d046e))))) (q (q (q (q (w 0x4062b281ed050a 0x8dc11e840d0acd 0x118408d844f0246 0xd04248848f0832) (w 0x40403b816501e6 0x15940f680fd0656 0x15840b9805d0546 0xec06180470ad6)) (q (w 0x11c40aa851d002a 0xfbc2a3403b82aa 0x151c0ec856c80bb 0x15842b483f107da) (w 0xfc42a340c382aa 0x4f41a2868281fb 0x56c2b683ef0a8e 0xcbc00a815508b6))) (q (q (w 0x172080c03b0186 0x4040ad856d021a 0x30c1978155002a 0x34427e40158076) (w 0x1760bd861a8077 0x30e06880db0985 0x1a2a080c14704e9 0x45c202410d8342)) (q (w 0xe840614117879e 0x174246801508e6 0x186c00a413d802a 0x404197859e82ab) (w 0x11c2a285a30872 0x1682080c3ef07e2 0xec080823d07de 0x48c0df84030742)))) (q (q (q (w 0x4f400a802b0386 0x554246831902aa 0xfc41f785a28203 0x4f428a8558827b) (w 0x540bd8100827b 0x5560d181c08203 0x5ec00a82810201 0x3342834101802a)) (q (w 0x3441f784fc82b7 0x172c06441738702 0x141c02380a30236 0x58c03b81730a9e) (w 0xe840c2814701e6 0x540808177035e 0x5dc0e181230056 0x5dc0df80150202))) (q (q (w 0x5dc14080150202 0x159a00ac0150202 0x139203bc4f101d2 0x1372051c0dd01ae) (w 0x6fa080c0d701a2 0x54051414782e2 0x13ca0b9c31b022a 0x4020bcc4e307e2)) (q (w 0xc6c08a8015035a 0x35c2604185828e 0x6140b941d981b6 0x1adc07641738d6e) (w 0x155c1f785a481db 0x7a61f68590830b 0x86624084190a59 0x8c627183ef09ed))))))) (q (q (q (q (q (q (w 0x197402b423381ae 0x15e0b88173022a 0x5ce27882a50b15 0x4aa11cc3190949) (w 0x18c243412b822a 0x8fe0ed84c480c7 0x412049c6390125 0xe240c84105862a)) (q (w 0x92e0b8861a8323 0x153a136c263070d 0x2b40f5427187e2 0x9d61f884e283d7) (w 0xa0214fc1d3076d 0x3c416842a182e2 0x12e42a640f1864e 0xc2c30283228547))) (q (q (w 0xb7606984c285b3 0x142a17ac0cb0a1d 0xdb401c42ff8196 0xa8409e430b864a) (w 0xd1633d8326866f 0x183c17b82f907fa 0xdc60d681ba86ab 0xb7633f80cb05b9)) (q (w 0x2ce19182c30165 0xcda1b9c2710b2d 0x90422743378496 0x72e0e5856e86f7) (w 0xcdc08a81b901d9 0xc92076c65b028e 0x12742dd414785f6 0x12ec01541b9890a)))) (q (q (q (w 0x134a076c0ed066f 0x14220adc0c302b6 0xbfc27843878196 0xe761f685a085ff) (w 0x141a1dbc3ed0b49 0x193435143cf8196 0xf121edc2630582 0x98c17143c582e2)) (q (w 0x13cc065850c87e7 0xff4326865e87f3 0x652123c2470c1a 0x47e09a8161023e) (w 0x138a0b0c0470239 0x101a0cac54701d2 0x22c235440386ce 0x42606e8108880f))) (q (q (w 0x1592204c30705c9 0x3742f6440d81ba 0x19603284528837 0x15520a5c14b05e5) (w 0x171a179c3f707de 0x73c14a43f783be 0x88401c41cf83a6 0x994319422183c6)) (q (w 0x107e10a82e2883b 0x64a0a9c1530c99 0x53c04e4423855e 0xfbc2b6409d8132) (w 0x36406784c2884b 0x76428d84ec8867 0x13fc06584e483b3 0x113e06a84dc887b))))) (q (q (q (q (w 0xc9a229c0d50ab9 0x33c2274457849a 0xd460f88350889f 0x42608483ab0ac1) (w 0x26603780850131 0x110a174c08d05d1 0xad418643ab819a 0xc7411e807688b7)) (q (w 0x10f6227843c80ef 0x113e28780cf0ad9 0x119626a80f7098d 0x14f2233c5c908f5) (w 0x75414f446b81ba 0x11362268286853f 0x18e2238c0f70a75 0x5441a944738be6))) (q (q (w 0xc64203409b8136 0x196002806486a7 0x6ea203c1b10279 0xe8428641bb82f6) (w 0x11ee06e856901a2 0x11ee23d80d709e5 0x152240c1a30279 0x31205bc31f016e)) (q (w 0x121e192848580a2 0x2de154820d016d 0xff413f84870381 0x11ec2cb8411064a) (w 0x104405b81ad0afa 0x2de2be847b0b2e 0x30413f8407017d 0x15f4208832507fa)))) (q (q (q (w 0x2dc17e847b0b2e 0x165a05bc47b0b2e 0xb62060c47b030e 0x13413f85e90902) (w 0x104405b80c107fa 0x13623d85970afa 0x13cc02680d309b1 0x1954192404d87f2)) (q (w 0x6840d7813c816f 0x1360bd804c8183 0x13602680c1037d 0x1432060c22706ed) (w 0x165c2be80cf088e 0x706026856908f6 0x15a40e080d909b1 0x35427941c1809a))) (q (q (w 0x13602685690382 0x13ca0e0c2130561 0x8362cb80e9002a 0x19e2113c0d309c9) (w 0x1fc29a427f87aa 0xc4419142d989ca 0xf540a68670880f 0x12060e7857087ab)) (q (w 0x6f2083c5e3020d 0x3b208fc1a1023e 0x3442c281bd862a 0x90e12185050002) (w 0x11c00842a18542 0x188405082b70206 0x4b42918123071e 0x6840df817b0cb6)))))) (q (q (q (q (q (w 0x2f2008c2a10486 0xc542d540bd861e 0x157c09980110abe 0x95c2f340118022) (w 0x8a407680010346 0x15c433d8531064a 0x157c0eb80b50b6a 0x16d400884d101b2)) (q (w 0x1412000c5b5062a 0x442688001019a 0x406984ea8003 0x2ca000c01109a2) (w 0x1162008c23f0552 0x5f400d40b5829a 0x4ce18a80148037 0xc34121c2c908ad))) (q (q (w 0x4a423342578c1e 0x95e18a82568543 0xc8a164c2130955 0xfc4299430d8caa) (w 0x108e15a8422861f 0x47a22cc0a30ac1 0xbec09e411f82e2 0x88e10e822288cf)) (q (w 0xd0e18385f50685 0xc1c1a183d70809 0xe842a341b38366 0xc1c333837301ba) (w 0xd0e0d9804d07e2 0xd0c1ebc0d702f1 0xd0c33383728687 0xd420d9c3070366)))) (q (q (q (w 0x5140df434383be 0x164c06b84ee86a3 0x13b406a8458890f 0x117c0db40a38146) (w 0x87406044598552 0x5ce0b985948183 0x12462d081270ad9 0x185a24ec3150c1d)) (q (w 0x182c03185ef00ae 0x68409a83b502c6 0x30a031c171023e 0x4040bb81c3025a) (w 0x47e09b83e48187 0xfbc2cd811706e5 0x166c0d780630a9e 0x45e031854f07de))) (q (q (w 0x4d62a883ef0b3d 0x30e08b83c50185 0x15c2a7824b07a1 0x15e06180630056) (w 0xa94031c07f0515 0x8c01081668187 0xccc0e986728047 0xac41744117801e)) (q (w 0xd3419e413783ca 0x54c18541678b76 0x5c6191814704fa 0x132a0bbc4090211) (w 0x92e21984ff019a 0x107213ec31907e5 0x141a942a58632 0x836106804c85d3))))) (q (q (q (q (w 0x8820a3c315028d 0x84c0c842218456 0x84618b82108323 0xf6a123c317048d) (w 0x7741fb430b862e 0x1960458064867b 0x3b20a9c31f02a5 0x9140cf405780ae)) (q (w 0x3b60a383150bea 0x80a02bc1bd00ad 0x10dc1bd41af835e 0x15442a6804503da) (w 0x6542a741bd8992 0x4041e784ec8407 0x13dc25e8544848b 0x56a18fc59b0b4a))) (q (q (w 0xdca1a9c1d90742 0x15f432882c507ae 0xe24181863486f7 0xdee09e837b076b) (w 0x4f21e2c2c507ad 0xe2415841b38366 0x9cc01b803906ee 0xde10a82e305ce)) (q (w 0x84c1c4811106ed 0xb1407181788073 0xfc40d984fd0a96 0xdc01c411186f6) (w 0x4441b940378606 0x4f425d80370ca2 0xde1bd83f10a96 0xdec1f8854b0789)))) (q (q (q (w 0xed401b831506e6 0x9fc09e4037827a 0x50c1224039806e 0x4f418a8039060e) (w 0xfc40ca4039806e 0x5f41ea8373009a 0xe401b814303f6 0x1fc1f14037827a)) (q (w 0x44614885448073 0x5e609a82f30899 0x6561e3829f0c01 0x7ee05a84b506b5) (w 0x176a13fc195006d 0x12ec1334291828a 0xa340b982d90736 0x16b42378499050e))) (q (q (w 0x5ce0f6833b091e 0x15942c980e70a11 0x5fc155832b02e6 0x412a85bd02ea) (w 0xd2c10083570522 0x5ce01b86130852 0x141c2b080e109d9 0x8062fc847700ee)) (q (w 0xa2429f807f09dd 0xa4412a82010c82 0xbb401b801b069e 0x413d82fb0d66) (w 0x128416682bb0416 0xf1c3598173053a 0xbec1be827f006e 0x50a03fc0370746)))))))) (q (q (q (q (q (q (q (w 0x93c19b4143859a 0x1fe183807e82e7 0x1fe03f83ff0091 0xe9c100c20b0851) (w 0x1fe01b827f00fe 0x11dc2fc807d0515 0xdc1e5815680fb 0xcbc19d813482af)) (q (w 0x3a4212420b8656 0xbc2074c2310406 0x16c417980010576 0x2aa0f3c03703ce) (w 0x3742a340ab842a 0x99e0ab83ea8407 0x401c823d08fd 0xb1c15d8231091a))) (q (q (w 0x1acc1768267059a 0xe603f815703ce 0x1dc118807d0001 0x15c14e82cd0576) (w 0x1acc176848d07d6 0xe4088815703ce 0x19441f5403980fe 0x76c0ef81570072)) (q (w 0x1de073856c8073 0x86418e829d0b79 0x44407b81c30246 0xac09a807700ae) (w 0x8f401b83930722 0x102c1f7850f08fe 0xbb41f78583045a 0x1fc24686b30072)))) (q (q (q (w 0x1f6116803a80ef 0x1fc24680770a96 0x60411840778072 0x39c071856d02af) (w 0x1954287848d00ee 0x1fc1f784bf045a 0x6060c0823283b7 0x12340c080dd0ad9)) (q (w 0x1fc0ed803907de 0x3342df84da8303 0xbf428781e1097e 0x76c0c082c707de) (w 0x55c2a3418180fe 0x1dc06e80d702af 0x1de03f8181091a 0x132407280df02ad))) (q (q (w 0x194427e80390b7e 0xbf417c82f70caa 0x1fc25f818100ee 0x80c2de80368073) (w 0x1de01c8315091a 0x123403b82cd0465 0x152c03e8039062a 0x1de01c8315091a)) (q (w 0x153c06b814309c5 0xdc03b82fb032a 0x1f6148842880ef 0x1f4162829104f5) (w 0xbec1e3829f0632 0xdc01c82d30606 0xc540a2827a80fb 0xdc18c82d30776))))) (q (q (q (q (w 0xc141c0407f8072 0xfbc25f807f058a 0x1f401c831500ee 0xfa40bf823280ef) (w 0xe418a848d00ee 0xe601b83cb00fa 0x82a03bc66302f1 0x20419782f301fe)) (q (w 0xe01b81110006 0x954195832f02f1 0xd2c00186950d22 0x5fc01b83cb07ce) (w 0xe14e82bf0002 0x44203ec3cb0961 0x11b40ba85c302e6 0x4d41a5864107ce))) (q (q (w 0x1f4195832f02f2 0xb3c18a82c104aa 0xf2c14e81df03c6 0x1fe01b8003050a) (w 0x82c1a5801b01d1 0x8c4061846d0b86 0xc14283fb05e6 0x12fc03f8651091a)) (q (w 0x1da001c03700fa 0x44434a817504aa 0xa7403e832b0006 0xdc03f83fb0796) (w 0x9f2001c4bf050a 0xdc00180010382 0xefa001c4bf0072 0xb941e180610666)))) (q (q (q (w 0x98c2248215052e 0x123200dc31904fa 0x143a03bc23101ae 0x1da03ec4fd07de) (w 0x1de01c80030916 0x1dc0018361006d 0x2d410081fa8007 0x19c30f8385029a)) (q (w 0xe01b80390006 0x3ba01bc3150975 0x93422c4039815a 0x90c05b406780e2) (w 0x19341bc4071862a 0x192a03bc45f0422 0x1fe18884070cce 0x2c00683ab0855))) (q (q (w 0x20420a40b5800e 0x4a421c40b783da 0x33c2ae4045808a 0x36426340c38a06) (w 0x33c28540df8a6a 0x3a60be828081cb 0x9b207fc3910291 0x6841ac41298632)) (q (w 0x159c06c84d68287 0x132c00882268293 0x133c008414d8aba 0x53406a80d90982) (w 0xb5425081e4829b 0x5ce06a84f482af 0x5d62f680cf0855 0x5e618a82430619)))))) (q (q (q (q (q (w 0x3e6085839301f1 0xfe20a2c1450cb9 0x436086814503d6 0x1320a2c5a70809) (w 0xc6c06b84f3002a 0x8fc32a80b282ff 0xd8c17140b3862a 0x64c191840104e6)) (q (w 0x4f423381710cce 0x5fc2cb857d062a 0x6c40a2410d821a 0xc540264145860e) (w 0x1360868569041a 0x18a05cc0b9013d 0x11ec2cb4063854e 0x13602684bb062a))) (q (q (w 0x43627482b50615 0x434274819307bd 0x1ada086c2af056a 0x181a086c10d062e) (w 0x81432a4171871a 0x606203843c82ff 0x6561ee81b5073d 0x6020dac2fd0879)) (q (w 0xf7a0c0c10d062e 0x6d40c084e90036 0x10c1504181821a 0x13bc26f80f7069a) (w 0x138418b86b70976 0x5c4278818100ae 0x115c186404389ea 0x5c6086831709d2)))) (q (q (q (w 0x10e0b880430981 0x604086817d0475 0x3fc02640438086 0x43606e84ec81ff) (w 0x6b408685a709c9 0x8c20b8c10d09ca 0xf7c13183bb0276 0x4342728171028a)) (q (w 0x102a080c4ed0202 0x188431e836505ae 0x6fc0a88049056e 0x3b40834049834a) (w 0x175a076c2fb062a 0xefc026410785f6 0xc5417d85f482e3 0xcac1d7817082fb))) (q (q (w 0x904022417184aa 0x60615c8178808b 0xd520d2c2cb02f1 0x10f412581b5862a) (w 0x10920edc1090383 0x10f4125855d04ae 0x12040c041e18212 0x10f42ae81a48303)) (q (w 0x6920f3c1090496 0x10f40f380cf0a06 0x6020d2c1090496 0x5e20c0c285062e) (w 0x92c21e81090186 0x30c1fe807083cf 0x10f412581e70586 0x3642b240c38212))))) (q (q (q (q (w 0x7842a341e789aa 0x36406a84c083c3 0x806131804c83f7 0x13209dc13b0099) (w 0xef4026420b8776 0x846197804c841b 0x13210cc3b30099 0x9840264227879a)) (q (w 0x8ee1d482688467 0xcc211fc3c90099 0x19cc02642418752 0x936355804c8487) (w 0x132130c3090099 0xea41bf42638b62 0x1a61d4806884cf 0x1320f9c3a903e5))) (q (q (w 0xfec026426988ea 0x8e611c804c84db 0x132102c2050099 0xea41bb40338066) (w 0x9fe33b804c84f7 0x13209ec3a90279 0xea411041418282 0x9f613e804c8443)) (q (w 0x1320cbc1970099 0x45c02642878cca 0x3061d480c0822f 0x132011c0230099) (w 0x6bc026401b8036 0xa262e9804c835f 0x1320d9c3a90365 0x50c02640ab8156)))) (q (q (q (w 0x55e0ab804c8287 0x13207ac0f50099 0x5fc02641298252 0x13608f804c82ff) (w 0xc8208fc1b90a81 0x105c06441b98572 0xa461f685448517 0x39c27086930a69)) (q (w 0x14e422d853d01c6 0x99a14fc4fb0522 0xa4429c82b10632 0xabc0c982908543) (w 0x47a0c9c539056a 0xe2424d8123033e 0x11a41e0837d02a2 0x14e41f685450c7a))) (q (q (w 0x14d208fc543053a 0x14f408f815181ce 0xa84189853f0326 0x47e18784fb053e) (w 0x13ec0a88049061d 0x64e12b84c682a3 0xc3c02480e10a69 0x18d4110867b09c2)) (q (w 0xc5417d84fb0a72 0xa4408f81510a7a 0x8ec035819a81c3 0x108c24f836b04ee) (w 0x18d40d580ad0956 0x151418a83110366 0x1ae29c80e107da 0x8ec06b85b709c1))))))) (q (q (q (q (q (q (w 0xc1c13980bf00be 0x151433784090356 0x14e40d983ed015a 0x17e035853d01c2) (w 0x38c035c30709f5 0x38417d853c81c3 0x64c29e40e189c2 0x47e29c80d1019a)) (q (w 0x14d2035c06b01c2 0x14e412b846b0d3e 0x38408f84fa81c3 0x138406584fa81c3) (w 0x1fc202411f81c2 0x14d418a845f0362 0x47c06b80d50a7a 0x1ac29c80e109c2))) (q (q (w 0x19ec04a837480ff 0x14f424581bf062a 0x34c06d81b109c2 0x131c035853901be) (w 0x33427d406b80fe 0x1ae03f84c700d6 0x138429e849d098d 0x14e406580d1019a)) (q (w 0x34429e407f89f6 0x14e41aa409589f6 0x14e4112817881c3 0x32c27080cd098e) (w 0x334263807f00e2 0x25429c80cb09c2 0x2e4194407189f6 0x11c016407f8cf6)))) (q (q (q (w 0x4bc09685410a32 0x16dc000846b0a6a 0x151429c809f053a 0xb629e812300d6) (w 0xb204ac46b0a69 0x16401f807f00e6 0xb6038853900aa 0x14423581c30a69)) (q (w 0x19ec03a83fc80a3 0x1c429c822900a2 0x1560d6809480a3 0x14e404f8225090a) (w 0x14c223807300e2 0x1c429c802d00a2 0x14605e867a805b 0x14e03881ad0175))) (q (q (w 0x14d4029804b06e1 0x1084030805108d6 0x6404f80710a72 0x8fa025c02d012e) (w 0xd4018809100be 0x25c00c804b0012 0x11aa004c02d013e 0x1c200cc535088e)) (q (w 0x26004802d80e6 0x1c429c817b0031 0x15403840098012 0x8b4038401981c2) (w 0xc629c8009004e 0xc4062804f0375 0x642358535005a 0x26038800901c2))))) (q (q (q (q (w 0x1c403585e70221 0x2406f801982f6 0xc5400c80948013 0xe408840098012) (w 0x66038806b0a72 0x14f2016c3150649 0x24270801901ae 0x6610880f88013)) (q (w 0xa52018c1a3032d 0x106c2ba404b8632 0x10aa027c0070016 0x912028c5ef01a2) (w 0x4240ad812f0d42 0x53c0df4053860e 0xc1c17d824480ab 0x17e1f884fc80b3))) (q (q (w 0x17c34980d104e1 0x16417d81090d26 0x17e083817680b3 0x18618a82fd093d) (w 0x61a035c17d04ad 0x106c2f74071862a 0x1fe2fd83e080eb 0x136a048c0dd0acd)) (q (w 0x138a04ac4f701a6 0xc6425d409781ae 0x15bc04081ca813f 0x156c1d084e68173) (w 0x2f62b980dd01ae 0x15cc05e80d10a01 0x1522062c315017b 0x31435940df87de)))) (q (q (q (w 0x3861f78580818b 0x3e60e681c70c49 0x13342b9825709cd 0x41e06c80dd01aa) (w 0x37426680670ae5 0x156c0e281a501b2 0x41e0e281068223 0x47e24784610a41)) (q (w 0x71c1c8857701f2 0x35c2b940f98392 0x4be099831509ce 0x147c09780f90815) (w 0x97430a80b881f3 0x7340e380030afe 0x6a097c0c50af2 0x15cc16082fb0c9a))) (q (q (w 0x123c10084610b52 0x15fc2c0825d025e 0x15241f8800307de 0x7340e281c9038e) (w 0x4be06285790aee 0x4ce18c84bb01f1 0xc1c2b980e70a01 0x11bc05c40e785f6)) (q (w 0x17dc05c414f8266 0x484020823508ba 0x4cc09780f90392 0x53c247834101e6) (w 0x1062bb81c7039a 0x3e41e981070ab5 0xfc42a483ed0b02 0x8440198018820f)))))) (q (q (q (q (w 0x8dc18a802e8033 0x71c2d4822f0ae6 0x55c23685e10392 0x1604134835d0172) (w 0x84400c854907de 0xe540628579038a 0x66020810701f2 0xfd40f2822701c1)) (q (w 0x107c2a4842701f6 0x71413f82c10486 0x8440a08391062a 0x11e2017c0190a6e) (w 0xfd401181e50426 0x71421380fb01fe 0x14dc10881410722 0x189c24140238032))) (q (q (w 0xbc1198023042a 0x37a017c2110722 0xbdc2c0802301ea 0x6429b802f05f6) (w 0x972011c3150a22 0x7340e481c7023e 0x442017c51f0aee 0xbc2bf831500ae)) (q (w 0x6429b8023006e 0xce35985788047 0x8e05e83150046 0x109a020c3830179) (w 0x19ac2118079026e 0xe5c01780e70afe 0xba402b855b038a 0x2f418b82670082)))) (q (q (q (w 0x6429b83ed0b02 0xcc01183f10a92 0x15fa019c0bd062e 0xbc03480e7036e) (w 0x7141f68581062a 0xcc02080bd0046 0x15c2ad80c50af2 0x2f401b80190a6e)) (q (w 0x8e0d384f88033 0x774017c31700ed 0x10617e83288067 0x1a6058810f0505) (w 0xee2010c02103f1 0x22403cc59b01ae 0x9940f285eb0912 0x2c61f6858304b6))) (q (w 0xc4c14e80210096 0x12e06b859a8043 0x2241dc809508ae 0x2561f683190bd6) (w 0x35c2cd806105e9 0x25413280850772 0xfb409e829d0042 0x43))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1753174),(1,2039994),(4,1490998),(8,8892344075502973329561),(9,1085484072456175761),(10,123160269013145),(11,15033958544),(12,67),(13,990910679707304050),(14,1040449725516693654),(16,76170259429310698118602841),(17,102814874550419),(20,114908629901446),(21,1425454),(22,15101296848),(23,1013428126678753425),(24,869297542957056114),(25,1013428127416950929),(27,1843375),(28,123708078776477),(29,102265051160634),(32,123709555343517),(33,123709487775768),(34,4169428079252425007121),(36,16980123835),(37,138553498501145),(38,100615582826610),(39,123158390112402),(40,1008892088236982406),(41,139104395985117),(42,12953550997),(43,1581239),(44,139103053250675),(45,8376917447770183825685918350065698),(46,16980123801),(47,1139532765609853082),(49,12618117929805699014681),(50,8486502191233452327059),(51,9187491980682326155409),(52,1532043),(53,139103321661585),(54,64383048328715367900954771),(56,15101198493),(58,1008911879446282374),(59,8302034750497094869137),(60,1135030261601239155),(62,138550948626460),(63,1544801199621603384),(72,131954281152609),(73,999910181373714586),(74,623987069727096106767728328819),(75,102264782725178),(76,7969961800084342595720),(77,136905372786904),(78,118757524684936),(79,1761455),(81,15033958552),(85,118208037216370),(88,623986767348062748570733854835),(89,132506252230809),(90,13087506576),(91,3837386685925720252463),(96,114912723812467),(97,1573020),(114,131951865233473),(116,16711688379),(117,16443203759),(118,139104395993282),(119,123708078530714),(120,74961702850856957110714520),(126,105565599457344),(127,127006881923186),(128,123159731961880),(130,139103321997465),(132,15033958556),(134,123155503390744),(139,6899906522572792053874),(148,118207097659506),(149,1080969473349263407),(154,138553901662310),(157,12550824050),(158,16912957555),(159,842274297670328455),(161,106115422830706),(162,16980123805),(163,16980386000),(164,131954281414768),(165,16980345011),(166,8892344075502839111824),(169,9335065930524633211074),(170,106115422879901),(173,15033663632),(176,166029410254886),(179,931039112868091517959456620582),(182,123617129618052973334986786),(184,97863179329587),(185,136349643374657),(186,864776900161126534),(190,16980385987),(191,8302030246898474434674),(192,1013428677843820689),(194,138555109621880),(199,851278746333962378),(200,139103389196443),(202,931042135182645058132087799873),(215,139102986444914),(217,122058274218099),(218,123708078497937),(220,8302034753247283642521),(222,4665484103397062123594149892841494),(224,123708078817436),(231,122060287959235),(235,123709958062237),(236,15033630864),(237,13020692636),(240,105565599793216),(243,126456723275878),(244,138552827338838),(245,106115422896285),(247,8486511180284925698087),(249,9187491977934084259955),(251,74962256325246109491986630),(253,10201727041),(255,8191349782456284315798),(256,14430134386),(257,105565599309882),(258,118211527385202),(261,134154512908402),(262,1099002567986659442),(268,134705409843314),(269,8523395679932774531207),(271,122059885224090),(273,923349533773119624),(274,121510599205058),(278,121509458231453),(280,138550948593688),(281,14295916658),(284,118761685311602),(285,963886882650996851),(287,118211057238130),(288,15436898419),(290,15033663640),(291,1013428127685329041),(292,1292558934397468686),(293,12886179984),(294,15168323698),(295,13208332681419566800943),(297,131955691233424),(299,1139534413803233425),(300,999917329071677587),(304,1139540463198052466),(305,127558852591730),(308,15168364658),(310,8523373160834388213874),(311,102816351076506),(312,123157785501792),(314,102264782872600),(317,129755929460851),(318,120960709116018),(320,12953542840),(321,12550750362),(323,842273747041992818),(324,139102986150002),(325,2029367048981885141006),(327,1035945574924869696),(329,9335151509363584729282),(337,9150548933144977547322),(338,120960708993171),(340,1013431425616593053),(342,139100771704989),(352,15101214925),(356,999920077314154653),(366,10470228112),(375,1013431426757615810),(377,1135033562417520711),(378,138548935098393),(383,131951865561200),(384,9150688561780017922200),(399,931007081019835655304376189044),(406,16175087821),(410,1639378441399271468),(414,139104597319885),(415,12550619182),(417,999917328266371207),(418,8302034746649475563673),(424,12953551027),(425,15033966736),(426,1013431974969417873),(438,119311240405195),(448,138553498763388),(451,126454307012633),(455,117659959230487),(462,138554572169328),(464,12953297049),(466,132506990543024),(475,138555109081203),(476,138548666589208),(510,1013426478418247825),(513,1139535515060101308),(515,1139534415682797725),(516,1139532765609566362),(518,126456722931809),(519,12322934004627232448526),(520,8302034751046850683025),(521,3449143),(524,3547439),(527,122060556353675),(534,299601136580997818180438376462),(540,31133049948863736691679246),(541,2548015),(542,12886179992),(543,9335065930524431892674),(544,3547447),(545,657604719695413264),(546,138550948528144),(547,8302034738949739716753),(548,999917878962176135),(549,1121528264047395016),(551,138551351279740),(552,1949911),(553,13087801369),(554,9298276032309361516649),(555,1013431976446206097),(562,8486322008206566809616),(568,31131869222130632009891854),(569,122058878435484),(574,4169450606598088638534),(575,138554572750960),(576,122060287795286),(579,126458870825062),(580,15101173914),(582,138553499009120),(584,9298239982621621100591),(585,11142297321521979711530),(587,7969898747490334834833),(593,8302030247998388715677),(595,3416435),(596,1139531662541144217),(597,999920077112828061),(599,1896081971361808440),(605,1818799),(607,16913031354),(658,8264983604474263158880),(663,968380582781444234),(681,7674552679528794251400),(729,3449209),(731,977399330331181209),(732,3383599),(735,8302034751048058945681),(747,123709823795354),(748,123709823664282),(751,3514721),(757,1134987379708313724),(758,864771402066083904),(759,1008886590141939808),(762,14899970243),(763,3449175),(771,15973753047),(774,122060220686486),(776,3383631),(780,16980517084),(781,16980123832),(782,1035930179346415643),(784,12550873242),(792,999917328333758611),(794,16980476124),(802,3449191),(806,1013429227600052418),(810,123709890822338),(813,1581232),(816,123709958062285),(819,123709958095049),(824,139104597319868),(826,1013431976714674321),(829,1013429226861772953),(837,12953551001),(839,1657386792527921249),(846,139101174431901),(857,1974494),(859,1892574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2575554,get4 s2575554 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2575554 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x18614e8319052d 0x84c24480930701 0xc6414c81f103ca 0x18412d829d0b06) (w 0x18413285eb07da 0x272010c3ed0042 0x13dc26d8061804a 0x24e28780cb019a)) (q (w 0x4f405683ed053a 0x22417a83b88173 0x2bc2f580b9017b 0xfb409e8021015a) (w 0x143a010c13d00d2 0x15b409e80ad019e 0x3a034c3ed00ae 0x7205cc10f027e))) (q (q (w 0x7603282650116 0x4f2032c6210279 0x59405c808b84de 0xfb42c1806502c6) (w 0x1a4002808d027a 0x7600e85ea800b 0x74087808b0339 0x1a409e8319000a)) (q (w 0x1a419f83ed022a 0xa0c09e4005827a 0x11243268380803b 0xfb410985830632) (w 0x2b405782e10bd6 0xfb410a813d003a 0x9ec359838a803b 0xbd2032c319003a)))) (q (q (q (w 0x1a609e83ed015a 0xe0403481b909ed 0x30411582c905ce 0x4f400e827b07da) (w 0xa6200ec0650632 0x96c0f281f1012a 0x160c00783190892 0x7409e810f07da)) (q (w 0x19342db807880cb 0xc64318858300ca 0x3a032c3ed027a 0x160c18c8631017a) (w 0xfb400e813d021e 0xc64318800f0126 0x7409e810f0b06 0xb9c09e80ad07da))) (q (q (w 0x86c22540698632 0x112416d81df0162 0xfb42c18631001e 0xc6400e813d021e) (w 0x902034c06500d2 0x194034832d0136 0x1e607b816080d3 0x38c17682c90a1d)) (q (w 0x1e421a85df063a 0x8f422883910b3e 0x166c1dc86b3073a 0x8403481f3057e) (w 0xac08180050a8a 0xfb42c183190216 0x1a6032801d027a 0x90419681670739))))) (q (q (q (q (w 0x1e632285b30672 0x44c19a816d0929 0x22e11e868f073e 0x145c1d6815907b2) (w 0x85c00285450b3a 0x10c42dc84990826 0x166c0328069076e 0x7ac1c0408d87da)) (q (w 0xa6c12a83b10262 0xcac046831f0112 0x1acc303839d03ee 0x1e42cf839103ea) (w 0x18c400780050042 0x43c1f685830632 0xedc03281df003a 0x10bc253813d00d2))) (q (q (w 0xf8203cc4310b66 0xd2c1ce859b0116 0x7d41a386b30c0e 0x3cc07b859f0722) (w 0x16e42d9849900f2 0x842ce85170862 0x42c01580050a8a 0x160c18c8631001e)) (q (w 0x85c00e810f07da 0x4f403483b700ca 0xd1c359835e80f3 0x3dc2cf839103ea) (w 0xac002854501e6 0xc64318800f0216 0x7408783ed0b06 0x4f4034806503be)))) (q (q (q (w 0xac081807902c2 0x1e600e813d0216 0x10b421883ad095d 0x84023816b023a) (w 0xac08180050a8a 0xedc09e801d0216 0xfb403c856d00d2 0x136c00983a48117)) (q (w 0x4640918491024a 0xf8425b8419008e 0xd1c1a4834b06d2 0x3dc2cf839103ea) (w 0x40c010808b01e6 0x18c4007810b0056 0x4f408785830632 0x5ac03281e3003a))) (q (q (w 0x142a280790ada 0x1603483b707da 0x74002836f0c0d 0x3c06d859a801f) (w 0x182007c3ed09b6 0x13dc2db80138112 0x84c1f6858301ae 0xbd2010c00f000a)) (q (w 0xee4030c5830072 0x3c010859b06aa 0xfb409e85830632 0x35c030859a801f) (w 0x13dc29781fe8043 0x17ac15282650042 0x43c2c18319001e 0x1400e8213027a)))))) (q (q (q (q (q (w 0x97c036400587da 0x139406984ca801f 0x114c274401d83f6 0x13e006804e8043) (w 0xf82032c6750c99 0x16c2d084ad08aa 0x9440b7826b0b3e 0x79414e826d046e)) (q (w 0x199c19183250b4a 0xbf40338675027a 0x34c2cd84db00c2 0x16442c1851701ae) (w 0x12a030c2f50032 0x1dc26d404b862a 0xbd406b80d30b36 0x12c03080698b06))) (q (q (w 0x7d4100829a80c3 0xc540ad406d8632 0x7c0fa80fe80ef 0x6d426b401f80da) (w 0xbfc06880cd0b2a 0x2140ff406d8a16 0x22e0bf832280f3 0xa1a00cc01900b5)) (q (w 0x22c193405b815a 0xc54333408b8572 0x24e0be80ec811b 0x41204ac17d087d) (w 0x534125409b82fa 0x3742cd40af802e 0xe842b640b18ada 0x35c06e838109ee)))) (q (q (q (w 0x2f618a80b98b36 0x88a060c20105c9 0xae433040c5804a 0x2e418b806909ee) (w 0x3861d0838081bf 0x38418b82470689 0x2e2070c0df0b06 0x10442cd40b9862e)) (q (w 0x3842b6844f01ba 0x2e403484f70b6e 0x166a070c58301be 0x33406d850f03ae) (w 0x13dc2db80e109b6 0x160c06f80b900d2 0x165422384f080d3 0x3940a480dd01aa))) (q (q (w 0x23a05cc5670af6 0xc6430681cf0572 0x37e0be84be811f 0x3862fa830708e5) (w 0x6ba071c4990731 0xc1c14440e585f6 0xc6056803081cf 0x402076c1830365)) (q (w 0x13b2079c31b01ae 0x34c26740438086 0x9f4201826881eb 0x3b424681b1060e) (w 0x153a076c3190306 0x3e607980ed02aa 0xbc003800d011d 0x3e602b80f9011f))))) (q (q (q (q (w 0x2ea047c057011d 0x1560d6803d00aa 0x149402a80230bdd 0x188434e80048047) (w 0x10ec0ae4055815a 0x164c0f780fb8926 0x1540a18103003e 0x3a42cc816f0046)) (q (w 0x23c03d812300ae 0x153a00fc0430056 0x3e4047801f01da 0x27c07980570012) (w 0xc6415a8456803f 0xc6403283228047 0x8c06585030caa 0x3cc021801f048a))) (q (q (w 0x76417e82dc803f 0x1413e4023803e 0xc94326821d02a6 0x76407a80230646) (w 0xc640798043003e 0xc6415c81d6803f 0x10e1f6850e8047 0x1202ac3190115)) (q (w 0x8c05a805505f6 0xc6400f82b90646 0x8e00f82b90302 0x123202ac3a1003d) (w 0x15430d807d01a2 0xa0400f817b0046 0x7200fc01f02f6 0x1c15c864d0066)))) (q (q (q (w 0x8e00f80c30472 0x28c00b80c50b6d 0x1c00f827d0046 0x28a011c1290472) (w 0x8c251822d057a 0x1c00f80c30472 0x4241a1822c8047 0x1c00f83190146)) (q (w 0xcc17783268067 0xc92019c0070632 0xb2202ac0330632 0x6cc00f81090632) (w 0x8c00383190b6e 0x15405181090066 0x28c00b8013003e 0x164a011c01f00aa))) (q (q (w 0x80c2a74033881a 0xae4154832280ab 0xc6400e80170496 0x8c1048007003e) (w 0x28c017843c80cb 0x1c00f8065004a 0x10f4017801c804b 0x196003801f003b)) (q (w 0x19404482b90139 0x4c0514025804a 0x4e012801f002e 0xacc18c836d0955) (w 0x4240118007044a 0x7c01280a30026 0x1940d9827c80cb 0x4c11282b306da))))))) (q (q (q (q (q (q (w 0x8c01280a30212 0x4e00f8319000e 0x994053805f00d1 0x4240518319010a) (w 0x2c0174023803e 0x17e06784fc804b 0xae400980290131 0x110c06c85ec8053)) (q (w 0x1a6048859480cb 0x7203dc1730ad5 0x7c051801d8042 0x120417e801a8043) (w 0x7c18c82850186 0x3f200dc0210572 0x860d983f100be 0xfbc01180ab00e9))) (q (q (w 0x84061801b00aa 0x6e009801f0632 0x9c10280350aa5 0x87c03c822d00ea) (w 0x2b410080c1047e 0x42405180130632 0x6c00f804f002e 0x1cc0d380ba8047)) (q (w 0xd60cc801a804f 0x8c01a81ab0009 0x6c00f81090152 0x9a011c01b021e) (w 0x4c0118075014a 0x7c08480a30036 0x79409c800e8047 0x294042806f092e)))) (q (q (q (w 0xf401f80750b6e 0x42400b804f0046 0x6c009801f0146 0x120412c85be801f) (w 0x5e15c8319050a 0x120400b841102e9 0x4c00f8319050a 0xc9a00bc00f0572)) (q (w 0x5c12580650052 0x4c00f83190572 0x3c00f801d001e 0x30c00780250027) (w 0xe41254017803e 0x4c005800f002e 0x5c2007c01f0036 0x3dc127815f0262))) (q (q (w 0x12404b82708027 0x28c1f683f10096 0x6e1838506802f 0x91407380310919) (w 0xc5406b80170146 0x139418a810c802f 0x514122401d802e 0xee400fc01d062a)) (q (w 0xc41184023802e 0x7418a8023048a 0x15200bc017003e 0xfb41f880bd055a) (w 0xc5400b80150212 0x7e096865a803b 0x9600e802380ee 0x92013c3a1002d))))) (q (q (q (q (w 0x5c00a801d0742 0x39c061401d862a 0xfbc02a4025803a 0x82a012c025017a) (w 0x4ec075828305be 0x5c00a810b003a 0x8c00a401d804a 0x7200ac01d002e)) (q (w 0x5618a8015004e 0x5435940178976 0x8e00a86b6803b 0xb2012c0170055) (w 0x9e00a80af04a2 0xbc1fe808d01e1 0xa600a831104ae 0x135200dc2fb0035))) (q (q (w 0xb62c984ef04ae 0x702017c0150171 0xc600a80e101de 0x126420083c10329) (w 0x1174308837d0b66 0xa2201ac22f08fa 0x123406180cf0036 0x6e00a80dd0042)) (q (w 0x642016c02d0269 0x25401ec33d0432 0xc4203825303ca 0x37c2228147011a) (w 0x5401080c305fa 0xb8c1078034807f 0x1ec119834d03da 0x1ac014802f046e)))) (q (q (q (w 0xbf40078001028e 0x8c2014c0150186 0x9c01f8029088e 0xb401080c305fa) (w 0x35406e801b01be 0x6e00a802301b2 0x841f780e70161 0x5400d81e10a8e)) (q (w 0xb601e82c08053 0x98400c837d01c5 0xa7401681e504d6 0x2340188407046e) (w 0x841f7856d028e 0xbf40138567069a 0x144c2ae800f0002 0x8c2b2856b0a8e))) (q (q (w 0x54014801b03c2 0x6e1d084c08033 0x9d2010c30700b1 0x4f427e805d0196) (w 0x94403840278366 0x34c06584c909fa 0xa62a580b309c6 0xa2c06481890491)) (q (w 0x56a017c047005b 0x35c06d801f0036 0x4d418384a88037 0xac23884870c3a) (w 0x404080230036 0x28402b8009001e 0x6e0c6818b018e 0x164c00b84710055)))))) (q (q (q (q (q (w 0x31c0c5818d0036 0x3c00080810046 0xd4a00bc0570012 0xc1c0d7401b803e) (w 0x7e01181350a12 0x7c018c0f7005d 0x3c000808101a2 0xac00b80570012)) (q (w 0xba00fc3f10036 0x6c015801f03de 0x40048081002e 0x5e0118057001e) (w 0x25a00dc0310269 0x5c2a7803b0742 0x5bc03f8062802f 0x42ab84e30546))) (q (q (w 0x63c1b3820c803f 0xa4c119841f05c6 0x199c18082d10ce2 0x5417d85d90646) (w 0xc601b8016805f 0x9e00a83f1004d 0xbcc00d834d003d 0x28409a847f030a)) (q (w 0x404080ef01ca 0x3c00180570012 0x7e0138023002e 0xbc03e80cb0461) (w 0xc0078017003e 0x6c0de401f804e 0xc8c050847f053a 0x20417e80ef01ca)))) (q (q (q (w 0x3c02b80090002 0x7c0da80270046 0x132200dc015002e 0x1872013c551008a) (w 0xbe0c5818d08e2 0x119407b80cd0a11 0x1b4013802f005a 0x7c0da80470036)) (q (w 0x8c00b80310056 0x2400780010102 0x184118401b80ae 0x2cc014809307de) (w 0x6c02b8009002e 0xb9a00bc01701be 0x54175401b802a 0x9e00a8408803f))) (q (q (w 0x19a008c0150021 0x541644029802a 0x60078000802b 0x113c06c802909b5) (w 0x1bc11d40298b06 0xc1c01380bf04f2 0xc00b8018804f 0xa00bc1a10007)) (q (w 0x43c00140198352 0xb605680028057 0xa017c1a30005 0x6ac00140318336) (w 0xde3108002806b 0xa01dc1170005 0x50c00140398072 0xfe0f58002807b))))) (q (q (q (q (w 0xa022c0490005 0x16c0014015802a 0xbdc11985d68007 0x12e00b868a8093) (w 0x2da027c0390381 0x167c2b6845502d6 0x7a41f6839d0a8a 0x9a002c005076e)) (q (w 0xa40584027806a 0x441dc40298ada 0xfb403080b1089e 0x5c01b81be806b) (w 0xd60048035006f 0x1864029831100b1 0xa40024035806a 0x9401a803707da))) (q (q (w 0x18d41b58030800b 0x8400d80190296 0x4c1464005800a 0x6601680268027) (w 0x26c00dc0390879 0xbc1a84021808a 0x6d426d4027807e 0x64051402989ee)) (q (w 0x6600780210212 0x8602283ed0701 0x32c06683ed0051 0x1401680210086) (w 0x76a010c0450046 0x840118005005a 0x15c1f680b0800b 0x1402b8019009e)))) (q (q (q (w 0x6600d80a2800b 0x3ea00dc38709dd 0x6fc091810302d2 0x1400b865b007a) (w 0x2407b800f071e 0x6c012801900ae 0x5e00c8023004e 0x4a00ac3050029)) (q (w 0x1104009c5f70c8a 0xa3c207846308ba 0x40078025008e 0x404080330ac2) (w 0x1a2007c0090046 0x3e0078019803a 0x46c21884130025 0x94000804703da))) (q (q (w 0x240008081024e 0xcc00780dd03de 0x3e00c80250046 0x1404180870075) (w 0xc015804d002e 0x79a001c017000a 0x98c023812b0872 0x81c0fe823707fa)) (q (w 0x12433d81e50082 0x4012802d002a 0xc00780110012 0x12c00280c3002e) (w 0xe0ea8001802e 0x2002c0070001 0x2c000400783a6 0x2e00680008013)))))))) (q (q (w 0x142006c1d10001 0x14003801f005a 0x1600680090016 0x5f42c183ed0499) (w 0x1400180070002 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h39 h55 h59 h61 h79 h90 h95 h109 h117 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575554 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1828 98),(R (R Z3224 u125 125) u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨(R u15 Z531 15),(R u98 Z2160 98),Z3764,(R u15 Z531 15)⟩,⟨(R u18 Z981 18),(R u109 Z2362 109),Z3947,(R u18 Z981 18)⟩,⟨Z1439,Z2768,Z4101,Z1439⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1937 98),Z3465,(R u65 Z129 65)⟩,⟨Z618,Z2228,Z3830,Z618⟩,⟨(R Z1181 u95 95),(R Z2482 u128 128),Z4021,(R Z1181 u95 95)⟩,⟨(R u90 Z1527 90),(R Z2906 u128 128),Z4164,(R u90 Z1527 90)⟩⟩,⟨⟨Z300,(R u39 Z2021 39),Z3579,Z300⟩,⟨(R Z721 u80 80),Z2261,Z3895,(R Z721 u80 80)⟩,⟨Z1277,(R (R Z2620 u55 55) u59 59),Z4046,Z1277⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z2965,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z443 65),(R u109 Z2096 109),Z3686,(R u65 Z443 65)⟩,⟨(R u16 Z789 16),(R u109 Z2320 109),Z3923,(R u16 Z789 16)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u117 Z2727 117),Z4070,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1736 98),(R (R Z3096 u59 59) u64 64),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1838 98),(R u127 Z3260 127),(R u65 Z28 65)⟩,⟨Z547,(R (R Z2193 u47 47) u59 59),Z3784,Z547⟩,⟨(R Z1048 u53 53),Z2367,Z3955,(R Z1048 u53 53)⟩,⟨(R u61 Z1465 61),(R u117 Z2787 117),Z4118,(R u61 Z1465 61)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1944 98),Z3496,(R (R Z190 u66 66) u84 84)⟩,⟨Z652,Z2235,Z3849,Z652⟩,⟨Z1192,(R (R Z2487 u80 80) u128 128),Z4028,Z1192⟩,⟨(R u90 Z1533 90),Z2912,(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨(R u16 Z361 16),Z2053,Z3620,(R u16 Z361 16)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2267,Z3902,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z2646 u123 123),Z4051,(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2994,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z450 65),Z2114,Z3716,(R u65 Z450 65)⟩,⟨(R u16 Z796 16),(R (R u109 Z2327 109) u125 125),Z3927,(R u16 Z796 16)⟩,⟨Z1394,(R u117 Z2733 117),Z4076,Z1394⟩,⟨(R u39 Z1751 39),(R (R Z3120 u123 123) u128 128),(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1877 u45 45) u53 53),Z3328,(R u1 Z99 1)⟩,⟨(R Z564 u79 79),Z2198,Z3792,(R Z564 u79 79)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2371,Z3981,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1481,(R u127 (R u117 Z2843 117) 127),Z4123,Z1481⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3539,(R u65 Z231 65)⟩,⟨(R u109 Z664 109),Z2252,Z3861,(R u109 Z664 109)⟩,⟨Z1235,(R (R Z2538 u81 81) u114 114),Z4033,Z1235⟩,⟨Z1542,(R Z2936 u59 59),Z1542,Z1542⟩⟩,⟨⟨Z395,Z2057,Z3639,Z395⟩,⟨(R u16 (R u15 Z781 15) 16),Z2273,Z3907,(R u16 (R u15 Z781 15) 16)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2656,Z4059,(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u90 Z3001 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z489,(R u34 Z2128 34),Z3724,Z489⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2343,Z3936,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R u90 Z1421 90),(R u117 Z2745 117),Z4082,(R u90 Z1421 90)⟩,⟨Z1781,(R u63 (R u61 Z3137 61) 63),Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z1910 34),Z3339,(R u65 Z125 65)⟩,⟨(R Z613 u80 80),(R Z2221 u123 123),Z3826,(R Z613 u80 80)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u127 (R u109 Z2420 109) 127),Z4017,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2880 u55 55) u64 64),Z4139,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z238 65),(R u39 Z2013 39),Z3572,(R u65 Z238 65)⟩,⟨Z715,Z2256,Z3866,Z715⟩,⟨(R u90 Z1267 90),Z2594,Z4037,(R u90 Z1267 90)⟩,⟨Z1643,(R (R Z2960 u123 123) u125 125),Z1643,Z1643⟩⟩,⟨⟨(R Z404 u80 80),(R Z2089 u45 45),Z3670,(R Z404 u80 80)⟩,⟨(R u16 (R u15 Z785 15) 16),(R u109 Z2307 109),Z3915,(R u16 (R u15 Z785 15) 16)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2690,Z4064,(R (R Z1363 u31 31) u59 59)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3086,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z516,(R u98 Z2152 98),Z3760,Z516⟩,⟨Z962,(R u109 Z2357 109),Z3943,Z962⟩,⟨Z1430,(R (R u117 Z2751 117) u125 125),Z4095,Z1430⟩,⟨(R Z1795 u103 103),Z3194,(R Z1795 u103 103),(R Z1795 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1829 98),(R (R Z3225 u125 125) u128 128),(R u65 Z24 65)⟩,⟨Z541,(R u98 Z2163 98),Z3765,Z541⟩,⟨Z1023,(R u109 Z2363 109),Z3948,Z1023⟩,⟨Z1447,(R Z2778 u53 53),Z4102,Z1447⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1938 98),Z3467,(R u65 Z130 65)⟩,⟨(R u15 Z621 15),Z2229,Z3831,(R u15 Z621 15)⟩,⟨Z1182,(R (R Z2484 u80 80) u128 128),Z4023,Z1182⟩,⟨Z1529,(R Z2907 u128 128),Z4166,Z1529⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z2028,Z3613,(R u39 (R u15 Z309 15) 39)⟩,⟨Z722,Z2262,Z3896,Z722⟩,⟨Z1280,(R Z2641 u123 123),Z4048,Z1280⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z2977,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R u109 Z2102 109),Z3688,(R u65 Z446 65)⟩,⟨(R u16 Z790 16),(R (R u109 Z2323 109) u125 125),Z3924,(R u16 Z790 16)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u117 Z2729 117),Z4071,(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),Z3117,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1839 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z30 65)⟩,⟨Z554,(R (R Z2195 u47 47) u59 59),Z3787,Z554⟩,⟨(R u117 Z1064 117),Z2368,Z3957,(R u117 Z1064 117)⟩,⟨(R u61 Z1466 61),(R (R Z2805 u86 86) u114 114),Z4120,(R u61 Z1466 61)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1948 98),Z3525,(R u1 Z207 1)⟩,⟨(R u109 Z653 109),Z2240,Z3854,(R u109 Z653 109)⟩,⟨Z1202,Z2488,Z4030,Z1202⟩,⟨Z1536,(R u61 Z2917 61),Z1536,Z1536⟩⟩,⟨⟨Z382,Z2054,Z3632,Z382⟩,⟨(R u16 (R u15 Z778 15) 16),Z2268,Z3903,(R u16 (R u15 Z778 15) 16)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2647,Z4052,(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u90 Z2995 90),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z452 65),Z2117,Z3719,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R u109 Z2328 109) u125 125),Z3929,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1401,(R u117 Z2736 117),Z4077,Z1401⟩,⟨(R u39 Z1752 39),(R (R Z3122 u123 123) u128 128),(R u39 Z1752 39),(R u39 Z1752 39)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u117 (R u109 Z1886 109) 117),Z3333,(R u1 Z103 1)⟩,⟨(R u16 Z571 16),Z2207,Z3813,(R u16 Z571 16)⟩,⟨(R u18 Z1089 18),Z2381,Z3987,(R u18 Z1089 18)⟩,⟨Z1490,(R u127 (R u117 Z2847 117) 127),Z4135,Z1490⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3540,(R u65 Z232 65)⟩,⟨(R Z665 u79 79),Z2253,Z3862,(R Z665 u79 79)⟩,⟨Z1247,(R u34 (R u18 Z2551 18) 34),Z4034,Z1247⟩,⟨(R u90 Z1545 90),Z2946,(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨(R Z400 u80 80),(R Z2060 u103 103),Z3661,(R Z400 u80 80)⟩,⟨(R u16 (R u15 Z782 15) 16),(R u109 Z2303 109),Z3909,(R u16 (R u15 Z782 15) 16)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2678,Z4061,(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3003,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u90 Z497 90),(R u98 Z2145 98),Z3745,(R u90 Z497 90)⟩,⟨Z917,Z2345,Z3937,Z917⟩,⟨(R u90 Z1423 90),(R (R u117 Z2747 117) u125 125),Z4085,(R u90 Z1423 90)⟩,⟨Z1782,Z3177,Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z1916 34),Z3460,(R u65 Z126 65)⟩,⟨(R Z614 u80 80),(R Z2222 u123 123),Z3827,(R Z614 u80 80)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2435,Z4018,(R (R Z1154 u31 31) u55 55)⟩,⟨(R Z1498 u125 125),(R (R Z2881 u55 55) u64 64),Z4140,(R Z1498 u125 125)⟩⟩,⟨⟨(R u65 Z239 65),(R u39 Z2014 39),Z3575,(R u65 Z239 65)⟩,⟨(R Z718 u80 80),Z2257,Z3874,(R Z718 u80 80)⟩,⟨(R u90 Z1268 90),(R (R Z2615 u55 55) u59 59),Z4039,(R u90 Z1268 90)⟩,⟨(R (R Z1653 u80 80) u95 95),(R (R Z2961 u123 123) u125 125),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩⟩,⟨⟨(R u1 Z421 1),(R u109 Z2091 109),Z3680,(R u1 Z421 1)⟩,⟨(R u16 (R u15 Z786 15) 16),(R u109 Z2309 109),Z3917,(R u16 (R u15 Z786 15) 16)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2696 u84 84) u114 114),Z4065,(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1730 98),(R (R Z3092 u59 59) u64 64),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z2154 98),Z3761,(R u15 Z518 15)⟩,⟨Z963,(R u109 Z2358 109),Z3944,Z963⟩,⟨(R u90 Z1432 90),(R (R u117 Z2752 117) u125 125),Z4096,(R u90 Z1432 90)⟩,⟨Z1799,(R Z3203 u64 64),Z1799,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1836 98),(R (R Z3226 u125 125) u128 128),(R u65 Z25 65)⟩,⟨Z542,Z2170,Z3773,Z542⟩,⟨Z1025,(R u109 Z2364 109),Z3950,Z1025⟩,⟨(R u61 Z1454 61),(R u117 Z2781 117),Z4115,(R u61 Z1454 61)⟩⟩,⟨⟨Z172,(R u98 Z1942 98),Z3488,Z172⟩,⟨Z650,Z2230,Z3832,Z650⟩,⟨Z1190,(R (R Z2485 u80 80) u128 128),Z4025,Z1190⟩,⟨Z1530,(R Z2909 u128 128),Z4167,Z1530⟩⟩,⟨⟨(R u39 Z310 39),Z2051,Z3614,(R u39 Z310 39)⟩,⟨(R Z723 u80 80),Z2265,Z3900,(R Z723 u80 80)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z2642 u123 123),Z4049,(R u90 (R u82 Z1316 82) 90)⟩,⟨Z1659,(R Z2990 u26 26),Z1659,Z1659⟩⟩,⟨⟨(R u65 Z447 65),(R u109 Z2103 109),Z3703,(R u65 Z447 65)⟩,⟨(R u16 Z791 16),(R (R u109 Z2325 109) u125 125),Z3925,(R u16 Z791 16)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u117 Z2730 117),Z4073,(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3118 u123 123) u128 128),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1840 98),Z3317,(R u65 Z32 65)⟩,⟨Z558,(R (R Z2196 u47 47) u59 59),Z3789,Z558⟩,⟨(R u117 Z1065 117),Z2369,Z3958,(R u117 Z1065 117)⟩,⟨(R u61 Z1467 61),(R u127 (R u117 Z2834 117) 127),Z4121,(R u61 Z1467 61)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1950 98),Z3536,(R u1 Z213 1)⟩,⟨(R u109 Z654 109),Z2242,Z3858,(R u109 Z654 109)⟩,⟨Z1216,(R Z2513 u53 53),Z4031,Z1216⟩,⟨(R u90 Z1538 90),(R u61 Z2919 61),(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨Z383,Z2055,Z3635,Z383⟩,⟨(R u16 (R u15 Z779 15) 16),Z2269,Z3904,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2652,Z4054,(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2997,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z455,(R u34 Z2122 34),Z3721,Z455⟩,⟨(R u18 (R u1 Z840 1) 18),Z2329,Z3931,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1403,(R u117 Z2738 117),Z4078,Z1403⟩,⟨(R u39 Z1763 39),(R u63 (R u61 Z3125 61) 63),(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u117 (R u109 Z1898 109) 117),Z3335,(R u65 Z117 65)⟩,⟨Z607,(R Z2217 u123 123),Z3817,Z607⟩,⟨Z1129,(R u127 (R u109 Z2411 109) 127),Z3995,Z1129⟩,⟨(R (R Z1495 u95 95) u125 125),(R u127 Z2850 127),Z4137,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3542,(R u65 Z233 65)⟩,⟨Z671,Z2254,Z3863,Z671⟩,⟨(R u90 Z1262 90),(R u34 (R u18 Z2560 18) 34),Z4035,(R u90 Z1262 90)⟩,⟨(R u16 Z1623 16),Z2948,(R u16 Z1623 16),(R u16 Z1623 16)⟩⟩,⟨⟨(R Z401 u80 80),Z2064,Z3665,(R Z401 u80 80)⟩,⟨(R u16 (R u15 Z783 15) 16),(R u109 Z2304 109),Z3912,(R u16 (R u15 Z783 15) 16)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2679,Z4062,(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u90 Z3004 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z498,(R u98 Z2148 98),Z3756,Z498⟩,⟨Z926,(R Z2354 u45 45),Z3938,Z926⟩,⟨(R u90 Z1424 90),(R (R u117 Z2748 117) u125 125),Z4086,(R u90 Z1424 90)⟩,⟨Z1792,(R u61 Z3183 61),Z1792,Z1792⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1932 98),Z3463,(R u65 Z127 65)⟩,⟨(R Z616 u80 80),Z2223,Z3828,(R Z616 u80 80)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2456 u47 47) u64 64),Z4019,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),Z4151,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z275,(R u39 Z2019 39),Z3577,Z275⟩,⟨(R Z719 u80 80),Z2258,Z3875,(R Z719 u80 80)⟩,⟨Z1273,(R (R Z2616 u55 55) u59 59),Z4041,Z1273⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z2963 u125 125),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z426 1),Z2093,Z3683,(R u1 Z426 1)⟩,⟨(R u16 (R u15 Z787 15) 16),(R u109 Z2313 109),Z3918,(R u16 (R u15 Z787 15) 16)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2697 u84 84) u114 114),Z4066,(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1731 98),(R (R Z3093 u59 59) u64 64),(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R u15 Z519 15),(R u98 Z2157 98),Z3762,(R u15 Z519 15)⟩,⟨(R (R Z964 u81 81) u84 84),(R u109 Z2359 109),Z3945,(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 Z1433 90),Z2753,Z4098,(R u90 Z1433 90)⟩,⟨(R u98 Z1826 98),Z3220,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z1837 98),(R (R Z3227 u125 125) u128 128),(R u65 Z27 65)⟩,⟨Z546,(R (R Z2191 u47 47) u59 59),Z3774,Z546⟩,⟨Z1037,(R u109 Z2365 109),Z3952,Z1037⟩,⟨(R u61 Z1456 61),(R u117 Z2782 117),Z4116,(R u61 Z1456 61)⟩⟩,⟨⟨Z185,(R u98 Z1943 98),Z3495,Z185⟩,⟨(R u109 Z651 109),Z2233,Z3835,(R u109 Z651 109)⟩,⟨Z1191,(R (R Z2486 u80 80) u128 128),Z4026,Z1191⟩,⟨(R u90 Z1532 90),(R Z2910 u128 128),(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z2052,Z3616,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u16 (R u15 Z726 15) 16),Z2266,Z3901,(R u16 (R u15 Z726 15) 16)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z2645 u123 123),Z4050,(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2992,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z449 65),(R u109 Z2109 109),Z3706,(R u65 Z449 65)⟩,⟨(R u16 Z793 16),(R (R u109 Z2326 109) u125 125),Z3926,(R u16 Z793 16)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u117 Z2732 117),Z4075,(R (R Z1393 u95 95) u123 123)⟩,⟨Z1746,(R (R Z3119 u123 123) u128 128),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1852,Z3327,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z559 u79 79),Z2197,Z3791,(R Z559 u79 79)⟩,⟨(R u117 Z1069 117),Z2370,Z3960,(R u117 Z1069 117)⟩,⟨Z1479,(R u127 Z2837 127),Z4122,Z1479⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3538,(R u65 Z226 65)⟩,⟨(R u109 Z663 109),Z2250,Z3860,(R u109 Z663 109)⟩,⟨Z1228,(R u117 Z2525 117),Z4032,Z1228⟩,⟨(R u90 Z1539 90),Z2932,(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨Z391,Z2056,Z3637,Z391⟩,⟨(R u16 (R u15 Z780 15) 16),Z2271,Z3905,(R u16 (R u15 Z780 15) 16)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2653,Z4056,(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u90 Z2998 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z486,(R u34 Z2125 34),Z3722,Z486⟩,⟨(R u18 Z896 18),Z2341,Z3934,(R u18 Z896 18)⟩,⟨Z1404,(R u117 Z2742 117),Z4081,Z1404⟩,⟨Z1780,(R u63 (R u61 Z3128 61) 63),Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1905,Z3337,(R u65 Z118 65)⟩,⟨(R Z612 u80 80),(R Z2219 u123 123),Z3823,(R Z612 u80 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u127 Z2414 127),Z4015,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2859,Z4138,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),Z2011,Z3543,(R u65 Z237 65)⟩,⟨Z706,Z2255,Z3864,Z706⟩,⟨(R u90 Z1265 90),(R u34 (R u18 Z2561 18) 34),Z4036,(R u90 Z1265 90)⟩,⟨(R (R Z1628 u31 31) u64 64),(R (R Z2959 u123 123) u125 125),(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),Z2068,Z3668,(R Z403 u80 80)⟩,⟨(R u16 (R u15 Z784 15) 16),(R u109 Z2306 109),Z3914,(R u16 (R u15 Z784 15) 16)⟩,⟨Z1355,Z2681,Z4063,Z1355⟩,⟨(R u34 Z1723 34),(R u90 Z3010 90),(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨Z512,(R u98 Z2151 98),Z3758,Z512⟩,⟨Z935,(R u109 Z2356 109),Z3939,Z935⟩,⟨Z1426,(R (R u117 Z2750 117) u125 125),Z4091,Z1426⟩,⟨(R Z1794 u103 103),(R u61 Z3185 61),(R Z1794 u103 103),(R Z1794 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1936 98),Z3464,(R u65 Z128 65)⟩,⟨(R Z617 u80 80),Z2224,Z3829,(R Z617 u80 80)⟩,⟨Z1156,Z2472,Z4020,Z1156⟩,⟨Z1500,(R (R Z2884 u55 55) u64 64),Z4157,Z1500⟩⟩,⟨⟨Z288,(R u39 Z2020 39),Z3578,Z288⟩,⟨(R Z720 u80 80),Z2259,Z3881,(R Z720 u80 80)⟩,⟨Z1274,(R (R Z2619 u55 55) u59 59),Z4044,Z1274⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2964 u123 123) u125 125),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z2094,Z3684,(R u65 Z441 65)⟩,⟨(R u16 Z788 16),(R u109 Z2315 109),Z3922,(R u16 Z788 16)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2699 u84 84) u114 114),Z4068,(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1735 98),(R (R Z3094 u59 59) u64 64),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z522,(R u98 Z2158 98),Z3763,Z522⟩,⟨(R (R Z966 u81 81) u84 84),(R u109 Z2361 109),Z3946,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 Z1436 90),Z2767,Z4099,(R u90 Z1436 90)⟩,⟨(R u98 Z1827 98),Z3223,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
