import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 113262180548666) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1466419) (lf 136904298930377) (lf 3293443)) (node (node (lf 113809185431691) (lf 15369764960) (lf 113809185431691) (lf 113809185431691)) (lf 68723570860061) (lf 9298167940976408625308) (lf 3162443)) (node (lf 48929945346057) (lf 120410416455883) (lf 59930565173291) (lf 3375485)) (node (lf 1876141) (lf 133605092909203) (lf 134156727894226) (lf 133051376877596))) (node (node (node (lf 4765048839) (lf 14630469699) (lf 4765048839) (lf 4765048839)) (lf 6863008549520194945170) (lf 12765570287405265141786) (lf 3227925)) (node (node (lf 1812127763) (lf 16644874360) (lf 1812127763) (lf 1812127763)) (lf 1679561) (lf 1843416) (lf 3359067)) (node (lf 10537361555) (lf 7315628109) (lf 1941613) (lf 102264245534736)) (node (lf 7046766601) (lf 16443449557) (lf 112434676557187076642734132) (lf 14631067738))) (node (node (node (lf 110511187435657) (lf 16913031292) (lf 110511187435657) (lf 110511187435657)) (lf 170427993702422) (lf 51133398294557) (lf 3522857)) (node (node (lf 46731190542357) (lf 138554706460786) (lf 46731190542357) (lf 46731190542357)) (lf 98531217785703672605851654) (lf 1908965) (lf 3359079)) (node (lf 121506572230805) (lf 113813011087502) (lf 139104127393965) (lf 10939990040)) (node (lf 6862972516324592599178) (lf 972895731106496662) (lf 1693423836756607080) (lf 102266258800686))) (node (node (node (lf 13624369291) (lf 126458199326806) (lf 13624369291) (lf 13624369291)) (lf 33539064422427) (lf 139103053766869) (lf 3359035)) (node (lf 10268893331) (lf 598025) (lf 1044962122311188646) (lf 3391859)) (node (lf 53328528744465) (lf 1728595) (lf 70926084186217) (lf 10469269532)) (node (lf 166029410222094) (lf 53332287234073) (lf 139104597410012) (lf 12214362166)))) (node (node (node (node (lf 1597575) (lf 12483076154) (lf 1597575) (lf 1597575)) (lf 32439284424723) (lf 9150593986187843240136) (lf 3416479)) (node (node (lf 13892722831) (lf 133055940280416) (lf 13892722831) (lf 13892722831)) (lf 581699) (lf 6376087639) (lf 3457359)) (node (lf 10268893333) (lf 129207314800843) (lf 1630362445917470762) (lf 3359103)) (node (lf 30239724216359) (lf 8929206032956583854226) (lf 1099011914909499570) (lf 11678277678))) (node (node (node (lf 10134610055) (lf 1597541) (lf 10134610055) (lf 10134610055)) (lf 1482805) (lf 120410684874907) (lf 3375385)) (node (node (lf 5570256915) (lf 131956831289446) (lf 5570256915) (lf 5570256915)) (lf 1876173) (lf 106993846205060452603936802) (lf 3490139)) (node (lf 102814874558611) (lf 14832738445) (lf 68726792478765) (lf 117657408552976)) (node (lf 58827026571307) (lf 48934106488855) (lf 139104664576213) (lf 1876131))) (node (node (node (lf 1812062219) (lf 13825253454) (lf 1812062219) (lf 1812062219)) (lf 100617260679318) (lf 68725987057749) (lf 3457327)) (node (lf 99516339658901) (lf 118210990497927) (lf 57731273482279) (lf 3228009)) (node (lf 120956816408716) (lf 6510207049) (lf 1974507) (lf 13087473688)) (node (lf 7315234859) (lf 53332287348821) (lf 16712016089) (lf 117659421818926))) (node (node (node (lf 95118293082253) (lf 136353804124246) (lf 95118293082253) (lf 95118293082253)) (lf 1414163272302936090) (lf 139103322218709) (lf 3506491)) (node (lf 14429659287) (lf 13490512009) (lf 62129454243881) (lf 3309941)) (node (lf 352291) (lf 63228026216531) (lf 1990771) (lf 102265050841116)) (node (lf 1433743) (lf 123709622509781) (lf 139104597410012) (lf 119858981978166)))) (node (node (node (node (lf 1335443) (lf 131953878499386) (lf 1335443) (lf 1335443)) (lf 92487031301390908245950482) (lf 9150593986187843141784) (lf 3547567)) (node (node (lf 13892706439) (lf 15436914790) (lf 13892706439) (lf 13892706439)) (lf 1630403) (lf 6510321753) (lf 3293523)) (node (lf 1269787) (lf 8043708269824413548682) (lf 15906726091) (lf 3473791)) (node (lf 56628540203047) (lf 7852433491) (lf 66528306159701) (lf 12483584058))) (node (node (node (lf 13355901063) (lf 15704342595) (lf 13355901063) (lf 13355901063)) (lf 11363716799950764785684) (lf 120960977551514) (lf 3178785)) (node (node (lf 10403111059) (lf 131957099724906) (lf 10403111059) (lf 10403111059)) (lf 47834058006599) (lf 8634112179769926238370) (lf 3375457)) (node (lf 14698111123) (lf 5302214727) (lf 139104396091627) (lf 15369109520)) (node (lf 58827026554891) (lf 12617996333166656798742) (lf 139104664330421) (lf 15704809578))) (node (node (node (lf 5033517067) (lf 131955220676686) (lf 5033517067) (lf 5033517067)) (lf 16711606425) (lf 68725987057693) (lf 3309875)) (node (lf 30238247673875) (lf 7896134315035445444742) (lf 1612345848116068390) (lf 3539307)) (node (lf 10335993998) (lf 6510206993) (lf 1925351) (lf 123155503644696)) (node (lf 15906218155) (lf 66526963769431) (lf 70926889492573) (lf 15369355310))) (node (node (node (lf 1171471) (lf 15369715802) (lf 1171471) (lf 1171471)) (lf 12550815914) (lf 139103322218653) (lf 3178821)) (node (lf 118209782145171) (lf 1663051) (lf 66528037642281) (lf 3408249)) (node (lf 1400995) (lf 102157552558725185994768402) (lf 1666395641519816786) (lf 117658213859356)) (node (lf 11745468561) (lf 136904298930391) (lf 8658067569) (lf 126456051843126)))) (node (node (node (node (lf 2617319431) (lf 13825065027) (lf 2617319431) (lf 2617319431)) (lf 133603213615283) (lf 50033349713947) (lf 3490059)) (node (node (lf 2214731791) (lf 16108003440) (lf 2214731791) (lf 2214731791)) (lf 11953940565911115726914) (lf 106390194929471084095537184) (lf 3473751)) (node (lf 50029725442059) (lf 630859) (lf 15772442795) (lf 85771570872336)) (node (lf 127005875298439) (lf 14564368595) (lf 68727597867093) (lf 13825761358))) (node (node (node (lf 40133852274697) (lf 16241279043) (lf 40133852274697) (lf 40133852274697)) (lf 2007221) (lf 53332555817037) (lf 3309861)) (node (node (lf 14161240211) (lf 133057014022256) (lf 14161240211) (lf 14161240211)) (lf 47834057990151) (lf 860261) (lf 3162467)) (node (lf 120409073868947) (lf 12322848423038629232654) (lf 139104127639725) (lf 133050571571216)) (node (lf 129205167038635) (lf 118211661586583) (lf 9298276040562678857908) (lf 16241680498))) (node (node (node (lf 10403045515) (lf 119861129461846) (lf 10403045515) (lf 10403045515)) (lf 136351657132184) (lf 123709890978005) (lf 3424567)) (node (lf 47832447000599) (lf 598087) (lf 15504007367) (lf 3375473)) (node (lf 10335993998) (lf 7584096329) (lf 1892527) (lf 131951596797976)) (node (lf 1433647) (lf 66526963769429) (lf 14020102025498824900668) (lf 133052584837166))) (node (node (node (lf 43433863536651) (lf 133055537627226) (lf 43433863536651) (lf 43433863536651)) (lf 33539064504349) (lf 8265136760400524181660) (lf 3293509)) (node (lf 118209782145159) (lf 50033081278475) (lf 136904835915977) (lf 3506553)) (node (lf 10773348927599370633250) (lf 118211795902611) (lf 134706483716307) (lf 15369207836)) (node (lf 1974445) (lf 136903762043033) (lf 8657969249) (lf 136351656640566))))) (node (node (node (node (node (lf 1138823) (lf 117660227125306) (lf 1138823) (lf 1138823)) (lf 32439284441139) (lf 123709622395033) (lf 3318163)) (node (node (lf 9731956871) (lf 126458870415456) (lf 9731956871) (lf 9731956871)) (lf 68723570810909) (lf 6510338139) (lf 3342667)) (node (lf 10330573015638421454868) (lf 129206509478091) (lf 59930564976683) (lf 3391869)) (node (lf 1876149) (lf 133605361344659) (lf 134156727894194) (lf 136349911810076))) (node (node (node (lf 9597689991) (lf 14631329882) (lf 9597689991) (lf 9597689991)) (lf 8929061901273753084066) (lf 121510733439179) (lf 3277077)) (node (node (lf 3422740499) (lf 16912449637) (lf 3422740499) (lf 3422740499)) (lf 1745097) (lf 15101296856) (lf 3391835)) (node (lf 10537361547) (lf 14832738507) (lf 68727060930667) (lf 9664225296)) (node (lf 1333122667058085896) (lf 16443482325) (lf 139104933028083) (lf 15033172003))) (node (node (node (lf 109960827576454) (lf 117661569302606) (lf 109960827576454) (lf 109960827576454)) (lf 170427993604118) (lf 68725718605901) (lf 3359023)) (node (node (lf 10182981059645553156114) (lf 138555109113976) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 118211393167559) (lf 1941733) (lf 3424615)) (node (lf 121506572230797) (lf 6510207053) (lf 9298240007368016167116) (lf 95667712540696)) (node (lf 8633859947400709554314) (lf 118761685827734) (lf 1693423836756607064) (lf 11677491246))) (node (node (node (lf 13624500363) (lf 128657222615126) (lf 13624500363) (lf 13624500363)) (lf 32439015923739) (lf 139103053766861) (lf 3391803)) (node (lf 118207768879251) (lf 7047028745) (lf 1908841) (lf 3424627)) (node (lf 1297089471455658000) (lf 50033618231379) (lf 7584194665) (lf 10940022812)) (node (lf 1360112928808026126) (lf 66526963769369) (lf 16980541676) (lf 13087719478)))) (node (node (node (node (lf 1204363) (lf 15369453626) (lf 1204363) (lf 1204363)) (lf 63225878470707) (lf 8265118743802991411352) (lf 3449251)) (node (node (lf 11745222795) (lf 136354475212896) (lf 11745222795) (lf 11745222795)) (lf 614467) (lf 6376087631) (lf 3490127)) (node (lf 14563877015) (lf 120410416439435) (lf 1630362445917274154) (lf 3383707)) (node (lf 56628003282983) (lf 8929206034056095482002) (lf 133605831098546) (lf 12214255651))) (node (node (node (lf 11208351879) (lf 1876163) (lf 11208351879) (lf 11208351879)) (lf 4094074931) (lf 120960977617098) (lf 3408153)) (node (node (lf 5570453523) (lf 133056342933606) (lf 5570453523) (lf 5570453523)) (lf 1876181) (lf 106994141352965631956762658) (lf 3539291)) (node (lf 102814874558603) (lf 15906480269) (lf 68727060930637) (lf 119856431841296)) (node (lf 58827831877675) (lf 52232641470535) (lf 139104664576181) (lf 15435874339))) (node (node (node (lf 5033287691) (lf 15369617486) (lf 5033287691) (lf 5033287691)) (lf 1499317) (lf 53332555767837) (lf 3506479)) (node (lf 954862087250813074) (lf 127008023109831) (lf 57731273252903) (lf 3309929)) (node (lf 120956816359564) (lf 7583948873) (lf 1974503) (lf 113259898847256)) (node (lf 4094009357) (lf 66526426882133) (lf 136905574121688) (lf 119858445107246))) (node (node (node (lf 112710479126669) (lf 138552827412566) (lf 112710479126669) (lf 112710479126669)) (lf 1414162721943142426) (lf 123709890928797) (lf 3522875)) (node (lf 118207768879239) (lf 15638143177) (lf 66527500755017) (lf 3342709)) (node (lf 417827) (lf 50033618214931) (lf 64329148555347) (lf 10469531676)) (node (lf 11745452175) (lf 136903762043093) (lf 1056863) (lf 123157516910646)))) (node (node (node (node (lf 1597587) (lf 133053390143546) (lf 1597587) (lf 1597587)) (lf 92487031319405306755432466) (lf 9150593986187708924056) (lf 3383707)) (node (node (lf 13892968591) (lf 15704342629) (lf 13892968591) (lf 13892968591)) (lf 1663171) (lf 53332555800609) (lf 3359063)) (node (lf 32437539397651) (lf 8634004080183119200394) (lf 15906726059) (lf 3506559)) (node (lf 56628003266567) (lf 5704933397) (lf 66528306159669) (lf 1597475))) (node (node (node (lf 13356032135) (lf 15705071722) (lf 13356032135) (lf 13356032135)) (lf 1482931) (lf 120410617757850) (lf 3244321)) (node (node (lf 12013723795) (lf 133056611369066) (lf 12013723795) (lf 12013723795)) (lf 56630151028807) (lf 8929260084949279064226) (lf 3440993)) (node (lf 12550627467) (lf 5302214671) (lf 132507057873101) (lf 126453501706256)) (node (lf 58827831861259) (lf 12617996332616565440534) (lf 9298276040563618513076) (lf 16107044899))) (node (node (node (lf 80396297311661228071944203) (lf 133054732320846) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1482905) (lf 68725718556701) (lf 3391797)) (node (lf 47830433718291) (lf 8486430125394151096454) (lf 1612345298024710182) (lf 3244397)) (node (lf 1261718) (lf 7583948817) (lf 1925327) (lf 15369175064)) (node (lf 1417357) (lf 53332287348761) (lf 68727329366109) (lf 126455514972206))) (node (node (node (lf 25839664226315) (lf 126458467762266) (lf 25839664226315) (lf 25839664226315)) (lf 12550815898) (lf 139103053717661) (lf 3195205)) (node (lf 12282159239) (lf 50033081294923) (lf 62129453998121) (lf 3424633)) (node (lf 1466531) (lf 102158438002440724053245970) (lf 1666395641519816754) (lf 119857237147676)) (node (lf 1433745) (lf 123709622509721) (lf 8658067553) (lf 128655075131446)))) (node (node (node (node (lf 1543626759) (lf 13826023502) (lf 1543626759) (lf 1543626759)) (lf 133603213631667) (lf 12765570287955625001034) (lf 3326221)) (node (node (lf 9731956877) (lf 16241279077) (lf 9731956877) (lf 9731956877)) (lf 1646787) (lf 15101296856) (lf 3490135)) (node (lf 50031738724379) (lf 6241755211) (lf 15772246187) (lf 10939924496)) (node (lf 819750800901554310) (lf 14832804051) (lf 68727597867061) (lf 14362001443))) (node (node (node (lf 9740205152083120300038) (lf 16241942642) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1499191) (lf 68725987057755) (lf 3326245)) (node (node (lf 14161436819) (lf 136355548954736) (lf 14161436819) (lf 14161436819)) (lf 56630151012359) (lf 893029) (lf 3260771)) (node (lf 120409073868939) (lf 113813078204559) (lf 130307900154029) (lf 136349106503696)) (node (lf 102816082649227) (lf 118761685926086) (lf 2039929) (lf 16644333688))) (node (node (node (lf 11476787339) (lf 123159664394326) (lf 11476787339) (lf 11476787339)) (lf 1531963) (lf 123709890977997) (lf 3473719)) (node (lf 47832446984211) (lf 7047028807) (lf 15504007335) (lf 3441009)) (node (lf 18143888220177) (lf 6510157841) (lf 1695919) (lf 133051108442136)) (node (lf 25841409253391) (lf 53332287332377) (lf 14020102025498824769596) (lf 136351119769646))) (node (node (node (lf 43433863536647) (lf 136354072559706) (lf 43433863536647) (lf 43433863536647)) (lf 68723570860085) (lf 9298167940976811344028) (lf 3342661)) (node (lf 7896026202252887867526) (lf 58829979607051) (lf 1080992019110461640) (lf 3539321)) (node (lf 1417379) (lf 133605361361107) (lf 134706483716275) (lf 126454307012636)) (node (lf 16174653585) (lf 136904298930389) (lf 3162371) (lf 138550679928886))))) (node (node (node (node (node (lf 1204359) (lf 119859250413626) (lf 1204359) (lf 1204359)) (lf 63225610018867) (lf 136904298930329) (lf 3326211)) (node (node (lf 113809185431687) (lf 128657893703776) (lf 113809185431687) (lf 113809185431687)) (lf 68723570745373) (lf 6510338135) (lf 3408207)) (node (lf 10330573011789929414664) (lf 129207314784459) (lf 58830516477995) (lf 3416479)) (node (lf 125356406571170) (lf 8043744303020015894674) (lf 134156727763122) (lf 138548935098396))) (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (lf 8929043885775664726162) (lf 121510733439131) (lf 3293461)) (node (node (lf 5570224147) (lf 16913309820) (lf 5570224147) (lf 5570224147)) (lf 1876169) (lf 1859683) (lf 3440987)) (node (lf 12550643867) (lf 15906480331) (lf 62129722712109) (lf 13087408144)) (node (lf 1400875) (lf 14832803989) (lf 136905641320661) (lf 15033720928))) (node (node (node (lf 109961364447366) (lf 119860592590926) (lf 109961364447366) (lf 109961364447366)) (lf 1396146124410372118) (lf 51133398229021) (lf 3408175)) (node (lf 86321931657363) (lf 113812943986823) (lf 2007269) (lf 3457383)) (node (lf 86321998758028) (lf 7583948877) (lf 8855504637150434525356) (lf 100065759117336)) (node (lf 8633913991695749628042) (lf 118211594469526) (lf 1693423836756508760) (lf 13087653934))) (node (node (node (lf 9887797121271134814221) (lf 131955757547606) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1414163272303001642) (lf 121510733389981) (lf 3440955)) (node (lf 10268893319) (lf 14564270279) (lf 66528037642343) (lf 3506547)) (node (lf 1335331) (lf 63227757764691) (lf 1657395039200706664) (lf 95667980976156)) (node (lf 11745452175) (lf 66526426767385) (lf 16980541660) (lf 113261912113206)))) (node (node (node (node (lf 1335435) (lf 126456320278586) (lf 1335435) (lf 1335435)) (lf 63225610002451) (lf 9150593986187843240088) (lf 3482023)) (node (node (lf 13892706443) (lf 138553498501216) (lf 13892706443) (lf 13892706443)) (lf 680003) (lf 6376054863) (lf 3162451)) (node (lf 14563877013) (lf 129206509461643) (lf 1630361895557480490) (lf 3408255)) (node (lf 56628540153895) (lf 5973385299) (lf 2007157) (lf 12215148598))) (node (node (node (lf 13355835527) (lf 15435874371) (lf 13355835527) (lf 13355835527)) (lf 7852171315) (lf 990912328639266970) (lf 3490073)) (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (lf 1026937276964864194) (lf 106994141370980030466244642) (lf 3244381)) (node (lf 120409073885339) (lf 1062970472097464460) (lf 68727060930605) (lf 123154966773776)) (node (lf 32438747488267) (lf 12617996333166656897094) (lf 139104933028053) (lf 15436374118))) (node (node (node (lf 2885902347) (lf 126457662455886) (lf 2885902347) (lf 2885902347)) (lf 1499289) (lf 68725987057741) (lf 3522863)) (node (lf 954862087519248530) (lf 118211393151111) (lf 1612345848116297798) (lf 3391851)) (node (lf 10403111055) (lf 5302198289) (lf 1974479) (lf 117657945423896)) (node (lf 7315365933) (lf 48934106603545) (lf 2072701) (lf 123156980039726))) (node (node (node (lf 918828891648401546) (lf 123159932829786) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816351084699) (lf 139103322218701) (lf 3350935)) (node (lf 12282159251) (lf 14564270217) (lf 66527500754985) (lf 3252619)) (node (lf 811043) (lf 63227757748243) (lf 64329148424243) (lf 13087506460)) (node (lf 11745419407) (lf 119311441764505) (lf 25636634718) (lf 12214640694)))) (node (node (node (node (lf 873787397950750854) (lf 136351925076026) (lf 873787397950750854) (lf 873787397950750854)) (lf 102816619602099) (lf 1794139) (lf 3211529)) (node (node (lf 7600842263877932630150) (lf 15705350250) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1728707) (lf 6510321697) (lf 3408215)) (node (lf 50029725442067) (lf 8634058123378647646346) (lf 130307900334251) (lf 3539327)) (node (lf 56628540137479) (lf 7852466261) (lf 68727329415253) (lf 1597603))) (node (node (node (lf 13745036271623) (lf 16107044931) (lf 13745036271623) (lf 13745036271623)) (lf 16443154611) (lf 1810525) (lf 3178789)) (node (node (lf 14161207443) (lf 136355146301546) (lf 14161207443) (lf 14161207443)) (lf 56630687899719) (lf 8929278099347788546210) (lf 3490145)) (node (lf 14698111115) (lf 5302181903) (lf 132507057873069) (lf 128652524994576)) (node (lf 102816082665643) (lf 119311441748119) (lf 9150688575524852891828) (lf 16107462768))) (node (node (node (lf 9597722763) (lf 136353267253326) (lf 9597722763) (lf 9597722763)) (lf 2039989) (lf 68725718491165) (lf 3359031)) (node (lf 30238247673863) (lf 8486466154191170060422) (lf 15638257891) (lf 3309933)) (node (lf 1261710) (lf 7584096333) (lf 1925295) (lf 126454038577176)) (node (lf 1941677) (lf 66526426882121) (lf 68727329235005) (lf 128654538260526))) (node (node (node (lf 25839664226311) (lf 128657491050586) (lf 25839664226311) (lf 25839664226311)) (lf 12550750362) (lf 139103053652125) (lf 3227973)) (node (lf 14429642887) (lf 58829979623499) (lf 108807751488355205353373736) (lf 3449251)) (node (lf 1859747) (lf 102158438020455122562727954) (lf 1666395641519685682) (lf 123155772080156)) (node (lf 1974447) (lf 136903762043081) (lf 8658034801) (lf 131953610063926)))) (node (node (node (node (lf 2617368583) (lf 14362001475) (lf 2617368583) (lf 2617368583)) (lf 133602945163411) (lf 12765570287955625000986) (lf 3211535)) (node (node (lf 79724123619464) (lf 16242221170) (lf 79724123619464) (lf 79724123619464)) (lf 1679555) (lf 15101296856) (lf 3539287)) (node (lf 50031738707987) (lf 761933) (lf 129207851638955) (lf 95667175669776)) (node (lf 1035923583015338118) (lf 16443416787) (lf 112434528969722038816768052) (lf 14362632278))) (node (node (node (lf 110510650499207) (lf 16644595832) (lf 110510650499207) (lf 110510650499207)) (lf 30239992635415) (lf 53332555816989) (lf 3162407)) (node (node (lf 15944596496403) (lf 138554572243056) (lf 15944596496403) (lf 15944596496403)) (lf 56630687883271) (lf 958565) (lf 3309923)) (node (lf 8043618171440365453450) (lf 13893197967) (lf 139104396091597) (lf 138548129792016)) (node (lf 129205167055019) (lf 972895731106496662) (lf 70926621122665) (lf 16912769148))) (node (node (node (lf 13624270987) (lf 14362124374) (lf 13624270987) (lf 13624270987)) (lf 33539064487979) (lf 139103322218715) (lf 3506487)) (node (lf 47832446984199) (lf 729161) (lf 127008828350631) (lf 3457393)) (node (lf 53328528777241) (lf 7583899665) (lf 1080992568866095278) (lf 136349643374616)) (node (lf 166029410254886) (lf 66526426865689) (lf 14020102025498287898684) (lf 138550143057966))) (node (node (node (lf 9961593089371192508422) (lf 138553095848026) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 33539064438813) (lf 9298167940976811278492) (lf 3211591)) (node (lf 1253401) (lf 99739700883462732043010058) (lf 1117024664621449416) (lf 3187075)) (node (lf 1482915) (lf 133605361377491) (lf 134706483585203) (lf 128653330300956)) (node (lf 1974417) (lf 123709622493337) (lf 3187075) (lf 12482797626))))) (node (node (node (node (node (lf 1335431) (lf 123157785346106) (lf 1335431) (lf 1335431)) (lf 63225878454323) (lf 136903761928345) (lf 3350935)) (node (node (lf 11745239183) (lf 131956428636256) (lf 11745239183) (lf 11745239183)) (lf 1597507) (lf 6510338127) (lf 3440975)) (node (lf 10330573015638421454856) (lf 120410282221707) (lf 1630362445917470794) (lf 3539325)) (node (lf 1368103) (lf 8929188018558074372242) (lf 1099011914909499570) (lf 11677319203))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (lf 8929061900174174208146) (lf 121510733373595) (lf 3162391)) (node (node (lf 3422773267) (lf 128658296356966) (lf 3422773267) (lf 3422773267)) (lf 1745101) (lf 63229100089443) (lf 3473755)) (node (lf 14698127515) (lf 15906611405) (lf 68726792478797) (lf 113259361976336)) (node (lf 32438747504683) (lf 1761367) (lf 136905641320629) (lf 1335397))) (node (node (node (lf 1138699) (lf 123159127523406) (lf 1138699) (lf 1138699)) (lf 12282388631) (lf 68725718605853) (lf 3440943)) (node (lf 99516339626131) (lf 127008023060679) (lf 1892455) (lf 3506535)) (node (lf 120956816408724) (lf 5302231057) (lf 9298240007367613317292) (lf 102264782405656)) (node (lf 1417261) (lf 1777753) (lf 16712114393) (lf 113261375242286))) (node (node (node (lf 86321394720907) (lf 133055269191766) (lf 86321394720907) (lf 86321394720907)) (lf 1414163272303001626) (lf 139103053766813) (lf 3473723)) (node (lf 12282175639) (lf 15638012103) (lf 62129454243913) (lf 3277173)) (node (lf 319523) (lf 63228026200147) (lf 1974509) (lf 100066027552796)) (node (lf 11745419407) (lf 103972048137830297449857048) (lf 16980476124) (lf 117659958689846)))) (node (node (node (node (lf 1597579) (lf 128655343566906) (lf 1597579) (lf 1597579)) (lf 63225878437907) (lf 9150562459341049888920) (lf 3514795)) (node (node (lf 11745222791) (lf 15435874405) (lf 11745222791) (lf 11745222791)) (lf 811075) (lf 1843297) (lf 3277139)) (node (lf 972861642219094152) (lf 129207314768011) (lf 15906726115) (lf 3441023)) (node (lf 30239724199943) (lf 6241820755) (lf 68727597867123) (lf 12482723875))) (node (node (node (lf 11208417415) (lf 15436636262) (lf 11208417415) (lf 11208417415)) (lf 7852236853) (lf 120960977617050) (lf 3522841)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 1630279) (lf 133606435250403) (lf 3318163)) (node (lf 12550627475) (lf 1695823) (lf 110016824881924623227781164) (lf 9664503824)) (node (lf 58827831894059) (lf 12617996333166656897046) (lf 139104933028021) (lf 15704342563))) (node (node (node (lf 5033385995) (lf 128656685744206) (lf 5033385995) (lf 5033385995)) (lf 2039991) (lf 53332555702301) (lf 3162419)) (node (lf 1237015) (lf 127008023044231) (lf 1612345848116297766) (lf 3457387)) (node (lf 10335993998) (lf 7584096335) (lf 1974447) (lf 119856968712216)) (node (lf 1417387) (lf 53332287348809) (lf 70926889558125) (lf 11677769774))) (node (node (node (lf 918828892453707914) (lf 14630559834) (lf 918828892453707914) (lf 918828892453707914)) (lf 102816283967642) (lf 123709890863261) (lf 3547567)) (node (lf 14429642899) (lf 15638012041) (lf 66528037642313) (lf 3375481)) (node (lf 1368227) (lf 63228026183699) (lf 63228563054643) (lf 113260167282716)) (node (lf 1433773) (lf 123709622509769) (lf 8658067577) (lf 15369420854)))) (node (node (node (node (lf 1105927) (lf 138550948364346) (lf 1105927) (lf 1105927)) (lf 133602945179827) (lf 51133398278219) (lf 3227913)) (node (node (lf 1187857) (lf 16107044965) (lf 1187857) (lf 1187857)) (lf 1859779) (lf 6510288929) (lf 3424599)) (node (lf 32437539397643) (lf 1679437) (lf 15772442827) (lf 83572547584016)) (node (lf 88859811120682653817520134) (lf 7852499029) (lf 68727329415221) (lf 13825064995))) (node (node (node (lf 22541666230281) (lf 16107724912) (lf 22541666230281) (lf 22541666230281)) (lf 1482901) (lf 53332555817045) (lf 3227941)) (node (node (lf 12013756563) (lf 138554169589866) (lf 12013756563) (lf 12013756563)) (lf 56630687948871) (lf 827491) (lf 3514795)) (node (lf 14698373275) (lf 43435743043599) (lf 139104127639757) (lf 131951059927056)) (node (lf 102815948431499) (lf 119311441649815) (lf 9298262528114529304756) (lf 16241279011))) (node (node (node (lf 10403029131) (lf 138552290541646) (lf 10403029131) (lf 10403029131)) (lf 2039961) (lf 105181121517887267174711324) (lf 3408183)) (node (lf 47830433718279) (lf 1646665) (lf 128108608643271) (lf 3285391)) (node (lf 1228942) (lf 7583932433) (lf 1892559) (lf 128653061865496)) (node (lf 15906218125) (lf 66526426882073) (lf 14020102025498824900700) (lf 131953073193006))) (node (node (node (lf 43433863553039) (lf 131956025983066) (lf 43433863553039) (lf 43433863553039)) (lf 102816283967642) (lf 9298167940976811344076) (lf 3260741)) (node (lf 14429905047) (lf 58829979639883) (lf 136905372803303) (lf 3473785)) (node (lf 368681) (lf 133605092925651) (lf 1666395090623021106) (lf 10469810204)) (node (lf 1417361) (lf 119311441666201) (lf 8658034785) (lf 133053121708086)))) (node (node (node (node (lf 4764917767) (lf 14362894422) (lf 4764917767) (lf 4764917767)) (lf 133603213598867) (lf 12765570287955624935450) (lf 3178773)) (node (node (lf 1204243) (lf 16643981413) (lf 1204243) (lf 1204243)) (lf 1745091) (lf 1843420) (lf 3178841)) (node (lf 50031738707979) (lf 893005) (lf 1062978719843958954) (lf 100065222246416)) (node (lf 7046766631) (lf 14832836821) (lf 112434676543674628493180980) (lf 14630469667))) (node (node (node (lf 110511187370119) (lf 16912449603) (lf 110511187370119) (lf 110511187370119)) (lf 170427993702438) (lf 68725718605909) (lf 3326247)) (node (node (lf 29139004497941) (lf 136355683172466) (lf 29139004497941) (lf 29139004497941)) (lf 98530627489893313900199942) (lf 1876195) (lf 3342691)) (node (lf 1286173) (lf 13893165199) (lf 139104396091565) (lf 85772107743256)) (node (lf 129205167022219) (lf 118761685926038) (lf 13872528070710125199448) (lf 100067235512366))) (node (node (node (lf 11476885643) (lf 15369683030) (lf 11476885643) (lf 11476885643)) (lf 33539064487963) (lf 123709890977949) (lf 3522871)) (node (lf 10256632912558071889926) (lf 860233) (lf 15503777959) (lf 3482023)) (node (lf 53328528777233) (lf 7584096273) (lf 1974385) (lf 138548666662936)) (node (lf 166029410254862) (lf 66526963769417) (lf 139104664527069) (lf 102266795671606))) (node (node (node (lf 9731956875) (lf 15033213024) (lf 9731956875) (lf 9731956875)) (lf 68723570860077) (lf 9298154428528259072156) (lf 3293511)) (node (lf 48930482233367) (lf 99740291179273090748661770) (lf 1925227) (lf 3219847)) (node (lf 1482925) (lf 120410953375891) (lf 133605898215603) (lf 131951865233436)) (node (lf 131953073684624) (lf 136903762026649) (lf 3195139) (lf 13087752250))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2152462c37d0775 0x22ec44588c7869e 0x1b0638586c09193 0x1b0c465c6f50c8d) (w 0x220c272888a919b 0x23461f18754919f 0x22ec44383e30eb1 0x22b4468888291a7)) (q (w 0x235637a86f291a3 0x235e37986f50db5 0x190a46cc3f70559 0x1bd435946438e16) (w 0x16fa379c6f30d67 0x1c242f648db89ca 0x1c2c37748dd8c26 0x1c26385870891bf))) (q (q (w 0x1bba470c5ed0d62 0x1c2c33046c18d82 0x22a41af873291c7 0x19e4357863891cb) (w 0x1b12473c29902f2 0x23ae26988e98c1a 0x17b4384c7090ddd 0x1952477c8db11db)) (q (w 0x6440ee48df91be 0x21dc21e877e91e3 0x23d638985ec91e7 0x216247bc0e502ad) (w 0x21b247cc483090a 0x23e647c885b0912 0x5247dc1af03bd 0x193a47ec173043e)))) (q (q (q (w 0x84431a864f8dfa 0x8e42dc48ff82f2 0x166c13d85d89203 0x13c42b249038bde) (w 0x171446b8564920b 0x235e2f7852309ca 0x1882483c2330441 0x117424f46218dda)) (q (w 0x242e2d185849213 0x1282486c2530309 0x1014250490f8806 0x244e07481569223) (w 0x1f2448ac0e902a5 0x39c07487e6922f 0x24c0aa491982a6 0x207c3ce80149237))) (q (q (w 0xfcc074810e923b 0x1efc04987e4923f 0x1ad635b86b49243 0x2282344c6df0d11) (w 0x1adc345492384ae 0x249630586588d17 0x19a2350c70b0d41 0x1c1433146698c1e)) (q (w 0x19a633486a8924f 0x1e8641187a10029 0x52494c6a10e01 0x52495c7bd1082) (w 0x52496c7a5104e 0x48c3c8c7ff0f22 0x181c33d492f8242 0x24ce38785ec9263))))) (q (q (q (q (w 0xab449ac46d093d 0x24de250840307fa 0x24e623684690559 0x236249dc1d50bcd) (w 0x123442c48d987da 0x207c49b493d8916 0x234422493f90be 0x183432449418f42)) (q (w 0x211a4a2c1e11287 0x524a3c92d011a 0x207c3ce8843011a 0x216a4a4c947090a) (w 0x25244a5c487091a 0x190e32187009293 0x25363f384890fd1 0x253e42f848910e1))) (q (q (w 0xab44a8c7a90029 0x4c409a801492a7 0x207c3ce885912ab 0x10aa4abc48b091a) (w 0x19524acc293052a 0x183c32e495b8e16 0x130c26285e092bb 0x258637a869692bf)) (q (w 0x524b1c6110d39 0x1c424b2c7e30f1a 0x17b432489678dbe 0x19324b4c1e10c93) (w 0x25ae0f0864d8c22 0x118c156496d8d3a 0x1f9c1e887f892df 0x1c1438149718fd6)))) (q (q (q (w 0x25d6049815892e7 0x4cc4bbc08d02a9 0x25ee0f7818492f3 0x25f645287bd0fba) (w 0x1e343f289790029 0x1e740c2497f8fc6 0x19c414c498190be 0x5c40b982709307)) (q (w 0x261e26285e2930b 0x261448689898986 0x22943de8184921b 0x2616129890d0f7b) (w 0x181e0bc86070c75 0x54a31dc08b02a9 0x2636097898b81c2 0x263e25f84c50b05))) (q (q (w 0x200a4c8c13702b1 0x1f1a4c9c807090a 0x9224cac08d0116 0x1e824cbc16f02e6) (w 0x266609b8133025e 0x266e099808b02b1 0x267614882950789 0x99c4cfc9270cad)) (q (w 0x168c2c149a1848a 0x269609881529347 0x1a544d3c7050d45 0x13424d5c41d1353) (w 0x24e424f49ad8d86 0x26b630589ac935f 0x26c62f985ef1115 0x26ce2fa85f91115)))))) (q (q (q (q (q (w 0x258e32f89630761 0x26d63f585f70ff1 0x1e94440897b0f99 0x232e46586588f4b) (w 0xc8c24f497b83c2 0x26e614882d4936f 0x21ca4ddc30b0855 0x139426849bd86d2)) (q (w 0x1e243e28014937f 0x26744cb80149383 0xe940a080cc932f 0x1e6400a40af815e) (w 0x129c44249c39036 0x220c2fb88ac938b 0x12fc2628580938f 0xfb41bc83be9393))) (q (q (w 0x6760b7819c86f3 0x22ea389c6b70e25 0x26ce4d988870bee 0x1b724e5c21504e1) (w 0xf443ed46dd8c1a 0x111c43649cd8f92 0x9a24e7c775111a 0x9624e8c281035e)) (q (w 0x1bd437149d382fe 0x275604880148dc7 0x64443949d78262 0x1c1432b49d98fd2) (w 0x54a4eec6e113b7 0x238c37749df8242 0x3d4077801493c3 0x2796119827293c7)))) (q (q (q (w 0x6bc0f188cb047d 0xeac26949e78416 0x122c43643ab8aee 0x1bf42fd49e9908e) (w 0x5e4000863513d7 0x27be0d481b113db 0x170a4f8c0830e55 0x2444a349f387c6)) (q (w 0x27de38286e093eb 0x27762b989dd0481 0x24fcc1af03c5 0x5524fdc5fd0bf6) (w 0x163c2ba49fd824e 0x28064cf824493ff 0x1712501c1311259 0x191246fc24311be))) (q (q (w 0x281e3318a058e0a 0x282640a81af0fb5 0x282e444848710a5 0x28363f584870fc9) (w 0x283e42b84871119 0x27a424184871089 0x2846105826a93d3 0x19aa509c19103c5)) (q (w 0x1c1c50886118c22 0x1c1e2c785da8cd7 0x134a50ac0cf02b1 0x12fc2594a178322) (w 0x238c38044b382ea 0x55a50dc2671433 0x9dc4034a1d8122 0x221a50fc2010416))))) (q (q (q (q (w 0x12144214a2186a6 0xd7c4284a23908e 0x289e27285c4944b 0x77a514c99f047d) (w 0x82c2bb4a2b80e2 0x25be230896e945b 0x25542194a2f8856 0x252e4a58a229463)) (q (w 0x16d2511c0b502a5 0x28143704a338742 0x28de2128274946b 0x10d451cc58d0bc9) (w 0x28f609c842e9477 0x1b3a51fc2c312dd 0x14343338a418dbe 0x222440381af1422))) (q (q (w 0x291610582669487 0x1b32523c1af0a15 0x195e32b8a498e0a 0x292e49684871385) (w 0x179a521c4a71485 0x18441324a4d8a42 0x1b3650286cc949f 0x1e34506808d13a9)) (q (w 0x120c4a0478d8fc6 0x27a41978091128e 0x27560c8823e9283 0x4bc4028483100d) (w 0x120c4394a058262 0xe8c2f34a519106 0xa4c14a843294a7 0x220c243884c94ab)))) (q (q (q (w 0x19c437e868c94af 0x1b8436183aa8d1b 0x191432386090c16 0x1bf434043ab83c6) (w 0xa6417e86710d03 0x1d044eb874a8dc3 0x275e02c87490e9e 0x296604880931381)) (q (w 0x289a47bc09111ed 0x148c2ee4a5b8bd6 0x297e17284a094bb 0x54a530c5b90b05) (w 0xe6c24d4a6381da 0xab4533c39914cb 0x29ae1be843294d3 0x126a536c6f50d85))) (q (q (w 0x116c1564a6f88b6 0xbc01983c494e3 0x29ce1cf82ac8067 0x56253ac2e5077d) (w 0x14042b24a778262 0xab253cc1dd099e 0xf1253dc3e907de 0x232c0ee4a7d859a)) (q (w 0xab2540c24314ff 0x276c3514a838802 0x2a1653d83c293b7 0x16da543c39b0559) (w 0x14222dbc5cb0472 0x1b3c2b281dd0992 0x182430686d90c8a 0x198433186670c26))))))) (q (q (q (q (q (q (w 0x17ac140852304d2 0x11645384661835e 0x25ae4b586fa8d9f 0x54a544c0b902a5) (w 0x2a361248a8b816e 0xd02547c3d70b85 0x80413b4a918772 0x267e4cf82409527)) (q (w 0x29e254aca7b0941 0x183436c86470d8a 0x196432d86130c16 0x17ac27282430caa) (w 0x13ec2e5460d8322 0x1966520850a89f7 0x29e601880290681 0xd0254bc4c90ac9))) (q (q (w 0xc41a04a5f94be 0x2a662198955029a 0x2a6e219814d0681 0x128422d895305ca) (w 0x1c0068011093e 0x19844194a999532 0x2a6e1488a9a8cc3 0x2a6c54c8459093d)) (q (w 0x5ec2a681fe9533 0x198441b4a9b92aa 0x155c2a68553105e 0x77c32185dc8cc3) (w 0x190e2f581af0a46 0x10ac22e86611081 0x270454d87ff0eda 0x4440988137024e)))) (q (q (q (w 0x244049808d0112 0x198654c815702a6 0x20f254cc191105d 0x3dc1f887e30c1a) (w 0xeec4178833019e 0xa442ab8553133a 0x6444b58a5a8c1b 0x1534306883692d7)) (q (w 0x122440f855b1382 0x2400780131046 0x1e84244891c8c1b 0x2a760ce82489537) (w 0x3b40a98a9f816e 0x1d243a080149543 0x16ec0be82588e83 0x183614a860c9547))) (q (q (w 0x1eec552c3f10941 0x270c30680151546 0x3a407b87a10916 0xedc1a04aa381de) (w 0x2340aa80610942 0x212c2458870954f 0x2844105899e9553 0x2aae0bf81fe933f)) (q (w 0x1fc556c0450139 0x2ac64658242955f 0x1dc0d781911426 0x152c3e5887510e6) (w 0xd4c43b854f0a92 0x27ac3384ab38916 0xd4338c2990002 0x41c06080bd0072))))) (q (q (q (q (w 0x184c31480398206 0x9dc10082410caa 0x20144cc815500b6 0x1dcc395815b1566) (w 0x21bc3cf87e90e9e 0x2f6023848b1042 0x214a01cc15b0071 0x8042c6858f0b0a)) (q (w 0x195437c82410b86 0x18a431686130c1e 0x21543b788570072 0x21243f2874b0e4e) (w 0x2abc05e87971032 0x127c49c846f0652 0xfa41f782ad062e 0x33c2f583c707e2))) (q (q (w 0x11c00780e901ee 0x2f65518aa71552 0x214c40081af133d 0x3063f2884f0f8e) (w 0x12c205ec0bd0941 0x27b2309c5590aaa 0x61232ac2030412 0x21ea4f5c9d30472)) (q (w 0x160a551c8550916 0x9640ff82330c26 0xed42504aa793a6 0xefa05ec0bd1567) (w 0x267453d82ad14ca 0x1e8424589c294cb 0x176c50c8264956b 0x163c10581af0502)))) (q (q (q (w 0x201443a887d0ee6 0x17ac3f488790f96 0xa0433585da956f 0x1dbc400858f035e) (w 0x214c3e3884f10ae 0x154455b848b0fca 0x27ac1e2858505a6 0x4405c812f016e)) (q (w 0x24e423781e9156a 0x17ac5548aa314ca 0x10d402c8111133a 0x12841f783f3093e) (w 0x19ae05e815702a6 0x1eec3d6896b0f69 0x2e400a89651382 0x156c2a6833f078a))) (q (q (w 0x12841e3866b0aae 0x54c02c8071133a 0x672335c0bd02ae 0xf1412484df03da) (w 0x1644cb80b9016e 0x2ad20f6c15702a6 0xf0c1df833f0172 0x1640f6866b07e2)) (q (w 0x2f605e815702a6 0x16da0f6c425093d 0x54a335c5cb098a 0x299605e81ed1566) (w 0x278a551c07f02a9 0x10cc0a9815500ba 0x128453d87a912aa 0x2784133495588b6)))))) (q (q (q (q (q (w 0x20ec2c7820b0b86 0x1ffc48385850502 0x44409b87e313d6 0x10cc07b80e9078e) (w 0x20f43b688410776 0xa44149882b133a 0x11744aa80130f2a 0x299455285eb08be)) (q (w 0x54a05ec49f017a 0x122c3f241ed83da 0x2aa455349558fd2 0x86412c4a658476) (w 0x15242a584b10b06 0x2aa411d89eb14ca 0x2a9e10d824894cb 0x11bc09e8a6512aa))) (q (q (w 0x2aa41c48a7b093e 0xe641f883f303da 0x20c01683c50786 0x55c0a980910056) (w 0x14003800901ea 0x128205ec0bd0006 0xa8415381ed881e 0x2114244884292ab)) (q (w 0x24454d493d927a 0xd02532c93d011a 0xb560308a5f05aa 0x29940aa860d002a) (w 0x2f449e85570f3a 0x154c4db831494bf 0xc01883411537 0x24f43068a5f1553)))) (q (q (q (w 0x297e05e8a6502ae 0x122455482d50f41 0x29940aa815714be 0x2f449e860d0aae) (w 0x129c10583aa85ab 0x162c03881af10f2 0x4bc05b8157100a 0x4425880b10172)) (q (w 0x21d442c894f0c1a 0x1f2c43981910aa6 0x155c0028aa1129a 0x2f449e855b05aa) (w 0x1c455881e08757 0x297e0a98155019e 0x1f2c43981910756 0x155c0028aa1129a))) (q (q (w 0x2f449e855b05aa 0x21840c88a5e8757 0x25341d584890f92 0xb542ab80051542) (w 0x297e05e893d0ab6 0x78c532ca071421 0x162c03881af10ce 0x4bc05b81571006)) (q (w 0x297c08880b10172 0x218c3e488610322 0x4425883ab0912 0x25344a785530c1a) (w 0xb542ab80051542 0xb5605e893d0ab6 0x5541d5c0b102ad 0x217c246884a8c1b))))) (q (q (q (q (w 0x21344b58854929b 0x253e42887c70fca 0x21943f3896b10d1 0x253c24687c910c2) (w 0xf1c4a682ad0802 0x15442aa85490942 0xc8c19e84590626 0x3b40388433085e)) (q (w 0x4c40a98155016a 0xb5405e800b0026 0x270c246891c929f 0x127c21381530052) (w 0x2f44a782d500ba 0x18b41ab803892d7 0x17ac2e286f90c1e 0x297e10d82768c1f))) (q (q (w 0x7e442884e50c1d 0x20643cb824b030a 0x183e3b787991092 0x152c427864310a1) (w 0x33c307884d0aa2 0x215c3b788010502 0x3ec3a5885514be 0x25341e384030802)) (q (w 0x1c9c25089c3008e 0x270c03f805b132a 0x54c0148071091a 0x127c22e845f086a) (w 0xb544b58433070e 0x2f414d894f0546 0x15242a584b08c1f 0x91c2c1835310ca)))) (q (q (q (w 0x1e74151829b0b72 0x243c07d824f0496 0x210c48e807f0e52 0xa422e83870c1e) (w 0xb540a9849f0866 0xa6c05e894d129e 0x2192307c96b0546 0x19140ef464386a6)) (q (w 0x6bc13486630c12 0x297e2a4886312d7 0x190a554c4010941 0xa043e4872914be) (w 0x21ac401808f0106 0x2f4421891d0ee2 0x4d40888071129e 0xb543078127026e))) (q (q (w 0x12b427484ce94bf 0x180c31a86bd02f2 0x42fd86010bfa 0x644101820b0412) (w 0x9242a887e5109a 0x6b40d38201109e 0x1b0c1348267035e 0x191c304860b0cc6)) (q (w 0x212440c87970c8a 0xf5c4f08a5a8bf7 0x8044eb885504ce 0x1f94124824d049e) (w 0x213c2a8884d0322 0x17ec0ef81e1035e 0x5340888071082a 0xac00b81371002)))))))) (q (q (q (q (q (q (q (w 0x253c4e1808f0f8e 0x17ee24682d5026a 0x21442a4896b109d 0x23c14087c70bf6) (w 0x270c3b788571002 0x1c44a78a5f091a 0x49c09b81350222 0xb5448482d50c1e)) (q (w 0x17f61cc842a8bf7 0xab440f848d1035 0x17ec24f845908b6 0x17ee16a80bd129a) (w 0x5d43d4840114c1 0x116c00a895302e6 0xa541cc838708ba 0x2aac330849f0942))) (q (q (w 0x22419e808d0122 0x2f42fd855b0a9a 0x19822fdc94f05aa 0x55424f8427084a) (w 0x218a301c2d50bf6 0x1f22304c84f091a 0x2142305c7c7091a 0x2682307c865091a)) (q (w 0xa043f3820b0322 0x200c430886701e6 0x12344ab877110d6 0x302330c0cf0222) (w 0x26840c8884d0aa2 0x3cc14087e50416 0x20043b7885710a6 0x4d4088894f1386)))) (q (q (q (w 0x33c0aa8127026e 0x117430185fb02ae 0x3060ec82d5093e 0x12d427082eb0941) (w 0xbc0188551055a 0x255c330879d103e 0x4dc0ab80c1091a 0x25342fd8155024e)) (q (w 0x117422c80bd0c06 0xbe16a849f08b6 0x241c2c28aa913d5 0x30607980e5055a) (w 0x12344ab879d103e 0x253409b8157129e 0x116c22c80bd0c06 0x55416a849f084a))) (q (q (w 0x302330c02f0bf6 0x19844e187991036 0x4dc09a894f005e 0x2f4301894d02ae) (w 0x127c212845b08b2 0xbe2fd815505aa 0x3cc30989070b15 0x270c3cc881b0183)) (q (w 0x1e7440f80c08cc3 0x2534330848d12ae 0x17741058a1a8183 0xa0429187e70cc3) (w 0x21ac401886701e6 0x17ac24689570ee2 0x19843f246638222 0x214c07982810a46))))) (q (q (q (q (w 0x270c400876f10ae 0x183c30480c10cc6 0xbc305854f0aaa 0x127c21a845d084a) (w 0x4d409b81270c06 0x17ec0aa81570222 0x17ac05e82d5129e 0x216408d8770805f)) (q (w 0x30625f84b0817b 0xb5642784871109 0x11f2258c0b501f5 0x55a23dc47b054e) (w 0xdf41df447d811a 0x17ee18284308bd7 0x10bc301c3a30b01 0x11742f2460986f6))) (q (q (w 0x198653a83c48c1f 0x198e2198323085d 0x170a361c21b0b15 0x163c384c5ed0e12) (w 0x1e7647084988f33 0x106c3d4c9a70e19 0x17cc21d894f8bda 0xdc08349578906)) (q (w 0x10744ed8240806f 0x19c24ebc3690416 0xefa4edc2f305f2 0x18418949e187e2) (w 0x9ca4f5c42f0856 0x147413b4a1b826e 0x141a28ec1370866 0xba40224a5b8a46)))) (q (q (q (w 0xd8c3384027804e 0xff41564a5f86d6 0xfec54143fd8806 0x29d616583c494c3) (w 0x1b92541c43b083d 0x1b9635485710d6e 0xbfc302866d0d05 0x2240ab46838002)) (q (w 0x2ad603f814e9563 0x9044aec95d0d35 0x2ae629887dc956f 0x8cc29ac5350309) (w 0x2ae43eb4abb89f6 0x126255cc5f50bde 0x1f5a359c6970d66 0x48c3b24abd869e))) (q (q (w 0xd2414c4abf82ba 0x1c4c34d4ac18cf6 0x1c342f647138bda 0x2b16228879c9587) (w 0x2b1e38187051585 0x10ec3ce4ac98bae 0x1c0c382870c9597 0x19ee33d8298959b)) (q (w 0x1c0c38286f10b85 0x16a43ee843b0bae 0x126c3e646f18b1a 0x17b44b386c48e07) (w 0x259e3eb84e5099a 0x241c10c853509f5 0x133436085c48a6b 0x1b063e987d709ca)))))) (q (q (q (q (q (w 0x1602567c08d02b1 0x2b4e1d08ad18a1e 0xfec55d4ad58776 0x16945684abb8f9a) (w 0x1a6e35b869a95af 0x2b362f68acd0bb9 0x1bc629086f115a1 0x126a56cc7db139a)) (q (w 0x2b761d08adb8746 0x2b5c56c87cd15a2 0x154c3e282d315aa 0x2b6c5684ad58f96) (w 0x184438a4ad7878e 0x2b6e2f6826b15b3 0x1f143c48a3115a9 0xd3c3e34a318a22))) (q (q (w 0x197e337865e95ab 0x2b7e2f682410e2a 0xa043b24ae181b2 0x2b961408acc95c7) (w 0x2b9e1dd8031077d 0x154c3e34ad395a6 0x169437887da95d3 0x1bc456e87cc8de3)) (q (w 0x14d2378c7cb15a2 0x9442d287d10f12 0xf4c2d287430b0a 0x2b4c3e48005139a) (w 0x1f32128c3c71462 0x946378825115ae 0x2b4229ac28104cd 0x1444128842b0746)))) (q (q (q (w 0x55c011810e84a3 0x9c43e0451181ca 0xf1c24d46f18502 0x9462a882509463) (w 0x1f32568c65f0489 0x1f5c27d85f914c2 0x2aea569c7c50fa2 0x2b4c29887dd0be6)) (q (w 0x16942c08585095e 0xa9c1288ab90fb6 0x2b52128c7d10f12 0xb4c1dd4ab98aa6) (w 0xf1c1dd4abb95ce 0x2b5e55c87d695a7 0x1f1412882ad0a66 0xfc427d4add8fa2))) (q (q (w 0x2bb61f8849a95d7 0x2b74577c49f0f99 0x1f443e282ad064e 0x2ae43e6425184a2) (w 0x2bc62a48add8fae 0x2bce5788327093d 0x2bcc3e887c514d1 0x1ba2128c25115e2)) (q (w 0xa642cf86790d5e 0x2bce27284cc94d3 0x172a33ac6750531 0xe438e4af589ee) (w 0x2be62d185e095ef 0x278e3e2878913c5 0x2aea56acad50fad 0x2b5c3e683f10aa6))))) (q (q (q (q (w 0x24e457c4afb8f8a 0x17c42fc87dd0f9a 0x107a57cc7c50fa2 0x3744ed81530222) (w 0xec41b58363019e 0x1f3c3c387c3075a 0x1a5c38687050d46 0x128234bc70f0dea)) (q (w 0xadc34b86f5878e 0x1a5e3eb834b0fa6 0x1a5c387c435093d 0x1f1c3df87c90bda) (w 0x2b5c3e685530c16 0x9443eb8af915f6 0xc1422d842a8d2f 0x1a5c57ec7cb15f7))) (q (q (w 0x1f141568ad70f9a 0x128a34bc24f0fa2 0x19e414c4ad7886a 0x2bfe25285808cf3) (w 0x8d42dc4b018b1a 0x18fa581c5810b16 0x171231fc2991262 0x17d4245893191da)) (q (w 0x1f4c3eb87db09ca 0x1f1c55d83c715fa 0x1f141568add0aa6 0x1b0257ec6970fa2) (w 0x1f5c3ed85f5078e 0x154c3e382b70942 0x1f4c3eb8ab90f9a 0x1a5c2e68b03094a)))) (q (q (q (w 0x1a5e57e87c90fa2 0x94456e89390bcd 0x1a5c3ee87d10f8a 0x1c4638885ec8d2f) (w 0x1334269819f09e9 0x1a5e2a4869689eb 0x2b52346c68d0531 0x1aa255cc5530a92)) (q (w 0x152427d4ad58d6e 0x1f143e88af114c2 0x2b7634b85a5054e 0x17b257ec13b0865) (w 0x23bc3eb4ad995b2 0xd3c2a487d6960b 0x259e4b387d2960f 0x1c0a582cb050fa5))) (q (q (w 0x1a5c1d183a11572 0x1a5c1f48af08e07 0x1f1c15b86c09573 0x12943e985530a92) (w 0x2ae43e483c70b02 0x1b063818add0fb6 0xd3c381c4a10f99 0x1f1c55cc5490fae)) (q (w 0x2aea360c6c10aa6 0x2b641334af187d2 0x1f4c57987d695b3 0x16a423485e09613) (w 0x17bc2fb87dd0f9a 0x1a5c56e87db0d82 0x1ea420e469784a2 0x1ea608d86c18bda))))))) (q (q (q (q (q (q (w 0x2b7624f839f0941 0x1712585c12504e5 0x24e42f04b0d8df2 0x2c4616583ba961f) (w 0x299c34bc5510d2d 0x2a2605a8a889627 0x2c5e3e28b15870a 0x1aa635486b71619)) (q (w 0x54c3e58111083a 0x122c2a487d709ca 0x2c362a987c70f96 0x107458cc11102a5) (w 0x17b438687050d46 0xf1c1da8b0c8d47 0x10d43e983610942 0x2c4c156845b162e))) (q (q (w 0x15e458787dd0be2 0x1f5c3e887c504a2 0x55a386c6970a92 0xf0a586c15300b2) (w 0xf1c4984b1781ea 0x1c343e984e5093a 0x1f2c2a987c70916 0x15e458787dd0be2)) (q (w 0x1f5c3e887c504a2 0xeb258dc6970a92 0x1b1436f86991462 0x1f2430582b71612) (w 0xd843868b1b06fa 0x12942a987c70fa6 0xeb2362c5490d2e 0x182c15b86df8e26)))) (q (q (q (w 0x13ec57583c70f92 0x1f742f886c50fb6 0x1f143e88579161e 0x1f4c34b836104a2) (w 0x15243eb85530f8e 0x1f145898b148d8b 0x26dc28f470d8d2e 0xddc15686c504a2)) (q (w 0x1f443e286970e1a 0x54c136813c936f 0xe0425083b5161a 0x1f141bb82ad08de) (w 0xfc44804aeb8fa2 0x11b457585830942 0x1c341bb82ad0d8a 0x26dc3e887c50d2e))) (q (q (w 0x73c0e0470d893e 0x70602f878904da 0x1bbc46d85c70fb5 0xf1c1d686930e16) (w 0x160c2c682b714de 0x116c28f84310382 0x1f2430582ad060a 0x1f44386837d06f6)) (q (w 0x1a5c1b082510f8a 0x1f5c2a987c70fa6 0x1f6a0e0c6c50a92 0x704349caf90bea) (w 0x70612885490fae 0x302128c2970965 0x5cc11340c182ea 0x5be0b7819a844f))))) (q (q (q (q (w 0x16d20cdc2950709 0x5d425a4385898a 0xb4614882d08967 0xe22112c1730449) (w 0x5c40e14389852a 0xc4614983108387 0xe2a1c3c295070d 0xa44169438b852a)) (q (w 0x12d626285b285a7 0x882111c1730445 0x1314480422182e6 0x16d626285b88b67) (w 0xc520e2c1710389 0x130c2a243158526 0xc4e14983128a8b 0x151a27ec4c109f9))) (q (q (w 0x130c2a145478986 0x16e60b989068a87 0x28ca34bc08d14b1 0x5d430946c5898a) (w 0x1c2e2fa88da8c27 0xbfa2cfc4bd0b3d 0xa2c17e42ff8516 0x168625e85a085fb)) (q (w 0x84a2cec4bd0b39 0x5ac108421382d6 0x14be25d852e8423 0xdc21bac28d06e9) (w 0xa341b94371851a 0x65e0b3819686e7 0xafa160c2890581 0x5b425542bf8512)))) (q (q (q (w 0x12a60b684a88957 0xde2256c16d0959 0x17dc4f940e381c6 0x1c362418a8286f3) (w 0x23fa3c4c5f51209 0xa2c34148db82d6 0x23fe0b489ee8d07 0x2b2a480c28b13b5)) (q (w 0xa3452f49058906 0x18063008000920f 0x2302c6050001 0x186402940018bfe) (w 0x17fe31a817880a7 0x5e230cc63702f1 0x19040d141798c72 0x8c632982308347))) (q (q (w 0xa6231ac6730531 0x1c542f642998cee 0x8c638282308bdb 0x14a316c6b70c59) (w 0x19bc31740538d6e 0x68e33781a28c5f 0x189a31bc6fd0d71 0x1bf431e46278dfa)) (q (w 0x637f80008c73 0x185a31ac6ff0c69 0x1bb436446178dda 0x186637686188c7b) (w 0x1aea320c6ed0ce9 0x1b5c14c46538dae 0x189635786248533 0x1a42337c6af0cfd)))))) (q (q (q (q (q (w 0x1abc30046738d5e 0x19d635786788c03 0x181230dc66d0c35 0x5f400a46058cda) (w 0x5d60ba801482fb 0x520b2c1650029 0x5cc00a417182e2 0x5ee0bd801482e7)) (q (w 0x52336c7a70029 0x1ee400a46778f5a 0x19fe3da80148cf3 0x52348c7630029) (w 0x1ec400a46af8f76 0x5638d80148d6f 0x612003c0070309 0x440c2400d801a))) (q (q (w 0x6163ca81848023 0x12a2255c28f0955 0xa3c25644a9851e 0x12ae25b84aa895b) (w 0x12b2254c4b70951 0x20ac4a844ad896e 0x1aee14b80c08d73 0x184a259c4bf0965)) (q (w 0xa5c0ba4613897e 0x5963c9816482eb 0x612336c8290cd9 0x20bc33b41859056) (w 0x19e641d86788cef 0x1a4233fc8370cfd 0x20f435746918eda 0x1ade41986b68d5f)))) (q (q (q (w 0x2a6a00ac7250029 0x17cc48246c98526 0x1bb624489d68daf 0xf561ea83cb0ce9) (w 0x70237ec3230935 0x2b7415641c18aa2 0x14d237fc7c50fa2 0x91c2dc45358236)) (q (w 0x1f1406085808e0b 0x86c12c47158382 0x127c237813d0432 0xfcc2c18b0d02a6) (w 0x2a240cd84a1076a 0x1c6e15387c50182 0x1c523b1c02b0491 0x1c560e086ff0e36))) (q (q (w 0x1c6e006800702e5 0x1e562c08a890335 0x304250871507e2 0x1bfc15381c10f8a) (w 0x1e9e237849e8e2b 0x2b0a364c6c90681 0xbdc4a747ad934e 0x13ac27688e68f63)) (q (w 0x54c01480fa8f6b 0x171c25047b982aa 0x241657185da8f77 0x2a724a7c05f0385) (w 0x16ca4a8c005016a 0x127c3e887c51272 0x1bfc15384a10b8e 0xabc1a047158e2a))))) (q (q (q (q (w 0x275e130850a936f 0x127a4edc6010ca1 0x1c5437f89ef88b6 0x444354841e8e2b) (w 0x180e1cd86028d53 0x27ce2c1839d0b15 0x16943ee85ef0fb5 0x4440aa4a338b52)) (q (w 0x1f1a52fc07114b3 0x29043884a6f8aae 0x1f543eb8a5b1507 0x1774494841e9513) (w 0x2a6e14084470236 0x19c2565c5a515e9 0x2bfa571c2b90562 0x2d40cd4aeb86c2))) (q (q (w 0x296c58085d695eb 0x2be62918a4912e6 0xce41a582b9120d 0x5540388af90d0a) (w 0x107c1b081110232 0xbdc3c387cf0836 0x160405d819a95f3 0x12940d2858d0de2)) (q (w 0x296c28585dd0bae 0x1a9c3508a410e02 0xc5c15387c915f2 0x10d417b8523082a) (w 0x2bda378c46f0eca 0x27043688aa30c5e 0xa406780ef14b6 0x2c0c0aa8153094a)))) (q (q (q (w 0x107c1b081110232 0x1f0c3e787d10836 0x173418b82a70f0e 0x181c27986a88c5f) (w 0x1af435f82750cea 0x694142822f0b32 0x142c2ee85d70956 0x1a84520870114b6)) (q (w 0x1f6c3a1862f0d4e 0x1f0437883f107e6 0x10d423787651536 0x15a43c387c30f9e) (w 0xf1c37f8317098e 0xbdc3eb85230942 0x1f5438a85570f8e 0x1afa279c49f0382))) (q (q (w 0x1a86255862f8c0a 0x80410d8ae10f7d 0x1b4602d81c28d53 0x13ce279854b0e29) (w 0x3400880071381 0x2a6e1b085848de3 0x1bfa57bc2b1120d 0x13cc49ac7dd126a)) (q (w 0x9c42a0894e89e7 0x1409e4af984e6 0x1f5c2918acc95ff 0x1eb420f4acd8faa) (w 0x2c2629187d69603 0x179a587c361075d 0x27bc3e54b13864a 0xbf2279c6ff09e6))))))))) (q (q (q (q (q (q (q (q (w 0x49c3b24b1580a2 0x2c7622d8aec9637 0x2c7e3e5848b14dd 0xf12305c5570c15) (w 0x270407a8b21859e 0x198c21583070262 0x2c7c22d860b06fa 0x13ce38a86ff09e6)) (q (w 0x17bc3eb8acb0fb5 0xe7c23487dd0be2 0x17942a186928c17 0x182c51981c10fae) (w 0x13cc3e287d1055a 0x70638a854b0e2a 0xc9c349854b0fad 0x127c27981c10e2a))) (q (q (w 0x13ce494841c8383 0x133420d8ad50d8d 0x1bc22a1c2f7056e 0x176a305c7d104aa) (w 0x13ce140811b09e6 0x176c29a856d0839 0x1b1e06c83ae8d27 0x1a62519c2b11201)) (q (w 0x129c1d685071482 0x2b2e1b482f7056e 0x270258fc08302ad 0x10ac21780b100c2) (w 0x2c12591c3bf15ce 0x55a592c58f0aa2 0x111c2794b2781e6 0x2ca6067815689e7)))) (q (q (q (w 0x2cae296852b11cd 0x444596c0cf02a5 0x2cc61b083be965f 0x1a4e223811b0d25) (w 0x1a924a8c0bb12a1 0x1b9420d4b338dc6 0x2cd602d82748dcb 0x1e6259bc02d0789)) (q (w 0x1f6c0e087d9078e 0x1bc249ac4a1126a 0x1a341b946f18fa2 0x1a3621a85e686e7) (w 0x1c7259cc4170ae1 0x3a41df4b3b83fa 0x11cc23a82ac967b 0x4440388150967f))) (q (q (w 0x108459783ae9683 0x2d1629185d69687 0xe225a3c3610775 0x2d261e183bb016a) (w 0xd8420e4b4b858e 0x2cf45a7c111169b 0x58459d4b51922e 0x2d5607483c296a7)) (q (w 0xd3c3eb83511675 0x2d5e2578b029677 0xae41d8801b0671 0x16a41bb85808037) (w 0x2d6e2d5858296b3 0x27025aec127085d 0x54c02e8083016a 0x2d7e0aa842f0862))))) (q (q (q (q (w 0x115e32086ad08ad 0x19061d783610b01 0x15cc2b880ab06e1 0x1ab607c8b208157) (w 0x141a590c2af0785 0x2c8a18dc3210636 0x18f4369432186fa 0x1b4e29f85e28c7b)) (q (w 0xf0a591c58f1689 0x2e41c34b61859e 0xc1457d8b638862 0x2bba5b2c2a708b6) (w 0x97c2ed4aef9676 0x269c4b98575083a 0x10d44998ac30dc6 0x10d422f890496cf))) (q (q (w 0x1f34561897315de 0x1f743ec858f1676 0x2d9c24f49058fb6 0x163c48287cb06d2) (w 0x2cec3e687db0fb2 0x24163e087c90fba 0x1334100850104c9 0x30415b84ed0b06)) (q (w 0x19ec303854b0fa6 0x149c2c6859b0b32 0x25cc2ee85db0a52 0x24cc561861114da) (w 0x1f142a487d50bda 0x1f6c3c387c30f9e 0x10d40e082d70f92 0x2bbc22f87650502)))) (q (q (q (w 0x1f7459d87cd120a 0xadc4b345018f82 0x12b42a88b678fa6 0x14ac2cc86750d7a) (w 0x2b0c4b985dd0bb6 0x14043eb8acd09fe 0x10d422f87650502 0x1f6c3e187cf15de)) (q (w 0x15a43e087c90fba 0x1f3448281c105ae 0x30458145019676 0x10d43d883610a96) (w 0x1f1428087cb15de 0x24140e082a30fa2 0x15243ea8b3b0f9a 0x106c17983d495df))) (q (q (w 0x1af45818361075a 0x2d9c15b84a5095a 0x1f4427f85510fa6 0x1f243ed87c30f9e) (w 0x24140e082a30ad2 0x14043e58b3b0f9a 0x2b0c4d3893312c2 0x275c20f43d595de)) (q (w 0x1f5456682f70a46 0x1f2c3e087dd07aa 0x2b0c52489a70a02 0x1f343878aef0fae) (w 0xf1c38443d59676 0x1f64280c58f0942 0x1f7459d87cd0fb6 0x275e15b83ac920b)))))) (q (q (q (q (q (w 0xadc58183610759 0xf1c2a587d30182 0xa8c3e487d10f8a 0x152449989610942) (w 0x2cec3e689050382 0x2c8c59287d4920b 0x127c2508435078e 0x2b0c4b987dd0fae)) (q (w 0x241459d87cd0fb2 0xadc1d84acd8fb6 0x9cc0e7894e95df 0x1aa63548b2584e2) (w 0x1aa45b3c5510fa5 0x100c2e2874309ca 0x24cc46a87d7078e 0x1f243ed84a10382))) (q (q (w 0x1f34566890507aa 0xfbc25043d59676 0x2d2a482c9350d53 0x24141ea49358546) (w 0x24021eacb3b0f9a 0xebc1d983cb0572 0x44408a8153019e 0x25844d3841d0836)) (q (w 0x1f3c1b489331586 0xf2e16b87db0f0e 0x1f2c1e586a90f91 0x24e4238845d0eca) (w 0x1f443e2849f086a 0x1f6459d87cd07aa 0x2b3618984308797 0x27ac1c3800b0172)))) (q (q (q (w 0x1f4c0678aee9697 0x107c088854b02a6 0x24cc5618961134e 0xf1c3e487d505ee) (w 0x10d425089050a92 0x1f3424f845d0f96 0x1c0a482c3d51676 0x289c3e94b699676)) (q (w 0x24cc46a87db0aa2 0x4644834b6b8fae 0x6c20f834516db 0x2dac3ea82f70f62) (w 0x2da41e383ef0f92 0x1c444b089a70d12 0x1e1c3e789331586 0x11c43b2843505ae))) (q (q (w 0x70424f845d0f96 0xf5459d87cd0796 0x2d821e5c9050fae 0x58438e43d581ea) (w 0x5544f1874300fe 0x24163e48153122e 0x2d7a2e9c5d30a0d 0x2cec3e64917824e)) (q (w 0x92411982269677 0x2d7e0798199044f 0x1d0a5b5c54b1579 0xfac1564b6f84ae) (w 0xffc1564b7187ea 0x2d8c2154b73880e 0xcc42e980aa96c7 0x179a2e9c4f5056e))))) (q (q (q (q (w 0x16bc2f24b758a72 0x2de629b85e696ef 0x9c413a80b70449 0x2df62a8825096f7) (w 0x2dfe49986e30ae1 0x1f445c0c9ef14c1 0xf2c5b487cb0f8a 0x2c1c3e64b699676)) (q (w 0xa8c15386fe960f 0x2e1649c8aec9707 0xacc02685270ce1 0x133428685070576) (w 0x2af427b87d3094e 0x2b545368a490e1a 0x24cc561836706de 0x1f0c3e787b111ea))) (q (q (w 0xbdc3ec83cb0f0e 0x138c5b4843b0faa 0x2e1e27b8abc8567 0x148c3eb854b1575) (w 0x172c151858d0bae 0xda438087c90b6e 0x1f143d888dd06c2 0x1f641e5832f0fa2)) (q (w 0xacc5b4843b0faa 0xace55c87cd0fba 0x2e1e3e68b870795 0x1a3628385210d19) (w 0x1f243468b470f61 0x129c26682af056e 0x29b45248b870fa6 0xbdc3ec89331586)))) (q (q (q (w 0xacc5b48ab90faa 0x129c3464b4789c6 0x2b0c5248b6b0fa6 0x2ae43ea82f70fb2) (w 0xace15987cd16d2 0x1f025b5cb6b0f99 0x15cc100826304ee 0x4440d285cb0b1a)) (q (w 0x1b8c524841f0a1a 0x23d44998ac315aa 0xacc5b587d3094e 0xbdc3ec83cb168e) (w 0xace5b48ab90faa 0x2b5c3d8856b0bad 0x1f6446e8a890e02 0x148c1598b6905ee))) (q (q (w 0x13dc55c87d50fae 0x2e0c1e587d10b6e 0x1f2227bc7dd0566 0x16de15782b71692) (w 0x16dc26684e30cd5 0x1f4c253893314da 0x1f543ec841509ee 0x2e0c1e58b691572)) (q (w 0x2b5c3d844f78566 0x2da415987d906d2 0x2e123e0cab90faa 0x1f443e087c9126a) (w 0x13dc5b487c5082a 0x14ba3e0c3cb0566 0x158c0e484f50c7a 0x141c28682df063e))))))) (q (q (q (q (q (q (w 0x2b0c5368a49099a 0x1f4c25385b71266 0x2e0c27b85cd0f82 0x2ae43ea82f70566) (w 0x10541e585bb0f9e 0x1f5a159c7d916d2 0x13d624c834f16a6 0x1b5a27bc36913ad)) (q (w 0x1d0c3e68abd16a6 0x1a6c27b87c907f2 0xacc1e583c711ea 0x2da45b587d30fb2) (w 0x1ac427a87cc8b6f 0x1f241fc874311ba 0x1f4c47a869b09ee 0x1f645b483c716d6))) (q (q (w 0x1f7434683cb0566 0x1f5417b84a70b6e 0x1f4c5618a49160e 0x13d63ec8b6916d6) (w 0x24ca2dbc71309ed 0x16dc5b3463d8dc6 0xf1c27a83f10f92 0xf2c3ec8b690566)) (q (w 0x1a6c56a8b428e27 0x1c4c3ea82f711ea 0x13d41f887c906d2 0x1f645b482b3078e) (w 0xcc426642b38796 0x1c4e1e98b6e89eb 0x2cec3e0caa90381 0x147a159c3cb0566)))) (q (q (q (w 0x18dc2ff43cb894a 0x1a4e1408692926b 0x4444ebc08902a9 0x2ae61598ae89553) (w 0x2b541d78b2f0839 0xda455ec8f50d36 0x2412574c7c915af 0x1d0c3ce815d1636)) (q (w 0x2c1e1e383a707f2 0x2afc04489e302ad 0x24160b089050e3a 0xe9c1fc87430dae) (w 0xacc3e38ae9078e 0x49c4eb4abf878e 0x5740b087650e3a 0x1f1c59dcb6f1637))) (q (q (w 0x2afc3e5879d0566 0x2afe1e387d90fba 0x14242ca80510dc1 0x2afc3e646e18bae) (w 0x24161d38904957f 0x1d0c15987c70f3a 0x2ba41e387cd07f2 0x2d8a574c3c70fb2)) (q (w 0x25bc1568b438602 0x1e721ffc40707fe 0xf1c15987c71636 0x1f2c58383ff0e86) (w 0x1f1c3e887c515d2 0xffe55f87cd0566 0x15924efc0ef13bd 0x1f543eb8abf8a46))))) (q (q (q (q (w 0x237436c85530a9a 0x1f7427182b30f8e 0x153458487d495d3 0x237438085d70aa6) (w 0x16343ee82b30f8e 0x13ea574cae90b96 0x1efa2d6c2a30b5a 0xbec1278605032a)) (q (w 0xdbc33d85630a0e 0xc5c2c6857106ce 0x134c15684fb09ce 0x2d2415782c3099a) (w 0x1f4c3eb84a70b5a 0x154c2ab854d0faa 0x2b0c53686e31492 0x1f3c3e887c51266))) (q (q (w 0xacc3e387870f86 0x16b657487d9082a 0x21604280811381 0xbfa2d6c3ff0b59) (w 0x133217fc9830d02 0x172c4fd84e3057a 0x15c42bb858d014e 0x8b42d04ae9894e)) (q (w 0x260a583c5710aee 0x1f543e982f515d2 0x107402785530aae 0x2b5453686e30836) (w 0x23d449983cf0792 0x1e1c3e187cf15ae 0x1f641b482b30f8e 0x2ba629c85e295af)))) (q (q (q (w 0x1f342d68ad70f91 0xacc53745ad87fe 0x1b1e1e986c694df 0x1b8256bc2a71685) (w 0x1f0c3e78a890a46 0x292446e87010566 0x1b863eb87d51586 0x2141a0830b13c5)) (q (w 0xabc1dd83c306fe 0x1f2415987c7099a 0x10aa4f1c93314da 0x15c41b083bb147e) (w 0x172c283858d05e2 0x1f744f184e30ac6 0xd641af871d0dc2 0x29242a687d706aa))) (q (q (w 0x129c4998ac30dc6 0x1f143e485530faa 0x1f2c15987c70fa2 0xc6437049e38fb2) (w 0x2cec389879c8dc3 0x1f4c4f182b30f8e 0x1f342d68a6f0f96 0x2de415643ff87fe)) (q (w 0x1bce37984988b5b 0x18d4010867d057d 0xd641aa8591099e 0x1f5c4b38b0509ca) (w 0x1f4c15987c30f9e 0x1f1c2a6893314da 0x1f6c3e984a70566 0xabc5aa4021874e)))))) (q (q (q (q (q (w 0x1f643e984a712ce 0x15341f18743078e 0x1f6c15987c70042 0x289c3eb40218fb2) (w 0xafe3e988dd0dde 0x1f1c01089cd0a9a 0x29bc3ea87db0566 0x861ff87cd1572)) (q (w 0x133a1ffc2a308f1 0x167231ac4ed031a 0x1f2a33ec6750dd2 0x16342c0837d16a2) (w 0x23d43808ad50bae 0xfe42ab80c111ba 0x1f141d389050e86 0x1f5429182b30f8e))) (q (q (w 0x21459447138fae 0x160c1b080bb075e 0x1a6c2eb858d0b02 0x30446e88f50e02) (w 0x1c7438987c90aae 0x148c470849906be 0x1f143ee8ab90faa 0x843e682b30f8e)) (q (w 0x272389c7db0fae 0xe042f1808503ae 0x13ec2c0860b05de 0x1c741fc80c10b96) (w 0x24141af87430aae 0x1f443e288e10932 0x168c3eb82b30f8e 0x843ed87131572)))) (q (q (q (w 0xc8c53948e18f9a 0x168c21185e4920b 0xd0415786de92cf 0x21455e87cb12ce) (w 0x16042c183610176 0xd7c38e8a6f0182 0x168c55c88e10f92 0x1f1c3e287db0e26)) (q (w 0x1f5c01087cd0566 0x1c4e2c687948dbf 0x1f4c470c4e51261 0x29bc15f86de93c7) (w 0x2af60fb89848dbf 0x1902584c0cf161d 0x2c1447a858d0d36 0x8bc1ca867c8c83))) (q (q (w 0xd642ee85d706aa 0xe0407883be872b 0x2c6e2d28580961f 0x4e42194b2986ee) (w 0x1c041ca41398706 0x2ae43ea852311ba 0x1f343e187cf0fba 0x1b7c3eb80210ad2)) (q (w 0x259c20d87ca872b 0x1c74042834105e2 0x1f1c47a8ad506be 0x2ec1b087d70566) (w 0x30417385810b06 0x172c55c8a6f09f6 0x1f143ed83950b46 0xf1c01087cd0fa2))))) (q (q (q (q (w 0x1b642b243958dbe 0x2ae43ea852311ba 0x29bc3e984e50fba 0x5624b3c3950fae) (w 0x44417883410772 0xe0420e841b010a 0xd7c38e8b3d06c2 0x1d0c47a8ad50fae)) (q (w 0xf1c2dd89cd07c6 0xc82042c2b30f8e 0x1f443e288c5147e 0xc8404287ca8643) (w 0xe542dd89cd12ce 0xacc3e386df078e 0xefa010c0210f9a 0xa9c20440858702))) (q (q (w 0x1840aa43218542 0x1f1c2a68020872b 0xc8c54340218566 0x1c7648b871c8dbf) (w 0x1ba2341c3190d05 0xd7c38e49178cea 0x10d422887650fae 0x1f74010843b0f96)) (q (w 0xacc3e3854d0f9a 0x259e1cc83888e3b 0x273605c80b114e9 0xafc58384170d19) (w 0x29243e985cd094e 0x19d43748ac313ee 0x1f0c3e787d706b2 0x843e68439086e)))) (q (q (q (w 0x1a3455c87d48d1b 0x1f64537854d0e3a 0x1a3615987c70f96 0x8451fc4910f99) (w 0x16fa346c68d150f 0x14f42f34ab98dde 0xbc452685069677 0x129c21a83610856)) (q (w 0x245e48b8b069687 0xd645a18571072e 0x29244fb831b057e 0x1f543eb84a71586) (w 0x1f0c3e785530a9a 0x1c742e680210f9a 0x1f4c15987c70d1a 0x8451f87d914de))) (q (q (w 0x168c58287da857f 0x10d42f2468d8b1a 0x1a32010c0210e3a 0xafe15f871d150e) (w 0x82346c2a70a89 0x1f1c2ab854d057e 0xda41d740218566 0x1c7646c8b54857f)) (q (w 0x2c1251fc3690759 0x19a41344a6f8b1e 0x2a1e06c82428cd3 0xad42ca80d30ce1) (w 0x28fc2b883af003e 0x10143e4874306d2 0x1f0c3e783c707e2 0x138c2b240d38f0e)))))))) (q (q (q (q (q (q (q (w 0xbec17a80d30cd6 0x2a2434d86e30dba 0x129c47a89330e22 0x1f4c0108b830fb2) (w 0x154c3ea85230aae 0xacc3e3854d0fae 0x1f2c01087c10fba 0x2c8c59c8a8881a7)) (q (w 0x15343eb84a70b1e 0x25cc49986e30f96 0x1f4c06987db1586 0x1f1c2a987d50aae) (w 0x2c1217ac7dd0566 0x2e0c1e383ef0e26 0x1f142ab80c10a9a 0x1f6c15987c70aa6))) (q (q (w 0xbd43ec81c101a6 0x34e01084a10042 0x29841f8845b16c5 0xbd453787da85eb) (w 0x2e0c3e887c5078e 0x2a2417880d30042 0x155c3e987d9094e 0x15343ee85530faa)) (q (w 0x1b8217ac2b30f8e 0x10d422d86ff05ae 0x129c54482f50936 0x155c3e980210fb2) (w 0x1f1c2a685530faa 0x34c20a87dd0566 0x33c34b815685eb 0x2c0c3e483830c82)))) (q (q (q (w 0xf1c20083ef0fb6 0x155c0608b830fa2 0x1f1c2a9854d0f8a 0xbd40e080d30566) (w 0xb0c1dd40d38042 0x34c25042c386fa 0x10044d740d38042 0x138e3e287d105eb)) (q (w 0x16b2069c02101a6 0x155c4f145959272 0x1f1c3eb80d30fb6 0x1f1c2a683c70566) (w 0x8601084a10566 0x1f6c3eb81f90c15 0x1f34069c5f70bf2 0xbd617a84a08567))) (q (q (w 0x17922d6c7d10f8a 0x16ac2f1460b8b56 0x173c2e886e48c83 0x1f641b48acb094e) (w 0x10041f881c10f92 0xbdc2f787db078e 0x15243e987d50942 0x842f887d70a96)) (q (w 0x173c2d687dc8b9f 0x150c2de86e48b5b 0x150e17b84a706d2 0x1e542d581f90de1) (w 0xfbc3e485430fb2 0x127c21a84691272 0x15243e987d50182 0x1f6c2fa87d70a96))))) (q (q (q (q (w 0x1f743e887c50b5a 0x1f1c01082b30b9e 0x8415984a10f96 0x150e30882688567) (w 0x1f5a2d6c0d90dd9 0x842fc85bd8a9a 0x17c42de45cf8566 0x17463ee82b30042)) (q (w 0x17442e784e30f99 0x1f6c2fa85bc89c7 0x1284159802109c6 0x82159c5cf0f9a) (w 0x2e043ed44e381a6 0x16f63e887c50bde 0x1f342de89090fb9 0xace159802109c6))) (q (q (w 0xacc01080d30e05 0x34e0ea85e28043 0x2caa271c4ad0999 0x10722dec59b0b32) (w 0xd443f245cf8236 0x1b861af871e8ba3 0x2592372c34f0fc9 0xd4c3fa46ed8242)) (q (w 0x1c4e1f983c28e07 0x1fd23c3c3510fd5 0xd3c3f547c186be 0xd4438f47c58fea) (w 0x1f3e3df8921010e 0xdfc1e2833b0865 0xf8c07487448fa3 0x278e24787f912e2)))) (q (q (q (w 0x1fd2537c2810bb9 0x13c45954a898dca 0x48c3764acb89de 0x1fac37087f48ddb) (w 0x6fe0df82768dc3 0x11ae237846b0559 0x2592582c1370865 0x2c8e3f78011001a)) (q (w 0x9d259cc4690bcd 0x79c0b74b43825a 0x1c59141e78056 0x41606181049647) (w 0x2d1e1d083990b01 0x1faa5a8c3990335 0xda44d54b53893e 0xe7c53849ab947e))) (q (q (w 0x2d56092815494e3 0x2d9e17280311371 0x2bd23c3c7870e3d 0x8641384af58732) (w 0x4cc097896496d3 0x1034151841096d7 0x10463f78b22881b 0x272591c21f04e5)) (q (w 0x169c2c14027804e 0xb41e14b6f8432 0x70a5c2c1571707 0x2e1e13982710266) (w 0x1e72575caeb14b5 0x94c2084b898be6 0x2e3610585729717 0x5ca5c7c2350449)))))) (q (q (q (q (q (w 0x77a5c8c0b30052 0x3bc4d24b938c9a 0x54a5cbca4b172b 0x23c5cb4b9981de) (w 0x29de0778a76972f 0x29f45cdc9670785 0x3d44964b9d859a 0x281409988f9173f)) (q (w 0x201c0ab8155026e 0x2e860598172940b 0x162c2c082350441 0x2e9629485d89747) (w 0x55407a81351495 0x252c4f48a7702ae 0x2e9c0458b96974f 0xb4a5cbc94b13d2))) (q (q (w 0xf141df8ba985ca 0x2eb61a9872c9757 0x162a5d7c37d0b15 0x2ec61be8581046a) (w 0xdf45d882210b15 0x2e5e2ad8b969767 0x27a409a81311495 0x3d407787a0976b)) (q (w 0x2ee62ab89e8976f 0x54c4a08091153d 0x27a45cb80f702ae 0xf1254fcbb911f2) (w 0x54c5ddc0b9067e 0x27a40468941176e 0x6bc0ee4bbd91f2 0x250c2a98875177f)))) (q (q (q (w 0x1f2c0c882430cb6 0x26644028157019e 0x2ef40ab815501ea 0x2ee45288a9f0fd2) (w 0x2ef647c89e9172e 0x250c2a98bbf1109 0x251c50282430cb6 0xcbc47c80f501de)) (q (w 0x120c3e6819113d2 0x2212502cb97177a 0x2eec4a04bc1835e 0x28144a0c15702a6) (w 0x2502502c8f913d2 0x23e44f48a05019e 0x250607a815691f3 0x294454f88f90fd5))) (q (q (w 0x23e65de84831772 0x5524f4c1351405 0x27d61978a6313ea 0x27d44f48091164d) (w 0x2f0440349f591f2 0x2816252850c9407 0x99a528c1ad0c01 0x9245064a299452)) (q (w 0x2c9e2a48a20953f 0x281e0ef8a0704c9 0x2ee632389250481 0x1f3416a81af03be) (w 0x282c50f80cf172e 0x16c5358275100e 0x3d40778a4b00ba 0x252c0a980f7141a))))) (q (q (q (q (w 0x2c9c47c8ba700e2 0x292c03f872d108e 0x54c0778ba701ea 0x80454f4a1f9296) (w 0x1914493826b1422 0x2e5c3e681af03be 0x4dc403811100e2 0xf141be8a0b0056)) (q (w 0x287c0a68bb5005a 0x2a7e4a588f9174e 0x7fa532ca6503bd 0xa04507893b0a92) (w 0x6440f04a0f972e 0x2e5c3e6855114ae 0x283c13386671286 0x22141138a0d0416))) (q (q (w 0x10941be8a0b153e 0x20c015802d078a 0x2ed40a688070eea 0x44409b81270262) (w 0x252c5d38071143e 0x287e2a98a0d91f2 0x28061058a011421 0x27a401883411419)) (q (w 0x28460ab88f902aa 0x3042c58a431111 0x209c2ab85b91106 0x27d43f58b970f9a) (w 0x44450f8885141a 0x10a41788131026e 0x30647c81551422 0x10ca4fac6cd0a15)))) (q (q (q (w 0x27a40a980b5067a 0x3040468091125a 0x1e42060c8f9141a 0x19dc139819113ce) (w 0x155c0b986790d6e 0x1c404686970aa6 0x9124f3c1530052 0x232e0c88a131196)) (q (w 0x232c52b854b1449 0x121c5cb87c7035e 0x25ec12248cb8182 0xb542a88a570322) (w 0x9d4400820b1196 0x282c03f805b0e4e 0x1e344f387c71386 0x2d44a48a6b01ee))) (q (q (w 0x3042438b970866 0x33c47c8a5500e2 0x292a465c1530052 0xcf402e884301de) (w 0x12140a980291196 0x199a465c0c1090e 0x295c1338191128a 0x2e5c3e38551141e)) (q (w 0x29924a2c0c1090e 0x82c4a282d5035e 0xdf41138a0b0f1a 0xac01683c5084a) (w 0x2ed4400876f0106 0x12145cb88430f8e 0x44403880c1090e 0x23e40988127026e))))))) (q (q (q (q (q (w 0x19e216ac8cb029a 0x2ecc3c681af14ca 0x25240ba89970d6e 0x1a5c04885530f22) (w 0x4d4098814d05aa 0x23e44658111026e 0x3bc3a042d580e2 0xb540ab44878e9a)) (q (w 0x264c0d78a808f1b 0x218c43081370322 0x23e42a9855702aa 0x2e5c3e4894b05aa) (w 0x1f1e06780c1090a 0x1f9a465c13502a9 0x232c48e80f30f8e 0xb54060848511f2))) (q (q (w 0x280433c40c18f1a 0x6443c88bb3035e 0x1adc33b8111026e 0x5d42a9855702aa) (w 0x33c46589c112ca 0x5223e3c0f501ee 0xb1c156494588ce 0x3043e38ba69293)) (q (w 0xb5447c8b970f1a 0x30409881548183 0x89a060c8f905aa 0x62c4f6419d833a) (w 0xc9c23c42d58326 0x15d23c6c5e50bc6 0x69454947c78416 0xd0247cc1dd048a)))) (q (q (q (w 0x27dc2ba494b85e2 0x264e32681dc92f7 0x22424e0c20b047d 0x12dc4f649e78aae) (w 0x1dc0f04a01851e 0xefc0168ba89417 0xac1134a0d878a 0xf1c590419d833a)) (q (w 0xd7c1a98946941f 0x28461c38432928f 0x287e09880b502b1 0x290e09384670861) (w 0x292e07980ed1239 0x2bf41c3839b0861 0xc00580fa94af 0x2a061eb870a94cb))) (q (q (w 0x220a54fc39b070d 0x3944964b218322 0x80c13d8264964f 0x2e9e3d383fc972f) (w 0x3025d4c07102ad 0x15042f3402f805e 0x6bc25385088a83 0xca40138340976b)) (q (w 0x3025ddca610646 0xb944dc4bbd893e 0xe5604683949373 0x15ca5e0c12302a9) (w 0x14dc2f14bc3894e 0x144c51b85e4978b 0x2dc43ca85b90bc6 0x160405d8bc5052a))))) (q (q (q (q (w 0x28de5a385a30b06 0x168c51b84c30bc5 0x1304574871a946f 0x2ec51b85cb0466) (w 0x168c2c18581052a 0x20041a98720946f 0xd7c1a78726978b 0x2f265d68846978f)) (q (w 0x25a2324c64903c5 0x2c843f549698322 0x2f1e5e38bac9643 0x29823c3c7870fc9) (w 0x253409b8a710bf6 0x154c20083f10f2a 0x2d1c2c082950182 0xc1422d84308bf7))) (q (q (w 0x3644b18244929b 0x1d4c42f8191056e 0x258e3f788911096 0x258c53081371299) (w 0x154c20285550e2a 0xf1c14a82010802 0x160c05d85b90bf6 0x147a38ac58106fa)) (q (w 0xc1438d853b0372 0x212a29dc2330552 0x22042a9894d869e 0x16e429d82ad1132) (w 0x216a29dc2950176 0x1b1a4b1c865069e 0x1d545e5c0d9156e 0x2f3643088830fe2)))) (q (q (w 0x154c4238bcb0e95 0xaca5e5c7e51086 0x197c3e282b393aa 0xf1c15b83ad0d3a) (w 0x154c5e68bcb12c6 0x1c5429d84070aaa 0x2d1c1b0820106fa 0x160405d85b90bf6)) (q (w 0x4940a944078b06 0x22f42f989328a77 0x17c44994715869e 0x24ca4b1c887111a) (w 0x258c38a88510bf2 0x38ac2b3124a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(13,846851935645522180025751257095),(16,11677712430),(19,896299898462388364),(23,95),(25,118211594215559),(27,84628054184646193696653329),(28,381132868086438622483239765877504878977034),(41,129660024460957366941220875),(66,1094493471136465043),(85,916177787583101432530488442964),(87,121508115734677),(94,8043744272225300602907),(96,1835103),(105,16980541613),(113,118211795427475),(130,46528578015425499687696590346813325320),(156,1094495119531794579),(178,80273610948643),(183,100067236438150),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(188,14905419600110310195234),(189,873793445264703622),(190,873797843311214726),(194,13087703212),(203,10847144912192706764806),(205,981902380739747986),(206,599232499111764944048062873743),(209,1950115816007843848),(223,1058448728715903115),(224,1094498417932353582),(225,1053937981860438154),(226,1053944579064422538),(243,12215181455),(246,9150598488138068852888),(264,11289920813158069854226),(265,11289920815357093109778),(272,837769598330101906),(273,1089973376620331187),(274,1089971177462849682),(275,8929061901822569136274),(280,15385107008019447037972),(296,16242229475),(332,14794739153262386675778),(345,93699757690744717305110578),(351,103367400751576146292432918),(352,12027736546106405347334),(353,8966104026902922125513),(360,963883583378350214),(361,1035941177416278150),(362,17115838850114959986196219847254360074),(378,1139547610225057986),(382,12175256455500821782538),(383,2150183031385254387290908018622474),(392,981897982156300426),(393,1053955576194228362),(394,1053962173263995018),(397,1630361895557636173),(400,1117015867454570701),(440,12470404365078758055954),(441,2312442308819152052944432278290450),(442,12470512453668838203410),(444,1693419988130209817),(450,1117027414004367540),(451,1089988771796639890),(452,1089990970819895442),(453,1089990970954113170),(458,13893197963),(469,10403078286),(485,1062978718233084003),(490,127008090284167),(510,8412728726838417309849),(511,8265136760399987286172),(515,41377170878460200864591796049293287606),(518,1117015867454570648),(520,100067639132214),(555,2515266406971510306941989988876316),(565,8412728729037172129949),(573,1135030266232520860),(574,13892763787),(579,5608490317826732245016),(596,194620672491619),(597,194621209362531),(598,194621209395299),(600,7896156823134823178374),(601,133056612294850),(602,1135043461982863540),(625,108211921663782136115421254),(633,316950433268988321034756644893),(634,13208337187768711635019),(635,846785747288966696202599587919),(637,75264635363109006095352008),(638,136355549880520),(640,8301611362649199501406),(648,118757524668551),(654,8670992152169519997106),(663,13429788193594314162220),(666,11585118278274758623261),(669,12550643862),(672,139102986543277),(673,1950091627960025114),(674,1080994218401956012),(675,1135039063399170220),(714,76473229087284363116740802),(718,13724918087124272185396),(719,13724936101522781667380),(720,13724936103172250435636),(726,284754017687187866719820660761),(729,138555110105300),(730,1135043461982617780),(731,316947410474823938545774420047),(732,102266796662930),(734,20771641895413477735266988153133924386),(743,104575551798932480008347677),(744,927841585306451985),(745,1247046469598402444111371694857565554346160134192789567782743683227720),(757,1094495120471548054),(758,28992077918),(765,616567893005291959274073186399),(766,990912329109119178),(767,14315123789751604543522),(768,14942159955973048975366),(769,133605831188693),(770,15089733908562725388294),(771,15089887040847405711394),(772,1094498968963555482),(773,139104530170037),(774,1204366),(775,139104597319899),(776,3547451),(777,15235301551),(779,3252489),(780,14647165183078376472610),(781,3350797),(784,3252501),(786,3318037),(787,3186967),(790,3514649),(791,13097485548602093813766),(794,13208413748962376736809),(795,3187043),(796,3186983),(797,11745312907),(798,24898437214),(799,10884029409635961733186),(800,139104530301109),(801,1080981564085100561),(804,4722789847075960176654),(806,3547439),(807,3186995),(809,3285347),(810,16616688732438838669006218255830958086),(811,2974007),(812,1914089222441615402),(815,3547447),(816,118211594494102),(817,120410617782426),(820,1562782060006162458),(821,9298280542513307254996),(822,80273610948709),(823,3318087),(824,2028448957264014187361744988487686),(825,3318099),(826,14942313105852063088706),(827,1035908187906162790),(828,1089951383434608754),(829,15052993570294320398402),(830,2434178864865468816033824912195636),(831,1080944184179867760),(832,3187019),(833,32039412249651836778266630),(836,3481935),(837,3514703),(838,1080994218402029740),(840,702641815480746012),(841,63145348290971402350547985950191345693),(843,113809252540462),(845,3514711),(848,282281160218219458583758716934),(849,5534599734548390174802),(852,15101255881),(854,1040449725516931207),(855,1116972981198831736),(857,103670111835338168452448288),(858,3514721),(859,1053922586415644778),(860,125903880405126),(861,15705358563),(864,4722789871818260496410),(865,1094498968359362743),(866,1117027414004408500),(867,103366736668787293322403865),(868,8302016731700807188618),(870,2973999),(871,8412728729038447247554),(872,1053937981860438159),(873,139104597450925),(875,563003285842886688),(878,3481969),(879,8412710709141305884866),(880,1080987068086222902),(881,3449203),(882,927841586380546102),(886,819741454247182390),(888,98967724851246),(889,113945981302062516437450784),(890,1843289),(894,123709555318987),(895,1013422079767593006),(897,1080963971429089297),(898,102266595106962),(899,114852675792889122835365948),(900,576527280542302296),(901,13872496542763753201752),(902,12765709902292852490266),(903,1843293),(904,28455207006),(905,1013428126947156118),(906,41875550200192455823778367861330206770),(909,8412589094907325808786),(910,8412683683694915371161),(928,684627416971264024),(945,824256598411174023),(963,1008919578443644982),(964,1657391190910009385),(966,9335151502766045298844),(968,837749804301860922),(970,9003105606939157643476),(972,4722929499351238295640),(974,4722803383716721393696),(976,981864992377716826),(978,123157382692910),(979,15101173917),(980,38689094629935189986861085),(982,23287824478),(984,38689574254288856049926223),(986,20106703344301110340738612848971055138),(988,963870386151424146),(989,16712114401),(990,138550546104444),(992,1080963972637048849),(994,1080987068085690422),(995,13651113095329265180727),(999,819733753772818478),(1000,66196621656182437750923407),(1122,1094495120471548102),(1123,1117005965339533409),(1124,1117024664017289336),(1125,14698004619),(1126,2941231),(1127,9150621011627119288416),(1128,9150621011629736509529),(1129,9150666047626010296409),(1130,3449209),(1131,4612231016111888195672),(1132,8412692696941886718105),(1133,282280554095039643588122443794),(1134,27717009502),(1135,38690090808156714751541270),(1136,4722911480553876996184),(1137,3383611),(1138,1080990364070625377),(1139,2028448957264014187371642338213922),(1140,3481959),(1141,1914086473058533414),(1142,25301090398),(1143,38690090862213657397018712),(1144,1360143716006092842),(1145,8855419025868775497821),(1146,28723642462),(1147,13892788359),(1148,767614105156092543089858887702),(1149,1360145915297783822),(1150,8965991420966902775942),(1151,2170465435547780508135207559380998),(1152,2028466290842674116885172300431366),(1153,14020088512500382261301),(1154,8412710712439840768194),(1155,2028466291749516060052333485178886),(1156,16980386011),(1157,1139547611231568050),(1158,139100771680409),(1159,15101141145),(1160,16711950489),(1161,14429659278),(1162,14429667481),(1163,503638508511097500995821946896978467684418),(1164,84672663699510),(1165,13892968602),(1166,963850593868234838),(1167,1013428123927216264),(1168,819733752497750062),(1169,15369183352),(1170,3449143),(1171,3416379),(1172,3121499),(1173,1134987379708313724),(1174,1008886590141939808),(1175,837755852756664378),(1176,576527279736995928),(1177,28186771550),(1178,13097638680886774136866),(1179,1139536065151385753),(1180,9335079445721964413122),(1181,16980345005),(1182,119861130412127),(1183,1139534415145410646),(1184,14429569159),(1185,3481903),(1186,1139531112785330316),(1187,8264798949191550115857),(1188,69823878766432928203858114),(1189,113812742193227),(1190,125907906732129),(1191,1053937981860438171),(1192,1035943925054292115),(1193,64080595611984007657504902),(1194,1117016417008984216),(1195,563003285842837578),(1196,14765744323),(1197,3383607),(1198,2810167),(1199,16980418780),(1200,3449175),(1202,819735405792378934),(1203,1089990971155439762),(1204,4722830405312002252814),(1205,3947873480190233624590),(1206,188569398591502),(1207,9335079443522806939842),(1208,9150593984536427307062),(1209,3416445),(1210,113811198787734),(1211,13892796555),(1212,13893066891),(1213,1878064824006098994),(1214,138550545711150),(1215,6899902018972895789110),(1216,117659825176662),(1217,14315123807345938333762),(1218,102815881175164),(1219,16980476133),(1220,2072805),(1221,10336018579),(1222,12550611091),(1223,16309330098),(1224,120409073827982),(1225,238047421874214),(1226,78624410157102),(1227,7932924192900087103622),(1228,102814740168794),(1229,102816082477195),(1230,14430003350),(1231,4243016879570600280086),(1232,18136064257745605194104854),(1233,1139547611231699122),(1234,14698070163),(1235,3416411),(1236,2842967),(1237,284754622187009192525403045914),(1238,1896072624640409638),(1239,1139536065151434946),(1240,136354475286653),(1241,136355549806721),(1242,1117015865105063990),(1243,113813010628679),(1244,1035947225669755014),(1245,990912328639307915),(1246,8486484121853924925523),(1247,13208413754460270542886),(1248,1396179110363324454),(1249,927821796849270862),(1250,8634085096041432768608),(1251,1117019166458519654),(1252,16309330130),(1253,102816619602090),(1254,1040449725315375251),(1255,9298167939323382202461),(1256,94905289007684416478355482),(1257,136351657074840),(1258,1396172513025081391),(1259,13892796561),(1260,8486484158686758821927),(1261,11326598117525976858630),(1262,4280162592937524740118),(1263,14429692051),(1264,1121520016703504534),(1265,9150404798711757217846),(1266,12550840474),(1267,15369625702),(1268,1008926723457204320),(1269,70730278001252019864174786),(1270,2028404384168011861222355525255174),(1271,15101288653),(1272,981863342908588048),(1273,133605831123122),(1274,1364650067902414890),(1275,3416435),(1276,11142315338119445266446),(1277,14351864145614343323654),(1278,14698127502),(1279,13651153631026661179442),(1280,245127845437653925773738852358),(1281,8634085135073625366571),(1282,1630427866859126826),(1283,2213875028714106208270),(1284,9150422825756194070571),(1285,1360130521329614865),(1286,8486470663288824971407),(1287,118207567044679),(1288,73148092724476231900414098),(1289,11142297321521912561678),(1290,10335928343),(1291,13208332681418425950255),(1292,3121467),(1293,14698373298),(1294,13892763783),(1295,120410684416142),(1296,1080987062314328081),(1297,14161232019),(1298,1080977166776778769),(1299,13872528070709923864664),(1300,2213875031463086571546),(1301,166035852746794),(1302,13651108582383788974135),(1303,76472970792326687528386754),(1304,15101296729),(1305,16617195862012337906097615151594356742),(1306,3039535),(1307,9335174031210683580598),(1308,16980344949),(1309,16979501149),(1310,990912328639144083),(1311,103367400751576146292432966),(1312,3481963),(1313,139102919409821),(1314,11585073225236054728730),(1315,13355929156954310008879),(1316,3416427),(1317,963870935705796694),(1318,16980344941),(1319,1950091627960090666),(1320,1002751381274109157571668623366),(1321,139104664518869),(1322,14698438810),(1323,599229175598864247485581377675),(1324,1163291),(1325,13356005721448725102666),(1326,114852675792884724251983932),(1327,221199),(1328,9187505493132019597506),(1329,12282183827),(1330,963870386017198219),(1331,15101239507),(1332,2515308503280075497729613917339700),(1333,1094495120404332698),(1334,3449191),(1335,114852675792881974466011165),(1336,68917073748282960992862402),(1337,8412710712439907877058),(1338,1040449725517127830),(1339,120410952851598),(1340,113813010702471),(1341,8412728726839155589314),(1342,968389382498336903),(1343,170977212579878),(1344,113643491678320666228744217),(1345,24361566302),(1346,68917073721253115616313494),(1347,1396163716931960857),(1348,1080977172481187894),(1349,12013715603),(1350,100616455241875),(1351,13872528070710125060121),(1352,7933050325029493072014),(1353,102815746965555),(1354,1026944424528675010),(1355,111225898279994892151971879),(1356,1035935120370294823),(1357,134156727500883),(1358,8486326530506415587462),(1359,1089992620221554834),(1360,1035928531287302278),(1361,10335953035),(1362,16711950551),(1363,1094477526070509718),(1364,13892722715),(1365,131953543463056),(1366,7379382256351304581254),(1367,7379382256351170355334),(1368,13892763793),(1369,123709488259223),(1370,84672462856331),(1371,188569935560726),(1372,15200693644017212915800),(1373,69521204589670402503540930),(1374,102814606041212),(1375,13577380167729594327144),(1376,123314123386402266375880770),(1377,27918336094),(1378,38690238350587407785787421),(1379,25569525854),(1380,4722929496601989464156),(1381,20771641885508748347590385332159676450),(1382,70730278001249820706291850),(1383,113809789468811),(1384,1950088878576943126),(1385,118211594469465),(1386,3514715),(1387,8929215044004330725581),(1388,4722789854223926706202),(1389,4722789853673566847002),(1390,1843413),(1391,576512433041326102),(1392,4722789869067065245721),(1393,16617114724944771795730637837180223498),(1394,38690238400127003955519517),(1395,118761685926023),(1396,139104597401773),(1397,896342341883292443312474710090),(1398,136904298954967),(1399,103366958029716727928578070),(1400,569520428081687583222958457026),(1401,13208413754460270772294),(1402,981904030141407383),(1403,16617195862012035674647215093927985158),(1404,76473302901271258924990638),(1405,1058469622188753101),(1406,986403780672577675),(1407,8043618171440365387911),(1408,4722789871818260430874),(1409,76171477315282266889027794),(1410,120410617757883),(1411,921139219441970303187357958226),(1412,12618523288958145331287),(1413,12550815901),(1414,1228939),(1415,1094493471136735379),(1416,1040450275608510671),(1417,139102986543307),(1418,12175256455500821782571),(1419,118761685827719),(1420,1228827),(1421,1121529913046376658),(1422,1121520016971981005),(1423,10067517575),(1424,8486511180284925698087),(1425,133603213394067),(1426,128655411265710),(1427,8264830478787793731680),(1428,1121529913046393045),(1429,20771479616325677961960456857401491490),(1430,1261591),(1431,221207),(1432,118761685434451),(1433,3039579),(1434,102814673133707),(1435,968389378673074311),(1436,139104060448981),(1437,139104395952333),(1438,118761685926041),(1439,9335079443521531822237),(1440,10066550799),(1441,120409073991837),(1442,114852675792886373922201692),(1443,133605831155925),(1444,8929206035155875692742),(1445,4908922546521090517159659309727938),(1446,12766097210211606159386),(1447,12766097243746845032539),(1448,981904030141407378),(1449,120958493655094),(1450,12550643854),(1451,623996742166823858302160109778),(1452,1139544311555875029),(1453,1139544311555596466),(1454,120960977617053),(1455,8929264565456209068167),(1456,1040450275608019079),(1457,8929215044004330766538),(1458,8929282601297611768013),(1459,1035947225669755031),(1460,133603213615274),(1461,842273196279382070),(1462,16617195862012035563948715911860674566),(1463,1121529913046163637),(1464,9187505488733838868674),(1465,9187505488733100589209),(1466,139103993299117),(1467,139104932823221),(1468,139103993299149),(1469,1089973926376145066),(1470,16242270435),(1471,4722888963654916227154),(1472,9187505493132153921730),(1473,972895727079514247),(1474,118761685434503),(1475,1053945129088696492),(1476,4612122919274464084000),(1477,100067102105654),(1478,13651113095330338922551),(1479,1103514961828012178),(1480,873796744135172234),(1481,238047421874190),(1482,14698602643),(1483,11585118260682304167978),(1484,14429667475),(1485,73148055835491134084399250),(1486,73148055835488931839885447),(1487,8265109701964690702432),(1488,873796744135131270),(1489,8966135548799832473746),(1490,114852675792886373519163437),(1491,8412728726837745918105),(1492,1228815),(1493,8486470663288824971398),(1494,1008885488952279119),(1495,1094498968963571890),(1496,1094498968963571893),(1497,73450582456316567458594962),(1498,109412029912708484048576559),(1499,981902926401323098),(1500,166579703005206),(1501,41376846315334957961761766466668077198),(1502,1802335),(1503,1360145915297783846),(1504,10537255051),(1505,13651113095330943262770),(1506,927843787484307514),(1507,1008919575893254223),(1508,1008919575893254240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a24b1c7c50fc9 0x2f364418bcb869e 0x258c38a8bcf909a 0x1e541f885530aaa) (w 0x28dc2dc85fb080e 0x160c2c080bb0402 0x114424c4407968e 0x15242a884068bf7)) (q (w 0x9d40308310880f 0xdf40dc81d50a3e 0x154427d82a10aa6 0x8cc38d85b90a92) (w 0x160c2c082950176 0x1c5620385cb0982 0x214445482b70671 0x2f4e09b827497a3))) (q (q (w 0x13ec15187150f2a 0x1c6c0dc85490aa2 0x172c2dc82330982 0x160405d8295080e) (w 0x293c2f644078b06 0x3400386788e2b 0x7bc0034a4f913a 0x2f5e0f7871a97ab)) (q (w 0x202c00680070f21 0x2f6e09b827697b3 0x3945eec08f02ad 0x2f86098898a97bf) (w 0x2f8e4e1834f0cfd 0x1c825f2c34f1131 0x2f625f3c80106a2 0x5cc1374bd98022)))) (q (q (q (w 0x2fae0b9827097d3 0x10d422385e70ff5 0x2fbe099827497db 0x2fc6212839b0711) (w 0x2fce2f183a30709 0x2fd62c189f30b65 0x2fde045808f02f9 0x1612379c6f30b85)) (q (w 0x2fcc5ba4bf98172 0xe6c0cd4bf38a72 0x294e529838497f7 0x2ff642a83531175) (w 0x24b25ffc08f02b1 0x8cc1384c0186a2 0x12d652984b49807 0x1c62512c3511449))) (q (q (w 0x1e12529c77f06be 0x24b2602c43b087a 0x301e4038133025e 0x2832604c3530cfd) (w 0x202c00846ad8d5a 0xdf409e4c0b825e 0x303e07b8156981b 0x1d963b2815d0e85)) (q (w 0x30463a3815d0ed1 0x304e422834f10ed 0x30563c183e30e7d 0x305e43d83e30e9d) (w 0x1da25e2cbc51021 0x12aa60cc807087a 0x26ba60dc6070d7e 0x2a5260ec4a107de))))) (q (q (q (q (w 0xe045d54c1f8f4e 0x2e660978b989843 0x23c043808b0029 0x30961a787369847) (w 0xc4e21986630625 0x265a613c35f1161 0x9540034c2981ee 0x1fc04189969857)) (q (w 0x299c1c44c2d81ee 0xb45cd86ac985f 0x4cc09b89970122 0x30ce1a887349863) (w 0x21f261ac3510e55 0x3016602877308a2 0x1ce261bc3511089 0x178a61cc73d0b1e))) (q (q (w 0x2cd40aa4c3b8ace 0x152c35d4c3d8266 0x8cc1374c3f8a92 0x5545c882729883) (w 0x310e2d185e29723 0x1fc2359c6b3057d 0xadc3f84c45894e 0x2e4661e8b90988f)) (q (w 0x1c7a57bc2b915ed 0xd7c38b4c4980ee 0xbcc4834c4b8ea2 0xd4c3a54c4d85f2) (w 0x31461938544989f 0x314e2f285e3037a 0x1d2a62ac2391806 0x4cc0aa4c5786a2)))) (q (q (q (w 0x316e5d0815298b3 0x5140a3832900d9 0x2a6e2c68a9a98bb 0x317e39a83531161) (w 0x31864238bad110d 0x318e42183510e51 0x1c9a632c351110d 0x28965128c25984a)) (q (w 0x288c1894c6198c2 0xa8c23f4a238016 0x30144e74c678542 0x31a61a8884e939f) (w 0x1cc2635cc67093d 0x2fe45914c6d86a6 0x178c62885e497f3 0x28c621a8a3098a3))) (q (q (w 0x1592637c42517f5 0x15ec1284c7189ca 0x31d6371857698e7 0x31de601894f13c9) (w 0x10ba63cc2f7083d 0xbac27e4c7b825a 0x14222e4c5c918fb 0x17dc4614c7f835e)) (q (w 0x1c42640c9b1111a 0x2c02475c4a711d6 0xf5c3a34b018236 0xf5c3a24c83902a) (w 0xf5c3574c858ff2 0xf5c3a84c878e82 0xf4c4454c8987a2 0x1d32645cc890eba)))))) (q (q (q (q (q (w 0x2a32646c85b07c6 0xd842c54a8d81da 0x322c6468868991f 0x1d2c1e988429917) (w 0x324e4cb891c9923 0x32561dd82e71575 0x325e44283d30ead 0x32663ad83d31111)) (q (w 0x128264dc34f0eb1 0x4435b4c9d87fa 0x95444a8c2b001a 0x32861a7881a993f) (w 0x328e21a842f139d 0x1042652c1f90821 0x117c24f4ca783ee 0x32ae2378c9c9953))) (q (q (w 0x29c24a2c1271289 0x3944b24cad87de 0xa5c2594caf81c2 0x184e14b86128967) (w 0x2fc257ac3b515e9 0x3dc5254bf18172 0x2e2e1268b8a9497 0x2412644cc891919)) (q (w 0xa5436f49058526 0x32360738cae8dbf 0x1c1a38dc0110e35 0x17c452e47078bde) (w 0xafe24482be94bb 0x13da657c0e5163d 0x30401044f78916 0x28060b68a009963)))) (q (q (q (w 0x27aa5f9c17f17e5 0x272458149eb92b2 0xdce14683729607 0x19f25afc00516bd) (w 0xa2c17f467d897a 0x16de24585b685ff 0x1ab262ac17f18a9 0x4c451146ad8052)) (q (w 0x23be2fa88ee9447 0x1e62557c003155d 0x123400d47998bde 0x2cae25d8b2a8037) (w 0x16f2565c4b91595 0x59c16a45bd8976 0x1ed625c87b485ab 0x1c6a5a5c9591695))) (q (q (w 0x1214363471b830a 0x28fe2448a3e8d8f 0x2de25fcc21f17f1 0x122c3d84b7988c6) (w 0x26ae24489aa8f63 0x1f92659c1d10a89 0x15642ad87f115de 0x184213831495df)) (q (w 0x2f664058bd8996b 0x32de4f985b50b05 0x317259bc029166d 0x31e00580c70242) (w 0x133a62ec435085d 0xc57f4cb9894e 0x1cf265dc15915ff 0x1dba65ec85706a2))))) (q (q (q (q (w 0x128265fc71906a2 0xadc2684cc194c2 0x331635f84ac9987 0x1bc2663c3510e65) (w 0xadc4574cc98496 0x4845314ccb90ae 0x333e0768170999b 0x1ccc668c3531099)) (q (w 0x33561a9873a99a7 0xd4442a4cd790aa 0x2c34047867e99b3 0xd4c00a4cdb82ae) (w 0x241424f4cdd9386 0x22bc27288c299bf 0xa6c14f81ec99c3 0x338e043815683db))) (q (q (w 0x211a672c2b5120d 0x339e39683530ab6 0x22fa674c2810e0d 0x22d2675c8ab09ca) (w 0x19da676c8a709ca 0x7bc5ea800d0022 0x33be448824b17ab 0x1c00680110d5d)) (q (w 0x92c1278cf19142 0x292c4ce4cf383de 0x21aa67ac009123a 0x143267bc8670b1e) (w 0xe741df4cf985ee 0x1161778044873b 0x9ca177c32b00dd 0xcae0bf89cb129e)))) (q (q (q (w 0x15c24e5c21b17e9 0x12d43694cfb86d2 0x11bc53d46d38a7e 0x33fe142817899fb) (w 0x228444e858f1149 0x24ac2c78a4e9a03 0x1c00680110d5e 0xd4c4294d019a02)) (q (w 0xd4c42b4d038e72 0x3400881749a0b 0x1c6a683c4bf000e 0x341439e4d09842a) (w 0x22f42c788b89a0b 0x34362c787f89a17 0x2bca642cc850fcd 0x13942e04d0f894e))) (q (q (w 0x344e1be85809a23 0x10c268ac37d15cd 0xc3c57e412d825a 0x2df65be851e95fb) (w 0x178a68bc21b04e1 0xb9453944b5896a 0x29ce1df83c5133a 0x34660dc8d1717e5)) (q (w 0x19ea68dc59b11cd 0xafa68ec607068a 0x1a341c24d1f87ae 0x12d2346cc51096a) (w 0x3172346c68d03aa 0x2b1c3834c5d86c2 0x2a6c2ed4ac78bde 0x237456a8701083a))))))) (q (q (q (q (q (q (w 0x36446f4a9b91ea 0x82c12048df87ae 0x17c0318a6a9a43 0x348e354893880c7) (w 0x121e1d380f5090d 0x1d4c00680110e81 0x1ada692c753000e 0x2254008800d000e)) (q (w 0x4400381709a4f 0x93c6838cb69a53 0x3400389c29a57 0x1f92696c84b0022) (w 0x23ea697c84d0322 0x7724fac1af13ea 0x23ea51ac573146a 0x300400a4d318c9a))) (q (q (w 0x300600680071a5a 0x64463f8657047d 0x1bc62a786f08caf 0x195a699c2550a7e) (w 0x2f6232bc20b094e 0x152c33b865704e2 0x268c33c81711a66 0x1c6c00880071a4e)) (q (w 0x10446838185001a 0x130c29085310a7e 0x2efa32bc24f04aa 0x82c11f865b1286) (w 0x152464f4d338322 0x293c1388bd91a66 0x5cc0b886771346 0x614683824f0822)))) (q (q (q (w 0x261c0034d3384aa 0x34ce32b82551a66 0x195c69989870019 0x261c0084d3384aa) (w 0x152c12a86571a66 0x214a32bc2550de2 0x7e432b46f180ee 0x1f7c0d787f28caf)) (q (w 0x34ce06783be930f 0x1a44496843d0f41 0x44003892c9a6b 0x57c00a4d37801a) (w 0x57438b4d398d22 0x15c0364d3b82be 0x52036c14b028e 0x220469b4147801a))) (q (q (w 0x4400386769a6f 0x293a69ec891001a 0x264c2f64a4f8022 0x1fe40c888ac9a7f) (w 0x350e69885ec9a83 0xdf43318a73085d 0xb9c17588c49a8b 0x5cc1858c9485cf)) (q (w 0x23142c284d70166 0x24141d186031a2a 0x351453582e7055a 0xdf4217866314aa) (w 0xbae238849a85cf 0x8fa64ac5f10e21 0x8645ad4a7f94fe 0x35260dc8d169a8f))))) (q (q (q (q (w 0x54a6a5c3a10b65 0x64453f4d4d8052 0x353e104824494ff 0xda43e34d518142) (w 0x131426085ca8f8f 0x35560c888a69aa7 0x355e0f088fb0fe6 0x2c0a6acc52318fd)) (q (w 0x356e14b8295053e 0x1b226aec1b71a2d 0x107a162c091058a 0x23b42e046698cd2) (w 0x357e22486748d93 0x4945c8cb9102a5 0x11362268d5e9ac3 0x357e2c7859b1835))) (q (q (w 0x7740ef801d032d 0x358e09289d6832f 0x262a094c1291239 0x18e40cb4d658242) (w 0x6442674d678bfe 0x33dc5c64d6989ca 0x21c0aa4b8d90ce 0x35b652085089ad7)) (q (w 0x32526b7c1231545 0x17b26b8c5231ada 0x1e9c64e45438a86 0x33c08881589ae7) (w 0x162c4f9819a9aeb 0x1774281841e93e7 0x35de2a788648a07 0x210a6bcc70f14b9)))) (q (q (q (w 0x7d443283530ab6 0x210a6bdc1f30e52 0x1b7464a4d7d86a6 0x36060178ad89aff) (w 0x360e56c8b2f15bd 0x1c226c2cca910b1 0x269c5a64d879916 0x97e12f8ade969b)) (q (w 0x173a6c4c471093d 0xe442d04d8b887a 0x361e0608d869b1b 0x12c26c7c11f15b5) (w 0x54c0aa842f0052 0x1792258c111017a 0x82c56c4d918b46 0x3656532813c9b27))) (q (q (w 0x21926cbc2551301 0x366e4308d998a96 0x197c1048d5115b1 0x12ac63f4d518bda) (w 0x8fa6cfc5291b3b 0x7e44c04da18312 0x369625684ce9b47 0x62432a4da78d7a)) (q (w 0x36a60d381ad031e 0x624386804b0ca9 0x27f40ee8859031e 0x9a4140827f0ee2) (w 0x77c0388a5f04d6 0x2b543cd885d103a 0x1934561892711ea 0x216c2f980c10bda)))))) (q (q (q (q (q (w 0x33c0c882449b57 0x15440a988611b5b 0x36c62a888609b5f 0x1f9c0f08db38322) (w 0x17cc06085ed0c9a 0x6bc431886b10b6 0x36d66bd87c91006 0x55c6dbc0cf0485)) (q (w 0x36ee03881db1b73 0x17b432f8dab1b6a 0x200c6bd87c90fce 0x21ac42d85f30182) (w 0x36d60fc8d969b57 0x6446dec54b10c1 0x195403987289b7f 0x26040c7818903ee))) (q (q (w 0x9fc12a81dd03be 0x217440e8adb04d2 0x193456189270f36 0x29746cc4dc18bda) (w 0x6bc38a4dc390c2 0x21841318a128e2b 0x193408885511b5e 0x1afc6cf4a138cbe)) (q (w 0x63c0c486050caa 0x6bc38a81e30322 0x29243268a1310c6 0x217440e8ac30bda) (w 0x47408f85690f36 0x21a42f78859005e 0x367e088815500e2 0x260c0f1818f13f5)))) (q (q (q (w 0x218c2938599035e 0x193450985dd0bb6 0x207456185ed12e6 0xbc2f7879b10ba) (w 0xab408b811305ae 0x116c22f84590ee2 0x1c46cf849f086a 0x207c42f811102aa)) (q (w 0x1c40f0452790d2 0x134a6cfc1551427 0x1c46dc4daf895a 0x197c1348da903c2) (w 0x17b456c89270c9a 0x1e6c42e881d1586 0x36ac29388690bde 0x1f9c6bd87c910d6))) (q (q (w 0x331431a45279006 0x18d610486550c0a 0x2472293c02f0a4d 0x49c090893d143a) (w 0x24f60a9815700b2 0x24943888243019e 0x17b2662c6471286 0x371632f8db9805e)) (q (w 0x77412e8dc7847e 0x15444308191198a 0x1432662c7e70f92 0x90425586550096) (w 0x55c2ff80cf0c6e 0x1c40c8818f0312 0x193432f88fb03ba 0x6bc56185ed1492))))) (q (q (q (q (w 0x3314431802f1b93 0xa0413f827b0ee2 0x207443485ef0a4e 0x21ac3f3879b10ba) (w 0x35ec3e485691006 0x18042748da68a4f 0x1ec0f04cc58caa 0x69c0888ad9198a)) (q (w 0x23a40ee8d9f035a 0x17c464a8d511286 0x1524017884310ca 0x217440e84ff0aa6) (w 0x33160c885690f36 0x354624f845b1981 0x32546d3cdb510c9 0x218c5df802f1286))) (q (q (w 0x3662662c191198a 0x5526ccc943192a 0x6bc6cc81111456 0x3314430855110c6) (w 0x37042f88d9a9457 0x154443181af1456 0x3302515ccc510c2 0xbc5154cc588de)) (q (w 0x6445054a2b90d6 0x15442a988611086 0x32546e4894310c6 0x15a43cd885d103a) (w 0x33145de4d998be2 0x21940fb87291b32 0x1dc412a8db51302 0x28ac140827f04f6)))) (q (q (q (w 0x28ae435881f10be 0x238c380870f1b85 0x1f9c5158526977b 0x35ec3e488031b56) (w 0x28ae662849e8a4f 0x367a662c2810ee2 0x64456c8d998222 0x2cbc1224d9b805e)) (q (w 0x191c4938925148a 0x6446cd8d9f8c8a 0x37063f388670416 0x219c1058d991451) (w 0x4746c287709453 0x12a44ee41138226 0x6b408986010d7a 0x54c03880cf140e))) (q (q (w 0x1e6c40e811102aa 0xf1c2e141138416 0x1c043838435093a 0x291433288e311aa) (w 0x44e2f788670226 0x238c380870f0e0d 0x199610581af04ca 0x219c1058d9f1451)) (q (w 0x238c0c7811291c7 0x1f9c4338dc10cca 0x21a467b886b0bde 0x1bbc37a85c28227) (w 0x644332c9c112b6 0x17bc67b866491c7 0x2b6a332c86b10ce 0x12a40d78adf165e)))))))) (q (q (q (q (q (q (q (w 0x219c105863d171a 0x267a31ec86b0bde 0x250c0d788fb14be 0x9044ee865b0952) (w 0x1afc31e893d019e 0x238c33281890c0e 0xa0413f827b0ee2 0x21a42f78cf70226)) (q (w 0x82c435879b10ba 0x367a089c7e710ce 0x17c46d3463d8416 0x21ac0c8863d1b36) (w 0x44c3f388670416 0x36ac40187c90a4e 0x1544431463d9af6 0x554306813c8cb7))) (q (q (w 0x18f432d88608ccb 0x6bc5de826491c7 0x219c105886b11c6 0x36ac293863d0fce) (w 0x33144018d7b0f92 0x21ac6d585270226 0x1f24401881f10be 0x152443241139af6)) (q (w 0x15cc6c685768a4f 0x181c31b86eb0952 0x12bc51b463d8bfe 0x18040d68d8e8dd7) (w 0x15dc2c880a506e2 0x19cc56189f70ae6 0x142c2338a4c86e3 0x13e08f804f10b2)))) (q (q (q (w 0x149a2c8c0711ae9 0x90c00f84d109ca 0x23c40d681a70c6a 0x1e6c42e881d10c6) (w 0x2efc4ea820b0322 0x24cc326865f14da 0x196a268c1910bda 0x21842f6864d177e)) (q (w 0x31fa293c5f709a2 0x152c25588650a4a 0x18d630086550d7a 0x217440e8771022e) (w 0x8242b488610f36 0x45c0278634822f 0x36a42a8826910c6 0x1e6c42e881d0412))) (q (q (w 0x6240c788610ad2 0x45e38a865a809f 0x13444308527009e 0x17dc5618a49124e) (w 0x12a42c985728a4f 0x2b7a31ac6bd02f2 0x63c31a86010142 0x36840d681a71382)) (q (w 0x82c522871504ca 0x27dc32f852710ce 0x134456185ed124e 0x200c3cd885d103a) (w 0x44c6bd87c90fce 0x216c43485f70182 0x268c29c86ba8143 0x8fc4c082011886))))) (q (q (q (q (w 0x197c0c884c704aa 0x219a293c7e70bda 0x17b432f85271382 0x21942fc87e70322) (w 0x148462145278cae 0x16e2339c4a518fe 0x290433985810176 0x168c10082650cce)) (q (w 0x44c3758863035e 0x199e6bd87c91006 0x199c4d18a830ce5 0x21942fc86eb10c6) (w 0x216c29388610cae 0x35ec3e481130182 0x45a333c0a11006 0x218433388670416))) (q (q (w 0x3043f388030a4e 0x21942fc8d7b0f92 0x216c08980a10cae 0x45e12e81dc8143) (w 0x193432f823f0322 0x30443485f70bda 0x365a293c19110b6 0x2ec11046678a72)) (q (w 0x268c2c0817f11c7 0x199c35d893d8a8a 0x168c6218d91064e 0x44c40185270cae) (w 0x1f243f384c70142 0x197c4e045279af6 0x21a42fb86678bda 0x21942fc866693ab)))) (q (q (q (w 0x149c43389d50cae 0x1f243f388030322 0x216c06081131af6 0x17b432681168a4f) (w 0x216c05088690bee 0x200c6bd87c90182 0x17b432f87e7047e 0x30442d88690bee)) (q (w 0x31fc02586a0822f 0x199e0e688fb0a16 0x12ac286804b11f5 0x199c32a85ff0c6e) (w 0x82412e855110c6 0x1e6c42e881d0406 0x15a40c4818f10c2 0x1a862d485e48ccf))) (q (q (w 0x218c120859111f5 0x19344308adb0aa2 0x196a4eac5ed0cbe 0x218433389d5035e) (w 0x17b43268ac31492 0x16462c881de8cb7 0x82c56d85ed0c9a 0x82c56d825f0bee)) (q (w 0x181a333c8670bee 0x12a42ba86bf0b26 0x27dc31a8371014a 0x18d43008adf1586) (w 0x199c0d781ad034e 0x62432d88670416 0x2b0c4fb8117031e 0x217440e88690bee)))))) (q (q (q (q (q (w 0x1f243f388030f36 0x28442d80c11af6 0x19cc43141178a4e 0x82c43386eb1346) (w 0x24f21b8c7e70402 0x364443183270ce6 0x200c37585a31886 0x44c32b8d7b0f92)) (q (w 0x199e2938861022e 0x17e42f6865f047d 0x2b6c2c8825e8ce7 0xdc42f6864d0fce) (w 0x97e4308ac31492 0x1afc30280a51a41 0x8bc2b985750952 0x6bc0d681a70c7a))) (q (q (w 0x19cc0c7818904be 0x197c1b8866710ce 0x2b0c2f68a4913ee 0x200c3cd885d103a) (w 0x28406085cd0fce 0x1f2429385bb10c2 0x195c43285f91af6 0x28642d8113022e)) (q (w 0x24941348b2f0485 0x3063228647124e 0x1bbc08bc02f11b9 0x1f9c2688db084bf) (w 0x2efa1b8c863005e 0x13a060c1af0182 0x219c56189271492 0x30401781910416)))) (q (q (q (w 0x302027c7e706e2 0x21942a488631b7e 0x13e3f3804f0bea 0x36cc060c9931b71) (w 0x1f9c2a488650bea 0x12a60fc886486e3 0x3040c8802f0cb5 0x82c027825d10ce)) (q (w 0x94c6d144d18fce 0x1aec5ad82588a4f 0x17d443285270a96 0x13c12e837109a2) (w 0x82c433820110d2 0x35ec3e488030fce 0x1524431404f8226 0xdc6493826b035e))) (q (q (w 0x2f6258845d0179 0x360a258cdc70fcd 0x2942268c7e7005e 0xbc56f8adb01a2) (w 0x1dc405e827d02f2 0x2604114849f08e2 0x24fc3a684d113a6 0x2074258818f0312)) (q (w 0x1f243f3879b10ba 0x23ec03b88428963 0xdc4431854d0c8a 0x127c23880bd0a92) (w 0x7f44c0872904a6 0x12c42fa886503f2 0x200c02788690f92 0x13e05081131af6))))) (q (q (q (q (w 0x44c40f885f05e9 0x1382027c04f0142 0x359a050c5510966 0x6bc13240bd835e) (w 0x9962538d708227 0x15da1b8c2390bc5 0x85c5ad44b1894e 0x19345d488fa842f)) (q (w 0x2b0c524850c89a3 0xbdc5234527894e 0x92c0fb89808b23 0xf4466c463d809e) (w 0x199e4ed82128cb7 0x19ce461843b10f5 0x22f2375c6d70f41 0x196c24c493d86be))) (q (q (w 0xa2414683b28cb7 0x5ac0538666927f 0x19d432882128ccf 0x19461a788b88427) (w 0x213c4c9c34f1161 0x276e15b8a1693ab 0x27762be857f080d 0x196c24c83d10e75)) (q (w 0x32fc2288cbc8cb7 0x1ce232dc65b140f 0x221a514c85306a2 0x10ec61b4a458be2) (w 0x346944a478932 0x2cec1564a4d830a 0x7ec38d4a51967e 0x2a0e4e4889c83f7)))) (q (q (q (w 0x2e360c882b711d5 0x1caa527c89d149d 0xf025d4c73d0876 0x80456c42d385a6) (w 0x211408d876e8783 0x12f425c85be95b3 0x2efe0dc8b7a977b 0x2b0c4d38319083d)) (q (w 0x10f43c04c7f8872 0x4a60958128998b 0x20603380810139 0x4ae0038011028d) (w 0x27c20a3ca091169 0xd3c40849f186a2 0x330e0c88cc29413 0x9ca66cc2b709a5))) (q (q (w 0x20c0a74cf78432 0x148c428414f81ca 0xd3c3bf4d29909e 0x1c00886909acf) (w 0x28244004d75801a 0x2ad60918ab49af7 0x3400380110cfd 0x82c1b485769b07)) (q (w 0x1e7c41088e69b0b 0x20d4473479f90de 0x270a6c6c7b3112e 0x47c3004d8f869e) (w 0x1c41a04d97823a 0xebc67283b09b33 0x24a649485d699cb 0x32e26cdc1cf1499))))))) (q (q (q (q (q (q (w 0x262438d4d9f8322 0x369e619884e9b47 0x22dc45886571169 0x36c61e887089b57) (w 0x33c26d9c4e51985 0x5fc6284dbf83f2 0x370e38d89f29b83 0x372665e8ac5197d)) (q (w 0x372e2fc85f31179 0x373640881af1161 0x33c26e7c3530e79 0x370a6e8c1f70496) (w 0x1e826e1c0111a0e 0x374e008800d000e 0x22a26c1c8991b05 0xf8c42a4dd5856e))) (q (q (w 0x234c1a78dd78e96 0x374e4388dd29bb3 0xd4439d83e30e2d 0x9c26edc4991bae) (w 0x26246848ddd949a 0x4ae398812a9bbf 0x34ec39f81610e31 0x34940ae8d749a77)) (q (w 0x1d7c1f188c29bc3 0x1dbc22888569bc7 0x126421d8cbc9bcb 0x22f4228877e9bcf) (w 0x1cc26f5c34f1bd3 0x10ec6f14ded86a2 0x7f46c14def9bb6 0x37bc6f34df183ee)))) (q (q (q (w 0x123c6ec84989bcf 0x37be1a78d2c9bb3 0xf4c3aa4df39b06 0x211403b872a9beb) (w 0x1dba6fcc1e11bef 0x293a6fdc74b02ba 0x5743bf4dfd8f32 0x38061a78dff8eb2)) (q (w 0x49413a4e039bf6 0x34940ae87789c0b 0x34a42ee4de19bc2 0xe940654e0790ae) (w 0x2892065c1450292 0x268a704c1f703f2 0x2f2c4264e0b8e36 0x1b4e0bf86d29c1b))) (q (q (w 0xf12707cc3f1395 0x2d1c58144df89be 0xa8c1d08aba968f 0x305c5234e118b66) (w 0x376c6f38ba910fa 0x92c38d8d2a948f 0x379e1d08586982f 0x34aa709c2a70825)) (q (w 0x136c35d4d2b8496 0x136e553824f1396 0x37f63de8dfd19e1 0x385645e87991171) (w 0x385e429879910ad 0x386640b81af116d 0x22d40a382651175 0x99646188bf115a))))) (q (q (q (q (w 0x89e11381991925 0xcaa463c8c71175 0x385c42a4215842a 0x385670a88ba8657) (w 0xf0a195c32b069e 0x1c54e4e178596 0x85c0fc8e1b8e36 0x104a70ec54b187e)) (q (w 0xf1417284d916b2 0x34c6284e1f877e 0xf14172841281a7 0x30644024e21877e) (w 0x1b141ce83849833 0x146410b8a4c873b 0x345c4c4855d1a92 0x389635d89ca9c47))) (q (q (w 0xd7c39e4e279a92 0x38ae0ea81fe9c53 0x2892716c35f0e61 0x342c5e14e2f8aae) (w 0x37c25e1c8b91162 0x148c5644e31869e 0x1ac432d8c629c67 0x1de46ba4c6391ba)) (q (w 0x378c2288c149aeb 0x34ec6e48ddb1bc7 0x21926e4c8dd0d62 0x21da71ac75907a6) (w 0x24f439e4e3794ba 0x325e64b8862927b 0x294a71cc12312ed 0x24f649e8a53958a)))) (q (q (q (w 0x38ee69d848f1916 0x2c7a465c07f1195 0x380c3ce4e3d81e6 0x38fe6168c0e9c07) (w 0x39060ba824717e9 0x39040a981270dd5 0x5449583e302c2 0x93c12687410d5e)) (q (w 0x15406546eb999a 0x48c721c1551c83 0x3334126824b1c8b 0x9ac0d78da69c8f) (w 0x15242f6861117ce 0x8040a98111143a 0x3cc0ab802b0492 0x28745128e470dd6))) (q (q (w 0x1bae72386eb01e6 0xf1471084dd1bcd 0x1df42c8876e9b4f 0x15347084de78ee6) (w 0x152435d8d1306fa 0x4d44e48d449c23 0x15fc2704e4786fa 0x39262a58e2e8aff)) (q (w 0x16404a89cd132d 0x34ec2a68c629c97 0x39360028aa098c7 0x55c727c0590279) (w 0x26747088e5182a6 0x93c1268c6301ee 0x7647248e4d0dd6 0x38461be8b3698c7)))))) (q (q (q (q (q (w 0x55c02c813d132e 0x318c71d80f702a6 0x7643758e491c9a 0x305a375c24f049a) (w 0x1ae41278d5b02f6 0x38f46668d6f18c7 0x394e0988a629c93 0x395671e88cb18c6)) (q (w 0x123c64589cf1c05 0x318c07681570112 0x1bac7248e551c7a 0x3926127824d0a96) (w 0x55c12381f71a55 0x39263758e4900fe 0xe045878da71519 0x392407b8e3f043a))) (q (q (w 0x1bac127824d091e 0x318c1238b0c9b4f 0x93c2a486bb17ea 0x7646d38e4d1c7a) (w 0x238433f4e498dd6 0x374a72bc6770d5e 0x1ef46f08e598dae 0x392472b8d6f03ee)) (q (w 0x369c7268e3f1916 0x7643758e3d1caa 0x93c126824b091e 0x1abc3cc892a8dd7) (w 0x392c0ab4da78cf2 0x369a724c0f702a6 0x24f2722cccd1c8a 0x322c2a58e451a76)))) (q (q (q (w 0x123c0ec8b5f1c92 0x1bac127824d0496 0x34041f18708927b 0x92c0fc8d2519e2) (w 0x395612786eb049a 0x3dc726819d02ad 0x3cc50e8a24833b 0x395471d8e451cb7)) (q (w 0x76449e819d1916 0x93c126824b091e 0x7dc6fe493d8dd6 0x123c125893d1916) (w 0x38ee126824f0dd6 0x27341df83c70655 0x38fc0a9819d0172 0x24f472a8e3b01ee))) (q (q (w 0xcae0ec824f0dd6 0x85461f824f196d 0x1e82375c21b0a92 0x33c33c8a4b0d66) (w 0x1dc42a46b381da 0x1bc439c493d8e76 0x292e1918cb48de3 0x121a0ebc1d705dd)) (q (w 0x130417342ef81d2 0x121e0078cf485cf 0x362a5eac89117a9 0x195c36944838906) (w 0x31e0bf80c6996b 0x336a638c5f518e1 0x5b46af4cdb8a9e 0x357e0b58da899eb))))) (q (q (q (q (w 0x2e3232ac16b0ca9 0x121432d448d891a 0x12262448ce4890b 0x31e2243c013090d) (w 0x12f467a448b8916 0xb1600182c48cb7 0x17ea52bc05d14ad 0x9ba5c6cd751bc2)) (q (w 0xa4123805502e2 0x33340aa81530196 0x1be435a8b8d024a 0x33c46808c8b0b86) (w 0x92c5c581850f7a 0x123c375824f0476 0x9be19581f903b2 0x2e640a98c3102ad))) (q (q (w 0x1bac13780f70df3 0x52137c32b03b2 0x3cc66746eb86be 0x22ec5e188a8971b) (w 0xe6c1538acc9787 0x2a3a1c3c313070e 0x1d6445d88651a16 0x322c61e86b2959b)) (q (w 0x5540a9802901ce 0x1aca618c48f139e 0x54c03f80e71916 0x39e71e848f02aa) (w 0x4bc0998a531255 0x4cc357891d07a2 0x2e345f446b3825e 0x54c531802914ae)))) (q (q (q (w 0x294e09b8a5502aa 0x1abc48e83d10f39 0x38f40738133025e 0x30c472d86b281cf) (w 0x74c0ff46b39a76 0x92c0928ccd0196 0x7643598a57849a 0x294c126824f04de)) (q (w 0x5743a0426f8656 0x26c06546b38d22 0x37825f4c155171b 0x123c4e780e703ee) (w 0x294c126824f0496 0x54a073c26f0656 0x39c0928b0b048e 0x73c68b40e78656))) (q (q (w 0x39c137c21b1a56 0xb45cd40e78656 0x1be41954b9b966e 0x318a37cc0e701ee) (w 0x389c1398199025e 0x2a9c695824f1aba 0x39c07b86f90436 0x368c13840e78656)) (q (w 0x85425a81d50386 0x1be60e88a4c8657 0x3464618c71b1bb9 0x30f4127832b0496) (w 0xcae07381d91312 0x1baa63ccaab0d19 0x360c008800d000e 0x1e7421a893b12be))))))))) (q (q (q (q (q (q (q (q (w 0x1c840b087468dd7 0x36c42c68c50999f 0x31e431e81f719e2 0xcac07381d90496) (w 0x92c2a98df298f3 0x31e60738c7917e6 0x1c2908bb50ced 0x257c2f08011001a)) (q (w 0x163452484350a96 0x349c6d88ac30f3a 0x2f646788981149e 0x15241268c8b0496) (w 0x123c073832b18f2 0x1ccc2908bb48bc3 0x5842a585e303fa 0x2b0c2f0858d1492))) (q (q (w 0x293c6938d251b62 0x7e45ec8cf11302 0x31e42a4824b049a 0xcae127832b01ce) (w 0x17862a985491449 0x70a5dac50f0d75 0x345c61e8c79839e 0x39c55586ea99cb)) (q (w 0x93464546eb83b2 0x80464783ae99eb 0x6bc47a8adb0d36 0x33c0888bd91a4e) (w 0x85c044815702aa 0x18f40ec86bb0aba 0x395c1238a1c991f 0x3934065812313e6)))) (q (q (q (w 0x251471786bb0aba 0x93469d81ff03a6 0x92c2478cf50dd6 0x1bae0ec80e70656) (w 0x33c46d8858d1875 0x92c37581f91302 0x155c6f746eb81ce 0x33c41e88d83191e)) (q (w 0x1bac0fb81fd0c7a 0x92c19581d919ca 0x17862f0832b81ce 0x15242f081f71be5) (w 0x93c125832b0aa6 0x283465d8baa8657 0x1bae4c48e1a8bc3 0x152c3758e1d0da5))) (q (q (w 0x1bae2a48989042a 0x2e640ea8c2d03fd 0x424a2c24b096a 0x7dc1268e210556) (w 0x2d7c1138e4b0172 0x92c1d38945033a 0x3dc0a9815700b2 0x15f471585e2844f)) (q (w 0x265c59b802b0492 0x54c0ab8059185a 0x387c726494581ee 0x3dc11389450702) (w 0x152c0ce4227849a 0x265c4c48e1c932f 0x89e07b82270dd6 0x123c073832b049e))))) (q (q (q (q (w 0x148c442432b83b2 0x211c63885530dd7 0x16fc37b83530dba 0x16fe44588cf1106) (w 0x16fc37bc5571791 0x222c446858f0e5a 0x265e46789308b7f 0x23ec03b88470aae)) (q (w 0x30b644587111286 0x30b444285531791 0x313c3ac4c2d8e5a 0xa542c04c8f8e2e) (w 0x33966be87289977 0x148c63888dd0db1 0xcac2df888699eb 0xcac444824d1916))) (q (q (w 0x298c03f892c8b7f 0x24b2685ce3d02aa 0x1dd46668d199ade 0x27a4436836909e6) (w 0x13ce71e8d0b180e 0xcac0fc824b1a6d 0x22342c784f30b7e 0xcac445885b1112)) (q (w 0x128456e840e89e7 0x295c2dfcc6b081f 0x13cc0ec824d14a6 0x219467a886294a7) (w 0x1e6252bc86b10c2 0x2b32685c4a1078e 0x342c27948ed91da 0x2b3652981d904ca)))) (q (q (q (w 0x1d7c67083d71261 0x994566886b1a17 0x7641268a5311da 0x35f612685be959b) (w 0x48c5be85530621 0x38ac0e981cf0196 0x2b346be8ccd03fe 0x764279824d12aa)) (q (w 0x14046854acd8496 0x764476826514ae 0x298c014817a8a03 0x109c187815502a6) (w 0x7fc71581cf16fa 0x23b66418802884f 0x103c14d8427093d 0x13cc1268acd0a02))) (q (q (w 0x24c2213ca5303b2 0x22fc45c83d719d6 0x934213875b10ce 0xa8c02e8a10884f) (w 0x5542ab840f012a 0x321c6d34501849a 0x2d7c1268501026a 0x4d448e4a1183b2)) (q (w 0x2d7c72985011422 0x1bd4722450183b2 0x934280840f18d6 0x294c213824b16be) (w 0x46c3c2442789e6 0x26041eb870889e7 0x14066928d0119e2 0x1402508cc871cad)))))) (q (q (q (q (q (w 0x109c126824b03ee 0x294e02c8094884f 0x93412581f90a01 0x1742164427884e) (w 0x24c43cc8ce0885b 0x127c22d8c9c8a03 0x109e127842694af 0xec415f82b710e5)) (q (w 0x55c529815294c7 0xda438785ce94a7 0x1be46848270959b 0x262425a868d0a72) (w 0x13c427280bc8df3 0x24c444285931286 0x71c5f98d870e22 0x221c4038d371916))) (q (q (w 0x222c3d1887f1112 0x127c2388d74817b 0x374c47a8ad5159a 0x2b36527898117b2) (w 0x11745668bf301a5 0x2f424f8469070a 0x8ec195824d0df2 0x2f6205ec4270496)) (q (w 0x35d41b48ddf0f52 0x10d422e84711ba6 0x293c1958d37093e 0x374a566c24b03f2) (w 0x2b344c04d099212 0x109c12580bd03f2 0x1bdc46740bd849e 0x34dc64581f71262)))) (q (q (q (w 0x18fa213c88b110e 0x142c0cb8319051e 0x18fe29181af1ab2 0x349c2a88891182d) (w 0x139427785990c7e 0x250c52084b909e2 0xf5c64a89310e12 0x26046c18d2517b2)) (q (w 0x2f411d87bd19e2 0x200237bc24d0496 0x239a566c3530aae 0x166427884ef06ae) (w 0x2a3c2e283578b36 0x1e3c4088c830e42 0x205440b88090ffa 0x237437788030e8e))) (q (q (w 0x13bc2cc863e9a17 0x2ef467084f109ca 0x237437789310e12 0x1c444a18ac31492) (w 0x35626bec6f519c3 0x230c4568523152e 0x1b640d78d3f1afa 0x2a5e5618a4911ba)) (q (w 0x229c6bec3d711c1 0x2a5e54b88b50eae 0x218c6c5c52318e1 0x2a5c435886910c2) (w 0x306a54bc8dd0db2 0x35643c48903096e 0x155c42b49038a46 0x1b64481873d00ee))))) (q (q (q (q (w 0x2b0c52488dd0e02 0x1c444a188fb098e 0x368e0d78d3f02ce 0x23ec6d185571279) (w 0x24c26d1c7111286 0x224c1eb8a8f06ae 0x1cd43d788310eae 0x368c45a88b710c6)) (q (w 0x2374377823b152e 0x132c16d82c086af 0x67c0bc83b10cde 0x166c067807700ea) (w 0x134447d8d3f1262 0x22c46e683d7151e 0x1ecc44b87590e6e 0xd5c45d88bd10ca))) (q (q (w 0x1bbc4b089431a16 0x237449987110bda 0x24c42728cd28583 0xd5e627871685b7) (w 0xd5c16d83d719c9 0xd1c6c642db99ae 0x1c24276859b0b32 0x22a442883d71262)) (q (w 0x22f443287590e6e 0x103c16b82db1176 0x7dc16085510aa6 0x109c2b486f7038e) (w 0x2f4125824d04de 0x2c24124426f8656 0x91c0ab42c18b0e 0x61c47d80710582)))) (q (q (q (w 0x34fc2c689611286 0x6bc38489330e22 0x26045ec8d2707ae 0x7e46928cf11a0e) (w 0x1524707824b049a 0x2072137c0bd04de 0x32244cb42c1927e 0x5e422a867485b7)) (q (w 0xf5c3ab442794de 0x73c6ef44cb90c6 0x30b2337c24b1a2e 0x201c69b8c8903ee) (w 0x11f237bc88b110e 0xb144f9817b048e 0x24fe35d855d1c9a 0x24ec390845d159a))) (q (q (w 0x20445ec82ad03ee 0x16a426281d90ffe 0x19bc37b895501a6 0x93419580bd0496) (w 0x445084a9784de 0x28464c08007001a 0x11740f6893f0559 0x13140ec8a111276)) (q (w 0x1bdc4aa80d30b52 0xcac05e824b0cde 0x1c220f6c26f049a 0x1c0068011190e) (w 0x236a49fccf11302 0x210c46dc22b06d6 0x122c56d8543083a 0x55425c819f0222))))))) (q (q (q (q (q (q (w 0x1c449e8df70b82 0x1bbc0d788fb1a7e 0x250c56189a711ba 0x132c384419f8e22) (w 0x10d422e819f116a 0x24fc0e381f71276 0x1bdc54b81ed0aae 0x92c2b4832b0476)) (q (w 0x13142c6824d0cde 0x67e13780bd01a6 0x7b63bd811b10e5 0x21544268a810e95) (w 0x335445d493d90a2 0x24fc5478c8e927f 0x3444430493d927a 0x1bbc49e886910ca))) (q (q (w 0x7fc574858d11ba 0x11a43ca493d83b2 0x27ca540c49f0c1e 0x131438d80111212) (w 0x7dc6838a819502 0xcac12686f7127a 0x15442a98e230496 0x76413780bd033e)) (q (w 0x30fc5408d36833f 0x9bc125819f03f2 0x201a05ec0bd0656 0x33aa0cfc80307a2) (w 0x1d52137c9310a02 0x3852280c86107ae 0x153c664426f84de 0x200e2a780208def)))) (q (q (q (w 0x113450881c702f1 0x1eac41688910f3a 0xb6c2cd84f109de 0x92c6c385c511c2) (w 0x322c46e86ef177a 0xd3c2ad885485b7 0x2f401082db1116 0x230c47088ae85b7)) (q (w 0xb6e64582db127b 0x156c512808713f9 0x2b1436b877f10ee 0x8416d88bd110e) (w 0x2afa16dcc8b017a 0x237436c8885119e 0x322c4708cee9503 0xd7c6e8873a952f))) (q (q (w 0x2f40108a81152e 0x2f40108555127a 0x7cc39b493d9916 0x24f43ac888702c2) (w 0xb6e05e802105b6 0x33bc49ec6f511c1 0x8467980bd0042 0x284216dc2db017a)) (q (w 0xb6c44c824b03de 0x156412680bd0042 0x389216dc0bd0042 0x2f44014a118a92) (w 0x33d444242db85b6 0x221c441888b111a 0x200c37a826e9007 0x2440bd48038656))))) (q (q (q (q (w 0x54c1a9813310aa 0x20f472680f702ae 0x22ec6788dd10e76 0x200e16d824b1006) (w 0x159436d88d50b81 0x1f5427285230b1e 0x1f6c3ee87d30fb2 0x1b2236dc8030fae)) (q (w 0x222c446858f119e 0x30ba364c889110e 0x54c5cc8a0d026e 0xb6c07b86c902ae) (w 0x1b6c2a9832b0fa7 0x32c424787d28fab 0x1b6e36d85530faa 0x86c35d8215196d))) (q (q (w 0x1f546a48d2a8fab 0x1f4a36dc6db0436 0x38fc04981251b92 0x3dc5cc815702a6) (w 0x1cca3e9c6db05b6 0xd4c39a47db86a6 0x360a401c84f0fbb 0x7bc5ea8d271b16)) (q (w 0x1aec4e587d29503 0x1b6e12686db0aaa 0x25f46c18d7f1501 0x6743e9c1ef03b2) (w 0x25f612586db05b6 0x1b6c4be8cf304c9 0x1b2625086c884cb 0xc6c1cb859711cd)))) (q (q (q (w 0xc6e1408a6f0bb2 0xf1c25086eb1119 0x237436c88e118e2 0xf740bb863e91cf) (w 0x1d54670890307ca 0x223c457880d114e 0x1c0452488e70f56 0x2374561864d0db2)) (q (w 0x1f4c010832b0bda 0x9942b486db0476 0x175a0bbc24d0496 0x303a132c59908a6) (w 0x7bc01088fb00e2 0x20446c185ed0c9a 0xb6c12581771162 0x132469f41778db6))) (q (q (w 0x159401081471ab2 0x29041258cf103de 0x148c40a8c950dba 0x22b446188bb116a) (w 0x1b220bbc6db02ee 0x114e13783c70656 0x5dc22985550041 0x1af40c58da488a7)) (q (w 0x166c33d86750c0e 0x203449e88068c7f 0xd1431f85c08d93 0xf941ee88e90dde) (w 0x23840e38c9511ba 0x233c42388250f46 0x220c43f8d370ea2 0x166c2de842687bb)))))) (q (q (q (q (q (w 0x1c2427884ef0b32 0x1bd446e87011262 0x223c3bd8d3d038e 0xf9649e87ab105a) (w 0xdf457d8a7b1575 0x1b241f283dc884f 0x15a4126824b09fe 0x1554010832b0aa6)) (q (w 0xf9636d817708a6 0x46c54d82010a69 0x1aa42138877088e 0x221c14085ed0c22) (w 0xf9444c88110efe 0xcac16d8d5b0aa6 0x5dc22985550042 0x24f444643e58db6))) (q (q (w 0xcac1f288bd115e 0xf960bb85550042 0x2a121eec3dd110d 0x55c529802d0f4e) (w 0x224460f463f81ee 0x1b2616d8d5b127a 0x22646c181f70c7d 0x92c12683dd0d92)) (q (w 0x154c2b483e509fe 0x8419582db1ab6 0xcae0bb84530aaa 0x215c60b81f71b9d) (w 0x154c19588a5117a 0x672195c17708a6 0x1b6c0bb82db0aaa 0x305c0fb8cd487bb)))) (q (q (q (w 0x22ec1ee855310aa 0x5de0bb832b1142 0x32dc6838d5d18c5 0x136c10a80f901e2) (w 0x3e62a8821b0ab2 0xf1210ac37d0855 0x259c5b0432b89b2 0x38fc09b8e4b0d5a)) (q (w 0x3dc5cc815302ae 0xf7616d81770aae 0x38fc54680b909bd 0x2d7c07b81531c92) (w 0xf761ee82db02ee 0x1640028c0d166d 0x13746a5858687cb 0x2a34587821d078a))) (q (q (w 0x1641f28c930702 0xe9c07b815302ae 0x5dc16d83dd01f2 0x270a07cc1770ab2) (w 0x114e00a83e59812 0xb3c2e4857f0491 0x324c59b8b610332 0x33340a9812302ae)) (q (w 0xb6c1ee83a701ee 0x5dc2ac80f902ee 0x5de5af8e4881f3 0x2e0a0ccc3c71661) (w 0x4cc6fe8c93078e 0x2e640a981570496 0xb6c0fc83a701ee 0x92616d819d01f2))))) (q (q (q (q (w 0x9221eec44719d1 0x2c0a124c0f90a96 0x3dc26844db8c06 0x2f64268cd270bda) (w 0x8426ec1f90496 0xb6c12485491422 0x153c07c854b01f2 0x92c37c40f981f2)) (q (w 0x92607c866f01f2 0x19bc369824b1bbd 0x24b2124c0f90492 0x2f216dc67f1b1e) (w 0x6761248021033a 0x160a2c3ccd31151 0x178c68384c30e36 0x39344a2463f95d2))) (q (q (w 0x3e40ce8021017a 0x33c46be8d3c833b 0x7bc69289811b06 0x1ab60ce824b049a) (w 0x260467883d11a6d 0x21941e888868d93 0x67c40a46d39176 0x1b6e2ad8d2c833f)) (q (w 0x7bc3d28d83069e 0x1b760ce81d90496 0xdf45d78247077d 0x11742348388848f) (w 0xf0c1dd849d01e2 0x2bcc49882af078e 0x13946938a4f094e 0x122a37cc93314da)))) (q (q (q (w 0x374c6ba87d38236 0x1274123843508e2 0x156c69688e1078e 0x33c447a8ad50df2) (w 0x7bc69e8d2717b2 0x155435d82490496 0x1b7407c819d0d5a 0x92c0f78d82848f)) (q (w 0x13720cec19d048e 0x92401080bd0a92 0x6760ce854f033a 0x1a32123c07711f5) (w 0x34da124c24b0cde 0x200c45844dd83ee 0x7dc2688c0a8d1b 0x3dc0bb81531c7e))) (q (q (w 0x154401080bd0496 0x6742a88249033a 0x137c546417781f2 0x5dc07b89450702) (w 0x3e40ce8021017a 0x6742a5819d0ab2 0x5de5fb8bc0817b 0x54a0cec08b18b1)) (q (w 0x49434844d1825e 0x19fa26fc133025e 0x1612356c133025e 0xf1c69946dd86ee) (w 0x4bc09986ae8df3 0x239e6b786ae9007 0x12c24bec2b710a5 0x25f445544b186d2)))))))) (q (q (q (q (q (q (q (w 0x162a4bec2bf0762 0x162a4a8c21d12a2 0x2e724e5c0b70172 0x145cd4a11800a) (w 0x2a1609a89769503 0x1b7231dc1350c75 0x2bd458146dd8b52 0x1aea546c3f107d2)) (q (w 0xd845694a978aa6 0xfc46a94abf855e 0xc1e183842a959b 0x2b4e14a82910775) (w 0x28f2584c05d02a9 0xc1c4f5437f86fe 0x28f60678d20860f 0xfbc450883d0559))) (q (q (w 0xfc45694b3187e2 0x2d8609b8b9096bf 0x54a5c1c0f5163d 0x1b3c24f4b9b81ea) (w 0x30261eb874a973b 0x212605c08d0d5d 0x4dc217408581de 0x303e0e9806e981b)) (q (w 0x2b4c4a44c17813a 0xb3458b4949918a 0x1d9c4e887de859b 0x3ec0ab4b178fe6) (w 0x3d45c24c2d8c1a 0x226441b82ac970b 0xa540098ba2985f 0x80c1184c4f852e)))) (q (q (q (w 0x4cc55140bf817e 0x316607a8a1c8463 0x318e08782370199 0x22f2643cd531141) (w 0x21f2644c5f50bde 0x323e45b88570916 0x122a279c4f310f9 0x38dc43a4c938f5a)) (q (w 0xb401483c29963 0x17bc2f888ba9993 0x30ce619888499a7 0x1d2c6eb81610f39) (w 0x338601788470e4e 0x30cc3d88df71a85 0x2232619c02f19c2 0x11404e4ce1997a))) (q (q (w 0x33a61a7892c808b 0x2892675c34f1179 0x33be42389c31ade 0x122c679c02f0f59) (w 0x17bc140854299eb 0x21543b78ad9035e 0x2b66017884f10ae 0xbc08d82810cd1)) (q (w 0xbc49887828cd3 0x345e17b86689a17 0x21dc3b9852315c9 0x2972572c02f19a6) (w 0x1c04285848b04c2 0x23d446e8a4115aa 0xbc29185f1192a 0x1b9c2ce426185ee))))) (q (q (q (q (w 0xbc6e5879c9a57 0x34fe07a8ba09a67 0x2a6a6a1c34f100d 0x2e8a1e0c02f0782) (w 0x2b0c1b08a49140a 0x35260d78d16940b 0x352e15082a308ed 0x1ec26aeccc90129)) (q (w 0x28144ab4d7d86c2 0x3572502c02f04b6 0x3a40a981570246 0x846408c329abb) (w 0x9546004c33805e 0x7e40428d5d1866 0xaa40fe85490a9e 0x2aec301836108ee))) (q (q (w 0x10d42a585490d76 0x30062508d4b08f6 0x192601781910c91 0x30ce4238c931109) (w 0x30ca649c1fd0e3d 0x39c37b4c33805e 0x95469b40e7805e 0x2cc1694d5d83f2)) (q (w 0x7f461a42d3800a 0xb4e16985b8986b 0xb4a6bfc1fd1979 0xe6c1d18585049e) (w 0x1dfc130877c85a7 0x3636609886c9b0f 0x368e140811b0781 0x2e160428b8519dd)))) (q (q (q (w 0xefc13180cf15bd 0x221c3fa8361140a 0xbdc13087b10916 0x2146698ac3134e) (w 0x264c4424263805e 0xbc66980bd04c6 0x10d4250847b170a 0xd3c43642639802)) (q (w 0x281642288770942 0x32da131cc0104c6 0x882677c183097e 0x35bc5554da58702) (w 0x32c5fb817d1b4f 0x5540a9802901d2 0x2aec1b0841d0222 0xbc6698ac3134e))) (q (q (w 0xe041cd84770652 0x352c23d84351576 0x300413184a10aa2 0x28166008a0484c7) (w 0x1fc35b426384c6 0x1dfc6e68d169b53 0x1ada6d8c25b1162 0x2cc3824dc99ade)) (q (w 0x148c494848a8e0b 0x13ee6a984fa9253 0xe8c30184d50b95 0x327c2918d829ba3) (w 0x160a6ebc55d03de 0x93c2e585b909aa 0x1adc494867e89ab 0x32c088812307aa)))))) (q (q (q (q (q (w 0xca426a858d04ae 0x15446e88b8508ee 0x954042825b086a 0x366c28f40cb88f6) (w 0x45c38085d71bae 0x11dc2bc86df064e 0x13ec1698abb0b1a 0x12846a582550196)) (q (w 0x354c600825b086a 0x135c2c040cb84c6 0x9546d242638b96 0xb4e12785810b06) (w 0x17cc2f884a1110d 0x32e5028c010196 0x215c250834f1119 0x32e60080cb117a))) (q (q (w 0x361a1eacc891185 0x13562a58cd31b46 0x135443a854b15c9 0xfc421a855115b2) (w 0xbc06585590042 0x13ee05e822089ab 0x228467783810bde 0x15e601781831392)) (q (w 0x21543b785ef1b45 0x14a46f346df908a 0x15243da80210efa 0x1dfc2cd85990a9e) (w 0x292437784e50b86 0x1dec3b0876b1a16 0x368c56188dd0f06 0x345c45a4929805e)))) (q (q (q (w 0x153c2a481470f06 0x96c4948cd30bde 0x14a443a46df8dbe 0x13ac43b879f0a92) (w 0x23842cd859909da 0x1bbc53785db0b8a 0xa0456188dd12e6 0x21ec3b988730bde)) (q (w 0x29ec26a83170dbe 0x10d41f8857919fa 0xbc06583c704b6 0x13b6375888689ab) (w 0x122a2bccccd1c7d 0x2b0c08886df934e 0xbc20980e902a6 0x221c26e8bc88dd7))) (q (q (w 0x1bac12a8d5d1253 0xe7c21a8885108e 0x26c46ae88868dd7 0x352c43686eb0be2) (w 0x2b0c5a68b368dd7 0x2cda4d8c02f1386 0x122c20e86b706c2 0x26c43d68a05805e)) (q (w 0x27c43d047ad805e 0x48c09087ad108a 0x244c07481530222 0x11ec21a84130f5b) (w 0x1bac2f9839f1a96 0x34b24f8c0cb09aa 0x34b256cc25503f2 0x5843938ae583ee))))) (q (q (q (q (w 0x9543a58ad91a66 0x192403b801495b3 0x349c00381af0822 0x3401080e71a7a) (w 0x7f42a781f90022 0x39e01782a90a96 0x2d361a78df11449 0x2d325c2c5230b21)) (q (w 0x10d412a8ad901ce 0xe7c23b83c70be6 0x13544f883f90dd6 0x2d3c0a946eb8196) (w 0x244c0748a0d13e3 0x2b0c4d38ad9805e 0xbc640886d169f 0x269c56c8c129793))) (q (q (w 0x2f2401785491586 0x161256cc4131902 0x54c57a80ef0b72 0x176c1e0858d0222) (w 0xbc561897304b6 0x77412e82b28783 0x17b4326865f0782 0x8443687eb0322)) (q (w 0x221c2f8824f005e 0x2b644418d5d0aaa 0x13546a586eb0aa2 0x97621a80cb073e) (w 0x34f21e0ce091a59 0xf025e4c25503ee 0x9742a48255169a 0x13546a5855115b2)))) (q (q (q (w 0x1bac21a80cb073e 0xf0617b8a5a84bb 0x9ac252820117e9 0x153c0108e190a1a) (w 0xbc45b84f304b6 0x13546448ac289ab 0x1a9c4d386111482 0x22dc64782f70d56)) (q (w 0x13cc461887d10ae 0x238445e44d5805e 0x15244578c890dd7 0x33f446184d50aa2) (w 0x32c1e3843507e2 0x1356017825d114a 0x1eb41a785491179 0x215c21a84131902))) (q (q (w 0x9744468d4b08f6 0x1eb6065839f09aa 0x215c12a80e719d5 0x39c6bf8dca81cf) (w 0x9542a48b4c81cf 0x1eb40738857111a 0x97426a888d08ee 0x1dd2065c0cb073e)) (q (w 0x120c3b740e78fa6 0x162a12ec847108a 0x13561df8ba30166 0x1dd21ffc2a107fd) (w 0x9723d4c02f0f52 0x23d456a85cf1ace 0x13ea12ec02f091e 0x22842fa85830702))))))) (q (q (q (q (q (w 0x30bc0c184bf1392 0xbc23684691272 0x21542fa885089f7 0x22d42fa88b08f5b) (w 0x21ec2fa88768fa7 0x34c61d80ca95b3 0x17dc42a4b4d8196 0x17dc6784c01908e)) (q (w 0x3dc70e4c3b9a6e 0x3944074825899df 0x96c0428e5101ee 0x342e0658b4d0b56) (w 0x54c1748141021d 0x11d412c80e90e3a 0x17dc44242e9967e 0x96c01081af028e))) (q (q (w 0x17dc4364d17805e 0x16ac1744d3390f6 0x2d3426280cb1a16 0x26cc2a78cee9a97) (w 0x342c2388d4b017a 0xbc0658b4d098a 0x13ec26282ac969b 0x22a227dc46908da)) (q (w 0x1ea2677c8ad0bea 0x2eda12ec9b304ba 0x1ea672880e9155e 0x2aec1b0825d1b19) (w 0x152425083ff0aa2 0x18fa12ecb4d086a 0x5d255dc183098a 0x135404282e91b4e)))) (q (q (q (w 0x2aec2a4825b15ce 0x2d34065855504ba 0xdc42878b5a89ab 0xe0455d82e90b72) (w 0x32c5a6825d09aa 0x17d466a425d84b6 0x2c3c2a4894485d3 0x32c5a6855504ba)) (q (w 0xab41cd83ba84bb 0x1aec19384f909ae 0x9546838ae91886 0x168c6a985cb05a6) (w 0x976065825b04ba 0x2252169c3ef1271 0x135642589c91afa 0x269c44280e7108d))) (q (q (w 0x10d426a8ac305a6 0x2b7c3f540e7805e 0x161406780f70402 0x1c241b0858d14e6) (w 0x211c44084350f62 0x34da07bc02f110a 0xb4c3c685ab03f2 0x32c12e839f1312)) (q (w 0x3de07b888a89ab 0x135e2b3837104b1 0x135c35d82171a6d 0x23640fc84710a96) (w 0x135423884751102 0x13ea10bc0cb04ba 0x26cc07344d587de 0x32c12e821709aa))))) (q (q (q (w 0x11d407b40e784b6 0x85c26a89b301ce 0x32c12e83c704b6 0x3de2a484d481cf) (w 0x222c1e38551132d 0x3dc2a488871366 0x96c065825d01ce 0x10d45a740e7805e)) (q (w 0xe7c1ff854b0826 0xbc073848f04ba 0x1e342d58dbe81ef 0xe7c06580f70bee) (w 0x3de073848f04ba 0x54c1c0832b1395 0x2d3c12d80e91ca2 0x3dc017848f1366))) (q (q (w 0xe7c21a83ff0826 0x3de073848f04ba 0x85e2a7822709ad 0x236406580e7091e) (w 0x3dc065898908ea 0x16ac069422784ba 0x2f426ac2590657 0x262446c82271366)) (q (w 0x32c12e80f708ea 0x89e01780e7091e 0xdc4119850f0b05 0x26cc05e82590b56) (w 0x2aec46c802f091e 0x89c07b84750a92 0x39e12e80cb01ce 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(13,103375480398456633684475911),(16,11677712430),(19,896299898462388364),(23,95),(25,118211594215559),(27,84628054184646193696653329),(28,381132868086438622483239765877504878977034),(34,8596867365216134987910),(39,117660227911766),(41,129660024460957366941220875),(49,1094495120404078731),(54,8117486221324723585168),(64,932331444260397192),(66,133605160050835),(80,1089998668676251814),(85,916177787583101432530488442964),(87,121508115734677),(94,136351723815006),(95,1032477053826651004975223906329),(96,70371898638374),(99,99516339609744),(101,623995230197816030781236592699),(105,139104597442794),(113,118211795427475),(115,5030639287365902242464101162508347),(124,1135043457821179998),(130,46528578015425499687696590346813325320),(137,11585037196439035723823),(139,3383424),(148,7896048723000072126550),(149,98967590404112),(150,990912328102273181),(156,1094495119531794579),(163,9150639005139001606187),(167,84672664182919),(178,80273610948643),(183,100067236438150),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(187,7158151948349664805003),(188,14905419600110310195234),(189,873793445264703622),(190,873797843311214726),(194,13087703212),(203,91284746525816695866867752),(204,118207567044691),(205,981902380739747986),(206,12550791307),(207,9150593984536695742522),(209,1950115816007843848),(223,1058448728715903115),(224,1094498417932353582),(225,1053937981860438154),(226,1053944579064422538),(235,130302598029450),(243,12215181455),(246,8486484144393913065499),(253,1085492866602918033),(264,11289920813158069854226),(265,18943527388892315203066625550404968466),(266,1094495670428688586),(267,9335169526510806294680),(272,837769598330101906),(273,1089973376620331187),(274,1089971177462849682),(280,12550545547),(291,11142315349115366924305),(292,9335169525961721340087),(296,16242229475),(302,601705660287981833731079422011),(303,3088512),(304,37783101309053563839307835),(305,75264635376620353927921863),(306,114852675792889122365546525),(311,5111781311528574055189794104524888),(332,14794739153262386675778),(345,93699757690744717305110578),(351,12618090910408166268950),(352,1540348726613663766),(353,8966104026902922125513),(354,1013429776818970759),(358,118761685901447),(360,963883583378350214),(361,76472970819354333613318338),(362,2089335797133173826439968242941962),(365,8855446074956612452486),(371,1094502817254269082),(372,1116971881083052111),(373,139103322177693),(375,118207634554904),(378,1139547610225057986),(382,12175256455500821782538),(383,262473514573395310948597170186),(387,8634067138824709456011),(392,981897982156300426),(393,8634062630277010899082),(394,1053962173263995018),(397,19084608424911073897227272737965378333444705984738815713230877),(400,1117015867454570701),(405,1139544312495554741),(427,927825095786635288),(440,16980476085),(441,282280555275775397087943393298),(442,12470512453668838203410),(444,1693419988130209817),(447,990912328974688403),(450,1117027414004367540),(451,599233709255209296722970951818),(452,1089990970819895442),(453,1089990970954113170),(458,13893197963),(462,9150688575523980214422),(469,10403078286),(480,109412398870107956041179215),(485,1062978718233084003),(490,1135043461646393468),(494,114852565094406981922807837),(498,8855364977177434046481),(510,8412728726838417309849),(511,1008927827197239452),(515,9187577560622870315190),(518,1117015867454570648),(519,1117016417008943256),(520,100067639132214),(531,40380067307745012927016967075641491650),(534,8117553796209653702795),(550,122408351372412926619615298),(553,8855364977177836732550),(555,2515266406971510306941989988876316),(565,8412728729037172129949),(573,1135030266232520860),(574,13892763787),(577,12765583798204147130397),(578,58491143595836943550005854831098126368),(579,13087727702),(580,465523393786755840861655188370248951742470),(581,12765628834750780792858),(582,316947410622438421332469669935),(596,117659354923094),(597,194621209362531),(598,194621209395299),(600,111829881547431942942285874),(601,16242262243),(602,1139547061408858292),(613,8634040080387332194393),(616,12550586515),(618,76473708770192521789096088),(621,9298276039463033086162),(622,123157383094368),(623,102814740168732),(625,108211921663782136115421254),(630,8855491120847081283680),(633,9298140883638609731611),(634,13208337187768711635019),(635,103367400792108542938767439),(638,136355549880520),(640,8486466127797655748697),(641,517286689427102108695301729244003095109658),(648,118757524668551),(654,8670992152169519997106),(659,38689869460746878073782314),(663,13429788193594314162220),(666,11585118278274758623261),(669,12550643862),(672,139102986543277),(673,4722789854223926640666),(674,1080994218401956012),(675,1135039063399170220),(700,118209782194321),(703,73450803871286449283686566),(707,1080990368231719014),(712,109411771653779054783848495),(714,76473229087284363116740802),(718,13724918087124272185396),(719,13724936101522781667380),(720,13724936103172250435636),(726,284754017687187866719820660761),(729,138555110105300),(730,1135043461982617780),(731,38689869442725882091987023),(732,102266796662930),(734,2535600817311215543840439949131810),(735,76171477234211975232454808),(740,16108036313),(743,104575551798932480008347677),(744,927841585306451985),(745,1247046469598402444111371694857565554346160134192789567782743683227720),(752,569518312461489744622654816406),(757,1094495120471548054),(758,28992077918),(765,871548477895258300936769241117),(766,990912329109119178),(767,14315123789751604543522),(768,14942159955973048975366),(769,133605831188693),(770,15089733908562725388294),(771,15089887040847405711394),(772,1094498968963555482),(773,139104530170037),(774,1204366),(775,139104597319899),(776,3547451),(777,1859759),(779,3252489),(780,14647165183078376472610),(781,3350797),(784,3252501),(786,3318037),(787,3186967),(790,3514649),(791,13097485548602093813766),(794,549957784193497929607120731413282958934050),(795,3187043),(796,3186983),(797,14698274955),(798,117660227608662),(799,1139544862452703412),(800,139104530301109),(801,1080981564085100561),(804,4722830383870988599310),(806,3547439),(807,3186995),(808,1090003058870198351),(809,3285347),(810,2028404386284037923462673126735878),(811,16980582641),(812,1914089222441615402),(813,37783396502000237560561704),(815,3547447),(816,118211594494102),(817,120410617782426),(818,981886983818297482),(819,282270278373146871828672757766),(820,37782326473734976247775261),(821,9298280542513307254996),(822,80273610948709),(823,139104529899703),(824,2028448957264014187361744988487686),(825,9298276025712023183453),(826,14942313105852063088706),(827,1035908187906162790),(828,1089951383434608754),(829,15052993570294320398402),(830,297140974714950986839901093940),(831,1080944184179867760),(832,3187019),(833,32039412249651836778266630),(836,3481935),(837,3514703),(838,1080992567254974570),(840,702641815480746012),(841,63145348290971402350547985950191345693),(843,113809252540462),(845,3514711),(848,139104530170069),(849,5534599734548390174802),(852,15101255881),(854,1080966725309087856),(855,1116972981198831736),(857,47153715432770366409023521),(858,3514721),(859,1053922586415644778),(860,125903880405126),(861,15705358563),(864,4722789871818260496410),(865,1094498968359362743),(866,1117027414004408500),(867,12618009843415447429145),(868,9150593984536293769305),(870,2973999),(871,8412728729038447247554),(872,1053937981860438159),(873,9150666047630171045977),(875,563003285842886688),(877,98967791960142),(878,1139544310817661106),(879,15385066493217537122330),(880,1080987068086222902),(881,3449203),(882,927841586380546102),(885,623994320071933532050446598232),(886,819741454247182390),(888,8929151952371149299727),(889,316949224343182218854402818080),(890,1843289),(891,132503433478190),(892,118211593576471),(894,123709555318987),(895,1013422079767593006),(897,1080963971429089297),(898,12483715223),(899,14020088512500852293692),(900,576527280542302296),(901,13872496542763753201752),(902,12765709902292852490266),(903,1843293),(904,28455207006),(905,1013428126947156118),(906,38689574254271261716135983),(909,125356406628524),(910,8412683683694915371161),(928,684627416971264024),(945,824256598411174023),(946,6420169582762187407393),(963,1008919578443644982),(964,1657391190910009385),(966,9335151502766045298844),(968,837749804301860922),(970,9003105606939157643476),(972,563016481593081944),(974,4722803383716721393696),(975,539769061058762446553242501160),(976,981864992377716826),(978,123157382692910),(979,15101173917),(980,4422097668266110738107402042835034),(982,1117024662808698958),(984,4722848418613416312911),(986,2454431560583041301546289728946210),(988,963870386151424146),(989,16712114401),(990,138550546104444),(992,1080963972637048849),(994,1080987068085690422),(995,111829918476942290041921591),(999,819733753772818478),(1000,66196621656182437750923407),(1001,1117024664687747178),(1002,623996742166819354150025224366),(1005,1035907086716551247),(1006,1053921485226065999),(1025,1116995522328051832),(1122,1094495120471548102),(1123,1117024662808625249),(1124,1117024664017289336),(1125,14698029195),(1126,2941231),(1127,9150621011627119288416),(1128,9150621011629736509529),(1129,9150666047626010296409),(1130,3449209),(1131,4612231016111888195672),(1132,8412692696941886718105),(1133,18943527406226800704871739053606010920),(1134,27717009502),(1135,38690090808156164995727385),(1136,4722911480553876996184),(1137,950361788171845811),(1138,1080990364070625377),(1139,9150292205975515480184),(1140,3481959),(1141,38689869460746878073749542),(1142,9150548933144977547322),(1143,4464634545523806421080),(1144,1360143716006092842),(1145,8855419025868775497821),(1146,28723642462),(1147,13892788359),(1148,767614105156092543089858887702),(1149,1360145915297783822),(1150,8965991420966902775942),(1151,2170465435547780508135207559380998),(1152,2028466290842674116885172300431366),(1153,34714767716475112885402438281566097306805923577890),(1154,1026942225639629000),(1155,2028466291749516060052333485178886),(1156,16980386011),(1157,1139547611231568050),(1158,139100771680409),(1159,15101141145),(1160,16711950489),(1161,14429659278),(1162,14429667481),(1163,503638508511097500995821946896978467684418),(1164,84672663699510),(1165,13892968602),(1166,963850593868234838),(1167,1013428123927216264),(1168,819733752497750062),(1169,15369183352),(1170,3449143),(1171,3416379),(1172,1080987069697130592),(1173,1134987379708313724),(1174,1008886590141939808),(1175,837755852756664378),(1176,576527279736995928),(1177,28186771550),(1178,13097638680886774136866),(1179,1139536065151385753),(1180,9335079445721964413122),(1181,16980345005),(1182,8301611360449639276638),(1183,1117024658647875663),(1184,14429569159),(1185,3481903),(1187,8264798949191550115857),(1188,601708682971479263127449272524),(1189,113812742193227),(1190,125907906732129),(1191,1053937981860438171),(1192,8966153571994233585811),(1193,64080595611984007657504902),(1194,1117016417008984216),(1195,563003285842837578),(1196,14765744323),(1197,3383607),(1198,2810167),(1199,16980418780),(1200,3449175),(1201,1080987069697146934),(1202,819735405792378934),(1203,1089990971155439762),(1204,4722830405312002252814),(1205,3947873480190233624590),(1206,188569398591502),(1207,9335079443522806939842),(1208,9150593984536427307062),(1209,3416445),(1210,113811198787734),(1211,13892796555),(1212,13893066891),(1213,1878064824006098994),(1214,6937183316948720518830955654995990),(1215,6899902018972895789110),(1216,117659825176662),(1217,14315123807345938333762),(1218,102815881175164),(1219,8633913996085943459883),(1220,2072805),(1221,10336018579),(1222,12550611091),(1223,16309330098),(1224,120409073827982),(1225,1080992560543703119),(1226,78624410157102),(1228,102814740168794),(1229,102816082477195),(1230,14430003350),(1231,4243016879570600280086),(1232,18136064257745605194104854),(1233,1139547611231699122),(1234,14698070163),(1235,3416411),(1236,2842967),(1237,34760011924706101771681818),(1238,1896072624640409638),(1239,1139536065151434946),(1240,35727180924619681989657286822121291802),(1241,136355549806721),(1242,1117015865105063990),(1243,113813010628679),(1244,1035947225669755014),(1245,990912328639307915),(1246,8486484121853924925523),(1247,13208413754460270542886),(1248,1396179110363324454),(1249,927821796849270862),(1250,8634085096041432768608),(1251,1117019166458519654),(1252,16309330130),(1253,133605830647955),(1254,1040449725315375251),(1255,1135030266030686301),(1256,94905289007684416478355482),(1257,136351657074840),(1258,1080992567254663265),(1259,13892796561),(1260,8486484158686758821927),(1261,108202661326189092844003375),(1262,9187573052623585460403),(1263,14429692051),(1264,1121520016703504534),(1265,9150404798711757217846),(1266,12550840474),(1267,15369625702),(1268,1008926723457204320),(1269,8634067138824709456076),(1270,2028404384168011861222355525255174),(1271,15101288653),(1272,12766097240998065963099),(1273,8966135553199758000274),(1274,3984978645767281827854),(1275,3416435),(1276,11142315338119445266446),(1277,14351864145614343323654),(1278,14698127502),(1279,13651153631026661179442),(1280,29922832695026112912244742),(1281,8634085135073625366571),(1282,57493857433903213955488663598577344538),(1283,9298086840444423774301),(1284,1080966171660509242),(1285,1360130521329614865),(1286,8486470663288824971407),(1287,118207567044679),(1288,8929206034605582499975),(1289,166035852746790),(1290,10335928343),(1291,13208332681418425950255),(1292,3121467),(1293,14698373298),(1294,13892763783),(1295,120410684416142),(1296,1080987062314328081),(1297,128657558978707),(1298,131955220938849),(1299,13872528070709923864664),(1300,1089984369185931361),(1301,1121521666641903773),(1302,13651108582383788974135),(1303,76472970792326687528386754),(1304,15100256345),(1305,16617195862012337906097615151594356742),(1306,35063091961341453690814502),(1307,9335174031210683580598),(1308,16980344949),(1309,16979501149),(1310,1396198905330753591),(1311,12618090910408166268998),(1312,3481963),(1313,139102919409821),(1314,1080987064529297504),(1315,479159448337125967234458777065634606596128),(1316,3416427),(1317,128657693171867),(1318,125356406571179),(1319,133052987965554),(1320,76473450448206100000424093),(1321,927837190817448070),(1322,14698438810),(1323,1026944424797028505),(1324,1163291),(1325,13356005721448725102666),(1326,14020088508102268911676),(1327,221199),(1328,9187505493132019597506),(1329,6937153602757642903437406078885910),(1330,963870386017198219),(1331,15101239507),(1332,2515308503280075497729613917339700),(1333,1094495120404332698),(1334,3449191),(1335,114852675792881974466011165),(1336,68917073748282960992862402),(1337,8412710711340798935190),(1338,1040449725517127830),(1339,120410952851598),(1340,113813010702471),(1341,8412728726839155589314),(1342,968389382498336903),(1343,463901001544753194),(1344,8929206034601757237383),(1345,15369650290),(1346,14698537099),(1347,1396163716931960857),(1348,1080977172481187894),(1349,12013715603),(1350,623995230382314998365729513623),(1351,13872528070710125060121),(1352,7933050325029493072014),(1353,102815746965555),(1354,1026944424528675010),(1355,15436898511),(1356,1035935120370294823),(1357,4929066279031579845472555744329754),(1358,8486326530506415587462),(1359,1089992620221554834),(1360,1035928531287302278),(1361,10335953035),(1362,16711950551),(1363,1094477526070509718),(1364,13892722715),(1365,131953543463056),(1366,7379382256351304581254),(1367,900803498089742475),(1368,13892763793),(1369,123709488259223),(1370,86321730297995),(1371,188569935560726),(1372,15200693644017212915800),(1374,102814606041212),(1375,118203473354823),(1376,123314123386402266375880770),(1377,27918336094),(1378,38690238350587407785787421),(1379,4612231017210527318076),(1380,4722929496601989464156),(1381,2535600816102142132265419658395682),(1382,136904567431383),(1383,113809789468811),(1384,1950088878576943126),(1385,14497276099),(1386,3514715),(1387,8929215044004330725581),(1388,1117024663614005338),(1389,4722789853673566847002),(1390,1843413),(1391,576512433041326102),(1392,4722789869067065245721),(1393,16617114724944771795730637837180223498),(1394,113261778444366),(1395,118761685926023),(1397,896342341883292443312474710090),(1398,136904298954967),(1399,846805999452776386206116528150),(1400,569520428081687583222958457026),(1401,13208413754460270772294),(1402,119861331779735),(1403,2028466291749516073565333873770506),(1404,76473302901271258924990638),(1405,1058469622188753101),(1406,1058466323049701515),(1407,981886983818403975),(1408,38689094629935189449990173),(1409,9298276039463033012434),(1410,120410617757883),(1411,921139219441970303187357958226),(1412,13624361099),(1413,12550815901),(1414,1228939),(1416,1040450275608510671),(1417,139102986543307),(1418,12175256455500821782571),(1419,6369256027706776000641441565368346),(1420,1228827),(1421,1121529913046376658),(1422,1121520016971981005),(1423,10067517575),(1424,8486511180284925698087),(1425,133603213394067),(1426,128655411265710),(1427,8264830478787793731680),(1428,1121529913046393045),(1429,2535581007851665260734022372622370),(1430,1261591),(1431,221207),(1432,8302012232500166361208),(1433,3039579),(1434,102814673133707),(1435,118211594018951),(1436,139104060448981),(1437,139104395952333),(1438,118761685926041),(1439,9335079443521531822237),(1440,10066550799),(1441,120409073991837),(1442,114852675792886373922201692),(1443,9298276039463033053394),(1444,8929206035155875692742),(1445,599233709292125307270466224332),(1448,981904030141407378),(1449,120958493655094),(1450,12550643854),(1451,623996742166823858302160109778),(1452,1139544311555875029),(1454,120960977617053),(1455,136904298913987),(1456,14698430651),(1457,8929215044004330766538),(1458,8929282601297611768013),(1459,1035947225669755031),(1460,133603213615274),(1461,842273196279382070),(1462,16617195862012035563948715911860674566),(1463,1121529913046163637),(1464,9187505488733838868674),(1465,9187505488733100589209),(1466,139103993299117),(1467,139104932823221),(1468,139103993290957),(1469,1089973926376145066),(1470,1090000867967975594),(1471,4722888963654916227154),(1472,9187505493132153921730),(1473,14429593735),(1474,896306371543924372040243961903),(1475,1053945129088696492),(1476,4612122919274464084000),(1477,11543978038),(1478,54407454853935372958834831),(1479,1103514961828012178),(1480,13020651674),(1481,238047421874190),(1482,14698602643),(1483,11585118260682304167978),(1484,14429937811),(1485,14429667463),(1486,1026944424797077698),(1487,8265109701964690702432),(1488,873796744135131270),(1489,8966135548799832473746),(1490,114852675792886373519163437),(1491,8412728726837745918105),(1492,9298140877039728304144),(1493,8486470663288824971398),(1494,1008885488952279119),(1495,1094498968963571890),(1496,1094498968963571893),(1497,73450582456316567458594962),(1498,15906685155),(1499,981902926401323098),(1500,166579703005206),(1501,41376846315334957961761766466668077198),(1502,1693423836756484184),(1503,8929282580404407533741),(1504,10537255051),(1505,7505115550093248009750285254524978),(1506,1080977172750008378),(1507,1008919575893254223),(1508,136904633884774),(1509,1080990361252012111),(1510,1080990369439334479),(1511,1080990369440186470),(1512,6774919088359350094984720541106190),(1513,14698373290),(1514,126455918223462),(1515,8412589094907325833362),(1516,102266662387770),(1517,120409074057386),(1518,11745280135),(1519,11745304711),(1520,14698094739),(1521,8855364977177434046561),(1522,131956764057679),(1523,927843787484176442),(1524,6641535016349532831889),(1525,7158178967197911695494),(1526,8707682909056487833629),(1527,12550750347),(1528,133055739748507),(1529,1139547061408850093),(1530,1135043461848514738),(1531,873797845257437327),(1532,134156727574675),(1533,995415378779332754),(1534,1117024662808625169),(1535,96217603424391),(1536,1117015866715676750),(1537,12550840490),(1538,1135026963334570077),(1539,1008891537675518010),(1540,7600743172038122463310),(1541,9150517385956749787256),(1542,120960977617083),(1543,112160656171146),(1544,6862891440531216744481),(1545,1080983771161567322),(1546,9150287705671201398812),(1547,7526974223339490459784),(1548,8265123232005697019962),(1549,282281160255261575416230772770),(1550,1139536065151557826),(1551,1026944424528593053),(1552,73450730012249808406995078),(1553,96217066496016),(1554,1080977169931051024),(1555,1080992560543703057),(1556,968374534997622918),(1557,136904499888263),(1558,963870386017124486),(1559,1080980472493310064),(1560,125356876398764),(1561,579423645832091459789945266202),(1562,1085487363474014287),(1563,981897974974726161),(1564,9298248963432396005392),(1565,1117015864971198593),(1566,1532043),(1567,1974499),(1568,102816485294234),(1569,139104933011692),(1570,8486321992267675230262),(1571,8486321976872633163830),(1572,6715263404610951700495),(1573,1008889889079304216),(1574,2028466291749516073564784185065478),(1575,133603750527158),(1576,1139544862251368620),(1577,76473561182699992212930731),(1578,1139542659670909103),(1579,927825092631789585),(1580,14430101639),(1581,873796744336457862),(1582,120406858768467),(1583,1080992563093913679),(1584,131956429406352),(1585,65289816381322892860866696),(1586,1080987063388069905),(1587,1135028616763613340),(1588,1053955569616691217),(1589,1135030815786868892),(1590,125903745982543),(1591,995413179554291858),(1592,1657391190910009447),(1593,134705611301043),(1594,1896078671618916402),(1595,1053945129290023084),(1596,128654538793098),(1597,990912328639144093),(1598,136355549880537),(1599,4722803383716654194714),(1600,138555109933185),(1601,9150422813659485626426),(1602,9150548930945954291766),(1603,15369699448),(1604,138554572284025),(1605,1117015867252736089),(1606,84122774093878),(1607,856730678146176996341057290266),(1608,7896134288640320413774),(1609,132503365402640),(1610,233104854622302),(1611,8634085150470546735193),(1612,8929233021562488823895),(1613,1080947479962837016),(1614,1026944423790395545),(1615,136904902541418),(1616,113262784815201),(1617,9298167934925336166493),(1618,132503366434870),(1619,100067638911030),(1620,15101288605),(1621,8412728729036769173657),(1622,68917073748282960992985282),(1623,10268844167),(1624,940906974040123966614305194044),(1625,1080994218401956011),(1626,139104463233197),(1627,9298276039463032750258),(1628,13208386729564038815782),(1629,134156727894211),(1630,1135020365459718241),(1631,927827294809759772),(1632,1121521666641985730),(1633,108202698242195238399959087),(1634,8928926755895965884507),(1635,1035907085978312783),(1636,118761685377159),(1637,9298194954321929101383),(1638,12282208403),(1639,6862873421734660751393),(1640,1035941171577012241),(1641,136355549028477),(1643,1117005966950203505),(1644,13208332681419566997542),(1645,96217334956144),(1646,7600716163088030679153),(1647,1026944424662884552),(1648,1135030265225281660),(1649,11745280145),(1650,963883579619549270),(1651,1008902533463023712),(1652,8264798946442771046479),(1653,1135039055814991951),(1654,9150639029324163661929),(1655,1117024664419311718),(1656,136351522848888),(1657,2842752),(1658,4722848418613416288282),(1659,133603213615258),(1660,13355924648408021327914),(1661,13651113095330339184727),(1662,68917073748281861346967709),(1663,1000293334364073782189368819741),(1664,9298276038910189863029),(1665,1089984369185931377),(1666,1135020365459718257),(1667,15235186860),(1668,1139534412863864922),(1670,9150404784419448447030),(1671,108203325485551235583762502),(1672,13872528070710125273191),(1673,1099011914909573335),(1674,1094495120471548039),(1675,74962034901235487602073643),(1676,8264848490437457002592),(1677,170161290407195015609613930756355599433762),(1678,18777373889420107413318357340679110690),(1679,103367622207080622914215958),(1680,1396179110363324438),(1681,9335079445721964536002),(1682,98967590469656),(1683,128654941454442),(1684,8855491110951476633678),(1685,14757935755252007075892),(1686,113261778665550),(1687,8486430115490425069607),(1688,1950117466483318798),(1689,1117015867520983130),(1690,67707889381477186628796509),(1691,123157383315552),(1692,47153494062834282639663137),(1693,702645114417979425),(1694,126455918198886),(1695,968380584526274698),(1696,9150620988537844391975),(1697,1008908578696323130),(1698,8966144560948835467414),(1699,1139544311555645621),(1700,309517351981630540618521763869),(1702,10335936647),(1703,11437247068317056942099),(1704,1121521666642108610),(1705,16711983320),(1706,8634112112688173015079),(1707,91282533493058972573622286),(1708,109412398870107956040917039),(1709,138555110088899),(1711,247607957310063223079140941863),(1712,13020651677),(1713,113812004118673),(1714,10537345171),(1716,108203325476538538166509615),(1717,11745312913),(1718,1914089222441812010),(1719,10537279627),(1720,4612194984015730294826),(1721,1026944423119003801),(1722,98967590502428),(1723,117659489140822),(1724,14020538874662478503996),(1725,1080977172749623354),(1726,7785102518687781052495),(1728,576493741612089370),(1729,131953476337776),(1730,111829881506892948957519927),(1732,16980385949),(1733,13577366654731688960103),(1735,7600716159789227188321),(1736,139104933011676),(1737,38689869402176441069002778),(1738,4422095188154644224748008728879250),(1739,122407096840672632358789126),(1740,113813011087375),(1741,15302295723),(1742,896375582583995310105178890287),(1743,108203104088588605979025455),(1744,1396146124410445865),(1745,73446966471072129072193565),(1748,8633733831765856927850),(1749,1053910490579599466),(1750,11437661425872195174447),(1751,108211921663782136048042022),(1752,39881586343669805999380072105186385967),(1753,886401642303803698614343491631),(1754,136905372647510),(1755,170434436194342),(1756,3539072),(1757,1396146124209086479),(1758,132505513279574),(1760,1139544862251368629),(1761,8966144560399012757676),(1762,2547840),(1763,70372435574822),(1764,8633783371911648034922),(1765,138554572284001),(1766,8855491099955487432747),(1767,1134986279256989775),(1769,119858848432218),(1770,8855473044873370263623),(1772,58491062446391488167112047417361137696),(1773,58491062362195244701993486051009331232),(1776,6641602571443454615585),(1777,76171476923427309207920729),(1778,9298086840441269624910),(1780,9298239962829606887517),(1781,9298239962828600221775),(1782,125903745851471),(1784,12080783472),(1785,1080977172347584609),(1786,8486186877131357364311),(1787,8043708236831480209423),(1788,91281943089141334170525734),(1789,7600761203479598972961),(1791,8855139800492855271457),(1792,8855139800491848491041),(1793,4868288383326301830103629191413848),(1794,12550750365),(1795,7707939643711617773674649356976188),(1797,76473745663674071601545388),(1798,1080990368231374945),(1800,1094495120403849351),(1801,9150593986187239162008),(1802,76171477310785256680046680),(1803,1040450275608486038),(1804,9298212957725321977899),(1807,5132063721434125112150308842307734),(1808,74961665925842512922214550),(1809,626471110977417104378448765102),(1812,1134986279256989793),(1813,131957301559440),(1814,125903745982561),(1816,98965778079823),(1817,38690238436166247341867100),(1818,8855401009271242760281),(1820,13892821131),(1824,54407454853935372958818443),(1825,6641535016349532831883),(1827,1094495120403906699),(1831,8043618171440365453455),(1833,14698340499),(1836,65893098771551687354810400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea407483810bc1 0x57c43b872b0a96 0xf1c21a879d069e 0x96c43d886d0bee) (w 0xffc2098773108a 0xb4c1cf84790652 0x32c12e80e710e2 0x85c43b40f7805e)) (q (w 0x11d446c886d069e 0x21c4169884501ee 0x39e07380cb04ba 0x32c2d1839f0f19) (w 0x3de12e80e707e2 0x32c07b8989167d 0x32e12e80e707ea 0xa7c6ad8b5f08ed))) (q (q (w 0x121c62740e7853a 0x32e1d3825b0196 0x269c0888a051361 0x2b0c4cd815302ae) (w 0x2c0c1c084a1151a 0x163457540f7805e 0x2b0c71987b11492 0xfcc250421785ee)) (q (w 0x9761cd8af0844f 0x54c2a586bb1519 0x269c24581110942 0x200440284351586) (w 0xbc23d80cb101e 0x2044017821687eb 0x205c40a85ef07ea 0x10d44028801101e)))) (q (q (q (w 0xbc35142178196 0x1b44601800687eb 0x2bd40fe815714a6 0x2c0c15481f90942) (w 0x152c61f825d08fe 0x11ec10b8c670a9e 0xeec26c84da88ef 0x3d461e8174890f)) (q (w 0x2e6458184d9078a 0xd8457a83f489af 0x11ec21a84a109ae 0xe6c1f4848687eb) (w 0xfd623d83f5090f 0xfd41eaccd307a9 0x97407b855c87eb 0x11dc1ea83f50d76))) (q (q (w 0x11ec10b8c67086a 0xa141a5879e81ef 0x166c2cc87891962 0x38cc18b86d90e02) (w 0x21dc23f852311ba 0x1dcc21a854b090e 0x21f443d85ef10ea 0x235a10bc02f08f6)) (q (w 0x11dc43b84a1078e 0x21ec43a821710e6 0x11ec07b884510fa 0x2044017893c81ef) (w 0x85e1ea8815101a 0x8b405185990425 0xacc384824309d6 0x22a43fa81911262))))) (q (q (q (q (w 0xf1c45d8897106a 0x28e01785ed0cbe 0x16f433a8cff0bb9 0x13bc278859b0b32) (w 0x1c2441687ab0ef6 0x2ef438088e11262 0x10d401788dd0dde 0x9144018a928427)) (q (w 0xf121fac0cf01ea 0x134c15783f513e2 0xfd601784a50a32 0xbc5818a8d13e1) (w 0x35041fa88ac88ef 0x84c05143f58ff2 0x28e1e385550ad2 0xfd405186eb115d))) (q (q (w 0x269c32f8a6d08ee 0x10d456185ed1266 0x15540e083170196 0xf5407c8c6708fe) (w 0x1284017847b078e 0x9740658549042e 0x319c23d80f70aa2 0x33c58f87a08147)) (q (w 0x197c6fc8243155e 0xfcc2e286fb0c9a 0x13945cc84a1078e 0x704439819110ee) (w 0x201443d87e90aaa 0x11fc07c83290146 0x15442a4825d07aa 0x11ec63380cb01ee)))) (q (q (q (w 0x17c42eb40a3805e 0x28a07bcd2910a2 0x1c7a051c47b154a 0x9ca07cc7330322) (w 0x33f425041c191fa 0x85e09289148427 0x1aec3018d7d1605 0x205c40a85ef0a96)) (q (w 0x32c21a8801101e 0xca6113825884bb 0x9760518d6104b9 0x2a9440381fd17cd) (w 0x211c2f9885687eb 0x32c6b083f488ef 0x25a212ec0a304ba 0x1f543f481fd1bee))) (q (q (w 0x152c439854f0f96 0x201443e887b0bde 0xfd601780cb04ba 0xfd45528c3510d9) (w 0x204212ec25d108a 0x264a1fac8011a86 0x34a4284448785ee 0xce226bc857109e)) (q (w 0x2232243c02f090e 0x84c40344d989da 0x202c4008811069e 0x97405180cb1ac2) (w 0x136e0dd817084bb 0x32c40582130145 0x201c2a48a088427 0x97406588010426)))))) (q (q (q (q (q (w 0x22a40c887f48427 0x372c522888c84bb 0x28c6b0821289db 0x28c4058d228147) (w 0x7f450442138196 0x84c40383510e42 0x24ca109c0cb1002 0x351c12c44f9805e)) (q (w 0x7a448944fb8c26 0x13ee051821309f6 0x9c226ac54b09a9 0x13f41678b370afe) (w 0x79c486817b039e 0x1354489898d187a 0x79e05182130a96 0x15746a381f91861))) (q (q (w 0x79c05189890d76 0x9620f3c21309f6 0xa8454a44d59556 0x28c0f383ff1312) (w 0x9c42bd85e283cf 0x1b0227dc5190a1e 0x2624691450f805e 0x261412c45198146)) (q (w 0xc8c28f81b90b9a 0x14645ac8479064e 0x84c0f384fb1a8e 0x79e1098d610146) (w 0x34a109cd071c15 0x168c32b82550c7e 0x201a0f3c0a303ce 0x202c05e85f71a46)))) (q (q (q (w 0x79c051802f102a 0x19bc0f344fb8196 0x388a051c0a309f6 0x9c40de85490aa2) (w 0x93c051421b8436 0xfcc12c40a383ce 0x79c085841283cf 0xa7c14d8ad3133a)) (q (w 0x351c36185810b46 0xa5c14a87ff01ce 0x14d2051c0cb0146 0x1c1a065c3dd1432) (w 0x1bca073c2671432 0xbc1d641e7805e 0xeb6017849884cf 0x10721eec02f083d))) (q (q (w 0xbc20d4413805e 0xec601783b08837 0xeba1d9c02f0765 0xbc21043af805e) (w 0xce60178338883b 0x1e6220fc02f0f39 0xbc56f4421805e 0x13ee0178ae08933)) (q (w 0x2b0a28cc02f0e11 0xbc47a457f805e 0x175e01787108b97 0x1a4a2f0c02f15b5) (w 0xbc01045ed805e 0x18fe0178bd08043 0x2c02159c02f0565 0xbc2e7466f805e))))) (q (q (q (q (w 0x1a4e01788ea8b9f 0x2bba351c02f16fd 0xbc47746c1805e 0x1bae0178ac88da3) (w 0x2a6a379c02f158d 0xbc64a46fb805e 0x1c260178d708e0f 0x1c52281c02f0a05)) (q (w 0xbc2934711805e 0x1c560178b888a4f 0x31fa3ccc02f12d1 0xbc2a1479d805e) (w 0x1e7e0178dda8a87 0x364a3d4c02f1bb1 0xbc47047cb805e 0x9be017826e8fab))) (q (q (w 0x38ca401c02f1c29 0xbc53148d7805e 0x17ee01785fa91bb 0x24c2470c02f148d) (w 0xbc56248eb805e 0x23d60178e0291df 0x2f2160c02f0581 0xbc4be40bd805e)) (q (w 0x199e08c8666805f 0x17cc45c86571181 0x269c1ee49318bf2 0x20ec44e82f49267) (w 0x251612a8a4e927b 0xbd4460496983f2 0x265e14b8cba92fb 0xeba4cdc69b0761)))) (q (q (q (w 0x7d401049b1956e 0x19a6223866893e3 0x3640c8896d0761 0x25ae140896a92db) (w 0x28163bd82811019 0x25a461f85c70f29 0xfee25083f107f6 0x100453885c7132d)) (q (w 0x329406c89b08f2b 0x160c12783610402 0x13144e4885f0ea6 0xfec61f87950306) (w 0x12841e383f1080a 0x1cc21fdc969093e 0x1fbc0fe896d00ee 0x1d4c425824f056e))) (q (q (w 0x6123cac89110be 0x29c44d8c1f904aa 0xf1c1f884010f2a 0x8412b854b0a9a) (w 0x1e5624f84a10a9e 0xeea504c9a70825 0x17c43de4a1987e2 0x291e12a8a459b06)) (q (w 0x19ea531c0291501 0x19e21f0c3db07c2 0x2f040ab80f501de 0x2a066358aae94e3) (w 0x19e2546c1cf149d 0x2ad465781530242 0x20c03f86789537 0x50e0a1809c955f))))))) (q (q (q (q (q (q (w 0x35bc5e0808d1451 0x3940708678956f 0x1f542ab88aa9577 0xd3c42985f91587) (w 0x22fc0fb8944958b 0x32640fe88b9158a 0x2abc2478a7110ce 0x2aec3ad81610e72)) (q (w 0x7f43284945956e 0x251405889d710a6 0x2aec3ad81610e72 0x154c4594651956e) (w 0x2ade1298a4e928b 0x2b1e39c8ac583ee 0x1e040ae815f0eb6 0x2b260a986518ca2))) (q (q (w 0x2a6c33c80911451 0x2a6e0ab80590242 0x2a6c3c0815f158d 0x55a54dc6511592) (w 0x2b1e0a98121155e 0x5840ae87390f02 0x19463288a9b0eb6 0x2b404dc09b0289)) (q (w 0x412056c14d155e 0x13bc1d7803b06c6 0x18b434d820909e2 0x17d42e5849911d6) (w 0x9641eb88b90452 0x30ac3fb88bf03fa 0x19e4409801701e6 0x18345aa886710f2)))) (q (q (q (w 0x33c0568a7113fa 0x7dc30b8621158e 0x22740b18d6f0c66 0x25c09f875b0ca2) (w 0x3ce24f8888815b 0x31341ee41058ca2 0x5c2e5850f15aa 0x214c0aa86790222)) (q (w 0x31c2ad8bf702ee 0x1edc44d82591556 0xb5c22f80bd10f2 0x11c42af8c8908d6) (w 0x227441d8a2b117e 0x2224056849f086a 0x127c67e88670ca2 0x1944444883b113a))) (q (q (w 0x5de6af8242815b 0x15342e5869b005d 0x2f43fb80d90a96 0x219c46088790bde) (w 0x41467e847108be 0x2b445c8969117e 0x222441d889d078e 0x2224250875b0ca2)) (q (w 0xa1468e402f8ca2 0x166c2cc8b2b0bba 0x146438084f109de 0x226c45f811711d6) (w 0xf72056c7b71072 0xae462689070232 0x2b541d883af0562 0x1fdc06c85cb0d36))))) (q (q (q (q (w 0xc5c22d8879049e 0x2b41f88a6110ce 0x128424f83c7086a 0x1edc44d883b113a) (w 0x1d6c3c086511112 0x199a056c853005e 0xae462683dd0236 0x2b5411683b1075e)) (q (w 0x13ec2e585190d36 0x219c43c87f701b2 0x117445f80bd05ae 0xf1c21a893905a6) (w 0x2274250849f05ea 0x1edc41c889b1076 0x1e043ad86511112 0x214c05688c1005e))) (q (q (w 0x17c44be88be815b 0x222441d889d0bea 0x2b0c45f41058ca2 0x128424f8bbb078e) (w 0x227408280ad0112 0x1ce432888891076 0x1d6c017878102b6 0x4160fe88b8815b)) (q (w 0x1e040ad8739015a 0x2ada017c75b005e 0x43a056c02f03f2 0x346a087c49d015e) (w 0x14641c884f109de 0x21e428788c111d6 0x1b3c21a8939062e 0x243c24f83c707fa)))) (q (q (q (w 0x22740a981110942 0x1edc41c889b1076 0x17d40e386511112 0x22e40178257117e) (w 0x42c25040ad815a 0xbc3288889015a 0x42e09981be815b 0x2ada08cc1170e01)) (q (w 0x24e2017c02f015a 0x6bc2f040ad921e 0x17dc49888be837f 0x185e3b18a9c845b) (w 0x18861a085531495 0xec2328c3690a1d 0xda420e466792ba 0x24c60d989068ec7))) (q (q (w 0x104a188c3230621 0x2dea4b4c9a70222 0x82c4084a4b9806 0x2a6e56a848a94e3) (w 0x28d60c8820b1469 0x7260e681c904d1 0x106a561c45d1695 0x2b4c40f441b886a)) (q (w 0x12602489fa9593 0x5256dc5491065 0x1f7a56fc00f0026 0x2b866ab880d0f32) (w 0xeca574c3690825 0xad42664aeb86d2 0x2bbe2238da2856b 0xeca578c5f110ad)))))) (q (q (q (q (q (w 0x4642ec4af58d36 0x25ee4bd857e8233 0x2c060ad82530e99 0x272587c24f0179) (w 0x75c176891d0106 0x9cc61e8939025e 0x16fc2f184a10bca 0x8e4119825310be)) (q (w 0x207c31e8b6104aa 0x2d54092809a83af 0x26e31e823703ae 0x5743b8812513c9) (w 0x94c3a6809b10b6 0x26e0fb89810c7a 0x190a0ebc6590bad 0x1ca4129898103f2))) (q (q (w 0x18f647b88430136 0x190e0928d4d16a9 0x2f44c085f50951 0x1966125824f10d2) (w 0x56c3b88643009e 0x26c394863d0e9a 0x56c70287708c7b 0x95c12a874d1b36)) (q (w 0x13c04d872910be 0x2fbc48e46438cb2 0x366c027863d131a 0x190c32c885f04b2) (w 0x54c06380fa8c87 0x94c58087710252 0x18f404d87290c86 0xeb204dc659009e)))) (q (q (q (w 0xe9406641298876 0xe9615784e0819b 0x70a31eca410bad 0x17c408c46438ab2) (w 0x7dc39441198a46 0x19662ab884306a6 0x19640f98c771301 0x155c42183530e52)) (q (w 0x1b7c4214659809e 0x216448e88f70afe 0x1b7e0888bd30266 0x23e232cc5510cb1) (w 0x12d23a6c64d0cbe 0x147a0e8ca4b03a2 0x287463988630622 0x9c42f186df01ca))) (q (q (w 0x73c0ea8435123a 0x30f45c885f50cb2 0x21a45b0893b131a 0x173440f8257130a) (w 0x14542c14311809e 0xdc460182391b82 0x13c2af82590466 0x12c1998682896b)) (q (w 0xf74326836f03be 0x172c6dc8ad50a1e 0x13fc48e8859002e 0x4cc0978137086a) (w 0x27942f28dc10222 0x292c0d28d9b0472 0x21a42fa84b510ce 0xc442af885f0f36))))) (q (q (q (q (w 0x292a188c7c9009e 0x12d60e781d51886 0x13c18882551302 0x17c406087c88623) (w 0x2182341c31110d6 0x366c52546598cb2 0x1f9c0c886588dbf 0x1a0e34186598f92)) (q (w 0x1f9c13882011b8d 0x13c188886b0be2 0xc4634181a50cb2 0xf7232ccdc50485) (w 0x156c6724683887a 0x3142188c31103e6 0x35da2d7c17f0b5e 0x1e646de479b8622))) (q (q (w 0x1f9c0fe872900ee 0x1e6c3e4831110ca 0x1f2608883dc8e53 0x210a42dc17f16f5) (w 0xc44432854d0e52 0x17bc6da88688e53 0x2794298894e90d3 0x1e6c298c3711806)) (q (w 0x13c434886b196a 0x2604394831110ca 0x1ca4434886b196a 0x12a2394c31110ca) (w 0x2fe463744a98622 0x1e6e13985e50b0a 0x12a44c082190b56 0x75a254c04f0e52)))) (q (q (q (w 0x2e40cd41d785ee 0x3021cdc39b084a 0x9c40d28dbd0322 0x1f9c0fc89810432) (w 0x12a443588690e52 0x27c4027831110ca 0x2e1a027c31110ca 0xc4610c817f0a92)) (q (w 0x1fc2212c31905f9 0x12a63fc85f5144e 0x1a0a394c11b07b9 0x266c2e546838236) (w 0x54a434c2b70fcf 0x32340a9486b8dda 0x2476047894091f3 0x99a4a7c58f0dd5))) (q (q (w 0x18840aa4907920e 0x12845b3899b893e 0x266a513c55702ae 0x12840ab8a27076e) (w 0x1a944b083b09337 0x21dc1f883dd10ca 0x20dc49c86cf07aa 0x289e1e384351132)) (q (w 0x117434a893315b1 0x100443283d50762 0xcd41998a2707de 0x55442880cf0222) (w 0x10d41e3899b02ae 0x24ce038849f0942 0x12b4580c19309a5 0x155431b88a90fae)))))))) (q (q (q (q (q (q (q (w 0x31343e989830aa2 0x104c245831906c6 0x1a2447489a70672 0xec44d586990d2a) (w 0x2c7e44b87b3106a 0x27ec25581b119f1 0x6c43174b4b8c6e 0xc7c283850b0956)) (q (w 0xd8c1b58b4b1306 0x29044b083af057e 0x1a9c35288b10fae 0x22a41ee85510ab2) (w 0x2c7c15c82b70662 0x21941ea845d15b2 0x20d416b83ef0802 0x10d449988970f66))) (q (q (w 0x2d2c4c1462f878e 0xebc15f836306d6 0x22c43eb8a4112c2 0x15442ac86a70d4a) (w 0xadc19888a907ba 0x1ecc41a82b905b2 0x1af427146a5912e 0xbe4626860105be)) (q (w 0xf2a271c36b05ee 0x64c33f84d300be 0x22a43eb84e3002e 0x269c2a885550826) (w 0x1a6434a88b111d2 0x289c1d889ab05ee 0xc9c1f888650d4a 0xab41ea8877062e)))) (q (q (q (w 0x18bc49c86cf120a 0x55442880cf0222 0x20d44cd860d02ae 0x226441b88970f66) (w 0xf5202fc3c7086a 0x226441b84711456 0x10041ea43cb893e 0x226441b845d0d9e)) (q (w 0xfc416983d4963f 0x9625a5c899106e 0x234555867f1542 0x2242ad8557058a) (w 0x1aec4e58cda9543 0x4f25a6c1530aba 0x155410d8617043a 0xadc4d588b9169a))) (q (q (w 0x2c344288877098e 0x7dc04a421b82a6 0x15641248aff1b06 0x92c10d88a90aa2) (w 0x36458681530fea 0x2a84428862f019e 0x219458f83c7086a 0x2b741e5805f1696)) (q (w 0x24e4201875905ea 0x128444c8837093e 0x46c5c888108437 0x1dfc41b821b0222) (w 0x128458f88770796 0x20dc5c8421b893e 0x1f5c4b588b08493 0x2c0230bc55b0aa6))))) (q (q (q (q (w 0x1f5c28f84e3094a 0x15442aa81a51152 0x269c45882690826 0x1a5417b861111d2) (w 0xec4513869d0d32 0x185c42886a51356 0x924408811b0502 0x1ecc41a8153019e)) (q (w 0xf1c21a8933112e 0x2d2c43288770efe 0x22646338905117a 0x2b7423f8327062e) (w 0x86c24f83cb163e 0x25b43fa44e38942 0x22a454e87d7056e 0x21941e385510aaa))) (q (q (w 0x10143ac849f1696 0x18fa317c8510942 0x1f5c35385590d12 0x22c46d882f70916) (w 0xf2c21a88510c5e 0x2d2c4328b1f10ee 0x2dc30b849f0942 0x1dfc408813d15fe)) (q (w 0x128424f8b1f0796 0xce230bc0590222 0x1fd434480d90d4a 0xbdc245824f0d4e) (w 0x18be42889331162 0x289c34a8c4d1411 0x2a9c3fa80d90762 0x22a415b89ab1172)))) (q (q (q (w 0x21441a6862f0aa2 0x20c048802b0e6e 0x53430b86ad002e 0x225c3d984e30222) (w 0x21dc1e384351266 0x22f402f8b4b10ca 0x2b7423f831718ce 0x1d6424f83cb163e)) (q (w 0x128410d83d5080a 0xa142ff4017910e 0x18f4286405f8506 0xa165688db88437) (w 0x82c2f043cb8322 0xa3c283883089c7 0xfec45f46178516 0x18be2f885ef1172))) (q (q (w 0x366a31ec239149d 0x1a66092827513ca 0x36e201ec03d0139 0x271444146a59726) (w 0x24161e987168faf 0x258420f8c5d075d 0xadc575493389f2 0x1506236854092d7)) (q (w 0x21124d5ce35110d 0x1d943e648dd91ba 0x79e2fb81e68ecb 0x324217fc38d05fd) (w 0x1dd24e2c9ab069e 0x221444688471a92 0x27964e7880710da 0x51c68b85f7100d)))))) (q (q (q (q (q (w 0x300432b84769413 0x289e06c83b088ef 0xeac48d4a9d87a6 0xedc4dc43ab8126) (w 0x26e62d180d2876f 0x2a9e6c185f519e1 0x2142575c24b03ee 0x7bc6784af195e2)) (q (w 0x2a844cd4b018496 0x24dc49d845d1272 0x92c44c88371b06 0x302a550c3d51366) (w 0x1b144a8899b058a 0x34c35d845d1272 0x33c425085571276 0x17d4450883d1602))) (q (q (w 0x26cc2a9824b1542 0x93c58787ad07aa 0x33c42f787bc858b 0x18be31788c092a3) (w 0x1cea550cc810179 0x30ea580c72d0bee 0x2c3e32b81f90496 0x34b258fc54d0589)) (q (w 0x2c7c16281f90496 0x2c7e2f78854858b 0xf125a5c24b12a1 0x3c6165838101e2) (w 0x5c40ba82950d85 0x2d3e2318ad6969b 0x2d6e659885b0a89 0x5625afc3d10759)))) (q (q (q (w 0x232c35b4b678122 0x2cc25bfcbe1195e 0x168c2c04b3187d2 0xc462a783109713) (w 0x2cea2fdc5f30bf5 0x17cc0944bbb88c6 0x9962f782648253 0x2fa183c9bb060d)) (q (w 0x5fc29840bf84f2 0x14c65788e0684f3 0x23ba46bc5f111ad 0x322413749bb8be6) (w 0xc41db84a084df 0x2241a081570aae 0xede01883b697a3 0x1f52523ca4707a9))) (q (q (w 0x17bc4a747d58bea 0x7460bf81d0929f 0x1a137c5bb04dd 0x3945ff4be784a6) (w 0x2fe6093815297df 0xf1409882cf02e9 0x2ffe1be8e471a8a 0x78a5d2c27f1749)) (q (w 0x1dd2600c50b0d9a 0x2c3c4d94c0b8236 0x2542550caa1017a 0x11741ea824b03f2) (w 0x2a8424f8aa1017a 0xba61748016961f 0x30d639d85f50e6d 0x317643d85ef10f9))))) (q (q (q (q (w 0x110622284410ce9 0x111639e85ef0e75 0x4aa633c1fd15d5 0xb1437b80770496) (w 0x2a9a637c1f918ce 0x1dc125802103de 0xb146338c6f186a 0x17bc40b4c67817a)) (q (w 0x2d2c05e4c6f902a 0x1c3c2454b4b83f2 0x23ec32289a718e7 0x152408d8d2718ef) (w 0x26246184c7f97b2 0x374c6ba8c7f1863 0x2c3c5508b4b0496 0xb140fc86f718ce))) (q (q (w 0x319c63b82c49697 0x2a841258dd30dee 0x2f2587c1f9161e 0x390404a4c6792a2) (w 0x33340aa81530052 0x349c5878111049a 0xb141978bd90a92 0x92c37b81d903fa)) (q (w 0x319a126c1f91696 0x7e4125824d1862 0x11a41c280d28497 0x17d43bf424d9276) (w 0x2bac17446f78f06 0x20442fa881485d3 0x92c17480bc95d7 0x93c1628aa1091e)))) (q (q (q (w 0x92e03b8736817b 0x93e3c285f10efd 0x5c174c5f11b9d 0x282e505872c9543) (w 0x1dd2587c1ef0309 0x2234403886d15de 0x281e503841e9697 0x98a633c7050b09)) (q (w 0x87c2c542638b4a 0x13640eb4c7f8702 0x13b44368847110a 0x32561c683729913) (w 0xe842da40a98152 0x211421d88569963 0x334e15b82669977 0x10c62188a9f0865))) (q (q (w 0x31ac5e88cdf0941 0x9144ae83b2953f 0x33566ea885092bb 0x1d5266dc0bd009d) (w 0x334c1d787f101b2 0x2e405b890a99bf 0x33fe067849899cb 0xe0407886bb0b15)) (q (w 0x82c06540f1843a 0x87664284a88197 0xf72254c2b71a1d 0x1db449c4cf399e6) (w 0x24e2685c4710ef2 0x150a687c80b0ffe 0x329c38f4d17835e 0x347605e82589a37))))))) (q (q (q (q (q (q (w 0x22a26a1c6890bad 0x22e443b88b10962 0x12a44394d4790ca 0x352643d887510b2) (w 0x179263ecc7d0941 0x26a42e74d4b8472 0x28a4d4c369057e 0x146104d5d94d6)) (q (w 0x9d410c8d9a9843 0x1e43244d6784e6 0x36c6a74d71835a 0xc6418f85069a9f) (w 0xc7e25789ca8633 0xfb61bb83ed077d 0x1baa350c4730d41 0x129c4064d778be6))) (q (q (w 0x31143f94d7d901e 0x35fe0d788f0988b 0x276a6c3c68b0671 0x192427c850514da) (w 0x141615b8d430672 0x33e402682bb0ce1 0xc6416c836f06ce 0x1ec4253848b0672)) (q (w 0x175c520868905ee 0x90a026c5cb15aa 0x36e432f88eb0752 0x36046af85428577) (w 0x1e6c5b4871a8633 0x163c3e343678b46 0x49c6a689fc86df 0x226c67d885c8753)))) (q (q (q (w 0x19c625e84b710de 0x36aa3cdc69b075d 0x16f23e3c5f70be6 0xadc4df485d8316) (w 0x33ee465869090df 0x253a5a3cb4715cd 0x10843c14d438ac6 0x18d2248c7750922)) (q (w 0x34442788acb0456 0x14b42c785f50b82 0x253c371852b0cea 0x1d843bb84f90de6) (w 0x163c46b85f50ed6 0xf641ef81170dde 0x12443ba87830bea 0x45c6a18ab88457))) (q (q (w 0x163c2fa84910456 0x17d42e1422b8f06 0x1e0c2fa825f0b1e 0x2eca115c22b0dea) (w 0x35145ff8131026e 0xdf413a8ba284bf 0x1246088891487bf 0x3d417781610029)) (q (w 0x319c1df452b81de 0x1cd21bbc3770b4a 0x5d2296c84f00ee 0x198c07a80ef026a) (w 0x97e25f837d04be 0x2dc415682630775 0x16966fa888284c7 0x222a31ac49f1259))))) (q (q (q (q (w 0x1d863f5875111be 0x2efa46fcb2d0489 0x2ade05e8ab704a6 0x55407a81330cf1) (w 0x298c33c4ab982ae 0x54c09b8133165b 0x19e25dfcb991572 0x2efc0a68029166a)) (q (w 0xf25dfcb991572 0x127c5558939155e 0x4bc33c889d0a92 0x9544aa806f037a) (w 0x358455b8bbf151a 0x292c0e781331076 0x1bc4352403d817a 0x95401e85be80df))) (q (q (w 0x2f455b8a4b151a 0xf641d8d61177e 0x2e0c6b789df0cf1 0x10fc1b187b0837b) (w 0x19e6518848a887f 0x2f411280b309a1 0xf442fd44d18466 0x23be2f788ee8d4b)) (q (w 0x54c0aa8b351575 0x134463c8270951b 0x2a365468133156e 0x219c0448b991571) (w 0xd7c64c88530e72 0x2ade247841f069e 0x2abe5cc8aaf1571 0x303443c8b0b1989)))) (q (q (q (w 0x2abc43386c706c2 0x25843ad80bd0fee 0x1ce455b843509f2 0x17240504aaf86be) (w 0x22ac15781e1030e 0x36e43cc87e70c9a 0xf1c3ec80bd0fee 0x22245df88670942)) (q (w 0x2a3445c84d1155e 0x3645df88668b93 0x1d6c05e87f70b92 0x9546cd45c9951a) (w 0x22fc557c2710fcf 0x134444e85c90bea 0x21e22e4c02f1172 0x1e0255cc43d1436))) (q (q (w 0xbc55b8ab916aa 0x31e255bc071045a 0x4dc2688271007a 0x22240aa803d8266) (w 0x22e454684d1156e 0x5122e4c5c900e2 0x25f44444145846e 0x17d411685f1117e)) (q (w 0x17224bec83b113a 0x6945254a8d8a9a 0x2a340fe80bd00de 0x9ca2e4c5c90fb2) (w 0x17241168889007a 0x1bc463b403d89a2 0x46c2a6885303fa 0x22243178d890f02)))))) (q (q (q (q (q (w 0x134643c8813045a 0x1f6426885491165 0x24f445f44d1807a 0x18bc26888b90bea) (w 0x3672116c22d1112 0x195430081c90d7a 0x55408885e10412 0x63c0c4807100e6)) (q (w 0x1edc0608d7f03be 0x2f43fb889b1072 0x36e4308864d035e 0x2802268c5d71482) (w 0x75c67c80790392 0x1784104855710a6 0x22ac038822914b2 0x77c527818f0312))) (q (q (w 0x1ce40fb80c11afe 0x21e405e87f709a2 0x18443268813035e 0x17262eb8a411b72) (w 0x227406c8d730eb5 0x178605e87f71076 0x77c0f08d5f0931 0x2cb2300cdb90c9a)) (q (w 0x55c43381210246 0x180406785e102a6 0x2f43fb889b1072 0x17842a986f08bc3) (w 0x178640985c91166 0x1782455c54d1171 0x17863ec803d045a 0xf411685c91289)))) (q (q (q (w 0x2bfc529493d8fb2 0x1bc430080cf02a6 0x226c41c85e1127a 0x8b440980bd0fee) (w 0x27b22f0c7d9007a 0x69c0c781890452 0x77c0f08a4f035a 0x226c41c87b703ee)) (q (w 0x1c404f80bd0fee 0x54c0ab8059027a 0x204c6dc864d019e 0x197c18c82428de3) (w 0x226c05e87f71b72 0x307407d43199072 0xc6414082531182 0x55c57f81f7149e))) (q (q (w 0x180403881550c1a 0x227444d88390de2 0x46c05e87f71076 0xc6643c88130f02) (w 0x1852378c0cf158d 0x13c41b5803b0002 0x23ac1d7810709de 0xf1c45f875b10ce)) (q (w 0x954129802f037a 0x7f445c8a4f0942 0x1edc300807b00f2 0x2f43fb889b1072) (w 0x7dc34d862d012e 0x204c18c85cb0de2 0x154c429403b90f2 0x22cc2f0803b0633))))) (q (q (q (q (w 0x8b401e87d90b92 0x172649e88528077 0x120c20f83491929 0xd0c56a889b087a) (w 0x6f451445e18b96 0x29430041bd865e 0x19bc24185e10666 0xbc0de8781087a)) (q (w 0x2f43fb889b1072 0xbe43385cb15aa 0x36454e83350c01 0x1fdc44d88390eb6) (w 0xbc2e5869b017a 0x2b14514402f9112 0x22242e4802f065e 0x1f6443c822d0076))) (q (q (w 0x28a2017c03d1026 0xee197834f020a 0x29644e883b14ad 0x90a079c03b01e5) (w 0x62447581a30202 0x166c2cc85bd1596 0x1e041408a6f0bb6 0x10d4367845f05ae)) (q (w 0x20e43db88b901e6 0x25cc6dc865f1182 0x204c484862f0afe 0x1fdc45f889d1076) (w 0x2224052875b017a 0x1f6401e802f0076 0x13ec0bb806e81e7 0x2a5443381fd01b2)))) (q (q (q (w 0x197c44d883908b6 0x204c484862f1b72 0x2f43fb889d1076 0x294079849f0eb6) (w 0xbc197803b1112 0x22746a887d9007a 0xbc01d88891076 0x1342037c3190077)) (q (w 0x22ac459881312fa 0xf401d885300de 0x370452740a58fb2 0x27440fb88c10c7a) (w 0x15fc0888781124e 0x2244be815513fa 0x1bc2a688b91166 0xbc01e88130fb2))) (q (q (w 0x29439c803b10a6 0x107c21b8ac0805f 0xec201dc34307c2 0x2f0201ec2b707a2) (w 0xf5c513406f8116 0x3ce2a7802e814b 0xbc0f9855b1a05 0x9d2017c0f31172)) (q (w 0x3ce2918509034a 0x1d62080c54d0e95 0x1d541e381010faa 0x1d2c2ab83f10eba) (w 0x416051849e8203 0xfbc2138101065e 0x40419787530e92 0x1d7c2c786d082ef))))))))) (q (q (q (q (q (q (q (q (w 0x1d243a9802f0b2a 0xfbc1e381770eba 0x5de1f8875507d2 0x5dc0d1c5490eb1) (w 0x196c28c41778aa2 0x1e241e081d70352 0x290408b86d90a46 0x1d3a0dec5f50bae)) (q (w 0x1d243a981bd173a 0x8b64d7875e837b 0x1d5c3a48753037a 0x152c3ae87590e86) (w 0xfc41f783c70ab2 0x6f626381770202 0x46218cc2810de5 0x344c08241198b1e))) (q (q (w 0xf1c36883338b1a 0x5dc35d8101065e 0x6f43aa83f10eba 0x163c11643e18eb2) (w 0x1d241f783c70da2 0xfc43ae87590ea6 0x6f43aa83e1005e 0xf8649c8b3a845b)) (q (w 0xbc1f084210ebd 0xf863ae87490ea6 0x1d742f783c70a31 0xcbc3af833307e2) (w 0x6f411683e10d76 0x1d2453d81770202 0xf1c1f883ef0ea6 0x1d4c3a483ef135e)))) (q (q (q (w 0x1ba458341018942 0x6f625383c082ef 0x29042f185210b21 0x1d02116c48b0d4e) (w 0xcce5c18d6f13be 0xba1f0ca651569 0x195c3ac43e9975e 0x13462fb85f90eba)) (q (w 0x27f43a0808d18ad 0xccc38b83a9172a 0x2e543a045958ea2 0x165469d88cb1706) (w 0x9c05045958ea2 0x122c2a887568143 0x61c122865d15aa 0x10f42ab874b0142))) (q (q (w 0x1d14017820b0ea2 0x17e41e540a1817a 0x15242aa87590e86 0x1d7a1e5c0bd0e8a) (w 0x15fc29a84d189a2 0x122c35589a70c22 0x82c21e83cb0eae 0x1d5a2ccc0bd0e8a)) (q (w 0x1d0c2fc83cb037e 0x1d2c2a6855b0eb2 0x44405087550b32 0x1d1c1058157019e) (w 0x1d1401780450266 0x1fc0aa8057017a 0x1342022c7511706 0x35a43ae40a18be6))))) (q (q (q (q (w 0x184c48587590e86 0x2e8c2dc84a5187e 0x143c536875f06c2 0x1d1c3a284f915de) (w 0x4cc08880bd0eaa 0x1d5a1e5c74102aa 0x155c2a8874b19ea 0x10f405080450796)) (q (w 0x55408887510e9e 0x1165c1874100fe 0x19bc17b85490ead 0x55c044874b1936) (w 0x1145cc80ef0e8e 0x1d44050873f087a 0x314a022c5950e9e 0x7bc6188b690b56))) (q (q (w 0x315461840a183ea 0x6d442d43cb83ea 0x28605e80a10796 0xf2e3fa85f90fd5) (w 0x262405e8d9b10b5 0x12d412c44d182fe 0x14622cac17f017a 0xf1c617883d0bea)) (q (w 0x1634250890f193a 0x11a425a81d50bc6 0x150449d81f90b2a 0x23f22a0c989017a) (w 0x102423c829d0a22 0x9c42f183ff0b52 0x95c0ea80af026e 0x24ec61e8d671b36)))) (q (q (q (w 0x13440bf89890d32 0xd9a057c5950a82 0x310c6288a370a2a 0x2bc4c480bd0b46) (w 0x262455743678cae 0x262405e86de8813 0xd9e1b384090466 0x3142204c0bd09a9)) (q (w 0x8e41b88c030a26 0x28405e825904f2 0x1d8213cc367015e 0x2c84441888709ca) (w 0x1fd21b3c9b31116 0x9e223cc75901b2 0x280a057c0af121a 0x282432b8dcd0bf2))) (q (q (w 0x17e43e342798042 0x1344488888489a3 0x268406c804e89ab 0x1df408d8281154a) (w 0x1d5c45381911456 0x354426a88750a96 0x16ec1fd8dab0416 0x225441980bd0fe6)) (q (w 0x135645884d1110a 0x64415b86670485 0x13c06c854b114e 0x128460e884f078e) (w 0x20cc05e87f30a9a 0x14462688885112a 0x386428889370ead 0x203c26a81470bde)))))) (q (q (q (q (q (w 0x221444a883303b2 0x2ba0a3c8b109a2 0x221444a8833183a 0x7e464f44d589a2) (w 0x135445b85ef116a 0x22da0a3c8b1028e 0x157c2f887d305ea 0x22542688885028e)) (q (w 0x17cc70c41479066 0x6bc0ec8279100e 0xa404a4279828e 0x2f40a9815514ca) (w 0x294c05880fa89ab 0x144605e84d515fe 0x11c41fe851383fa 0x2424250849f08da))) (q (q (w 0x764575854d183a 0x51c0d7880b0ffe 0x6bc3ff880b05ea 0x89c2ca4515828e) (w 0x9c452582191862 0x69405e8515015e 0x21042f7883c8433 0x15060c189508a2b)) (q (w 0xf540fc8c0312a1 0x8640d283f10b2b 0x1a544b4874c8b33 0x374c1b482bf0d3a) (w 0x34f406c81910f2a 0xfec652854b1a4a 0x12222d4c435017a 0x78415e864712c2)))) (q (q (q (w 0x17260c880d912da 0x2bc42e480711335 0x22f445188af05d2 0xba605e87fb009e) (w 0xe424589a70c55 0x155c39e811115e2 0x9d406c8785062e 0x28ac2a58a6103ee)) (q (w 0x1fec3de875f10fa 0x228c41f88a51082 0x101421a83c7017a 0x17c42a580168b93) (w 0x51c0d881690b92 0x165405e804f091e 0x17260d282190b32 0xe4121895b0c51))) (q (q (w 0x1cdc23c825d049e 0x225c41a87f50eb2 0x7e42d44039817a 0xc5c2378039049f) (w 0xf1c0a381b102d2 0x165420280bd009e 0x37c40d282190b32 0xe41278c2e8073)) (q (w 0xe7c05e804f078e 0x16642ca8401080a 0xba201cc1a50432 0x21f40fb8a61062e) (w 0x291445288410ebe 0x172401c855f0be2 0xf1c0a381b102d2 0x8642cc8595080a))))) (q (q (q (q (w 0x27243674039834a 0x292c13a89970736 0x171c20080bd0072 0x69410c85990b2a) (w 0x8640d2859504aa 0x2c7c42b4039893e 0x1cf42f887368363 0x1fec2f887f4849f)) (q (w 0xe425042e9817a 0xe6e37a82be8073 0x364121865d0d36 0x24443a344018322) (w 0x202c6a888050802 0x203463783fb0ffe 0x2a940274401835e 0x17c4408854b0802))) (q (q (w 0xe44c38e1918de 0x51c0d780bd0432 0x34dc2f987bc8073 0x7e432b8255028f) (w 0x32046018c308433 0x2dea10cc1f90432 0x13b44d985af1372 0x2f401c82790432)) (q (w 0x17c441b4039834a 0x17d43fc42199082 0x56213cc0bd0fea 0x13444424401941a) (w 0x23c44668d9e880b 0x152c53f8d3c88df 0xe405e8233194a 0x1fe2268c1f90402)))) (q (q (q (w 0x13b22cac7fb0bde 0x16e22ccc3d5154a 0x16a605e87051516 0x4cc0b980911335) (w 0x11e22e4c275016e 0x249464782410be2 0x77c3228647134e 0x10d42e48af100ee)) (q (w 0x2f42cc804f0432 0x16a45e982750222 0x291c0fb824f039e 0x80417483d504ae) (w 0x127c26884ed0072 0xca22ccc4d109da 0x2ba194c0af017a 0x8cc2d48329154a))) (q (q (w 0x2c63c43298b32 0x34c2d78b7b171e 0x88a2d4c9b9017a 0x26cc4dc85a904aa) (w 0x13440ec80bd0652 0xabc4a542238b32 0x22bc2f888a88653 0x165605e859489a3)) (q (w 0x166640385f71029 0x51a2d4c2551901 0xba0a3c5a903f2 0x15343f245a997ea) (w 0x22bc2f788ac8b93 0x17ce12a8d3c8bc3 0x18562a585f783f2 0x18540c882551949))))))) (q (q (q (q (q (q (w 0x33e46e94615817a 0x1e5412a862b9a5a 0x29241fd84a70a9a 0x327c2f981dd0c8a) (w 0x51c0fc854b0c2a 0x17bc45a43fb8072 0x41402745ef916e 0xce425382b7005e)) (q (w 0x2f420a82f719f2 0x17ce2c5802e820b 0x334c4ed8361094e 0x128454a83c7009e) (w 0x41462e849f08b6 0x1a2c2a681b100ee 0x192c524896114da 0x178447886450c8e))) (q (q (w 0x51c11180bd0d76 0x15042ca85150072 0x17bc0fe844503f2 0x206a082c54b07f6) (w 0x2bc28941478a9a 0x32742a684a105a6 0x1174236814703b2 0x212a0a3c10508e2)) (q (w 0x127c0a381b18a9a 0x51c2a68476828f 0xfee65a8b86828f 0x129c0f186cd0a11) (w 0x94c64544458322 0x16ac2c4836119a6 0x2ebc02781f91876 0x191c17b89611a66)))) (q (q (q (w 0x11140f18c01005e 0xe435d89c70322 0x26d420281470446 0x152c0828657017a) (w 0x1dc0fe8b0088ef 0x2e1c51a85988a27 0x271c25385e30b1a 0x101411181d90a96)) (q (w 0xbc01c80bd136a 0x14840fc8c3b0c82 0x195c0a3851308ee 0x4f40aa4477820a) (w 0x44003800d012a 0x28c05781fd03f2 0x179c320845d08e2 0x3422289c98903b2))) (q (q (w 0x2f6403b89f505ee 0x144a28acd270256 0x51c19784770ace 0x46c1164513820a) (w 0x1db40e182710ffe 0x76400788331046 0x30740a381050446 0x127c28884350bbe)) (q (w 0x14541978d8904a6 0x14fc0ec8223170e 0x11dc0fe84c30a42 0x2b0a116c105028e) (w 0x183c24d8a7b0b62 0x1454116845d12b2 0x14fc29e81fd170e 0x88c0ec84c30a42))))) (q (q (q (q (w 0x11dc0a3832f020a 0xdc41c241478a26 0x11dc32b8b390bc6 0x4160a38513020a) (w 0x201a0a3c45d12b1 0xf2a116c8110bf2 0x77c05e81051772 0x82c1358b2f0072)) (q (w 0xf2c4dc802f045a 0x249c08280bd1366 0x2c9401c81df0c8a 0xba116c1d90446) (w 0x313c49b43719372 0x2f45538259049a 0x8b411c87bb020a 0x7644c480d3164a))) (q (q (w 0x291a116c1050446 0x17c4458424d820a 0x1eec1ea4477916e 0x130e082822d09da) (w 0x93c6e58353002d 0x15844084017820a 0xbc65c89c1088a 0x1aec26885830322)) (q (w 0x130c00b8af10aae 0x9340e781f704e2 0x77c323892514da 0x11dc17482230072) (w 0x17ca00bc105045a 0x8b61b084a50ade 0x9366c185f91a6d 0x30d403b899b0f59)))) (q (q (q (w 0x26cc00b807103ee 0x8e455342e9820a 0x4141ea82e918a2 0x268c4cf802e85d3) (w 0x30c45ec84111a0e 0x4440678a470b5e 0xe405e815502ae 0x5c03881050446)) (q (w 0x171c069444585d2 0x7dc12744778942 0x11dc4cd8af100ee 0xba400b8071020a) (w 0x7dc126424f888a 0x29242b08508888b 0xbc32287d708de 0x1aec44189a311e2))) (q (q (w 0x1cb403b88470aae 0x5c11180390bf2 0x111405e83cb080a 0xba412784ed0b5e) (w 0xca426943cb820a 0x191c5248a6d0a1a 0xbc25381dd0c8a 0x1aec12e88a91346)) (q (w 0x1cdc03b88510aae 0x13b42d784450796 0x1c4174824f080a 0x88c01c80bd002e) (w 0xfc45644017820a 0x6045534039809e 0xda44ae41058306 0x208c01c80d9056e)))))) (q (q (q (q (q (w 0x206c0a3820b0322 0x154c10c802f105e 0x16e42a4858b0aa2 0xa5414b80170ffe) (w 0xe605e87e30026 0x152410c8a19015d 0xa4414a80170072 0x7dc55040398e92)) (q (w 0x154c578848f148e 0xe417a41dd802e 0x15240ee898903ba 0x152400b4039802e) (w 0xe42a483d483bb 0x17d40d14219802e 0x68e00b80390eba 0x1974111c3610f35))) (q (q (w 0x13c11982430b12 0x19042a88bb5017a 0x2bac4d4802f0b56 0xf1c02780af01b2) (w 0x2b6437b84a1152a 0x10d4236845d08e2 0x68c00b8183017a 0x8640ee803904f2)) (q (w 0x17d441b41a3893e 0xe40ee81a3107a 0x17d456d88368347 0x33ba10cc4ff107a) (w 0x68c13c81910aa2 0x96401c81dd002e 0xf5201cc0bd0072 0x86401c8105126e)))) (q (q (q (w 0xe448881dd002e 0x41612a824c8073 0x330a0d1c90b005d 0x1114630421991d2) (w 0xe400b817f0aa6 0x154c630424d83ba 0x7741268104849f 0x15244d941dd8072)) (q (w 0x5e01c81dd002e 0x2a9c2aa823901a5 0x5c01081f503de 0xfc415f804e8073) (w 0x61417a41dd878e 0xe432b8255020a 0x5c01081ef1312 0x7d40f78a468073))) (q (q (w 0x5e01c80170042 0x360c09583530db5 0x8cc50d85be8073 0x7cc01c810584aa) (w 0x3f4082403983de 0x19ac1e38868820b 0x13044258d3d080e 0x154425f84c50556)) (q (w 0x9c463c87e7039e 0x96402780cf14ca 0x7fa126c017017a 0x1f9c0e786b90106) (w 0x55c099812f04e2 0x96401c824d02a6 0x2f407e813f020a 0x73e00b84fa8073))))) (q (q (q (q (w 0x1fd43f283531a35 0x3122126c0bd039e 0x9e605e87e5194e 0x80405e824d009d) (w 0xe609f81050072 0x127c15482ab08fd 0x30840174105953e 0xba60b08740849b)) (q (w 0x2402194cced1161 0x8721e5c7ab111e 0x7dc6fb421d817a 0x1dc39043d59ba6) (w 0x10165ec880103ee 0x2e8a222c1d9164a 0x15f40aa80af1396 0x96422289130af6))) (q (q (w 0x2dd2222c071017a 0x30c45e98b7b0146 0x11be05780bd1b36 0x7e425a844501a5) (w 0x11bc6cd8a4b1862 0x101605e8989080a 0x55c222c01719fd 0x1c4138820108df)) (q (w 0x12d62238cf288ef 0x11de13c8d9b08ed 0x44409284b51ae9 0x5c17b88a50302) (w 0x22545b083d502aa 0x1c423b882b1096 0x82c0ed828487ab 0xf520edc01709c6)))) (q (q (q (w 0x34ba142c25b080a 0x21421eac0f900ee 0x5fc142424b8496 0x195452c81be880b) (w 0x11de0d780c10312 0x1c8c39a84050e42 0x1dc03c807b0e5e 0x9e40fb81c700e2)) (q (w 0x2002202c01702fe 0x212440c807108ee 0x1c9c0398075109e 0x71c2028285002e) (w 0x71e0bf827903ee 0xf540ab80cf0cb1 0x9e40e380710aa2 0x5c05e81f702fe))) (q (q (w 0x44406781da838f 0x9e6038815502ae 0xf8c28c8a3b083d 0xdf40174285802e) (w 0x10162d3802e86fb 0xba23bc5ab005d 0x160401744b58b06 0x13462c2802e8987)) (q (w 0xba276c589005d 0x15a41c244af895e 0x13ee47e802e870b 0x892259c5690965) (w 0x15a41c442258ad2 0xeb600b83ac8713 0x170a288c5a3005d 0x5c2e24513802e)))))))) (q (q (q (q (q (q (q (w 0x14fe00b85c08a2b 0xe2a1bdc37b005d 0xe0c017438b8ad2 0xe061c0802e8707) (w 0x17722a0c57d005d 0x5c2b24561802e 0x159e00b85d88acb 0xba2b7c0170bb5)) (q (w 0x29ac017421f843e 0x9462b482508af7 0x107a2bec5690d89 0x1b0c017441f802e) (w 0x160e304802e8b03 0x12622c2cb03005d 0x2d5c0174499802e 0x162e2b48b488b13))) (q (q (w 0x45a2cacb59005d 0x5c28c4117802e 0x166600b8db88a33 0x15fa27cc01709f1) (w 0x5c2e5457f802e 0x169e00b85d68b47 0xba2d5c0170f61 0x5c2f645af8c06)) (q (w 0x1706594802e8b63 0x2d8a2e1c8c5005d 0x4e401745c58ad2 0x171e2b48b648273) (w 0xba2dbc0170b6d 0x2ecc01742c38586 0x175e5d8802e8b97 0xba203c407005d)))) (q (q (q (w 0x15a45f845d996de 0x177600b866e8bb7 0xba2efc0170d25 0x5c35145e19646) (w 0x17be4d1802e8bdb 0xba2f8c5691871 0x345401745f5996e 0x180e689802e8bf3)) (q (w 0xba304c5691a01 0x356c017460f9886 0x18be00b8a8e8c2b 0xba31ec0170dd5) (w 0x18c01746419746 0x191600b8d8080c7 0x191e00b86fb005d 0xba173c2e7005d))) (q (q (w 0x15a45be464b9a8a 0x140e00b85028cb3 0xba32ec0170e21 0x27cc01746679b22) (w 0x149e00b85268cd7 0x2ef2060c0170181 0x5c3cc466f802e 0x1a5600b879c8d27)) (q (w 0x12122a1c0170a85 0x5c2464485802e 0x1a7600b879e891b 0x1f2a351c0170f51) (w 0x15a413746a7802e 0x1aae2b4880284df 0xe7218dc0170635 0x15a45f9439d8ad2))))) (q (q (q (q (w 0x109e213802e8d87 0x2f0a362c01711c1 0x5c47546cd8ad2 0x1b7e70f802e8db7) (w 0x23d2375c01714dd 0x1b7401746f1802e 0x1bde2b48a628dbb 0xba37dc5691421)) (q (w 0x28c01747059396 0x192600b86488147 0xba10ac215005d 0x5c28747119292) (w 0x1c8e627802e8a1f 0x2bba042c085005d 0xba397c02f002e 0x704017473993ba))) (q (q (w 0x194600b86508383 0xba1c3c569070d 0x15a45bd47419b86 0x1d3600b8ae08e87) (w 0x138a3adcb89005d 0x15a40e844e3802e 0x1d8600b886883a3 0x75a10dc0170435)) (q (w 0xc4401741d7802e 0x1e062b48ad68623 0x24ca3cac01716bd 0x15a45ad4799802e) (w 0x1e7e5a6802e8f3b 0x259a3d4c569169d 0x2ffc01747ad8ad2 0x5c5a5802e8f63)))) (q (q (q (w 0x1eee00b8a068f6f 0xba3e3c01712f5 0x5c5d247cb931e 0x1f6658d802e8fa7) (w 0x351a218c5690861 0x339401747f78ad2 0x84e109802e9007 0xba409cd5d005d)) (q (w 0x359c017460b8c16 0x6fe00b81be9073 0xba41dc0171689 0x31fc01740f181e2) (w 0x216e00b8d7090a7 0xba350c6a1005d 0x2da4017486799ee 0x21e600b8d1690d3))) (q (q (w 0x30ca18fc31f005d 0x5c0264889802e 0x98e131802e809b 0x19c2282c0170a09) (w 0x5c01d46718ad2 0xdde1bb802e8077 0xba2f5c5eb005d 0x5c30043ed87da)) (q (w 0x226e5a3802e8c03 0x10fa12fc25f005d 0xf7c017443f802e 0x2276708802e87bf) (w 0xfea00bc0170575 0xcac01742bb8ad2 0xcae5e38886805f 0xe221fdc92509f1)))))) (q (q (q (q (q (w 0x2e64229456994ce 0x5546b5808b0126 0x168a229c54f123a 0x1d0a452c4471536) (w 0x22ae35c80bd1b36 0x24ac45581f518a9 0x266426f8111114a 0x156c4e185550d6e)) (q (w 0x114c097891d0266 0x176430a817c9157 0x153c5878175005e 0x114c09781331156) (w 0x2faa455c91d0aaa 0x4bc09988ab09b6 0xc4a229c91d08a6 0x30a44b248ab86fa))) (q (q (w 0xa0428182689167 0x1a9a134c11b088e 0x82c24c45038502 0x22fe0eb87e49173) (w 0x23062d384a71ad9 0x231643683d110f5 0x233640081d71009 0x203245fc8bf0fe5)) (q (w 0x169a470c80f0bbe 0x8bc3e348eb9482 0x166430882070226 0x23d61e28cda8227) (w 0x203c4068d9f0fbd 0x242e21a841e91fb 0x6fa486cb831a31 0x2e0c4b249338416)))) (q (q (q (w 0x21aa49ec9df1ade 0x21ae6b78caf191a 0x13444a2c58d0a31 0x1bb45c1871e9293) (w 0xffe3f583ff06a2 0x1d9c4a8c15d083d 0x1fac3a283ff024e 0xf1c21a83ef07ee)) (q (w 0xfe44a8874487ef 0x1fac14086f30ff2 0x1b3c3fd87670fbe 0x1fbc4b78127026e) (w 0xffe1e384350fc6 0x122c4acc5490fe5 0x168c1a78ad50fea 0x10d43f281110fd6))) (q (q (w 0x1fea1ffc3ff0fd2 0x25763fc895b8842 0xffc1e383f108da 0xe7c3f787e3055a) (w 0xefc1fb85db077e 0x1fd21fbc5db0fca 0xd3c1ffc15f1926 0x10d43f58967883e)) (q (w 0x1fec4848767078e 0x4dc3b387df0632 0x13c32887e9024e 0x10d43f2811107ee) (w 0xf1c4b343f78ff2 0xb4c1fe8d9492cf 0x259c3f5845d08da 0x1d9c3f283f70162))))) (q (q (q (q (w 0xfde21a87ef0fc6 0x5343108557076d 0x2bcc2b586d0876f 0x15343f487f50a1e) (w 0x1fbc15782e512de 0x1fe41e384350fc6 0x15ae3f884f914da 0x4c43f4865111e9)) (q (w 0x11f4310809112ca 0xedc2ed8111086a 0x24e4165832088fb 0x11f4172856b055a) (w 0x1fbc3f1811107ee 0x1f7c18c87fb073e 0xb2e21a87f90ece 0x1d12172c11b0ca1))) (q (q (w 0x1fac20f815d1232 0xb2c18c87fb05a6 0x10d43f187ef0ff2 0x1f7c3b383a7078e) (w 0x1d144a887ea8597 0xb2c1cfc3f907e2 0xb2e3b383c7086a 0xe7a1fbc9bb0ff5)) (q (w 0xe7e3b383c7086a 0xb4c3f583c71215 0x1c7a23ec7e30fde 0x5740af8745157a) (w 0x173416987eb08fa 0x26ea23ec7e30fde 0x11f44ad456b82ba 0x1d9c1e3839f0ff2)))) (q (q (q (w 0x89457c85e6873f 0x2dc45bb837f16f2 0x107a1bfc7ef0fc6 0xf1c1bf87e9087a) (w 0x1fac0ae8453073e 0x1d9c1fc874507e2 0x1d143f5815d07ee 0x1d9c1e383f907e2)) (q (w 0x11f62ab87e487ef 0x152c3fa4621869e 0x2d4c48cc62111eb 0xe7c24f4939873e) (w 0x23bc36883fe92a3 0x1fe43b383c71a1a 0x179411c857c87ff 0x25443f583ff0ff6))) (q (q (w 0xe7c1fb89390fe2 0x127c165c2cb073f 0xffe1508e1287ef 0x164c21287b509e9) (w 0x2ac28381b30356 0x1e2c3f88c451182 0x290427c86e314da 0x1a0414c868f0b4e)) (q (w 0x13fc3f087ed1306 0x10962a58a888157 0xb5c1d389190155 0x15242a98a8889eb) (w 0x13d627a87f30afb 0x13d415683a10bc9 0x112c2f3852107fe 0x1fec21a843d089e))))))) (q (q (w 0x1fbc3fc856b083e 0xe7c3ef83c70fc6 0xfdc3f5815d01fa 0xd8458343a18ece) (w 0x155c2158b79188a 0x1f9414c83010dce 0x1fa43fa834f06b2 0x10d421e844b0cae)) (q (w 0x15ac20f86e30ff6 0xf1c3f087ed09f2 0x1d9c1fb87eb02ba 0xe845b883170b76) (w 0xc621d0c7ef0fc6 0x7dc5c5442b88a2 0xeb40af871f089f 0x9eb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(11,4464580488032479010854),(13,103375480398456633684475911),(16,1425454),(19,896299898462388364),(23,1139542662825025650),(25,118211594215559),(27,84628054184646193696653329),(28,623994323651007253051443748889),(29,1010189298781438891347935494169),(30,103367622153040725921095702),(34,67707778701016043375304728),(36,117570471080877648846643206),(38,19109822912281631034617071769791774734),(39,14362787926),(41,129660024460957366941220875),(47,117270416639030957860732957),(49,986406527370879090),(54,8117486221324723585168),(55,11745337483),(64,932331444260397192),(66,118761685409906),(77,14362001441),(80,16980074671),(81,995415378846400626),(82,12618117929805699014681),(84,282280555386464868729455443995),(85,21011115569160571168822657269397318451039417360438),(86,9335079445721964363929),(87,16980295867),(94,183),(95,126034796605192810220724249),(96,3154460710),(99,99516339609744),(101,37783396492986988307603485),(102,995394484165582994),(105,139104597442794),(113,118211795427475),(115,309521584070553912365539541018),(120,8634044614227690414194),(121,109414686451030577359183970),(123,940906974040069923420387377230),(124,8486322008206566809616),(128,123709487775768),(130,9298172442926432616593),(133,129205167079563),(135,68010047157495888950247560),(137,4243233067197262110767),(139,413),(140,4612231017211802509372),(148,12987070831177367224352),(149,98967590404112),(150,990912328102273181),(156,986399381619105906),(161,8154168030943002083464),(162,99516339667084),(163,139103322202307),(167,84672664182919),(178,80273610948643),(183,100067236438150),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(187,1000367381956234640780901908562),(188,14905419600110310195234),(189,873793445264703622),(190,873797843311214726),(194,13087703212),(203,91284746525816695866867752),(204,118207567044691),(205,981902380739747986),(206,12550791307),(207,9150593984536695742522),(209,1139547609016713330),(216,16175112270),(222,896306371617738378730550288463),(223,481917599077490714),(224,7158178958401281769586),(225,1053937981860438154),(226,1053944579064422538),(227,113261307879439),(228,1414190210337841178),(231,47832447205401),(232,9335169496821173428339),(235,486447589735653418),(237,34758794277445106273533967),(238,846826250805483333048840445974),(243,4464634536726975152160),(246,8486484144393913065499),(253,1085492866602918033),(264,11289920813158069854226),(265,9335174022960654942322),(266,990912328974811250),(267,118210050629785),(268,128452205720740277076287535),(269,58830449360938),(270,113648177664781274600841270),(271,102816350888050),(272,837769598330101906),(273,1932160244524965910),(274,819754100241612915),(275,15101255833),(277,9150287690829002579996),(278,97863179329587),(280,12550545547),(291,11142315349115366924305),(292,131953945952368),(293,8855364976076176875535),(294,8486470661086043594866),(295,131957167751312),(296,15436898419),(302,8855473083357954695207),(303,69823841890960828628648050),(304,37783101309053563839307835),(305,5050891988524120545103512388255858),(306,14020088512500382474269),(307,1540279456911474758),(308,940939013525403961419945697309),(311,9298240003512141242456),(316,517946396431998991),(322,1139477232688037913),(332,14794739153262386675778),(345,11437958702483485679666),(346,13208337187768711700553),(349,76473450475213952392740979),(351,12618090910408166268950),(352,188030850195478),(353,8080646800015688802418),(354,1499214),(357,66801158389010237760626742),(358,118761685901447),(360,963883583378350214),(361,76472970819354333613318338),(362,2089335797133173826439968242941962),(365,8855446074956612452486),(370,4243165518152532975645),(371,1049459124130234482),(372,45944568216195854193926161),(373,139103322177693),(375,118207634554904),(378,1139547610225057986),(382,12175256455500821782538),(383,2150183032896596138257680794451978),(387,1053963273782313099),(392,132503701987442),(393,8634062630277010899082),(394,1053962173263995018),(396,4612231017210392829981),(397,2329664114094884505091516547099688827202001722914122252317),(399,1058472916428152946),(400,1117015867454570701),(404,9150666053128802877545),(405,8855446074956477890639),(409,968360241749172248),(412,1504245711217672206),(427,927825095786635288),(435,5030631862445970836595770831593519),(439,916113412467674390415538610231),(440,1139547611030438002),(441,282280555275775397087943393298),(442,12470512453668838203410),(443,9187451444438664429682),(444,1693419988130209817),(445,120410819158130),(446,120410953375858),(447,344407132008030926664212379863027144351798),(448,118211661160562),(449,120410684416114),(450,1117027411990839411),(451,579422134970316159343226077299),(452,981901281160478835),(453,981902380672106611),(458,13893197963),(461,12618586319561517883414),(462,9150688560678224183411),(463,65592158656318524181340214),(464,65592158633786229641363481),(466,1044962122310926407),(468,14698127495),(469,13892968595),(470,1585320401323098144),(471,1540279456911474710),(472,1540279456911376406),(473,1540278906820018198),(475,995414828553298071),(480,109412398870107956041179215),(485,4665206776114060220146751226658822),(490,69520835506133846053937167),(494,1558296054712582170),(495,559615094378535485497832259698),(496,7896026205001734037643),(498,8855364977177434046481),(500,1017933926738837618),(502,968391028141899890),(506,1080987069697179706),(507,68010084208624866935332918),(509,311),(510,8412728726838417309849),(511,1117015867454496920),(512,8486470663288825004182),(514,136905640812658),(515,9187577556224219463794),(516,1117024660661403792),(518,1117015867454570648),(519,1117016417008943256),(520,100067639132214),(521,1558296054712647706),(525,1558366973212639306),(526,1558295504352788506),(527,53332488683552),(528,68727597850712),(530,1040444775834853430),(531,39050737894959411722875859976398061682),(533,4612231017210728374301),(534,8117553796209653702795),(536,8080637785666051260531),(543,4612167953621134778447),(544,122407429003680743806222365),(546,10133889074),(550,122408351372412926619615298),(551,10268844086),(553,14429937839),(555,2515266406971510306941989988876316),(565,8412728729037172129949),(567,9529909298),(571,139104664068210),(572,8855256894083166822423),(573,1135030266232520860),(574,127005807460406),(577,12765583798204147130397),(578,7140032177226189398194071995605024),(579,827016490425324027076103684110),(580,465523393786755840861655188370248951742470),(581,12765628834750780792858),(582,34760565381070958293868591),(584,14429659163),(588,3691397142),(596,886401642377635721902182555727),(597,194621209362531),(598,194621209395299),(599,129208120270962),(600,111829881547431942942285874),(601,15705333875),(602,134155586650226),(609,134155586912370),(613,8634040080387332194393),(616,134154512908402),(618,7896134300738774040720),(619,896344759624742151614636867626),(620,9298240005718076661856),(621,7158178969948368552070),(622,123157383094368),(623,102814740168732),(625,517946396431958042),(630,1099002567986659442),(633,9298140883638609731611),(634,871564799426840765458851217437),(635,103367400792108542938767439),(636,420),(637,7158178972145177116786),(638,136355549880520),(640,8486466127797655748697),(641,4612203964823819755546),(642,32342566095827116572925966),(647,50583642456090),(648,139104933027954),(649,206716307144792),(650,206716307046488),(652,8121122904),(654,8670992152169519997106),(659,517972787932512298),(661,7932780074412939157537),(662,8634004047191259602959),(663,13429788193594314162220),(664,940910601039015841510602686524),(666,11585118278274758623261),(669,12550643862),(671,206716307144808),(672,134704335839346),(673,32989308600346),(674,1080994218401956012),(675,1135039063399170220),(688,1711436585126035516),(690,202317723697256),(691,1711436585663037500),(692,1013429777086955635),(693,563003285641076761),(695,1711436585662906428),(700,118209782194321),(701,986406529451376754),(702,129204830871606),(703,416),(704,1017928977057505394),(705,1017933926604423282),(706,9298276030116244635762),(707,1080990368231719014),(708,623996741871657937073956601970),(709,8043753311868605218931),(712,109411771653779054783848495),(714,1139534964968824946),(716,432),(718,13724918087124272185396),(719,13724936101522781667380),(720,13724936103172250435636),(721,428),(722,8486511163792654278743),(723,424),(724,1135043460707270770),(725,481935743771099215),(726,284754017687187866719820660761),(727,124259646742642),(728,940939013525403965817992208413),(729,138555110105300),(730,1135043461982617780),(731,4243215057748501389391),(732,102266796662930),(734,2535600817311215543840439949131810),(735,76171477234211975232454808),(736,1121520566459342962),(737,986407080079966322),(738,8117553798412569755763),(739,8670983144970533838963),(740,132503365599286),(741,68312389450507019835555954),(743,12765561280206010277917),(744,927841585306451985),(745,1247046469598402444111371694857565554346160134192789567782743683227720),(747,1017933926738862194),(748,1121520564580032626),(749,121510196109427),(750,414381198463688733),(751,517972787932479526),(752,102814673166450),(757,986407080079573106),(758,63779392733266),(759,1139547610090455154),(760,9297807598024261525520),(761,124258908258418),(762,9298276030114096889970),(763,136905372778598),(764,986407080079450226),(765,12987070831177165439005),(766,990912329109119178),(767,14315123789751604543522),(768,30225580726326076767387662),(769,1099002568590942322),(770,15089733908562725388294),(771,15089887040847405711394),(772,9298276004824792080499),(773,139102986346610),(774,1204366),(775,139104932954226),(776,3547451),(777,1859759),(778,138555109695602),(779,199027308986435),(780,14647165183078376472610),(781,3350797),(784,1040431577064808502),(786,3318037),(787,3186967),(789,896334482500653617183430819882),(790,3514649),(791,1693419988130127897),(794,990872191632457824),(795,3187043),(796,3186983),(797,14698274955),(798,68727262249052),(799,827016490278240978391219650574),(800,8338874179505261527154),(801,1053969317941829770),(802,32989308665882),(803,53801811172330366824841242),(804,463901001343385614),(805,8412701704137785655410),(806,3547439),(807,3186995),(808,517964540790104090),(809,3285347),(810,2028404386284037923462673126735878),(811,16980582641),(812,1062978718233084019),(813,37783396502000237560561704),(814,481918149437308975),(815,3547447),(816,118211594494102),(817,120410617782426),(818,981886983818297482),(819,139104932823154),(820,4612095886679368613917),(821,8338910223695174844530),(822,80273610948709),(823,206716307021912),(824,1666451723256750181),(825,9298276025712023183453),(826,14942313105852063088706),(827,1035908187906162790),(828,104580384913433786791354394),(829,15052993570294320398402),(830,297140974714950986839901093940),(831,1080944184179867760),(832,3187019),(833,12765583798203610259485),(836,3481935),(837,3514703),(838,1080992567254974570),(840,702641815480746012),(841,56628540203022),(842,53332421484570),(843,113809252540462),(844,15302353053),(845,3514711),(846,871584748658467005220858331168),(848,139102516387954),(849,871584749913088801011032358944),(850,106390084357094681826557981),(851,517946946456313882),(852,15101255881),(853,9298276037806315667544),(854,1080966725309087856),(855,1116972981198831736),(857,47153715432770366409023521),(858,3514721),(859,1053922586415644778),(860,125903880405126),(861,15705358563),(864,103369872980071943854538774),(865,1139547060938580083),(866,7140032177226632345236223594078240),(867,12618009843415447429145),(868,9150593984536293769305),(870,7505115550093174195750185911320626),(871,8412728729038447247554),(873,9150666047630171045977),(875,563003285842886688),(877,8121024600),(878,1139528917520367730),(879,5132063717807089358354240066732146),(880,1080987068086222902),(881,3449203),(882,927841586380546102),(885,14020088505352482938909),(886,819741454247182390),(888,72543149938081230081458264),(889,563016481593065532),(890,1843289),(891,981902925864427635),(892,118211593576471),(893,8043748803866770071667),(894,123709555318987),(895,1013422079767593006),(897,1080963971429089297),(898,124255217016946),(899,28455182449),(900,563012083009732650),(901,13872496542763753201752),(902,12765709902292852490266),(903,1843293),(904,571997215002210520882378014834),(905,1013428126947156118),(906,563003285909995552),(909,125356406628524),(910,8412683683694915371161),(913,107214867447922),(916,12765561280205473407005),(919,563012631691485213),(924,9187537010630480781426),(928,8412697199990147481714),(929,842273197957398643),(934,91282533493061179851268110),(941,1139547610090717298),(944,463919145969901590),(945,12765664862997775466522),(946,8264925057129149480993),(960,8117553798412234236019),(963,1008919578443644982),(964,1657391190910009385),(966,9335151502766045298844),(968,837749804301860922),(970,12987052816778924843040),(972,66194370657973198062354454),(973,1932092624492707862),(974,72544293987523164351414387),(975,56524034345510701504708722),(976,981864992377716826),(978,123157382692910),(979,15101173917),(980,9335038907277064642675),(982,981904029939548275),(984,69823878820479972760797298),(987,76170591758953643703681120),(988,963870386151424146),(989,76169927396920719559032864),(990,138550546104444),(992,1080963972637048849),(994,1080987068085690422),(995,63779392602162),(996,1558330689396105290),(997,15369388146),(999,819733753772818478),(1000,66196621656182437750923407),(1001,14020088509751536082989),(1002,66528037625944),(1003,8634112177563386011744),(1004,1121520566325100658),(1005,1035907086716551247),(1006,1053921485226065999),(1011,16711975083),(1019,7505085835300621971024521898885170),(1025,1139547605325471858),(1033,8154429267762761384050),(1052,125356876185714),(1053,14020088509751939129436),(1065,1017931725836279922),(1069,3800385095994014294027),(1070,170161290407227209607417847414915835682850),(1075,102816485163122),(1076,102816485294194),(1077,819741454113054774),(1079,108203325476538537428508710),(1084,481918149437284378),(1092,70730425516595134570651674),(1101,76171477238713925323776114),(1102,986406525491798130),(1106,4612167953620597448730),(1109,70730241089747271422132338),(1113,968354193495605302),(1116,63225878470678),(1119,70729761325728686972256298),(1120,517973337956999210),(1122,9150593986729276547159),(1123,1117024662808625249),(1124,1117024664017289336),(1125,14698029195),(1126,65894058065284569856688170),(1127,9150621011627119288416),(1128,9150621011629736509529),(1129,9150666047626010296409),(1130,3449209),(1131,563013732679901276),(1132,8412692696941886718105),(1133,18943527406226800704871739053606010920),(1134,6937153602761000305435512970862614),(1135,1396200550571589670),(1136,70730646787462470421659686),(1137,950361788171845811),(1138,1080990364070625377),(1139,9150292205975515480184),(1140,3481959),(1141,363),(1142,9150548933144977547322),(1144,1360143716006092842),(1145,8855419025868775497821),(1146,127005807738934),(1147,13892788359),(1148,84672664125494),(1149,1360145915297783822),(1150,7261682063565781206096727329161263),(1151,2170465435547780508135207559380998),(1152,2028466290842674116885172300431366),(1153,34714767716475112885402438281566097306805923577890),(1154,5608458770086332391440),(1155,465522895143708307142464802077541291606022),(1156,16980386011),(1157,121502545149984),(1158,8265109705263225643104),(1159,15101141145),(1160,16711950489),(1161,14429659278),(1162,14429667481),(1163,503638508511097500995821946896978467684418),(1164,127005807616054),(1165,13892968602),(1166,14429839495),(1167,1013428123927216264),(1168,819733752497750062),(1169,15369183352),(1170,3449143),(1171,3416379),(1172,1080987069697130592),(1173,1134987379708313724),(1174,1008886590141939808),(1175,837755852756664378),(1176,145657470238023674397888280710453490106374),(1177,4243233054552609906714),(1178,13097638680886774136866),(1179,1139536065151385753),(1181,16980345005),(1182,968373985980063798),(1183,1117024658647875663),(1184,14429569159),(1185,3481903),(1186,16442663000),(1187,8264798949191550115857),(1188,945853786403782744),(1189,113812742193227),(1190,125907906732129),(1191,563016481593196636),(1193,64080595611984007657504902),(1194,1117016417008984216),(1195,563003285842837578),(1196,132503365828662),(1198,9298276005920478265398),(1199,16980418780),(1200,3449175),(1201,1080987069697146934),(1202,819735405792378934),(1205,103367400792108542871592982),(1207,9335079443522806939842),(1208,9150593984536427307062),(1209,3416445),(1210,113811198787734),(1211,13892796555),(1212,13893066891),(1215,6899902018972895789110),(1216,117659825176662),(1217,14315123807345938333762),(1218,102815881175164),(1219,8633913996085943459883),(1220,2072805),(1221,10336018579),(1222,12550611091),(1224,120409073827982),(1225,1080992560543703119),(1226,78624410157102),(1228,102814740168794),(1230,14430003350),(1234,14698070163),(1235,3416411),(1237,8855446079355061403737),(1238,1896072624640409638),(1240,16712081603),(1243,113813010628679),(1245,563003285641101341),(1246,8486484121853924925523),(1247,13208413754460270542886),(1248,1396179110363324454),(1249,927821796849270862),(1250,72543814282106352517783641),(1254,1040449725315375251),(1255,1135030266030686301),(1256,94905289007684416478355482),(1257,136351657074840),(1258,1080992567254663265),(1259,13892796561),(1260,8486484158686758821927),(1261,108202661326189092844003375),(1263,14429692051),(1264,1121520016703504534),(1265,9150404798711757217846),(1266,5111746643766496111482519551737903),(1267,15369625702),(1268,1008926723457204320),(1269,8634067138824709456076),(1271,15101288653),(1272,1974318),(1275,3416435),(1276,11142315338119445266446),(1277,14351864145614343323654),(1278,14698127502),(1279,13651153631026661179442),(1280,29922832695026112912244742),(1282,8486340029207381065789),(1285,91282164170820652770910246),(1287,118207567044679),(1289,166035852746790),(1290,10335928343),(1291,13208332681418425950255),(1293,14698373298),(1294,13892763783),(1295,120410684416142),(1296,1080987062314328081),(1297,128657558978707),(1298,131955220938849),(1301,1121521666641903773),(1302,13651108582383788974135),(1303,76472970792326687528386754),(1304,15100256345),(1305,16617195862012337906097615151594356742),(1308,16980344949),(1310,1396198905330753591),(1311,12618090910408166268998),(1312,3481963),(1313,139102919409821),(1316,3416427),(1318,125356406571179),(1320,76473450448206100000424093),(1321,927837190817448070),(1322,14698438810),(1323,1026944424797028505),(1325,13356005721448725102666),(1326,14020088508102268911676),(1327,221199),(1328,9187505493132019597506),(1330,963870386017198219),(1332,2515308503280075497729613917339700),(1334,3449191),(1336,8855274888140710928435),(1337,8412710711340798935190),(1338,1040449725517127830),(1339,120410952851598),(1340,113813010702471),(1341,8412728726839155589314),(1342,968389382498336903),(1344,623989789920668042692085776523),(1345,15369650290),(1346,14698537099),(1347,1396163716931960857),(1352,7933050325029493072014),(1353,102815746965555),(1354,1026944424528675010),(1355,15436898511),(1356,1035935120370294823),(1358,12618009843414642122777),(1361,10335953035),(1362,16711950551),(1364,13892722715),(1365,131953543463056),(1366,7379382256351304581254),(1368,13892763793),(1369,123709488259223),(1374,102814606041212),(1375,118203473354823),(1380,14497112150),(1381,2535600816102142132265419658395682),(1382,136904567431383),(1383,113809789468811),(1384,1950088878576943126),(1385,14497276099),(1386,3514715),(1390,1843413),(1391,107212048482320),(1393,16617114724944771795730637837180223498),(1394,113261778444366),(1395,118761685926023),(1396,12765664863547799822362),(1398,136904298954967),(1402,1932092074401251350),(1403,2028466291749516073565333873770506),(1405,1058469622188753101),(1406,1058466323049701515),(1407,981886983818403975),(1410,120410617757883),(1412,13624361099),(1414,1228939),(1416,1040450275608510671),(1417,139102986543307),(1418,12175256455500821782571),(1419,6369256027706776000641441565368346),(1420,1228827),(1422,1121520016971981005),(1424,8486511180284925698087),(1427,8264830478787793731680),(1429,2535581007851665260734022372622370),(1431,221207),(1432,1013429227600052344),(1433,3039579),(1434,102814673133707),(1435,118211594018951),(1437,139104395952333),(1438,118761685926041),(1439,9335079443521531822237),(1440,10066550799),(1441,120409073991837),(1448,981904030141407378),(1450,12550643854),(1454,120960977617053),(1456,14698430651),(1459,113809789468807),(1461,842273196279382070),(1462,16617195862012035563948715911860674566),(1464,9187505488733838868674),(1465,9187505488733100589209),(1468,139103993290957),(1471,1053962719596781674),(1472,9187505493132153921730),(1473,14429593735),(1474,896306371543924372040243961903),(1475,1053945129088696492),(1477,11543978038),(1478,54407454853935372958834831),(1480,13020651674),(1481,238047421874190),(1482,14698602643),(1483,11585118260682304167978),(1484,14429937811),(1485,14429667463),(1487,8265109701964690702432),(1488,873796744135131270),(1491,8412728726837745918105),(1492,9298140877039728304144),(1493,8486470663288824971398),(1494,1008885488952279119),(1498,15906685155),(1499,981902926401323098),(1501,139104395944141),(1504,10537255051),(1506,1080977172750008378),(1508,136904633884774),(1509,1080990361252012111),(1510,1080990369439334479),(1511,1080990369440186470),(1512,123708951314577),(1514,126455918223462),(1515,8412589094907325833362),(1516,102266662387770),(1517,120409074057386),(1518,11745280135),(1519,11745304711),(1520,14698094739),(1521,8855364977177434046561),(1522,131956764057679),(1523,125355869544583),(1524,6641535016349532831889),(1526,8707682909056487833629),(1527,96217603448967),(1531,873797845257437327),(1532,14698127510),(1533,995415378779332754),(1534,1117024662808625169),(1538,1135026963334570077),(1539,1008891537675518010),(1540,7600743172038122463310),(1541,8264843959346414444571),(1542,120960977617083),(1543,112160656171146),(1544,6862891440531216744481),(1545,1080983771161567322),(1546,9150287705671201398812),(1547,7526974223339490459784),(1548,8265123232005697019962),(1549,282281160255261575416230772770),(1550,1139536065151557826),(1551,1026944424528593053),(1553,96217066496016),(1554,1080977169931051024),(1555,1080992560543703057),(1557,136904499888263),(1558,963870386017124486),(1560,139100771745964),(1563,981897974974726161),(1566,1532043),(1567,1974499),(1568,102816485294234),(1570,8634112154473641828406),(1571,8486321976872633163830),(1573,1008889889079304216),(1574,2028466291749516073564784185065478),(1576,1139544862251368620),(1579,927825092631789585),(1580,14430101639),(1581,873796744336457862),(1583,1080992563093913679),(1584,131956429406352),(1585,65289816381322892860866696),(1586,1080987063388069905),(1588,1053955569616691217),(1589,1135030815786868892),(1590,125903745982543),(1592,1657391190910009447),(1593,12766160267753147719706),(1594,1896078671618916402),(1597,990912328639144093),(1598,136355549880545),(1601,9150422813659485626426),(1602,9150548930945954291766),(1603,15369699448),(1604,623994323983093688972834766890),(1605,1117015867252736089),(1606,84122774093878),(1607,856730678146176996341057290266),(1608,7896134288640320413774),(1609,132503365402640),(1611,8634085150470546735193),(1613,1080947479962837016),(1614,1026944423790395545),(1615,136904902541418),(1616,113262784815201),(1617,9298167934925336166493),(1618,132503366434870),(1619,100067638911030),(1620,15101288605),(1621,8412728729036769173657),(1622,68917073748282960992985282),(1623,10268844167),(1624,1135043461982658740),(1625,1080994218401956011),(1629,9298140911124588765262),(1630,1135020365459718241),(1631,927827294809759772),(1632,1121521666641985730),(1633,108202698242195238399959087),(1635,1035907085978312783),(1636,118761685377159),(1637,9298194954321929101383),(1638,12282208403),(1639,6862873421734660751393),(1640,1035941171577012241),(1641,12618036865563303231567),(1642,8855473096552094556231),(1643,1117005966950203505),(1644,13208332681419566997542),(1645,1753174),(1646,7600716163088030679153),(1647,846820506821127387566534443087),(1648,1135030265225281660),(1649,11745280145),(1651,1008902533463023712),(1652,8264798946442771046479),(1653,1135039055814991951),(1656,136351522848888),(1660,13355924648408021327914),(1661,8080376546100734115868),(1662,68917073748281861346967709),(1666,1135020365459718257),(1667,15235186860),(1669,1139534415615557660),(1671,9335065932722649645114),(1677,100067638165520),(1678,16644472984),(1679,103367622207080622914215958),(1680,1396179110363324438),(1681,9335079445721964536002),(1682,98967590469656),(1683,128654941454442),(1684,8855491110951476633678),(1685,14757935755252007075892),(1686,113261778665550),(1687,8486430115490425069607),(1688,1950117466483318798),(1690,67707889381477186628796509),(1691,123157383315552),(1692,47153494062834282639663137),(1693,702645114417979425),(1694,126455918198886),(1695,968380584526274698),(1696,9150620988537844391975),(1700,59487983428382150590640564383324520527),(1701,16980345013),(1703,11437373171306787553299),(1704,1121521666642108610),(1705,16711983320),(1706,8634112112688173015079),(1707,91282533493058972573622286),(1708,109412398870107956040917039),(1711,247607957310063223079140941863),(1712,13020651677),(1713,113812004118673),(1714,10537345171),(1717,11745312913),(1719,10537279627),(1721,1026944423119003801),(1722,98967590502428),(1723,563013732344275036),(1724,14020538874662478503996),(1725,1080977172749623354),(1726,8634112156672665083962),(1727,11142315362309506523183),(1729,131953476337776),(1730,111829881506892948957519927),(1731,1932087675817869326),(1732,16980385949),(1733,13577366654731688960103),(1735,7600716159789227188321),(1739,122407096840672632358789126),(1740,113813011087375),(1741,15302295723),(1744,1396146124410445865),(1748,8633733831765856927850),(1750,11437661425872195174447),(1751,108211921663782136048042022),(1753,886401642303803698614343491631),(1755,170434436194342),(1757,1396146124209086479),(1760,1139544862251368629),(1764,8633783371911648034922),(1766,8855491099955487432747),(1769,119858848432218),(1776,6641602571443454615585),(1777,76171476923427309207920729),(1778,9298086840441269624910),(1780,9298239962829606887517),(1781,9298239962828600221775),(1782,125903745851471),(1784,12080783472),(1785,1080977172347584609),(1787,8043708236831480209423),(1788,91281943089141334170525734),(1789,7600761203479598972961),(1791,8855139800492855271457),(1792,8855139800491848491041),(1798,1080990368231374945),(1803,1040450275608486038),(1808,74961665925842512922214550),(1812,1134986279256989793),(1813,131957301559440),(1814,125903745982561),(1816,98965778079823),(1818,8855401009271242760281),(1820,13892821131),(1825,6641535016349532831883),(1831,8043618171440365453455),(1833,14698340499),(1836,65893098771551687354810400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fcc31083590155 0x1fd42f385210a6e 0x10f422587e91776 0x10ac3fd82cb09ea) (w 0xc5c3fc81170d62 0xe843a288d907f2 0xe7c3ef83f70fd6 0xf1c3f187ef074e)) (q (w 0x15142f340ab8ece 0x1c7c3c0855303ee 0x157c1a7835f0fca 0x1d9c21e87e9086a) (w 0x156401042cb8156 0x141c4c38c45073f 0x14843f982f10a16 0xe842fe85c48743))) (q (q (w 0x2ac05785a71482 0xb2c3fa85490bce 0x1d9c21e87e9086a 0x2f8446589648597) (w 0x57c3a2871f195e 0x107c1fbc15d0743 0x10ae1658767078e 0xa9c18284630b89)) (q (w 0xb9405787de8897 0x1d9c165842b0fd2 0xb92165c0ab009e 0x1fa405787df0e1e) (w 0x1fac055804f0ece 0xb2c3f589090596 0x1fbc3f18b808597 0x168c34d82bf0fd2)))) (q (q (q (w 0x10ae055804f078e 0x1fac2b583a11375 0xf1c15f87e90856 0x1fec2d1869b0ece) (w 0xe86055804f0596 0x1c7c55881fd12c5 0xf1c3f589bb02be 0x1942215c7fb0ece)) (q (w 0x27bc3f484471632 0xe84067842b14c2 0x1fec3b387e30fde 0x2ae055804f0596) (w 0x1fec05584210ff1 0x1f7a055c3c70596 0xe863f1828116c2 0x10ae3f187ef174d))) (q (q (w 0xafc27ac96109f1 0x11c4515895c8a8b 0xf1c3f187ef093e 0x28e428c455f8156) (w 0x18843f8456b878e 0x1fe41f185938faa 0x7f465387f504aa 0x8722fec1610e3e)) (q (w 0xbc08b85510dde 0xb4c0fe84110fea 0xbd40fb84a10596 0x11c43b3815b0e3e) (w 0x1fbc3a285fd0fd6 0x2b43f542cb8fc6 0x1fbc227871f02be 0x1f02056c2cb0fc6))))) (q (q (q (q (w 0x1fac1658b8b03f2 0xb4e056876708e2 0x50e0a780830285 0x54404e80671919) (w 0x19c03f88f880cf 0x2cfc02081430dda 0xb4c38f87ef0fc6 0x10616580ad0ece)) (q (w 0x19e0208d4b194d 0x5843a2893b1715 0x1c7c020849f0fd6 0x2e2c3a2404180ce) (w 0x1c7c0fb87eb02ba 0x1d9c24f87eb02be 0x1fac1fb847a80cf 0x2b63b380670082))) (q (q (w 0x329a0a1c253194d 0x157c051895504aa 0x19c22d81050942 0x53e05681430082) (w 0x19c0208add08fd 0x1fc20a8c14f015a 0x784375856f10ba 0x288c4a187010b12)) (q (w 0xe43ef8707022e 0xe0c3f787e10f16 0x1fd43fc83a10de6 0x259404480410ff6) (w 0xfbc04e80710106 0xb5c2508c0f05da 0x54436784591196 0x19c21a87e30fde)))) (q (q (q (w 0x50c3a280ad0ece 0x7cc3df81fd029e 0x1f8c3f7814f1982 0x15443f94039815a) (w 0x1f943b088a50fe2 0x1fa425083b7078e 0x33c6468111026a 0x244c0ab8155009e)) (q (w 0x56c3a280410ff6 0x19c05680390e3e 0x2bdc1d8414f8ece 0x294c3f280cf075e) (w 0xc023808d0116 0x1c0a023c78b0fda 0x10d424587f30a92 0x2dac2a98b1682a3))) (q (q (w 0x5443f2892111ee 0x11c64681530222 0x166434d8ad50c22 0xfcc3f4804f0b46) (w 0x128418b845b078e 0x1fec3f187ef193a 0x1c7c0ad87450082 0x1d9c03380ad0072)) (q (w 0x74c0a54039829e 0x2592023c0391716 0x19e47b86ed12ee 0x1fac2e880391aca) (w 0x1f8c01c80471956 0x11e0a1871f0fde 0x43465284a318c1 0x11c0a080c90286)))))) (q (q (q (q (q (w 0x2b601c8c8d02a6 0x2b4091810902a5 0x1f92056c0470072 0x19c05640c98e06) (w 0x11e01c8047018a 0x962033c20109a1 0x1f8c3f78a2b008e 0xd8426140ad8072)) (q (w 0x1fac0b08d1a818b 0x2b60238745015a 0x1082084c55f0941 0x4243f5810d87c6) (w 0x1043fd82550ff2 0x50605680470e8a 0x1fe449e8c8b0b25 0x1fd401c80ad04aa))) (q (q (w 0x1d140b0871f03fa 0x1fca0a1c7eb008e 0x65c2a886190352 0x18e43f884f10c9a) (w 0x18cc3ea86db0b32 0x1efc3fa8c850c62 0x7cc0fe893d02c6 0x4fc3c587ed012e)) (q (w 0x1fe42478229008e 0x50c01c80ad04aa 0x2a545fd84d0808f 0x1e9c02380c700da) (w 0x1fbc1198239046e 0x2b40bf80390fc6 0xe465481430282 0x2d041ee40398286)))) (q (q (q (w 0x33c06b89010672 0xadc3b0836306d6 0x1d143c587ed19be 0x168c56a869b0d16) (w 0x154c3f240478fe2 0x32142a8804700db 0x98447a40ad809e 0xc545e887e5008e)) (q (w 0x1fcc0278c8507c2 0x1fa423887fb015a 0x10d420782d708be 0x307c51587a7093e) (w 0x11e3f787e31ae6 0xf845aa80830381 0x168c56a848b0222 0x117c3f480ad0fe6))) (q (q (w 0x127c21a840f05ae 0x1f7c6b98c1f1456 0x1f8c250855f008e 0xc545e840478fde) (w 0x2b402387e50102 0x117c16b82ed0fd2 0x128424f840f086a 0x35cc60f8a2b0f4e)) (q (w 0x1782023c7e30fde 0x54c4bf80cf0a8a 0xcbc5aa81250122 0x84408f86448103) (w 0x30c30f864f13f6 0x41c081859b006a 0xe43f0878b0a32 0xd609f81170c52))))) (q (q (q (q (w 0x5e431280c30205 0xdac01a827b04fe 0x151401b83af06c6 0x4fc01c878b0fda) (w 0x168c34d81170c52 0x54c50e86ec806b 0x1d143fc8035019e 0x1fea01acc85009e)) (q (w 0x2043ef80351b12 0x321402780470e3e 0xd465487e8806b 0xd63f187ef183e) (w 0x334c0388c4d0671 0x35c345869b02ae 0xadc3b085a3019e 0x11ac67e82d7009e))) (q (q (w 0x1f8c3f7878b0fda 0x127c3f483c70e8a 0xd43f285510fe2 0x152c623804e806f) (w 0xd4c24f87f519fa 0xbdc2d1868b0672 0x1fbc3f480370fe6 0x1f94023871f0fc6)) (q (w 0x1b0201bcca9006a 0x3d42d1804f0d36 0x55c0aa80cf0dda 0xdc03880770f7e) (w 0x1f94023871f078e 0x28ac250842b006a 0x28a01ac7e30fde 0x23a42d3403788be)))) (q (q (q (w 0x20603b8692808f 0x1f1a056cd7f1105 0x11c26740c786d2 0x506605886c81af) (w 0x28a0a1c2530019 0x2cbc24c414b8aa6 0x1d1c105874f0ca2 0x1d4c34c80bd0082)) (q (w 0x15141058804829f 0x333c40341518932 0x34841e98806832f 0x3642cc865f02a2) (w 0x53c05e80af0082 0x10d423884670136 0x9c17683ba829f 0x33c5394027813a))) (q (q (w 0x1a643c8820b0932 0x11d46b78b830d72 0x119c23989df0712 0x8de295892c8423) (w 0x8da165c94102ae 0x11c41658a73166e 0x11cc4ef838908ea 0x2f4020821108ce)) (q (w 0x5843984237829e 0x390a169c8810ea6 0x48c5e08055028a 0x277c10882d3046e) (w 0x2f4020814f08e2 0x53e0778b9e828b 0x26c3288b2f0a89 0x10d425083c714f6))))))) (q (q (q (q (q (q (w 0x46c2d6421188da 0xb4e222899c846f 0x26c05782371a1d 0xe8605e8041086a) (w 0x69432688f10ced 0x9c42cc86ff0aa2 0x82c6878453170e 0x7dc23682d30402)) (q (w 0x4c007829b0012 0xa6c3b687490742 0x1040a289890422 0x3640a84211817a) (w 0xf1c53d809b015e 0x21c4411874f0942 0x117405e80410422 0x56c3a7415188da))) (q (q (w 0x1c82108c72b0ee6 0x10404d80af046e 0x1c9454a815b017a 0x11b421a815b0e62) (w 0x8de0a2845d0422 0x5143b687791a45 0x82c0e742d3846e 0xe8604d80af0ed2)) (q (w 0x2f4020823705a6 0x1d1a11bc14502a2 0x1cfc04d80af05ca 0x54410882370202) (w 0x54622e8145086a 0x82c05e84990081 0x7f437842378ed2 0x21c3b2860101fe)))) (q (q (q (w 0x1da4558815700e2 0x1dac3bb8b9901de 0x33c11b40ff82ba 0x1fc0aa81570266) (w 0x1045c180ff0d22 0x5741d0815d017a 0x54405e8041086a 0x22e440340ff828a)) (q (w 0x10404d80af01b2 0x8de0a880ff017a 0x2e0c4658b951259 0xe862a88baa85a7) (w 0x54c08880b91112 0x2e0c0a7892d1562 0x18021ddc2d310da 0x2f4020876503b6))) (q (q (w 0x7cc0edc82510fe 0x55c0888c07019e 0x2e0c1dd807f02aa 0x54421a80ff046e) (w 0x2ac437840ff828a 0x126412a80cf1916 0x82c3a881fd1a4a 0x3fc02280af0e8e)) (q (w 0x2f4020843503ee 0x1dd207fc14502a2 0x34ec396875102b6 0x5140a880ff046f) (w 0x55402e8b2681ff 0x5165f0843102a6 0x2bc40381110282 0x22143618be682a3))))) (q (q (q (q (w 0x1f34631893316e6 0x27a45ef80e5007e 0x25bc2318be1028a 0x201c440882708c2) (w 0x21b201fc151015e 0x2bc403803f05ca 0x10407f84350136 0x301a01fc775017a)) (q (w 0x3a40a98913166e 0x1b0c4998884828b 0x95c1298d370f4a 0x54c08885db028a) (w 0x10407f803f01d2 0x57c6ba403f817a 0x63c47f41458256 0x834404880f0312))) (q (q (w 0x90c16081df040a 0x3a403884991a42 0x19340a98155019e 0x168c34d85990cbe) (w 0x1da40af872082a3 0x1df40af87348583 0x444160820b037e 0x1b0c0e8802102a2)) (q (w 0x95c129814503de 0x3fc05e8041007e 0x7e436180d2807f 0xb94113809a8083) (w 0x10d46e98d7517b2 0x11a412983850082 0x3fc01f845d1222 0x94c1c28041130a)))) (q (q (q (w 0x11a407f85cd1222 0x173455e403f807e 0x1c14059864a8083 0x1faa0a8c5cb07d2) (w 0x2dc453d87f903ce 0x16343f18039078e 0x198c35d87ef0c06 0x7461be842f086a)) (q (w 0xd443fa81fb0e3d 0x16120f3c7ef069e 0x79c3f5845d1982 0xab40e882c30fca) (w 0x1f8c2c1842f0cc6 0x1aec1f485d706fa 0xdf460641d18fde 0x7420f3c7ef02a2))) (q (q (w 0x17e4388896515fa 0xdf43f1866316e2 0x1fbc0a883e9043e 0x1fbc09b815083f7) (w 0x13842be81d08587 0x192c17380330062 0x161422e87eb0fde 0xce1be85af03f6)) (q (w 0xcc4b2806307bd 0x1fbc0a883e9043e 0x1fd2019c1e70586 0x1fac1a781d18a92) (w 0xb3c3f286bb084e 0x1f8c1e28a7d0592 0x3d4019837d0fde 0x79c098896483cf)))))) (q (q (q (q (q (w 0xdf410a842f00c2 0x19e2c6806680c3 0x1fbc0308cad0f89 0xcc61f87e50fc6) (w 0x7ee077817483cf 0xcc0f38557152d 0xdf45888a9683cf 0x2592161c1e70066)) (q (w 0x17ac2fc80b1026a 0xc3c0fd42c983ce 0x17e401982c90af6 0x23d20fdc1e70bd6) (w 0xb0c21242c9869e 0x1aec16386cf0fd6 0x1fbc0f385c30066 0xce0fd87e300c2))) (q (q (w 0x155c29188c10fe1 0x1efc2a987f3130e 0x2ac232812d0ff6 0x15343fa40618602) (w 0x141c0d982fc825b 0x155c3f88c451182 0xab41cc8c7b0fbe 0x1fcc29184150156)) (q (w 0x10d43f787e30aa6 0x260c340857f1492 0x107c18e844906b2 0x1fac19783c70072) (w 0x79e3f087ed0abe 0x31144608b150a0d 0x1a0429187f30fe2 0x155c2a689830fea)))) (q (q (q (w 0x1f943f087ed05ae 0x79c09641fb8fe6 0xc743f2855303f6 0x107c224857f1492) (w 0x157c3f586d70fd2 0x2d720f3c039078e 0x1fd42a58cdf06c2 0x1b5c3f481e7069e)) (q (w 0xe420f84350156 0x25842af87eb078e 0x2dcc5b8804f09f2 0x115a0f3c7e30fde) (w 0x1fc466f84f706ca 0x1fd42a587e10fda 0x4fc1e3834f0692 0xc742af87eb0156))) (q (q (w 0x1f8c5b8804f16e6 0x79c23e81fb8fde 0x1fac20f84f912c2 0xb0e01c83c70abe) (w 0x25840f381fb00d9 0x157c3f5841f09f2 0x17b2036c039078e 0x5da163c365072e)) (q (w 0xb1c22b867506d2 0x1fb41ac806d188a 0xc74055813f0fc2 0x1fac1e38039083e) (w 0x16ec27c86e30abe 0x1fbc3f18b71009e 0xad2036c2c303ce 0x1b4096417785be))))) (q (q (q (q (w 0x107c0f381fb0fca 0x157c3f583c70072 0x115a036c4f912c2 0x311416381770842) (w 0x4fc3f087ed0fe2 0xe420f831d0156 0x29b42af87eb078e 0x10820bbc7f909f2)) (q (w 0x7ee3fc81e7878e 0x157c15ac9190fd5 0x157c16487ea8587 0x107c21a856a8593) (w 0x1b5c3fd806d0ff2 0xf1c3f4855f0fd6 0x154c0bb42df8072 0xb7c20a832f08fa))) (q (q (w 0x21ac38f417780da 0x13c0bb87e506a2 0x1fac3f787e311b2 0x22ca0bbc0ab0abe) (w 0x54c1d483b5085a 0x5dc20689df13fa 0x107c0368435024e 0x1fac0558039078e)) (q (w 0x3582036c2df0abe 0x16820bbc0ab0fc6 0x4742ba8645045e 0x1ba431380df041e) (w 0x7c16c86751306 0x15141b48a3f086e 0x13e43718961083e 0x149c16487f0803f)))) (q (q (q (w 0x1f943f9898705e2 0x1fa43d4844b0b8a 0x3f40bb87df003e 0x13c190840b0b76) (w 0xe43f087ed078e 0xa9c150855f0fd6 0x1fec23a87bf062e 0x311200fc06d0156)) (q (w 0xe3c2b88b790586 0x1f843f68457072e 0x1b40558317027e 0x1fac20f87fb082a) (w 0x1b8c01c83c70abe 0x17243fa40df89f2 0x1fac06f83590692 0x21ac05540df8abe))) (q (q (w 0x3f6036855f07fe 0xd7c08ecb3b0fe9 0x157c3f580fd0e3e 0x5de03680ab08ea) (w 0x10dc3718417122d 0x107c27c821b06b6 0xe43f087ed188a 0x155c2e842c98fe6)) (q (w 0xb263df89870592 0xc5c164835f03a1 0xd3c08e41d18b76 0x2ac23a855f0fd6) (w 0x311410d411d80da 0xc0c3f989870586 0xb0e3df806d05e2 0x14dc3f989871181)))))))) (q (q (q (q (q (q (q (w 0x155c19687f10a42 0x1ac08e87e50586 0x5dc1e381d10e3e 0x2ac23a80df0fd2) (w 0x1fac03687bf0ff6 0x105c28340df8abe 0x107c2bf8a490bda 0x163401c837f0fd2)) (q (w 0x155c62287f30a42 0x1fd42f2834f0fca 0xa843f182a714a2 0xf1c2af87eb0fde) (w 0x37c2f38537003e 0x1b43fd80ab08ea 0xd7c07e871e803f 0x1fec52887f5003e))) (q (q (w 0x1fac05587ef0fc6 0x1b415382a10abe 0x1b9206fc1fb003f 0x1fa42e6806d00c2) (w 0xf1c01c801f0dae 0x3112030c55f0fd6 0x1843fa854911ea 0x23d42e987f081fb)) (q (w 0x29b406f85bb0fe6 0x15fc52484f90dc6 0x1a3c22686cb01fa 0x4b43f283490532) (w 0x11243f686d700c2 0x1fac01c83c7083e 0x1b418b801f0abe 0x14cc19640df8fc2)))) (q (q (q (w 0x1c7c03580df060a 0x1fd409687e506a2 0x107c3f4843500c2 0x2ac01c83c70dae) (w 0x7c036855f0fd6 0x22ca030c91d003f 0x2ac030806f13be 0x1bb40ac4061803e)) (q (w 0x1bc5ef87cf191a 0x1fac05580610816 0x1b415382a10abe 0x380200fc01f03b2) (w 0x108443d406183fa 0x1ae06c854510fa 0x13e2036c4350d39 0x324442340ab8dc6))) (q (q (w 0x3f6482872c81bf 0x168a08ec6731115 0xd4c6c1412d95ea 0xd4c39241778256) (w 0x4c409a879083a3 0x29744b9857e83f7 0xb0e22e895e8543 0x2cf2164c5231181)) (q (w 0x238c54142d987e6 0x2d8216fc1830f96 0x35846f042e79056 0xbf641581810306) (w 0x32bc4c6823112a5 0x20ac15582a9054a 0xf1c1f18c86854b 0xa943a982fd083e))))) (q (q (q (q (w 0x6044c487bd0876 0x21c2154ce2d0306 0xaa644c82a905ce 0x3564173c55b0041) (w 0x290416f89e7094e 0x262440587bd0e0e 0x2f40c082a91132 0xaa644c894d0306)) (q (w 0x22545f285531095 0x7f46f642a98552 0x6c615481b10552 0x60461880bd05bd) (w 0x28f40ab42a98306 0x202c15487ef0126 0x197c0c181811862 0x34f217ec0bd0b32))) (q (q (w 0x155c0d782790c92 0x202c44a82fd0042 0x60c61885530552 0xbf605e87ef0302) (w 0x2282181ca870ea5 0x1ef42918acd18e2 0x225408b86d905fa 0x22042a688990aa6)) (q (w 0x6042ab8d3d0362 0x362c3de430f8306 0x225408b86d905fa 0x34f42a688990aa6) (w 0xbf60c181810aae 0x260417e89230605 0x155c69e8191061e 0x166432f855b0042)))) (q (q (q (w 0x2f43f781810306 0x2b3406c898085fb 0x6040c182590486 0x2f40d888810fde) (w 0xcd434943038ea6 0xabc389885e861f 0x33c27289bf1986 0x29b418182431246)) (q (w 0x212c2cc84f90cbe 0x843f7819105fa 0xc8605e81b11102 0x15cc1058a1b1015) (w 0x1b8c253858f044a 0x225405e87ef09f2 0x22642a482fd1446 0x220416187bd0642))) (q (q (w 0xb0e0c181810362 0xb7c100813711bd 0x131425f82c3096a 0x1fbc2cc865f0322) (w 0x16aa161c0bd0042 0x35841b08779088e 0xaa416f8a830f7a 0x2f441581810306)) (q (w 0x1462154c2fd1096 0x202c1e38c310c12 0x18ac15781af0b16 0x123425385df10be) (w 0x225416188710552 0xaac0c081830a92 0x22642bf8a490322 0x2f401087ef0642)))))) (q (q (q (q (q (w 0xaa62dd82fd1096 0x197c15489230605 0x843f781910b32 0xe941d842a9817a) (w 0x26041e380d9030e 0x2b346a987530606 0x12fc0c188a11246 0x2f43f784c10302)) (q (w 0x31b20c0c1b11102 0x6c617e884b054a 0x202c16f827911f5 0x2f42cc864d0fde) (w 0x9e40d8825884f3 0x197c4b081810b76 0x840c1859909f2 0x154444a854b1132))) (q (q (w 0x60605e82a91122 0xbf44258c6d03e6 0x6062a781808307 0x6060c081831131) (w 0x1c432480bd12c9 0x60e34b808d0052 0x6bc0c185571a79 0x9dc5ec85530d6e)) (q (w 0x2e840b8817b02fa 0xa54014808d0d2e 0x13d41d74183816a 0x70c0bf82248363) (w 0x20e213cc27504e6 0xf1c0d842a58302 0x13e41058c748363 0x1adc33b8791094e)))) (q (q (q (w 0xd0437e83148553 0x127c3678b508557 0xa5407d890f0942 0xaaa161c181016a) (w 0x6c41a0849b0846 0xb0c00180910062 0xd840678ab3009e 0x66a018c0bd0aa6)) (q (w 0x5520cdc2a70602 0x2442a983150852 0x2d407d8a650336 0x9cc15441b1817a) (w 0x10a42ab8d3f12ca 0xd8414a837d0616 0xa9e07a80bd016a 0xc944ab85e71255))) (q (q (w 0x53c18a8bb70646 0xbc401880b506c2 0x6c41ca82a701ea 0x6c61ca83148063) (w 0x1d02018c5530061 0xc341c5817b02fa 0x39405a82950612 0xa9e0c0803101d2)) (q (w 0xc4074819b0361 0x1e420cdc2a7016a 0x5545ed807111f6 0x10a40b8855b0042) (w 0x2e8435b85990c9a 0x66c18582a7052a 0xc601880b501ca 0x26dc096419b9522))))) (q (q (q (q (w 0xd84067819b009e 0x60e0c18031017a 0xd020cdc20b13fd 0xc60c1814d0062) (w 0xabc1dc812d009d 0x2f41b080cf0062 0x2c841af825c8063 0x6442ef418381f2)) (q (w 0x6c64b286770d6e 0x307a153c3890145 0xf545c942a98302 0xab2155c0c10b32) (w 0x60449b42ad8302 0xb7e0c0896e8587 0xff217ec18114f5 0x60400843018302))) (q (q (w 0x360c0800c8023 0x2dc2003c181000d 0x60417a43038302 0xc260c0871c85eb) (w 0x28ba185c1810e35 0x6045eb430d8302 0xc960c08c2a8643 0x192a1a0c18114e5)) (q (w 0x60464e43658302 0xe160c08a2a86ff 0x29321c4c1811ae5 0x604213438b8302) (w 0xe660c08710872b 0x33f21d2c1810d9d 0x6043a043b58302 0xeee0c086988773)))) (q (q (q (w 0x366a1eac1811529 0x6043d843df8302 0xfbe0c08be687c3 0x98a109c1810425) (w 0x60452b42638302 0xff60c08d5087ef 0x30721ffc1810fcd 0x604660440b8302)) (q (w 0x50e0c08142881b 0x32b20a8c18102a1 0x8cc2d441818302 0x152c5904411987e) (w 0x21e2211c021017a 0x7f439644258222 0x27e42a6884700ee 0x193401088850846))) (q (q (w 0x108e403854f0b32 0x108c44381f319cd 0x273c2ad8888884f 0x284092813710da) (w 0xcaa213c4270222 0x246c42380870a9e 0xcae2138155084e 0x313419880dd0761)) (q (w 0x12541a4850f07ba 0xcc62d18ad50d36 0x86a213c8eb14b5 0xa3c1458021035e) (w 0xc470b44298ffa 0xa3c516442b9622 0x134a055c0ab051a 0xa24023c191008e))))))) (q (q (q (q (q (q (w 0x1f0a216c82d051e 0x152c416854f008e 0x285a023c28f0512 0x2092218c28f0512) (w 0x10c441644499212 0x29b452d88310aa2 0xa2c34286871492 0x112e0238835051e)) (q (w 0xa2c2a984271061 0x109e0238835051e 0x4dc21a850f1041 0x20940aa849f0222) (w 0x206419c834f00e2 0xa2c144844b084e 0x109e0238835051a 0xa1c1a7840b1049))) (q (q (w 0x10b2143c047106a 0x2bc14388190aae 0xa1e3e18427107e 0x2b5419c8a5f0839) (w 0x20842d385a30d12 0xa2e146828b0512 0x1c1c1a78449107d 0x12bc416843111d2)) (q (w 0x1f0c11d828b02a2 0x10a44188047106a 0xa1c3fe80ab050e 0xf1c25088248157) (w 0x13e44b08267069e 0x11c41a828d0512 0x2062055c0ab103a 0x10a441880ab0aa6)))) (q (q (q (w 0x155430b40ab850e 0x29b452084cd0ac6 0xa3c14484f90b4e 0x11c41a882d0156) (w 0x2bb2023c0ab0ab2 0x2f43f040ab8146 0x12044f54047808e 0xa1e1768c1684cf)) (q (w 0x239a144c0f516cd 0x107a145c9df1706 0x10dc534428d87c6 0x304a147c0470872) (w 0x27ea176c41f087a 0x1e6023807b00f2 0x1a7a213c4e50a29 0xf9c19c841d0092))) (q (q (w 0x1eaa024c0471202 0xce60b3816d19b2 0x3f21f3c5a510c1 0x2b8a07ec7bb06a2) (w 0x10445e441d808e 0x10a644386d718c2 0x3a40a98caf0d59 0x57c10b877e885b)) (q (w 0x21dc214842d0e6e 0xd92214c3c7110e 0x1032216c13101de 0xe0c09886630026) (w 0x7a419e80948863 0x101424089fd1be2 0x2c00283a30a22 0x4c421784330cc6))))) (q (q (q (q (w 0x316c268433d8706 0x2c0098005067a 0xcf621881310706 0x25221d1c1f71b05) (w 0x2f843ac83d70706 0x54c05988bb10ca 0xcf619e842d0262 0x2692216c6d3083d)) (q (w 0x1400580131742 0x177c11e83b2885f 0x4c42178272847b 0x10c61c288ba885f) (w 0x54a21bc2531b05 0x1fd41058131088a 0xcf421788111ca6 0x10e604a8154885f))) (q (q (w 0x90a222c0130585 0x13e4492844984ba 0x127c443444b8fea 0x484217843511e6) (w 0x1634276444f9316 0x276c140856f094a 0x338c1618021117a 0x18dc0ca8dae88b3)) (q (w 0x1cdc1a68983189a 0x107418f88a908b2 0x122c17c82f31162 0x1c0456a88e907ba) (w 0x45c2d185a706c6 0xb6443282e50a1e 0x1ecc04f801310a2 0x4440708877112e)))) (q (q (q (w 0x1ab440880b9016e 0x4843bf842f000a 0x113c05e87f51316 0x154c6e642f3808e) (w 0x204414081110a86 0xb0c45e84598042 0x1ab400982f30756 0x262c090877f000a)) (q (w 0x57c558873685e7 0xbfa22fc8870efe 0x107c02881af06b6 0x1774324850f0d2a) (w 0x1cdc03880930042 0xcbc44b8ab11226 0x204408888771152 0x1dfc21780050d5a))) (q (q (w 0xbcc22f8887089e 0x262c4e680e10242 0x24e05e87f510ca 0x194444388030859) (w 0xe9c1d58459117a 0x38443b845f0126 0x10bc00286ad0222 0x113c4c581210efe)) (q (w 0x95c369409385e6 0xbfc19882ec85ff 0x21dc44b87b3074e 0x2144443877f0222) (w 0xabc345848685ff 0x9341e2831f0b46 0x214421780b910ee 0x19640ea8436863f)))))) (q (q (q (q (q (w 0x1a0c24582f11162 0x168c2718ad5034a 0x1c417f8865063e 0x444070887702ae) (w 0x10bc00286ad1022 0x1fd44c581210efe 0xbcc443844f017a 0xeb2049c09310a2)) (q (w 0x2702179c8f31bfe 0x197c010855704ba 0x2f42ad87f50b32 0x3c62a980f085ff) (w 0x80405b89750565 0x197c3fa88a9010a 0xe0453a80f10b32 0x277c17940f185fe))) (q (q (w 0x146445d89e1110e 0x24c07884d10b1a 0x45c3588085078e 0x3c621782ff0702) (w 0xace06c823b0891 0x1d6415983ab0041 0x166432f88650126 0x2f43fa40f181e2)) (q (w 0x77a078c55701e2 0x225c12082431abe 0x166432f864d0fea 0x5540108071008e) (w 0x33c05880ed0756 0x26ac17940b181e2 0x73429740ed910e 0x164436a870d0a86)))) (q (q (q (w 0x373433a8901023e 0xac415c841d1162 0x2a741a1855106c6 0x1ecc443844b0d8e) (w 0x214412d8759112e 0x29042d18ad50d36 0x8ec43284790b4e 0x163426840f1808e)) (q (w 0xe1445d8d1f0c5e 0x2d4059802101e2 0x27c00981531ad6 0x1bbc09080b10eb2) (w 0x21dc2d1869b022e 0x277c4328479085e 0x33e2059c23b0126 0x260c0d986370956))) (q (q (w 0x15444588347083a 0x1d841588cd506c6 0x1ecc15f83b1075e 0x168c34d8851112e) (w 0x11c43b85a71482 0x3c41eb843081e3 0x11e4059873718ca 0x27c00989df10ca)) (q (w 0x214421780930eb2 0x1fd2059c23b0162 0x120a059c0b3199a 0x221c07682f30332) (w 0x1aaa076c77f10ee 0xbf424f80a308da 0x2e41df89e1078e 0x2c400980ef02a6))))) (q (q (q (q (w 0x1bd4078411f885e 0x180401080870e6e 0x219423c866500e2 0x225c04f800b023e) (w 0x2cc058825b0126 0x11c05e87f5085e 0x221c4d582ec81e3 0x1ac456a80ec823f)) (q (w 0x47c07781170b46 0x1dfc07888871bfe 0x24c21780b10166 0x2c45cc88108163) (w 0x11e42a281c08167 0x2cc43289ab017a 0x21dc0058013000a 0x20440978093085e))) (q (q (w 0x64454340b38162 0x204409785e081db 0x168c34d839b0162 0x54c5cc80cf10ca) (w 0x2044097842f10ee 0x23fa058c0b30162 0x11c30240b3808e 0x47e023845681e3)) (q (w 0x19d20ccc0470531 0x11c4c141cd808e 0xa66023867a8483 0x2159c04713f5) (w 0x11c33e4001808e 0xbb60238b2a857f 0x16f217ec0471595 0x11c16a42ff808e)))) (q (q (q (w 0xc7e023844c85ab 0x357a1a3c0470ca9 0x11c6cb435b808e 0xc6e023831a8737) (w 0x1321d5c0470881 0x11c01d404d808e 0x11e02386008077 0x1b5c45e890b0ccd)) (q (w 0x1cdc12a8df0883b 0xa92216c77f02be 0x11ba216c42d024a 0x9c410086ad1992) (w 0x95c1ef8e3504ea 0xf1c12a80bd0fea 0x92220ec42d083a 0x234c17942498d5a))) (q (q (w 0xbce43b848f083a 0x332404183f10811 0x3d4179888702ae 0x168c35a88371ac2) (w 0xbce124813708a6 0x89c47b84291991 0x92409b82f31226 0x1076100849885e7)) (q (w 0x9261798b9b0491 0x19e28c80670931 0x2fea179c0bd0b71 0x2f461642a7854e) (w 0x10b605e89d28853 0x201a107c20f037d 0x136444687750dd6 0x3e42ef8732885f))))))))) (q (q (q (q (q (q (q (q (w 0xacc12044318e6a 0x112642981508883 0x112e3ea8a0f137d 0x12642d1856d0f35) (w 0x1592226c0d90a32 0x45c06086d90992 0x3162c680c4889f 0x115e39981610ea9)) (q (w 0x183c1b885390425 0x52109c2550cae 0xacc2ff42e985d2 0xd440fe871688b3) (w 0x75a22fc34f0eb2 0x285412244618a46 0x15642a881c488cb 0x119e24f8826838b))) (q (q (w 0x190a234c0bd0fc5 0x1382235c55102fe 0x15642a5816f09fa 0x5c4148829b02ea) (w 0x10d41ee416f817a 0x2b5417b81110bce 0x155c2d189c304e6 0x8942a886b71966)) (q (w 0x1e840b7854b0eb6 0x5c414e829502ea 0x2c1423581c5017a 0x7140b88293052a) (w 0x9e40eb899882df 0x24ac35b85231386 0xc4c0eb87a084f3 0x148c13c85f304da)))) (q (q (q (w 0x152c4e186b70cfe 0x24ac2ab85510ab2 0x6940e280bd02de 0x5be0b8829502ea) (w 0x19240c8807108c9 0x19fa0e2c4f9124a 0x153c35b89c308c2 0x71401085550ab6)) (q (w 0x2ba0ebca550f42 0x156c65985e70146 0x295414e85550a9e 0x80413681d71082) (w 0x19dc3cf89650be6 0x5d414a81a502de 0x71401041d782e2 0x2594100826d03ae))) (q (q (w 0x5d40d2879f0be6 0x5bc33b8171052a 0x9b60c880c083af 0x840b78677034a) (w 0x33a213cc17108d2 0x210417b8823028e 0x19fc25382c90436 0x156c2a786b71386)) (q (w 0x6940eb82790aaa 0x75e0b7867702e2 0x179c411845d19d1 0xb2410d884105ee) (w 0x5bc33b81a5094e 0x19fc35b855b1386 0x5c414e854f1966 0x2f439142798aaa))))) (q (q (q (q (w 0x75c0b882790593 0x138c08881c484f3 0xb2405e89650416 0x75c3c882790042) (w 0x5bc33b8171034a 0x150c140869082df 0x168a0e2c111024e 0x241a0ebc2b71b0e)) (q (w 0x7940aa427981ba 0x7960d284e30222 0xb263ac8cd50149 0x17d222eca710fe9) (w 0x104468e4461987e 0x30544e786f08823 0x2e0c5f14465891e 0x11a64ef8a251ade))) (q (q (w 0x2e0c495843b0f41 0x11ae4ef8ba91ade 0x574208846908c9 0x54402e81748823) (w 0x27f41d48d610866 0x2e541be80bd024e 0x34ec5c18cfa88cb 0x10445ca861508ca)) (q (w 0x2e5467d441182ba 0x182c6f0446d9706 0x34ec0fb846d0146 0xa9a236c41102ba) (w 0x11dc6a584d108ca 0x347417987230d42 0x104423689df0776 0x352c68e42a7817a)))) (q (q (q (w 0x1462236c0ff0823 0x11be39d85f107c6 0x35bc145810d1255 0x277c236846f1706) (w 0x1792086c2a702c2 0x14643c2858d01fe 0x43460a87830842 0x90a07fc15d054e)) (q (w 0x1dec086c65f0322 0x156c01085570b32 0x57469d8ab1019e 0xa9e07f80bd0072) (w 0xc41f188b900cd 0x2ac41458791019e 0x38e44ef8d631706 0x542958a1c8517))) (q (q (w 0x277c71c828b08df 0xa9c05e803902c2 0xfac1bb40ff81fe 0xdde2278708854f) (w 0x155c0d785230cee 0x37c40068d270f7a 0xfae0f9802103ee 0x68c1f5840509a1)) (q (w 0x3bc17988b90aa6 0x2e0c55880cf0062 0x38e423741a384b6 0x1da21f5cd3b13be) (w 0x68c0aa84df125e 0xe41f580891706 0x3fc0ae8161017a 0x277c12a8be887d7)))))) (q (q (q (q (q (w 0xfac0fe8468889f 0xfac0308dfa88d3 0x2f04295406188d2 0x7e4095446982ae) (w 0x1841f58255184a 0x2702030c16101fe 0xfae32f80ff8322 0x1342237c3610a1d)) (q (w 0x1d2a11cc2390466 0x11469d445f88be 0x2441744045891e 0x1c5c2348c571c72) (w 0x18402289df0666 0x1860808750808b 0x24b2048c9df1219 0x277c71c814f143a))) (q (q (w 0xba62118a208203 0x1544234c6931105 0x23c038802105d2 0x494091892d0596) (w 0x1cb44ef80bd0072 0x11408088470122 0x2f423480388597 0x1cb417485510042)) (q (w 0x1bc0aa80710122 0x211c1658153029e 0x16c13a80450202 0xb2c0a98155029e) (w 0x2a8c4964101808a 0x2e0c12d8b99180e 0x111c35386468597 0x50443687750502)))) (q (q (q (w 0x11dc3c64469900e 0x11a444681db0dba 0x201c0a080bd0072 0x1cb40f982f3008a) (w 0x114030877502b6 0x2c16582d309ba 0x1cb403f8157019e 0x184080877502b6)) (q (w 0x200c36f400b808a 0x2e4126855113ca 0x24cc1d0888483b7 0x21c05c802103b6) (w 0x24b40ab81531562 0x201c0a0800b029e 0x1cb45c182d30596 0xe4080877502b6))) (q (q (w 0x2e0228061017a 0x15cc15984bd0bfd 0x5a410581a7035a 0x50621088168203) (w 0x2804080414f902a 0x6240a781a7035a 0x1b8c0ef81e1031e 0x8a405183c70c9a)) (q (w 0x127c250859909f2 0x278420581f70022 0x534009809f0172 0x199409e80710112) (w 0x19dc1f585988203 0x54449986b70aa2 0xe45ca81fb02ea 0x344159414f8222))))) (q (q (q (q (w 0x138c45c81ad01aa 0xf1c28c8b3083b7 0xdc27684a30b1a 0xa4c3188bd103b6) (w 0x5940ba82f3052a 0xaa43d3892f02c6 0x53c080813f13be 0x18405e80390222)) (q (w 0x2e0c04b800b008a 0x406051849e806f 0x1e4406788b90112 0x5420a7c0ef1706) (w 0x5d43c8814f1172 0x54c0aa80cf01de 0x2c05e8039006e 0x295469f40379706))) (q (q (w 0x4dc5ed8153029f 0x76e119822482c7 0x2e0c5cc816f04e1 0x934119830a849b) (w 0x2a0201bc03703ee 0x232c551840b00ae 0x2c01b800f1ade 0x1c840ad8768806f)) (q (w 0x28c1db84a08467 0x33c11988b9093e 0x48c02c813502ae 0x11403080bd0072) (w 0x127a09ac00b006e 0x174046800b1026 0x8ca046c13502aa 0x93605e80391172)))) (q (q (q (w 0x93425083b50291 0xdc0228061011a 0x2c0a980cf001e 0x15609a815500aa) (w 0x23639b815b0efd 0x155c39d87d50e65 0x4d625083c707e2 0x155c3c187d50ef5)) (q (w 0x56c25083c707e2 0x1842a6808d026a 0x4d601b800b008a 0x199405186f70129) (w 0x4d424f84a10302 0x15401b81d90016 0x1c940ad876c80ab 0x1140308055026b))) (q (q (w 0x10844204055806e 0xfc4598864108da 0xa5414e8ad3078e 0x2c4ef80bd052e) (w 0x2c02a82a90293 0x1cf40ad878480ab 0x7642dd8408849b 0x5bc0b142b3806e)) (q (w 0x55459a81371736 0x12620b1cb99026e 0x554067805b1526 0xc4bc813314a6) (w 0x16e05e803903b2 0xef2185cb9b0871 0x2540a6802d03ce 0x56c26f414d83b2))))))) (q (q (q (q (q (q (w 0x5340ab80f5002a 0xc2c09285db049a 0x127c0518b9903b2 0xc2c09281350816) (w 0x184159805b0a9a 0x58c01b81d9008a 0x1cea02ac00b00aa 0x2a9402dc78302b6)) (q (w 0x2c01b804500c2 0xde00582a900aa 0xa740a6cb311591 0x2c1d38055006e) (w 0xa741d3814c806f 0x7cc0a4813480ab 0x84229804500c2 0x12840054135806e))) (q (q (w 0x844065822a8293 0x9340c0808d0146 0x8cc205849f0a9e 0xaa41f8805b08a6) (w 0x11403080bd0072 0x8409a81490ab6 0x840f9800b006e 0x2b442cc400b806e)) (q (w 0x8ac3bf40379642 0x1be469040458f0a 0x36dc225405b8842 0xc7c0bc40618322) (w 0x32e6988598811b 0xf1209ac885100e 0x23dc19f80150702 0x28a0a4c0e91226)))) (q (q (q (w 0x1a420a6c095113a 0xe04496815f08ea 0xcfc0a483c50612 0x2454489805911ee) (w 0x2c074899d044e 0x4dc30981508293 0x2f40a480a3029a 0x2c48a891300b2)) (q (w 0x53634986768293 0x154c2ab86bb0e0a 0x7a401083ef012a 0x2f401c81491276) (w 0x2454489805900e2 0x155c0a641498016 0x16403888f70042 0x2520adc9151226))) (q (q (w 0x164008815b07de 0x17a20adc9151226 0x7e412b839d1c56 0xd020adc0e902b6) (w 0x56c2ed803f08ea 0x3a448a80bd0072 0xfe0a4800b04a6 0x153c21b8d89128d)) (q (w 0x4ae12981ef0256 0x4f469c890913d1 0x7bc5ef80110256 0x244c02c803f08a6) (w 0xfe0058253122a 0x6fc35b85510299 0x124c289412b8416 0x34dc08b850f0dde))))) (q (q (q (q (w 0x374c1b0858d19e2 0x17cc25a85ef0816 0x884095872307d2 0x8400881750f22) (w 0x338c5c1804103ee 0x2f401c8253007e 0x244c02c807101d2 0xfe00589150222)) (q (w 0x5d428783610be5 0xfa46e9843b0257 0x5d44958173125a 0x245408880590022) (w 0x244c4ce82271706 0x17d20a4c1f701d2 0x37e20a6c17502e6 0x7e4630415b93b2))) (q (q (w 0x3a450e8149044e 0x11bc276414987de 0x374c21d82570b66 0x24ac0b9892d07d2) (w 0x244c02c801102ea 0x89c1f689150222 0xfc0a480e9133a 0x32c426841638016)) (q (w 0xe0405b808507f2 0x1640a4816302f6 0x267401f89151226 0x2a0b1c00b01d2) (w 0x58e0b1821184a6 0x7bc04a833b0659 0x11ec0fb81d503a6 0xb6433083c5055a)))) (q (q (q (w 0x359400880b901c6 0x24544898059172a 0x3a44ce803f0422 0x1d0c09e40118016) (w 0x114431a40e382de 0x82c14080e7086a 0x1a44071813703f6 0x15a416c40e38222)) (q (w 0x27fa073c0e917f2 0xefa09ec4131666 0x10ec09e836103ce 0x1e4410580e7125a) (w 0x38c5fc82170f42 0x95c357892b0222 0xe401f81630422 0x244c02c8011017a))) (q (q (w 0x4600580e9122a 0x1e0a02cc1e71991 0x44402c88150a06 0x38e1f9810e80b3) (w 0x28745c1803f19c1 0x244c008802301c6 0x2c48a80e90422 0x38e37b8912807f)) (q (w 0x4dc093825700b1 0xfc0718913122a 0xe400581630022 0x1eb41e2400b817a) (w 0x198415640118786 0x21e445b403f933a 0x181c14c4059902e 0x39e0a78bda81c7)))))) (q (q (q (q (q (w 0x5540b78c411719 0x85c09280f51ade 0x4aa09ec53b1732 0x49c3d0811105e6) (w 0x4ae5c18d6f13be 0x259417781a30515 0x5f40a6414f8af2 0x28c391841102c7)) (q (w 0x1e444b288b902a2 0x11ac09541a382ea 0x113c09388b90426 0x3a406780970346) (w 0x1e440a7857912ca 0x4ae6b78b8313be 0x1920a7c1f30041 0xbe402985430396))) (q (q (w 0x34430d80f1035a 0x168c1a1803b01aa 0xccc1298e308077 0x4fc00580470076) (w 0x19b42bc8965012e 0x2e0c4ef8d6f02ca 0x21c4e187a10042 0x2ac4088812700e2)) (q (w 0x1e44095815302ae 0xee5c189df1ade 0x2ab2029c13d0122 0x26b427c4027804e) (w 0x3846e44017802e 0x48435b406582a6 0x19665780650246 0x349a043c0291b51)))) (q (q (q (w 0x264a06ac25303ee 0x213c3b088a70a96 0x123c64b812113ae 0x1fcc005809b01b2) (w 0x48606a8757017a 0x21e0a9808702a9 0x20c04e802502ad 0x48404381230d6e)) (q (w 0x8042268948804b 0x36464f8499116a 0x9403480bd0fe6 0x168c34d86c706c2) (w 0x123c06a8757192e 0x2c05e87f30136 0x1a62cd808c804b 0x94c69381f9184d))) (q (q (w 0x1cd40b08757010f 0x7dc0a14025804a 0x1cd40ae8757011b 0x276012877d02be) (w 0x54c42781110661 0x27435b80e11562 0x26c44987af195e 0x21d400580bd0fe6)) (q (w 0x1cd40ae875716fe 0x125c012877d02be 0x263411886b6804b 0x374431409d995e) (w 0x844808047167a 0x55c671884f00e2 0x1adc04f80e11562 0x120c1b0838d011a))))) (q (q (q (q (w 0xb742d18ad50d06 0x2f43f988930f5e 0x27440783c7195e 0x1943be8b7f10ea) (w 0x1943be843d083e 0x2360128b7f10ea 0x94c04ec1f91a4d 0x2340438734813f)) (q (w 0x153c2ad89d4810f 0x3560fb8c9e811b 0x1534458835f0e6a 0x98c151839881c3) (w 0x27445841218606 0x954070884f069e 0x3860438d1d013b 0x30c24c80a70a85))) (q (q (w 0x1a42ea8623034e 0xe5c0d0811f0332 0xde428a82e1063a 0x1bbc0818107075a) (w 0x45c1f186290d62 0x9444987af082a 0x27445a808d0042 0x2f43f980870eae)) (q (w 0xa3a034c0e10452 0xde428a82e31172 0x1bbc0838129075a 0x21d408b86290d62) (w 0x1fcc012889300d2 0x27445a83e3017a 0x38411480870eae 0x203c1dd877c80d3)))) (q (q (q (w 0x3164634406980d2 0x54c39a81230d6e 0x36443189df00a6 0x123c3be8069019e) (w 0x21c3ab80bd0fe6 0x26ec14288b680d3 0x27445a83e3004a 0x1a6043875700d2)) (q (w 0xf9a043c1b50041 0x804116408d856e 0x2760c889db048a 0x1f943f485b70fe1) (w 0x168c1118066814f 0x47e2aa802081c3 0x107a091c37b0fb1 0x151446e412b939e))) (q (q (w 0x13e406c8961027b 0x1d843bd40a7814e 0x6ec09d8274827f 0x11743fb41618d5e) (w 0x78a0b2c57f13ee 0x1f520b4c16902ce 0x1f543fc41a187a2 0x16ac42a41a38fe2)) (q (w 0xd3c3ca8854834f 0x12b407886be836b 0x6ee337889e81e3 0x6d63ca81b51175) (w 0x163428484a50969 0x72e0d587d30a52 0x21b20e9c27f1205 0x14a428441e39112)))))))) (q (q (q (q (q (w 0xf45e541ab8356 0x213c134876e807b 0xdf458e812083cf 0x4a60948c128243) (w 0xe92108c32b0041 0x302442a42138806 0x21f42c7887a842f 0x2e842f942238ae6)) (q (w 0x249c0f342298062 0x4d20f3c973134e 0x1d1a115c8fb004a 0x94442422d889a) (w 0x8c61b08066804b 0x2f52034c0691109 0xd54120423384a6 0x1fd44b881a28483))) (q (q (w 0x3c60b680f0849b 0x5b612e834f1a5d 0x68600581a10135 0x2ca12ec27b057d) (w 0x83410280c1057a 0x23f412288e109d2 0x1f7c40688090322 0x13e45368925101e)) (q (w 0x215410b8426840b 0x200210bc851109a 0x98e406880512d6 0x9ee0c88a870e8d) (w 0xa1e22d82870749 0x203440887d51029 0x21140f388568517 0x1f4000861c83cf)))) (q (q (q (w 0x6442ab880c8003 0xb9c2cc865f0486 0x24d203ecab1019e 0x142c25b84ab0392) (w 0x40c4804b0436 0x35fc47d80c1003a 0x6fc0b582030412 0xb9c03e8933035e)) (q (w 0x1664308864d065e 0x2aa404b857f1492 0x2042000c55300d2 0x76390835f0a9a) (w 0x54a025c0ad100d 0x1f64998111147a 0x197c03e801d100d 0x156c01080690b32))) (q (q (w 0x1902000c0010aa6 0x5540ab87050062 0x25e038874c803b 0x64447240ad803a) (w 0x156c056802082d7 0x166432680bd0d76 0xbca000c0010aa6 0x2b62f7875b0176)) (q (w 0x1a2000c5570001 0x17dc472404b8096 0x784038801c8177 0xa3e01086bb017a) (w 0xa6612a81f917b1 0x1b82060c1af0181 0xa8e05e813113ae 0xa8c4b28a791439))))) (q (q (q (q (w 0x932151ca85017a 0x86c6228033015a 0x1a435d82a305e2 0x154c2ad8021130e) (w 0xa8a10dc557017a 0x15fc524850b05e2 0x148c2ad8021130e 0x1a43fa821b0ff6)) (q (w 0x1e6210dc0bd0aa6 0x86a126c153019e 0x9aa10dc0010a9a 0x184410381130832) (w 0xe6c10741138b32 0xbec089817905aa 0x3114460850d0a4a 0x15fc524878b0fda))) (q (q (w 0x44e3f881930316 0x278c1af8ab10e3d 0x2f43fa80ad0346 0x1fec291837682f3) (w 0x261c060811302f2 0x1a435d855b0042 0x1fac3ef87f10aa6 0x155c05e87f50fd2)) (q (w 0x44e000821b0a9a 0x27042aa816d0041 0x2f42cc865f07ea 0x3fc3c8416d8226) (w 0xf1c66441798cee 0x3d45c181570f76 0x232c63041938752 0x2704590811e8347)))) (q (q (q (w 0x201c2cc865f017a 0x25020b6c54902da 0x2e45d542078dee 0x81c0bc80ef02a6) (w 0x2e601085990cbe 0x2f440289d91381 0x1212077c5990cbe 0x86e1d4820f83fa)) (q (w 0x4741e8812919d5 0x336a08ec1b51976 0x27fc063836100b6 0x166432f820b0b1e) (w 0x88a02dc4f90dc6 0x5b2063c20b1b0a 0x7a40ab41298aa2 0xfd42ae88b9019e))) (q (q (w 0x31420b6c1130252 0x6cc22c422383de 0x215c26b81ab0b2e 0x15dc2c6836d0446) (w 0x6340ca80210ae6 0x82c03e89c1094e 0x200442688490f2e 0x13e437185990cbe)) (w 0x65666d857f1492 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123159195369527),(3,12081004679),(5,1761313),(6,12081004683),(8,8043748798918967836787),(10,657604719695413264),(11,4464580496829645774886),(13,103375480398456633684475911),(14,8338860668706379382898),(15,119309226369078),(16,1425454),(18,128657893703713),(19,64987511121424143636070534),(23,1139542662825025650),(24,14161666199),(25,986406528108871734),(26,123707273224246),(27,569520124632220564321810636822),(28,12214255649),(29,968376185003319393),(30,846823530906424248574941978646),(31,968390482211733654),(32,139100771524753),(34,9298276037809067155484),(35,3689614557359649243150),(36,17377065107396725235215872413134773559489896203139951542550534),(37,747786514375328324329740361775),(38,2332742054721878788405404268511246),(39,14362787926),(41,123159732002961),(42,123709488128120),(44,76170960549685838515396634),(45,4612231017210325721143),(47,117270416639030957860732957),(48,886458767811997359968151330863),(49,986406527370879090),(50,1053928634736320618),(51,7748177509190992322582),(52,15705309290),(53,623996741243946144036853047321),(54,871584749212112526213223555104),(55,11745337483),(60,14351922699557398528015),(62,11437499298484901568559),(64,463914196019830801),(66,118761685409906),(67,102815948431406),(70,569520125813064405312535650375),(72,1008924524568256608),(73,131951664193648),(75,91282533493061179852054575),(77,14362001441),(78,7261870192064704909931283600498710),(79,132506855874666),(80,16980074671),(81,995415378846400626),(82,12618117929805699014681),(83,569518312129322200471960215577),(84,282280555386464868729455443995),(85,9187491978484712587378),(86,1139547610090520690),(87,16980295867),(88,16107331696),(89,264949393471234821048244518918),(92,4665494015684376323917607754162231),(93,1121522760716959841),(94,183),(95,126034796605192810220724249),(96,58827831894054),(98,124252666609747),(99,7505115550092362003010017387044919),(100,1080977172480835601),(101,58827831894030),(102,995394484165582994),(105,139104597442794),(106,136904902320234),(107,57181517660198),(111,8265105228602035347534),(112,4464625524579582271510),(113,247613398103517349159771635746),(115,66196621566119241565003914),(118,11437445244293988343833),(119,69521278245990073559867439),(120,4206335084793312657414),(121,109414686451030577359183970),(123,940906974040069923420387377230),(124,8486322008206566809616),(126,41875225637054517871645300465569751072),(127,11437499296285878313007),(128,1013429777355882610),(130,9298172442926432616593),(132,123707272880182),(133,129205167079563),(134,1950115267191627798),(135,68010047157495888950247560),(137,15034081466),(139,413),(140,4612231017211802509372),(142,58491143595847221928563082456961048608),(143,1925166),(144,75264155680203047049904242),(145,1121520566727778418),(148,1058469070217568311),(149,76170591758937147069628448),(150,47834259308566),(154,8634085135073625366542),(156,986399381619105906),(158,846820508149536170096974290966),(159,69518990408356776191950870),(160,9297996749208476647482),(161,11543978123),(162,6641602571442917744673),(163,139103322202307),(164,9298127386035813933170),(165,1058467423098429554),(166,623996740358795194363834056818),(167,1187886),(168,8338914727845095194738),(173,747785305006705784942442004527),(176,74961481332280641000095864),(177,76171477094560799264915570),(178,4868357730336064831845895062315120),(180,166029410197518),(181,72544035327723333222785063),(182,8855473106452665491511),(183,94018043199622),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(187,1080962878159323215),(188,6288116485770526789270304882876463),(189,873793445264703622),(190,873797843311214726),(192,8302030249098034733250),(193,72544035688058038629294119),(194,13087703212),(201,76170407278013101432905760),(202,39881586526911833881514015707781251127),(203,8264979098125117898785),(204,1805998431794724936),(205,111830250545370408382062647),(206,12550791307),(207,9150593984536695742522),(208,544997684231807009),(209,1080987070569758859),(211,74961001415156162498355282),(213,13356005718149585920045),(216,4746653354684074017435684610555951),(218,871584749913088770774127009824),(221,206724829847640),(222,896306371617738378730550288463),(223,481917599077490714),(224,7158178958401281769586),(225,1053937981860438154),(226,542264588469577467233770627114),(227,113261307879439),(228,1414190210337841178),(229,940943844211168035737010921517),(230,1824012830304206920),(231,47832447205401),(232,107212048310351),(233,34714767716475112885402438281566097307906240536610),(235,463918595677175822),(237,100067571810419),(238,846826250805483333048840445974),(241,70730425570698803507068954),(242,788223950752014391),(243,1032518163724700995378880299067),(246,8486484144393913065499),(253,986390583378493498),(258,38884584291486334148847883814657450006),(259,119861196939379),(263,7140032177227480895465810102509600),(264,128657893621806),(265,8302030249098034561177),(266,990912328974811250),(267,931005871798895170287752110158),(268,128452205720740277076287535),(269,58491143595847523975496463148967976992),(270,113648177664781274600841270),(271,102816350888050),(272,837769598330101906),(274,819754100241612915),(275,15101255833),(276,68311946634054414225162354),(277,747786514153796188837108785166),(278,460559638259936846350322712631),(280,4464625524579313836054),(281,126455582498918),(283,1008892088639684641),(284,14094344306),(286,6936868843000473018281953585455155),(288,14315182362938596556872),(291,11142315349115366924305),(292,1080982120619196528),(293,8855364976076176875535),(294,8080367511959618904096),(295,131957167751312),(296,15436898419),(302,2535598341431173753980246311804987),(303,69823841890960828628648050),(304,37783101309053563839307835),(305,6937153602761000625204830342168598),(306,14020088512500382474269),(307,5111746643766533032005462230925468),(308,940939013525403961419945697309),(310,56628540203050),(311,9298240003512141242456),(316,3813563557017258452111071658619229807319375882),(317,767579045015821967696052281391),(322,1139477232688037913),(323,4564089396515685368082673561616522),(324,118211392782471),(325,9150666050926826684474),(326,544988887400054809),(327,747786514375251763141310038054),(332,136905372418106),(336,563012083009683516),(338,12550619250),(339,1121514519010951282),(340,123709488119965),(341,8486430115494854254634),(346,127008626884662),(349,76473450475213952392740979),(351,36272091640008665385730100),(352,6862891436133170233377),(353,139103321997465),(354,1499214),(355,517967839459205205),(356,6937178365188563638535128731017271),(357,1008924526581522528),(358,118761685901447),(360,963883583378350214),(361,1008926727483826272),(365,8855446074956612452486),(367,1139532216458084546),(370,4243165518152532975645),(371,1695790),(372,8634085135073625628689),(373,139103322177693),(374,309519165997517732022256468002),(377,12483715218),(378,139104932864194),(382,309521583996843522005055995938),(383,309521584144435491191459741730),(384,1013429226861772953),(387,1053963273782313099),(390,9335038905077705801922),(391,463914197093638191),(392,132503701987442),(393,8634062630277010899082),(394,1053962173263995018),(396,4612231017210392829981),(397,284382826427598206187929266003379983757773406944378909),(400,873797295770296466),(402,16711516295),(404,9150666053128802877545),(405,128657894269024),(412,1612415116274950179),(414,1080984316958097520),(416,995413729243398294),(419,247605841542286926641138581510),(427,927825095786635288),(429,30225322453892447301099559),(434,986406526230118514),(435,5030631862445970836595770831593519),(439,916113412467674390415538610231),(440,1139547611030438002),(441,282280555275775397087943393298),(442,12470512453668838203410),(446,120410953375858),(447,123708749922457),(449,120410684416114),(450,136904298741917),(451,579422134970316159343226077299),(452,123708078530713),(453,12081004715),(458,4766935777286371820168416515866738),(463,1892398),(465,131953476116592),(466,1013431426891710658),(468,14698127495),(469,14942313110800872046621),(470,1585320401323098144),(471,1540279456911474710),(472,1540279456911376406),(473,1540278906820018198),(476,981902378591944818),(477,1532061),(480,109412398870107956041179215),(485,4665206776114060220146751226658822),(490,123709488201922),(494,1558296054712582170),(495,1474731),(496,8523418199580178825330),(498,8855364977177434046481),(500,1017933926738837618),(503,11543978119),(506,1080987069697179706),(507,123709756555417),(509,311),(510,136904298946754),(511,2039979),(512,8486470663288825004182),(514,136905640812658),(515,9187577556224219463794),(516,1117024660661403792),(517,139103322169538),(518,136904298823874),(519,1117016417008943256),(520,139104865714328),(521,1558296054712647706),(525,1558366973212639306),(526,12012937238),(527,53332488683552),(528,68727597850712),(529,1085496168090648672),(530,698116770141528111),(532,117657945882758),(533,127008090284239),(534,16644415640),(535,7707939643711617854771332781965404),(536,579425458335449234233570484240),(539,131952939311216),(543,4612167953621134778447),(544,247613398103517339262421909510),(546,139103321661587),(548,8338914727844826472562),(550,4464630028179209642009),(553,14429937839),(555,8486186900221437157409),(559,113259899002904),(560,9298276038360434098290),(562,986406528914530418),(563,14765547616),(571,139104664068210),(572,8855256894083166822423),(578,7140032177226189398194071995605024),(580,465523393786755840861655188370248951742470),(581,12765628834750780792858),(584,14429659163),(588,3691397142),(596,886401642377635721902182555727),(597,194621209362531),(598,194621209395299),(600,111829881547431942942285874),(601,15705333875),(602,134155586650226),(609,134155586912370),(613,8634040080387332194393),(616,134154512908402),(618,7896134300738774040720),(619,896344759624742151614636867626),(620,9298240005718076661856),(621,7158178969948368552070),(622,123157383094368),(623,102814740168732),(633,9298140883638609731611),(636,420),(637,7158178972145177116786),(640,8486466127797655748697),(642,32342566095827116572925966),(647,50583642456090),(648,139104933027954),(652,8121122904),(654,8670992152169519997106),(662,8634004047191259602959),(664,940910601039015841510602686524),(666,11585118278274758623261),(671,206716307144808),(672,134704335839346),(674,517963990832963606),(675,1135039063399170220),(688,1711436585126035516),(690,202317723697256),(691,1711436585663037500),(695,1711436585662906428),(701,986406529451376754),(702,129204830871606),(703,416),(704,1017928977057505394),(705,1017933926604423282),(706,9298276030116244635762),(707,1080990368231719014),(712,109411771653779054783848495),(714,1139534964968824946),(716,432),(718,13724918087124272185396),(719,13724936101522781667380),(721,428),(723,424),(725,481935743771099215),(727,124259646742642),(728,940939013525403965817992208413),(729,138555110105300),(730,1135043461982617780),(731,4243215057748501389391),(735,76171477234211975232454808),(736,1121520566459342962),(739,8670983144970533838963),(743,12765561280206010277917),(744,927841585306451985),(747,1017933926738862194),(748,1121520564580032626),(749,121510196109427),(750,414381198463688733),(761,124258908258418),(765,12987070831177165439005),(769,1099002568590942322),(773,139102986346610),(774,1204366),(775,139104932954226),(776,3547451),(790,3514649),(791,1693419988130127897),(795,3187043),(797,14698274955),(798,68727262249052),(799,827016490278240978391219650574),(800,8338874179505261527154),(804,463901001343385614),(806,3547439),(808,517964540790104090),(809,3285347),(811,16980582641),(813,37783396502000237560561704),(814,481918149437308975),(815,3547447),(816,118211594494102),(819,139104932823154),(820,4612095886679368613917),(821,8338910223695174844530),(824,1666451723256750181),(827,1035908187906162790),(828,104580384913433786791354394),(831,1080944184179867760),(837,3514703),(838,1080992567254974570),(841,56628540203022),(845,3514711),(846,871584748658467005220858331168),(849,871584749913088801011032358944),(850,106390084357094681826557981),(852,15101255881),(854,1080966725309087856),(857,47153715432770366409023521),(858,3514721),(859,1053922586415644778),(861,15705358563),(865,1139547060938580083),(866,7140032177226632345236223594078240),(867,12618009843415447429145),(868,9150593984536293769305),(870,7505115550093174195750185911320626),(875,563003285842886688),(877,8121024600),(881,3449203),(885,14020088505352482938909),(888,72543149938081230081458264),(890,1843289),(893,8043748803866770071667),(899,28455182449),(901,13872496542763753201752),(902,12765709902292852490266),(903,1843293),(906,563003285909995552),(913,107214867447922),(916,12765561280205473407005),(919,563012631691485213),(924,9187537010630480781426),(929,842273197957398643),(934,91282533493061179851268110),(941,1139547610090717298),(944,463919145969901590),(945,12765664862997775466522),(963,1008919578443644982),(964,1657391190910009385),(966,9335151502766045298844),(968,837749804301860922),(970,12987052816778924843040),(972,66194370657973198062354454),(974,72544293987523164351414387),(976,981864992377716826),(978,123157382692910),(987,76170591758953643703681120),(988,963870386151424146),(989,76169927396920719559032864),(990,138550546104444),(996,1558330689396105290),(1000,66196621656182437750923407),(1002,66528037625944),(1003,8634112177563386011744),(1005,1035907086716551247),(1006,1053921485226065999),(1053,14020088509751939129436),(1065,1017931725836279922),(1069,3800385095994014294027),(1075,102816485163122),(1076,102816485294194),(1079,108203325476538537428508710),(1084,481918149437284378),(1101,76171477238713925323776114),(1102,986406525491798130),(1106,4612167953620597448730),(1109,70730241089747271422132338),(1113,968354193495605302),(1119,70729761325728686972256298),(1122,9150593986729276547159),(1123,1117024662808625249),(1124,1117024664017289336),(1125,14698029195),(1126,65894058065284569856688170),(1127,9150621011627119288416),(1128,9150621011629736509529),(1129,9150666047626010296409),(1130,3449209),(1131,563013732679901276),(1133,18943527406226800704871739053606010920),(1136,70730646787462470421659686),(1140,3481959),(1142,9150548933144977547322),(1147,13892788359),(1149,1360145915297783822),(1150,7261682063565781206096727329161263),(1153,34714767716475112885402438281566097306805923577890),(1156,16980386011),(1160,16711950489),(1161,14429659278),(1162,14429667481),(1165,13892968602),(1166,14429839495),(1167,1013428123927216264),(1170,3449143),(1172,1080987069697130592),(1173,1134987379708313724),(1174,1008886590141939808),(1175,837755852756664378),(1176,145657470238023674397888280710453490106374),(1178,13097638680886774136866),(1181,16980345005),(1183,1117024658647875663),(1184,14429569159),(1186,16442663000),(1188,945853786403782744),(1189,113812742193227),(1191,563016481593196636),(1194,1117016417008984216),(1196,132503365828662),(1200,3449175),(1201,1080987069697146934),(1205,103367400792108542871592982),(1209,3416445),(1212,13893066891),(1215,6899902018972895789110),(1219,8633913996085943459883),(1222,12550611091),(1224,120409073827982),(1226,78624410157102),(1228,102814740168794),(1235,3416411),(1237,8855446079355061403737),(1240,16712081603),(1245,563003285641101341),(1246,8486484121853924925523),(1247,13208413754460270542886),(1248,1396179110363324454),(1249,927821796849270862),(1250,72543814282106352517783641),(1255,1135030266030686301),(1256,94905289007684416478355482),(1259,13892796561),(1260,8486484158686758821927),(1261,108202661326189092844003375),(1269,8634067138824709456076),(1272,1974318),(1278,14698127502),(1279,13651153631026661179442),(1282,8486340029207381065789),(1285,91282164170820652770910246),(1289,166035852746790),(1290,10335928343),(1291,13208332681418425950255),(1293,14698373298),(1294,13892763783),(1295,120410684416142),(1297,128657558978707),(1298,131955220938849),(1304,15100256345),(1305,16617195862012337906097615151594356742),(1311,12618090910408166268998),(1312,3481963),(1313,139102919409821),(1316,3416427),(1325,13356005721448725102666),(1326,14020088508102268911676),(1327,221199),(1330,963870386017198219),(1334,3449191),(1339,120410952851598),(1346,14698537099),(1347,1396163716931960857),(1356,1035935120370294823),(1358,12618009843414642122777),(1361,10335953035),(1362,16711950551),(1365,131953543463056),(1368,13892763793),(1374,102814606041212),(1375,118203473354823),(1383,113809789468811),(1385,14497276099),(1386,3514715),(1391,107212048482320),(1394,113261778444366),(1395,118761685926023),(1396,12765664863547799822362),(1405,1058469622188753101),(1406,1058466323049701515),(1407,981886983818403975),(1410,120410617757883),(1412,13624361099),(1414,1228939),(1417,139102986543307),(1419,6369256027706776000641441565368346),(1424,8486511180284925698087),(1441,120409073991837),(1448,981904030141407378),(1456,14698430651),(1459,113809789468807),(1462,16617195862012035563948715911860674566),(1473,14429593735),(1474,896306371543924372040243961903),(1475,1053945129088696492),(1480,13020651674),(1482,14698602643),(1483,11585118260682304167978),(1484,14429937811),(1488,873796744135131270),(1494,1008885488952279119),(1498,15906685155),(1506,1080977172750008378),(1508,136904633884774),(1509,1080990361252012111),(1510,1080990369439334479),(1511,1080990369440186470),(1512,123708951314577),(1514,126455918223462),(1516,102266662387770),(1517,120409074057386),(1518,11745280135),(1519,11745304711),(1520,14698094739),(1526,8707682909056487833629),(1527,96217603448967),(1531,873797845257437327),(1533,995415378779332754),(1534,1117024662808625169),(1538,1135026963334570077),(1539,1008891537675518010),(1542,120960977617083),(1544,6862891440531216744481),(1545,1080983771161567322),(1548,8265123232005697019962),(1549,282281160255261575416230772770),(1553,96217066496016),(1563,981897974974726161),(1566,1532043),(1573,1008889889079304216),(1574,2028466291749516073564784185065478),(1580,14430101639),(1583,1080992563093913679),(1584,131956429406352),(1589,1135030815786868892),(1593,12766160267753147719706),(1598,136355549880545),(1601,9150422813659485626426),(1604,623994323983093688972834766890),(1605,1117015867252736089),(1607,856730678146176996341057290266),(1608,7896134288640320413774),(1609,132503365402640),(1613,1080947479962837016),(1616,113262784815201),(1617,9298167934925336166493),(1619,100067638911030),(1620,15101288605),(1623,10268844167),(1624,1135043461982658740),(1629,9298140911124588765262),(1630,1135020365459718241),(1631,927827294809759772),(1633,108202698242195238399959087),(1635,1035907085978312783),(1636,118761685377159),(1637,9298194954321929101383),(1640,1035941171577012241),(1641,12618036865563303231567),(1642,8855473096552094556231),(1643,1117005966950203505),(1645,1753174),(1646,7600716163088030679153),(1647,846820506821127387566534443087),(1649,11745280145),(1656,136351522848888),(1660,13355924648408021327914),(1666,1135020365459718257),(1667,15235186860),(1669,1139534415615557660),(1678,16644472984),(1682,98967590469656),(1683,128654941454442),(1684,8855491110951476633678),(1685,14757935755252007075892),(1686,113261778665550),(1687,8486430115490425069607),(1690,67707889381477186628796509),(1691,123157383315552),(1692,47153494062834282639663137),(1693,702645114417979425),(1694,126455918198886),(1696,9150620988537844391975),(1700,59487983428382150590640564383324520527),(1703,11437373171306787553299),(1706,8634112112688173015079),(1707,91282533493058972573622286),(1708,109412398870107956040917039),(1714,10537345171),(1717,11745312913),(1719,10537279627),(1723,563013732344275036),(1724,14020538874662478503996),(1725,1080977172749623354),(1726,8634112156672665083962),(1729,131953476337776),(1732,16980385949),(1735,7600716159789227188321),(1740,113813011087375),(1744,1396146124410445865),(1750,11437661425872195174447),(1753,886401642303803698614343491631),(1757,1396146124209086479),(1760,1139544862251368629),(1769,119858848432218),(1776,6641602571443454615585),(1777,76171476923427309207920729),(1778,9298086840441269624910),(1780,9298239962829606887517),(1781,9298239962828600221775),(1785,1080977172347584609),(1787,8043708236831480209423),(1789,7600761203479598972961),(1792,8855139800491848491041),(1798,1080990368231374945),(1808,74961665925842512922214550),(1812,1134986279256989793),(1820,13892821131),(1831,8043618171440365453455),(1836,65893098771551687354810400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577735 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c034807d073d 0x4a408983f50b32 0xcd43a6416d82da 0x2f42a78021142e) (w 0x13e453685990c9a 0x6ce6be880d1002 0x1a40d9807d13e1 0x6ce2a585990cbe)) (q (w 0x4a60b681290226 0xd643ea83d90481 0x64426784ad0c6e 0x215427285550042) (w 0x44c426884910a2 0x13e453684ff0252 0x19fc44e894082db 0x88e0d1834f067a))) (q (q (w 0xd3c120c4370821 0x44c11180a31276 0xe3c42d844084d7 0x35ec1a180db01ba) (w 0xce470681bb19a6 0x1a6c1e881b5007a 0x13e453681170dde 0xf62d186b50692)) (q (w 0x1cbc630803b0efd 0xd3c4088877117a 0x336c111826b0547 0x44c2aa8021007a) (w 0x44c464816d0252 0x5b61698c60807b 0x9ae66d8cc3023d 0x5b6423888302da)))) (q (q (q (w 0x28c305893b1a6d 0x1d4412987a4855b 0xadc66182b3814a 0x220c0b682ad19b6) (w 0x2445d642ad908e 0x5b413588870f6e 0x211c44588cf055a 0x29b401e88871106)) (q (w 0x44c2d184f90d36 0x3a468e403d8252 0x1344231834108ee 0x2e5428b82f3042a) (w 0x5b605e815106fa 0x24a210ac2531a59 0x2ed4307426b84a6 0x64c0ba40ad815a))) (q (q (w 0x2b920c9c151172a 0xb5663082ad84aa 0x1a6c15b8a9d1935 0x336c12b8e0d0b46) (w 0x4a401e82d50446 0x27409642238226 0x216c6a780f101ba 0x13fc0c882b713b6)) (q (w 0x13e453685990cbe 0xa8c66d8bcb05b3 0x44c16a82231af6 0xf405685550042) (w 0xb4c3db42238252 0xb645058cdb0122 0x201c44188471642 0x193401080ad0446))))) (q (q (q (q (w 0x2f401e85990aaa 0x15242a881290226 0x27ac21a86a2807b 0x1aec1f0825f01d2) (w 0x34b2048c15106fa 0x6d421a893b005e 0x19fa056c5a30d6a 0x31841a78caf1196)) (q (w 0x336c0568d1d0447 0x2f42d186b50122 0x44c1b88a23005e 0x34b2048c129007a) (w 0x24ec120834f1276 0xee2056c02f0146 0x336c0da84351276 0xbc2d186b5015a))) (q (q (w 0xf41b881130122 0x1dc09a40918252 0x137401080ad8e5a 0xbc048832b108e) (w 0x24601e81130252 0x215c6f286eb0edd 0xea40d189c2826b 0x200442b8d29026a)) (q (w 0x1b20d1c1131446 0xf8418388cb01d2 0x5441be81930d76 0x19fa036c5a30d6a) (w 0xd3c4658de90752 0x1b466d81b518c2 0x1ad43808a230346 0x44c05e85a3022e)))) (q (q (q (w 0x1b6094803d0122 0x1c44e188fb1329 0x34a409a89fd0752 0x1664326880110ae) (w 0x99a09ac1170e02 0x5441be86bb04be 0x64e05e82a708ca 0x7a46bd88fb0041)) (q (w 0x166432689fd00e2 0x22f44dd877e8347 0x68c111834f138a 0x64c5118069026a) (w 0x244094811300da 0xec630406d807a 0x64e2bf880103ce 0xbdc46984910e19))) (q (q (w 0xd3c45e88770dae 0x1ad408e8cdb0326 0x68e03485a315aa 0xf3c1e4835504b9) (w 0x1b5c29880f719b6 0x215c4228cbb0326 0x45c380880110a2 0x22f4134877e81ef)) (q (w 0x31841a783a28327 0x68c2dd80f704aa 0xf4094811300da 0x4444e8406d8122) (w 0x16643ba81550c22 0x232c49683a90106 0x322407bc8071446 0x8417481af0e5a)))))) (q (q (q (q (q (w 0x201c1958847111a 0x1a4089809100da 0x182c696406d807a 0x336c42a8795086a) (w 0x2f40a885a30d6a 0x195c2a581f90d76 0x68e0c880c08123 0x2f6469e81e98042)) (q (w 0x88e0fc82530a9e 0x322c66f83610c81 0x168c34d80910446 0x2f40a88cdb1446) (w 0x152c35d865700d2 0x200469780c08123 0x182c68e4241817a 0x88c32b80a304bb))) (q (q (w 0x10d412e425f8a96 0x88c12f8c8b083e 0x152c32b80690122 0x1e6412986c88123) (w 0x49c0a980cf01f6 0x86c10780bd03f2 0x349207dccdb0226 0x1014363825703f2)) (q (w 0x3ec2f984b506c2 0xfa434d86b519b6 0x152c17986bb0b46 0x1b421180911446) (w 0x3ee0898129007a 0x5242a7800d0129 0xec362891304a6 0x79c400403b83f2)))) (q (q (q (w 0x245472789128293 0x83e0fe86c483cf 0x107c1e3808503ce 0x168c35a803b180a) (w 0x1b2472c87bc8077 0x1ad410781f904a6 0x24401d84230b46 0x2f2405d403b8846)) (q (w 0x8414c80c10322 0x3ec01d854b0a9e 0xf4034806d0846 0x258a036c1290226) (w 0xd446494085817a 0x2163f287eb010a 0x1b605e811300da 0x3282042c1130109))) (q (q (w 0x1b441b88270aa6 0x166432f807c8177 0x155c54c80c081f7 0x10ca089c55b0042) (w 0x44c6504129838a 0x2ec03487ff104e 0x6ca05dc06d106e 0xf600080bb007a)) (q (w 0x49e189812704cd 0x24409389b10075 0x2ec000803d0a92 0xa7c007829d104e) (w 0x234201dc06d052a 0xeba01ec3c70856 0x1a72036c36101b2 0x37a048c7bb1bc6))))) (q (q (q (q (w 0x1caa05dc7bb01fa 0x37e39e871904d2 0x24201ec03d1915 0xb0a048c5a30d6a) (w 0x64469e40fd8ffe 0x155401080fd1382 0x1b0c12985990cbe 0x6ce2388410824f)) (q (w 0x102a0e2c6f50fa9 0x102a107c1c5106e 0x20bc205421b80aa 0x337a107c21b041e) (w 0x1bbc10b89c11906 0xda405e8191022e 0x197c2d1869b01de 0xf5c22640ef8b32))) (q (q (w 0x24240778755115a 0x336c2aa85530042 0x127a077c127041e 0x3bc0b681278296) (w 0x2f439182c282db 0xb22107c03b01de 0x1ec023421b937e 0x353c06c80f100f7)) (q (w 0x86c40a875d10b6 0x64466189db0972 0x85c15b85550042 0x1a6c32f86ef14da) (w 0x168c2cc811709f2 0x1ba210dccdb09fe 0x31342cf83dd0756 0x337c54380190726)))) (q (q (q (w 0x197c27781070206 0x1b6c316869b15aa 0x14642d185990406 0x213428080d9039e) (w 0x1d54456887303da 0x22a43bd87ab111e 0x3624107821b101a 0x5b466d85531212)) (q (w 0xec07785cd017a 0x1f46aa89c08033 0xa2a083c5990cbe 0x156c01081070dea) (w 0x1ffc089883282db 0x44c1618d1c8227 0x79a0b6c16d005e 0x12a467841e7888a))) (q (q (w 0x8cc0f782151a4e 0x8408380fc841f 0x79c66d8165041e 0x13e453682531b12) (w 0x79e484816d017a 0x23f2107c48b114d 0x2044406881509ca 0x13e453680bd020e)) (q (w 0x10d43948d0a84bf 0x206c419849f05ee 0x99e14d87ff1046 0x10d417285ab0ef9) (w 0xf1c476849d05d6 0x85c6a4836919be 0x99c2058cdb02ca 0x2b5434d890903ce))))))) (q (q (q (q (q (q (w 0x29b408b86ef0b46 0x79e0b680bd09f2 0x5de0f781770429 0x1934060852d03c1) (w 0x91c45342158b32 0x8540c88d2f01f2 0x19340bb802101fa 0xb0a07ec0bd0b32)) (q (w 0x3f607e81f7030a 0x1d5a0bbc8ed0515 0x83a0c2c8b5014a 0x34720f6c87303da) (w 0x5b40f3802f01fa 0x6601d801901fb 0x1c8c0bcc179023d 0xbd4004800f0026))) (q (q (w 0x79e05e85990cbe 0x83e3a380d904c5 0x20cc10584b119b5 0x1ffc417882300aa) (w 0x1b8c1b8890905ea 0x642dd81e709f2 0x1aa41ca40198076 0x163c37a870a848f)) (q (w 0x204440b880d102a 0xd8457d83d484c7 0x6446a088af13fe 0x82c4e085550042) (w 0x166432f80bd04c6 0x13e437181170dde 0x20546d988008517 0x1d5214cc811101a)))) (q (q (q (w 0x27040c881cf06fe 0x155401082990416 0x197c1458cdb0b8e 0x154c27c8a6d0b32) (w 0x3c00981788517 0x166432f828b0012 0xa2e14c811e82f3 0xa6e27c8a6d19b6)) (q (w 0xb241a980a50e2d 0xaaa151c93f056e 0x35c15e80f1035a 0x13e453684e5137e) (w 0x166432f81911a9e 0x6b6125869281af 0x35e0d680d719ad 0x276c3b080dd01e1))) (q (q (w 0x128410b83c710b6 0x840c88d4f07ee 0x197c66d84ff0aaa 0x29b408b86ef0b32) (w 0x5e4123829b09f2 0x7cc3ed41ad8aa6 0x6b42a9884d1152 0x77a125c0190076)) (q (w 0x294543835b066a 0x841fb8755039e 0x223c456884d0496 0x193432f829b035a) (w 0x336c2d185990d36 0x642a98179048e 0xbcc25a424b8076 0xa5c14f80130b66))))) (q (q (q (q (w 0xec00c81790496 0x3b427287588497 0x230c2d8887a854f 0x15c01342bd902a) (w 0x127c551807f0bb6 0x102458680e90006 0x155405c8b0d01d2 0x26f40cd88ae804f)) (q (w 0xa6202bc80d115a 0x15c2aa802101fe 0x166432f802719b6 0x9e27c86e314da) (w 0x139400b40b98202 0x1dfc39788bc802f 0x1cbc3c140e990ee 0x3a400b88c310f6))) (q (q (w 0xa6401381910712 0x336c27c8a6d0042 0x1cbc3bd40178172 0x3a645788730712) (w 0x8414c8027002e 0x336c27c8a6d0aaa 0xec00c824b0172 0x1e402340ff8aa6)) (q (w 0xf2c33480c30c3e 0xd6c081818f0562 0x2941b583630b36 0x146406c81cf150e) (w 0x22bc280875519be 0x86c44788ad10e6 0xa6407f82170672 0x2e466d85550042)))) (q (q (q (w 0x197c3778a6d004e 0x45c27c862d0d36 0x2f42a985a30b32 0x1e600c824b0076) (w 0x5bc28f81d50a8d 0x3c0098293053a 0x1e405cc2970012 0x97c01040798032)) (q (w 0x84c24f40c38ab6 0x22d40e288b081ff 0x552081c1910182 0x229c4578a05084a) (w 0x5dc3a6810300e2 0x32a4250802101fe 0x1aec06181510ab6 0x30e05e85990c9a))) (q (q (w 0x25c30682f30cd5 0x166432686bb044e 0x25e05e855b0042 0x102207fc1050811) (w 0x38e44aa831517a2 0x97c04b80ff0552 0x25e061855b0042 0x3372061c1910429)) (q (w 0x1b3431d81f3123a 0x98c12f820b0042 0x1bbc35d8151172a 0x25c27c86e3022e) (w 0x40c0a740ff817a 0x336c0bb82170546 0x1bbc2d1869b01fe 0x3fe1fb8097022e)))))) (q (q (q (q (q (w 0x40e08c8ca91409 0xbcc4a4836119bd 0x5445118cdb0a02 0x213445388af0206) (w 0xfdc07f88a9115a 0x25c2d1869b0d76 0xdbc43a40ff817a 0x40e40788b5116e)) (q (w 0x129c25480c71029 0x2f40b28103032a 0x1bc3bf40c799b6 0x21dc45e867f04d2) (w 0x335a037c0b11022 0x7cc346806f038a 0x18442d18ad517be 0x2c608b87010b32))) (q (q (w 0x3041948cc3109d 0x2c401082990322 0x336c07f84f914da 0x82058c097044e) (w 0x229c4578b850466 0x20344548873109a 0x25c2bf8a490162 0x1bd413740b181fe)) (q (w 0x2b541548045057a 0x1c042cc86110b46 0x31c02b4103822e 0x1b8c536810319b6) (w 0x31e07f809709f2 0x31c07f80970201 0x85c0f982a2818f 0x2c408b86ef012e)))) (q (q (q (w 0x168c34d80c719b6 0x1a6c15b818503d2 0x336c10b81770b46 0x1bbc04b80b1018e) (w 0xac44984103822e 0x337c221850b0036 0x98417b8523014a 0x229c45787550a02)) (q (w 0x22a444788ad10e6 0x5dc10b83390206 0x3fc05880c719b6 0x168c34d868b012e) (w 0x13e453681170dde 0x6e05e857f1492 0x20dc41e81c5105d 0x6401d80790036))) (q (q (w 0x2004040872080f3 0x36403b80468103 0xc8c28f40978042 0x794206849f064e) (w 0x24445528cdb041e 0xff42a985a30d36 0x2a9466d40b184a2 0x168c34d8257041e)) (q (w 0x840c889c1018f 0x154c2cc865f0162 0x7dc1dc40b187fa 0x28c081c25501ff) (w 0x2a1c3a54119893e 0x2040558cdb05b2 0x155401081910232 0x166432f80b11222))))) (q (q (q (q (w 0x1dea058c3fd0aa6 0x168c56a85b1070a 0x45c38085990c22 0x22bc1fe8873101a) (w 0x25c39941518162 0x4642aa875519b6 0x21340a889110156 0xff4058880d111e)) (q (w 0x213a04bc0b90aa6 0x252c52d40b1832a 0x203c6be82af00e2 0x23840f08811102e) (w 0x197c326828f1382 0x842bf8a490b32 0x9a43bd40b98ab6 0x276440688a7115e))) (q (q (w 0x156c01080b90322 0x168c56a80bd070a 0x45c38085990c22 0xafa05cc3fd012e) (w 0xe441a583450506 0x1da446b85ab0542 0x205c402880f018e 0xe140a485bb1022)) (q (w 0x25c2bf80b907fa 0x352063c49f086a 0x7cc01081910182 0x21d2063c097018e) (w 0x35645b877d0a6a 0x1dcc29184e70635 0x12c468281ab099a 0xadc1c280d5094e)))) (q (q (q (w 0x19c40588167031a 0x82c4e08cdb02ca 0x184432f80bd154a 0x29b408b87010b32) (w 0x31c5e284f90dc6 0x15fc52483fd0172 0x2bfc21440b1812e 0xd4c037415182aa)) (q (w 0x317c06f8151011e 0x30c01083850292 0x24445e280b10156 0x18442d18ad5018e) (w 0x15fc08b87010b32 0x1be05c83fd012e 0x2e14010825517a9 0x21cc42688a7115e))) (q (q (w 0x2e4037880d1152 0x25c2bf8a4907fa 0x2c60e8881a80df 0x68c010855b03e6) (w 0x1ffc41b882f1066 0x6403c809700de 0x3643a340198076 0x200440787610446)) (q (w 0x2e6076875680f3 0x197c03c81a3013e 0x1e62a780210b32 0x1d3204fc5490031) (w 0x840fe82ab1b76 0x166432f864d03ea 0x1412061c0bd0a9a 0x2014407848b14be)))))))) (q (q (q (q (q (q (q (w 0x9ec06080b8818f 0x2e62cc865f0322 0x6600c809f0185 0x34aa04fc0c71019) (w 0x80c329856f06c6 0x35425682810b9e 0x276c45b877d10ea 0x27c0f681a3020e)) (q (w 0x18443808a6d0292 0x15fc56a802119b6 0x2a942cc811709f2 0xff421a85a30a9e) (w 0x15241c2849f0a9a 0x205204fc6570b76 0x41e66d88ed045a 0x252047c08f0041))) (q (q (w 0x7640e1409583b2 0x22e045802082cb 0x15720c2c1eb0041 0x7bc010418d83b2) (w 0x66e0ec81fe832b 0x820d5c1d91555 0x2f7c01041c38642 0x7466118020838b)) (q (w 0x820eacbf70041 0x35ac01041e599c6 0x7ae48d802083d3 0x820f6c1d9170d) (w 0x76415d41ef97de 0x7d60ec84d483e7 0x820ffc4db0041 0x674010420f88a6)))) (q (q (q (w 0x2860508020833b 0x820f8c1f10041 0x584010421397ba 0x8631d802082c3) (w 0x26a00bc1d9002d 0x2640f0409b8016 0x359471c879083b3 0x38e40bd819a842b)) (q (w 0x1dea116c8f71aca 0x115c399822d02be 0x27040c880568467 0x20540d0881080af) (w 0x270406b41a1900e 0x2f42cc80810cbe 0x32bc33b40818322 0x9aa06bc8cb17c2))) (q (q (w 0x92e0fb82531be6 0x231c10b82a71985 0x13e4377865f14da 0x9461b381170b32) (w 0x2f4128824b0101 0x47c5e7803b0136 0x1ea040c55309fe 0x276c25b80f101ba)) (q (w 0x353c27c8a6d10b6 0x1ee2cc865f0322 0x1b8c2cc865f00ae 0x1524040405789f2) (w 0x270403d82ac8103 0x26c2cc865f07ea 0x13fc2a481910076 0x20408f8bc90aa6))))) (q (q (q (q (w 0x318203dc549049e 0x53c63040818a92 0x34e2078c2e713e2 0xc92125cd3b038a) (w 0x2f400e424f83ee 0x9460d782aa803b 0x3c401d81a30341 0x1c820d0c07b00d2)) (q (w 0x72130c3510346 0x41a00ec0890d76 0x197c03e825f0446 0x8b416042638b32) (w 0x8cc04d80b90346 0x2e422b422d8226 0x74025822d0446 0x3c413185990c9a))) (q (q (w 0x2c04d807b00d2 0x68c69e401d8076 0x13e45368299005e 0x3c400e800b04c6) (w 0x1ec034803b0136 0x331a05cc1fd03ee 0x90405c804b04c2 0x3c42cc864d003a)) (q (w 0x21e200ec07b00d2 0x1eac45688af03a6 0x97c0d088a9101a 0x292408b87010db2) (w 0x1ec03480f10afe 0x275c088854d003a 0x2e60d08bcc803b 0x201440b843b018d)))) (q (q (q (w 0x31e2bf89a70346 0x7412081fd0171 0x7603d806901e2 0x6440d181d90e41) (w 0x355a05cc5990c9a 0x2e440687330132 0x2f42cc864d003a 0x1ec03480f10076)) (q (w 0x33c5098156803b 0x20344088191040a 0x2f432b837100fa 0x2662cc865f0c9a) (w 0x1da447b815d0e8d 0x17ca05cc80703f6 0xc417980b900fa 0x275c55889fd0262))) (q (q (w 0x166432f86bb0112 0xec03d806901e2 0x2240fe818c8113 0x1662044c07b01e2) (w 0x200205cc0f1021a 0x201c06780c71562 0x2245e481a30172 0x1a4078801d0132)) (q (w 0x7601d809b00f6 0x90413082511019 0x23dc10a4089817a 0x19da04cc1970582) (w 0x23dc3bd8d651c72 0x68c07c845702be 0x12c04480990182 0x2f42cc864d003a)))))) (q (q (q (q (q (w 0x1ec03480f10076 0x72025c551003b 0x80432e407b873e 0x2972044c27f0396) (w 0x1e4204cc90304fe 0xf4c03540b9995e 0xea402e879080d7 0x2e202eca4313fa)) (q (w 0x2f8402e82c11196 0x24bc50e88008173 0x19443b18c1905ee 0x151406781530222) (w 0x502063c09b100a 0x205408380c70172 0x269c03e819f100e 0x2c2cc857f0cbe))) (q (q (w 0xec03d804b00d2 0x17405c8c10818f 0x251425a405d900e 0x2c67886c91a0e) (w 0x71c0cd40b983ee 0x17405c80f191f6 0x288c11085990c9a 0x155c01d807b00d2)) (q (w 0x742a5802f017a 0x318205cc0c70096 0xbc05c810d81fe 0x12c00585570a96) (w 0x2e600e80c70076 0x742a5855707e9 0x27f4038822a8263 0xec03d85990c9a)))) (q (q (q (w 0x38020a0c1310096 0x1c8c4658163195e 0x2e409a8141017a 0x742ab8a230a96) (w 0x12c034803b018e 0x152c2cc864d01e2 0x1a4098801d0aae 0x240a09ac07b0096)) (q (w 0x222c44688870112 0x4c40608167026a 0x7406384c70a96 0x292408b87010db2) (w 0x12c03480b90afe 0x2e143d0408980f6 0x32bc4e1892b0cfe 0x1ee209acd6f1aca))) (q (q (w 0x8e468e41978016 0x4d422f86c706c2 0x258400e80c70aae 0x2242bf8a4909f2) (w 0x1a405c809b0262 0x31e03d803b0096 0x31e063800118c1 0x7406385571911)) (q (w 0x2e409881af0112 0x152c03d804b00d2 0x46c3bf40c7803a 0x524609834f0916) (w 0x1c0400e842f0aae 0x4c42bf89a7022e 0x31c4e7804b00d2 0x742a580890172))))) (q (q (q (q (w 0x1f4511805c8113 0x742a5806906e2 0x12c04485990cbe 0x176000803b00f6) (w 0x232c12b824f0d65 0x2e62cc864d01e2 0x223442380f70159 0x1741fa8a230172)) (q (w 0x152c03481410002 0x1ec0258089003a 0x1f4086405d8076 0x2c12a800107ea) (w 0x197c00e854b00d2 0x1ec02580890b32 0x1bc2000c05d0076 0x4042401d9916))) (q (q (w 0xee4848001817a 0x5b2025c27d068d 0x154c17a854d0aae 0x1bc00d405d8002) (w 0x12a03dc0010a9a 0xf740df805905f6 0x228c43e84f30f0a 0x1ea025c5a315aa)) (q (w 0x44c2a9805d0aae 0xb0c0bb40598aa6 0x17600c800b0002 0x11a03dc2c30001) (w 0x1d54042c07101b2 0x1ec10d8151111e 0x362404d805900ba 0x6400580ef1212)))) (q (q (q (w 0x1f6a02ec11f0002 0x662044c8a901ae 0xbb434786eb08aa 0xe4415884f106ea) (w 0x29410482030db6 0x1d5466f81cf0a32 0x22a43bd80890a02 0x223c45688af109a)) (q (w 0x6b414d8ca90f56 0x16405e841502f2 0x6404d800b0002 0x1a6c08b870100ba) (w 0xa2c04d40898b46 0x5c07440ad8032 0x2b40008027023e 0x17427c8a6d0112))) (q (q (w 0x364118401780b2 0x22b4280875519be 0x5c10b811f00ae 0x29b40448027015a) (w 0x168c27c86ef0d36 0x13fc02c80bd022e 0x6404d800b0002 0x5e2a8854900ba)) (q (w 0x404f82f5012d 0x15e5528000804f 0x83424e8a330835 0x12640ee82b9079a) (w 0xda406c812d075e 0x20043a38057009e 0x2f43c78809100a 0x2b5434d800100b2))))))) (q (q (q (q (q (q (w 0x154401340578b46 0x3bc3914017802e 0x47a013c001017a 0x9c42087070432) (w 0x16440d883709ca 0x26c00b882f107a 0x5e2a885490032 0x25a013c1e70001)) (q (w 0x5c00080270a92 0x407e80178aa2 0x11e0388046804f 0x6cc3aa808502a1) (w 0x27c440688a70446 0x12841e381bb00f2 0x1bbc02c80271212 0x2c0008017022e))) (q (q (w 0x99a00cc0190136 0x30c00d4027828e 0x6600c8001002e 0x27c456f8353106d) (w 0x20cc41781a3029e 0x6400487ff1036 0x41a00cc01700b2 0x6e00082c30816)) (q (w 0xd4c390840b01fd 0x200401d801b005e 0x400b80591022 0xee1cf80188037) (w 0xf1c3ab844d009d 0x22d425082c30816 0x166432f803b00fa 0x6c0008017017a)))) (q (q (q (w 0x1766fb88fa8037 0x6c017807b1a39 0x6e00c854b002e 0x20cc320807d0075) (w 0xa5c14a80130ffe 0x5c2cc865f0036 0x28c4210401b817a 0x1b4027402f929e)) (q (w 0xf1c0c087471292 0xbcc25083f7093e 0x1642d1869b1446 0x204429180bd005e) (w 0x6c40b8815101e 0x18f2036c001002e 0x6a424f865b086a 0x1b64263839f0f12))) (q (q (w 0x148c4668815022e 0x292440088050782 0x205c40880010afe 0x6c02c806d101e) (w 0xbf2036c0170032 0xbc1c7853f017e 0x32a402287570632 0x45c377857f07ee)) (q (w 0x82c4ff88b102ce 0x22dc2c784f90dc6 0x27041cf807d116a 0x21d2022c5990cbe) (w 0x22d445b804500b6 0x166432f839f00fa 0x400b80190036 0x13c417f404580da))))) (q (q (q (q (w 0x1b6c28c86eb05ae 0x127c1e38435074a 0x22c445b877d0942 0x45c38087af116a) (w 0x5c654806d0036 0xfdc000405b8002 0x232c038828680f3 0x6ac0ef84a1093e)) (q (w 0x16c0d780791a3a 0x16643268ca9073e 0x16e03680010032 0x1e600b80590d19) (w 0x1e4032872f0ef9 0x16c43a804500da 0x19600d8017116e 0x16341d7836109a1))) (q (q (w 0x73c31780d90402 0x45c377804f0996 0x4043ab85a30d36 0x11405e88b500ca) (w 0x400b805b00b2 0x1e61c4800080cb 0x12946ac8cf910ed 0x31f421a84e10096)) (q (w 0x6bc657849f05a2 0x31ac1138189031e 0x3040c380790292 0x64036803b00ca) (w 0x164000857f1492 0x12e00b805b0036 0x17406f83530325 0x16403c81490096)))) (q (q (q (w 0x168c56a81170e02 0x15fc2cc86110c9a 0x5c032805b0036 0xeba025c06d0076) (w 0x36404c850b082e 0x215442b88511a52 0x1c0436c874b108a 0x29242d1869b022e)) (q (w 0x24d202ec1af0afe 0x73c29284ab0406 0x21f43af859119f2 0x23ea03cc1af117a) (w 0x148c052850b066e 0x6bc43b887b0e9e 0x33e42948c1a80f7 0x1e45cb807b0b22))) (q (q (w 0x13c1e381bb00ba 0x45c37782a90942 0x184432685a30d36 0x6bc2bf8a490b32) (w 0x3040c48167017a 0x1c4080815080bb 0x194025805d11f6 0x1b4022805b0076)) (q (w 0x5c2cc864d00b2 0x6c00c84c70002 0xec2a580188077 0x148c01785848077) (w 0xa7c14a8297106e 0x152c017c841107a 0x6400d803b1066 0xbd400cc001002e)))))) (q (q (q (q (q (w 0xff400c401b8002 0x95c02b403b8002 0x1672022c03b0032 0x1da4150883b0506) (w 0x424f8385086a 0x12ac32986e70b76 0x15fc3808a490782 0x2ac027843f022e)) (q (w 0x200401d8805008a 0x16440b880f1022 0x1bc26380bd002e 0x11600080190036) (w 0x1664308838501a9 0x400c801b0416 0x12e01d8017008a 0x53c1c2804702a1))) (q (q (w 0x1d5c06c8893008a 0x2ac02780171222 0xec02c80190096 0x22c43ee80bd0002) (w 0x11e00b8059109e 0x2ac0a880710195 0xe141cf80fb1222 0x6400d806f00b2)) (q (w 0x11c01d80450002 0x6c2a5809e8037 0x9a00cc0190002 0x642d18ad500b2) (w 0x20da00dc001002e 0x4a441140278162 0x9c0a781af170a 0x2441b801b1082)))) (q (q (q (w 0xa4c009800f052a 0x20cc02c881b0ffe 0x5c00c857f1492 0x20bc0d189f0801f) (w 0x1ffc419800f0a96 0x422007c0170032 0x102c10e4017817a 0x1f8c08b86ef0586)) (q (w 0x400780bd0fea 0x91c1fb821c8033 0x5c08b86ef0fc6 0x3c3fa85530002) (w 0x1cbc3f4401b817a 0x643fd801b004f 0xd43b387df002e 0x6e05e800f0002))) (q (q (w 0x2f400781090001 0x6e2a4801a8077 0x643fd82811af1 0xd43b387df0fea) (w 0x45c38087f30002 0x6600780bd0036 0x6fc43c81c911b5 0x62c08d88bf19a6)) (q (w 0x1fa41e389870182 0x242425089f1009e 0x1f8c3f687df0816 0x1fcc00080350ece) (w 0x166430885a30d36 0x11600780bd0fca 0xfdc01981fd03e9 0x9a458b87e90222))))) (q (q (q (q (w 0x153402287fb13e2 0x2b5430880170032 0x45c2d185990e02 0x1f8c3ef801b0fe6) (w 0x1fc400080350ece 0xbd200bc0bd001e 0x2f400b80010fc6 0x1f8c1fe4019801e)) (q (w 0x1fec01d8027017a 0xd43b387df0032 0x5c00080bd001e 0x2fb200cc551002f) (w 0xbdc45f85dd0a42 0x24243f487e50fe6 0x1d9c1cf8557130e 0x1f7c00c8017006a))) (q (q (w 0x6e000800f017a 0xa043f9870f0541 0x1fec05e80350ece 0x43ef87f50036) (w 0x152c05e800f0032 0x63c1224001802e 0x2fec333400f81ba 0x660458156802f)) (q (w 0x1d5200dc1210155 0x9e3a5874f12d6 0xd62d1869b0279 0x211c3b789bb10ad) (w 0x5e00b875a8077 0x2022c25b0001 0x9d400040479686 0x15e0dc80008097)))) (q (q (q (w 0x202cc4fb0001 0x4dc000405b8276 0x196099800080bb 0x2036c1250001) (w 0x9c4000406f825e 0x1ee13b800080f3 0x203ec0870001 0x6dc0004085843e)) (q (w 0x2264c68000810f 0x2045c97f0001 0x160400040979332 0x27e28e80008133) (w 0x2052c1390001 0x176400040ad9322 0x2e661e80008163 0x301a05fcb910001))) (q (q (w 0x2e640004045808a 0x30e57e80008183 0x2063c4df0001 0xeec00040cb8d5a) (w 0x35e139800081ab 0x206fc1c10001 0x42c00040e98e86 0x3c6606800081df)) (q (w 0x207bcb610001 0x7b400040fb957a 0x3fe188800081fb 0x2083c79d0001) (w 0x286c0004109960a 0x43615280008217 0x2089c8530001 0x21a4000411b90ce))))))))) (q (q (q (q (q (q (q (q (w 0x2be05780008243 0x2092c1f30001 0x2f6c00040f381e6 0x4be0ff80008253) (w 0x2020c0410001 0x6740004131841e 0x4d64bc80008267 0x2050c0a10001)) (q (w 0x58400041378492 0x39e07380008273 0x1d9a000c2cb0001 0x4ee3fc87fb0d4a) (w 0x11242eb889b0299 0x2c4c186413d86fa 0x506330803f05be 0x4f42da85af060d))) (q (q (w 0x4f62eb860306fa 0x21da0a3c34f0075 0x35da0a4c8451a92 0x287a0a6c4bd0976) (w 0x12c1c3814f830a 0x4cc02e82e70626 0x19420a8c131023e 0x27c408e4161887a)) (q (w 0x45c358804f0142 0x8f20b3c131023b 0x211c15b84b106d2 0x220c436888502db) (w 0x258437181670fd6 0x47c02782e709f2 0x34e20b3c13102a2 0x22400c815300da)))) (q (q (q (w 0x117c06781e5038a 0x13c01c806b006a 0x69a01ac13105ce 0x23141e8849306d2) (w 0x9402780a1006a 0x4c408f816705ce 0x5b4436403582a2 0x258437180351106)) (q (w 0x9401c82e709f2 0x13c0a8811f02ce 0x7bc09c40358262 0x17409883d11916) (w 0x64047816280d7 0x1ac3cc80cf015a 0x160c05085850706 0x47c35d8131009e))) (q (q (w 0x84200cc03500ba 0x6600c8035823e 0x24b40bd80470289 0x288c04781d502de) (w 0x7ac0f48155008f 0x17408f80190042 0x1ae21e848a8033 0x4c417380190239)) (q (w 0x318208ec11f0422 0x4e60f581e913e2 0x31c04b88a51385 0x59e03780650222) (w 0x59c0e289f10039 0x4c42d18ad5191e 0x9403689cf0222 0x6409c82e7023e))))) (q (q (q (q (w 0xaca00cc11d0142 0x211c2d182b70d36 0x64441888b05ce 0x4c4027811d0072) (w 0x1ac3b84019817a 0x1ae43188591086 0x47642281610edd 0x4cc097814f0625)) (q (w 0xb9c08f805d0096 0x1e640468c90829f 0xd84067804f025a 0x23c0f78313015a) (w 0xb9c08f814f0006 0xe01a805d0262 0x9c046c3d3014d 0x25c69a8ae8804f))) (q (q (w 0x1bc032806d0222 0x33c0728026814f 0x29c34d80ad8426 0x4e417385a315aa) (w 0x53e098804f0006 0xd443a78caf0e55 0x318465789c482c3 0x19ac4e78059083e)) (q (w 0x1aec0a789f1002e 0xc0988019023e 0x4e4037806500da 0xb1c024400385ce) (w 0x37406c80db05ba 0x4b42d5868b15aa 0x16dc44285a30fae 0x21fc3f5811f06d2)))) (q (q (q (w 0x211c15b886d0f46 0xc01a40179106 0x55408f80468007 0x17401081eb03d2) (w 0x95c01340358006 0x13c00b8153019e 0x4c42d1869b0b76 0x2b4053402785ce)) (q (w 0x168c34d8ad5004e 0x4c402785bb002e 0x7c46f0401785ce 0x2c43358059038a) (w 0x4c4125811f0d76 0x640018035002e 0x2fc037806500da 0x47c4528024802f))) (q (q (w 0x1dd4436888d108e 0x2fc088806d002e 0xc050803505ce 0x9541c54003817a) (w 0x1bc35b401780fa 0x332c0a9821302ce 0xf1c1d78a3f019e 0xb9c0a483690942)) (q (w 0x1a6c02780a10266 0x47c2d388e90b46 0x27c40a880030262 0x23c1f281d08033) (w 0x17401081551446 0x864f882e7023e 0x164044812f00f5 0x354635808f081e)))))) (q (q (q (q (q (w 0x4c4050813302aa 0x6601080190006 0x25c35b8c731385 0x1940888003038a) (w 0x2842df402580de 0x168c56a80250262 0xb9c08f80210006 0x12a001c01900da)) (q (w 0x1ef200bc003002e 0x349c6c18d2d037a 0x660ca8dd31a7a 0x290400c81c30cd5) (w 0x9544f882e70b4e 0x17403781310142 0xe001811f0d76 0x5a00cc651012d))) (q (q (w 0x1faa001c0bd0006 0x37ac0da40178276 0xe1cf80028043 0x5fc07e82351b81) (w 0x9e04e83b2804b 0xd609280b703b5 0x252023c1710095 0x1260aa81530052)) (q (w 0x59203dc2cf0021 0x35c025822502fe 0x20e041815480fb 0x29da047c0f50df5) (w 0x2e8406b409d8fa2 0x1403e40a1950a 0x1bc02e807a800b 0xf4c0b0407b81ea)))) (q (q (q (w 0xeb40358651023a 0x168c35a8ad503c6 0x1f60b8807880d7 0x2fc037806502e6) (w 0x29c5c18080814f 0x2f401a818c815b 0x10c42878c36806b 0x441df82af06c2)) (q (w 0x323c0f18715078e 0x2e0c0568035139e 0x1ec07a85a315aa 0x1b408880bd0006) (w 0x29c05f805d00de 0x31840fc83ee8023 0x2343a74035995e 0x1aa03dc65110da))) (q (q (w 0x273c01a807b0aa2 0x29c00880af009e 0x2fc088805d00da 0xd62a98011817a) (w 0x28406b809d02e5 0x782035c289150a 0x1ee2cc864d0306 0x6c42878abf083d)) (q (w 0x44404b80451a6a 0x174037806d00ca 0x17401a808f0aae 0x4405e8003017e) (w 0x23e2ab8010811b 0x564038854d00f5 0x4d44eb80d71742 0x23c05e80030022))))) (q (q (q (q (w 0xc01a8135000a 0x13a002c011017a 0x273c08880bd0032 0x2bc002805d00da) (w 0xf4c2fd4019811a 0x21b443e87730e9e 0x23dc08b86510d62 0x17403689cf0032)) (q (w 0x2bc02780050222 0x1605e8011011a 0x19443b9815f0e55 0x1acc02240118136) (w 0x66037806d00ca 0x440ae8caf0e9d 0x194404b886d0ee6 0x44402e806d139e))) (q (q (w 0x2c04d80af017e 0x59c4954005800a 0x4603780650d6e 0xd6002840b015d) (w 0x2f412a83ff01d1 0x5c40be80e8808b 0x2f405f806f00ca 0x1940be825880f7)) (q (w 0x11405e80bf00de 0x174103840e811b 0x1401a8c6b011a 0x11405f806d00ba) (w 0xfbc02b80e8808b 0x11412980bd00f6 0x1a4c270858680af 0x7c1f781f918fa)))) (q (q (q (w 0xb4011802b021e 0x32bc0ab891100e2 0x15c259801101ca 0x2f40228253006a) (w 0x7e05f80050006 0x33448f8651009d 0x41424f8c6b0086 0x5f44958447017a)) (q (w 0xb0c47b8097018e 0x1b4037801f008a 0x2fc088806500ba 0x4440254005800a) (w 0x5bc073401f834a 0x3041b280c301ea 0x22aa011c05d06fa 0xae02e857b1612))) (q (q (w 0x150424c80cf007d 0x179407e853d0402 0xc0fc85950bce 0x3641ab402d800a) (w 0xfec076403588f2 0x22f436b8876807f 0x65a021c9ab110e 0x11602e810b010a)) (q (w 0x220a02bc3fd0231 0x1ee3aa88ad050a 0x236001842d01f9 0xf444186d710e5) (w 0x1504078403d915e 0x48c20384810252 0x23e28b83050a36 0x4a40b8808318c1))))))) (q (q (q (q (q (q (w 0x424052873901de 0x154c06a805d011e 0x2f405780050a92 0x8c0a5825c8107) (w 0x8c055408f800a 0x8c09340978aa6 0x3dc2df409d800a 0xab41a780008143)) (q (w 0x15242a9813718c2 0x9541dc40a5800a 0x20c0818c60814f 0x142a98549014a) (w 0x2960008c608107 0x45c35889cf0d46 0x186030888a8157 0x23c2a485530155))) (q (q (w 0x20c00280d50046 0x1d4401f88828047 0x2f4126804e807f 0x23e01f812b00ba) (w 0x2bc0278c8b0aa2 0x2f400180830046 0xab4512402381aa 0x7c64440ab869e)) (q (w 0x289200fc0ab03c6 0x19403782db1706 0x2942a58557017e 0x19fa052c5570a96) (w 0x271412788cb028e 0x2f402780af0176 0x734158812c8157 0xe5c651845506c2)))) (q (q (q (w 0x62402f85670ac2 0x12ac12186bd0c6e 0x221c26c80d901e6 0x1e8c4468775108e) (w 0x288c055875110fe 0x152c26380d500ba 0x1c0405780050aae 0x292427c8925022e)) (q (w 0x2f4052804f0afe 0x17e001802300d2 0x17c4e7801f0085 0x152c2ab80a5015e) (w 0x1e3200fc02301aa 0x17e2e085110c06 0x1402e806b0055 0xf6c08a837280d7))) (q (q (w 0x1cac38b85ab114a 0x29616e83510686 0x90c0238cc91429 0x34bc696804b010e) (w 0x32f465f814d014a 0x107c49283c703fa 0x2c403480bd09f2 0x1ac4e78113074e)) (q (w 0x63406a86bb00be 0x8c001801f000a 0x2942098844808f 0x323c65f8361029a) (w 0x269c1e38b8315ce 0xe9c2bf841f0022 0x273c03480470222 0x7c35d805f00d6))))) (q (q (q (q (w 0x11e00280d50046 0x17cc0678201006d 0x16ac08883610802 0x11c423886d03c6) (w 0x273c0018069017a 0x7c35d805f00d6 0x11e00280d50046 0x130c2c688d71c51)) (q (w 0x275c06f8acf0062 0x273c35d80690512 0xc6002813701aa 0xb3400a82291561) (w 0x44c20f835f078e 0x1aec0188065000a 0x1409b80d5139e 0x13a406880b2802b))) (q (q (w 0x1a4c2b2824300ea 0x1b64117892504da 0xa8446b84f90e5a 0x220c26c8001022e) (w 0x1d4443f888d1642 0x11c2a68137002a 0x2f402f806b139e 0x14001806901aa)) (q (w 0xc6011801f0d76 0x220c42380770a09 0x37a023c0bb0e5a 0x93c0fb8011001a) (w 0x1a406a8003008e 0x1401186bb0162 0x2f4018804f015e 0x5ac1224047803e)))) (q (q (q (w 0x2d9c10080cf006e 0xde4eb80df01ae 0x13e4492805d150a 0x1534001801f017a) (w 0xda02fc005008e 0x2f40028003026a 0x91406c8c4a806f 0x80402c824f0306)) (q (w 0xdc032806f0cd6 0x11c2a6805f0086 0x2bc02784f9124a 0x1400f86bb0062) (w 0x7e0018023017a 0x1a8c42380011759 0x273c0128d1c8063 0x1ac406a802b0062))) (q (q (w 0x1409b8003022e 0xde2a585570063 0x8fa015c0050055 0x7f404840439642) (w 0xb423082010086 0xc407f802b0146 0x13e449280d5017a 0x7c01b86bb0006)) (q (w 0x3882018c0050046 0x1ec10085411b5a 0x249404680d30b2a 0xdc35d800309f2) (w 0xc42a68023003e 0x540304043800a 0x4dc021813d007a 0xdc35d80310a9a)))))) (q (q (q (q (q (w 0x29b449280bd000a 0xc011801f09f2 0x1d4406c80e0802b 0x1ac401d88c90042) (w 0x3542a58557022e 0x2f402780af000a 0x23c00f80151916 0x54057804f1916)) (q (w 0x35405e8003003e 0x7e20e8078802b 0x13c02b803507fe 0x2f42a98549012e) (w 0x155c00d4021800a 0xa406f401b800a 0x140a9815514ca 0x22943a74023817a))) (q (q (w 0xa63a5875f0e7e 0x1a3401480d9003d 0x44400883ff049e 0x2bc02783fd0046) (w 0x2f42a585570036 0x1d5a00dc02101aa 0x33c06c8a1d0052 0xffc3358059003e)) (q (w 0x444032805d00de 0x2a94057804f0046 0x2f4010801b0d76 0x40200dc00501aa) (w 0x58a00fc0050056 0x7c09a840b18b2 0x6c00280c1013a 0x8606a80a0803f)))) (q (q (q (w 0x6e00d801f015e 0x2f415a4015802a 0x2f400a857c803f 0xc605e8ca68057) (w 0xd7c09b854d0ba1 0x1fac05880310e3e 0x1fe201ac0bd000a 0xac35d8035051a)) (q (w 0xcc3f4843d003e 0x1406a87670e8a 0x7e00a80bd0fd6 0x13c3fd83d31375) (w 0x1d143f5801f015e 0x2f406a80150ece 0xae0198100803f 0x2f4002801f0aae))) (q (q (w 0x22943f44033802a 0x8c3fd811100ba 0x1fcc3f28033015e 0x543b385510aae) (w 0xaa019c0bd01aa 0x2f400f8005002a 0xcbc62c808a8057 0x5405e80c10056)) (q (w 0xbdc4ac87f48057 0x1740eb87e906a6 0xc438f81f500ee 0xcc3f8800304aa) (w 0x2f43f2802b009e 0x2bc2df4031802a 0xd402e8022806b 0xac00f80d50062))))) (q (q (q (q (w 0x235c062850e8063 0x1fa43fa8111088e 0x15343f986bb0046 0x3543b3855307fa) (w 0x1fec019801f000a 0x2f400a802b015e 0x8400f40158062 0x560158015015e)) (q (w 0x21405a809f0be5 0x7e02e819702a6 0x154c00589cf0039 0x2bc04d800306ce) (w 0x5400f80d50016 0x20c2a88005017a 0x5401c801b0a92 0x14022401d817a))) (q (q (w 0x1bc200fc015017a 0x4440f1802907a6 0x273c0348557021a 0x2bc00280d50a96) (w 0x26c00e801f0016 0x4840034021802a 0x4d44eb81650032 0x35411b801d0006)) (q (w 0x4fa00cc015000a 0x37ec22f80d902ba 0x40c645803f0032 0x26c005800303ee) (w 0x8400f80bd0072 0x5400280d5046e 0x2f400a80390036 0x1640ba866a8017)))) (q (q (q (w 0x32c551867e802b 0x363a00cc093195e 0x4dc000891300fe 0x2c0448caf000a) (w 0x32bc5518d8e8003 0x5200dc00b0112 0x56002806500ba 0x54551801b1259)) (q (w 0x32bc04480010032 0x1cca000cc610016 0x1cdc07c872710de 0x16c031804a8033) (w 0x318200dc0af000a 0x7600580410a96 0x7e00580410101 0xfa40a080eb00b1))) (q (q (w 0x1654005837d0036 0x1e1a00dc0af000a 0x63400d80a3005a 0xc00e801f0d76) (w 0x2bc0058041017a 0x16403c401b800a 0x9447b83df0172 0xc00d85530a9a)) (q (w 0x3200dc00b000a 0x76002805b0236 0x140b880590251 0x1740a980e50112) (w 0x37a00ec01d0016 0x50c07d806902ce 0x7e40028caf0a92 0x25200fc00b0002)))))))) (q (q (q (q (q (w 0x244c03280ff000e 0x7e40028003122a 0x1405340218016 0x19240d281208047) (w 0x220c4238d3700ee 0x1ad400b84850e5a 0xc06a801b0b46 0x142a580bd009e)) (q (w 0x7400f80210046 0x2a00bc00103f2 0x51469b401b84a6 0x7e400f80170036) (w 0x1f2000c0d50002 0x22400bc13500b2 0x2c002800111ee 0x7dc11383b88003))) (q (q (w 0x14005800104a6 0xf0439a401b81ee 0x1cdc39e87270e56 0x12942a8857f1492) (w 0x24441298cb10986 0x3dc05784a116a2 0x400d82270112 0x32200ec00b000a)) (q (w 0x38a00fc01d017a 0x9940d4859b06ba 0x135c6d084471076 0x1e5c3b7884f1a52) (w 0xd4c42a884510ae 0x25cc52485990cbe 0x23541e381bb0afe 0xc0418b800309f2)))) (q (q (q (w 0x129426882010aa2 0x24441298cb10986 0x35405784a116a2 0x4113808901ee) (w 0x7c00e800b000a 0x122c5b685aa8043 0x22c4428834d088e 0x1ecc43b88bd0efe)) (q (w 0x7400f800f0042 0x13c2a884d10402 0x166432f85a315aa 0x2245a882531962) (w 0x13e446a83c70376 0xc5c48880bd0006 0x89c05784a10602 0x2c00280d501ee))) (q (q (w 0x6439d400f8002 0xc27c8a6d009e 0x6c48880bd044e 0x66007800b0002) (w 0x3c00c869319a1 0x13ac13c401d8006 0x330c32483b100a2 0x22a466a88510c7e)) (q (w 0x1a6c3458169003a 0xf1c0dd8a6d0b46 0xc0418b84f911aa 0x193407b815b0942) (w 0x13c00c8bfd0b32 0x244400780bd044e 0xc00580010036 0x1e5c0678488803b))))) (q (q (w 0x1d40398157109a 0x1a6c027807100ee 0x23541e381bb0b46 0x1284180831709f2) (w 0x193407b800f02b6 0x244405e82270b32 0xc00580010036 0x74064400f8032)) (q (w 0x3e05e8019001e 0x3400380150091 0x94c001800f03f2 0x400d82270112) (w 0x23dc00b40018016 0x1400580890002 0x1c2970003 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,194),(1,227),(8,1135035762783510662),(19,59489890163013391590610494728813535254),(23,9298276037813698322539),(37,1392794),(38,2332742054721878788405404268511246),(41,123159732002961),(42,123709488128120),(51,7748177509190992322582),(54,1286299),(76,124258908299378),(77,704545),(84,282280555386464868729455443995),(87,2072790),(92,139),(131,8855504637148823732339),(132,14698561738),(143,1925166),(152,1761326),(183,94018043199622),(235,463918595677175822),(242,10067517486),(244,10335952942),(354,1499214),(365,8855446074956612452486),(371,1695790),(391,463914197093638191),(494,1558296054712582170),(527,53332488683552),(563,14765547616),(581,12765628834750780792858),(636,420),(652,8121122904),(716,432),(721,428),(725,481935743771099215),(731,4243215057748501389391),(815,3547447),(828,104580384913433786791354394),(831,1080944184179867760),(841,56628540203022),(845,3514711),(890,1843289),(944,463919145969901590),(996,1558330689396105290),(1113,968354193495605302),(1247,13208413754460270542886),(1272,1974318),(1334,3449191),(1385,14497276099),(1386,3514715),(1391,107212048482320),(1690,67707889381477186628796509),(1740,113813011087375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2577735 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x2002c0090001 0xa440004007852a 0x2e00980008013 0x2006c2930001) (w 0x1e4c000400f853a 0x5641480008027 0x2e4002800b02dd 0x2e400582da802f)) (q (w 0x41c2f14019800a 0x1464033858d005e 0x2b4c2dd80cf078e 0x20cc40f8055078a) (w 0x4007823b0aa2 0x12a007c009000e 0x3c1d380af0022 0x209c00280170aa2))) (q (q (w 0x2c40d867f069e 0x3e05c8001000a 0x16ac21a834f08cd 0x1f8c40f809906d2) (w 0x20cc33f800f1166 0x424411881b0aa2 0x1c00180050002 0x3e00680b90016)) (q (w 0x207c02a830f137d 0x29b400c867f1036 0x3c417819109f2 0x2c05c80050002) (w 0x55c06780268023 0x4415b869300e2 0x197c2d1869b1036 0x20bc27c8a6d0b32)))) (q (q (q (w 0x16da008c001001e 0x1f8c40f80990dea 0x206c00c80111166 0x424411800f105e) (w 0xc00580050172 0xe0068001000e 0x33c08886790ec1 0x209c56f81e503d2)) (q (w 0x168c56a834f06a6 0x47c0988833103e 0x20bc08488230006 0x1440d867f001e) (w 0x3405c800b0002 0x2a420f4003800e 0x34d402685ab07ba 0x207c2a58053105e))) (q (q (w 0xd0c1a48ad50136 0xbdc2d1835115be 0x152441981091046 0x54413881b0006) (w 0x2c00280b90026 0x3e00680070002 0x460eb854b105d 0x42441182f7001e)) (q (w 0xc2a488331036 0x3e0068001000e 0x4440368d350915 0x208c007807102aa) (w 0x20cc2d18ad50212 0x2e440d80030a92 0x1c000800b000a 0x1a4c417400f801a))))) (q (q (q (w 0x400188b30a96 0x16002800b0172 0xbdc0028011103d 0x152441981091046) (w 0x1c00080031036 0x10d43e44005801a 0x14038849f02aa 0xbdc2d18ad5001e)) (q (w 0x20cc40d81091046 0x1c00080030a92 0xe00189f1001a 0x155c0014005865e) (w 0x1a4c16287e2800f 0x140008007105e 0x3400480031b32 0x417380028003))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h31 h40 h55 h59 h61 h79 h80 h94 h95 h96 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4053,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1235,Z2266,Z3325⟩,⟨⟨Z330,Z4134,Z330,Z330⟩,Z1510,Z2381,Z3661⟩,⟨Z574,Z1880,Z2707,Z3873⟩,⟨(R u82 Z912 82),Z2106,(R (R Z2959 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1282,(R Z2302 u61 61),Z3415⟩,⟨⟨(R u1 Z417 1),Z4150,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u98 Z1735 98),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3733⟩,⟨(R u79 Z645 79),(R u34 Z1922 34),Z2753,Z3902⟩,⟨(R u18 Z986 18),(R u98 Z2157 98),Z2991,Z3998⟩⟩,⟨⟨⟨Z185,Z4102,Z185,Z185⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2336,Z3515⟩,⟨⟨Z472,Z4166,Z472,Z472⟩,Z1769,(R u98 (R u82 Z2583 82) 98),Z3784⟩,⟨Z704,(R (R Z2006 u104 104) u111 111),Z2799,Z3921⟩,⟨Z1070,(R Z2220 u123 123),(R (R Z3093 u28 28) u59 59),Z4018⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4118,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1455,Z2361,Z3589⟩,⟨(R u79 Z539 79),(R u40 (R u34 Z1812 34) 40),(R Z2644 u123 123),Z3835⟩,⟨Z795,Z2064,Z2870,Z3941⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),Z2241,(R (R Z3224 u125 125) u128 128),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4057,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1247,Z2270,Z3331⟩,⟨⟨(R u79 Z335 79),Z4138,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u34 (R u1 Z1663 1) 34),(R u63 Z2394 63),Z3684⟩,⟨(R u92 Z594 92),Z1892,(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨Z922,Z2115,(R Z2963 u125 125),Z3982⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4089,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1288,Z2320,Z3432⟩,⟨⟨(R u1 Z424 1),Z4154,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u98 Z1740 98),Z2511,Z3739⟩,⟨Z650,(R u98 Z1949 98),Z2762,Z3907⟩,⟨Z1027,Z2179,Z2997,Z4004⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4106,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1393 u95 95) u123 123),Z2341,Z3540⟩,⟨Z497,Z1781,Z2598,Z3795⟩,⟨(R (R Z721 u80 80) u94 94),(R u40 Z2016 40),(R u127 (R u119 Z2834 119) 127),Z3927⟩,⟨(R u18 Z1083 18),Z2224,(R u92 Z3117 92),Z4023⟩⟩,⟨⟨⟨Z287,Z4122,Z287,Z287⟩,(R (R Z1471 u31 31) u61 61),Z2367,Z3595⟩,⟨(R u79 Z545 79),(R u98 Z1829 98),Z2654,Z3848⟩,⟨(R u18 (R u1 Z836 1) 18),Z2076,Z2912,Z3945⟩,⟨(R u119 (R u88 Z1165 88) 119),Z2250,(R (R Z3229 u94 94) u128 128),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4061,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1259,Z2274,Z3339⟩,⟨⟨(R u79 Z344 79),Z4142,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u98 (R u65 Z1689 65) 98),(R u40 Z2446 40),Z3704⟩,⟨Z618,Z1900,(R u119 Z2729 119),Z3884⟩,⟨Z935,(R u34 Z2125 34),Z2968,Z3986⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4093,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1311 u28 28),(R (R Z2326 u111 111) u125 125),Z3469⟩,⟨⟨(R u65 Z443 65),Z4158,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1751,Z2537,Z3758⟩,⟨(R u79 Z657 79),(R u40 Z1959 40),Z2781,Z3911⟩,⟨Z1039,(R Z2195 u59 59),Z3010,Z4008⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4110,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u92 Z1430 92),Z2345,Z3560⟩,⟨Z515,Z1794,(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u40 Z2020 40),(R u127 (R u119 Z2843 119) 127),Z3931⟩,⟨(R u82 Z1109 82),Z2229,Z3191,Z4027⟩⟩,⟨⟨⟨Z300,Z4126,Z300,Z300⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2371,Z3632⟩,⟨Z554,Z1852,Z2665,Z3859⟩,⟨(R u82 (R u65 Z862 65) 82),Z2086,(R (R Z2933 u59 59) u61 61),Z3950⟩,⟨(R u88 Z1211 88),Z2255,(R u63 Z3266 63),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4079,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1268,Z2294,Z3368⟩,⟨⟨(R u40 Z362 40),Z4146,(R u40 Z362 40),(R u40 Z362 40)⟩,(R u34 (R Z1729 u2 2) 34),Z2458,Z3721⟩,⟨Z627,(R u40 (R u34 Z1906 34) 40),(R u119 Z2739 119),Z3896⟩,⟨Z963,(R u98 Z2145 98),Z2977,Z3994⟩⟩,⟨⟨⟨Z159,Z4097,Z159,Z159⟩,(R u92 (R u82 Z1329 82) 92),Z2331,Z3495⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1764,(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨Z663,(R Z1984 u55 55),Z2788,Z3915⟩,⟨Z1058,Z2211,Z3017,Z4012⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4114,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u92 (R Z1444 u84 84) 92),Z2356,Z3575⟩,⟨Z522,(R u40 (R u34 Z1800 34) 40),(R u119 Z2632 119),Z3826⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u40 Z2028 40),(R u127 (R u119 Z2850 119) 127),Z3936⟩,⟨Z1129,Z2235,(R Z3199 u61 61),Z4031⟩⟩,⟨⟨⟨Z316,Z4130,Z316,Z316⟩,Z1506,Z2377,Z3639⟩,⟨Z558,Z1867,Z2681,Z3863⟩,⟨(R u18 (R Z900 u2 2) 18),Z2094,Z2946,Z3954⟩,⟨(R u96 (R u88 Z1223 88) 96),Z2259,(R u63 Z3272 63),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4054,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1236,Z2267,Z3326⟩,⟨⟨(R u79 Z331 79),Z4135,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1519,(R u63 Z2385 63),Z3670⟩,⟨(R Z588 u28 28),Z1881,Z2710,Z3874⟩,⟨(R u82 Z914 82),Z2109,(R (R Z2960 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4084,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1283,Z2307,Z3417⟩,⟨⟨(R u1 Z420 1),Z4151,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u98 Z1736 98),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3735⟩,⟨(R u79 Z646 79),(R u98 Z1936 98),Z2755,Z3904⟩,⟨(R (R Z995 u24 24) u28 28),(R u98 Z2160 98),Z2992,Z3999⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4103,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2337,Z3536⟩,⟨⟨(R Z484 u2 2),Z4167,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1777,(R u98 (R u82 Z2586 82) 98),Z3787⟩,⟨Z706,(R u40 Z2013 40),Z2800,Z3922⟩,⟨Z1072,(R (R Z2221 u111 111) u123 123),(R (R Z3094 u28 28) u59 59),Z4020⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4119,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1464,Z2363,Z3591⟩,⟨Z542,(R u34 Z1815 34),Z2647,Z3837⟩,⟨(R (R Z801 u15 15) u32 32),Z2065,(R u40 Z2871 40),Z3942⟩,⟨(R (R Z1155 u31 31) u55 55),Z2242,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4058,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1248,Z2271,Z3333⟩,⟨⟨(R u79 Z340 79),Z4139,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u34 (R u1 Z1666 1) 34),(R u63 Z2396 63),Z3686⟩,⟨(R u92 Z601 92),Z1893,(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨Z924,Z2116,(R (R Z2964 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4090,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1293 18),(R (R Z2323 u111 111) u125 125),Z3433⟩,⟨⟨(R u1 Z426 1),Z4155,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u98 Z1742 98),Z2512,Z3741⟩,⟨Z652,(R u98 Z1950 98),Z2767,Z3908⟩,⟨Z1032,Z2181,Z2998,Z4005⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4107,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 (R u92 Z1421 92) 96),Z2342,Z3542⟩,⟨(R Z509 u66 66),Z1789,Z2604,Z3799⟩,⟨(R (R Z723 u80 80) u94 94),(R u40 Z2017 40),(R u127 (R u119 Z2837 119) 127),Z3928⟩,⟨(R u18 Z1093 18),Z2226,(R (R Z3118 u123 123) u128 128),Z4024⟩⟩,⟨⟨⟨Z288,Z4123,Z288,Z288⟩,(R (R Z1473 u31 31) u61 61),Z2368,Z3596⟩,⟨Z547,(R u98 Z1839 98),Z2655,Z3849⟩,⟨(R u18 (R u1 Z838 1) 18),Z2077,Z2920,Z3947⟩,⟨(R u119 Z1171 119),Z2252,(R u63 Z3235 63),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4062,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1260,Z2275,Z3341⟩,⟨⟨(R u79 Z346 79),Z4143,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u98 (R u65 Z1692 65) 98),Z2448,Z3716⟩,⟨Z624,Z1901,(R u119 Z2730 119),Z3885⟩,⟨Z936,(R u34 Z2126 34),Z2969,Z3990⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4094,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 (R u82 Z1316 82) 92),(R (R Z2328 u111 111) u125 125),Z3471⟩,⟨⟨(R u65 Z446 65),Z4159,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1752,Z2538,Z3760⟩,⟨(R u79 Z658 79),(R u40 Z1962 40),Z2782,Z3912⟩,⟨Z1043,(R Z2196 u59 59),Z3013,Z4009⟩⟩,⟨⟨⟨Z218,Z4111,Z218,Z218⟩,(R u96 (R u92 Z1432 92) 96),Z2348,Z3564⟩,⟨Z516,Z1795,(R (R Z2620 u55 55) u59 59),Z3813⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u40 Z2021 40),(R u127 (R u119 Z2846 119) 127),Z3933⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2230,Z3194,Z4028⟩⟩,⟨⟨⟨Z303,Z4127,Z303,Z303⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2374,Z3633⟩,⟨(R u79 Z555 79),Z1854,Z2666,Z3860⟩,⟨(R u82 (R u65 Z864 65) 82),Z2088,(R (R Z2934 u59 59) u61 61),Z3951⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2256,(R u63 Z3267 63),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4080,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1274,(R Z2297 u61 61),Z3380⟩,⟨⟨(R u88 Z382 88),Z4147,(R u88 Z382 88),(R u88 Z382 88)⟩,(R u98 Z1730 98),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3722⟩,⟨Z628,(R u34 Z1910 34),(R u119 Z2742 119),Z3899⟩,⟨(R Z964 u84 84),(R u98 Z2148 98),Z2978,Z3995⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4098,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1341,Z2332,Z3496⟩,⟨⟨(R u65 Z452 65),Z4163,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1765,(R u34 (R u18 Z2560 18) 34),Z3771⟩,⟨Z664,Z1997,Z2789,Z3916⟩,⟨Z1063,(R (R Z2217 u111 111) u123 123),Z3071,Z4014⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4115,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1447,Z2357,Z3577⟩,⟨Z528,(R u34 Z1802 34),(R u119 Z2633 119),Z3828⟩,⟨Z788,(R u40 Z2029 40),(R u127 (R u119 Z2852 119) 127),Z3937⟩,⟨Z1141,Z2236,(R Z3200 u61 61),Z4032⟩⟩,⟨⟨⟨Z319,Z4131,Z319,Z319⟩,Z1507,Z2378,Z3641⟩,⟨Z562,Z1872,(R Z2696 u84 84),Z3864⟩,⟨(R u82 Z902 82),Z2096,Z2947,Z3955⟩,⟨(R u88 Z1224 88),Z2261,Z3317,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1239,Z2268,Z3327⟩,⟨⟨Z333,Z4136,Z333,Z333⟩,Z1520,(R u63 Z2388 63),Z3682⟩,⟨(R Z589 u28 28),Z1886,Z2719,Z3875⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z2112,(R (R Z2961 u123 123) u125 125),Z3960⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4085,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1285,Z2309,Z3418⟩,⟨⟨(R u1 Z421 1),Z4152,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u98 Z1737 98),Z2488,Z3737⟩,⟨(R u79 Z647 79),(R u98 Z1937 98),Z2757,Z3905⟩,⟨Z1023,(R u98 Z2161 98),Z2994,Z4000⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4104,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R (R Z1367 u31 31) u59 59),Z2338,Z3538⟩,⟨Z486,Z1779,(R u98 (R u82 Z2587 82) 98),Z3789⟩,⟨(R (R Z718 u80 80) u94 94),(R u40 Z2014 40),Z2802,Z3923⟩,⟨Z1075,(R (R Z2222 u111 111) u123 123),(R (R Z3096 u28 28) u59 59),Z4021⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4120,(R Z273 u2 2),(R Z273 u2 2)⟩,(R (R Z1469 u31 31) u61 61),Z2364,Z3593⟩,⟨(R u79 Z543 79),(R u98 Z1827 98),Z2652,Z3840⟩,⟨Z830,Z2067,(R (R Z2881 u24 24) u55 55),Z3943⟩,⟨(R u88 Z1158 88),Z2243,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4059,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1251,Z2272,Z3335⟩,⟨⟨(R u79 Z341 79),Z4140,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u34 (R u1 Z1668 1) 34),(R u63 Z2399 63),Z3697⟩,⟨(R u92 Z607 92),Z1894,(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨Z926,(R u34 Z2119 34),Z2965,Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4091,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1297 18),(R Z2324 u111 111),Z3437⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u98 (R Z1745 u66 66) 98),Z2513,Z3745⟩,⟨Z654,(R Z1955 u104 104),Z2768,Z3909⟩,⟨Z1037,(R Z2191 u59 59),Z3003,Z4006⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4108,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u96 (R u92 Z1426 92) 96),Z2343,Z3543⟩,⟨(R Z510 u66 66),Z1790,(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨(R u79 Z761 79),(R u40 Z2018 40),(R u127 (R u119 Z2840 119) 127),Z3929⟩,⟨(R u18 Z1094 18),Z2227,Z3177,Z4025⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4124,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1490,Z2369,Z3613⟩,⟨(R u79 Z550 79),(R u98 Z1840 98),Z2656,Z3854⟩,⟨(R u18 (R u1 Z840 1) 18),Z2080,Z2922,Z3948⟩,⟨(R u119 Z1174 119),Z2253,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4063,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1262,Z2276,Z3352⟩,⟨⟨Z349,Z4144,Z349,Z349⟩,(R u98 (R u65 Z1694 65) 98),(R u40 Z2450 40),Z3718⟩,⟨Z625,Z1903,Z2733,Z3886⟩,⟨Z937,(R u34 Z2131 34),Z2971,Z3992⟩⟩,⟨⟨⟨Z146,Z4095,Z146,Z146⟩,(R u82 Z1323 82),Z2329,Z3488⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1754,Z2539,Z3762⟩,⟨(R u79 Z659 79),(R u40 Z1965 40),Z2783,Z3913⟩,⟨Z1051,Z2200,Z3015,Z4010⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4112,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 (R u92 Z1433 92) 96),Z2349,Z3572⟩,⟨Z520,Z1796,(R u119 Z2621 119),Z3816⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u40 Z2025 40),(R u127 (R u119 Z2847 119) 127),Z3934⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2231,Z3196,Z4029⟩⟩,⟨⟨⟨Z306,Z4128,Z306,Z306⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2375,Z3635⟩,⟨(R u79 Z556 79),Z1860,Z2673,Z3861⟩,⟨(R u82 (R u65 Z866 65) 82),Z2089,(R (R Z2935 u59 59) u61 61),Z3952⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2257,(R u63 Z3269 63),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4081,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1277,(R Z2299 u61 61),Z3384⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4148,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u98 Z1731 98),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3724⟩,⟨Z637,(R u40 (R u34 Z1916 34) 40),Z2745,Z3900⟩,⟨(R Z966 u84 84),(R u98 Z2151 98),Z2989,Z3996⟩⟩,⟨⟨⟨Z174,Z4100,Z174,Z174⟩,Z1355,Z2333,Z3498⟩,⟨⟨Z460,Z4164,Z460,Z460⟩,Z1766,(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨Z669,(R u119 Z2000 119),Z2793,Z3917⟩,⟨Z1064,(R Z2218 u111 111),Z3082,Z4016⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4116,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1452,Z2358,Z3578⟩,⟨Z532,(R u40 (R u34 Z1810 34) 40),Z2636,Z3829⟩,⟨Z790,(R u40 Z2030 40),(R u119 Z2855 119),Z3938⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2239,(R Z3201 u61 61),Z4033⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4132,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1508,Z2379,Z3644⟩,⟨Z565,Z1874,(R Z2699 u84 84),Z3866⟩,⟨(R u82 Z903 82),Z2102,Z2948,Z3956⟩,⟨(R u96 (R u88 Z1228 88) 96),Z2262,Z3318,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1242,Z2269,Z3328⟩,⟨⟨(R u79 Z334 79),Z4137,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1659,(R u63 Z2390 63),Z3683⟩,⟨(R Z590 u28 28),Z1887,(R (R Z2721 u55 55) u61 61),Z3879⟩,⟨Z917,Z2114,(R Z2962 u123 123),Z3981⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1286,Z2311,Z3422⟩,⟨⟨(R u1 Z423 1),Z4153,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u98 Z1739 98),Z2499,Z3738⟩,⟨(R u79 Z648 79),(R u98 Z1948 98),Z2761,Z3906⟩,⟨Z1025,Z2170,Z2995,Z4003⟩⟩,⟨⟨⟨Z194,Z4105,Z194,Z194⟩,(R u92 Z1370 92),Z2339,Z3539⟩,⟨Z491,Z1780,Z2594,Z3791⟩,⟨(R (R Z720 u80 80) u94 94),(R u40 Z2015 40),Z2805,Z3924⟩,⟨Z1076,Z2223,(R u92 Z3113 92),Z4022⟩⟩,⟨⟨⟨Z275,Z4121,Z275,Z275⟩,(R (R Z1470 u31 31) u61 61),Z2365,Z3594⟩,⟨(R u79 Z544 79),(R u98 Z1828 98),Z2653,Z3847⟩,⟨(R u18 (R u1 Z833 1) 18),Z2070,(R u119 (R u88 Z2889 88) 119),Z3944⟩,⟨(R u88 Z1161 88),Z2249,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4060,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1254,Z2273,Z3337⟩,⟨⟨(R u79 Z343 79),Z4141,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u34 (R u1 Z1669 1) 34),Z2435,Z3703⟩,⟨(R Z613 u80 80),Z1898,(R u119 Z2727 119),Z3883⟩,⟨Z934,(R u34 Z2122 34),Z2966,Z3985⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4092,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3439⟩,⟨⟨(R u65 Z437 65),Z4157,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1746,Z2525,Z3756⟩,⟨(R u79 Z656 79),Z1958,Z2779,Z3910⟩,⟨Z1038,(R Z2193 u59 59),Z3004,Z4007⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4109,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 (R u92 Z1427 92) 96),Z2344,Z3553⟩,⟨Z512,Z1792,(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u40 Z2019 40),(R u127 (R u119 Z2841 119) 127),Z3930⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2228,Z3188,Z4026⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4125,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1494 u94 94) u95 95),Z2370,Z3620⟩,⟨(R u79 Z551 79),(R u98 Z1841 98),Z2664,Z3858⟩,⟨(R u82 (R u65 Z859 65) 82),Z2083,Z2932,Z3949⟩,⟨(R u96 (R u88 Z1210 88) 96),Z2254,(R u63 Z3265 63),Z4043⟩⟩⟩,⟨⟨⟨⟨Z88,Z4064,Z88,Z88⟩,Z1265,Z2281,Z3353⟩,⟨⟨Z353,Z4145,Z353,Z353⟩,(R u98 (R u65 Z1695 65) 98),(R u40 Z2453 40),Z3719⟩,⟨Z626,Z1905,(R u119 Z2738 119),Z3895⟩,⟨Z941,(R u34 Z2134 34),Z2972,Z3993⟩⟩,⟨⟨⟨Z158,Z4096,Z158,Z158⟩,(R u92 (R u82 Z1328 82) 92),Z2330,Z3491⟩,⟨⟨(R u65 Z449 65),Z4161,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1763,(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨(R u79 Z660 79),Z1971,Z2787,Z3914⟩,⟨Z1057,Z2205,Z3016,Z4011⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4113,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 (R u92 Z1439 92) 96),Z2354,Z3574⟩,⟨Z521,Z1799,Z2623,Z3823⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u40 Z2027 40),(R u127 (R u119 Z2849 119) 127),Z3935⟩,⟨(R u82 Z1121 82),Z2233,(R Z3198 u61 61),Z4030⟩⟩,⟨⟨⟨Z310,Z4129,Z310,Z310⟩,(R (R Z1499 u95 95) u125 125),Z2376,Z3637⟩,⟨(R u79 Z557 79),Z1866,Z2678,Z3862⟩,⟨(R u18 Z890 18),Z2093,(R (R Z2938 u59 59) u61 61),Z3953⟩,⟨(R u96 (R u88 Z1222 88) 96),Z2258,(R u63 Z3270 63),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4082,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1280,(R Z2300 u61 61),Z3412⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,(R u98 Z1732 98),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3725⟩,⟨Z638,(R u40 (R u34 Z1917 34) 40),(R Z2751 u125 125),Z3901⟩,⟨(R u18 Z974 18),(R u98 Z2154 98),Z2990,Z3997⟩⟩,⟨⟨⟨Z176,Z4101,Z176,Z176⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2335,Z3506⟩,⟨⟨Z471,Z4165,Z471,Z471⟩,Z1768,(R u98 (R u82 Z2577 82) 98),Z3774⟩,⟨Z671,(R u119 Z2003 119),Z2794,Z3918⟩,⟨Z1069,(R (R Z2219 u111 111) u123 123),(R Z3092 u59 59),Z4017⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4117,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1453,Z2359,Z3579⟩,⟨(R Z533 u15 15),(R u40 (R u34 Z1811 34) 40),(R u119 Z2639 119),Z3830⟩,⟨Z792,(R u40 Z2031 40),Z2859,Z3939⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),Z2240,Z3220,Z4034⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4133,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1509,Z2380,Z3649⟩,⟨Z572,Z1875,Z2700,Z3868⟩,⟨(R u82 Z910 82),Z2103,Z2958,Z3957⟩,⟨(R u88 (R Z1231 u84 84) 88),Z2265,Z3319,Z4052⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
