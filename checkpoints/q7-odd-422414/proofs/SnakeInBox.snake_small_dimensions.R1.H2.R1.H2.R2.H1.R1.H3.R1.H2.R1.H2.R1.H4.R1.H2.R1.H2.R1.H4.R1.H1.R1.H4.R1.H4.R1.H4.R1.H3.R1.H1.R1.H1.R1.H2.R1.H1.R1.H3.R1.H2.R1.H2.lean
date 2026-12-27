import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (lf 548871) (lf 581699) (lf 827491) (lf 3309933)) (node (lf 1204243) (lf 1053962173263995018) (lf 132507057873069) (lf 113260167282716)) (node (lf 1286289) (lf 63228026200147) (lf 1711438234393477180) (lf 13825065018)) (node (lf 11611234445) (lf 12765570287955625001034) (lf 3178809) (lf 11611234445))) (node (node (lf 79187223900077411688054791) (lf 6912811079) (lf 127558852591782) (lf 3424633)) (node (lf 117108257235091) (lf 44535523139655) (lf 16175136976) (lf 15033171998)) (node (lf 1417385) (lf 6241853525) (lf 3350935) (lf 13825253454)) (node (lf 1466419) (lf 6510321755) (lf 3342663) (lf 1466419))) (node (node (lf 5033517067) (lf 5973352521) (lf 136904835915977) (lf 83572547584016)) (node (lf 1269787) (lf 44535523155985) (lf 133605831098546) (lf 1876003)) (node (lf 127004935774343) (lf 6376022039) (lf 3391773) (lf 131956428636256)) (node (lf 3557187605) (lf 123709890863261) (lf 3473751) (lf 3557187605))) (node (node (lf 25840603766799) (lf 50033081278475) (lf 130307900334283) (lf 133050571571216)) (node (lf 51129237069837) (lf 114912858284177) (lf 13872528070710125199448) (lf 15704342574)) (node (lf 58827831894059) (lf 66526963769417) (lf 3326251) (lf 136354877866086)) (node (lf 66524279136297) (lf 12987084341976450695248) (lf 3162467) (lf 66524279136297)))) (node (node (node (lf 1335431) (lf 598083) (lf 1876195) (lf 3457393)) (node (lf 3422773267) (lf 7315497035) (lf 1067481769849749676) (lf 128653330300956)) (node (lf 15100747921) (lf 63228026183699) (lf 1056889) (lf 1876026)) (node (lf 26941189316623) (lf 121510733439179) (lf 3440955) (lf 26941189316623))) (node (node (lf 11208417415) (lf 6912794631) (lf 62129454243913) (lf 3187075)) (node (lf 2080579607) (lf 12322848423588720590862) (lf 64329148424243) (lf 15704342558)) (node (lf 1876141) (lf 14832804051) (lf 3514795) (lf 133054732320846)) (node (lf 32439284424723) (lf 6241869853) (lf 3359055) (lf 32439284424723))) (node (node (lf 11476787339) (lf 14027399367) (lf 132506789159081) (lf 10939924496)) (node (lf 32437539397643) (lf 53331750412305) (lf 7852679221) (lf 16241680498)) (node (lf 3825541159) (lf 1540282755513368598) (lf 3473695) (lf 15436914790)) (node (lf 93091568025198314593337364) (lf 6510338127) (lf 3391835) (lf 93091568025198314593337364))) (node (node (lf 43432789794827) (lf 99740291179273090748661770) (lf 129758144315562) (lf 10200989720)) (node (lf 10537361557) (lf 132506252353741) (lf 136905641238745) (lf 475190)) (node (lf 90068884478223274941366282) (lf 136903762026649) (lf 3457327) (lf 133057014022256)) (node (lf 33539064487963) (lf 15101272273) (lf 3408231) (lf 33539064487963)))) (node (node (node (lf 89070240874630) (lf 1679561) (lf 1892455) (lf 3359091)) (node (lf 14161191059) (lf 14832738507) (lf 13577380161132188991568) (lf 286750)) (node (lf 352291) (lf 133604958691475) (lf 8658034785) (lf 16241279034)) (node (lf 1360113478899384334) (lf 990912328639266970) (lf 3547567) (lf 1360113478899384334))) (node (node (lf 40133852274697) (lf 127007083520135) (lf 66528037642313) (lf 3416479)) (node (lf 2080563207) (lf 114363102478534) (lf 1666395641519685682) (lf 376867)) (node (lf 30239724216359) (lf 16443482325) (lf 3211529) (lf 126458467762266)) (node (lf 92487031301390908245950482) (lf 6241820701) (lf 3490127) (lf 92487031301390908245950482))) (node (node (lf 13624500363) (lf 14564335817) (lf 9150666052578913616040) (lf 9664225296)) (node (lf 32437673615371) (lf 62128917192777) (lf 136905641320661) (lf 475182)) (node (lf 7046832169) (lf 8120901717) (lf 3227941) (lf 16108003440)) (node (lf 30239992635415) (lf 6376087583) (lf 3318163) (lf 30239992635415))) (node (node (lf 43433863667727) (lf 129207314784459) (lf 62129722712141) (lf 128653061865496)) (node (lf 10551960965571011592206) (lf 123709085524113) (lf 136905574121688) (lf 15033172022)) (node (lf 128654337392778) (lf 136903761928345) (lf 3326259) (lf 128654337392778)) (node (lf 1414163272303001626) (lf 106993846205060452603936802) (lf 3539303) (lf 1414163272303001626)))) (node (node (node (lf 2617368583) (lf 125358554317000) (lf 1612345298024710182) (lf 3309941)) (node (lf 14161436819) (lf 15906611405) (lf 132507057856721) (lf 475166)) (node (lf 1400995) (lf 1744981) (lf 3195139) (lf 16241279043)) (node (lf 26941189333009) (lf 120410617757850) (lf 3260741) (lf 26941189333009))) (node (node (lf 1812062219) (lf 126457260597382) (lf 108807751488355205353373736) (lf 3441023)) (node (lf 48929945346057) (lf 113813011087502) (lf 133605898215603) (lf 13825064995)) (node (lf 56628003266567) (lf 5973368903) (lf 3490065) (lf 15033213024)) (node (lf 133052920774802) (lf 123709890977949) (lf 3342675) (lf 133052920774802))) (node (node (lf 112711552966797) (lf 50033081294923) (lf 1630362445917470794) (lf 9664503824)) (node (lf 120407060603027) (lf 132505178595533) (lf 1103514964915290292) (lf 15033172014)) (node (lf 1400875) (lf 6510288921) (lf 3309863) (lf 16644874360)) (node (lf 1396146124410372118) (lf 1843297) (lf 3473761) (lf 1396146124410372118))) (node (node (lf 44533509398543) (lf 129206509461643) (lf 7584194637) (lf 10469228572)) (node (lf 10551960965571011592206) (lf 8855446076609772716176) (lf 7852499005) (lf 15704342582)) (node (lf 4094042157) (lf 1117012018828214424) (lf 3424567) (lf 4094042157)) (node (lf 4094124085) (lf 1053968771944571042) (lf 3359083) (lf 4094124085))))) (node (node (node (node (lf 9518817198302440800262) (lf 614467) (lf 860261) (lf 3285391)) (node (lf 1812127763) (lf 1679437) (lf 130307900154029) (lf 119857237147676)) (node (lf 15100780689) (lf 7718264915) (lf 1711431637323710524) (lf 14630469690)) (node (lf 15906218155) (lf 12765570287955625000986) (lf 3309881) (lf 15906218155))) (node (node (lf 11208302727) (lf 6912860231) (lf 127008761233574) (lf 3449251)) (node (lf 117108525703317) (lf 44535523106831) (lf 132506990739664) (lf 827422)) (node (lf 1482921) (lf 7852466261) (lf 3416479) (lf 15369617486)) (node (lf 32439284441139) (lf 53332555816989) (lf 3162443) (lf 32439284441139))) (node (node (lf 11476770955) (lf 7047094345) (lf 136904835915945) (lf 85771570872336)) (node (lf 32437673631771) (lf 53331750412361) (lf 2007157) (lf 15436374118)) (node (lf 92370185240710) (lf 5570617367) (lf 3359007) (lf 133055940280416)) (node (lf 7852171315) (lf 995415378645057692) (lf 3490135) (lf 7852171315))) (node (node (lf 43432789811215) (lf 58829174300683) (lf 130307900137643) (lf 136349106503696)) (node (lf 51131384569877) (lf 132506252353743) (lf 13872528070710125199416) (lf 16107044910)) (node (lf 58827026554891) (lf 66526963769369) (lf 3457325) (lf 131957099724906)) (node (lf 66524279136281) (lf 12987084341976450662480) (lf 3309923) (lf 66524279136281)))) (node (node (node (lf 1204363) (lf 630851) (lf 1908965) (lf 3482023)) (node (lf 5570256915) (lf 6241787981) (lf 1080994217999302828) (lf 131951865233436)) (node (lf 1843353) (lf 102158438020455122562727954) (lf 1056881) (lf 15435874362)) (node (lf 25841409253391) (lf 121510733439131) (lf 3506491) (lf 25841409253391))) (node (node (lf 13356032135) (lf 98531217785703672605851654) (lf 62129454243881) (lf 3219847)) (node (lf 3691192343) (lf 12322848423038629232654) (lf 63228563054643) (lf 16107044894)) (node (lf 1876149) (lf 16443416787) (lf 3547567) (lf 136353267253326)) (node (lf 63225878470707) (lf 6510321749) (lf 3408207) (lf 63225878470707))) (node (node (lf 13624270987) (lf 14564270279) (lf 136904835670185) (lf 9664053264)) (node (lf 50031738724379) (lf 62127843434513) (lf 8121131093) (lf 16643981347)) (node (lf 2751782921) (lf 1540282755110715414) (lf 3490079) (lf 15704342629)) (node (lf 12148170901) (lf 6510338079) (lf 3473755) (lf 12148170901))) (node (node (lf 43433863536651) (lf 99740291233316286277107722) (lf 129207784521898) (lf 10201022488)) (node (lf 990878240020267148) (lf 123709085556881) (lf 136905574121688) (lf 548918)) (node (lf 90068884532266470469812234) (lf 136904298930377) (lf 3506479) (lf 136355548954736)) (node (lf 33539064422427) (lf 123709823844560) (lf 3424615) (lf 33539064422427)))) (node (node (node (lf 1105927) (lf 1745097) (lf 1612345848116297798) (lf 3391859)) (node (lf 14161207443) (lf 15906480331) (lf 13577380161132188991536) (lf 1335326)) (node (lf 417827) (lf 133605361344659) (lf 8657969249) (lf 16643981370)) (node (lf 1360112928808026126) (lf 120960977617050) (lf 3178821) (lf 1360112928808026126))) (node (node (lf 9740205152083657170950) (lf 127007486173319) (lf 66528037642281) (lf 3359103)) (node (lf 3691241495) (lf 936862535504150670) (lf 1666395090623021106) (lf 1335342)) (node (lf 56628003282983) (lf 16443416725) (lf 3227913) (lf 131956025983066)) (node (lf 92487031319405306755432466) (lf 6241755165) (lf 3539279) (lf 92487031319405306755432466))) (node (node (lf 24740957921293) (lf 15638077641) (lf 1925227) (lf 113259361976336)) (node (lf 50029859659787) (lf 53331750363153) (lf 136905641320629) (lf 548910)) (node (lf 7046897705) (lf 5973385241) (lf 3260709) (lf 16241279077)) (node (lf 1396146674501828646) (lf 778319) (lf 3375457) (lf 1396146674501828646))) (node (node (lf 113809185431691) (lf 120410282221707) (lf 62129722712109) (lf 131951596797976)) (node (lf 1288081172555055126) (lf 132505178546321) (lf 16712007896) (lf 827446)) (node (lf 3288703019) (lf 1117015867454554312) (lf 3391797) (lf 3288703019)) (node (lf 1414163272302936090) (lf 106994141352965631956762658) (lf 3211625) (lf 1414163272302936090)))) (node (node (node (lf 4764852231) (lf 1630279) (lf 128108608643271) (lf 3342709)) (node (lf 15944596496403) (lf 15906480269) (lf 132506990739664) (lf 548894)) (node (lf 1466531) (lf 5973385299) (lf 3260675) (lf 16643981379)) (node (lf 62125695688745) (lf 1810525) (lf 3293509) (lf 62125695688745))) (node (node (lf 2885804043) (lf 1646665) (lf 136905372803303) (lf 3473791)) (node (lf 10330573028832560988180) (lf 1712209) (lf 134156727894226) (lf 14630469667)) (node (lf 56628540137479) (lf 5973368855) (lf 3522833) (lf 15369764960)) (node (lf 1482805) (lf 121510733455517) (lf 3359063) (lf 1482805))) (node (node (lf 918820095555379338) (lf 58829174317131) (lf 1630362445917470762) (lf 15369109520)) (node (lf 120407060603019) (lf 114912858316945) (lf 1117027413064843444) (lf 827438)) (node (lf 32438747504683) (lf 8120901705) (lf 3162411) (lf 128658296356966)) (node (lf 31339772813337) (lf 53332555800657) (lf 3490145) (lf 31339772813337))) (node (node (lf 10035389090457605750796) (lf 129207314768011) (lf 7584194605) (lf 10469359644)) (node (lf 10537345169) (lf 1728595) (lf 1711438234930479196) (lf 16107044918)) (node (lf 7315365933) (lf 1117015867454455960) (lf 3473719) (lf 7315365933)) (node (lf 33539064438813) (lf 1089997568963535010) (lf 3391851) (lf 33539064438813))))) (node (node (node (node (lf 1138823) (lf 680003) (lf 893029) (lf 3375473)) (node (lf 3422740499) (lf 5436448843) (lf 132507057627309) (lf 123155772080156)) (node (lf 1843357) (lf 6107586579) (lf 1056863) (lf 15033172026)) (node (lf 15906218125) (lf 12765570287955624935450) (lf 3359035) (lf 15906218125))) (node (node (lf 11208351879) (lf 5302181895) (lf 1908841) (lf 3506553)) (node (lf 17044108140563) (lf 12322848423588720623686) (lf 1990771) (lf 1875998)) (node (lf 1876137) (lf 7852499029) (lf 3449251) (lf 126457662455886)) (node (lf 63225610018867) (lf 6241869909) (lf 3244363) (lf 63225610018867))) (node (node (lf 13624254603) (lf 7047159881) (lf 136905372803273) (lf 9663922192)) (node (lf 50029859676187) (lf 62127843434569) (lf 8121131123) (lf 15704342563)) (node (lf 1384489) (lf 1540282755513466950) (lf 3408159) (lf 136354475212896)) (node (lf 4094107701) (lf 6510338139) (lf 3539287) (lf 4094107701))) (node (node (lf 43433863553039) (lf 58829979607051) (lf 129758144512202) (lf 10200793112)) (node (lf 10478164998020038606868) (lf 123709085573265) (lf 13872528070710125068344) (lf 16241279022)) (node (lf 58827831861259) (lf 136904298930389) (lf 3359023) (lf 133056611369066)) (node (lf 11511025036863824265240) (lf 15101305049) (lf 3342691) (lf 11511025036863824265240)))) (node (node (node (lf 1335435) (lf 696393) (lf 1941733) (lf 3506545)) (node (lf 5570453523) (lf 7315628109) (lf 1974385) (lf 133051376877596)) (node (lf 1843345) (lf 133605361361107) (lf 1056865) (lf 15704342586)) (node (lf 1360113478899417126) (lf 120410684874907) (lf 3522875) (lf 1360113478899417126))) (node (node (lf 13745036271623) (lf 127007486189767) (lf 66527500755017) (lf 3375485)) (node (lf 2080563219) (lf 114912858300615) (lf 1666395641519816786) (lf 16241279006)) (node (lf 1026919682631073954) (lf 14832836821) (lf 3383707) (lf 123159932829786)) (node (lf 63225610002451) (lf 6510321741) (lf 3440975) (lf 63225610002451))) (node (node (lf 11476885643) (lf 15638012103) (lf 8855486620552901755048) (lf 9664118800)) (node (lf 32437673615379) (lf 62128917192781) (lf 8121131061) (lf 16644333688)) (node (lf 7046766631) (lf 1777753) (lf 3522847) (lf 15705350250)) (node (lf 16443154611) (lf 778331) (lf 3490139) (lf 16443154611))) (node (node (lf 25840603750407) (lf 120410416455883) (lf 1941613) (lf 119856968712216)) (node (lf 17044242358287) (lf 132505178579089) (lf 16712106216) (lf 13825065014)) (node (lf 129204227498123) (lf 123709622395033) (lf 3522863) (lf 136355683172466)) (node (lf 32439015923739) (lf 1859683) (lf 3457383) (lf 32439015923739)))) (node (node (node (lf 2617319431) (lf 1876169) (lf 1612345848116297766) (lf 3424627)) (node (lf 12013756563) (lf 14832771277) (lf 13577380161132188794928) (lf 376862)) (node (lf 811043) (lf 119860996235410) (lf 3162371) (lf 1876035)) (node (lf 26941189365777) (lf 120960977551514) (lf 3195205) (lf 26941189365777))) (node (node (lf 1138699) (lf 113263121064070) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 3691175943) (lf 114363102478478) (lf 134706483716307) (lf 442403)) (node (lf 30239724199943) (lf 9003002018649834406036) (lf 3244301) (lf 133055537627226)) (node (lf 98968060313746) (lf 123709890978005) (lf 3162451) (lf 98968060313746))) (node (node (lf 9887797121271134789642) (lf 15638143177) (lf 59930565173323) (lf 119856431841296)) (node (lf 50031738740763) (lf 62128917192721) (lf 134706483601589) (lf 13825065006)) (node (lf 7046766601) (lf 6510288969) (lf 3309861) (lf 16242221170)) (node (lf 1396146674501828630) (lf 778271) (lf 3408225) (lf 1396146674501828630))) (node (node (lf 113809185431687) (lf 129207314800843) (lf 7315742797) (lf 133051108442136)) (node (lf 1288081172555055118) (lf 132506252353681) (lf 8658001981) (lf 1876022)) (node (lf 3020251149) (lf 1008925627771322520) (lf 3359031) (lf 3020251149)) (node (lf 1414162721943142426) (lf 106994141370980030466244642) (lf 3309929) (lf 1414162721943142426)))) (node (node (node (lf 2617434119) (lf 5302198343) (lf 127558852821190) (lf 3252619)) (node (lf 29139004497941) (lf 8707854109071898132620) (lf 16175169768) (lf 13825064990)) (node (lf 1859747) (lf 6241820755) (lf 3293443) (lf 119860592590926)) (node (lf 62125695688721) (lf 53332555817045) (lf 3342661) (lf 62125695688721))) (node (node (lf 5033287691) (lf 5436416071) (lf 132506789404873) (lf 3506559)) (node (lf 10330573028832560988168) (lf 53331750412365) (lf 134156727894194) (lf 15033172003)) (node (lf 88858040197222780681601030) (lf 6376071191) (lf 3375385) (lf 126458870415456)) (node (lf 3825639475) (lf 121510733389981) (lf 3408215) (lf 3825639475))) (node (node (lf 1171471) (lf 58829979623499) (lf 1630362445917274154) (lf 128652524994576)) (node (lf 85772310036618) (lf 123709085573321) (lf 2039929) (lf 1876014)) (node (lf 58827026571307) (lf 5973286937) (lf 3244331) (lf 131956831289446)) (node (lf 66524279136309) (lf 106390194929471084095537232) (lf 3514795) (lf 66524279136309))) (node (node (lf 10035389090457605750792) (lf 981897982156300426) (lf 110016382146554406048989228) (lf 10469425180)) (node (lf 1286297) (lf 6107603027) (lf 1711438234930479164) (lf 16241279030)) (node (lf 7315234829) (lf 1794139) (lf 3506487) (lf 7315234829)) (node (lf 4094124077) (lf 1089999767986790562) (lf 3457387) (lf 4094124077))))) (node (node (node (node (lf 1204359) (lf 811075) (lf 958565) (lf 3441009)) (node (lf 5570224147) (lf 6241755211) (lf 1080994218402152652) (lf 126454307012636)) (node (lf 1253521) (lf 7718199315) (lf 25636634718) (lf 827450)) (node (lf 129753983303820) (lf 12765570287405265141786) (lf 3391803) (lf 129753983303820))) (node (node (lf 13355835527) (lf 56630151012359) (lf 66528037642343) (lf 3539321)) (node (lf 30238650343447) (lf 12322848423588720623630) (lf 64329148555347) (lf 15435874334)) (node (lf 1482925) (lf 14564368595) (lf 3482023) (lf 131955220676686)) (node (lf 63225878454323) (lf 6241869901) (lf 3342667) (lf 63225878454323))) (node (node (lf 10403045515) (lf 5973286921) (lf 136905372803241) (lf 9663963152)) (node (lf 32437539397651) (lf 62128917192783) (lf 7852679253) (lf 16107044899)) (node (lf 3288670247) (lf 1540282755513466902) (lf 3440927) (lf 15435874405)) (node (lf 7852236853) (lf 794719) (lf 3359067) (lf 7852236853))) (node (node (lf 25840603750411) (lf 99739700883462732043010058) (lf 129758144512170) (lf 10200924184)) (node (lf 10478164998020038606860) (lf 132505178595473) (lf 13872528070709319761976) (lf 16643981358)) (node (lf 90067113590792198824411146) (lf 123709622493337) (lf 3440943) (lf 136355146301546)) (node (lf 11511308765289616048152) (lf 15101305041) (lf 3359079) (lf 11511308765289616048152)))) (node (node (node (lf 1335443) (lf 11953940565911115726914) (lf 2007269) (lf 3539313)) (node (lf 12013707411) (lf 14027432139) (lf 62129722695761) (lf 136349911810076)) (node (lf 319523) (lf 120410819158163) (lf 8658034801) (lf 16107044922)) (node (lf 1360113478899417102) (lf 120960977617098) (lf 3350935) (lf 1360113478899417102))) (node (node (lf 22541666230281) (lf 113812943986823) (lf 66527500754985) (lf 3391869)) (node (lf 3691175955) (lf 114912858267791) (lf 1666395641519816754) (lf 16643981342)) (node (lf 1368103) (lf 16443449557) (lf 3424519) (lf 14630559834)) (node (lf 92484965266054652776169490) (lf 6510321693) (lf 3457359) (lf 92484965266054652776169490))) (node (node (lf 13624369291) (lf 13490512009) (lf 9150634525732254580904) (lf 9664151568)) (node (lf 50029859659795) (lf 53331750395921) (lf 112434528969722038816768052) (lf 442414)) (node (lf 3825606697) (lf 6510288981) (lf 3178789) (lf 16107044965)) (node (lf 31339772698647) (lf 6376087631) (lf 3539291) (lf 31339772698647))) (node (node (lf 43432789794823) (lf 129206509478091) (lf 7584194667) (lf 123155503644696)) (node (lf 1288046537603203086) (lf 132506252353737) (lf 16712106200) (lf 14630469686)) (node (lf 94569476931722) (lf 136904298930329) (lf 3309875) (lf 94569476931722)) (node (lf 1414163272303001642) (lf 63229100089443) (lf 3506535) (lf 1414163272303001642)))) (node (node (node (lf 1543626759) (lf 1745101) (lf 1612345848116068390) (lf 3277173)) (node (lf 14161240211) (lf 15906513101) (lf 13577380161131920359472) (lf 442398)) (node (lf 1368227) (lf 133055135768722) (lf 3187075) (lf 15704342595)) (node (lf 62125695688749) (lf 990912328639266970) (lf 3227973) (lf 62125695688749))) (node (node (lf 1812045835) (lf 1035941177416278150) (lf 108807751456828358694338600) (lf 3408255)) (node (lf 1253401) (lf 114363102445710) (lf 134706483716275) (lf 1335350)) (node (lf 56628540203047) (lf 6376071251) (lf 3326221) (lf 136354072559706)) (node (lf 133052988022946) (lf 123709890977997) (lf 3277139) (lf 133052988022946))) (node (node (lf 112710479126669) (lf 1663051) (lf 59930564976683) (lf 123154966773776)) (node (lf 50031738707987) (lf 123709085573325) (lf 136905641074869) (lf 14630469678)) (node (lf 15637749927) (lf 8120967257) (lf 3326245) (lf 16643981413)) (node (lf 1396146674501730326) (lf 6375989279) (lf 3440993) (lf 1396146674501730326))) (node (node (lf 79174434898054) (lf 120410416439435) (lf 7315742765) (lf 136349643374616)) (node (lf 1288081172555022350) (lf 8855378520966094717072) (lf 7852630109) (lf 15435874358)) (node (lf 7315234859) (lf 1117015867454554264) (lf 3408183) (lf 7315234859)) (node (lf 33539064504349) (lf 133606435250403) (lf 3342697) (lf 33539064504349)))) (node (node (node (lf 4764917767) (lf 56630151028807) (lf 127558852821158) (lf 3375481)) (node (lf 46731190542357) (lf 1695823) (lf 16175169744) (lf 14630469662)) (node (lf 10773348927599370633250) (lf 7852433491) (lf 3326211) (lf 123159127523406)) (node (lf 62125695672337) (lf 53332555817037) (lf 3162439) (lf 62125695672337))) (node (node (lf 5033385995) (lf 7047028807) (lf 132506789404841) (lf 3539327)) (node (lf 972861642219094152) (lf 62127843434573) (lf 134156727763122) (lf 15033720928)) (node (lf 88859811084653856798556166) (lf 5973270551) (lf 3490073) (lf 128657893703776)) (node (lf 4094074931) (lf 123709890928797) (lf 3424599) (lf 4094074931))) (node (node (lf 17043571204107) (lf 58829979639883) (lf 1630361895557480490) (lf 131951059927056)) (node (lf 51129237069845) (lf 132505178595529) (lf 66528306077785) (lf 15435874350)) (node (lf 32438747488267) (lf 8120901657) (lf 3309867) (lf 133056342933606)) (node (lf 31339772715033) (lf 12987084341976450695256) (lf 3539297) (lf 31339772715033))) (node (node (lf 936828446616682632) (lf 1053955576194228362) (lf 132507057873101) (lf 10469457948)) (node (lf 15100780697) (lf 7718215763) (lf 1711438234930348092) (lf 16643981366)) (node (lf 90673421238059478307651596) (lf 50033349713947) (lf 3522871) (lf 90673421238059478307651596)) (node (lf 4094124061) (lf 1876069) (lf 3539307) (lf 4094124061))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbe32b819d0db1 0x1dc616383c90549 0xad23b9c2510431 0x63a3bac2b90492) (w 0x18d42f3477780c2 0x150e31a85428ef3 0x3ca2b3c6230acd 0x188c310477b81aa)) (q (w 0x188431186068efb 0x1dfe06a87048c0f 0x15923c0c3f70839 0x188c2eb45658c6a) (w 0x1e161f186210f07 0x1c2a3c3c42709c1 0x174a3c4c73101aa 0x18f4283478b8a86))) (q (q (w 0x152c3c7c5290f1b 0x141a3c9c0f70f23 0x187c3cac52d0c66 0x1e6631a861e8f2f) (w 0x141c2e986350c65 0x16123cec3e30f37 0xb5432245858c6a 0x17442aa479f8d56)) (q (w 0x1e86107811f0b36 0x17b23d1c79709c9 0x1e5c3c347a58a4e 0x15d63cc85748f4f) (w 0x11423d4c275071d 0xa3c3b947ab82ae 0x1ebe31a86048f5b 0xb6e16d82e10431)))) (q (q (q (w 0x3d43d8c52b0a99 0x14e62ee85388f67 0x4dc0c647b58c1a 0x1ee62b286048f6f) (w 0x1eee2b4860b0a91 0xf8a3dec21b0571 0x35407a47bf85aa 0x1f0e0b0818e8f83)) (q (w 0x179a3e2c2e5056d 0x124a2f3c4910f5e 0x11bc21384e70c0e 0xb6410c47af8a12) (w 0x3d211bc249046e 0x29c07b47c78f76 0x1a0413a86888f93 0x15a40c847cb8d06))) (q (q (w 0x1f3607b85490a4e 0x1eb23e7c2e30935 0x18c42ea47ad864e 0x13aa3e8c3e10c5e) (w 0x17742ed47d3888a 0x1f5e30585ae8fab 0x15e22d8c5dd0b61 0x1e2c1f047d98a4a)) (q (w 0x1f6e1e6869e8f17 0x1f7606c80db0021 0x161a3efc6350b8d 0x1f8e2a287e18c62) (w 0x423f2c7df0c59 0xb7410c46bf8d7e 0x18e428347e7876e 0x1fae29385688fd3))))) (q (q (q (q (w 0x1a723f6c2d70431 0x7c23f7c3d307aa 0x14a42be47f18342 0x16fa3f9c54b03ae) (w 0x1fde2a387f58c46 0x18d42dd47f98692 0x151a3fec61f0ff7 0x1adc00847ff8fb2)) (q (w 0x15a4305863a8d6f 0x20060c885698a0e 0x1bfa2b6c52b0ad9 0x174a401c6f106ae) (w 0xf841a488058ff6 0x2026318862e900f 0x3c2294c5290a95 0x164c107480b8ff2))) (q (q (w 0x47c2908556901b 0x155e13b83948a43 0x203e1ea83c70d41 0x2046204840f0979) (w 0x174a409c79b07c1 0x4240ac1910aca 0xfdc2334817812a 0x206e1e383e09033)) (q (w 0x20762e986350b51 0x105a40fc6310b91 0x1f5c2a448218bd6 0x2082412c2a91047) (w 0x14243a245258a4a 0x144435748218a1a 0x144c3a248278d42 0x159c2bc48298a1e)))) (q (q (q (w 0x15e628586728acf 0x1a5436a882501ed 0x20ae1ea86948ce7 0xadc158804b00ed) (w 0x20be1ea86a4905b 0x1a54418c7f901ed 0x16b631185ac9067 0x20d636a83d70d29)) (q (w 0xe3a3edc3d50fb5 0x109c20b483784ee 0x20ee1ea86ae9073 0x1aa241ec6b30021) (w 0x2106356883f87de 0x210e204840f0975 0x128211bc2370941 0x94c227484582ae))) (q (q (w 0x18f2423c49f093a 0x152e2a5863d8bba 0x20a43a085110ed5 0x102c20784ec9053) (w 0x212e12a84a09093 0x149c304484d84a2 0x213e1ab86e68a4f 0x214620682970915)) (q (w 0xbe6109821705f1 0xada2fcc6350bf1 0x5840f948538466 0x188c30a485583fe) (w 0x215e31a86108c2b 0x1cc242cc46d0939 0x18b2398c6ef026e 0x15da42dc4590bf2)))))) (q (q (q (q (q (w 0x161430f485d8c62 0x218615d82b690bf 0x64a431c40d0911 0x18a428a45678ace) (w 0x47c001854f10cb 0x21a60ae816310cf 0x184a435c4c50d5d 0xcf40ea486d8c62)) (q (w 0x148c30f857709ca 0x141430886130a5a 0x7542ba84e4867b 0xcf42588341066e) (w 0x5840c943378a0a 0x145c28a8002867b 0x145612482388683 0x139a28bc4c50961))) (q (q (w 0xad2291c1d70aea 0x1b9a28ac2b90a2a 0x862296c71302c2 0x14ac2c6457585be) (w 0x184626284fe8a57 0xfea309c1370831 0x18b21fdc11d0812 0x12c23545858b0a)) (q (w 0x131419b486f8092 0x182c2fe43378356 0x21c60d581f08bfb 0xc5a2fdc6310bf5) (w 0x14ac0f748738656 0x1ee63dc818e90eb 0x164c2dac6290b69 0x21e6212841290ef)))) (q (q (q (w 0x164c2d1c6290b45 0x1f9a43dc20f04ce 0xb8c1f547e7876a 0x21fe13a839890fb) (w 0x1252440c7fb0c09 0x188c2f5488388de 0x221e1db8394910b 0x862444c0470569)) (q (w 0xedc1c7488b876e 0x223e1968218911b 0xe4a3ccc7990b51 0xb8c24f48918522) (w 0x22561b582189127 0x222a42ec85d0b91 0xd7c272488b876a 0x226621284f2912f))) (q (q (w 0x216e282885b0a01 0x1fb244dc143083d 0xb8c15842dd85ba 0xc43285928fdb) (w 0xc40168865841e 0x2ec05e809f0136 0x68c0d488668137 0x22761778218813f)) (q (w 0xfe244fc3cd0dad 0x92c11a43f98812 0x18362ee860c9143 0xe4c451c3310975) (w 0x9d415848a5861a 0x88c36a82dd114f 0x86c36e83f70dbe 0x1b3c030864c9153))))) (q (q (q (q (w 0x224644883989157 0x22b61ea80a901e5 0x1e8a457c6310a89 0x1e6c1ef48b1898a) (w 0x22d640f86369167 0xe8445bc5070702 0x75245cc3c50a1a 0xc0c0d5838310ba)) (q (w 0x964130886490bb 0x94c12484209177 0x22fe1fb84ba917b 0x22b4460c7e303e5) (w 0x13c13f48c38186 0x3da13fc393071e 0x1222462c1d50ffe 0x11bc22c44898532))) (q (q (w 0x232621d84a0918f 0xd24465c80507c5 0x22be45785c8919b 0x2b4467c2fd10c9) (w 0x233a468c349068a 0x18ec28348cf860a 0x17b446ac60b11a7 0xdb41b382188bdb)) (q (w 0x236621284a091af 0x227244ac3651129 0x3141c2489d85d2 0x1e3c2e648db84be) (w 0x237606180f28f1f 0x109c1b1878509cd 0x237e1d083848f0b 0x238615b80251059)))) (q (q (q (w 0x3d2444c04f1111 0x169a2a5c5070a96 0xc134851f0b1e 0x183630685da91c7) (w 0x10a621482d10921 0x1344096848108a1 0x207415248e589aa 0x28c33d481d87c6)) (q (w 0x23a63c880f291cf 0x23ae153882301ed 0x752476c0630f25 0x23be07987ff8ffe) (w 0xf7a478c0ab0ccd 0x3ca3c1c5bf0f06 0x10fc20f47f98ff2 0x23d616183e291e7))) (q (q (w 0x23a247bc3a11165 0x3ac33d48f981aa 0x170a47dc4fb0752 0xd2431ec5070c7a) (w 0x18c42ea83de91fb 0x23fe1d084fb0c5e 0x22ca480c6370a0d 0x130c47f4903875e)) (q (w 0x18bc3188636920b 0x13ec484c507120f 0x16762ce820e9217 0x18d42e983a107bd) (w 0x243e06080f2921b 0x244636c884f1209 0x4b4245814111e5 0x1074015841e8283))))))) (q (q (q (q (q (q (w 0x13540a0812111ca 0x23ce10b83f70976 0x109c2f6c5ed0825 0xf82489c6df0dc6) (w 0x179c20949158576 0x245e1a688f68bcf 0x13ba48cc49909d5 0x13ba48bc4d1122e)) (q (w 0x245c36c491b86ca 0x23da48ec4d11236 0x248648e891f909e 0x1822491c0b301ed) (w 0x109c492c49111aa 0x248436c87ed0dc6 0xac415d891d0dce 0x1b7c236889f0472))) (q (q (w 0xd34277491d8dae 0xda447883489243 0x104c21284eb069a 0x18e431185bf0bd6) (w 0xf3c478c6cf0a0e 0x249e26886df0446 0x249a48dc91b0db1 0x249e26884bb07da)) (q (w 0x24a621382c70bcd 0x23f2495c5dd0b85 0x24b634a88fd8166 0x88c1e7892f8d9e) (w 0x141c48385009263 0x24c64278930920f 0x1b5411183cf1259 0x24ce36f86cf125b)))) (q (q (q (w 0x17b249ac6d7123a 0x109c0c1846b07da 0x85c36e86e30916 0xea447383348bdb) (w 0x42c33348e78736 0x24d449cc35f126f 0x249c49886d90dce 0x1b7c36b891d0daa)) (q (w 0x6d4005816e923b 0x18c0598672924f 0x42415d864b0d2a 0x18fa498c6d507d6) (w 0x24d628381f50a56 0x17ac27d84df0825 0x18e431a86230c5a 0x161428044df8c66))) (q (q (w 0x68436881ff03e2 0x1acc3ee867b0182 0xe3c1cd8331097e 0x1f76236891d0732) (w 0x118425d846d1209 0x1e9e3d386e2920b 0x233a48ec6df10fa 0xaac21683a7002e)) (q (w 0x138427d8349068a 0x187c31685bf0b5e 0x18ec31a86230c16 0x141c11186330c72) (w 0x247436a827d006a 0x1ac436989050db2 0x95c10b846d0db6 0x1b9c198832f0986))))) (q (q (q (q (w 0x12ec36b86df09a2 0x18b427d403588c2 0x19ec31983a90c6a 0x6141d3c0eb0a0e) (w 0x21f4008848b012a 0x11b436e86b304f2 0x24763188900920b 0x9f4022804f074d)) (q (w 0xd442786d9120a 0x85c23686d7113e 0xccc19784c30982 0x118425d84d10662) (w 0x9ec40b8392806b 0x12ec2608331006a 0xd63ee84610d66 0x109c3c386070921))) (q (q (w 0x15fa022c6df0dc6 0x75431f83a78b22 0x2ac0f1857f8a0e 0x86c15d82b08c0f) (w 0x11b443e85ed008a 0xcc419784c30dbe 0xac2022c4d10dce 0xf722f6c2b5004e)) (q (w 0x241615d87dd8f36 0x11636f80451259 0xb8c24581270369 0x1c36e86b30bda) (w 0x11425f8933125b 0x85c36788f70db2 0x11601a86d7113e 0x213c499c4d109dd)))) (q (q (q (w 0x24e4373493b869a 0x137c283493d89a2 0xd7c33389310736 0x1b5411184ef0dce) (w 0x12ec25f83ed125a 0x85c23686cf127a 0x1b641a686df006a 0x11644f80451276)) (q (w 0x130426a86b30369 0x11426fc4610976 0x372022c035000e 0x7c2496c007000a) (w 0xeec496493183fe 0x11401a8399071e 0xd601a800709be 0x226a022c2e30bd9))) (q (q (w 0x137e1fb812111ca 0x107411a887d1221 0x137c245812d087e 0x85c23686d7113e) (w 0x135435986dd11e6 0x12ec2688331065e 0x205a26fc03507ee 0x137c452838f009e)) (q (w 0x23cc25d84c10662 0x1b74359803507ee 0x1344286891a806b 0xd601a85090dce) (w 0x242a027c2c707c1 0x142c25d84df8986 0x174c49083dc902f 0x142c28386330c6a)))))) (q (q (q (q (q (w 0x17b411c48e58dc6 0x239437348f38562 0x1b5411182c71252 0x1b7c371850b11e6) (w 0xfb41d083c5096e 0x244426f84be9223 0xa5c149846d102e 0xf1423f86e30a16)) (q (w 0x1b7401a82190742 0x2446024816e902f 0x1a5248dc34d07d5 0x88c49749298152) (w 0x434325492f869a 0x124449ec2cb1277 0xf3c49783ea927f 0xa6414988f30daa))) (q (q (w 0x1b7c371850b052e 0x1b7401a821908fe 0x5ba40bc8170db2 0xe3c36b492f809a) (w 0xa6414988171283 0x205e36e80350432 0x130423581cd124d 0x120c40b83f70976)) (q (w 0x1acc01a82190526 0x144c26f40358dba 0x23cc36a82c711ca 0x140226fc6e308da) (w 0xe8426f47d18fa2 0x13ba26fc3c5052e 0x86419388178656 0x137e01a86dd09be)))) (q (q (q (w 0x88c24888810689 0xf8a440c513058e 0x1244304860b0bb2 0x220436a88f30576) (w 0x137c3738427109e 0xbec23686e30a26 0x1b641e286df006a 0xd1c059869489bf)) (q (w 0x174c36786350b76 0x14341e282bb07ba 0x24342dd45d98742 0x23cc36a8223068a) (w 0xcac277884f0bb2 0x11fc10c850d064e 0xd417d86dd09be 0x137e36c83c50dbe))) (q (q (w 0x174c277884f07bd 0xe841c085c70c6a 0x864193832b0a1a 0xf1426f82570526) (w 0x1b6401a82fb0dba 0xf1c465834489bf 0x24bc23545c7858e 0xa641ca86b3096a)) (q (w 0xc3410c82930906 0xd426f86d70dba 0x239605980f29197 0x171c1a688cb09dd) (w 0xa4c47986d50446 0x1b7c14b86e30a1a 0x86423f82fb0db2 0xd426f86d7061a))))) (q (q (q (q (w 0x23cc36a45c78dba 0x1b9c42784271102 0x11fc14b86e30b8e 0xc3410c83c70526) (w 0x1b7436c84df0dae 0x1b7c01a82fb08da 0xa6414b83ea89bf 0x86444a88168b8f)) (q (w 0x18f631e83449103 0x23cc36a88350446 0xa5c1f5850b069a 0x1b8c44082930532) (w 0x1b7401a84df05f6 0x24641f548cb8dbe 0x86444a832b0652 0xd436e88cb08fe))) (q (q (w 0x18a42c948cb89be 0xfd42c9c20f0bc2 0x1e1c20982c50996 0x181430f85ef0922) (w 0x16ec2e186350bba 0xb161118427068a 0xb2c2f183f50bcd 0x4242cd864b0ba2)) (q (w 0xd441af820f0cce 0x20d411182c506b6 0xa4c14b88f30daa 0x1b6c35886d30506) (w 0xbec2368453094a 0x109c28484df006a 0x1b7c46586e70dc6 0xc9c19483ea858b)))) (q (q (q (w 0x137c16286dd0432 0xaec49245c3806a 0x170c23686e3084e 0xb1410c830d113e) (w 0x1b9c28480350dba 0x1a52162c6df1196 0x16bc15485c380c6 0x192c283863b0c16)) (q (w 0xaec17a82230bcf 0x227c43e83eb0daa 0x86418683270652 0x1b9c28482c508fe) (w 0xd436e84df1196 0x109c20942c58dbe 0xaac076838689bf 0xd2c05880ad1176))) (q (q (w 0x182c2e485bf0b5e 0x18e431d86310c46 0x110c27948cb8c6e 0x864241812c921b) (w 0x2434277832b09a6 0x250e0b7846a924f 0xc5414984830016 0xf1447f49458432)) (q (w 0x251e04c831491ff 0x24bc1ca4949897a 0xa4c14c848308d6 0xfdc241c30d0432) (w 0x1acc1958944925f 0xd41be82c507ee 0xc9c49349458dba 0x251425e8099062a)))))))) (q (q (q (q (q (q (q (w 0xb1435983f706fa 0x1b5a493c6dd006a 0x1b7435989270906 0x120e16283f7006a) (w 0x23fa2cbc597041d 0xb1c3ee48ff8986 0xdf447f89488fbb 0xd4236884f07ee)) (q (w 0x8d247fc483058a 0x107c015801104f2 0x60c228846b083a 0x8cc0a149278242) (w 0x2516228841d083e 0x8d24a5c1230369 0x10744a6c41f0056 0xfdc4a58944929f))) (q (q (w 0x182c2e08344928b 0x124421186090436 0x253c212845102ae 0x12f44a286d5058e) (w 0x23fc188832b109e 0xbec23686dd0d66 0x1b8c16283f7006a 0x108a304c3c50906)) (q (w 0x23ea3d5c41d0f56 0x26404884bd0986 0xc5414c829b012e 0xd423686dd0432) (w 0x23ee1be82c507ee 0x182447fc92f0dad 0x1b7416280350d66 0x161e48e85868c13)))) (q (q (q (w 0x246c1a2491d83e6 0xa5c31786310b7a 0xbec10c88fb0532 0xdf444f821b006a) (w 0xfdc3d586090db2 0x16f624182c50dba 0x85c18889270915 0xfdc01a86b30b7a)) (q (w 0x23fc24182c50dba 0xb1401a86dd0d66 0x16f621d84ea8907 0x9e423589110569) (w 0xada304c3f70022 0x8cc211862f804a 0x250a304c3f70c12 0x50c21148fb84fa))) (q (q (w 0x10fc47d8005046a 0x176247dc3f7129e 0x21f430486d9109e 0x16f447d84810d66) (w 0xc9c19583290dae 0x11fc10c8311061a 0x1b7435984830902 0x120e162803505f6)) (q (w 0x225410c832b09d5 0x1b8c36c847f0876 0x1424373850b0a1a 0xd436e82c50906) (w 0x1b3c0f18936806b 0x120e06a8694858b 0xf1447b45d983ea 0x56412b84688c13))))) (q (q (q (q (w 0x18d42e9881a91f7 0x23cc28382bb0c66 0xd2a47fc3c704de 0x4ec46788bb015e) (w 0x17442f183f50832 0xd3c130820f0b36 0x16bc1ee877106aa 0x182c2e985bf0bd6)) (q (w 0x18e431d86350c46 0xb1c11183c70c66 0x1b4c47f86d50a0e 0xa0c22986db0d62) (w 0x1b7c37186dd0432 0x23fe1d083c70d9e 0x23cc36a82c71025 0x9c41c7839b052a))) (q (q (w 0x8641e388ff0dae 0x23ca47fc6e30dba 0x86416e891184de 0x249e49e86e29237) (w 0x2cc1a5837f01e5 0x153411182a50d2a 0x188c2df863f0b22 0x18ec30585af0c72)) (q (w 0x1b3c49386df0a0e 0x1b6448d88350daa 0x142c36e84a511fe 0x9c4446437f8dc6) (w 0x1b641bf86d70a9b 0x1b7410c84a511fe 0xe121bfc6e30a16 0x2c446888bb01a6)))) (q (q (q (w 0xd141a4830505fa 0x16fc31b86310b92 0x192a446c6390c46 0x104a468c2cb0206) (w 0x3541c248ff87da 0x24be2cd820e924f 0x12ec26081cd09b5 0x1e5e3cb84e6926f)) (q (w 0x1a524a1c2d9093d 0x1b4c1ee82c3111a 0x14341e786db0d62 0x18cc31a85d30742) (w 0x10640a68438911b 0x17d41fa814d8826 0x83c2cd85d10bc6 0x17ac4468355069e))) (q (q (w 0x88c28386390c46 0x1b6c35886d30a1a 0x12341418453094a 0x1b541e786df09ba) (w 0xd410c837f1286 0xba424f459b8dba 0xd42cd86d9111b 0x166e1bf86dd0432)) (q (w 0x213c482c905093d 0xd436c83c50742 0x166c373850906fe 0x1b7410c8035111a) (w 0xbf445d459b86fe 0xd14216801d060a 0x16ec2098419054a 0x177431a85ef0b52)))))) (q (q (q (q (q (w 0xf7440385db0ba6 0x127a2d4c2230a22 0x16ee138838f052a 0x1b5a2edc877041d) (w 0x8641bf859b0b76 0x1b421bfc0350dba 0x166e0d081590bb2 0x245a2ddc36909dd)) (q (w 0x17322ecc37d113e 0x14342ec48078bba 0x225427745d98db2 0x85c36e85d910ef) (w 0x13ba2ecc37f09a2 0x1b6248bc38f065a 0x20d4478850d10ee 0x245c13a86d50446))) (q (q (w 0x21de10b86df0dba 0x56406089350da1 0x23c60d084690732 0x1b5a46ac8d50b5d) (w 0x12ec1f685d910ee 0x1b7a2ecc37f09a2 0x213c48287a78f4e 0x130c2ec86e7006a)) (q (w 0x1e643c348778742 0xaec40e47878ee2 0x1e1c3718799893e 0x9d436a884f0446) (w 0x21dc36b838f04ae 0x1b7c2ec86e7006a 0x1e1e1bf83310986 0x21f440ec9390f4d)))) (q (q (q (w 0x85c08682f690ef 0xbd42f342f787d6 0x21dc36a822305ee 0x1e1c36c83eb0576) (w 0x130c36f85d90dce 0x179e1bf8331065e 0x179c44f87a91069 0x1b3a2f3c37f0662)) (q (w 0xd9c33387878c0e 0x1ea436b88f70db2 0xcb41a684bf0342 0xdfc2ec86e70bce) (w 0x1b641d085a890ef 0x199c24f83670576 0x1ac436987871226 0x88c1a686e70db6))) (q (q (w 0x16bc15245a98dbe 0x18ec24f860b0576 0xe3c12b85071226 0x1b5411185a90dae) (w 0xdfc01a832d10ee 0xfb436f85d90dce 0x179c25f81a10976 0x16be06586d08b53)) (q (w 0x19ec1df80a30669 0x95c47383850b5e 0x16342e4859b08d2 0x18fc31b85910c62) (w 0x6843c385070cce 0x16a4373837f097e 0x28e01a85d90bce 0x1764051891f0db1))))) (q (q (q (q (w 0x161e2c381f08147 0x23c13d80e901b9 0xed419a838f0726 0x95c3cc891281d3) (w 0x1b7c373822311e2 0x3a607486d9109e 0xe64026809501b9 0x1ea413a83bb08d2)) (q (w 0x18ec07486d48c77 0xd42d480a30dae 0xfb425f85d906fe 0x227a051c5e70976) (w 0x12fc05188350c76 0x28e1bf80350bce 0x9f2074c8b30db1 0xdfe233846500a2))) (q (q (w 0x16a636f84df0dc5 0x1b3a2d6c5ad0bd5 0xe6c40945e78166 0x1b9c28480a28c77) (w 0x22d41c140a38bb2 0xed43d445d98a0e 0x21de11182a48f33 0x253a45ac2230ee1)) (q (w 0x1440b7812108a2 0x484228889a91cf 0x1eac473823302de 0x226e02884bb09a2) (w 0x9f41c980950369 0x226c43e80510d66 0x1acc10b832f0662 0x12ec26081cd0dba)))) (q (q (q (w 0xfac274894e8d67 0x9bc14789371137 0x1b7435982190522 0x20641fb84650976) (w 0x1b42473c0350146 0x56445280c103ea 0x109427048f18342 0x23de373894f109e)) (q (w 0x1884311858911e1 0x134426084c311ee 0x85c028827d0976 0x120c46f45898db2) (w 0x1b442c585dd0b9a 0x120e36b83c50b36 0x130440c858904ea 0xd41fb846504ae))) (q (q (w 0x162647386d90146 0x162410c82710905 0x95c36e88e70db2 0x20641fb84c108ca) (w 0x126a241c0350146 0x142c37185898876 0x1acc10c828f126e 0x143436c458b8dba)) (q (w 0x1194241858b0b9b 0xd405183f71032 0x3d4031893a8147 0x120e2e486310a8a) (w 0x3d22c5c06301e9 0x18f2310c063104a 0x16342cd46b3869a 0x119c283863f0b22))))))) (q (q (q (q (q (q (w 0x28c36b80350972 0x91446586948973 0x16fc2f583450826 0x88c28386390c46) (w 0x1b7c36d86b10da6 0xe0c2d7867a8b1b 0x124440e84f7020a 0x1b8c21383eb0576)) (q (w 0x172431986350c0a 0x21f428386370c62 0x1b5444086e70dbe 0xc6444f82fb0b1a) (w 0x1b7410c8329064e 0x12e425e86d707da 0x28c36e82190656 0x4741fc44b9913e))) (q (q (w 0x50e08b814287f3 0xff226cc40f09b1 0x4640b743fd823a 0x6e608d81b882df) (w 0x6d20dbc11b036d 0x103c26d41b58236 0x5c608c817089b7 0x1142226c40b0899)) (q (w 0x103424544518816 0x121e20684868917 0x5a2227c40b089d 0x100c21a41698222) (w 0x9ae101826a886b 0x99a134c20304d1 0x4440b542678406 0x10de201843682d7)))) (q (q (q (w 0x133a21cc4030871 0x44c0d944cf880e 0x6c608981b08367 0x4f20d7c113035d) (w 0x101423e413d821e 0xc2e102830a88fb 0x4fa0b3c11102cd 0x804115413f821e)) (q (w 0xfce08a83f28457 0xfd21f8c11507e1 0xf2c3e443f5822a 0x166e1e8877a8b1b) (w 0x1efa2dfc3c511bd 0x80c47145c98a26 0x18ce08888688bd7 0x22ea1e3c3c71199))) (q (q (w 0x81446746358406 0x18861eb86208c6f 0x243a31cc5110f09 0x20d4339477b8796) (w 0x1e1641588328ce7 0xa0a0c0090281 0x147c001451d8a3a 0x146628c80028a3f)) (q (w 0x82001c51b0005 0x153c08f40218a5e 0x14be2a8811e8a37 0x47a2a7c553023d) (w 0x158c0bf411f8aaa 0x7262b981c882ff 0x83a2a8c595041d 0x18fc283420f8b32))))) (q (q (q (q (w 0x150631885408a0f 0x820e4c6310391 0x182c0bf40218c46 0x14fe2ee853e82ff) (w 0x178229dc5910a75 0x18a42cf45538c52 0x156e314855a8aab 0x154228cc62b0a31)) (q (w 0x187429945518c56 0x14be30e852e8a67 0xa2b1c61d0b2d 0x180c2a740038c06) (w 0x83e301820e8a9f 0x24ba28ec5d10a39 0x163c29b45738ba2 0x15862c785608a6f))) (q (q (w 0x147a2b8c58f0ae1 0x45c008451f8b1e 0x47608e8010822f 0x4208cc1190021) (w 0x1a4c008411b8236 0x164636180108b1f 0x422cac6c90021 0x192400845978d9a)) (q (w 0x26004812c8023 0x4b2006c00d0259 0x81c1f9400f801e 0xfc610383f0825b) (w 0x4b2103c20707e9 0x10041f8412d8802 0x81e200820687e3 0x23921f9c40907f9)))) (q (q (q (w 0x143430443f587aa 0x16661ea88fc87fb 0x5022cfc3cd10b9 0x13bc3734141881a) (w 0xc3419384b90a12 0x1b7405182190656 0x1b9c44685a88973 0x104c1a6842509d6)) (q (w 0x1fa43fa8885068a 0xbec01a84bd07da 0x16a636f80a30972 0xa3c14886b307d5) (w 0xd42d484b508ca 0x16a605184b905f6 0x1746285888d0dc5 0x26436a82230b52))) (q (q (w 0x1b7444f83151236 0x85c36f80a3006a 0x170c32545a98972 0xaec17582a90b87) (w 0x604469829d0fae 0xedc1ca804d02de 0x1b542e8827108d2 0x246c23288a9106a)) (q (w 0xd436e85a904e2 0x1eaa25cc4b9042e 0x46443e823309de 0xc44193832b04fa) (w 0x14410c830d0652 0x18c2d787b28b53 0x192c34a867b0c4e 0x109408480ff09c2)))))) (q (q (q (q (q (w 0x1b541e7894f06f2 0x130c44d86e7069a 0x85c1f58947097a 0x1b5c148826f051e) (w 0x28c40c85a904e2 0xd41fb84650dba 0x127c37145d18972 0x16a414785d10a16)) (q (w 0x119440c80a30dba 0x12e625c803507ee 0x1b542d4c25f10ed 0x177623784908ba3) (w 0x178625c86e1084e 0x180e37188810dce 0x174615d82e30ba1 0x218c090844f0941))) (q (q (w 0x182e06589308c13 0x187625c83f90975 0x234c3eb85d11039 0x142436f86d7113e) (w 0x134419886e707d6 0x86430e84c3065e 0x188e25c86e10dba 0x1f5c29385d10c05)) (q (w 0x1b7425c86e111a6 0x19ea2e8c2bb0dbe 0x189e1d48603820a 0x174428488810dcd) (w 0xc9c19486d707d6 0x1b7410c8623113e 0x21f4415881c8ba3 0xcbc26886e70a12)))) (q (q (q (w 0xed425d827f0986 0x1b7410c85d1061a 0x46a2e8c4b907f2 0x22b208dc00d0012) (w 0x3fc333869501aa 0xba42f086e28c47 0x188c33d45e18576 0x240429487e10c16)) (q (w 0xacc36a46238f1a 0xe1c02e825704be 0x2522314c0d501ea 0x174410b84b907f2) (w 0x18a434a461d8c3a 0x18a61a683450436 0x127a315c25f116d 0x1b7449b46318532))) (q (q (w 0x1e9c1e786d48c7f 0x1e82324c2e905ae 0x1a52216c42d085e 0x1b5c316879507a2) (w 0x1a4e0ff86d0885f 0xf0433d842f09fe 0x174430e84c30736 0xf3c46a85a8885f)) (q (w 0xfac15d82d70daa 0x1b8436b86df085e 0x1b42217c4b90ba2 0x13040d0889f0c46) (w 0x188e25c86d707f2 0x207c294892b0c51 0x227c17d89010f1a 0x174437386490da2))))) (q (q (q (q (w 0x130c25c86e10dae 0x10bc1a6861d0c46 0x192649483468c53 0x199c359c78d1256) (w 0x18a41b7889f0d87 0x188c17d842f069a 0x188e28486e6885f 0x7cc1c284570a05)) (q (w 0x15143f0881f1012 0x35445683a903fe 0x41434a86670cf6 0x12e437086d10216) (w 0x15ba314c5050986 0x18a421746c98a3a 0x1a52217c6d70c3a 0x18763c68529115a))) (q (q (w 0x18fc1b788350cce 0x304136828f07d6 0x85c1fc8891071e 0x1ff41a34629876e) (w 0x30c0f8463f89ca 0x1ece08583788d9b 0xedc10b85e107d6 0x17443ca86050dce)) (q (w 0x23ca2f0c6df085e 0x20ac2f047bf84da 0x88c31086948bc3 0x192c1ca86d50182) (w 0xaec175828f05ae 0x1f261db86df07d6 0x1acc41a82d70f7d 0x1f241a6836f0cce)))) (q (q (q (w 0x12e431482fb0bc2 0x188c2f0c5d1085e 0x1f2628586e28c53 0x128c37147fd85d2) (w 0xe3c27482930a16 0x9b436a44a38976 0x3dc0608063072a 0x192c34a80a9115a)) (q (w 0x19242e287b1021a 0xdbc33384a305f6 0x18a43fe83eb069a 0x12e41fc85e10a0a) (w 0x10be2e8842f076e 0x1302251c3291145 0x1a522e8c4bd0656 0x182c36845e181ea))) (q (q (w 0x68436b89010fc2 0xcc433d889f097e 0x18a61da83bf0652 0xe1c06bc0d702cd) (w 0x203431b855f0682 0x11dc23a803b0ae6 0x116422f8225043a 0x17f440382a5054e)) (q (w 0x1b6c469878d0fae 0x97c1f686b10da6 0x11d618c83eb0576 0x225433387870dcd) (w 0x68423a836786ce 0xa9a23ac6dd097e 0xbdc3eb82f50b86 0xfac15d829f11a6))))))))) (q (q (q (q (q (q (q (q (w 0x97c23a832f05ef 0x1b8414f827f0dae 0x12e436e82190c52 0x72c04781b488eb) (w 0x18a41b384bf066a 0x12fc0d086dd0432 0x231c2fe88d2811f 0x13ea1b3c6e10dc6)) (q (w 0x2504313c62d0c4e 0xd9c3ca82570c6f 0xcbc43e86e308de 0x11d436a808f0986) (w 0x86431486e107da 0xbda047c4b90dba 0x1b5413f86d704be 0x23c25d8629065e))) (q (q (w 0x12e437086dd0432 0xab43ca863685ef 0x21f437187ab08de 0xcbc26883eb05ee) (w 0x1b8404784bb0986 0x10bc36e82190c52 0x35c1a0408f8972 0xa342b9880d0abe)) (q (w 0xec112821d02ee 0x116422f8381070e 0x17f440382a7054a 0x1b6c469878d0fae) (w 0x35e12f86b10da6 0x19ec1af80b30135 0x1b9c36782c50cce 0x13ac34a810b020a)))) (q (q (q (w 0x9741328491084a 0x1b4c36d836708de 0x1b8c1f582bb0d62 0x1b843ca86050a7a) (w 0x147406786948137 0xe1c2f182250072 0x201c09682a7054a 0x234c3c680d70fae)) (q (w 0x1b5412f86b10da6 0xc6420886e1094a 0x35e31483eb0576 0x13ac29084cd0dcd) (w 0x17942128151033e 0x189c0968491092a 0x1b6c3ca809b0c0a 0x11bc1f582bb0d62))) (q (q (w 0xb9432586e30dc2 0x1b5c1f580d710fa 0xbec18683270656 0x18a420884a5011e) (w 0x12e421786dd0432 0x2b428f408f9056 0x35e07b809b8162 0x32c28087e50709)) (q (w 0x16f20cfc1ff0752 0x1094492426589a2 0x11d61d488da85ef 0x1a54062848311b5) (w 0x120e1e0867b0736 0x16ac40f84750c05 0x192c34a8063054e 0x120c1f582bb05d6))))) (q (q (q (q (w 0x12e4370808f04be 0x16bc2a5869485d7 0xf0415a867b00ba 0x1b5416b83eb0522) (w 0x19ea175c08f05d6 0x1e3c46d448391a2 0x20428e44cd8752 0xa9c18a806f00d2)) (q (w 0x4b446889370bc6 0xd9c33d85b107da 0x1b4c36e84cd0f1a 0xdf410b84a50d62) (w 0x206370825f0dc6 0x294096851f0bc9 0x3cc463806f00d2 0x172c3d885fd01ea))) (q (q (w 0xea406288db0b9e 0x18c47540a584be 0x19ec46881030c96 0xdbc33380a9014a) (w 0x129435886d30102 0x1a54370825f0dc6 0x10bc208808f05d6 0x166436740818972)) (q (w 0xb5c158821b0d2a 0x180c0cf86d0814b 0x20436a80a504ae 0x11bc175834d011e) (w 0x20625c86e10dc6 0x232404782170f65 0x20404782e9085e 0x2441e408185d6)))) (q (q (q (w 0x12fa052c00d001e 0x4bc210410385f6 0x12e60f187a285d7 0x19ec266c0c51159) (w 0x14f608581050cce 0x1b84371846f120d 0x16ae05487848a97 0x99a2e5c5e70d29)) (q (w 0x22b433346278082 0x141c3d8810b0d2a 0xa3c1ca86298182 0x9b415a4637876e) (w 0x1e4c02e80630daa 0x42c34a86670152 0x18de086864b0c6e 0x304324c2fb0725))) (q (q (w 0x1e3e3c888ac8f0f 0x23c04086370dad 0x23e3e480819056 0x188c132c36504c9) (w 0x20436e8219011e 0x142c040408f885e 0x18dc46486e28c6f 0x1ff421785090dce)) (q (w 0x18d2040c081011e 0xf3c1c183850612 0x7fc31684fe8613 0x18d633d87950da2) (w 0x1e3a31bc0ab0c7d 0x42c34a8667018a 0xed436b83bf0cf6 0xed444f86dd0432)))))) (q (q (q (q (q (w 0xe0a31fc6dd0432 0x199c06288ad115e 0xada3c7c10b0d2a 0x12e02580050472) (w 0x13fc30584a90705 0x18b43f0881f0953 0x32c0ff87951202 0x29c0d588ee8f23)) (q (w 0x199c36782c50da2 0x180c2d7810b0d2a 0xb1604086e50dce 0x11ac2d7c1830915) (w 0x1a523d5c4650c07 0x9408b453d8a7a 0x18de0f186368fcb 0x1ff61f684c30959))) (q (q (w 0x180240ec5730be9 0x3da412c47d0ae6 0x17f42e0483380c6 0x88c1f7834508b2) (w 0x202a41ac30304be 0xe4a405c22300c6 0x42c36146298c52 0x18fc49c862905f6)) (q (w 0x22242f6883c8c53 0x18a4373438d871a 0x1b3a162c2c50dae 0x187225cc4c50972) (w 0xb1230ec3930182 0x30c2c542c59056 0x414325867b0d2a 0x141c3d88629821a)))) (q (q (q (w 0x11ec23c87a08d87 0xea43c886d088f7 0x217605487928f23 0x1e4608287910cf5) (w 0x21a628f85a10455 0x20436b87910dc9 0x1ec431486d08f23 0x1e62314c6d50a0e)) (q (w 0x124240bc365102e 0x181423782bb1132 0x1b8c40b86e10f2a 0x1e441f5862910fa) (w 0x1b7410c83650c7e 0x9d43d542c5858a 0xea406584a88c53 0xb1641582c48953))) (q (q (w 0x18fe06283a90705 0x2923c8c4250935 0xa841ee40a58dba 0x207c3ea83450702) (w 0x1fa4480878d0fea 0x205e03788648f57 0x138421ac1530869 0x1eae18187aa90ef)) (q (w 0x220623282570701 0x226605183f705f6 0x11f244dc46f09f5 0x11f627d84ff02f6) (w 0x23a407a80170611 0x3ec33d8695018a 0x1b6c1f082c90c96 0xfb4257489f8d62))))) (q (q (q (q (w 0x22de108837e9147 0x22ee12682490935 0x232e24f82530939 0x2262466c2bb093d) (w 0x22661be83f7116e 0xc7e236831f09f5 0x24da45bc84f1165 0x5c15548cf87ee)) (q (w 0x119246ac2250692 0x24a433348db87ee 0xebc33d80fd11bf 0x88c3f487f50692) (w 0xa2c14382a491c7 0xf400b851e91cb 0x238a473c2a9054a 0x10f425048e3909e))) (q (q (w 0xd24043830a91d7 0x116415088ef868a 0x4b447580350dc2 0xaec23686df0dca) (w 0x131443b88b091e3 0x17cc2f185b511e2 0xeac2a88573101a 0x1b4c36d82c3057a)) (q (w 0x1234427891f0dce 0x1fa43be87f511c6 0x16e243bc9010bf6 0xd24043830b11ce) (w 0x10f43c045b9868a 0x21dc1f148e3806a 0x21de3c687d5109e 0xa8447184590dc1)))) (q (q (q (w 0x16d409688ef0436 0xb0c2b9880d0bc6 0x11b436f86d30db6 0x8742dc48e38dca) (w 0x23341f148f18586 0x21dc427878d0faa 0x176e2ed88ee90ef 0x1b7410c830d0145)) (q (w 0x138421a84e491ef 0x13962a885f3086b 0x10722a8c0d91079 0x1e722f9c4ad07da) (w 0x21dc37188fd858e 0x9c42324877909e 0xf4135490588fe 0x23da135c2a9054a))) (q (q (w 0x1e0c1a2490784e2 0x213c43b88b28f07 0x226e262889a90ef 0xd40c182110915) (w 0x243e1fb88db08d6 0x245e211824d083d 0xf7a3c8c7910825 0x1a4432491b875e)) (q (w 0x1e2e3c580f2923f 0x24961ca8097062d 0x85c1db82710a9a 0x21dc36186d88a9b) (w 0x3043f846c38da2 0xc523f8c393097e 0x20ca43bc27d0016 0xbec1a248338152))))))) (q (q (q (q (q (q (w 0x17cc17d861c9253 0x92c12a87a70cce 0x18541f5834d06da 0x12e230ec4c50fd2) (w 0x12e6085866706be 0x1b744878389119d 0xafc23c84908f4f 0xbbc17482c4857f)) (q (w 0x95c1ca447987d6 0x1a544198666919f 0x192c3c685290216 0x24be1d783e09067) (w 0xeee1de83bb0431 0x119423582990b5d 0x9ac2d1880c8b5f 0xd5411182871263))) (q (q (w 0x22d619082c7116a 0xeb440ec81d086d 0xf8c0a882450756 0x1f54248849507c2) (w 0x24e6469878d0a4e 0x24ee37182c708de 0x1f461d781ff0fa1 0x107c20e802b0285)) (q (w 0x250e1a683e29283 0x107c01588a109e5 0x10ec279402b883a 0x118424d87ad1143) (w 0x1b741c983950056 0x118424e47ad8876 0x25c1938316928b 0x22840158945071e)))) (q (q (q (w 0x1b0c14f843b0f5a 0x12cc0d686ce8057 0x154c1a083f1060e 0x1a418c821d101a) (w 0x1dc415382190036 0x11b4232825704e2 0x10942208491057e 0x1b4c36d86dd09e6)) (q (w 0xb1c20884530d62 0xd04056877a8f5b 0x6c0348319101a 0x1dc41538219043a) (w 0xe3c1c9825704e2 0x1ac436986db0dba 0x13dc1f04771858e 0xafc3b882fb095a))) (q (q (w 0x1b0c21284410922 0x149c3eb87e90c2a 0x1e343ea852911a6 0x1eb427983ed058e) (w 0x1fa430a86e50d86 0x250c46985270fae 0x1b6401586e3058e 0xd2a015c78d0faa)) (q (w 0x11f23b8c307015a 0x180440683ab098e 0x1bc3b8851d0682 0xaac16182bd00d2) (w 0xe3c12b8223054a 0x114c35886d30db6 0x88c2f3834a88fb 0x11922f3c2fb0dbe))))) (q (q (q (q (w 0x111410c460188fe 0x11f23d6c4f30ef7 0x123436f86e50bce 0xb0c15e891e88fb) (w 0xd1415282ab05fe 0x235611188d50ee2 0x114c1f188b507c1 0x1e343ea88d30fae)) (q (w 0x1b7c23e86e3058e 0x1fd440487d70056 0x1b6c3f4890111a6 0x1b5c34a86d90da6) (w 0x11f6026816e8057 0xf7248fc4410839 0x253a4a2c3ab069e 0x8624a5c41d0496))) (q (q (w 0x205a4a8c37106d2 0x2354155834f00d2 0xaf416182230ee2 0x235615d84a0902f) (w 0x13b24a9c6c30876 0xe6c23684fb0986 0xcb414a877292ab 0x1dcc4aa849a8ee7)) (q (w 0xd341ee85d51012 0x1b7421d89531142 0x11f21eec6c30736 0x119423583990902) (w 0x1b6c2f3881704ae 0x1b7c37286b10da6 0x1114279447d87f6 0x1fa43fa847c8bab)))) (q (q (q (w 0xf841ee88d30fae 0xf763c687d50736 0x13ca23ec47f0935 0xb1c31d45e78882) (w 0xac36c83dd0dc6 0xe3a015c6d70d2a 0x17544a743dd924a 0x1b6c49c463b8876)) (q (w 0x205e20884dd0da6 0x249603e80b901ed 0xe4a40ec1511039 0x11bc40b493981b2) (w 0xa7c31d86e3058e 0x10ec4a5463b8d86 0x18ec361829f12a7 0x104449d86e107e6))) (q (q (w 0x1b0c26e86d30db6 0x88c209463b8dc2 0xfbc36184f3084a 0x18ec36f87e9110a) (w 0x24ee37086e50db2 0x59c26481a7095d 0x1ac436d85610a42 0xeac26384fa82cf)) (q (w 0x5cc21581670b3a 0x10a422d8491092a 0xb1c237826304b6 0x1b4c36d86e306ce) (w 0x1e54316860507de 0x24042fd87e90c2a 0x88c0a641678dc2 0xeac2b985f502e7)))))) (q (q (q (q (q (w 0xf8c45982c3057a 0x22143ca85d307de 0x123449d834d0fd2 0x1b6c31d86df02ce) (w 0x1b9436184dd0da6 0xae01586e10db2 0x4f609e851d0ab1 0x109422284910dc5)) (q (w 0x69e12984f282cf 0xfac0d3854d0589 0x96e361802b0dae 0xfac15d82f709e5) (w 0x96c370846f0d86 0x96e01584790dc6 0x1a4037851f0b4d 0x88c3b882a904d6))) (q (q (w 0x109437182bf127a 0x1ac436984f30baa 0x24ac2d887950c0a 0x179c36f86e50f1a) (w 0x1b5c12d83b7058a 0x1a5422986c30056 0x24f4237816680df 0x1b8427985d50dc6)) (q (w 0xedc16287950c0a 0x1b0c01586d704b6 0x1854256406f80de 0xbec448425b8fd2) (w 0x2a407983470182 0xdbc333834d0d2a 0x22543c6892b0a52 0x1b0c03786d70dba)))) (q (q (q (w 0x201c44f402b8056 0x1e543c685d30a52 0xd64333834f06aa 0x1b9401583a10f56) (w 0x13c371406f8db2 0xb1423f888c84c7 0xbde361806f0baa 0x11e610982170589)) (q (w 0x8741a5808511cd 0x8762f185e50ae6 0x740e882610279 0x105c1528085028e) (w 0x8741f882230696 0x124427b84ad0962 0xea433d88d1092e 0x1ac436986db074a))) (q (q (w 0x24fa09ec2bf0606 0x51e3ca860508da 0x12b410ec4c309dd 0xe0412b846507da) (w 0x4f440381470606 0x24ac3f488850c2a 0x1e54302878d0b62 0xbdc37184f3084a)) (q (w 0xac229806f0d86 0x13cc361413d8dca 0x98609e893a828f 0x13ea17bc3a90905) (w 0x124417b862b094e 0x1e541b386050c5a 0x984015825f0dca 0x4f437086e308de))))) (q (q (q (q (w 0x1b0c27984250876 0x11b4111879085ef 0x22142fd889d08b2 0xfbc3f4890106ce) (w 0x1b9436e82f70dbe 0xac09e86e104be 0x1b6209ec26108f2 0xd34074426187fa)) (q (w 0x199c1a686b285ef 0x1b0c037830306de 0xae01586e5027a 0x252a037c89d08f9) (w 0x241c487413d87ee 0x83421b43a58882 0x29c079420d899e 0xa64149838e886f))) (q (q (w 0x120e14a821888fb 0x1192130c34d04c1 0x17043d2841307da 0x236c36f8223068a) (w 0xd447b82fb04e2 0x1772258c6d70146 0x24a425d44c7858e 0x10ec36f83f90446)) (q (w 0x181449584c70dc6 0x12c437087950f1a 0x1b0c212825509d2 0xac130834d0db2) (w 0x24ac1d585b88963 0x88c3c687dd0b62 0x1ac436984c9858e 0x9841a686d9094a)))) (q (q (q (w 0xac258813d0dbe 0xdc446f4561853e 0xd141a482fb0146 0x23544a14371869a) (w 0x1b8c1b887f50bae 0x4f436f82230ac2 0xac36c86c3053e 0x23c440e413d8962)) (q (w 0x1f744a28495075a 0xb1c23784c70992 0x16c43ca86050ba6 0xd121b8c78d1256) (w 0x11641d582a1063e 0xaf424d846d11c6 0x252c1f689430576 0xd34252829f0dbe))) (q (q (w 0x25142dc42a18dc2 0x3a41d585da863f 0x88c18f82c3057a 0x17ec1b886e30542) (w 0x174c31685b11256 0x1b843ca878d1202 0x1b6c13084b1027a 0x129426e86b10da6)) (q (w 0xd3436c86c30056 0x1b842368898827b 0x201c16384c70922 0x1e543c686e30c0a) (w 0x1b0c14f84250876 0x98636c83a10056 0x28c17d84b51101 0xd3c12c85728543)))))))) (q (q (q (q (q (q (q (w 0xbec1a2838106aa 0x114c10384bb0bc6 0x219212cc3ed094a 0xb0c15e80390032) (w 0x16fc15582fd060a 0xe8412f862b0b52 0x88c3c688070b62 0x98c22282a084bf)) (q (w 0x96426184fb08da 0x104c20b825f0dc2 0x24ac40388850446 0x1fa436f85d30c5a) (w 0x109413087950f1a 0xac35886d30db6 0x96636c83a10d86 0x9640a3c13d028d))) (q (q (w 0x88c47f890484b3 0x10ec22286df11ee 0xe9436f425f884a 0x158c2d2826b0446) (w 0x1f7415f894506aa 0x114c12f86e3058e 0x1b6436186d30db6 0x174c01582590dae)) (q (w 0x1e342d887950c0a 0x97e21287e9110a 0x98609e84ef0d85 0x11b422a88cd0549) (w 0x104c13084c309f6 0x1b8c21d86df0446 0x109412f86e1098e 0x18b430286d90d86)))) (q (q (q (w 0x22143c685b10f2a 0x4f436184f30fd2 0x1b7c45a84c8827b 0x123426386e1074a) (w 0x129435886d30db6 0x16c43ca86050db2 0x1b5c361813d0f1a 0x97e212802b04b2)) (q (w 0x95c14e82ed0b85 0x19ec02c82a50552 0x29424286d9075e 0x984268821909a6) (w 0x111c21d86df0446 0x1e342d8813d0736 0x97c37184450056 0x176a02cc6dd0d86))) (q (q (w 0x88c02c82c307b6 0x97c371843b0dbe 0x24ac25286d30db6 0x1b641d683ab0f1a) (w 0xac12c86c3027a 0x252425d4059828e 0x2041b584ee814b 0x4f6361802b00b2)) (q (w 0x11bc1f6837f0dc1 0x221427d841308da 0x88c3ca87e90c5a 0x1094108829f06fa) (w 0x16404084410dbe 0x4f426186c30056 0xfac1dc8634828f 0x4f426181470dae))))) (q (q (q (q (w 0x164040825306d6 0x14f209ec6c30056 0x51e36b878d0a52 0x2041b5813d09e5) (w 0x4f6361802b00b2 0x4f412cc5d50dc5 0x164015808106d6 0xbc4419413d8d86)) (q (w 0xdac09e839b07d6 0x1b0c02c802b0102 0x1660ff84a88057 0x18a42d7821707b9) (w 0xac421d841b027b 0x86212fc27511e6 0x10443d426188fe 0xac412588f284c7))) (q (q (w 0xa8619387a884d7 0xf72152c05d0bc1 0x3042f042bf84da 0x1741a282fb0732) (w 0xbc615882b50436 0x13ba17ec18302dd 0xcac10c431f89ae 0x1d4039883c86e3)) (q (w 0x20342d18268874b 0x9a414283e084d3 0xfc36986db08a6 0x17406b869488ab) (w 0x1b5435886d3056a 0x177437144a98056 0x12c627984250876 0xd0421282290825)))) (q (q (q (w 0x12cc261808909d6 0x1b7a263c3ef095a 0x12a415d84c70962 0x1b8412e880d0b3a) (w 0x1ac436986db08aa 0x174c1a783550056 0x221429487950c0a 0x95c45987e90c2a)) (q (w 0x201c1c08383007e 0x1b6437283030f1a 0xcac3d4425d85ee 0x97c27944558662) (w 0x97e13a82b1045a 0xe6406083f50d29 0x1743de44a984ea 0x1a5405980f70696))) (q (q (w 0x9d436784a905f6 0x177c3d8802b0daa 0x97436b85d30ff6 0x1b5412f82bb07c2) (w 0xbdc12e86d70056 0x87427d425f8db2 0x13cc21d86e308de 0x97c37087950c5a)) (q (w 0x934279421d85ee 0x9d447982b104bf 0x86422a89188953 0x12a414b81a710a2) (w 0x9d4232846b0306 0x127a0d3c3fb0dba 0xd9c22c84a988da 0x104c10d82b104ae)))))) (q (q (q (q (q (w 0xac36a84f3084a 0x17ec3f4888507de 0x69c37286e11202 0xac36a86d70dbe) (w 0x8743ca85d3122a 0x69e17b86d904ba 0x4f210ec03f04d1 0xeec1ca413d84ea)) (q (w 0xd1400f822a84bb 0x22dc36c401f868e 0x12415a41a7834e 0x12c613c846b05ef) (w 0xac2150c32d0541 0x9bc30044c7845a 0xe3604b838c8993 0x135e13a87a9072a))) (q (q (w 0x3041a282a50f79 0x9d43d4839505f6 0xd1410d85f28a7b 0x158e12b82b48ac3) (w 0x28c2d2c3110431 0x1b74119822d107a 0x17dc30d820c8b53 0x12540a881790a42)) (q (w 0x133a0a8c1c70922 0x8aa106c5730c32 0xa44447422b8036 0x16be13a890e8523) (w 0x8322dcc4250841 0x13ec0a881c7059a 0x28c17d88b882a3 0x1b5c2d487810882)))) (q (q (q (w 0x16bc12b826f04f2 0x18b40a840a3921e 0x11bc2a587950c0a 0x1b4c36d80a30dc2) (w 0x104437184a50d62 0x1b54373834f06aa 0xc8c10640a38056 0x9341584151838e)) (q (w 0x16be26884ba8b53 0x546280815109f5 0x95c13a88b90dad 0x104c10d83390562) (w 0x15cc24785e3040e 0x1b6c15d82cd02a2 0xd3c1aa84530da6 0x1fa4316888507c2))) (q (q (w 0x1b7c37184a50f2a 0x28c3cd802b0daa 0x123e36c81a701d2 0x185c21581790a9d) (w 0xb342678491092a 0x13ec0a88323038e 0x152c302862d0852 0x123c370846f0f2a)) (q (w 0x1b4c36d80a30dbe 0x69c25286d90d62 0x213a051c0e90dc6 0x1b6407480a309ba) (w 0x5e616c85748147 0xb7c0e3c4450941 0x84448843238432 0xa0418684ba891f))))) (q (q (q (q (w 0x84c26888f30096 0xd424f404b8646 0x147a01ac4f3088a 0x1a5436780d30276) (w 0xc1419c8425082e 0xa4c1c083850936 0x23cc2ce86d704ae 0x1b6c10882830f7e)) (q (w 0xd3c1aa86b10da6 0x201c442804b0dbe 0x22841fc878d0fd2 0x1b9c1a686dd006a) (w 0xd0201ac02b0daa 0x24cc10c404b8112 0xd3401a82d905be 0x69c36c86dd01d2))) (q (q (w 0x28c373802b0daa 0x84410b8372806b 0x34e059859a8147 0x22da074c2930c11) (w 0x3a424f413b89ba 0x69e21f849c81d3 0x19ec17d83bb0725 0x23741a380c10dae)) (q (w 0x172c1fa86d101a6 0x34e36e86cf0d2a 0xd601a813b0db1 0x149c22d842904c5) (w 0x240446983670bf6 0xac36986db07de 0x4ee37086e308de 0x1fd41a4822b0f25)))) (q (q (q (w 0xf407a422b8fd2 0x98e0b280d108ba 0x20342aa809b0455 0xeac1ed82d10b3a) (w 0x23541e3409b875a 0xe9411982b88457 0x25c06d82f9107a 0x4f41ca83dd07f6)) (q (w 0xa0626b87a904ea 0xf8c04d82630da1 0xd435886d30db6 0x174c237802b0db2) (w 0x17ec3c685290f2a 0x205c427409b9202 0x11bc36f809b07b6 0x1b8c14086e10276))) (q (q (w 0xeac1cd802b0daa 0x19ec1d086d7075a 0x1b9436c8035075e 0x1ec43fd853c8137) (w 0x1b641f185df0ba6 0xd41cd84d70576 0x5ba09dc02b0daa 0xfec232846b0902)) (q (w 0xa8409d884f0b7a 0xe5410c80db08aa 0x135c13a82d905be 0xebc33d839b0dba) (w 0x1b6401a83a10dae 0xafa131c02b0daa 0x2a4333895106d2 0x1074279821b0456))))))) (q (q (q (w 0x8ae1f986dd0876 0xf8c270824309c9 0xe4a140c5d30c3e 0x8cc17d88370aa2) (w 0x1384212841d0ac2 0x304187839285f3 0x9410c80f5107a 0xadc211843d00ba)) (q (w 0x24e2182c6dd083a 0x8cc1a2883d05f6 0x9dc13683050436 0x1f541f182bb05e2) (w 0x19ec1cd82f90c4a 0x1b541d086d7075e 0x215c3fd85430056 0x123420884c50502))) (q (w 0x1b6401a83ab075a 0x8ac37386db0da6 0xd41d086d70736 0xfcc01586d50db2) (w 0x8ae372809b04c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(15,846849518089057878094476066888),(16,127242025229758921382625287),(21,70375053058094),(26,1008876691584155694),(34,1085491219147604103),(37,117570471157442691406577670),(39,106390195001530327535157327),(44,7708172398800219968447085843800093),(55,72846451646456524242059469),(64,133605763907630),(71,1094498418201002030),(77,73148867532717137238278175),(79,16616688732438838669006218255830958086),(81,136354476007629),(82,1099011914909565140),(105,12618861085868232998958),(107,1012721393799828652980055425034),(116,74962293200719307437859016),(129,134156727500883),(139,91819019944070),(140,94018043199622),(141,8412526043962317013138),(142,124804368777350),(143,14905419600110310195234),(150,194621209362531),(157,71032657030063179340382254),(158,8929305124793776562383),(159,10847144907794660253702),(160,71637378225854510466957447),(161,11275657350),(163,1013429771516493870),(166,7302553858654636807934968194465862),(168,517250467801930458530140274575428035346498),(179,911199133143398925241626001454),(180,10994736874783114616842),(181,10994736881380184383498),(183,11544125578),(184,15704875146),(185,7302553858654636807934968194523208),(188,1085492868750647503),(191,128452353101016640017219596),(207,38689611147776452572176413),(211,132506990731433),(215,11289668611578937106450),(216,11289920813158069854226),(217,11289920815357093109778),(218,12081062034),(219,16241819827),(220,16241811602),(227,136905372598473),(228,126034796609696959604080660),(259,194621209395299),(262,2434178864865468816033824912195636),(263,14794739153262386675778),(270,2150183031385254387290908018622491),(277,599232802744924655343150415903),(283,72846340956984881857486982),(300,1121515067960852526),(301,4722888963654916227154),(302,8412701696994047139994),(303,136903694819527),(304,8892398125847609508040),(305,73148904475797659398684718),(306,9187573055923462873301),(307,12175256455500821782538),(308,2150183031385254387290908018622474),(309,1035947225267167434),(319,8634067138824709456076),(320,37635094573679397771181485928570039611576233328706),(328,1026942225639629000),(336,1058466323519676623),(338,1288108114817957914),(351,8929215044004196507853),(354,1013422079767216174),(365,1026937277300465809),(366,1026944424327389391),(373,127558852591655),(376,6937292252347705924298992576561198),(379,936862535503929483),(382,15906201738),(388,470969905499487010437540806338517494087686),(389,12470512453668838203410),(399,136903694917813),(401,9187564041576107335884),(411,4464630032025621299255),(414,11142315338119445266446),(416,14351864145614343323654),(435,72544182829618881234550830),(440,1103507267192979656),(447,8707921672962785788108),(454,8080624278169260875822),(467,3547447),(477,1026942225773822109),(494,1089992070801293514),(504,194620672491619),(505,16242262243),(506,157233854013466),(508,15705358563),(509,16242229475),(510,6510305368),(534,20106703344301110340738612848971055138),(535,1094501168389357614),(538,7627077366491404415415201427030088),(539,10551960978765486702617),(540,13282196226605859799080),(550,1080992019110232232),(551,1117020816129196200),(552,1117024664621220008),(554,1103511116020621519),(570,104576031423285595509874717),(572,123709353361454),(573,2292182186367447838471540521107490),(574,130306826453197),(577,1026942225304133832),(579,131957302051020),(580,1067481769849888940),(581,131957301805228),(583,1058472370229600461),(593,133605831188693),(596,16174940269),(600,1058470171206344843),(604,8301611360449773420590),(611,1040445877025063113),(612,1085496717980852429),(614,1288079523287638041),(620,134706416484532),(621,136355885252788),(623,13208413754460270772294),(643,28992077918),(650,1035941727305842822),(651,1666398390298755122),(652,14499438098204019736582),(653,14315123789751604543522),(654,14942159955973048975366),(655,15089733908562725388294),(656,15089887040847405711394),(657,316949223900419807795522879510),(658,1896072624640409638),(659,3481969),(660,3514655),(661,3547451),(662,136347495784491),(663,14647165183078376472610),(665,3252489),(667,3350797),(668,3514641),(669,3547409),(671,3514649),(672,3416349),(673,3383583),(677,72544182829616682076962862),(678,1090000317541212365),(681,3187043),(682,3187015),(683,990912328437547147),(685,3186987),(689,114363101986891),(690,3383599),(691,1400645325454360590),(692,20335034462),(694,3547439),(696,3350835),(697,14942313105852063088706),(700,131951596937240),(703,4722789852024635015190),(706,3121467),(707,4722789854223926706202),(708,1121528814205984976),(709,10551960991959626235921),(710,10551974489564368805902),(711,80273610948638),(712,1035908187906162790),(713,13097638698481107927106),(714,1089951383434608754),(715,1116972981198831736),(716,576509135513116703),(717,1288079525166702614),(718,15052993570294320398402),(719,284754017687061764280986845206),(721,3187019),(722,8966144556550051135635),(724,1049453076279804105),(725,3246942234237645037582),(726,2941263),(727,1121529913046376658),(728,3514703),(730,3187027),(732,127006881923177),(733,136905573965977),(734,1121530463808970968),(735,1558298803491651610),(739,130307229155533),(740,12987016787982040104977),(741,376855),(742,15033442350),(744,133605831123122),(746,136905372664009),(748,4722789871818260496410),(755,136904701575369),(757,262466865186225991416331452422),(758,114363102478471),(764,3383659),(765,3416427),(766,3481963),(769,8855504637700056121546),(771,4722911470105294946329),(773,1414180314733232157),(774,3023201),(776,14020102023299734405180),(777,13208332681418425950255),(778,3449203),(782,326708461244154769095898320142497766686766),(784,2951834874649078087697),(785,16644055086),(787,12175256455500821782571),(788,8855495625552529318092),(791,936862535235461255),(792,132505983910093),(793,2170465435547780508135207559380998),(795,316949224343168704756314464281),(796,299615645461932319830211756057),(798,576512435256180806),(799,12765570287405264789533),(804,120960977158227),(825,7600418884824519065614),(841,4094017565),(859,80273610948662),(863,1008886590141939808),(868,11326598117525976858630),(870,11584825526706189361181),(920,1035947767102824487),(951,1008885488952279089),(953,125359158403281),(954,113813011112078),(955,11142049619144025038865),(956,3383655),(957,9187564044325960188108),(958,3449209),(959,1008859099196284955),(960,1094503917638443206),(961,38689205319407381657567302),(962,396355253202763790),(963,120960976576539),(964,1035947767907999771),(965,316941969976585266137321914390),(966,28723642462),(967,68005545755589947473379357),(969,576512431430483982),(970,27717009502),(971,4722911475605470642232),(972,8670983144970466771151),(974,576514084926324816),(975,1080943081916342302),(976,2028448957264014187371642338213922),(977,4722911482202540408888),(978,3481959),(979,5030639293108927146997937920966702),(980,1058466873409683663),(982,9187564041576375812300),(983,36574175489444981777039408),(984,3547423),(985,1117016417210368200),(986,3023121),(987,11142297321521979711530),(988,1661854653933240334),(989,2482463),(991,8486488676587890385096),(992,10551960998558575091726),(993,11142315338119512449038),(994,1013423728900579470),(995,1364642366220353550),(996,16107184174),(997,7490080713748104462364),(998,28411527860064937010446350),(999,1085497268139466959),(1000,38689611161288901124382749),(1001,1121530463808848073),(1002,3514721),(1003,3481935),(1004,3449143),(1005,1785951),(1007,3383643),(1008,3416379),(1009,2580767),(1010,91819019985034),(1011,8412728729038447321295),(1012,28186771550),(1013,3481903),(1014,1085491219147604166),(1015,1687647),(1016,777500098112323837167787278395),(1017,1292563883072208918),(1018,3449175),(1019,2810143),(1020,3468384241109591867414),(1021,3383639),(1022,1666466567536140370),(1023,1292563883072307222),(1024,4722789847626051534862),(1025,136354474958902),(1026,2892119),(1027,3514715),(1028,3416445),(1029,255044061096532038802443780113),(1030,14315123807345938333762),(1031,1835103),(1032,16309330098),(1033,576514084926357584),(1034,1589797059895279630),(1036,1094504467595583658),(1037,1585337444088905808),(1039,3416411),(1040,16644833409),(1041,2744607),(1042,2271899778577775247328590166507564),(1043,136354475286558),(1044,136355549806721),(1045,778286),(1046,936862535235272838),(1047,1876063),(1048,3468384241109591834638),(1050,284758853980834212433132978255),(1051,990912328639307915),(1052,13208413754460270542886),(1053,16643981407),(1054,80273610948654),(1055,1053905541636317214),(1056,1089999759597133854),(1057,16309330130),(1058,132505111175335),(1059,9150670557827942875304),(1060,2040037),(1061,132505715474633),(1062,16175014089),(1063,136345952133166),(1065,1040445877024571527),(1066,11585037195888474431514),(1068,16175136877),(1069,32644945174231758020362300),(1070,576512431430508558),(1071,3088699),(1072,113812742193233),(1073,130307833036972),(1074,2028448957264014187361744988487686),(1075,2028404384168011861222355525255174),(1076,2068998919981883390543564107759622),(1077,136347294523422),(1078,3416435),(1079,129207784038539),(1080,11585073225236054728730),(1081,134706416476306),(1082,1950091627960090666),(1083,8043735295270669877451),(1084,1612416766616289350),(1086,1085491220020134095),(1087,1058466323049865370),(1089,13577380161132121686064),(1090,3449191),(1091,1013430326440575130),(1092,114363102093451),(1093,1026944424931451080),(1097,132506990682319),(1098,1121521666642092236),(1099,13872528070710124806169),(1101,114852675774871425656905820),(1102,1085492869623087313),(1104,136905372786904),(1105,1666456664482406450),(1106,1094498968963555482),(1107,1058466322915647686),(1108,601709891860432412856034058286),(1109,79168461332495),(1110,157232243359769),(1111,2842911),(1112,4722911481652784595000),(1113,576514084926357592),(1117,132506990485703),(1118,127007620407462),(1119,1099011915513651410),(1120,1292566082363932698),(1121,2213875024314985848857),(1122,28411823044005510452002830),(1123,1630365194696540234),(1124,136905372786896),(1125,16175169737),(1126,16175169617),(1127,120960977158219),(1129,28455207006),(1131,1026944424662892697),(1132,16174940265),(1133,1094504467595583690),(1134,10551960980964509982742),(1136,936862535235461264),(1138,12322848430735546228806),(1139,67963555842068352477073370509482319890),(1140,576512431430516758),(1141,132506654998729),(1142,4722789864667407892497),(1143,846853145309238580850943754310),(1145,1035942277397692616),(1146,106390194929471083827028041),(1148,4722789871266356781078),(1149,129758143275051),(1150,4722875442960160981071),(1152,27918336094),(1153,576514084926324765),(1154,1085496717980950733),(1156,25569525854),(1157,576524531226361948),(1158,136904701575337),(1161,594280736814521845436060844078),(1163,127008761258150),(1165,12987084341976450662429),(1166,4722789854223926640666),(1167,1121523315976511686),(1168,16712106073),(1169,1288081174165708814),(1170,47525417897482564647499574857294815246),(1171,104575551798932479471476767),(1173,3514711),(1174,10470252679),(1175,12987084341976450596893),(1176,3724368744495445259213762556098501381221564482),(1177,136905506881749),(1178,4722789853673566847002),(1179,9150679560628882538706),(1180,990912328638898323),(1184,127558852821160),(1187,119860996235443),(1189,1044962122311344334),(1190,8560329705973794537671),(1191,1044962122311254216),(1192,1121521666105114777),(1193,9187564043226314383566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261233,get4 s2261233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104c1a082431019 0x3d405883430076 0xbec1c980c111d2 0x13dc25784ad011a) (w 0xbc412b845f08b2 0x21b444283e30576 0x174c294892b0bf6 0x1e543c689010fd2)) (q (w 0x1b6c11586df07de 0xeac1cd86b10da6 0xd41d086d7075a 0x1b8401586d50db2) (w 0x8ae372809b04c6 0x1e4c47480390095 0xce419f82290966 0x1fa44368885029a))) (q (q (w 0x228436f83ef1202 0xd5440685730bea 0x8ac1a68357109e 0x26c24682630dc2) (w 0xeac35886d30db6 0x1b9436c8035075a 0x95c1b3404b8d2a 0x1b54208812d05e2)) (q (w 0x1e3449585290056 0x53618989388137 0xaec16885930135 0x1b8c3ca85d307c6) (w 0x108204dc6d30db6 0x8cc16f843d0c5e 0x9b4186883d0432 0x1b741ca839304ee)))) (q (q (q (w 0x130c27c87f08453 0x1f8421d86e70502 0x942a285430842 0x1b6c15b838d054a) (w 0x30424684110da6 0x36c41e82330da2 0x129409d809b0452 0x12c0a683ab075a)) (q (w 0xe8436b83af0cf6 0x1b5401a839b0db2 0x1fec06942298056 0xf8c2ef85d30f62) (w 0x26c11482bb05be 0x12941d683ab0276 0x1b5c01586d50096 0x26e01a86d90742))) (q (q (w 0x24d2069c5cb068d 0x174400181a10076 0x21c47782190b6e 0x3cc07a821b045e) (w 0xa943688695056e 0x34c17d83930182 0x9dc136883d0026 0x24ac1f182bb05e2)) (q (w 0x1e543c685d30a52 0x1b7404d813b07f2 0x12941d586b10da6 0xac36a804b029a) (w 0xe8436b83af0cf6 0xe01a839b0db2 0x11bc302816709e5 0xc8c10c86e30f2a))))) (q (q (q (q (w 0x9d4136830d0dc2 0x1b5436e83950726 0x7e40d8409b8056 0x147c01d81f503e6) (w 0x1f8405980ad01ea 0x1e3448088e90a52 0x20f434a80130ae2 0x26c06080db0da2)) (q (w 0xf6c42783550b3a 0x12940a68003069a 0xeb436b867b0096 0x1b6c1d083af0756) (w 0xe6c36c86b10da6 0x8b448f4003806a 0x10fc422841e806b 0x12e06082a48077))) (q (q (w 0xd1a04dc2970431 0xc0c1a240d38606 0x59e42e86948277 0xac4054821b0f09) (w 0xd3436e889504da 0x41400142298d2a 0xea4181878e8457 0x19ec00182638dae)) (q (w 0x12e437342818456 0xc1db8895054b 0x8a2178c2810dba 0x9b433382b500ba) (w 0x11e416e889506de 0x1b7401586d50006 0x11e410887b28453 0x187416242f98006)))) (q (q (q (w 0xbc411486e705f2 0x1b54001847905ba 0x8a614086dd0056 0x11e416e884b0589) (w 0xedc15f42f18dba 0x11e411482f1057f 0x129401586d50006 0x1a4c2a542298502)) (q (w 0x19ec1fd813d05e3 0xfac1cd84a50456 0x1b5436e847905ba 0xa0411480030056) (w 0x4f42f382a4827b 0x8a41f583b7058a 0x1b5436e847905ba 0x4f600182810056))) (q (q (w 0x9d4158824d0941 0xa9636e847905ba 0x104c256833909c1 0x1fa444286150efa) (w 0x128436f842507de 0x131415286e111d6 0xb1409e85d50dce 0xa0411483eb076e)) (q (w 0x1b54001847905ba 0x59a09ec6dd0056 0x92c33382b700ba 0x51c001416786da) (w 0x11e416e8166828f 0x20436e802b0daa 0x59e001813d0dca 0x1ec425a804b0731)))))) (q (q (q (q (q (w 0xad4126850709d6 0x84413a86290562 0x59c36e847905ba 0x1b540018081028e) (w 0xbc409e86e50056 0xfac1cd822b0cf6 0x59c36e847905ba 0x12e01586d50006)) (q (w 0x18a41f688a91225 0x51c04082110f4e 0x59c1f5813d0dca 0x1b5436e847905ba) (w 0x12c37380030056 0xe6c115867b05e2 0x1b7423c82dd07d6 0xac36a800302ce))) (q (q (w 0x84436e83228097 0x1a541af85aa8453 0x86c02e810b0cce 0x11e416e82b1056a) (w 0xfe449b422b8dba 0x8ac13a838911d6 0x20402582290dce 0xfac09e86e5028e)) (q (w 0x1b7423c82dd02ce 0xe001802b0daa 0x225423f88350dc1 0x142c37186dd069a) (w 0xae23685090dce 0x151440f83030705 0x19ec32580c50b16 0x414086839b0d2a)))) (q (q (q (w 0x1b9424f802b07d6 0x10ec22286df085e 0x1b9c28586e30daa 0x1b5c25080030a12) (w 0xc28586e30b9a 0x87c40f83088057 0x162c3108545044e 0x1a5433d83a9018a)) (q (w 0x1b7c35886db020a 0xaec36a86d70876 0x1b9c36e889d0632 0x1b9417a864b0a12) (w 0xac17782e9011e 0xc28586e30b9a 0x1b9c1b284f28097 0x227402580030a12))) (q (q (w 0x1b7428586e30056 0x2312015c0030b9a 0xe9c0eb404b814e 0x86414c849a811f) (w 0x51e055859e827b 0x19ea0b3c50d0005 0x59c36c810504c6 0x2041098228843f)) (q (w 0x1b8c373821f0dca 0xac001850b0a12 0x9fa015c1670db2 0x107210fc219064e) (w 0x86c11186df0876 0x1a5403180a90f0a 0x153433383f30c96 0x22541b78081021a))))) (q (q (q (q (w 0x142437186e706d6 0x1b641a686dd0a16 0xac00186d502ce 0x225446487be8103) (w 0x142c36c86e306d6 0xac00186dd0a1a 0xb5c44a41678102 0x1b740b385cd044f)) (q (w 0xc31180810006 0x1b8c2ea86e68103 0xedc10c850b0a12 0x143436c83eb076a) (w 0x20401580030dba 0x2a4111867282cf 0x1b7a114c6950daa 0x199c03182291142))) (q (q (w 0xbd4325810b0d2a 0x143428586d90dc6 0xaec36a80810006 0x59e001862302ce) (w 0xedc10c850b04b1 0x1b6436e83eb076a 0xb8c3e442298a1a 0x188c28686d90452)) (q (w 0xc015808102ce 0xae19784d88007 0xe0a040c3ed0829 0x24c08b41678196) (w 0x156c0b540938052 0xd8c1fe42298a36 0x9661fb846a8457 0x11ea131c1ff0a01)))) (q (q (q (w 0x147a140c4310866 0x862152c0cd01a2 0x12fa162c3c1077e 0xc9c25d42d7812a) (w 0xbe61fb82f1865e 0x17aa182c29708d1 0x25c1c74309807a 0x2a44184339872a)) (q (w 0xd9403788948687 0xd9e23688cc80df 0xdb61bb821306f5 0xdce03a80730d6d) (w 0xdde46d83f70c05 0x252c1bdc2550431 0x8621c6c3f705f2 0xa5c25843a5845a))) (q (q (w 0x10940978522877f 0x1ee21e0c41d0846 0x120a1e3c88302c2 0xf6e1cc83950652) (w 0x7340da44298492 0x13f20e6c4c10976 0x55c0a1442f88ee 0x1192219c41d0846)) (q (w 0x108223bc46b05fa 0x10a415a442184aa 0x4cc43344298572 0x67432741338272) (w 0x74e0d581d288f3 0x108a23dc5fb0bd1 0xc5a013c025004e 0x4dc39e43178652))))))) (q (q (q (q (q (q (w 0x128412682b68907 0x10ec20f44b985be 0x135e15d88d8899f 0x13660d181f903dd) (w 0x9aa210c22d0841 0x213413044e58b12 0x13e643c84ea84c3 0x126a291c24d0471)) (q (w 0xdec276453d888a 0x12ec04c81b50256 0x11aa1bdc2f1097a 0x10ca2a5c4670526) (w 0x14258854d846a 0x11fc226816f0a9f 0x49c0918211052e 0x154604c854b036a))) (q (q (w 0x154423282710149 0x12f425d837b09da 0x1c4322437b85e2 0x184329455180ca) (w 0xaa22a8c5510d3a 0x15a40c9455b8446 0x15c603887928ac3 0x1bc22bac1371001)) (q (w 0x2cc1a344838906 0x164e13888868b17 0x1c0434e80c30d01 0x1aac061868a8b3f) (w 0x120423345ab8e1e 0x172e28584908b87 0x153613e80050a99 0xa9a1bdc37b09dd)))) (q (q (q (w 0x21d428345cd858e 0x157e28e855e8bb7 0x1d5400680090b29 0x177608586f08b2b) (w 0x1a94004800d0b1d 0x218a2efc6a5001e 0x178624e84a1052e 0x107a2f4c3f70845)) (q (w 0x120442345eb87ee 0x227425045f38252 0x180e16a86388c03 0x1bb2304c5e50259) (w 0xfbc37b46178446 0x40e26181028c33 0x177a30dc46f0d51 0x54019461d8306))) (q (q (w 0x1d42c74015848e 0x128c1f5462380e6 0x109c249462585e2 0x84c44e88ea8927) (w 0x18be21d849c8c57 0x86231ac89d07d5 0x58422d42f385e6 0x95412587808c73)) (q (w 0x6d400584768c77 0x12ec26084d30c97 0x153c2c7465387ee 0xc4c3ed863c8a9f) (w 0xd3432982fb0a9e 0x236c285829707ee 0x1a9417c821904de 0xbe410c84c90d56))))) (q (q (q (q (w 0x8cc10d83f70d4a 0x24342ef454f845a 0xefa333c4d30c7b 0xddc13c88db07ee) (w 0x16f404c858f04f2 0xfdc2a78667097a 0x9bc2d243bf8466 0x60c0b688db0b1e)) (q (w 0x8b411986a5077e 0x864188858e82db 0x5b4235854b04f2 0x8b411983f70d4a) (w 0x864137865282db 0x1a940b684bb09a2 0x8720b6c22d07ee 0xe041c1835106b6))) (q (q (w 0x18b43fd87df068a 0x3ac33c83a909f6 0xc4c04b869f0fb6 0x25e17d86a30d36) (w 0x25a10ec4b10b1d 0xc4c04880a50986 0xa6c14b8937043a 0x236c287846d0532)) (q (w 0xa0c264826f0d56 0xfdc22986a5042e 0x1e0a04bc6af053e 0x21f435083a106ae) (w 0x163c13c83770a12 0xc34188869f0fb6 0xfdc17c84a305f6 0x9be1fb864a843b)))) (q (q (q (w 0x1094305885f09c1 0x60407589410cf2 0x14240d0816f0242 0xec2ef41818d32) (w 0x1a841ab81810b86 0x19e201dc27910fa 0x122c0cf818501d6 0x11444a040eb88da)) (q (w 0x3ac40c816f0242 0x163c04a86990076 0x9bc12b82ad04f2 0xccc34f87db0a12) (w 0x12ec3d484c309aa 0x128c17c85d1043a 0x5b435780970432 0xfdc3528233045a))) (q (q (w 0x1440b7403b8436 0x25041268234812f 0xfdc00380970242 0x251c49b40eb8076) (w 0x144352827d042e 0x6d20b6c3f70076 0x86418684bb09aa 0x163c118816d04e2)) (q (w 0x1441fb86a501d6 0x8d4003831481d7 0x163a0b6c21904e2 0x844118837f0626) (w 0x3ac26085d102da 0xfdc352846300a2 0x9ec2c740eb8076 0x24dc0c0c8770626)))))) (q (q (q (q (q (w 0xec35282130462 0x6161fb80eb0a96 0x11420cfc0070469 0x5044a781210b86) (w 0x12ec26a819f0b1e 0x119c01d827b061a 0x3ac2a581850432 0x8d20a0c3f70d4a)) (q (w 0x50413e819f800a 0xfdc075854b030a 0xec0cf40eb8076 0x11ac17e88da8283) (w 0x506075814107ee 0x1fe0c9807f0aa1 0x1fc3f5850911a5 0x1abc43780430d2a))) (q (q (w 0x924075846b02b2 0x4bc01d87ef049e 0x10e1fb8141122e 0x1a5a03fc313126d) (w 0x2fc332835f0c6e 0x142417d80930122 0x1fc05284c3126e 0x245c3f780430b1e)) (q (w 0x84c1258231049e 0xfdc35286af0282 0x60c31e40438076 0x8c40c088db08d6) (w 0xec1fb82110496 0x1fe02184d309a2 0x152c46d84430c39 0x1fc10c816d129e)))) (q (q (q (w 0x134401d83f70d4a 0x6d203fc04309a6 0x134c01d8235000e 0xee1fb84c10086) (w 0x18f41fb81211281 0x1fc01d824b0882 0xdea01dc04309a6 0x2640da407f87ee)) (q (w 0x10c01d807e8123 0x11fc21e82188077 0xfdc00284328087 0x24e17e807f8076) (w 0x1fe03f812702dd 0xc54075c0070865 0x9c41fb803b0656 0x174426d84410432))) (q (q (w 0x236c3528091097a 0x1e041fb807f0126 0x3ac0da40938076 0x50404984c08283) (w 0x1fe01d83f700fe 0x12f41fb803b0281 0x55c228821309b6 0x49c01d87810846)) (q (w 0x1fc233854b0916 0x13441bd409387ee 0xec3c084410432 0x1a941fb807f0a96) (w 0x2ac1e040938126 0x1a84332835703c6 0xa4011887d017e 0x1a5c21184330a9a))))) (q (q (q (q (w 0x14240e584bb061a 0x128c17c85d109aa 0x170c02186af0bbe 0x1a94049843b087a) (w 0xec3c0842302ae 0x1fc233846b0a96 0xbc3d0402387ee 0x9d415a40298062)) (q (w 0x1c4c1af866a805f 0xee1b186648063 0x1fe39f83590ce1 0x191433c82d5125d) (w 0x1542049c10701fa 0x1ab205fc2e305ea 0xcbc13041418046 0x55e27985e109da))) (q (q (w 0x13920b6c4470bc1 0x1bb20b7c2910532 0x1bb20c0c6fb058e 0x1034244418580e2) (w 0x560a58014833f 0x46a0a5c3d1124d 0xb7c29e411b801e 0x87628486108397)) (q (w 0x34a118c3d50b15 0xf4431f40d3879a 0x9261e78474846b 0x248a127c3d10f81) (w 0x144c027426187aa 0x10e2068042809f 0x832137c843126d 0x80c134420d880e)))) (q (q (q (w 0x9a609085f28407 0x22c20b6c12102d9 0x8443df42798a12 0x9f6201828084f7) (w 0x10b2099c10f0265 0xf541a142818806 0x35e1ea80d68507 0x24a148c3d31015)) (q (w 0xf3409d40938a26 0xa6e1e485cc8277 0x226a027c3c9009d 0x14343e842fd8a1e) (w 0xc5628583c68623 0x2532199c39b0725 0x10521a1c78107ee 0x9d4214435187de))) (q (q (w 0xdfe111841686b7 0xefe205840d0939 0xf06350810d0c89 0x11921e3c2c70596) (w 0x87204bc467012e 0x3c2cb43cd83fe 0xf3e3ac8009001a 0xf463a180d30e59)) (q (w 0x1d52201c3030959 0x61a211c759098a 0x1ed403e405b80b6 0x34007811c830f) (w 0x45a216c4090012 0x131437f4451801e 0x113412985a888c7 0x119621384e2889b)))))))) (q (q (q (q (q (q (q (w 0x1912117c22f0565 0xbec19942b3833a 0x1424484821c8667 0xe0c08184fe843b) (w 0x1e343ca88070c5a 0x11d6111869c8207 0x1aa2244c27511e5 0x13ca245c6ad0046)) (q (w 0xae22184ed0056 0x1bb2221c1ab03a9 0x1a0a256c725026e 0x3d412784b18186) (w 0x135621d89408993 0x16a258c0d50961 0x58437c405b82e2 0x2435f41718dd2))) (q (q (w 0x1e7226dc00d001e 0x35433c44e58a22 0x31433f44fb8196 0x2cc05486688a7b) (w 0x4600680108a9b 0x164226dc73b09b5 0x1d24006800f0012 0x162e08586708a9f)) (q (w 0x19d22c8c00f0b29 0x95c22e45958216 0x169617384a08b2f 0x75a2d4c50b11a5) (w 0x30c21b45cd8166 0x18460d481d88be7 0x248230ec07101ed 0x102c27546378986)))) (q (q (q (w 0x4dc3ad463d881e 0x18fe0c887c30df2 0x15ca325c46f0c71 0xeac2ce46538756) (w 0xd8447a4667875a 0x194e1d6865286c3 0x14822f1c5e30259 0x214a0eec1e103ba)) (q (w 0x1742b1407580ea 0x158e2fe845a83c3 0xce21f0c3a107c1 0x9d42f6467384ea) (w 0x1a4e06883408cf7 0x13b2022c2750089 0x158c2d446b18876 0x106c15b46b388de))) (q (q (w 0x127a35fc2e30942 0x109442c46c385ea 0x1fbc13a87da8da3 0x140422b83848da7) (w 0x996132889c88af 0x3e215fc217057d 0x13ba07cc1f30fc6 0xb541f0450189a6)) (q (w 0xb741f543e18a16 0x1b5e1d181668dab 0x146a36cc1ab0b0d 0xe8c40941fb83f6) (w 0x106411f84388db7 0x3b40ec423f882a 0x33434940ed8326 0x4d4098851b0873))))) (q (q (q (q (w 0x7bc26c80ed03fa 0x14ac1d3856d126a 0x81c11f41ef8a0e 0x4d4098809e8d27) (w 0x176a36ec15b02be 0x19c28e45db82c2 0x1eec0c746df80da 0x21bc02684288dc3)) (q (w 0x12143bd46e388d6 0xbca242c49f0942 0x117a179c48505da 0x1b9e1f789010bf6) (w 0x1172224c4490431 0x55c24e41e183c2 0x6ce36481b282af 0x64a364c52907e9))) (q (q (w 0xd2a3a4c0f70f76 0x6ca3adc201040a 0x184a044c1130112 0x18432141b38446) (w 0x1dc628587408c27 0x19920c2c1850d2d 0xe0a3bdc54d0156 0x1e3447488070676)) (q (w 0x210c3aa43839166 0x16463aa85908f07 0x23a21c1c0d50705 0x161a2cfc5710b3e) (w 0x14cc29a47858342 0x14d605986ee8a67 0x204c40f82850709 0x42142c39f1202)))) (q (q (q (w 0x1ba2007c009001e 0x14b43b3401181aa 0x159e2b381d88a5b 0x8621bfc13706fd) (w 0x11b42c4478f8a96 0x1e6e26984ec8f23 0xd423d0c2ff10c9 0x3f434447a7826e)) (q (w 0x1ed607e86848f57 0x2152159c2b30d55 0x1a3c35787b98186 0x5843b147bb8e26) (w 0x95c1cb47bd8e1e 0x1c040388698872f 0x1a6418a86aa8f7f 0x11e623c870e862b))) (q (q (w 0x190a3e0c40d012d 0x16ac0ce864f0186 0x1cdc06a87128b57 0x1ec429d89248c87) (w 0x3e32d800e8f93 0x60e12c818311b5 0x237232dc0610c9d 0x8ac35747d18152)) (q (w 0x1f7608085508457 0x193a23bc27508ed 0x3cc030865501aa 0x1eec3b347df81ee) (w 0x200606d83908f77 0x26006800908a1 0x1782006c4270f2d 0x1c0a090c121087e)))))) (q (q (q (q (q (w 0x193a228c67f018a 0x166c34145e1820e 0x464235480b91ba 0x63e3e3818e8233) (w 0x18aa3e3c3590cd5 0xf4c2ad4215842a 0x156e1e286d687a7 0xd82015c1230055)) (q (w 0x143c24943618792 0xf161e283e08793 0x1b721f0c4051049 0x16ac15944938226) (w 0x8de1df82368b57 0x203a1e5c3cb0f15 0x44c04f462b821a 0x12160948484813f))) (q (q (w 0x15c2179c12905e5 0xefc0ab43d787ae 0xd86288836082af 0x15c603081010cad) (w 0x190223ac4750d4d 0x1972320c66306be 0x1b5e0b087bd033a 0xc5236ec3570e09)) (q (w 0xacc322869d0596 0x1b32165c5510d52 0xb2c355431583fe 0x1c443dc87648597) (w 0xea41e646cd8d1a 0xf3c1ab84da879b 0x1b7636e87128f17 0x1ee627d84b10d3d)))) (q (q (q (w 0x12ca40bc0db04b9 0xbda089c113022a 0x5e4158405180a2 0x1e8618387a085ef) (w 0x1aa240cc30d05b9 0x9b444a481d87aa 0x20c613685ec904b 0x20ce40782dd0bd9)) (q (w 0x1f0620481290f81 0x1a9a2c7c3d50b1d 0xf54355483587aa 0x9ce139838e907b) (w 0xf7610b829307b9 0x3a2422c40b0941 0x211e13582751096 0xe52077c7e301dd))) (q (q (w 0x9fa425c2771112 0xf54159427384e6 0x21461ea8698909f 0xcdc0f1810b0cc9) (w 0xcde1ea8697101e 0x1ab242bc3d50d2d 0xcde42883d5066e 0xafc44a88599076)) (q (w 0xfac417880f0fde 0x58434a42bf901e 0x217622e885107aa 0x109424886050bf2) (w 0xe3c12b82ad083a 0x20f423782bb0a0a 0x13ba156c80f05c6 0xab4248c30f10e6))))) (q (q (q (q (w 0x2164417822705ba 0x203c15f881d07e6 0x7fc43842ad8fde 0x4142ff86790a56) (w 0xf543568841118e 0x207442b880f10a2 0xe4c1c780c104ae 0x1fbc15f82e3107a)) (q (w 0x12441568835101e 0x1fbc15f822705ba 0xab64078859105e 0x89c156845509dd) (w 0xafc41782dd10b2 0xab63ed87ef101e 0x78c08583d50cc9 0x116215fc857101e))) (q (q (w 0x139c1f6861f0bf2 0x128410c842505e2 0x14141c7847d04ae 0x163a248c46d069a) (w 0xc3418982191062 0x20bc10a849f0922 0x212c40782bf103a 0x2382248c2ad0fde)) (q (w 0xde41258421021a 0x752210c7ef101e 0x6842ff83a70ef6 0xcbc1f684bf08b2) (w 0x9b446b842105e2 0xab4407838f04ae 0xafc42b882f0fde 0x20c446b41d59076)))) (q (q (q (w 0xc3418984210b1e 0x124441e846f03aa 0x20bc3f782ad1096 0x756407883b103a) (w 0xbc6407810d109d 0x211c41e87af1056 0x1fbc15f81d5106a 0x7561a6883b103a)) (q (w 0x212c19c85ed0b1d 0xfa40ea44218fde 0x213c41541d5901e 0x14142fc8605092a) (w 0x20f4237885d107a 0xb74186838f04ae 0xab41f582bb05ca 0x1fbc0ea887d105e))) (q (q (w 0x10820eac81d101e 0x20bc3f783eb104a 0x24ca248c80f03aa 0x20bc24882dd044e) (w 0xab440781d50fde 0x1ea440c842083ab 0x7543f7882f0da6 0x7563ed82ad101e)) (q (w 0x203c1dc83d50cf1 0xf54420422783aa 0x112c2268257118e 0x110441a85d5107a) (w 0x13cc12688a7103a 0x86419b883b112a 0x20bc3f383b5076e 0xab640787ef03aa))))))) (q (q (q (q (q (q (w 0x17e4316826310a1 0x89c1cd8505055a 0x934453881d08de 0x20f43f787e709e6) (w 0xcdc41d88950baa 0xed41db882f0432 0x1fb2156c1d5101e 0xfe4126826f0712)) (q (w 0xb761da82150942 0x20cc116824d046d 0x1f9c16e8275114e 0xedc41782190fde) (w 0xab440781d5076a 0x216c0ff8850846f 0x95c1c4826f07da 0x1f9c1cd822d0562))) (q (q (w 0xedc41782190fde 0x11bc1568227076a 0x7544078237107a 0x181417883c8844f) (w 0x20ac09b88390ef2 0x20f441a88570436 0x9bc1c482b105bb 0x2074237822707f2)) (q (w 0x75441787e7076a 0x20ec156880f0fde 0xe62113c237107a 0x1442c7831305ae) (w 0x130c16e846d08d2 0x109c3bc861f09c6 0xfb410d883509be 0x18a4453883306ee)))) (q (q (q (w 0x8dc41e822704ea 0x1f9c1da83b70a0a 0x203c3f781d5105e 0x14641d82bf055a) (w 0x144113c89509e5 0x203c0ea882f076e 0x46c315805a846f 0x9dc25d84c109a6)) (q (w 0x121c1dc82b10712 0xab444a85e707f2 0x8dc225824d0fce 0x86402887ef0646) (w 0x7541da83b7105e 0x97c453405b901e 0x864028889500b6 0xed43f7882f0fce))) (q (q (w 0x1f6c0ea880f076e 0x85c186827e80a3 0x2f404e802880b7 0x211419140298176) (w 0x46e0b684d4817b 0x7220eac88b00b5 0x145a04ec09d0346 0x142c3b541c98c92)) (q (w 0x1443c642378a12 0xab602888b284bf 0x32c02887850205 0x14409b85608207) (w 0xa5614a8630857f 0x1aaa081c1ff0205 0x14440942d78c36 0xbc628682ac85bb))))) (q (q (q (q (w 0x250219bc0510f29 0xdde20481250816 0xe2634e82c70d55 0x1d8a1dac7e303e9) (w 0x19b21dbc7670a1e 0x1441ef43b981fa 0x1a0411a869c8793 0xf7e028856887ab)) (q (w 0x1bc2210c50d0e3d 0x4dc37d444187fa 0x14343b8444b8eba 0x121e02887e8889b) (w 0x29c02887f30c39 0x137e02885d88923 0xf361e685850c15 0x3da079c05101e5))) (q (q (w 0x1441a240f780a2 0xf8e02883e2868b 0x3c207ac05101e9 0x1442e440f180a2) (w 0xe16028838489cf 0xd221c0c0510701 0x1441a5434980a2 0xd1e02883468697)) (q (w 0xa9a1c3c051070d 0x14415442a780a2 0xaae02882aa8553 0x1f32282c0510f25) (w 0x14413c451780a2 0x158602888dc84f3 0x181a2b4c0510afd 0x1443d1457f80a2)))) (q (q (q (w 0x141e02885068b1f 0x234a2e4c0511201 0x14447345d980a2 0x181e02889348bf3) (w 0x23a2305c05111dd 0x14402c461b80a2 0x18a602888e480b3 0x24c2188c0510621)) (q (w 0x144001462b80a2 0x7e028801e8007 0x59a318c0510f39 0x14412d416780a2) (w 0x180e028860284b7 0x24a21bc051086d 0x144485409380a2 0x132602884c88c93))) (q (q (w 0x161a10ec0510439 0x1442f9458780a2 0x139602884e48be7 0x1aca2d4c0510b51) (w 0x14422b468180a2 0x176e02885da88af 0x3e20f7c05103dd 0x14436d40f980a2)) (q (w 0x1b4e02886e68d67 0x15d21c1c0510705 0x144142457580a2 0x1b6e028891c850b) (w 0x1f22373c05111d9 0x144025471f80a2 0x1b6602886d88097 0x320c7c051031d)))))) (q (q (q (q (q (w 0x1443a4400d80a2 0x1d9e028880a8e93 0x1f423b5c0510fbd 0x14448d477180a2) (w 0x1e1602887968ef3 0x240a2cfc0510b3d 0x1443ad478d80a2 0x1e4e02888fc8eb7)) (q (w 0x23e23cac0510ff1 0x14430e479780a2 0x95c457838480a3 0x133606288f3099a) (w 0x1d5410c833109dd 0x5bc44a461d852a 0x5be17187550c3a 0x86c02e82830d59))) (q (q (w 0xb8c14982b1056a 0x1a341d484cc8507 0x9ec39a81050d5a 0xdbc33a82830b12) (w 0x1d5443e8895069a 0x17520b7c2e302de 0x1d7a0b7c16f06d6 0x43433082911192)) (q (w 0x19d4054816f0e52 0x1d7a141c6ad0216 0xa461a682231142 0x5d410683e10a05) (w 0x92407280e70382 0x83c2db830b0752 0x18841a582c1011a 0xa0c1ae83530522)))) (q (q (q (w 0xc540ff80c31186 0x1c643a984dd091a 0x202440f87e10a82 0x3dc2a387f50a8a) (w 0x18c08586750152 0x5bc394810d0cc2 0x1a32046c7110d5a 0x23604680a9820a)) (q (w 0x23ea072c44709e5 0x1b340f982a70902 0x15142a487e10fae 0x16440ff80c301ea) (w 0xc7c37287110d5a 0x22741b2868d01ca 0x5bc39482bb0eaa 0x1ab2073c08d020a))) (q (q (w 0xbd433080e700c6 0x2360b78729011a 0x39e23f86b107f1 0x127a0b7c92b0691) (w 0x12ec44e889501ce 0x1dec34b40e79086 0x11fc24f41758a9a 0x225444e83f90383)) (q (w 0x45a106c6b10812 0x1074171884b0466 0x45e21d8953083e 0xb8c13588451049) (w 0x2254149849e841f 0xdfc34a4233908a 0x3cc34b86a70d3a 0x17142e087b10f4a))))) (q (q (q (q (w 0x13b42128175068e 0xd3411983950182 0x45c10782fb06de 0x29407384bd0132) (w 0xefc44e40a5841a 0x4dc2b340a5814a 0x13a4207860081cf 0x18f431a40a5814a)) (q (w 0xd9449940a5814a 0xd2a052c08d014a 0xa5410c41178fee 0xfe2106c42d0946) (w 0x127c21d84a30902 0x4141f384f30786 0x39431e820d052a 0x23405285010baa))) (q (q (w 0x175431e80a51116 0x862046c0a507ca 0xfa41f2849f07ba 0xa9a052c36506d6) (w 0x1d242a484ad0fae 0x16b41bf420d81ee 0x1a9c34e869707a6 0x5d412b8159041a)) (q (w 0x126413f838f08ce 0x85c19585510576 0x222c31a887d07d6 0x13cc212810b021a) (w 0x212405285d509de 0x23425283fb0006 0x83405288a0841b 0x29604684a51092)))) (q (q (q (w 0xf52106c88b07d5 0x1a5a119c71d0606 0x59c2e7852b10e2 0xc0c27d83a903fe) (w 0x92634f86790d32 0x15143f088710ddd 0x1a0c336877103fe 0x42c04682490962)) (q (w 0x14f2141c0a5020a 0x1072079c0f30b36 0xd3410d85bd0ffa 0x21b43fa80d30696) (w 0x5d407985450a8e 0x42c05282490876 0xa460468303020a 0x8cc11182350d0d))) (q (q (w 0x95c1c042338606 0x8cc43e87ed0736 0x34c1a5834d0436 0x15142a3881f0fea) (w 0x924181829101e6 0x8ce082808d014a 0x29605282830e05 0x42c05281750465)) (q (w 0x8ce03180f6814b 0x125211ac073056d 0x174c302881b051a 0x11141b84249859a) (w 0xaa2141c4f309de 0x30c07a428d9046 0xa5637080f68523 0x22c43242c180c2))))))))) (q (q (q (q (q (q (q (q (w 0x5240c6408b863a 0xb363d88506831b 0x64217ac49303ad 0x20242e4430b8926) (w 0xd4e0b086068657 0x229a1aec3630791 0x1dda125c2510496 0xc0c26f4251833a)) (q (w 0xdbe181838686cb 0x1be21d806f0b79 0xa36031828d0465 0x5e410c8589091d) (w 0x5dc0f943718396 0x6ac0ec417782f6 0xe060d5804a82f7 0x1ba21c7c06101e9))) (q (q (w 0xf0e31f870b0aea 0x3ce3b380f30e05 0x40a110c2210825 0x24ac1a541038752) (w 0xcae19584fc87ab 0xf7612f852901e9 0x45422f43e180e2 0x1f5c2ec43e58222)) (q (w 0x1026173849e87d3 0x1762207c43f0941 0x142c195441d8bfa 0x9b41d2432b88de) (w 0xe9616d82b5056e 0xe1220fc2d51035 0x78c2c744478746 0x123e19b861e88cf)))) (q (q (q (w 0xa9a251c10b02e9 0x142435744cd84ae 0x22f418987e489bf 0xb6a281c3db0732) (w 0x25403b84bf0662 0x140c1c58433023a 0x25615882b906ee 0x9445e83bb1259)) (q (w 0xac415c8503012a 0x1b5c23c402586ee 0x20a41ef81910326 0x94c45e812f09e2) (w 0xe6425a800305be 0x1dcc3f3825907b6 0x12403980470866 0xac41bb8025000a))) (q (q (w 0x2192012c2b900ba 0x52c043831b007a 0x5c403828502ce 0x186c12f852901ea) (w 0xb7415682410186 0xd3c1aa859c810f 0x14341d782dc812b 0x59e06584468297)) (q (w 0x88c0b7c16f04bd 0x94e26286488483 0x2032158c2ef1115 0x179a169c2cf05a6) (w 0x107422f42df86d6 0x1ccc06a870e8637 0xe2e0d5860686d7 0x17cc1edc7e30629))))) (q (q (q (q (w 0x142c12f43df8356 0xc5406180ee883b 0x4dc292848681df 0x13cc45084250ebe) (w 0xc5600186fd069a 0xd5c33a810b0e85 0xc5618a876d06be 0x2343b6835f0b29)) (q (w 0xc5618a850d0e86 0x1cd21b8c47f06e1 0x1d5406080d506b6 0xb3412744478d5a) (w 0x1da4046876c849f 0x1a3222fc50b0a12 0x3d4061850381fa 0x141c05387b10cea))) (q (q (w 0x1c437e850d07ae 0x1652292c0030d5a 0x1d0c22f83d7014e 0xc37e86ad0a4a) (w 0x18408486608a4b 0x30c2f980f50cea 0xc37e87110d5a 0x117c05485070f62)) (q (w 0x30c28186748153 0x1bf435680f50b1a 0x42628685070f62 0x10a40b0846f0b2d) (w 0x35422387350eca 0xfd435687550182 0x1ec42fd810900ba 0x1ab43b485070b92)))) (q (q (q (w 0x149439480030dfa 0x2a43a1850d0e22 0x86c18a85988213 0x18433082e7056e) (w 0xc37e86ad00ba 0x143438885250e52 0x42608480a90e86 0x42435680b30a09)) (q (w 0x1bf405487430a1a 0x42613a86e28153 0x63a18ac2750ee9 0x18428b444780c2) (w 0x2cc08b826088bf 0xab419983468a07 0xc12156c4870fea 0xe841c14305851e))) (q (q (w 0x4a413288c88667 0x213444e837484cb 0x1ac445088c9065e 0x145c350432f877e) (w 0x15821c1c7410ede 0x14241e743a187b6 0xf6e0308640879f 0x1caa223c0c3088d)) (q (w 0x112430045258a12 0xf261ab83c88893 0x1de211ac2351059 0x144c20f453d8a1a) (w 0x9ce41b8272883f 0x272124c5130491 0x1411a409d83ee 0x1506286878c846b)))))) (q (q (q (q (q (w 0x1e82045c2050115 0x143c006454d840a 0x2760ed809c801b 0x1e4a129c50904a5) (w 0x26c15a450f8a26 0x7f4217409b8eea 0xa4406188c083fb 0x144e0ac8748885f)) (q (w 0x177a2b3c5090cc5 0x1c4a2c7c00f00c6 0x142c34545918a12 0x1f541f183d08b2b) (w 0xd7435745979256 0x1a821aec6a1104e 0x8ae332869f0456 0x1d140f180a70ad1))) (q (q (w 0x15a637886a10cde 0x1c022cdc0a700a1 0x16b634e871d01aa 0x1326264845101e9) (w 0x1a822dbc0a70e91 0x29c30d45bd8a1a 0x2222e2c6f10cde 0x119435745cf837a)) (q (w 0xe8c04344658d4e 0xe8e2478464810f 0x1aac32281e30c05 0x1a9c34b86af0cca) (w 0x88c1a244658d42 0xe5418b8398891f 0x175613b8816862f 0x1a9a2f3c21b082d)))) (q (q (q (w 0x13ca300c6f70166 0x1dcc09e460392a2 0x20141a2413d865a 0x8c430b8600865b) (w 0xd1423a8347068a 0x5d41af82408463 0x83c10646018cca 0x83e04684de841b)) (q (w 0x4f621d813d1141 0x1a7c10781030d31 0x1a9416286791116 0x98c34c420f894a) (w 0x142c19b862d0c0f 0x8c10786ab05ae 0x1a9416286790736 0x16602c86988047))) (q (q (w 0x1724316852b103e 0x222c34f83370a0e 0x8c35682c50cf2 0x185e35286ab0a16) (w 0x1abc34c81ab0799 0x8c3568617027a 0x19e4445869f0d2e 0x94a011c6a5058a)) (q (w 0x1abc1cd83e70952 0xe8c355413d8d5a 0x8c33281e3027a 0x1ab443584df0d5e) (w 0x8c209ec10b0d2e 0x14ac02c4231869a 0xcdc28388070c5a 0x1a7c355850b083a))))) (q (q (q (q (w 0x1a9416286791116 0x29409e40598d5a 0x4f6107805980b2 0x130c27f81ff0d31) (w 0x18b416286790736 0x1a94355850b066e 0xfb41bd420f827a 0xe8e41c84190d5e)) (q (w 0x95c1c284fb0d31 0x222c34f839b11e6 0x8c20e8807058a 0xe1609e86a50d56) (w 0x1a9c34b81370745 0x142c2ec87a50046 0x164107813d0d56 0x8c1c284750006))) (q (q (w 0x8c16b86068047 0x18b416286790736 0x1a94355850b066e 0x19fa011c3e7027a) (w 0x114202cc0c509f6 0x58436d40c58962 0x4600886ee827b 0x83e357835f0cc9)) (q (w 0xafa1c2c0a50b29 0x1842035c15f00d6 0xa5c46440af815e 0x85c1b842978c5e) (w 0x91c0c3849686e3 0x186437c4187848a 0x91e0b087b6848b 0x92e150824b0431)))) (q (q (q (w 0x862150c05d0a05 0x139217cc2f90c76 0xb2431843a386ae 0xc0c06a8386879b) (w 0x1cbc2018752870f 0x97a200c4070802 0x86c15044038b2e 0x1edc36f85e28543)) (q (w 0x4b2228c1610f86 0x47c2a986df057e 0x11440cb819b0a36 0x1e3a08fc1610c96) (w 0x11460978159122e 0x26004842d099d 0x12420e0c2d90381 0xd5c29e442d83c6))) (q (q (w 0x10dc0f187fe8953 0x205420f4437814e 0x29c22f44b1833a 0x133e28c853088bf) (w 0x15243f5830b088d 0x42423b430b8522 0x14142fe81e0888f 0x233c14d41e18bb2)) (q (w 0x95c2df429b8736 0x14660f181d688ef 0x5dc0b480850abd 0x19da0b4c1f303e2) (w 0x7fc10e41778a12 0x14c6262832a843b 0x14f628581ff0b0d 0xe361fb89050719))))))) (q (q (q (q (q (q (w 0xe761ce839f1019 0x47a0f7c16103dd 0x17f40d581a30352 0x141c2ec81ef0ada) (w 0x193403186ec823f 0x1abc27286a080c7 0xe7e286866e8353 0xf42272c51107c5)) (q (w 0xe0a1e8c66f0156 0x120c32b80b300c2 0x30c32d43838de2 0x1414309861b0a0a) (w 0x184086865c8907 0x78c17a84368a23 0x12bc04642f58186 0x142c27a873f0f7a))) (q (q (w 0x1f8443681f10a1a 0x10e41f880f10a8a 0x444290851b0bca 0x4d4098818b02b6) (w 0x1c5c3a58493026e 0x236001817102c2 0x1d8c28680a50e7d 0x151c3ec82f481e3)) (q (w 0x1a2435485f3014e 0x1c5c3a586f9020a 0x14b42c5850d0e7e 0x143439f870d01e2) (w 0x12c0ed808c81e3 0x1444053830b0a2e 0x1a2432e86d70d52 0x42c082810d0ce2)))) (q (q (q (w 0x1c3438b874b0df2 0x1cfc078848d076e 0x1434382408d8a1a 0x56e046816101e3) (w 0x1bea17ac50b0cbd 0x143426d43b78a16 0x10de285874e87e3 0x1ef2249c50b0d55)) (q (w 0x2942c844db8a16 0x136c046816102b6 0x56e286873c811b 0x136e410810b02ed) (w 0x1cfa27ac50d0cad 0x143437845118a1a 0x14b405985bc8a5b 0x161e28486fe8abf))) (q (q (w 0x137c2b382c1014e 0x13222c5c0a509b6 0x161a1dac0c5076a 0x159c26d80610096) (w 0xfca025c10d09be 0x12de08d86b1096e 0x12dc0ad80b301cd 0x208422681a1011a)) (q (w 0x117225bc5bd0a5a 0x95c09b841708f6 0x11b4212815b0436 0x169446482b7056a) (w 0x108427a82e70812 0x12dc02e807100c2 0x1444410852d0b7a 0xad220bc08d089a))))) (q (q (q (q (w 0x1c429284b901d2 0x17405f80a509be 0x18408682f488f7 0x4342b344b78926) (w 0x11ec46484df00c2 0x6da05fc4b7017e 0x218c10c81270c4a 0x85435f82b50526)) (q (w 0x12de086807688f7 0x171a264c1b90016 0x132431282190f66 0x49c0da4027804e) (w 0xa4c4168863000e 0x9c20d87ed021a 0x128424f83bf08f6 0xb141da4007842a))) (q (q (w 0xde2149c88b004f 0x4141da821f042e 0x1c14983eb0216 0x137c1df81a1042a) (w 0xce40da40078b22 0x113c07483b50246 0x6841f58255020a 0x9ba074c59109be)) (q (w 0x84c0db81b50132 0x3a40cf8293024e 0x127c250800707f2 0x164426f83bf0342) (w 0x137c1588026800f 0x6e2013c2ef0b22 0xed413f805b0132 0xb8c44e8027020a)))) (q (q (q (w 0x137c2c8800705d2 0x1e05283bf0342 0x9e14a80ef08f1 0x414086838502ea) (w 0x16e24982370216 0x23420b80bf000e 0x142c3ae40078342 0x14ac07681f48133)) (q (w 0x116a074c56d074e 0x17c42ff83510da2 0xfbc07881ab01d2 0x16f4288808d0152) (w 0x1082074c52d026e 0xaec0bc806107a6 0xfc4179848509ea 0x12f42e8816d09a6))) (q (q (w 0x16f441080071022 0x13d2076c41107f2 0xfc40c982f300c2 0x5b42d984d30ada) (w 0x23407684bd0ba2 0x4dc2de8821000e 0x3a420883f90a5a 0x3a62868684800f)) (q (w 0xddc14b8603065d 0x1c0ad40ed8876 0x16da003c82101da 0x159c26f813700c2) (w 0x3b605284db0b0e 0x10ba077c5090ec1 0x14243dd412380c2 0x29c07b85450fc2)))))) (q (q (q (q (q (w 0x29426d858709be 0x1e00380bf020a 0x169205fc4c10151 0x754054416d884a) (w 0x6d6285870e833f 0x41424985950522 0x64c2b58529089a 0x2fa0dbc007011a)) (q (w 0x6e617d83ed0956 0x75617a80610925 0xb0423c81ff0245 0xedc046805b03a2) (w 0x124c082859505ea 0x113408681d5036e 0x77c0eb4007800e 0x2942bc405b8262))) (q (q (w 0x9c22881d8811b 0x27a013c00706ee 0x3e4219815f0026 0xbec1a581ff0436) (w 0x68418584c1032a 0xfdc1bd84d1004e 0x1d6c06183df0152 0x1f643fa805b036a)) (q (w 0x124c05380f70a8e 0x10dc17a81d50b2a 0x294082810d000e 0x6ac0da4027811a) (w 0x17942fb823f040e 0x7640eb81bd0a42 0x6640ca87d9110a 0x142c28b85470d8e)))) (q (q (q (w 0x264053813701ee 0x10dc17a81d50926 0x1374013800708a6 0xedc04680a5021a) (w 0x135c1bf4027814a 0x17043eb87a507a6 0x5ac112809e80b7 0x149414682a70082)) (q (w 0x8dc22982bb05c6 0x1f5c08685670b0e 0x23626f80f70a92 0x84077821b0bd1) (w 0x4c01684150286 0x6ac04f80a9040e 0x1284212859102be 0x14842ae85e5011a))) (q (q (w 0x78c38d87570a5e 0x1f6444281d903ae 0x6543a485470222 0x18405380f70332) (w 0x4342b384df08be 0x114c11b858702ee 0x4e0dd8027000e 0x161c2c8838109bd)) (q (w 0x5dc2c381e30043 0x236054802d804e 0x2660c581890b15 0x234052c3f7012d) (w 0x9c2c3813701de 0x1b0c04c8007024e 0x624086858a811b 0x174402140998316))))) (q (q (q (q (w 0x8405485eb07ee 0x4bc003804b0342 0x2642c3813701de 0x161c0bb81e3011a) (w 0x1642010c0270026 0x41434784df07be 0x9c010858702ee 0x12643128042811b)) (q (w 0x23405485eb07ee 0x4dc077812f000e 0x10e01380130b0e 0x1a3c26f81cf0741) (w 0x12e2c381050096 0x29405485910356 0x49c2c3813701de 0x9c00380430026))) (q (q (w 0x4e01382370042 0x6ac016804b0325 0x60c23480a902b2 0x1fac3eb82a704ae) (w 0x161c26f859b0a92 0xaec2c8826902ee 0x127c171852500ca 0xf3c24086c30ace)) (q (w 0x9c11b80070026 0x1f5c26684688027 0x8cc3a4854902b2 0x3bc2b382bb026e) (w 0x1b0c24f85250aa2 0x8dc0038893034e 0x161c26f80a70026 0x8a2010c02702ee)))) (q (q (q (w 0x1b2c0ca80410356 0x1d240ec81db0eae 0x114c248842d08be 0x3dc2a387d9000e) (w 0x14243ab402d814e 0x86c175802c8087 0xd0c14682a70152 0x10fc15d82e30a4a)) (q (w 0x11241098145081e 0x1f5c092802108fe 0x161c05380f70a92 0x4342b384df00c2) (w 0x9c0bb8013046e 0xf7c3494021800e 0x1a3c2c885530bee 0x76c0f1851b0a42))) (q (q (w 0x117c0eb8111032a 0x84077813701da 0x12340a28453020a 0x151c44287d90086) (w 0x1842c380a701ee 0x4342b3817709be 0x9c00382370026 0xfec04b40138216)) (q (w 0x862010c1270a02 0xd22013c3f1063e 0x56a016c22300b6 0xa5c3ca84210446) (w 0x157c4a880c306e2 0x4c2de80f101d2 0xd3407e80070f82 0x1132021c013089a)))))))) (q (q (q (q (q (q (q (w 0x170c013404b8026 0x64c1f681590a96 0x152444287eb082a 0x18414881370a8e) (w 0x3c427a80e902b6 0x228422285bd0a5a 0x13cc212804b01ca 0x4c08380fd0086)) (q (w 0x1eb2013c0070f82 0xb9c2104043863e 0x4c030807109ea 0x1e9404085c280b7) (w 0x764073857b02b2 0x2a2032c137000e 0x16c03281ab1266 0x127410c815b084a))) (q (q (w 0x1204465862f093e 0x1c3e0804307e2 0x16f405380f101ca 0x4c013839f0a5a) (w 0x16c28984688087 0x841f88485051e 0x29c0728411026e 0x9c1cf852d0b7a)) (q (w 0x10c23f82170026 0x22840ad4021800e 0x4c22680130042 0x122428683d08043) (w 0x1e94495837f0842 0x4dc0ec857b0afa 0x56c21282550932 0x2a40d586b109da)))) (q (q (q (w 0x16f405380f1069a 0x4c013839f0a5a 0x10e003804b0042 0x9ac21080710059) (w 0x56c23084ed0932 0x11fc02182f906f6 0x1c010834d0f82 0x12c29685bd014e)) (q (w 0xb60098027073e 0x68425f832706e9 0x10542f883a703b2 0x29c010842504aa) (w 0xfb4013839f0b7a 0xdec1fb815b026e 0x10e009852d000e 0x6ac032805b093d))) (q (q (w 0x56c1fd80a9012e 0x13b4212843b0086 0x29c0788007005a 0xe7c025852d0b7a) (w 0x55a013c013004e 0x9c274849d0902 0x208400380210096 0xb34003c0030026)) (q (w 0x8600385068027 0x1412013c00707b9 0x10e059802d800e 0x2002025c00707c1) (w 0x6a202dc2770776 0x1abc332838906c6 0xee01d86ae80cb 0x2a2038c4bb0151))))) (q (q (q (q (w 0xfdc0544081897e 0x25e25283f2811b 0xf8a04cc4b50151 0x1c27040a5800e) (w 0x39e00384e281cb 0x2a2074c30d0151 0x1c24a40ed8626 0x3c600384fc81df)) (q (w 0x13fa07cc0071035 0x13440544123800e 0x50e0038496824f 0x2a20a2c4a507f5) (w 0x9bc0544157914a 0x57e003857e82b7 0x2a20b5c0070b31 0x1c19b41778f02))) (q (q (w 0x64e00384348307 0x17220d3c007090d 0x1c12f41b5800e 0x6ee00385d8836f) (w 0x5420e7c0070c35 0x1fc40544151800e 0x5360a680a883a3 0x96a0eac0070c61)) (q (w 0xd0c05441db800e 0x7d600382dc83bf 0x108a10bc0070795 0x1c44b421f894a) (w 0xae252802a844b 0x115a0e6c1cd0151 0x1c2ed4229800e 0x8de00386b28467)))) (q (q (q (w 0x1b4a11fc2590151 0x1c2ba4255800e 0x96e00383d684b3 0x1b6a12fc0070509) (w 0x1c3734269800e 0x9fe00386d884df 0x1e12142c8bf0151 0x1c131428d800e)) (q (w 0xa3e003859e84c7 0xafa149c0070f2d 0x1c0814295800e 0x1c1b241038152) (w 0xafe00383c28563 0x902160c0070715 0x1e6c0544241800e 0xb36003831a858b))) (q (q (w 0x21a012c0250151 0x1c1e44087800e 0xab600382ac85bb 0xcca0b7c00702dd) (w 0x99405442e9800e 0xbae40880a884cb 0x2a20fec00703f9 0x129418b42ef8b5e)) (q (w 0xbd6003860085e7 0x119a17cc00706a5 0x1c2b4430b800e 0x93e003824e861b) (w 0x61a189c0070b89 0x1c0354187800e 0x4f6003813c80d7 0xf3218bc4a50801)))))) (q (q (q (q (q (w 0x1294201431b800e 0x1c0f0431f800e 0x2a61c680a883c3 0x7ba197c00707d1) (w 0x1c08f41ef800e 0x1e0038482823f 0xea40ff822903e5 0x130c09140cb8196)) (q (w 0x6ec1f7856283e7 0xcce2c280f08453 0x1aac350879f01dd 0xd0e02e8860866f) (w 0x1c3438587a70dd1 0xd4e080867c8693 0xbe21b1c50f0dd9 0xd3417843658356))) (q (q (w 0x22ac1484371875e 0x14a4086869706eb 0xdee374867d036e 0x19f41bd83710de1) (w 0xdee1d7821c86e3 0xdc21bfc1830ba5 0x1fd40d34381820a 0xf41b740d381a6)) (q (w 0xdbe0308258807b 0x18aa1c2c5d301f1 0x6dc0fa85b10c52 0x1bcc0ea834f06aa) (w 0x114c163837d0dd6 0x182c3fb80f48713 0xa9428f85b500d2 0x2b4058859d101a)))) (q (q (q (w 0x29414583ab0717 0x1ad437982dd06c2 0x77a1c6c37d0dd6 0x3940ad84250426) (w 0xd1417d82850986 0x174c2eb87fb0efa 0x228437f8803071a 0xa7c37a808d0152)) (q (w 0xaf41c540a987b2 0x1bfc40183a306c2 0xdf437586b50de6 0x56e0db87d507b2) (w 0xbbc09383ed09f1 0xc64074815b06d2 0x77e0d3888502ea 0xaec17680630551))) (q (q (w 0x104c212849b053e 0xa16482847f07da 0x56c16e831d091d 0x24ac1ec86ff1006) (w 0x180a0adc1b70faa 0x8640ad84450dea 0x16c444281df050a 0x5d437a81b7034e)) (q (w 0xe2437d80a90dee 0x128c37840a98dd2 0x5a42e540a98152 0xa4402580690546) (w 0x41433e80c303fe 0x149c3f086f10f62 0x16a40da850f0042 0x1bec37486eb0d6a))))) (q (q (q (q (w 0x109419f80b108a6 0x86c11186f702ee 0x3ac0e6415b8152 0x241421e821901d2) (w 0x1bdc046817702b6 0x1bd4054821b0446 0x175419c86b6811b 0x844054c5ed0dea)) (q (w 0x3ae1368371077a 0xef413682d90151 0x952054c3710422 0x1bdc135825702e2) (w 0x1bd4054824b0df2 0x15cc2fa819282b7 0xeac3be80e50486 0xbc40d381d50516))) (q (q (w 0x104408d86ff08c6 0x1bc41a686eb0de6 0x5a604b86fb0702 0x56c0bbc2bb03a9) (w 0x1bec054824b02d2 0xe04378834d0dea 0x1bc41a681768153 0x7ac195415b8702)) (q (w 0x117434b84a7115a 0x3641c88257118e 0x104403a801f0d6e 0x24ac294815b08de) (w 0x17ec12586f9036e 0x155416a864d036a 0xa2c1d582d1101a 0x19a437586f303aa)))) (q (q (q (w 0xc9c374805b12a2 0xe6c1b886f50432 0xd341c086f105e2 0x594133405b853e) (w 0x1bdc122822908b2 0x11bc1be86e900b6 0x17ec37a824b0df2 0xb4440685a3036a)) (q (w 0x754178828b0756 0xe04378829f069a 0x116202dc6eb0de6 0x1bdc12282290c4e) (w 0x1bec2d1846f0df2 0x8ec01a80bd101a 0x1bb437586f30426 0x1b3a01ac0970df2))) (q (q (w 0x92c01a805b0152 0x754145815b0dda 0xeac37a81b50bf6 0x1bc41fe86ef05e2) (w 0x90201ac34d0702 0x23241a686f702ea 0x1bec37a895102b6 0xd340ea8035058e)) (q (w 0x76a01ac3810de2 0x88202dc2ff064a 0x7f40d740758486 0x3940de83070502) (w 0x9e42b781db095e 0x16c03a857308c6 0x1ad437986f7048a 0x754178828b0dd6))))))) (q (q (q (q (q (w 0x1df41c086f1069a 0x20240d38615110a 0x16e37c86ff036a 0x64c29881c503c9) (w 0x54c2b985830bea 0x118c13c80e50486 0xd3437586f30756 0x1bfc14583810de2)) (q (w 0x2f6181801e80eb 0x1be403a80b706d9 0x10441fe86ef0496 0x75417886ed0dea) (w 0x1df41c086f1069a 0x110203ac035034e 0x2de377834d0702 0x1bb403a824b00b5))) (q (q (w 0xdb407d864d0592 0x75405b83710dea 0xd41c086f1069a 0xd41c080a2806b) (w 0xd4075836280b7 0x75415d83fd0dde 0x1d61c086f1069a 0xfb448281690489)) (q (w 0x1bc41fe86ef006a 0x1d437d834d0702 0x5a40b986f68147 0x69c442805b09ba) (w 0xb0c32985f50146 0x1b3c03a80a90dda 0x1bcc0ea83fd0dde 0xe04378834d05e2)))) (q (q (q (w 0x11fc14e405b8dd6 0x193402b805b04e2 0x1bec05486ed0592 0x1bbc1cd82bb00ea) (w 0xd341fe82f103aa 0xd41c086f106e2 0x78c13c40358d9e 0x16e30a81a680af)) (q (w 0x8a203ac3d5036d 0x102c3e740a388de 0xbec1cb40a9881a 0xbac0488782816f) (w 0x10c433340918256 0xbf40fe80e503ba 0x1d643c5821f04f2 0x1c5436083ff1092))) (q (q (w 0x4ac09483d90dea 0x60c316861f024a 0x24604887510e12 0xefc04887c10e99) (w 0x3660ce836e8123 0x153c06c810d001d 0x1d4437a800306ee 0x177c048873b0152)) (q (w 0x3e0958129024a 0x49409580430bbd 0x163a054c6f50252 0x49409580a9021a) (w 0x1c8c048873b0252 0x4c3b5400f801e 0xc15982588123 0x1972054c05d0c46))))) (q (q (w 0x194432c8647023e 0x4dc0bd40eb8c9e 0x24435386970d32 0x862048c1a70fb2) (w 0x3c19140fb801e 0x4a60078772824b 0x10a2095c00f0775 0x3c31a4153801e)) (q (w 0x59600787e682b7 0x9720b4c00f02f1 0x3c17b4173801e 0x5e6007882482ef) (w 0x1ba0c9c00f1115 0x3c141406f801e 0x77600782da835f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,46),(3,702640709861367830),(4,75264524642111064458494120),(6,544997684231733304),(7,229),(8,119850391560219),(9,287),(10,1188999232510689289),(15,103375185313602399072010312),(16,432),(17,123709890822174),(18,69823620530027545866322034),(19,2080587790),(20,25577393810344079191474197003519500690074068238353),(21,136904701190259),(22,2080555022),(23,1058466322915647630),(24,136349643120698),(26,14563565622),(29,1116976276981882910),(30,12765664862993681342475),(33,3691241486),(34,8892389113150192607367),(37,43433863667738),(39,1585329197751697487),(40,1288072927291629590),(43,544998782736457753),(44,85768014127131),(45,371),(49,927820691699654671),(50,74962256262181965846552606),(53,3800385095994014294027),(55,9187577559523358728417),(56,134155586912370),(58,5503500310),(63,1053965468308422745),(64,134154512908402),(67,247617327665806401165731291165),(68,282270278373146871828672757766),(69,2028471242300489109506482273075206),(70,71032472089717540651261975),(71,1950089428668301334),(72,8486484137797715615766),(73,1585351189058035742),(74,15052993577442018426946),(75,15705333875),(76,134705409843314),(77,8744783628215493673102),(78,126034796605192810220724249),(79,2028404386284037923462673126735878),(81,517976086736068650),(82,193520556769360),(84,72543186786528433826881566),(87,1396148323769171987),(91,990912324880195659),(94,846849518568709254457613467720),(95,124258908258418),(98,119857236664347),(101,114860719424477891580616733),(105,63228026224662),(107,123623216890462264161845258),(108,4169428061659701960721),(114,1693419988130267224),(115,1693419988130267192),(116,120410819158130),(117,70727473618686032688177168),(118,120410684416114),(119,1657386792527724592),(120,208914994790460),(121,1288149350664626198),(122,157232243359758),(123,157232243326990),(124,193520556802128),(125,14228750536),(129,62678270173213),(132,8670996659618042208395),(137,203417369329699),(139,157785422086166),(140,8670987639219748421766),(141,1121528814071767266),(142,124804368777350),(143,2292177234606626555610944575389727),(144,132506856513705),(145,208914994659388),(146,1121528812595175628),(147,136905641074802),(148,14832836817),(149,121510733349021),(150,194621209362531),(153,2089335797133173826439968242941962),(157,1540294300586934342),(158,481918149437284378),(159,10847144907794660253702),(160,129208119345182),(161,1657386792259289136),(162,15436898419),(163,284754017687061764280986845209),(165,6510215197),(166,990912325082046578),(168,63140763971218915807341201539184787522),(169,986402131404865678),(171,1017933926604423282),(173,1085491220020134100),(175,66524144877593),(178,1013431426891784399),(179,12765583798203610259485),(180,132505379938511),(181,48383209693215),(182,132505043869801),(183,5906153494),(184,128646484713515),(185,986399382491603098),(186,1245207),(187,1085484072322023622),(188,9187491979034602627275),(189,11437499272096353927190),(191,128452353101016640017219596),(192,1080977166776803382),(193,413),(194,113253321924623),(195,34155438284886500071055374),(198,11142090152090762821673),(199,1771099123350428139534),(201,123709890977992),(207,579424855459297241115255177330),(211,420),(212,1117015858796429342),(215,1121528812863643852),(216,11289920813158069854226),(217,13208332681419029930031),(218,416),(219,428),(220,97863179329587),(221,424),(224,132506923425997),(227,136905372598473),(228,111833755868118619773624370),(229,1121528814205788361),(230,124258907996274),(231,2080587798),(232,777500097263769101223275757627),(233,11437499272096421175334),(234,6510280784),(237,63779392733266),(238,116562259992721),(240,62871780058454819286016022),(247,2170465435548038798584885272657951),(249,208923651702844),(250,6510313552),(253,960671695881713977011655163933),(257,262473514573395310948597170186),(259,194621209395299),(262,5050916747929848845424482691178696),(263,136349643120670),(266,132506655137993),(267,3579082725447916797974),(270,544998783004925981),(274,1693419988129873945),(275,1121523865866739916),(276,517973337956999210),(277,1117015867521171486),(279,7674777890850203615367),(280,1540357530962214994),(281,481918149437308975),(282,114363102445707),(283,53332421509149),(287,1058472919582457970),(288,56630755057686),(290,1053968764360220726),(291,91277847448039477437923375),(292,1855545175393804336),(293,8670996655769617293516),(295,50031738740750),(296,11142342353119804121105),(297,66528171884636),(300,463901001410535438),(301,43433863667734),(303,53332421484570),(304,157233854013454),(305,1711427238203187229),(306,9187564043226246914162),(307,12175256455500821782538),(308,32989308600346),(311,43432789852177),(313,1053963273782313099),(317,1035948324778795213),(318,299615645683329272013247643682),(319,517946946456313882),(326,66527433523256),(327,927827288299659286),(328,1288061931101593614),(329,50031738740758),(330,463901001343385614),(331,136905372786893),(333,827010140613364059372920627214),(336,896294946431492127),(338,123615100291544634567647238),(339,1504246261309063182),(341,1504245711217672206),(342,986372987299758102),(344,63228093358106),(345,1080943078694838302),(351,11142887389280432676878),(352,517946396431958042),(354,136904768397426),(357,8855491110952751194142),(358,58830449360938),(361,117269494288329120636485649),(363,131957099700254),(366,193522167455836),(367,136904701649097),(372,53332421337119),(375,1121520566325100658),(376,6510313560),(377,986399379404505203),(378,684613670726656030),(380,481917599077490714),(386,129206643695786),(388,262466865186225991416331493382),(389,544999332492271641),(390,1117015863091527730),(392,486442091439153181),(393,1008889885857407002),(394,1058466322848489614),(395,203424281813093),(397,53332220174353),(399,8265123192968470724630),(405,63779258589244),(406,194069708554310),(407,335),(409,173180866887740),(411,111230030850586753274085406),(412,120960977551507),(414,11142315338119445266446),(416,14351864145614343323654),(417,113812741693455),(418,188022394601542),(419,188022394601494),(420,108207494967626950399967279),(421,188021991850006),(424,13208386729564038815782),(425,9731227676),(429,8670996655768945770638),(430,12987624843750588792857),(434,4243233054552609906714),(435,16174129233),(437,1080983764852793371),(441,932325396946477110),(442,10552186160947422027805),(445,544998783340470301),(447,353),(449,72544035688037144687140895),(450,226505905635408),(451,12765664862996902928415),(455,1288055334031802385),(462,117269494288334069109948482),(464,265739867886166038),(465,8120967248),(466,69823878784447326914224270),(467,3547447),(476,119857304256536),(480,6442696720),(482,1585329197751689233),(483,62127843434526),(493,74959009274872694298632207),(498,199018785882147),(506,157233854013466),(508,15705358563),(510,6510305368),(516,132506990534801),(526,3506289),(527,1585329197751697425),(540,117570471193471488694116358),(545,11437499272096421175318),(547,1058471271926030543),(549,1080990361922691111),(554,1103511116020621519),(562,74962256289213459215810590),(570,126457662201886),(571,1558357078010716186),(574,130306826453197),(580,8671005662968268054728),(581,127001244287006),(583,1540287703315791951),(593,1843223),(596,193522167455773),(598,1035941169227751463),(600,34155733486820580630077454),(603,123704655822982),(604,132505044328590),(611,1040445877025063113),(615,9777071615334374522886),(618,1121528813870399656),(619,16174096465),(620,1414162722278776874),(626,1585333595798175824),(627,1585329197751664657),(637,85768014356507),(641,369333656042594318),(647,62128917250127),(650,1035941727305842822),(652,11437526291493953937430),(654,14942159955973048975366),(655,15089733908562725388294),(656,15089887040847405711394),(657,128108541304966),(660,3514655),(661,3547451),(665,2203913),(666,119852807479319),(667,3350797),(668,3514641),(669,3547409),(670,508939196841566234),(671,3514649),(672,6510280733),(673,3383583),(678,284756435243629658348332335110),(680,113259361722383),(681,3187043),(682,3187015),(683,990912328437547147),(685,12765583798204147130397),(688,1288061931101593622),(690,3383599),(694,3547439),(696,8264848462943088795663),(708,1121528814205984976),(710,10551974489564368805902),(713,1058469622188712090),(718,15052993570294320398402),(722,132506722099345),(725,8855139796090580492315),(726,119860592492571),(728,3514703),(732,127006881923177),(733,136905573965977),(742,1396146674501730335),(743,282270278373169389826809610246),(750,10268442678),(752,10268131344),(755,1612398074985766950),(764,8296332496021207130562548075782162),(765,3416427),(769,1121523865866567833),(772,224308023312483),(774,3023201),(778,3449203),(788,1504253408134668358),(793,2170465435547780508135207559380998),(795,16711065689),(796,13355929156955920621615),(801,1117012562408628251),(819,15052993577442286829634),(825,1058466873409659027),(829,1058466322915647623),(832,62129588420650),(859,80273610948662),(868,235848935399450),(874,8412728728488490205391),(878,136354474958906),(879,122406174417886809864421391),(911,1072082975572320985181528924174),(920,1035947767102824487),(949,10552519474048621862934),(954,113813011112078),(959,1008859099196284955),(963,120960976576539),(964,1035947767907999771),(968,1121528813870252141),(972,8670983144970466771151),(975,1080943081916342302),(980,1058466873409683663),(981,128653128974364),(984,3547423),(986,123155570753564),(987,11142297321521979711530),(988,119857236893723),(991,113253590360079),(994,1013423728900579470),(995,83569393999930),(997,7490080713748104462364),(1001,1121530463808848073),(1002,3514721),(1003,3481935),(1004,3449143),(1006,113260234137615),(1008,3416379),(1014,1085491219147604166),(1018,3449175),(1025,136354474958902),(1027,3514715),(1028,3416445),(1055,1053905541636317214),(1065,1040445877024571527),(1066,11585037195888474431514),(1076,2068998919981883390543564107759622),(1077,136347294523422),(1078,3416435),(1080,11585073225236054728730),(1086,1085491220020134095),(1087,1058466323049865370),(1090,3449191),(1104,136905372786904),(1105,1666456664482406450),(1107,1058466322915647686),(1109,79168461332495),(1117,132506990485703),(1123,1630365194696540234),(1124,136905372786896),(1173,3514711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4220efc00f0749 0x3c04d4109801e 0x79600786028137 0x89a0f5c00f0419) (w 0x3c1ad41fd801e 0x260078008841b 0x111a108c00f0da9 0x3c1254219801e)) (q (w 0x3e007819e843f 0x8cc1a081f703f5 0xd940d580c9018e 0x1462063c131026a) (w 0x30c18940c98156 0x4c608081070d0a 0x1ec07a80e100a9 0x6dc02ac5390a52))) (q (q (w 0x11cc238859d0a6e 0x61c19080ef080a 0x133c00a40e1833a 0x1f4087801d0106) (w 0x1c7c0c880f701ea 0x183c2b687b10a76 0x67427380f901c2 0x14e403d401d86fe)) (q (w 0x63c12880370ad6 0xca01bc19d02c6 0x55405c80550a66 0x3e4077814302fa) (w 0x1ec03e80f709ce 0x14e429487d50c0a 0xce0ce856b0aca 0x2e400a853300a9)))) (q (q (q (w 0x1f5407b84e701f2 0x6dc29c807d0a52 0xcc0c8825102ba 0x7410580010412) (w 0x602e8037033a 0x1d200ac1610599 0x1a6c10282010166 0xce19782aa803b)) (q (w 0x12a00ec01d0dd5 0xce406e40378186 0xd743324055872a 0x1f6045834680f7) (w 0x7642e680390b9d 0x1ec41d383f504c2 0x86c0b54083803a 0x33c00d88688173))) (q (q (w 0x73c03a83550072 0x7418180d3005a 0x37621281fc819f 0x292070c35709c9) (w 0x16e414640a586b2 0x3e636481b681ef 0x68440481f30101 0x2cc2b083a10a8a)) (q (w 0xa8c0ea413583fe 0xa84453415582de 0x4ac1c9415d841a 0x5f600e863282c7) (w 0x147a0c3c01d0a39 0x7406b418f803a 0x64600e859c81af 0x17e20cfc01d0681))))) (q (q (q (q (w 0x740a841f3803a 0x7de00e827c82a3 0x4ca0fdc01d0549 0x743334133803a) (w 0x80600e86de83fb 0x10e204fc01d013d 0x740444205803a 0xa600e80288113)) (q (w 0xb4a04ac01d0129 0x740434209803a 0x47e00e811e810f 0x7ba105c01d0739) (w 0x7406341ef803a 0x112c0478020803b 0x54a047c6fb0006 0x8b411a40c784ee))) (q (q (w 0x2cc08b83f48443 0x1bc420f864c822f 0x3ac32242278df6 0xe0c35040eb8cbe) (w 0x2cc35742358006 0xd2c275880306ae 0x92e10d8523068a 0x8860c981650441)) (q (w 0x1a9a12ac4a30059 0x1fb412a86970152 0x88402e82770016 0x1a9a054c0c70aae) (w 0x95434b82b304b2 0x31c02e822100e6 0x93425085570006 0x155c0b281930152)))) (q (q (q (w 0x1be416a80008153 0x12c2000c64d0df6 0x1aac32286a7026e 0x17402142218d2e) (w 0x200c17840018002 0x9ec10d81250a06 0x174000816902ee 0xbec05480c700e6)) (q (w 0xe641ca83290736 0x1bc2000c00304ee 0x31c02e80010086 0x162411340018152) (w 0x60c17885d31006 0x140c07d82990de2 0x9410d82af045a 0x31c039805d0002))) (q (q (w 0xbec00582f30152 0xe641ca83290736 0x22ec11c400184ee 0x1abc0bb846d1192) (w 0xaec3cf82cf02a2 0x7d4316835506ae 0x1a84322818305e2 0x1cc00280010d46)) (q (w 0x2c17980a9018e 0xe641ca83290736 0x24ac125400184ee 0x5dc10d84190bde) (w 0x1a843538221026e 0xb72012c0030d2e 0x13ac37f8803065a 0x5dc0ae821b0a46)))))) (q (q (q (q (q (w 0xa6410f802502d2 0x8fc08483ed0132 0xca4000804908d2 0xe6417d83950736) (w 0x1cc054800b05e6 0x1413b80c700ba 0xaec2a1838482a3 0x3ba0bbc15d04c2)) (q (w 0x89c16a819d0c1a 0x5440bb864d0df6 0x87c012846d0006 0x4241f680990532) (w 0x40248469047e 0xbec1ca839b0652 0x2a400582f30732 0x9dc063805d00e6))) (q (q (w 0x5a40ae40ef800a 0x9407786f1046a 0xfb404c8299043e 0x40848469047e) (w 0xbcc17d839b0652 0x1240548399072a 0x14063805d00e6 0x19e2000c2770016)) (q (w 0x1452012c6a10296 0x40238277000a 0x19741b2864e800b 0x14a407a838f1156) (w 0x3d2024c003036e 0x1ce29480b31156 0xbec3cc83110d41 0x11b404d805b0966)))) (q (q (q (w 0x1aa4084846907da 0x30400183650356 0x1a5c15a82bb009a 0x36c33c804704ee) (w 0x4f202dc0010d32 0x1a6402d848b03fe 0x36c06080030cf2 0x73a02dc001000a)) (q (w 0x3040ef81b700e6 0x16c0008047000a 0x1be409a868880e7 0xbc438240a985f2) (w 0x68427880a90dba 0x64c09483310102 0x734139841b0736 0xc005807301d2))) (q (q (w 0xae43ba80db0182 0x8fc02d8047056a 0x14000804d04ee 0x1ba40ff82688017) (w 0x1ce00181710cfa 0x16c06d80c101f2 0x6ac1d040818002 0xe6c10b86850e0a)) (q (w 0x45c17d87a90f32 0x86c06d80c10166 0x16c15a82bb0572 0x134234809b0016) (w 0x402382770102 0xb9445580268017 0xe8c27586fe804f 0x115400580270de2))))) (q (q (q (q (w 0xc1420d809b043e 0x16c040810908d2 0x1415c82b50576 0x4060804d008e) (w 0x19cc08c400184ee 0xce4000811d0002 0x8f4145808a800b 0x29417880390036)) (q (w 0x60c2e9858d07ea 0x24ac05583470a52 0x9d4002400b836e 0x88c01940058cf6) (w 0xce212828c804f 0xaf4153828703e9 0x1aaa023c1b70b62 0xa3400684250b4a))) (q (q (w 0x1360ee82b4801b 0x1aa202dc7b904fd 0x1eaa040c6f901f2 0x1c3435480810186) (w 0x22e3c383468103 0xa3204dc0c10559 0x5aa054c1d509ae 0x78c054400b8016)) (q (w 0x1b1400586a88153 0x1fc33886f90e96 0x21c2005c3d90102 0x1f8405d80df01c6) (w 0x110c2be85770a7e 0x2060a7818c80ff 0x2ae056833f03e5 0x6cc0ec81a10371)))) (q (q (q (w 0x55401640bb826e 0xe4145807c818f 0xbc4495823d0036 0x6dc0b781cf005a) (w 0x1aec397831f0e5a 0x1554105401b81a6 0x24ac09d823d017a 0x1f60db82f103aa)) (q (w 0x9a05ec00b0e7d 0x153403480f5007e 0x1f5c31482c3091e 0x75405887b10fea) (w 0x840d381bb05e2 0x1562013c2230482 0x1cb201fc13f030e 0x2cc0bd40698efe))) (q (q (w 0x2b4058818e81a7 0x1f4067825f012a 0x1f401e824e80fb 0x201c37886e90022) (w 0x6d44368113036e 0x33c034403d8606 0x44c01e80b307ea 0x6d4294886d062e)) (q (w 0x19f201ec303036e 0x234376407d81fa 0x63c2f240cf8166 0x21c37740db840e) (w 0x1bcc35a86e90cfa 0x6c4100856e810f 0x64c0b284c681bf 0x26e04d81ce81c7))))))) (q (q (q (q (q (q (w 0x42605980ef86ae 0xe1c05682870611 0x72200bc0170562 0x94c078839b03d2) (w 0x1bc2056c0c1098a 0xaec0024113820a 0x38616e80e10736 0x3c6203840501e1)) (q (w 0x45e06880cd0265 0x7c2013c095004d 0x68426180c10666 0x1c605f80710726) (w 0x44408a86810d89 0x44608280c4817f 0xfe0a4810f007d 0xc0598105051d))) (q (q (w 0x41401b867c8233 0xc08c86ed0dd2 0x19340838668806f 0x476083866a8233) (w 0x4a615d88c90301 0x110c066803f03b1 0x1f74147403f8356 0xc059802d0267)) (q (w 0xb24083864c826b 0xdc37881750746 0x4ee09a86ff0dda 0xb42b0835300c5) (w 0x1ba40db85290276 0x18a40c84063826a 0xd3c1aa833f0156 0x6dc0fa81d50b62)))) (q (q (q (w 0x4a435a86f30dda 0x4d401b86f100c6 0x9bc1ac811880c7 0xdc3788063018e) (w 0x6a01bc1350dda 0x4440e7806906ae 0x18e05981cf0c86 0x2ae016834303a9)) (q (w 0x1ed418640c78172 0x44638281ab0186 0x466086810b07b5 0xadc3e282e301d5) (w 0x44408c80eb8172 0x17403080c1041a 0x18c01b802d039e 0x79a088c0030166))) (q (q (w 0x20410081c50b06 0x3340b086cb0466 0xd5c1ac81ab0886 0x2c06383d90dba) (w 0x15b402e80c1041a 0x8401681cf0fb2 0x2cc0318037034e 0x252031c1110006)) (q (w 0x7ec39981890492 0x34c00c88a1007e 0x1a438186bb069a 0xc5c082803d0036) (w 0xb40e780f30072 0xdc14f84110166 0x1f640db85290306 0x6e03181a70c2a))))) (q (q (q (q (w 0x1ce400181ab03dd 0xfe05e87050d7a 0x41408680070005 0x16040f341118166) (w 0x43c0a481c5033e 0x110c06680d30466 0x17843e340d38356 0xc036806101a6)) (q (w 0x2f401f80c706b2 0xe4060820d0222 0x2cc01681cf00ba 0x13740d387d90036) (w 0xf200dc03700c6 0x193201ec6ef0216 0x90c2a6810700be 0x28419a84c301ca))) (q (q (w 0x8b407d8345061e 0xadc35b826d0436 0x1bcc02e8853056a 0xaec00080350d6a) (w 0x17e148807c807f 0xb741cd828b007e 0x42c37888030746 0x10440588175007a)) (q (w 0x60c30f85d3053e 0x6dc49585290dd2 0xfe00d86ff006e 0x18e0b7821b0155) (w 0x19f408286f11006 0x14a4374803f0ac2 0xfe00d8037036e 0x1ce33e80c300e5)))) (q (q (q (w 0x76c1f682190dd2 0x3f433e85410676 0x42c27786f10986 0xa7c2088175007a) (w 0x6c01a803f006e 0x19a41ac8062806b 0x19f408286f101fa 0x6dc29480350ac2)) (q (w 0x6e01b801b0dd2 0x3a400f823b01f5 0xe4c2d0826d05f6 0xa7c06081fb072a) (w 0x534254867c803f 0x3d402e88530d6e 0xb7415d839b003e 0x1ad420883a306ae))) (q (q (w 0x24ac29481830ba6 0x7e2ee8001036e 0x1ba401ac2e90ddd 0xdc00f803d8bba) (w 0x2c437f86e90036 0x3bc089401f82ea 0x73c00880c30cfa 0x1bba01fc6ff0dd2)) (q (w 0x7c01f40638526 0x14a402f86e8803f 0x49c2dd403f836e 0x1740ef88aa80bf) (w 0x7c02f803f00fb 0x7e0ba80370036 0xf201fc0fd010d 0x19f200fc175003e)))))) (q (q (q (q (q (w 0x30c10980e902c6 0xb40e7807d0182 0x7c374801b006e 0x7e00f86e900c6) (w 0x198c1f6815703bd 0x2c0b08109059a 0x3040a9820d04ae 0x9841fa805d00c2)) (q (w 0x4c00d801f006e 0x3bc389400b8006 0x2e00f80b30016 0x179439f812d0029) (w 0x54c0fd820d04ae 0xfd402e806d0182 0xc00986bd04c2 0x6c00f80370822))) (q (q (w 0x83407540158016 0x17403081190182 0x7c01b826107ea 0x1c12009c0130006) (w 0x2e0058013002a 0x2cc01b8357018d 0x4bc07b4013803e 0xd7c06481e30172)) (q (w 0x1f6406280ff0cda 0x4c39681a7039e 0x2cc00582930e6e 0x4c3894015803e) (w 0x640444013802a 0x57c18580c90386 0x16407f866b0062 0xb40e787d90072)))) (q (q (q (w 0x1c0c0098705034e 0x6c05980150e26 0x1822005c00b003e 0x5841f282cd031e) (w 0x1f2a009c1b50bf6 0x30c00980bd020a 0x4e12b829f019a 0xb3407483ed05dd)) (q (w 0x193c386818b03be 0x83412b80130106 0x1b403080c102a6 0x73c010805d0072) (w 0xdc20880b3005a 0x2c001837d003e 0x3f43e3400b8036 0x31c1ac83b901aa))) (q (q (w 0x73c062810500d2 0x2c00f80370166 0x4e04b811a8017 0xb8435b8373045d) (w 0x41cc817301da 0x19340808072802b 0x2f40b086fb04a2 0x66010856d0006)) (q (w 0x27a00dc747023d 0x65c0ec81e901e2 0x6c12381370336 0x79a00dc0d1017e) (w 0x13642c1801f86b2 0x80415680ef0102 0x6c3638741011e 0x60c31680bd02c2))))) (q (q (q (q (w 0x14ac2b681a70fb2 0x33406080b30042 0x14a4130806d07ea 0x27a00dc003036e) (w 0x62018c19b032e 0x47a00dc00b0036 0x3541b586bb0e5e 0x640db852907ea)) (q (w 0x6600d8003017a 0x6e12d84ad03b1 0xc60f680310f6d 0x6c39287210e4e) (w 0x96c02e806d041a 0x30406880b3005a 0x842b681a70fb2 0xde0db852907ea))) (q (q (w 0xc201cc0d50a69 0xe401681d900da 0x1e241b587310e5e 0x69c3ec80d501a2) (w 0xc600580210ada 0xfd201cc11501b5 0xc00c80370062 0xc600581b70a52)) (q (w 0x13a01bc1310cad 0x86437681850536 0xf600180c10022 0x1bb410c80170ddd) (w 0xf402581cf01ea 0x174c29485b1100e 0x114c0a28183036e 0x1bec35a800b0006)))) (q (q (q (w 0xe541cd8226802f 0x96a00ac275002a 0x174c00a86ed019e 0x30c008867d0306) (w 0x17c02640158182 0x3d437f864d00ba 0x174c29480e1071e 0x1bb40c181b704ea)) (q (w 0xf6001808d02ea 0x1bc400b8015006a 0x73c00c80030062 0xc43788017002a) (w 0x10a00ac0030032 0x6bc1c940178aa2 0x4ac1368663069a 0x12e40a9809b01de))) (q (q (w 0xb43b5805d00c2 0x30400b80b3000e 0xfd400181b70a52 0x7a00bc1b70a52) (w 0x53c04d80ef0b02 0x91c0d181d7040a 0x16b400d84ad0d72 0x15b40d387d90e4a)) (q (w 0x6dc29480510042 0x2c059802d00da 0x102423681e08033 0x584059801905ce) (w 0x6dc294801707ea 0x5b445540178006 0xc19e8351030a 0x169c01382668033)))))))) (q (q (q (q (q (q (q (w 0x1bcc06a80d103f6 0x1bdc11482890d6a 0x1bb200fc00b02c2 0x7c02580490812) (w 0x22142b680190272 0x69c01082cd08da 0xc0b082450452 0x6600580170dee)) (q (w 0xeb4104809503a9 0x8cc0e181230756 0x2c408b820503f2 0xb419e80d7032a) (w 0xc32688ab057e 0x34435a86f30dee 0x6dc29481830c5a 0x19f408080210ada))) (q (q (w 0x7e00b800b0186 0x2140df80df01e9 0xbe409e81cf0a52 0x1ad400c801f036e) (w 0x5405e8003002e 0x76410c8730802f 0x1f6405980030036 0x6ac0a280d5034e)) (q (w 0x66005801701f2 0x1cc432a816d0829 0x4ca00dc7890b5a 0x7e016805d041a) (w 0x1b403080390036 0x2c0d3802d110a 0x334060825b08a6 0x2cc00180d501a2)))) (q (q (q (w 0x73c00a80170032 0x35c01340198166 0x8643768185008e 0x1ad437980d10022) (w 0x1bdc0db8529028a 0x11dc15a401b8006 0x17410c82e70dde 0xe3c07a86ed0c9a)) (q (w 0x14a4403801b0096 0x6e0018145036e 0x2640b987d30dfd 0x21fc13a80e1043e) (w 0x33c2e981c10432 0x4433e801f0306 0x6c00180c10186 0x5c00580150032))) (q (q (w 0x5d401e803e8023 0x6400d8011039e 0x4600a800b002e 0x1a1401685710005) (w 0x4437880b30186 0x14a41c78036802b 0x5400881b70006 0x6b40d2817c8023)) (q (w 0x1f6401681d900da 0x10ac05180b3034e 0x221438687070692 0x1c2c3748137034e) (w 0x29c08e40158016 0x2c38580d90c9e 0x4438780030dd2 0x19c0de8088802f))))) (q (q (q (q (w 0xb40ec81d700da 0x5400b8019839e 0x1ba43858003026e 0x1c3c00581a70fb2) (w 0x2cc37440158022 0x6400fc0110037 0x1f64374870b026e 0xc0058011034e)) (q (w 0x10942d2864e8033 0x2c1a487bf00c2 0x6400f802d0006 0x5400881a7110a) (w 0xc0808090802b 0x6400a820d01e6 0x17406081b70a52 0x2c00b81cf005a))) (q (q (w 0x543df8002802b 0x560088017005a 0xb9c21285e7056d 0x1efc030864f0b4a) (w 0xb402e8003026e 0x1c2c0d38885003e 0x5400886e90016 0xba008c1050017)) (q (w 0xb8c0008045096e 0x2c0868006802b 0xdd433e40078022 0x414003801b0166) (w 0x6dc2948003021a 0x228435740078016 0x87c0fa879f01c2 0xbec3d4847d0736)))) (q (q (q (w 0x11a41f681450966 0x6ac160815908d6 0x69c30a81b70faa 0x7f2005c2750d32) (w 0x14840fa81d506aa 0xa540ca819900f2 0x1a8c2b686a7048e 0x1a640b084d90d22)) (q (w 0x46010852b000e 0x5e0db87d505b9 0x1a7c32283c50d55 0x2d405d80748033) (w 0x6cc03580af0072 0xe9c22981370446 0x6e0d388850042 0x1a6200fc0070d41))) (q (q (w 0x504353869d0036 0x2a00dc0070d2a 0xe5402a80c10202 0x2e13a8001000e) (w 0xbc4013c3590cc9 0x2c3ea839b0126 0x1a8400386ab036e 0xc04101402d800e)) (q (w 0xb0412f82d10082 0x13ec11b81670ab6 0x6dc40386a30cf2 0xbc0808018805f) (w 0x114c14f81b70faa 0x1a7c35586a10d32 0x98a00cc02d000e 0xacc34a402d875e)))))) (q (q (q (q (q (w 0xb433c8101066e 0x60c302862d05ae 0x6400386990d42 0xbe237802c8033) (w 0x6dc3ea8093004d 0x1a7435086ab0a1e 0x3200cc019000e 0x1994353846503c6)) (q (w 0x1940a086af0076 0x1aac20e87d50126 0x48a006c0070032 0xebc0ff85410c6e) (w 0x29200cc1830c5a 0x19e4013c1010f3e 0x1aac04986650032 0x6dc3ea80070d32))) (q (q (w 0x1992006c01f001a 0xbc0498679004e 0x18b400386990d56 0x2f40db81830faa) (w 0xb2006c01f001a 0x6633c802506ce 0x9e0c1862d0202 0x1994357803b00ad)) (q (w 0xe6c005869c805f 0xff4178831b0d3e 0x19941ac800b800e 0x3434c80270c8a) (w 0x72c2444031800e 0x1abc236805b0d3a 0xb40ff82bb0592 0x3f433c802506f6)))) (q (q (q (w 0x19140c1862d0062 0x1c0068699004e 0xaec002869c8063 0x1ec0d4831b0736) (w 0x6dc3ea803b0456 0xff410f869e800b 0x49409384ef06b2 0x1994002801b0382)) (q (w 0x3434c80270c8a 0x62002c031000e 0x60c316800501fa 0x16003800d0d32) (w 0x2c21d834d09e5 0x1a640138645005e 0x1c0028141001a 0xaec3c886ae8017))) (q (q (w 0x19e4012837b005a 0x140a0800b01fa 0x1a6400681830c5a 0x440014005800e) (w 0x1405e80070c8a 0x19e4236802c8017 0x18b400581010812 0x3400386990306)) (q (w 0x191416480248017 0x1502008c10701fa 0x1914080867906b2 0x4433280a50592) (w 0x1c34e81b70faa 0xec054400b8016 0x18e2008c1070cca 0x4b4185800309ee))))) (q (q (q (q (w 0x3f42a98665005e 0xeac0d486790412 0x5c1ab8645075e 0x104405e86af0022) (w 0x2c0da85fb0d46 0x340038699000a 0x7940528664800b 0x10ec46482970576)) (q (w 0x2c0db87d5000a 0x1600f800d000e 0x1a9c213835f0519 0x42c33281e3000e) (w 0x1400386af0d56 0x9d400080548017 0xacc2a88258801b 0x16c08140118d2a))) (q (q (w 0x19ec03b40178d3e 0x3401183e7062a 0x43408280070002 0x19e40ff80168033) (w 0x5c00c8010802f 0x1a643538105021a 0x30405b4011800e 0x6ac13f88c70966)) (q (w 0x17ec0d38615107e 0x15200cc6a9036a 0x8c4000c00102f2 0x6403884ef05f6) (w 0x1a7c195839b0986 0x19e406581ff04c6 0x1a9c35482d7020a 0xfe400386990d56)))) (q (q (q (w 0x14ac0db88071256 0x440c1862d0042 0x2e002800b0023 0x6634e810b05e9) (w 0x78c250820f0065 0x1abc171810b0cca 0x1a9c3578019000e 0x660058005000e)) (q (w 0x41434c8015002d 0x2ec34a4015800e 0x6e0ba847500ea 0x840d383a7110a) (w 0x1a9c08580150d3a 0x71c0f54015800e 0x6c34e401f85c6 0x19e4065869f003e))) (q (q (w 0xe9c295862d110a 0x69c0858105100e 0x1aa40db80210306 0x5400386990d4e) (w 0x140058019002b 0x2b40fb80e68017 0x18b430a809d0762 0x6d410e853d0c3e)) (q (w 0x1a444358183034e 0x1a640a081ab0d56 0x19940f181050cf2 0x6600386af0216) (w 0x5d4107807f028d 0x1abc33281e30d32 0x6434f87b9000e 0x50408581050cf2))))))) (q (q (q (q (w 0x1c34c800b000a 0x6e0f182248033 0x584159805302fd 0x1a541d9820f0052) (w 0x7fc265826302ea 0x1a44351801b05ae 0x14fc0dd86a90d32 0x60c316861f036e)) (q (w 0x19e41ec83c1021a 0x42c33281e3020a 0x6400dc0070d5e 0x1c34b4019800a) (w 0x4140064005800a 0x36002827501c6 0x7e0d582330005 0x74400080e90421))) (q (q (w 0x14ac19584c3003e 0x19e40c9802103fe 0x6c355810505be 0x1c3548699000a) (w 0x5d40454001801a 0x21f41a6800310aa 0x64c495852b0cf2 0x8540db8021020a)) (q (w 0x1a6435480010216 0x2c002800d000e 0x1a6408280168003 0x60008005000e) (w 0x18b4403852b0195 0x60c0db80210cf2 0x36354869f020a 0x6ac085815f0cc9)))) (q (q (q (w 0x14357800b0282 0x4200dc0070d32 0x164c06e4011802a 0xc06085ab0286) (w 0xf1c33c80170a7a 0x1a743558105021a 0x6ac0c186050002 0x1400d80110282)) (q (w 0x135200bc0070d32 0x5c03784c31146 0x440a081ab0056 0x1a6400d81a70c2a) (w 0x1a62008c005000e 0x42c0024017800e 0x74c00e80028037 0xde40ad401d874e))) (q (q (w 0x41433c801d001e 0x1aa4357866503c6 0x64c01086910d46 0x640038001042a) (w 0x5c0058011000a 0x1c00b800d0036 0xb2a005c0050022 0xc00080070022)) (w 0x22000c005021a 0x4c21d8265058a 0x4400080150242 0x1c34b800b000a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h32 h43 h55 h59 h61 h62 h80 h95 h96 h97 h107 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u94 := (R u96 (R u95 (R u80 Z1635 80) 95) 96)
  have u92 := (R u96 (R u95 (R u80 Z1638 80) 95) 96)
  have u88 := (R u96 (R u95 (R u80 Z1640 80) 95) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨Z406,(R Z1903 u97 97),Z2783,Z3949⟩,⟨(R u96 (R u80 Z817 80) 96),Z2070,(R u62 (R Z3201 u61 61) 62),(R Z4053 u93 93)⟩,⟨(R u82 Z1108 82),(R Z2297 u61 61),Z3581,(R u82 Z1108 82)⟩⟩,⟨⟨Z113,(R u43 Z1754 43),(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨Z489,Z1959,(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z3972 u79 79)⟩,⟨(R u82 Z906 82),(R u34 Z2128 34),Z3328,Z4106⟩,⟨Z1235,(R u62 Z2332 62),Z3651,Z1235⟩⟩,⟨⟨(R u1 Z213 1),(R u34 Z1810 34),Z2681,Z3895⟩,⟨Z618,Z2015,(R (R Z2964 u123 123) u125 125),Z4002⟩,⟨Z953,(R u43 Z2183 43),Z3452,Z4137⟩,⟨(R u18 Z1296 18),Z2370,Z3721,(R u18 Z1296 18)⟩⟩,⟨⟨Z308,Z1867,Z2732,Z3915⟩,⟨Z680,Z2044,(R Z3092 u59 59),(R Z4029 u87 87)⟩,⟨Z1038,Z2240,Z3525,Z4156⟩,⟨Z1403,(R Z2459 u16 16),Z3765,Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u34 Z1714 34),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u1 Z423 1),(R u34 Z1911 34),(R Z2804 u126 126),Z3956⟩,⟨(R u80 Z821 80),Z2083,(R u63 (R u62 Z3265 62) 63),(R Z4058 u93 93)⟩,⟨Z1135,Z2307,Z3593,Z1135⟩⟩,⟨⟨(R u65 Z128 65),(R u43 Z1766 43),Z2653,Z3866⟩,⟨(R u43 Z519 43),(R Z1983 u55 55),Z2922,(R Z3976 u79 79)⟩,⟨(R u82 Z912 82),(R u98 Z2148 98),Z3337,Z4111⟩,⟨Z1247,(R u62 Z2339 62),Z3680,Z1247⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1826 98),Z2692,Z3899⟩,⟨Z626,Z2020,(R u62 Z2972 62),Z4012⟩,⟨(R u18 Z972 18),(R (R u43 Z2195 43) u59 59),Z3464,Z4142⟩,⟨Z1311,(R u63 Z2390 63),Z3735,Z1311⟩⟩,⟨⟨Z315,Z1875,(R (R Z2750 u119 119) u125 125),(R Z3923 u91 91)⟩,⟨(R u80 Z698 80),Z2051,Z3111,(R (R Z4034 u91 91) u93 93)⟩,⟨Z1046,Z2265,Z3540,Z4162⟩,⟨Z1453,(R u80 Z2479 80),Z3786,Z1453⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1735 98),Z2594,Z3833⟩,⟨(R u65 Z441 65),(R u98 Z1936 98),(R Z2880 u55 55),(R Z3961 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2100,(R u63 Z3270 63),(R Z4062 u93 93)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2324 u111 111),Z3620,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z159,Z1782,Z2664,Z3875⟩,⟨(R u43 Z530 43),(R (R Z2005 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),(R Z3981 u87 87)⟩,⟨Z922,(R u98 Z2160 98),Z3352,Z4127⟩,⟨Z1259,(R u62 Z2348 62),Z3686,Z1259⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1836 98),Z2699,Z3904⟩,⟨Z632,Z2028,Z2994,(R (R Z4018 u87 87) u93 93)⟩,⟨(R u18 Z983 18),(R u43 Z2226 43),Z3491,Z4146⟩,⟨Z1355,(R u63 Z2398 63),Z3756,Z1355⟩⟩,⟨⟨Z320,Z1886,Z2756,Z3935⟩,⟨(R Z746 u16 16),Z2055,(R (R Z3121 u92 92) u123 123),(R Z4041 u91 91)⟩,⟨(R (R Z1075 u87 87) u93 93),Z2269,Z3561,(R (R Z1075 u87 87) u93 93)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2511,Z3792,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨(R u65 Z452 65),(R u98 Z1948 98),Z2897,(R (R Z3965 u79 79) u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2117,Z3319,Z4097⟩,⟨Z1188,(R (R Z2328 u111 111) u125 125),Z3637,Z1188⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1796 u97 97) u107 107),Z2673,Z3883⟩,⟨Z574,(R (R Z2010 u111 111) u119 119),Z2958,Z3993⟩,⟨Z936,(R u43 Z2172 43),Z3397,Z4133⟩,⟨(R (R Z1287 u91 91) u93 93),Z2359,Z3706,(R (R Z1287 u91 91) u93 93)⟩⟩,⟨⟨Z293,Z1854,(R (R Z2721 u55 55) u61 61),Z3910⟩,⟨Z651,Z2040,(R Z3016 u126 126),(R Z4025 u87 87)⟩,⟨Z1023,(R u43 Z2230 43),Z3505,Z4150⟩,⟨(R (R Z1367 u31 31) u59 59),Z2435,Z3761,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z363,Z1894,(R u62 Z2767 62),(R Z3940 u79 79)⟩,⟨(R Z750 u31 31),Z2063,(R u62 Z3196 62),(R Z4045 u91 91)⟩,⟨(R u18 Z1087 18),(R Z2273 u107 107),Z3575,(R u18 Z1087 18)⟩,⟨(R u62 Z1507 62),(R Z2537 u97 97),Z3801,(R u62 Z1507 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u1 Z417 1),Z1905,Z2789,Z3951⟩,⟨(R u80 Z818 80),(R u43 Z2076 43),(R u62 (R Z3202 u61 61) 62),(R Z4055 u93 93)⟩,⟨(R u82 Z1109 82),(R Z2299 u61 61),Z3586,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z117 65),(R u43 Z1763 43),(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨Z498,Z1965,(R (R Z2911 u88 88) u128 128),(R Z3973 u79 79)⟩,⟨(R u82 Z907 82),(R u34 Z2131 34),Z3331,Z4107⟩,⟨Z1236,Z2333,Z3661,Z1236⟩⟩,⟨⟨(R u65 Z226 65),(R u34 Z1811 34),Z2682,Z3896⟩,⟨Z621,Z2016,Z2965,Z4006⟩,⟨(R (R Z964 u87 87) u91 91),(R u43 Z2185 43),Z3460,Z4138⟩,⟨(R u18 Z1297 18),(R Z2380 u126 126),Z3722,(R u18 Z1297 18)⟩⟩,⟨⟨Z309,Z1868,Z2736,Z3916⟩,⟨Z690,Z2045,(R Z3093 u59 59),(R Z4030 u87 87)⟩,⟨Z1039,Z2242,Z3531,Z4158⟩,⟨Z1404,(R Z2460 u16 16),Z3773,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z1715 34),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u1 Z424 1),(R u34 Z1916 34),(R Z2805 u126 126),Z3957⟩,⟨(R u96 (R u80 Z822 80) 96),Z2089,(R u63 (R u62 Z3266 62) 63),(R Z4059 u93 93)⟩,⟨Z1141,Z2309,Z3595,Z1141⟩⟩,⟨⟨(R u65 Z130 65),Z1769,Z2654,Z3868⟩,⟨(R u43 Z522 43),(R Z1984 u55 55),Z2932,(R Z3977 u79 79)⟩,⟨(R u82 Z914 82),(R u98 Z2151 98),Z3339,Z4112⟩,⟨Z1248,(R u62 Z2341 62),Z3682,Z1248⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1827 98),Z2693,(R Z3900 u87 87)⟩,⟨Z628,Z2021,(R u62 Z2977 62),Z4013⟩,⟨(R u18 Z973 18),(R (R u43 Z2196 43) u59 59),Z3465,Z4143⟩,⟨(R u82 Z1322 82),(R u63 Z2392 63),Z3738,(R u82 Z1322 82)⟩⟩,⟨⟨Z316,Z1877,(R (R Z2752 u119 119) u125 125),(R Z3924 u93 93)⟩,⟨(R Z722 u94 94),Z2052,(R (R Z3118 u123 123) u128 128),(R Z4036 u91 91)⟩,⟨Z1048,Z2266,Z3542,Z4163⟩,⟨Z1455,(R (R Z2482 u111 111) u128 128),Z3787,Z1455⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨(R u65 Z447 65),(R u98 Z1937 98),(R Z2881 u55 55),(R Z3962 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2109,(R u63 Z3272 63),(R Z4063 u93 93)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3632,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R Z165 u2 2),Z1791,Z2665,Z3880⟩,⟨(R u43 Z531 43),(R Z2006 u111 111),(R (R Z2938 u59 59) u61 61),(R Z3982 u87 87)⟩,⟨Z924,(R u98 Z2163 98),Z3353,Z4129⟩,⟨Z1260,(R u62 Z2349 62),Z3688,Z1260⟩⟩,⟨⟨Z261,(R u98 Z1837 98),Z2700,Z3906⟩,⟨Z633,Z2029,Z2995,(R Z4020 u87 87)⟩,⟨(R u18 Z985 18),(R u43 Z2227 43),Z3493,Z4147⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 (R u43 Z2399 43) 63),Z3758,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z330,Z1887,Z2757,Z3936⟩,⟨(R (R Z747 u16 16) u31 31),Z2056,(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4042 u91 91)⟩,⟨(R u18 Z1077 18),(R Z2270 u107 107),Z3564,(R u18 Z1077 18)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2512,Z3794,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1746,Z2623,Z3849⟩,⟨Z460,(R u98 Z1950 98),(R (R Z2906 u119 119) u128 128),(R Z3967 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2119 34),Z3323,Z4099⟩,⟨Z1189,Z2329,Z3639,Z1189⟩⟩,⟨⟨(R u1 Z206 1),Z1799,Z2678,Z3884⟩,⟨(R Z588 u16 16),Z2011,(R (R Z2959 u123 123) u125 125),Z3997⟩,⟨Z937,(R u43 Z2174 43),Z3399,Z4134⟩,⟨Z1288,Z2362,Z3716,Z1288⟩⟩,⟨⟨(R Z295 u66 66),Z1855,(R (R Z2722 u55 55) u61 61),Z3911⟩,⟨Z653,Z2041,(R Z3017 u126 126),(R Z4026 u87 87)⟩,⟨Z1025,(R u43 Z2231 43),Z3517,Z4153⟩,⟨Z1397,Z2446,Z3762,Z1397⟩⟩,⟨⟨(R Z377 u16 16),Z1898,(R u62 Z2768 62),(R Z3943 u87 87)⟩,⟨(R u80 Z814 80),Z2064,(R u62 (R Z3198 u61 61) 62),(R Z4046 u91 91)⟩,⟨(R u18 Z1094 18),(R Z2274 u107 107),Z3577,(R u18 Z1094 18)⟩,⟨Z1508,(R Z2538 u97 97),Z3803,Z1508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R u1 Z420 1),(R u34 Z1906 34),Z2795,Z3952⟩,⟨(R u96 (R u80 Z819 80) 96),(R u43 Z2077 43),(R u63 Z3235 63),(R Z4056 u93 93)⟩,⟨(R u82 Z1121 82),(R Z2300 u61 61),Z3589,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u43 Z1764 43),Z2647,Z3863⟩,⟨Z513,(R Z1979 u55 55),Z2912,(R Z3974 u79 79)⟩,⟨(R u82 Z909 82),(R u34 Z2134 34),Z3333,Z4108⟩,⟨Z1239,(R u62 Z2335 62),Z3665,Z1239⟩⟩,⟨⟨(R u65 Z227 65),(R u34 Z1813 34),Z2690,(R Z3897 u79 79)⟩,⟨Z622,Z2017,(R u62 Z2966 62),Z4007⟩,⟨Z970,(R (R u43 Z2191 43) u59 59),Z3462,Z4139⟩,⟨(R u18 Z1299 18),(R u63 Z2385 63),Z3724,(R u18 Z1299 18)⟩⟩,⟨⟨Z310,Z1872,(R (R Z2747 u119 119) u125 125),(R Z3919 u79 79)⟩,⟨(R Z694 u16 16),Z2046,(R Z3094 u59 59),(R Z4031 u87 87)⟩,⟨Z1043,Z2261,Z3536,Z4159⟩,⟨(R Z1415 u32 32),(R u80 Z2474 80),Z3774,(R Z1415 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 Z1720 34),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R u1 Z426 1),(R u34 Z1922 34),Z2859,Z3958⟩,⟨(R u96 (R u80 Z823 80) 96),Z2096,(R u63 (R u62 Z3267 62) 63),(R Z4060 u93 93)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2320,Z3596,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z146,Z1778,Z2655,Z3873⟩,⟨(R u43 Z525 43),Z1985,(R (R Z2933 u59 59) u61 61),(R Z3978 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2154 98),Z3341,Z4124⟩,⟨Z1251,(R u62 Z2343 62),Z3683,Z1251⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1828 98),Z2696,(R Z3901 u91 91)⟩,⟨Z630,Z2025,(R u62 Z2978 62),Z4014⟩,⟨(R u18 Z974 18),Z2223,Z3467,Z4144⟩,⟨(R u82 Z1323 82),(R u63 (R u43 Z2394 43) 63),Z3739,(R u82 Z1323 82)⟩⟩,⟨⟨Z317,Z1880,Z2753,Z3930⟩,⟨Z735,Z2053,(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4038 u91 91)⟩,⟨Z1059,Z2267,Z3543,Z4165⟩,⟨Z1464,Z2488,Z3789,Z1464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u98 Z1737 98),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R u65 Z449 65),(R u98 Z1942 98),(R Z2883 u55 55),(R (R Z3963 u79 79) u87 87)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2112 u97 97) u107 107),Z3317,Z4088⟩,⟨Z1185,(R (R Z2326 u111 111) u125 125),Z3633,Z1185⟩⟩,⟨⟨Z194,(R (R Z1794 u97 97) u107 107),Z2670,Z3881⟩,⟨(R u43 Z532 43),(R (R Z2008 u111 111) u119 119),Z2946,(R Z3983 u91 91)⟩,⟨Z934,Z2166,Z3375,Z4130⟩,⟨(R (R Z1282 u91 91) u93 93),Z2356,Z3697,(R (R Z1282 u91 91) u93 93)⟩⟩,⟨⟨(R Z272 u2 2),(R u98 Z1839 98),Z2706,Z3908⟩,⟨Z634,Z2031,Z3001,(R Z4022 u87 87)⟩,⟨(R u18 Z986 18),(R u43 Z2228 43),Z3495,Z4148⟩,⟨(R (R Z1364 u31 31) u59 59),(R u63 (R u43 Z2401 43) 63),Z3759,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z333,Z1892,(R u62 Z2761 62),Z3937⟩,⟨(R (R Z748 u16 16) u31 31),Z2057,(R u62 Z3190 62),(R Z4043 u91 91)⟩,⟨(R u18 Z1082 18),(R Z2271 u107 107),Z3572,(R u18 Z1082 18)⟩,⟨(R (R Z1473 u31 31) u61 61),Z2513,Z3799,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u43 Z1751 43),(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨Z471,Z1955,(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z3969 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2122 34),Z3325,Z4104⟩,⟨Z1192,Z2330,Z3641,Z1192⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1800 34),Z2679,Z3885⟩,⟨(R Z590 u16 16),Z2013,(R (R Z2960 u123 123) u125 125),Z3999⟩,⟨Z938,(R u43 Z2177 43),Z3432,Z4135⟩,⟨(R u18 Z1290 18),Z2364,Z3718,(R u18 Z1290 18)⟩⟩,⟨⟨Z300,Z1860,(R (R Z2724 u55 55) u61 61),Z3913⟩,⟨(R (R Z665 u79 79) u93 93),Z2042,Z3071,(R Z4027 u87 87)⟩,⟨Z1027,(R u43 Z2232 43),Z3521,Z4154⟩,⟨Z1398,Z2456,Z3763,Z1398⟩⟩,⟨⟨(R Z378 u16 16),(R Z1900 u97 97),Z2776,(R Z3944 u91 91)⟩,⟨(R u96 (R u80 Z815 80) 96),(R u43 Z2065 43),(R u62 (R Z3199 u61 61) 62),(R Z4047 u91 91)⟩,⟨(R u18 Z1095 18),Z2276,Z3578,(R u18 Z1095 18)⟩,⟨(R u62 Z1509 62),(R Z2539 u97 97),Z3806,(R u62 Z1509 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨(R u1 Z421 1),(R u34 Z1910 34),(R Z2800 u126 126),Z3955⟩,⟨(R u96 (R u80 Z820 80) 96),(R u43 Z2080 43),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4057 u93 93)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z2302 u61 61),Z3591,(R (R Z1126 u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z127 65),Z1765,Z2652,Z3864⟩,⟨Z518,(R Z1982 u55 55),Z2920,(R Z3975 u79 79)⟩,⟨(R u82 Z910 82),(R u98 Z2145 98),Z3335,Z4110⟩,⟨Z1242,(R u62 Z2337 62),Z3670,Z1242⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1814 34),Z2691,Z3898⟩,⟨Z624,Z2019,(R u62 Z2971 62),Z4009⟩,⟨(R u18 Z971 18),(R (R u43 Z2193 43) u59 59),Z3463,Z4141⟩,⟨(R u18 Z1306 18),(R u63 (R u43 Z2388 43) 63),Z3733,(R u18 Z1306 18)⟩⟩,⟨⟨Z314,Z1874,(R (R Z2748 u119 119) u125 125),(R Z3922 u87 87)⟩,⟨(R Z695 u16 16),Z2047,(R Z3096 u59 59),(R Z4032 u87 87)⟩,⟨Z1044,Z2262,Z3539,Z4160⟩,⟨(R Z1420 u32 32),(R u80 Z2476 80),Z3784,(R Z1420 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨(R u65 Z440 65),(R u98 Z1932 98),Z2871,Z3959⟩,⟨(R u18 (R u1 Z833 1) 18),Z2097,(R u63 Z3269 63),(R Z4061 u93 93)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2323 u111 111) u125 125),Z3613,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z158,Z1779,Z2656,Z3874⟩,⟨(R u43 Z528 43),Z1991,(R (R Z2934 u59 59) u61 61),(R Z3979 u79 79)⟩,⟨Z917,(R u98 Z2157 98),Z3343,Z4125⟩,⟨Z1256,(R u62 Z2345 62),Z3684,Z1256⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1829 98),Z2697,(R Z3902 u93 93)⟩,⟨Z631,Z2026,Z2989,(R (R Z4017 u87 87) u91 91)⟩,⟨(R u18 Z981 18),(R u43 Z2224 43),Z3488,Z4145⟩,⟨Z1349,(R u63 Z2396 63),Z3741,Z1349⟩⟩,⟨⟨Z318,Z1881,(R u62 Z2755 62),Z3931⟩,⟨(R (R Z745 u16 16) u31 31),Z2054,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4040 u91 91)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2268,Z3560,(R (R Z1070 u87 87) u93 93)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2499,Z3791,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨(R u65 Z450 65),(R u98 Z1943 98),(R Z2884 u55 55),(R (R Z3964 u79 79) u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2114 u97 97) u107 107),Z3318,Z4093⟩,⟨Z1186,(R Z2327 u125 125),Z3635,Z1186⟩⟩,⟨⟨(R u1 Z199 1),(R Z1795 u97 97),Z2671,Z3882⟩,⟨Z565,(R (R Z2009 u111 111) u119 119),Z2947,(R Z3984 u91 91)⟩,⟨Z935,(R u43 Z2171 43),Z3380,Z4131⟩,⟨(R (R Z1283 u91 91) u93 93),Z2357,Z3703,(R (R Z1283 u91 91) u93 93)⟩⟩,⟨⟨Z288,Z1852,Z2710,Z3909⟩,⟨Z637,Z2039,Z3007,(R Z4024 u87 87)⟩,⟨(R u82 Z1000 82),(R u43 Z2229 43),Z3496,Z4149⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 Z2402 63),Z3760,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z1893,(R u62 Z2762 62),Z3938⟩,⟨(R (R Z749 u16 16) u31 31),Z2060,(R u62 Z3194 62),(R Z4044 u91 91)⟩,⟨(R u18 Z1083 18),(R Z2272 u107 107),Z3574,(R u18 Z1083 18)⟩,⟨Z1506,Z2525,Z3800,Z1506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1752,(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨Z472,Z1958,(R (R (R Z2909 u88 88) u119 119) u128 128),(R Z3971 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2125 34),Z3327,Z4105⟩,⟨Z1198,Z2331,Z3642,Z1198⟩⟩,⟨⟨(R u1 Z212 1),(R u34 Z1802 34),Z2680,Z3886⟩,⟨(R Z615 u92 92),Z2014,(R (R Z2961 u123 123) u125 125),Z4000⟩,⟨Z940,(R u43 Z2179 43),Z3437,Z4136⟩,⟨(R u18 Z1293 18),Z2368,Z3719,(R u18 Z1293 18)⟩⟩,⟨⟨Z302,Z1866,(R (R Z2726 u55 55) u61 61),Z3914⟩,⟨Z678,Z2043,Z3085,(R Z4028 u87 87)⟩,⟨Z1037,(R u43 Z2233 43),Z3524,Z4155⟩,⟨Z1402,(R Z2458 u16 16),Z3764,Z1402⟩⟩,⟨⟨(R Z402 u88 88),(R Z1901 u97 97),Z2782,(R Z3945 u93 93)⟩,⟨(R u80 Z816 80),(R u43 Z2067 43),(R u62 (R Z3200 u61 61) 62),(R Z4048 u91 91)⟩,⟨Z1100,Z2294,Z3579,Z1100⟩,⟨(R u62 Z1510 62),Z2541,Z3809,(R u62 Z1510 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
