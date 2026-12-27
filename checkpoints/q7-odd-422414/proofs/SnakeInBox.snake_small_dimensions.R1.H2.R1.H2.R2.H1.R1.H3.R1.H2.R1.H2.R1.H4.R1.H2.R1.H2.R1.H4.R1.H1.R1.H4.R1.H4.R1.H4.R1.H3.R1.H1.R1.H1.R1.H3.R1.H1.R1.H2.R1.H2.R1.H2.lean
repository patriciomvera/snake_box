import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2083882 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136353804124246) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6862972516324592599178) (lf 132506252353737) (lf 3522847)) (node (lf 113811198697607) (lf 8929043885775664726162) (lf 136904298930389) (lf 3482023)) (node (lf 10330573028832560988180) (lf 12550774941) (lf 1612345848116297766) (lf 10469810204)) (node (lf 1008911880251736208) (lf 5973286921) (lf 132506722107568) (lf 113261912113206))) (node (node (node (lf 11208302727) (lf 16913317990) (lf 11208302727) (lf 11208302727)) (lf 1360113478899417126) (lf 6241853525) (lf 3522871)) (node (lf 3422773267) (lf 31339772698647) (lf 1558296054108602394) (lf 85771570872336)) (node (lf 87421711769747) (lf 175926222979120) (lf 136905372803303) (lf 10604027934)) (node (lf 1876137) (lf 13893197963) (lf 139104664576181) (lf 1523813))) (node (node (lf 1138699) (lf 35737416605713) (lf 1540279456911376406) (lf 3490127)) (node (lf 954862087519273109) (lf 66524279136281) (lf 1843407) (lf 136349106503696)) (node (lf 1288046537603203086) (lf 1679555) (lf 15906660523) (lf 13825064995)) (node (lf 127005338427527) (lf 43435743043599) (lf 136905574121688) (lf 136352327729216))) (node (node (lf 25840603766799) (lf 132504104607913) (lf 66526963769431) (lf 3539297)) (node (lf 118208171548823) (lf 136902151184537) (lf 15101272273) (lf 131951596797976)) (node (lf 12953313425) (lf 127008023060679) (lf 139104396091565) (lf 11677491246)) (node (lf 15637815465) (lf 62127843434569) (lf 3482023) (lf 2064579)))) (node (node (node (node (lf 1597575) (lf 131956428636256) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 8855446076609906966672) (lf 3162411)) (node (lf 7600842271574581174406) (lf 3825639445) (lf 136903761928345) (lf 3342709)) (node (lf 14563877015) (lf 16980123821) (lf 128108608643239) (lf 136349911810076)) (node (lf 417827) (lf 13490512009) (lf 134706483585203) (lf 15369420854))) (node (node (node (lf 13355835527) (lf 16644980856) (lf 13355835527) (lf 13355835527)) (lf 97318524510375) (lf 14564368595) (lf 3473729)) (node (lf 10403111059) (lf 1396146124410372118) (lf 6510321693) (lf 100065222246416)) (node (lf 102815008776339) (lf 1597507) (lf 136904835915945) (lf 16241639454)) (node (lf 1026919682631073954) (lf 5436448781) (lf 9298262528114529304756) (lf 1982650))) (node (node (lf 13624270987) (lf 91882494649641645356941328) (lf 119311441748119) (lf 3473751)) (node (lf 47832447000599) (lf 101717107974297) (lf 1695903) (lf 10939990040)) (node (lf 1288046537603203086) (lf 1876169) (lf 15839543466) (lf 15033720928)) (node (lf 8486285992611741450374) (lf 1504245711217672206) (lf 1121530463204868280) (lf 14362001475))) (node (node (lf 43432789794827) (lf 8855301943827497320616) (lf 66526963769429) (lf 3424615)) (node (lf 100615985488019) (lf 9150449853405433594008) (lf 8929260084949279064226) (lf 86871887822876)) (node (lf 12953297049) (lf 127008023044231) (lf 62129722499121) (lf 123156980039726)) (node (lf 8560118009301034123400) (lf 62128917192781) (lf 3326217) (lf 15369617486)))) (node (node (node (node (lf 1335443) (lf 16107044965) (lf 1335443) (lf 1335443)) (lf 1450157) (lf 5839167571) (lf 3522863)) (node (lf 14026940559) (lf 1482931) (lf 761939) (lf 3449251)) (node (lf 7969822186296669536392) (lf 864793395117523100) (lf 1044962122311188646) (lf 100066161770526)) (node (lf 1466531) (lf 15638143177) (lf 134156727763122) (lf 136351656640566))) (node (node (lf 7305658333200028598407) (lf 96768768655502) (lf 14832836821) (lf 3178821)) (node (lf 14161240211) (lf 101167352135830) (lf 139103322218701) (lf 13087408144)) (node (lf 837756402579759242) (lf 811075) (lf 132506789159081) (lf 11678277678)) (node (lf 100617059377319) (lf 15906480331) (lf 1693419988130267224) (lf 13087801408))) (node (node (lf 7453250302387237781643) (lf 106114751783081) (lf 14430134423) (lf 3277145)) (node (lf 30238650327047) (lf 136902151184567) (lf 193520556802136) (lf 105563317338136)) (node (lf 10671579279) (lf 1026937276964864194) (lf 1941613) (lf 1982627)) (node (lf 2751782921) (lf 13893198023) (lf 16980484317) (lf 1876163))) (node (node (lf 96216999387275) (lf 133602945179827) (lf 103972048137830297449857048) (lf 3178861)) (node (lf 118209782145159) (lf 12550758555) (lf 958565) (lf 100066027552796)) (node (lf 15101075613) (lf 8486466154191170060422) (lf 1657386792527724592) (lf 131953073193006)) (node (lf 11745468587) (lf 62128917192721) (lf 3522841) (lf 136353267253326)))) (node (node (node (node (lf 2617319431) (lf 2064485) (lf 2617319431) (lf 2617319431)) (lf 1941677) (lf 133605092909203) (lf 3359031)) (node (lf 14026940553) (lf 16443187381) (lf 761883) (lf 3219847)) (node (lf 1946378259) (lf 1581121) (lf 66528037642343) (lf 13087522846)) (node (lf 1417379) (lf 5302231115) (lf 139104933028083) (lf 1597626))) (node (node (lf 92919001391241) (lf 35737416622121) (lf 16443416725) (lf 3342661)) (node (lf 29139004497941) (lf 35737953558581) (lf 1008927826794610844) (lf 15369109520)) (node (lf 1286293) (lf 1859779) (lf 8855486620552901755048) (lf 1523875)) (node (lf 127005875314855) (lf 15906611405) (lf 136905641238745) (lf 15369502784))) (node (node (lf 774704907479523466) (lf 132503030849681) (lf 1777753) (lf 3440993)) (node (lf 100615582834835) (lf 136902151184565) (lf 1843421) (lf 117657945423896)) (node (lf 12953313437) (lf 56630687948871) (lf 16175177901) (lf 2064547)) (node (lf 11342766217) (lf 1712209) (lf 3260675) (lf 1982659))) (node (node (lf 113811198713999) (lf 133603213631667) (lf 123709622509721) (lf 3285391)) (node (lf 7896026205551489900678) (lf 12953542813) (lf 2007269) (lf 13087506460)) (node (lf 15101075601) (lf 4899528713) (lf 132507057660081) (lf 12483739702)) (node (lf 102816082649227) (lf 132506252353743) (lf 3408159) (lf 15369683030))))) (node (node (node (node (node (lf 1138823) (lf 16913186902) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 123709085524113) (lf 3227941)) (node (lf 113811198828687) (lf 8929061900174174208146) (lf 136903762026649) (lf 3506545)) (node (lf 10330573028832560988168) (lf 16980074669) (lf 1612345848116068390) (lf 15369207836)) (node (lf 1008911880251703440) (lf 14027399367) (lf 1085497268139327664) (lf 117659958689846))) (node (node (node (lf 13355786375) (lf 16242311280) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417102) (lf 5973385237) (lf 3350935)) (node (lf 10403094675) (lf 1396146674501828646) (lf 1810525) (lf 86871082516496)) (node (lf 102815008792731) (lf 12953526449) (lf 132506789404873) (lf 15369224222)) (node (lf 1482925) (lf 927853687049044106) (lf 134706483601589) (lf 1876154))) (node (node (lf 10403029131) (lf 62126769446957) (lf 1540278906820018198) (lf 3539279)) (node (lf 1237015) (lf 66524816023605) (lf 1843359) (lf 16912613392)) (node (lf 157232243359766) (lf 1745091) (lf 15906463915) (lf 13825761358)) (node (lf 127005875298439) (lf 1504246261309063238) (lf 136905574121656) (lf 16913006656))) (node (node (lf 43432789811215) (lf 132503030800529) (lf 53332287348761) (lf 3162467)) (node (lf 100615582834823) (lf 136901614182553) (lf 1859683) (lf 16241590296)) (node (lf 15100797073) (lf 118210990497927) (lf 132507057627309) (lf 13087653934)) (node (lf 12416524425) (lf 62128917192783) (lf 3514795) (lf 117661569302606)))) (node (node (node (node (lf 1204363) (lf 16242180192) (lf 1204363) (lf 1204363)) (lf 1417387) (lf 8855446076609906933904) (lf 3359023)) (node (lf 1187857) (lf 7852204085) (lf 9150593986187843240136) (lf 3252619)) (node (lf 12416393365) (lf 16980123805) (lf 128108608413863) (lf 16912711708)) (node (lf 811043) (lf 14564335817) (lf 133605898215603) (lf 126456051843126))) (node (node (node (lf 11208417415) (lf 2064626) (lf 11208417415) (lf 11208417415)) (lf 792729753094504590) (lf 14832804051) (lf 3506497)) (node (lf 12013723795) (lf 101717107957927) (lf 53332555767837) (lf 12483428368)) (node (lf 102815008776331) (lf 581699) (lf 128108608430249) (lf 136350046027806)) (node (lf 1368103) (lf 7315628109) (lf 9298276040562678857908) (lf 16644522104))) (node (node (lf 11476885643) (lf 106114751783085) (lf 14564384967) (lf 3490135)) (node (lf 30238650327059) (lf 136901614297269) (lf 123159665295518) (lf 95667712540696)) (node (lf 1302683) (lf 1745101) (lf 15839346858) (lf 1876131)) (node (lf 8486322021408760414342) (lf 14027448523) (lf 139104664527069) (lf 14362894422))) (node (node (lf 25840603750407) (lf 1466419) (lf 66526963769417) (lf 3457383)) (node (lf 118209782145171) (lf 9150449853405433495704) (lf 827491) (lf 10469269532)) (node (lf 15100780697) (lf 8486466157489772093634) (lf 62129454063665) (lf 11677769774)) (node (lf 1400875) (lf 53331750395921) (lf 3457297) (lf 126457662455886)))) (node (node (node (node (lf 1597587) (lf 1982693) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 5839151123) (lf 3178801)) (node (lf 11879456909) (lf 12148170901) (lf 6241804315) (lf 3506553)) (node (lf 1269787) (lf 1135012671697354924) (lf 127558852591782) (lf 12483543070)) (node (lf 1859747) (lf 14564270217) (lf 133605831098546) (lf 16912924726))) (node (node (lf 9740205152083657170950) (lf 96218677297294) (lf 16443449557) (lf 3195205)) (node (lf 14161436819) (lf 101167352037526) (lf 139103053717661) (lf 113259361976336)) (node (lf 1279072873654468628) (lf 1630403) (lf 136904835670185) (lf 12214255651)) (node (lf 96218610196615) (lf 13758980237) (lf 1693419988130267192) (lf 113262583201856))) (node (node (lf 1155085) (lf 97318524493969) (lf 118211661586583) (lf 3359067)) (node (lf 47830836371463) (lf 101717107875993) (lf 193520556802128) (lf 10201096216)) (node (lf 10671546511) (lf 1630279) (lf 1639370194458083372) (lf 16643981347)) (node (lf 3825606697) (lf 13893197967) (lf 139104597410012) (lf 15435874371))) (node (node (lf 113809185431691) (lf 133603213615283) (lf 136903762043093) (lf 3244397)) (node (lf 6715326495144419672198) (lf 102816283967642) (lf 1876195) (lf 12483526684)) (node (lf 12953264273) (lf 8486466157489704943750) (lf 1657386792259289136) (lf 16241770542)) (node (lf 102815948431499) (lf 132505178595533) (lf 3391773) (lf 16913121358)))) (node (node (node (node (lf 4764803079) (lf 2064613) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 963886882651390098) (lf 3424567)) (node (lf 14027202705) (lf 1482901) (lf 680011) (lf 3416479)) (node (lf 1946378251) (lf 175926222979120) (lf 62129454243913) (lf 113260301500446)) (node (lf 1482915) (lf 5302214667) (lf 136905641320661) (lf 13825949774))) (node (node (lf 110511187435657) (lf 35737416622097) (lf 1761367) (lf 3359055)) (node (lf 117108525703317) (lf 35737953558569) (lf 1135030266232471708) (lf 126453501706256)) (node (lf 1810589) (lf 696397) (lf 9150634525732254580904) (lf 12886237248)) (node (lf 127004935774343) (lf 15906480269) (lf 136905641238713) (lf 126456722931776))) (node (node (lf 918828892453707914) (lf 132504104607917) (lf 53332287348821) (lf 3473761)) (node (lf 118207768879251) (lf 136901614280857) (lf 15101272273) (lf 123155503644696)) (node (lf 10671562897) (lf 56630687883271) (lf 16980484301) (lf 100067235512366)) (node (lf 15637749927) (lf 53331750412365) (lf 3293443) (lf 16643981379))) (node (node (lf 96217938911371) (lf 133602945163411) (lf 136903762043081) (lf 3375473)) (node (lf 7896026205551422750854) (lf 16980123835) (lf 1892455) (lf 113260167282716)) (node (lf 864778000343957648) (lf 5973352521) (lf 132506990739664) (lf 105565330604086)) (node (lf 12550791339) (lf 132505178595473) (lf 3440927) (lf 126458199326806))))) (node (node (node (node (node (lf 1204359) (lf 15369764960) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 132505178546321) (lf 3309861)) (node (lf 7600770206283894702214) (lf 1482805) (lf 136904298930377) (lf 3539313)) (node (lf 10268893321) (lf 16980074653) (lf 1612345298024710182) (lf 131951865233436)) (node (lf 1008911880117485712) (lf 14564270279) (lf 134706483716307) (lf 123157516910646))) (node (node (node (lf 10134610055) (lf 136355548954736) (lf 10134610055) (lf 10134610055)) (lf 1360113478899384334) (lf 7852499029) (lf 3375425)) (node (lf 12013707411) (lf 1396146674501828630) (lf 6510321749) (lf 10939924496)) (node (lf 102814874558611) (lf 1581241) (lf 132506789404841) (lf 126454441230366)) (node (lf 1876141) (lf 1679437) (lf 139104933028053) (lf 15436562534))) (node (node (lf 10403045515) (lf 62126769446953) (lf 14564384979) (lf 3359063)) (node (lf 30238650343447) (lf 66524816023577) (lf 1761487) (lf 85772107743256)) (node (lf 157232243359758) (lf 1679561) (lf 15235375275) (lf 14362001443)) (node (lf 6715398561535624495238) (lf 1504246261309063182) (lf 136905573990584) (lf 13825065027))) (node (node (lf 43433863553039) (lf 132504104607889) (lf 66526426882121) (lf 3309923)) (node (lf 118207768879239) (lf 7084382990303170461848) (lf 1594329250314862626) (lf 136349643374616)) (node (lf 15101075615) (lf 127007083520135) (lf 9298240007367613317292) (lf 113261375242286)) (node (lf 15637881001) (lf 53331750412305) (lf 3547567) (lf 123159127523406)))) (node (node (node (node (lf 1335435) (lf 136354475212896) (lf 1335435) (lf 1335435)) (lf 11611234445) (lf 8855446076609772716176) (lf 3457327)) (node (lf 10035389090457605750792) (lf 7852171285) (lf 8265118743802991411352) (lf 3375481)) (node (lf 12416393353) (lf 16980025501) (lf 127558852821190) (lf 10940039198)) (node (lf 1368227) (lf 15638077641) (lf 134156727894226) (lf 131953610063926))) (node (node (node (lf 13355901063) (lf 16913465464) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 16443416787) (lf 3522881)) (node (lf 14161207443) (lf 100617327796375) (lf 53332555702301) (lf 105562780467216)) (node (lf 711654513434574986) (lf 614467) (lf 136905372803273) (lf 16912728094)) (node (lf 56628540203047) (lf 14027432139) (lf 2039929) (lf 2064570))) (node (node (lf 13624369291) (lf 97318524526737) (lf 14564384919) (lf 3539287)) (node (lf 47830836371475) (lf 106115288719529) (lf 1843297) (lf 100065759117336)) (node (lf 1302679) (lf 1876173) (lf 129757540335786) (lf 15436374118)) (node (lf 8486322024707295297670) (lf 114912858300559) (lf 16980549869) (lf 15033172035))) (node (node (lf 43432789794823) (lf 1378130076700524562) (lf 66526963769369) (lf 3506535)) (node (lf 100615985488007) (lf 9150449853405299277976) (lf 860261) (lf 10940022812)) (node (lf 12953297041) (lf 7896134315035445444742) (lf 1657386792527921232) (lf 15369355310)) (node (lf 1342096881098178570) (lf 62128917192777) (lf 3522833) (lf 131955220676686)))) (node (node (node (node (lf 873787397950750854) (lf 16643981413) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906250925) (lf 133605092925651) (lf 3309875)) (node (lf 14026940557) (lf 16443154611) (lf 761931) (lf 3539321)) (node (lf 17044376608787) (lf 1135009372759752860) (lf 127008761233574) (lf 105563719991326)) (node (lf 10773348927599370633250) (lf 8560262142083443769480) (lf 2007157) (lf 12886425664))) (node (node (lf 84122371432583) (lf 1450033) (lf 16443482325) (lf 3227973)) (node (lf 7748434236364146507923) (lf 100617260679318) (lf 139103053652125) (lf 117657408552976)) (node (lf 1279072873654468620) (lf 1663171) (lf 9150666052579048063176) (lf 12215148598)) (node (lf 127005338443943) (lf 14832771277) (lf 1693419988130136120) (lf 117660629778496))) (node (node (lf 86321394720907) (lf 132503030849705) (lf 14430036119) (lf 3318163)) (node (lf 47832447049751) (lf 136901614297257) (lf 193520556769360) (lf 13087473688)) (node (lf 10671595673) (lf 47834058006599) (lf 16980517101) (lf 16644333688)) (node (lf 11879653543) (lf 13893165199) (lf 3162371) (lf 15436636262))) (node (node (lf 96216999387271) (lf 133602810945683) (lf 119311441764505) (lf 3309933)) (node (lf 7895918115861830975622) (lf 12953542837) (lf 1908965) (lf 105563585773596)) (node (lf 15100747921) (lf 1646665) (lf 132507057856721) (lf 136351119769646)) (node (lf 12550774955) (lf 114912858316945) (lf 3522845) (lf 123159664394326)))) (node (node (node (node (lf 1543626759) (lf 131956831289446) (lf 1543626759) (lf 1543626759)) (lf 1433647) (lf 1089987672217763986) (lf 3473719)) (node (lf 7674638247921714299016) (lf 2007221) (lf 679963) (lf 3383707)) (node (lf 2080595987) (lf 21475369016) (lf 66527500755017) (lf 117658348077086)) (node (lf 1417385) (lf 13893214411) (lf 136905641320629) (lf 14362820694))) (node (node (lf 110512261177481) (lf 62126769446959) (lf 1540279456911474758) (lf 3440975)) (node (lf 117110136316053) (lf 35737953558553) (lf 1135030266232406172) (lf 131951059927056)) (node (lf 14832345237) (lf 11953940565911115726914) (lf 9150666052578913616040) (lf 1335363)) (node (lf 100617059360903) (lf 8707854109071898132620) (lf 136905641107641) (lf 131954281152576))) (node (node (lf 1171471) (lf 132503030833297) (lf 66526426882133) (lf 3490145)) (node (lf 87421443301511) (lf 106115288604825) (lf 1843417) (lf 15369175064)) (node (lf 12953313433) (lf 127007486189767) (lf 16980484269) (lf 12483674158)) (node (lf 12416589993) (lf 62127843434573) (lf 3350935) (lf 16644595832))) (node (node (lf 113811198697611) (lf 133603213598867) (lf 119311441666201) (lf 3441009)) (node (lf 1253401) (lf 12550840477) (lf 57731273252903) (lf 117658213859356)) (node (lf 1008893188419813520) (lf 5436416009) (lf 132506990739632) (lf 12214362166)) (node (lf 11745452171) (lf 132506252353741) (lf 3473695) (lf 131955757547606))))) (node (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 8265082710607389065360) (lf 3326245)) (node (lf 7600842271574581174410) (lf 7852171315) (lf 136904298930329) (lf 3309941)) (node (lf 12416393367) (lf 16980123829) (lf 128108608643271) (lf 16241623068)) (node (lf 352291) (lf 15638012103) (lf 134706483716275) (lf 12214640694))) (node (node (node (lf 11208351879) (lf 16913399920) (lf 11208351879) (lf 11208351879)) (lf 1360112928808026126) (lf 7852433429) (lf 3440961)) (node (lf 14161191059) (lf 1396146674501730326) (lf 6510321741) (lf 95667175669776)) (node (lf 102814874558603) (lf 1581233) (lf 136904835915977) (lf 131951999451166)) (node (lf 1876149) (lf 6241787981) (lf 139104933028021) (lf 16107651184))) (node (node (lf 11476787339) (lf 62126769446929) (lf 119311441748167) (lf 3424599)) (node (lf 47830836387863) (lf 106115288719541) (lf 1761439) (lf 86871619387416)) (node (lf 157232243326990) (lf 1745097) (lf 15839543498) (lf 14362632278)) (node (lf 8486322024707362447522) (lf 1504246261309030414) (lf 136904768684216) (lf 13826023502))) (node (node (lf 25840603750411) (lf 7084346957107568115856) (lf 66526426882073) (lf 3359079)) (node (lf 118209782161559) (lf 9150449853405433594024) (lf 16309346531) (lf 16912678936)) (node (lf 10537345169) (lf 127007486173319) (lf 1974385) (lf 117659421818926)) (node (lf 15637749897) (lf 62127843434513) (lf 3383707) (lf 13825253454)))) (node (node (node (node (lf 1597579) (lf 16913268832) (lf 1597579) (lf 1597579)) (lf 15906218155) (lf 1728595) (lf 3506479)) (node (lf 9731956873) (lf 12416622771) (lf 9150593986187708924056) (lf 3424633)) (node (lf 14564139161) (lf 16979959965) (lf 127558852821158) (lf 95668115193886)) (node (lf 1400995) (lf 14027399305) (lf 134156727894194) (lf 16241836086))) (node (node (lf 13356032135) (lf 96768768688270) (lf 14295916693) (lf 3547567)) (node (lf 12013756563) (lf 101167352135846) (lf 139103322218709) (lf 9664225296)) (node (lf 837756402579759250) (lf 680003) (lf 136905372803241) (lf 11677319203)) (node (lf 56628540137479) (lf 14832738507) (lf 66527500640313) (lf 12885450816))) (node (node (lf 13624500363) (lf 132503030849709) (lf 14430134471) (lf 3211609)) (node (lf 47832446984211) (lf 106115288719513) (lf 1585320401323098192) (lf 12483493912)) (node (lf 1302671) (lf 1876181) (lf 15168258218) (lf 16107044899)) (node (lf 1384489) (lf 14027448463) (lf 16980549853) (lf 15033983072))) (node (node (lf 43433863667727) (lf 102816619602099) (lf 103972048106303450790821912) (lf 3539303)) (node (lf 118209782210711) (lf 12550824107) (lf 893029) (lf 95667980976156)) (node (lf 15100780689) (lf 8486430125394151096454) (lf 1657386792527921200) (lf 126455514972206)) (node (lf 102816082665643) (lf 53331750363153) (lf 3424537) (lf 16242032718)))) (node (node (node (node (lf 1105927) (lf 16644874360) (lf 1105927) (lf 1105927)) (lf 1417357) (lf 133604958691475) (lf 3326259)) (node (lf 11879456905) (lf 1515701) (lf 6241738779) (lf 3187075)) (node (lf 2080612379) (lf 1135012671294636188) (lf 1908841) (lf 10603749406)) (node (lf 1384611) (lf 1663051) (lf 1675403389523623988) (lf 1523779))) (node (node (lf 110512261111943) (lf 35737416622125) (lf 14832803989) (lf 3293509)) (node (lf 15944596496403) (lf 1515577) (lf 1135030266232471756) (lf 123154966773776)) (node (lf 1286299) (lf 1728707) (lf 9150666052579048063144) (lf 1523747)) (node (lf 100616656707719) (lf 15906513101) (lf 1693419987324829752) (lf 123158187999296))) (node (node (lf 112710479126669) (lf 132504104607919) (lf 972895731106496662) (lf 3375457)) (node (lf 47832446984199) (lf 136901614297241) (lf 15101305049) (lf 113259898847256)) (node (lf 10671595665) (lf 56630687899719) (lf 16175177933) (lf 2064419)) (node (lf 12416524455) (lf 936862535504150670) (lf 3187075) (lf 16107044931))) (node (node (lf 113809185431687) (lf 102816619585683) (lf 123709622509769) (lf 3342701)) (node (lf 7896026205551489900690) (lf 12953542829) (lf 1941733) (lf 10469531676)) (node (lf 15101075609) (lf 5436416071) (lf 132507057856689) (lf 16912859182)) (node (lf 11611234443) (lf 132505178595529) (lf 3359007) (lf 14362124374)))) (node (node (node (node (lf 2617434119) (lf 136354877866086) (lf 2617434119) (lf 2617434119)) (lf 26941189316623) (lf 1744981) (lf 3506487)) (node (lf 3422724115) (lf 1499191) (lf 614427) (lf 83572547584016)) (node (lf 2080595979) (lf 21475369008) (lf 66528037642313) (lf 123155906297886)) (node (lf 1482921) (lf 13758980235) (lf 139104664576213) (lf 15033909344))) (node (node (lf 756688309946753158) (lf 62125695688721) (lf 1540279456911474710) (lf 3457359)) (node (lf 954862087519248530) (lf 66524816023607) (lf 1843415) (lf 16241524752)) (node (lf 1302559) (lf 1646787) (lf 15906660555) (lf 1597603)) (node (lf 127005875364007) (lf 1695823) (lf 136904835801273) (lf 16241918016))) (node (node (lf 17043571204103) (lf 106114751733905) (lf 53332287348809) (lf 3514795)) (node (lf 100615985504407) (lf 136902151184553) (lf 1843409) (lf 126454038577176)) (node (lf 15100797081) (lf 113812943986823) (lf 139104396091597) (lf 105564793733166)) (node (lf 11879653513) (lf 53331750412361) (lf 3449251) (lf 2064451))) (node (node (lf 96217938911367) (lf 6863008549520194945170) (lf 136903762043033) (lf 3457393)) (node (lf 48932092846089) (lf 16980074677) (lf 1612345848116297798) (lf 123155772080156)) (node (lf 1008911880251736216) (lf 7047159881) (lf 132506990543024) (lf 13087719478)) (node (lf 12550758539) (lf 132505178579089) (lf 3490079) (lf 16242098262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20be35b823f0ed1 0x1d7a277c4ef0aa5 0x1ab2418c23f048e 0x20c641886a7047a) (w 0xd42419c3e30785 0x1a7433348358716 0x20e634e85f6906f 0x1464406483b8c4a)) (q (w 0x1a74312483d900e 0x202423686e0907f 0x17943164841904a 0x19a434885fa9087) (w 0xc842f1862a908b 0x1a4434748478bfe 0x16cc425c6271093 0x19f2427c321109b))) (q (q (w 0x15cc428c68f0d22 0x1adc123832090a7 0x215e273850c90ab 0x182a23ec47d06a1) (w 0x20e434648598d3a 0x1a3c348865890b7 0x16d442fc4d510bb 0x218e28c85b090c3)) (q (w 0x51c432c8390cad 0x21a634e868c90cf 0x1352435c69d0cad 0x20dc346486d90ca) (w 0x146443184ff10df 0x18dc32a860490e3 0x19aa439c33d032a 0x75c15848758bc2)))) (q (q (q (w 0x50a43cc2b510ef 0x20fc305487b90da 0x20fe43486188c17 0x151a42dc85b0285) (w 0x14f2434c3350672 0xeb441a487d83b6 0x220634e867a90ff 0x179c441c65709a9)) (q (w 0x22162f286008bcf 0x154c31a868b0ce5 0x7ec1194635867a 0x22260d68220910f) (w 0x91c1f8885310c5 0x9e415848538a32 0x38c0de82b29117 0x223e2c28546911b))) (q (q (w 0x1c12448c23d0641 0x1a042fe48938952 0x30c15848958c1a 0x226624c8144912f) (w 0x1bf244dc3f109a9 0x11b436c84a902aa 0x227626a84d308c2 0x227e0c8827d0029)) (q (w 0x16aa450c2bf0545 0x220433348a38532 0x15ba453c56d114b 0xd42454c5b710a2) (w 0x22ae1c1836f07e6 0x22b611780490a95 0x9fa457c8950289 0x15542bd48b1851e))))) (q (q (q (q (w 0x178430682249167 0x22de0a385fd116b 0x164245cc47f0b8d 0x20ec0a348bb8b32) (w 0xbe43d648bd863e 0x1e52460c7c3117f 0x2306460830b060a 0x230e3e587470029)) (q (w 0x18ac462c65f0cb9 0xc7c464c4d3118f 0x2336340863e9197 0x183c467c65f0c81) (w 0x177e2ef861a8c1f 0x50430dc86509a5 0x494093801491a3 0x194e34e865291a7))) (q (q (w 0x5246ac305101d 0x5246bc7590fc2 0x5239dc7b10e76 0x523a4c7490f9e) (w 0xd4239cc7990e72 0x11f246cc4b1095e 0x231c18f447d88ea 0x18362f0860c91b7)) (q (w 0x4ba45ac8b50c51 0x52097c1310016 0x1862098c3510e96 0x20fc153474b8d3a) (w 0x237e42585b491bb 0xa9c470c74b0c49 0x23962f1861e91c7 0x174a473c5ff054e)))) (q (q (q (w 0x191a474c4f709f2 0x23b62fd88eb8d22 0x1a7432248ef8882 0x17ea479c68d11e3) (w 0x179434248f58bbe 0xaa2316c62d0ae6 0x5247bc5ff11ca 0x184239ac77f0e6a)) (q (w 0xafc40045e58bca 0xad2308c7b50f06 0x11843c8477f837e 0x195a47cc7850f06) (w 0x134c22088fb91e2 0x23fe2f185fe91fb 0x2032480c1db0351 0x240e3c287b7057e))) (q (q (w 0x178e2f1865d09a5 0x502482c083045d 0x1d1c0d4414191de 0x18c419e47478ff2) (w 0x1d663ac81a8920f 0x177430349099036 0x16642e245dd832a 0x242e2b987bc8c0f)) (q (w 0x171c27c859d1201 0x163a480c18d0b8a 0x243e279890d89f2 0x134c11288590cad) (w 0x244e0fd822c9223 0x163a48ac1fb0a95 0x139c2a449178b32 0x246e45a831e9233)))))) (q (q (q (q (q (w 0x195c48ec69d0c75 0x24862cc85c0923f 0x144a491c8cd0bf9 0x1922492c1b50a4a) (w 0x4f405f492790ea 0x51a09ec29b086e 0x1c3c3b3843791de 0x24ae348863c9253)) (q (w 0x24b619983390a29 0x51a497c5190a05 0x1d8c00a4931908e 0x1d0c00a49338e62) (w 0xa4c05f47438f8e 0x24d608b86fe8527 0x24de27984f90b19 0x160249cc1f9045d))) (q (q (w 0x6340e448ab9156 0x24ee0ed85808393 0x15fc2be838d0a75 0x6c41288230927b) (w 0x13d427c85c2927f 0x36413b82b09283 0xe2c1c885809287 0x251e2f0867e928b)) (q (w 0x1dd24a4c04d0a95 0x152a4a5c76708c2 0x15924a6c20b0432 0x10321dbc4f7076e) (w 0xba24a7c3470696 0xc82174c2eb033e 0x77413342eb8476 0x254e34b85d492a3)))) (q (q (q (w 0x16d24aac5170b65 0x189418f495788da 0x88c305831e92b3 0x175c2ea800092b7) (w 0xa9c41f85b68bab 0x20fe312831c8baf 0x257615e82bf0dc9 0xc520e3c18d038d)) (q (w 0x1d7a4afc19d033e 0xd424b0c75b057e 0xb042da496387ee 0x255e160895692cb) (w 0x13a24b3c1ad0a09 0x1872274c19309e6 0x1342a749698bc2 0x1242a7496b8096))) (q (q (w 0xafc190496d808e 0x25c62aa854892df 0x18a2440c8810c75 0x7ec11745e18bc2) (w 0x17862f0867e92e7 0x15542e949758642 0x25e615f871492ef 0xc74470c8e10549)) (q (w 0x25f603c817c92f7 0x8ba4bfc29d0ba5 0x8ba4c0c20b0422 0x25a4335498383aa) (w 0x25a61c981e88cd7 0x26161c4838703d1 0x1af24c3c5810f79 0x8f44c4c7710476))))) (q (q (q (q (w 0x20c44c4498b843a 0x2636478867a9313 0x14324c7c2c10f81 0x1a44334499186ba) (w 0x237646e85b29327 0x14ea4cac43106a1 0x265e2bd857f03c2 0xd424ccc2110621)) (q (w 0x674176499b890a 0x267e2158350933b 0xa9a4d0c4670b69 0x14e24d1c5030cd6) (w 0x26962e085c503ca 0x7224d3c1fd0465 0xad44d4c2b103ae 0x1b5436480149357))) (q (q (w 0x1b5633e85728d93 0xcf400089530c61 0x65e0cb801492a7 0x163a4d6c40106a1) (w 0x9e415a49af89c6 0x26ce13c82f29363 0x1b2a4dac4330ba5 0x1b7a4dbc75b057a)) (q (w 0xa7418b49b9835a 0xf41a849bb8b9e 0xe141b649bd8342 0x270646d84d0937f) (w 0x12ee25d834b0979 0x1a0a25ec12b0eb9 0x75c0d449c38cbe 0xac415a829703ea)))) (q (q (q (w 0x16324e2c27905e6 0x118c26849c7886a 0x14cc23d85c09393 0x17040f285c49397) (w 0x1d6c03086a8939b 0x50c476843e939f 0x3ac078801493a3 0x275643284d093a7)) (q (w 0x31c0a149d78286 0x276e13c859293b3 0x27761cc839b12a5 0x51a4efc4e70b19) (w 0x278e15289e191ea 0x174c14b82190351 0xc724f2c5c5139a 0x16542d848df91be))) (q (q (w 0x14342c689e78a2e 0x27ae290858093d3 0x23ee22088fb09a9 0x27b6209841112a5) (w 0x26b24cdc4811335 0x21b40a249ad87fa 0x11b442f85b690db 0x260c119485f8a32)) (q (w 0x27be4e1865c9307 0x15b24f8c2790b1d 0x6521f6c51b07da 0xc7412282430586) (w 0x17342b24243863e 0x7140ce81d50b02 0x27ce2ae85aa848b 0x6e415581a90b8e))))))) (q (q (q (q (q (q (w 0x16342c98295048a 0xe1c1c1841b0a1e 0x15241b689bf068e 0x156429e424589ce) (w 0x168c2cd81a913eb 0x6a42e289f493ef 0x163c21482710556 0x76c1a889f70b1a)) (q (w 0x11444e2875c93eb 0x1d8c3b687310836 0xa544f981a8938b 0x149c4e2858d0b26) (w 0x76c0e289f5068e 0x1db4398850d0a2a 0x1dda4e2c4e70ec6 0x16341a889f38b3e))) (q (q (w 0x2714122844f06c2 0x15241d0839f009a 0x1d8c3b687310a9e 0x9fa122c00b09ce) (w 0x16342c981ff0b46 0x2c39884e7048a 0x115c23a86ca938b 0x164223ac0c3018a)) (q (w 0x247c1e149f584d6 0x56c35349f989aa 0x192a4fdc9f907ca 0x12a437748e591ca) (w 0x1a9c32b805509a2 0x174031869d00a2 0x9ac15289e30c32 0x10cc2c685910a82)))) (q (q (q (w 0x12fc22b876908b2 0x16544fa49fd818a 0x187c2da89f5854a 0x192c34e865f0d1a) (w 0xd6423384410c8a 0x3cc06289fd0ece 0x27143b7800b0e1e 0x27f63ad86cb0582)) (q (w 0x16042a0809300a1 0xf943b8858d0d4e 0x165428b805d07b2 0x16dc1e483c31066) (w 0x1a44346863d12ae 0x110432286470d3a 0x1da41ac84670192 0x27f426384c30ece))) (q (q (w 0x27143b786cb0582 0x1a7441f40938eb6 0x27fe0a186478bee 0x1d7c4b086ef022e) (w 0x51a500c17302ce 0x18c1f283c51246 0x11d43b48a010d4e 0x280e3ad8765097e)) (q (w 0x18c0a389230791 0x3541ac81750d4e 0x1c3c50187670996 0xdbc049876f0eb6) (w 0x248e3b28763138a 0x252c26189fb0ed1 0x130c3b3876906b2 0xdbc0498923098e))))) (q (q (q (q (w 0x1d944e2876f0ec6 0x27d44ab40938b5a 0x1a7432f868d0c3e 0x32422086450c96) (w 0x1d9c3b4835908ce 0x27f416084c70986 0x1d6c4e2876f0d96 0x127c24a88d09247)) (q (w 0x2804353806307ca 0x12fc387876908ea 0x248c049875b098e 0x1d943b189c506de) (w 0xf9c2c0877091a3 0x23d415249f587b2 0x27ee2aa877691eb 0x258403189311312))) (q (q (w 0x5d40bb86a70ebe 0x1d6c38784cb01aa 0x1d9c3b1836f1246 0x27f64e2876511a2) (w 0x179e27f85e70ccd 0x147432a866509ca 0x35c00089dd0bb6 0x23ec1f28359019e)) (q (w 0x252c0ad86a707ca 0xd644fe84c30ed2 0x24c49188d10ece 0x1dac39787610b5a) (w 0x1dbc3ad8041083e 0x1d8c4e2836f0eca 0xa3c2ac81a88127 0x33e2e289cd134a)))) (q (q (q (w 0x145c2e182b70549 0x197c30f866d09fe 0x1d6c06bc4410c96 0x32436548d184d6) (w 0x1d9c1ac88d10906 0x138c067845908e6 0x1cc42cd858d0b22 0x23463b7875b0eda)) (q (w 0x1dd2491c9fb0ee1 0x27143b288d10126 0xf6402e83d68127 0x1d9c26488fb1252) (w 0x24a62608769098a 0x45c330888513b1 0x1541ec86ef09aa 0x1d9c039805107ae))) (q (q (w 0x1c3c2608769098a 0x127421f40558992 0x1a7430086450286 0x27f633086570c5e) (w 0x226c4914a0181aa 0x1b2c02a86a71402 0x150406784590906 0x1cc42cd858d0b22)) (q (w 0x1c3c26087690eda 0x15626287670992 0x197428c89c30ad9 0xf641fd84d50ee2) (w 0x1da43b7807307ae 0x23b40a349c38982 0x27b402e8a03887e 0x28161ec83eb07ae)))))) (q (q (q (q (q (w 0x2814503ca0109a9 0xd5c1ad89c30d4e 0x1dac39787611252 0x1da43b780410aa2) (w 0x132438780d50982 0x1dd44a584c50ece 0x13043b484c500aa 0x1d8c04984c506e2)) (q (w 0x281a02ac9c50eb6 0x166c2c880cf08b2 0x21ea049c76d0e62 0x13043b480931296) (w 0x1d9c264870f01aa 0xdc41eb83d9098a 0x27143ad8763098a 0x24e02a80450226))) (q (q (w 0x166c23980cf0b21 0xd6e1f1856c86af 0x1ddc2aa87710a32 0x15442fb869d0cf6) (w 0xd5c3ba89298286 0x12fc387876908ea 0x1dbc3b68731098e 0x32406b44758eca)) (q (w 0x33c22c84830d96 0x1cc42cd859104d6 0x35e3ad876f0eda 0x354477c8ef0285) (w 0x44c25e870f140b 0x248a503c7671296 0x248e33684ff0a32 0x248c32f85ff0285)))) (q (q (q (w 0x1da4261870f01aa 0xd6406b8775140e 0x44c3ad84750ece 0x154025854f09c6) (w 0x24c3b2876306de 0xd5a025c9c50ede 0x26ca02ac59b13be 0x12c3ae809383fe)) (q (w 0xd5e292850e81af 0x6a42b284758372 0x16340fb85a30b3e 0x1db439884e7048a) (w 0xf7c26a45ff8696 0x281e13c875c938b 0x115c2198a098b22 0x131c38789290186))) (q (q (w 0x13143b284bf0ed2 0x1dd41b780d70226 0x1db439884c500aa 0x12c2ff876f0ec6) (w 0x282e0ea81c89253 0x283633284e509fd 0x120c36580c710f5 0x166c2c880cf08b2)) (q (w 0x1c3c089876d0e62 0x270c4fd840c941f 0x252c260834b0aa2 0x1da41ec8a0f0eea) (w 0x1d9c26484c107ae 0x12f4265440d808a 0x5dc07a44bd899a 0xc5c0d482cd0562))))) (q (q (q (q (w 0x16442d1859f129a 0x1d7426188d304f2 0x1db439884bd0ed2 0x35c206800b0ec6) (w 0x17fc3b1892906e2 0x27cc2c6404b8096 0x12c206c53f01af 0x164c2a082f28097)) (q (w 0x12f63b1875d113e 0x2bc2ffc9f30b21 0x1d8c0258015097a 0xc14377404b8e62) (w 0x234e2548777097b 0x270e500892989a2 0x1c3c3ae82790eb6 0x28244684a0f8992))) (q (q (w 0x266c3b48a0f0eca 0x16443b380cf08b2 0x1db4398859b00aa 0x237a02ac34b0ec6) (w 0x6dc3af82af056e 0x253409681a905f2 0x164417985950b46 0x1cc44ed82790a82)) (q (w 0x33e00280030eda 0x23460db82d30565 0x1342067c0cf0eb9 0x270c3ae4a019402) (w 0x1da44a580cf0eb6 0x132426087670e1e 0x1d724e1c775098a 0x116422b802f1362)))) (q (q (q (w 0x1d8c39889d3019e 0x33e263804b0006 0x274e26889ef0ad9 0x1dc4469851907c6) (w 0x1d742a887770aaa 0x2740b3805a941f 0x1a9c2ac81a904c6 0xf641f183e50ee2)) (q (w 0x1cc4469827309a6 0x2f40884a118eda 0x1974508827f1162 0x164427189230cbe) (w 0x8c01489f30b1a 0x1b2c072845706a6 0x33c507845908da 0xd2c39884bf0ed2))) (q (q (w 0x1d9402580050006 0x33e31c833c817b 0x283c3b2463987b6 0x28460898142941f) (w 0x283e3ba894b141d 0x17fe3ae82790bfd 0x35e49184e301ad 0x18c509c1750d4d)) (q (w 0x104c36589dd0792 0x1104221846508ce 0x35c32f86410c96 0x1c3c2ff875b01aa) (w 0xd6450787690986 0x270c3b280bd0ece 0x1cbc3b080550eea 0x12c00b841f0ed6)))))))) (q (q (q (q (q (q (q (w 0xd5a02ac40d0ede 0x2f60d485650376 0x143406bc02f0a1d 0x167c05e819d13ee) (w 0xd2c273858d0b46 0x1db4398804b00aa 0x15607386ca8097 0x13441abc86b0c31)) (q (w 0x17fe45384fe881b 0x51a30cc5750b81 0x32447d464181aa 0x14641f185fe90d7) (w 0x270e32f864a914f 0x15b24fbc1ff113d 0x1dc428c886310a2 0x210c18e48518ede))) (q (q (w 0x27e250ac661141f 0x18bc3104a1787c6 0x286650a84d08c43 0x21463b883e310a1) (w 0x134a50dc6210551 0x11642684a1d87c6 0x28861f18570943f 0xdc6262837107ad)) (q (w 0xd44511c55b0eed 0x1db43b1804b144b 0x289e01581c88097 0x1d6a514c2af0562) (w 0x67c5134a2b84f2 0x134a513c2af0562 0x10b44d24a2d87e2 0x15b44c6843c945f)))) (q (q (q (w 0x13524c6c3e306b2 0x15b433f86810cb6 0x28c606a81428cff 0x28be1a8899b145d) (w 0xcf433186970c61 0x1db420a8a248c63 0x1a1a519c04b0ec6 0xcf42cb86370caa)) (q (w 0x16dc1f4828b146b 0x1a341f6856d0b62 0x6a21f6c5190cf6 0xbfc4d8827910ee) (w 0x30c06a875b0eba 0xfb434e8645087e 0x132438787770aba 0x252c28c898d0eca))) (q (q (w 0x10a421689a50eea 0x1d9c5118351083e 0x1dac39887611466 0x103c2a887630eda) (w 0xfb63b8876f0096 0x284a4c6c51909fd 0x27d6260876513ea 0x13941ee83e10c61)) (q (w 0x197c33d89230ada 0x1d84322864b0d3a 0x14642a8876b0e5e 0x15bc11a89f48c97) (w 0x77415949238ada 0x6ac19382691427 0x199c1e1850313ea 0x248c33d869d0c76))))) (q (q (q (q (w 0x35436589dd0eb6 0x119c06180d3019a 0x192c21e844308ca 0x14d428c87770aba) (w 0xd44517841f0eea 0x1dac39787611446 0x103c2a887630eda 0x130c38787710096)) (q (w 0x1d9c260876506b2 0x1dbc1f68769097e 0x1964475843e81a7 0x140e16682ae87db) (w 0xac2069c9fb01a5 0x75c2e3464b815a 0x143a4fac5290a1e 0x28be2948a238372))) (q (q (w 0x28de2ce82710b1d 0xd44214842b13c9 0x12c3bb855b0b32 0x2796398876d0ec6) (w 0x28963b1876d1449 0x1434287802f06d9 0x28ee1b385149473 0x21f6286887d0a29)) (q (w 0xd9c2a789f70eb9 0x28f6273876307a2 0x28e41f185170ad9 0x10b42c78a3d0eca) (w 0x191434e867b144a 0x113c3b3894b087a 0x12c20785510ec6 0x279443e83530ee2)))) (q (q (q (w 0x28963b680d309ce 0x163c2a782ef04fd 0x106c1a5842d0746 0x14016819f0566) (w 0x14f40ed81e50006 0x28cc2608a3906da 0x21f402587630e62 0x1db406984e713ca)) (q (w 0x1702025ca250ed2 0x27ec02540d38a42 0x27962cc85d28097 0x45c36580c510f5) (w 0x2694377845908fe 0x1ddc2cc89e5096a 0x166450449fb8eda 0xf8c4fd875b0eee))) (q (q (w 0x13143b4870f0eca 0xd4402584bf098e 0x27ee3b8876d0ec6 0x176c28d86551419) (w 0x104c00e800113da 0xf1c21e84410736 0x19b431d86451066 0x197432b865f0d3a)) (q (w 0x761f18359099e 0x16421cdc1db0a71 0xdc228dc59d04e2 0x8043b28003008e) (w 0x152c3b482ef003a 0xed4258894d08b2 0x16444d284a3075e 0x1d9c3bb859913ca)))))) (q (q (q (q (q (w 0x1cc4397876113f6 0xe943b7804b0ed6 0x1dc43b6876306a2 0x12c631b833c803b) (w 0x27b62ca84e30b19 0x16342c982950b55 0x1b5610386d493f7 0x19c434785530d22)) (q (w 0x165434b85b110a2 0x138c272858d0cc6 0x14643b5872f0ec2 0x154e3b883e30ede) (w 0xf8c3b785190bcd 0xb1418e45e78ee2 0xd642a985e68cc7 0x258418e4a098eca))) (q (q (w 0x18d61038634941b 0x15b42b9846b08d2 0x1dac3b0867b1106 0x21742d848838a32) (w 0x18ac4d88a0c90bb 0x19740a1865f0186 0x1bbc3af84cf022e 0x6ac18282fb11a6)) (q (w 0x1ddc28c85530a02 0x1a743ae86670bee 0x1dc43b783e31106 0xe7c0ff854a8aa7) (w 0x115c07280db002a 0x199427284ff06a6 0x1b2c19e86370caa 0x1164236846b08d2)))) (q (q (q (w 0x1cbc3b0875d0aa6 0x14643b1876b0e62 0xf8c441869d0cce 0x1d943b783a50ee2) (w 0x131c26287690e1e 0x16422a9c775097e 0x19644944a2585de 0x16542d8868f0d22)) (q (w 0xe742a5875d144a 0x1dbc4a58a090a32 0x1d9c3ba8771074a 0xbbc3ae468f8aa6) (w 0x21c427185930a92 0xbec121875e9253 0x199c34e86250eba 0x181433284e509fe))) (q (q (w 0x117419e86370caa 0x174c2ca892908ca 0x1d941ac877711b2 0x1d8434787690982) (w 0x14641d2876b0e5e 0x1d9c3b787710eea 0x1d8c1a8801d0aa6 0x6a200ec04b0eda)) (q (w 0xa444a6857b0a5e 0x27942c883af076a 0x28343af42438b32 0xf1448f84d28aa7) (w 0x222a31bc3e500c6 0x13742e2466785ae 0x1cc412187768d1f 0x1db43b183510096))))) (q (q (q (q (w 0x12f43ae4243803a 0x12541e244bd822e 0x195c31f84d31253 0x17dc2fe869d0d02) (w 0x1ddc25e81450bef 0x2826263870f00c6 0x7c209841113b9 0x14141e1843d0a3a)) (q (w 0x19b431d864509fe 0x197432b865f0d3a 0x7e1ac84cf11fa 0x23ec15b889712c1) (w 0x16542c3875f11be 0x1ddc37785d30616 0x252c1ac801f0952 0x1a9c2718a090ece))) (q (q (w 0xffc3b285470ed2 0xfcc1d689ad076a 0x90c3ba899707b2 0x12c3b5872f0ec2) (w 0x1db43b183510ede 0x17f40a2401d803a 0xf1c121c63f0d02 0xc0c3ae451d80c6)) (q (w 0x10c414889cd0352 0x1db4398877713ca 0x742cd85910096 0x18fe162885e8c77) (w 0x15242a3804f0745 0x1dbc4c687708c8b 0x258416280548d3b 0x24ac33440558ebe)))) (q (q (q (w 0x12be25785d28cd3 0x12bc3bb48978b3e 0x163427185e6895f 0x1dda2f3c76f06b2) (w 0x1d8400f84a30ba6 0x265c1ec876b0e5e 0x1da44a585e71257 0x1dbc3b68765095e)) (q (w 0x163427187670eea 0x2804503875a895f 0x252c3bb85d30946 0x1324260870f0ed2) (w 0x7431d8591095e 0x744f987670096 0xd4c0618456895f 0x19b4300869d0286))) (q (q (w 0x1974330865f0c5e 0x12f4251843109a6 0x1dc41f187770ba6 0xbec13c85528bcf) (w 0x197432f862b0eba 0x1ddc2e984a309a6 0x16442f3899707b2 0x27cc38787750eda)) (q (w 0x1da43b2864509c6 0x12bc25f84c7098a 0x1d8c00e834b0c76 0x23642e9401d8096) (w 0x154e1ac8832895f 0x179e177820b0401 0x179a300c3d909a9 0x1cc448c8593009e))))))) (q (q (q (q (q (q (w 0x7402584e70a8e 0x18ee290857a803b 0x140232ec4af0eed 0x23cc21e465f8356) (w 0x277616288de8e63 0xc824f9c0630289 0xac1574a01857a 0x18c3534a078562)) (q (w 0x283616885c49413 0xa4a274c33909d1 0x6441414293814a 0x7160c681c48507) (w 0x106a0e6c18d0399 0x13e42d4441b866e 0xdce19983728b53 0xdb21b5c33306d5))) (q (q (w 0x644140436d8666 0x107619b841c8503 0xe8a100c18f0401 0x6340e543a3866a) (w 0xdbe199836e8397 0x228a13fc19104fd 0x13e42d548a389f2 0x21fe19a887e8b57)) (q (w 0x14d229bc4f50a6d 0x13d429c453589ea 0x14f627a853c8a73 0x14ea2b2c4f70ac9) (w 0x644458453b89ea 0x262618c89889163 0x179a4dfc333137d 0x13c42cb45e78322)))) (q (q (q (w 0x61e0c381ec8b2f 0x13920f6c18904d9 0x1ec4d3418b8316 0x139607188d084db) (w 0x21aa455c3331155 0x1c05e486b88c6 0x7e230801e817b 0x22edc5db0001)) (q (w 0x180c0ca40018bb2 0x65630281948bb3 0x17ca19ec6330679 0x1a442f745f38d36) (w 0x17ae34085ea8bdf 0x17c22f6c62f0bd9 0x18bc2fa45f18c5e 0x180e34b86088beb))) (q (q (w 0x176219ec6990679 0x19e400045d98d16 0x176e32a85da8003 0x17a2258c6550961) (w 0x188c30b45e98c46 0x6360c680148c0b 0x520cdc19b0029 0x63c00a41938326)) (q (w 0x6460c88014831f 0x520ccc1990029 0x1c3400a46098e7a 0x188e3a680148c2f) (w 0x52317c7510029 0x1d5400a46338dda 0x5635280148cab 0x6a2003c0070351))))) (q (q (q (q (w 0x440d4400d801a 0x6a639f81a88023 0x62e27583310315 0x18220c9c3390325) (w 0x1f440d444eb8652 0x182638c86168353 0x18ba30bc7d50c45 0x1be431946238fb2)) (q (w 0x18ce3ee86548c5f 0x2f200ac6b10029 0x10b432e40bd89ee 0x12c3b6876306a2) (w 0x1d8c32e4655803a 0x12c232ec04b0eda 0x248a22ec46508ba 0x1b2c18f83c30ad2))) (q (q (w 0x119c42188cf0cfa 0x21c4337866d1326 0x13043b283590d3a 0x1dc428c84bf0ece) (w 0x1cc443144658ede 0x1194332818a8ad3 0x1dc429a856908ba 0x1d941ac87610ed6)) (q (w 0x1dbc25f87670982 0xbec3af89970eea 0xeb43ae87770b32 0x16542c28547072e) (w 0x103c025876d0cba 0x119600e8655074a 0x2cc0c883690835 0xa6410580108a6b)))) (q (q (q (w 0x14540ed81c50562 0x2b4059836d0b1e 0xe8c1a5841b000a 0x13c25f84c11472) (w 0x119427389190a8e 0x1db43b1804b003a 0x15a601081c888cb 0x64232ac02906dd)) (q (w 0x163a32ec00d000e 0xc8233cc41b0166 0x2b44d54681858a 0x17842b8468b800a) (w 0x176c30a4691863e 0x16d4479843e8c2b 0x1a6642485b68d2f 0x271a34dc1171461))) (q (q (w 0x10b42c946a58856 0x166c06946b18b1e 0x3b407481928ddb 0x1c36056841a8df3) (w 0x16da398c235063d 0x145c39ec3211096 0x1cfe2bf857b046a 0x3400880071265)) (q (w 0x90e12183c48e9b 0x27623a8c06307ce 0x9ac4d74755822e 0x9ec07482b08fa3) (w 0x234606a893090e3 0x24ca479c40f087d 0x754157492386d2 0x26be06389d0934f)))))) (q (q (q (q (q (w 0x1a5a376c4810dd9 0x22041e146978192 0x15642bf48818ada 0x28962a88546938f) (w 0x1592519c1430e1d 0x1dba51ec54f041e 0x45c3774a3f90fa 0x290e064843e9483)) (q (w 0x1a5a522c0270319 0x31c50146978582 0x283c3264a0388ce 0xd640318140948f) (w 0xd4c1ac8a3e8283 0xadc18e4a3f8eda 0x292e31683209493 0x1a2a316c62d063d))) (q (q (w 0x1a04365468b8166 0x5c40b5875f1062 0xebc2a3468182de 0x1614495876e949b) (w 0x1dd43b684e309ce 0x1352495c01d0096 0x29463158a4f918a 0x8443a6c76d0e99)) (q (w 0x265c1da897694a7 0x28fa52ac4e70b0a 0x10f41ac876f09ce 0x21f252bc01d081e) (w 0x246427381ff1246 0x7420c804b0eda 0x14942d0874c9247 0x7d44cb857b12ee)))) (q (q (q (w 0x151c2a483ad075e 0x12c3b687630c8a 0x145c0d5850e94b3 0x12cc25a835094b7) (w 0x26d621889b494bb 0x297e1b085230a19 0x297a530c3450c89 0xe0c2bd4a5f89ce)) (q (w 0xe342be4a63870e 0xc843af438d8afe 0x299e27389fa94cb 0x165a534c4e70a8d) (w 0x1632535c5b70516 0x16c2536c59f082a 0x16842c74a6b94d6 0x29c60dc82b294df))) (q (q (w 0x28ca539c3e309a9 0x18d2070c0c301c2 0x14642b685730756 0x18d646384d08757) (w 0x215a519c2d30561 0xe1c2874a758a2e 0x22140a14a778a2a 0xfb61f684d094f3)) (q (w 0xe342d0853114a5 0x294e2aa89771166 0x29ee1ec83e30ee2 0x289e2d588a3144d) (w 0x223e2aa888f12ed 0x1dba53ec5310af5 0x24ac52c4a7f803e 0xf0c24a84ce9257))))) (q (q (q (q (w 0x192447588cd0cb2 0x139c53f4a81887a 0x1d8c32288d309c6 0xefc39787610ed6) (w 0x24cc4fb824494ff 0x9cc13e874d0376 0x1d8c273859314ee 0x27b42ff4245803a)) (q (w 0x1dbc42883590a32 0x15542ae8771048a 0xd1453d8a7f0aa2 0x298452c4245803a) (w 0x1d8c2aa89770b0a 0x2cc53780108bff 0xd1c322841b0aba 0x215c51f852b068a))) (q (q (w 0xd4c1ac876f09ce 0x17fc3b883e31502 0x1db43b18245081e 0x252c3b38775077e) (w 0x9163bb87730eba 0x139c53483af0c89 0x24ce18284b890a3 0x24ac4f6c345068e)) (q (w 0x295a495c4cd077e 0x133c32b88f113da 0x128c495877107c6 0x1d743b98777048a) (w 0x91626687671296 0x1a24277833b14d5 0x74c14585dd0cee 0x15cc43185b7040e)))) (q (q (q (w 0x196c32c89471092 0xa2e28c84cf13a6 0x22ca19dc61b0285 0xa9233bc38b0722) (w 0x1dac145492b8582 0x1dc43b783e30e5e 0x1a1c4248a6a93a7 0x12941d584b10cfa)) (q (w 0xa2e28c828b094e 0x22040c583990c61 0xe661f18519114e 0x1d7c4b0884d0639) (w 0xeae2e9859505f6 0x1a7427789930da9 0x1684139858e8c63 0x14ac2ae874d0d3b))) (q (q (w 0x139c1b088570c8a 0x38236ac3450ec6 0x221446284d30932 0x15442b686850d06) (w 0x24c2070c0e70756 0x98c06180551412 0x1d343af8457046a 0xbec33b8a63071a)) (q (w 0x25dc00e85a10606 0x1dd41df85550bfe 0x1d34519817e80ab 0xc0c18282fb0756) (w 0x174c28c85890b42 0x248c02584510ede 0x1ddc2668775003a 0x1d722ffc771098e))))))))) (q (q (q (q (q (q (q (q (w 0x11b4365877701c2 0x231446984d281c3 0x1d742a8856d0d06 0x1614322468387c6) (w 0x1d8c22b86830ba6 0xefc3b98777068a 0xac40eb874c8d07 0x168418185871362)) (q (w 0x15442e986450756 0x38434183530732 0x1464145845908d2 0xd141ba86d50ede) (w 0x1543b883e30bfe 0x1dac3b184c70e1e 0x1dd41df872f0ec2 0x9143b987770eba))) (q (q (w 0x105452a835080ab 0x1db43b1801d14b2 0x62c31840e18aaa 0xe6425886650cea) (w 0x14642358469074a 0x10543b789d306a2 0x1db43b1801d1246 0x1d743ba87610ed6)) (q (w 0xa2e3b883e30ee6 0x194c0a283c10941 0xf8c1d288831072 0x21443b883510ede) (w 0xa2c25e840f082a 0x1d8c00e804b01c2 0x1d743ba83bf0eda 0x15425187770ee6)))) (q (q (q (w 0x27b412284c70e1e 0x13343ae877700aa 0xe8c005841a80ab 0x9161ac843c81c3) (w 0x153c2a381f50ac9 0xdd613c82ae8517 0xadc44543998356 0xf06181874c8757)) (q (w 0x11942008a530eed 0x17fe02a87690ee6 0x251c3b78a750ae5 0x14742fe835306b2) (w 0x1a9c08b83e713e6 0x5ac0ba88310dde 0x1dcc02a876902ee 0x139c42489e88c63))) (q (q (w 0xd644ec876f0bf6 0x1104207849d06a6 0x1dd42338773087e 0x29040a14645818e) (w 0x193442188850d02 0x18c436580c70c8a 0x1da43ba84c30e1e 0x17fe2ff877100aa)) (q (w 0x1da42ff84bf0ecd 0x1543b484d900aa 0x143401781c480ab 0x155c2a345ff8a1e) (w 0x191629683508c63 0x19d623d847306a1 0x28e2340c5270a19 0xd42341c50d070a))))) (q (q (q (q (w 0x20d236ac4890906 0x15ea377c431076a 0x156c1a8472f8aae 0x20d617085c68ed7) (w 0xad2426c3971449 0x142c22b488184ee 0x171c2e282b3085a 0x1712441c2d701ce)) (q (w 0xb542e348a78596 0x171a4b0c5291247 0x1554297857d03ba 0x27a6064875a93a7) (w 0x178a4f6c9ad1165 0xc3c3a64a0987b2 0x14241594a25861a 0x22cc3b84a338b7e))) (q (q (w 0x26fa51fc3d907c6 0x112c28649bf805a 0x1cbe4d6872e9483 0xe1434184470039) (w 0x294e3b1885709ce 0x2792453c59d114d 0x1d8c293804b10a2 0x295e06281428097)) (q (w 0x29662ce82730b21 0xc7415b888b136d 0x210c3ae82fb0ebe 0x112425184d10cc2) (w 0x11fc2ad801d13ca 0x1db43b1867508f6 0x1ddc02a84590ed2 0x21d427f488b8ee6)))) (q (q (q (w 0x10f42c7864909c6 0x10a420d83590166 0x12c00e876f081e 0x11641df85170722) (w 0x27a2025c7670b32 0x164424486cb04f2 0x124447e840f003a 0xd6422c8a810eba)) (q (w 0x12c5298a3f0ede 0x1542cc8769077e 0x222c3b387730eee 0x1dbe49989e48097) (w 0x1d741e0c2970781 0x222e2cc85c5139a 0x1543bb87730096 0x19e633c858c8097))) (q (q (w 0x1dda499c2791451 0x12c23284851116 0x14e2025c0550ee6 0x155c1a8405583c2) (w 0x222e1ce8350890b 0x26924dbc20f0401 0x29924f4c3470b4a 0x15fa51fc2b705c2)) (q (w 0x290a529c55904ba 0x26d42454a4388c6 0x18c2245c5550cee 0xd1c25c4631873a) (w 0x29d6089814494cb 0x23ca4cac3af1329 0x166c2c648f38186 0xfcc4b14a7b882a)))))) (q (q (q (q (q (w 0x19dc4da835092c7 0x7742c04a7f8aaa 0x72541c5c31503 0xfcc1a889770856) (w 0x1704296876d0ec6 0x148c4c843f38b32 0x2a1613e82f29323 0x1102543c3af133d)) (q (w 0x199c3654a8986a6 0x12c434346678eb6 0x16445188a2a8d0f 0x28ae3ae840f093a) (w 0x30c06a80c70ccd 0x16643ae8a2b087e 0x195c4788661110a 0xeac2da466789a2))) (q (q (w 0x50c2ca875b0186 0x1d9c24e8a2b1462 0x1d74264870f098a 0xf021d5c04b0eca) (w 0x9e44d882b103ae 0x10fc06180d50eb6 0x199c3ba875d0756 0x196444288f11092)) (q (w 0x1d9c26886610cae 0x13143b984c90e1e 0x12e21d5c04b0eca 0x2464512839d13d2) (w 0x157410589e50a96 0x17144e682db0e9a 0x252c23185990d96 0x1d9c3b683ab08b2)))) (q (q (q (w 0x1dcc0258765098a 0x721d5c7690eee 0x19dc4da827b0836 0x30c16b85c50562) (w 0x27640a1875b0d96 0x1d9c2cc84bd1462 0x289425c43c18aaa 0x14c42d8859512ee)) (q (w 0xd1c1fb88b30a2e 0x29544cf4667868a 0x12841cb8547111e 0x199c00e84bd081e) (w 0x194c42483c10eea 0x198432b8659110a 0x1c3c3b6876309a2 0x1dcc1d585550992))) (q (q (w 0x1d9426287770ed2 0x189451f44a18096 0x15fc2e28839046a 0xfcc2cc83c10d96) (w 0x128422c894b08c6 0x1c3c26287670aaa 0x1dcc02587650992 0xeae1d587690eee)) (q (w 0x144a1e0c46109a9 0x13521f9c1c306ce 0xb8c2e344a190ba 0x1a02329c529097b) (w 0x234c3ae466786ba 0x15ca1d5c7690756 0xfc444d867793de 0x1b2e06482a68d03))))) (q (q (q (q (w 0xeac02584c10ec9 0xeae2d385c48097 0xa9a387c0c513c5 0x16e42e9475d8c42) (w 0x171a3b1c55f0af6 0x10cc2d4476d85be 0x163a42ec5c30eeb 0x139c43e48d389ce)) (q (w 0x267e48185b29297 0x278e01580ad0319 0x12a43c983050de1 0x28960fe854a93df) (w 0x1b32515c2c50f21 0x7ec1794a3f88da 0x2a2e273854e94ab 0x226a3adc9730eb5))) (q (q (w 0x7fc1794a8d918a 0x11b41628a18951f 0x2a4e30582229523 0x47608e811f0bb5) (w 0x65254ac4a91381 0xbca54bc2370472 0x3439a4a998522 0x2a6e00387890022)) (q (w 0x2a7621984290b19 0x8ba54fc0750461 0x2a860fd89150af2 0x8ba551c4e71539) (w 0x10a420d4aa5849e 0x260c0e58232954f 0x10de06384369553 0x1206240872f1335)))) (q (q (q (w 0x1c32397c1b50a1d 0xec41d1470d8852 0xf12555c54f0a92 0x1a1c535491f923e) (w 0x29ae3c48a9a8d0f 0x1cf611e85190e79 0x28f254dc1db0395 0x163a51eca6909ce)) (q (w 0x8b2556c2730b3a 0x8442bf4aaf836a 0x2ace08b81449563 0x2ad62f281ab0449) (w 0x175a55bc8a50a01 0x143428a85170356 0x674127893c9573 0x2af61d684069577))) (q (q (w 0x2afe1088291062d 0x642471c8e30641 0xa5413f4ac18156 0xaca561c5930b1a) (w 0x6341194ac5837e 0xaf44714ac7831e 0x14540ed81c491c7 0xfec35b4ac98a1a)) (q (w 0x2b2e11e823b1012 0x151a566c3611591 0x1aaa4dbc54f136e 0x250440b4acf847e) (w 0x280611e8a0095a3 0x1592305c60b0441 0xa428a4ad38432 0x3a44614ad5804e))))))) (q (q (q (q (q (q (w 0xb428a4ad781da 0x2b6e0d6880695b3 0x143a56ec5911015 0x25142424adf8a42) (w 0x46405b8132890b 0x4662cc89f0816f 0x9fa570c6750cf1 0xebc148854d05de)) (q (w 0x2b822a6c55b0ba6 0x1634059854d066e 0x2b8654e85990b1e 0x19e43b7847905c9) (w 0x13dc568827f05f6 0x2a7457081a70342 0x1634059854d0b5a 0x19720d3c5990b1e))) (q (q (w 0x22c414784f50606 0x69c2e289cd0b82 0x163c2c683370166 0xec42a741a78b32) (w 0xf9c28e43b18a92 0x1476222867888f3 0x1536032806f0d45 0x153438d80610d65)) (q (w 0x163454e851c8a9b 0x2b8623f817e8a3b 0x15ca571c359078d 0xf8c33f4ae587ce) (w 0x2b6e56d87848cff 0x247e1f1891f09a9 0x238a573c0d5087d 0x15642a44ae9835a)))) (q (q (q (w 0xc1b68ac895d7 0x8642a44aed8746 0x197445881f515df 0x13d44e685c5051e) (w 0xcdc059851d0b82 0xf1228ec58f0b1a 0x8f43d948b187c6 0x2bc62b6856f07c6)) (q (w 0x2bce02e809d0a99 0x2b4e1d88ad30a91 0x2bd63d9806f0e29 0x204c00680070c45) (w 0x944125800695ef 0x944125865c95f3 0x3400387388497 0x6341164afb8f46))) (q (q (w 0x6a40068007031e 0x8b40228a4495fb 0x4457d4a45845e 0x2bf60088afc95f7) (w 0x1c8c003800d0c11 0x1cea57fc7230022 0x1ee4003800d0022 0x6f407182b49603)) (q (w 0x163c35888a29607 0x4a4095873a960b 0x2c2610582f2960f 0x1452585ca7706d9) (w 0xd643da4b0d89ce 0x139c2874b0f8f76 0x7740eb822c9623 0x2c5641b85009627))))) (q (q (q (q (w 0x2d258bc42b0835 0x8642e9410b8216 0x2c6e2b08aba9633 0x7c458ec55d0a91) (w 0x7740eb822a963f 0xf941f887ec9643 0x2c96254870a9647 0x2c9e0d285591279)) (q (w 0x2ca6384846d0d89 0x217a595c9ad0b01 0x12a43794b2d87e2 0x15542be4b2f8f3e) (w 0x2cce0de82b49663 0x153a59ac1fb1555 0x118c47e4b3783f6 0x25a61c889689673))) (q (q (w 0x2c4a59dcb25101d 0x7041184b3d83f6 0x6cc54f4b3f95aa 0x6cc03a822a953f) (w 0xac118422b84a6 0x2d0e5608b41804a 0x2baa5a2c2b3055e 0xe441cd4b4783e2)) (q (w 0x171a5a4c5c30b8a 0x16a421983470736 0x64019439b9692 0xd1420540198702) (w 0xd2c20344098812 0x2d2e0ee857c8817 0x8f45a6c5190add 0x9741318afe969f)))) (q (q (q (w 0x2d4e2c384e896a3 0x13525aac843063d 0x6c0194b5791b6 0x23426a83c70702) (w 0xa744bb401b87ca 0xe06290857c8067 0x22ca0bdc30502f5 0x18ac46284d507b2)) (q (w 0xc7c11a857c96b3 0x14bc22c855516b2 0x2d6e22682b296b3 0x2d665ac82fb0e29) (w 0x160c17d8b5102f5 0x266c24383fd0abe 0x1c8c38c8b590e3e 0xbfc57f89d30a5e))) (q (q (w 0x10141a8417b8e26 0xe441c288568b07 0x29a42ad872c96b3 0x14a42874b5d873a) (w 0x153c4fb871296bf 0x1c6420b86090742 0x26da5b0c4e70d62 0x6e40da827f0016)) (q (w 0x27dc57f85250a1e 0x29a42a78a3d041e 0x1cb25b1c4e70e32 0xd445b0858d0b3e) (w 0x1c641b3835d16ba 0x1c4a5aec4e70e46 0x1420d4b6185de 0x10643044b6586da)))))) (q (q (q (q (q (w 0x29845b24b6786d2 0x2d842c986b116ce 0x139c38c8543009e 0x183c1124a6196ba) (w 0x16342e689fa96c3 0x1c8c1a3836101c2 0x29841d8854916ba 0x29b439640e189ce)) (q (w 0xd441d1800306da 0x1c6453083b101c2 0x3865ae84e70e46 0x29b42c685a316c5) (w 0x139c1a586b1082a 0x9c458282b094c3 0x2d8e0cf853d0bfe 0x6e428781e50565))) (q (q (w 0x16ac57f858f04fe 0x156c4fd845316c6 0xdb453083510aae 0xc00581fd03fe) (w 0x83c5ae87230e32 0x139c070854f14d2 0x29843b589fa88a7 0x1c8c38c836916ce)) (q (w 0x29860708a6909ce 0xd445b2855b13f5 0xf743434b6389ce 0x251c346856d07c2) (w 0x119c21e864911e2 0x103c21781110d8e 0x1c9c29e858d03ca 0x2a8c39685550b3e)))) (q (q (q (w 0x8c0168b63083e 0x1c7451c836d0a2e 0x1c8c38c845314c2 0xd4c27387210e2e) (w 0x15443958b5d0e36 0x272011c0e114d2 0x7fc38943dd846a 0xf8627380e10a9e)) (q (w 0x44436384670d2d 0x164c20789e3014e 0x6d438889b704fa 0x168457f81d70372) (w 0x153c534820f0e32 0x1c42217c59509ce 0x1b1c23386970562 0x2cc4f180a70222))) (q (q (w 0x10bc4fd88a3081e 0xf8430486790b2a 0xd941c48a770e3a 0x8c1a3838506c2) (w 0x1c8c38c872b01c2 0x82c48c402389ce 0x2bfc070c55d014f 0x69c2c78271145e)) (q (w 0x8c39684e70b32 0x155c29183508047 0x14f41a28a3c86cb 0x1ac42ce85a106ca) (w 0x2b2457f82710b1e 0x13c0fe81f714d2 0x76c39187190006 0x8c42b84e70a2a))))) (q (q (q (q (w 0x18240e0820087c3 0x16342c780b304e6 0x10bc2d0872c885f 0x8c28a83e10346) (w 0x7d438943e189ce 0x14540ed83e115fe 0xf86011885709ce 0x16842c782730e25)) (q (w 0x14540ed855d15fe 0xf842a4802310ae 0x1b3a011c72d09ce 0x171a1f0c7ab08ce) (w 0x119c36d442f85a2 0x118c406445388c2 0x1b62291c4530dca 0x20042b6c7f508da))) (q (q (w 0x118c3f145238a46 0x11c11646978dae 0xabc0558282808f 0x7f445647218566) (w 0x11e02382309147 0x171c2e184330909 0x7840ed8230890b 0x13d424685c0915b)) (q (w 0x278e1a484f9069e 0x28be1a2834b0919 0x2b5a224c4490e19 0x114c2b640ef81de) (w 0x1c3619a89948adb 0x2a1a00cc1d10031 0x4432e41d1866e 0x26560d28b1a8cbb)))) (q (q (q (w 0x14d2530c0f11665 0x13dc1b24535866e 0x27ee49b89fa86cb 0x2d224f4c34f13d1) (w 0x6745934a879282 0x220e239888295af 0x21e04380030111 0x22607b800501f1)) (q (w 0x151c2a4804f0745 0x3e60d4865c81ef 0x22232ec1a51575 0xf1a55dc16102e6) (w 0x2c6e1ac83e500ca 0x163a593c7a315f5 0xdb2599c6b10b56 0x35e42b84e701ae))) (q (q (w 0x2d26017850b1535 0x2d763f983e50d85 0x2d8e35083e50df5 0x2d9e16682c715f9) (w 0xe8a5b4c99b1419 0xa441584b6b875a 0xd3427b80f696db 0x1d325b8c4f316df)) (q (w 0x7223a6c2cd058e 0x15f25b9c283000a 0x20825bac4f509ee 0x24f25bbc7f306b2) (w 0xaca5bcc1bf0362 0x6fc5434b7b804a 0x3a413d82b496fb 0x2df65be82b296ff)))))))) (q (q (q (q (q (q (q (w 0x2e062878a770a79 0x2e0e41085191059 0x8025c2c6a50cf1 0x2e1e2a48547009e) (w 0x29a402782090401 0x197c1594b899232 0x2e2e14e85c28cbf 0x2e3635b83e70fc9)) (q (w 0x2e3e2a483b10ac9 0x18ca563c011158d 0x2e46003800d0022 0x2c2c28a4b93902e) (w 0x2e5627485489617 0x16a5cbc0a90259 0xbd457e4b998776 0x39c1584b9b85ee))) (q (q (w 0x2e7e2a0857c973b 0x2c1249dc4df1275 0x7541ba4b0584f2 0x13cc5b34ba19266) (w 0x1d66409875896cf 0x1c00680110325 0x9bc07c4ba389e6 0x2e9e008818c974b)) (q (w 0x17125d4c1a9001a 0x14642d94bab853a 0xcd41a0828a975b 0xc045d2428b8672) (w 0x6c45d8c2f3175f 0x2ed603a82329767 0xaca5dbc0a905e5 0xac1584bb9805a)))) (q (q (q (w 0x2dea5ddc27906ea 0xd7c1eb4b7b804e 0x9e413785a886bf 0x2ef605482b08b53) (w 0x15225dfc96d110d 0x2f0e5c78bc1842a 0xaba5e2c23f0d45 0x6e45d24bc7837e)) (q (w 0x2c2a5e4c2b10566 0xbec3964bcb8372 0x217642e842e979b 0x1c6a5e7c251155d) (w 0x7ec5e74bd186b2 0x119c06485d6979f 0x2c4c5d145d78582 0xb545d14bd3852e))) (q (q (w 0x22d418d4bd58596 0x3400886c8916b 0x1b7636e80070dba 0xaca5ebc83912b1) (w 0x63a5ecc2d30362 0x2cca5edc011000e 0x2f7616882cd1746 0x4400680070e85)) (q (w 0x6cc1164bdf8fd2 0x101a5f1c26117c3 0x2f962be85810abe 0x2f9e3f581ad0f01) (w 0x34003818f12e1 0x2fa65d181a90022 0x2e8c07c891715ed 0xc242d68ad10022))))) (q (q (q (q (w 0x16642e14beb860e 0x9842978b3097db 0x2fbe1928beb97d6 0x2fc606a80c50db1) (w 0x1d224d1c1ad1345 0x44003862f0952 0x1c3a44bf3801a 0x1bca3a4c00d0022)) (q (w 0x31c3ce4bf5822e 0x1e0a5fbc6cf0e26 0x2fc65f886cd018e 0x2fe60d680c50dbd) (w 0x1d225fdc00d0029 0x4457b4749900a 0x2ffe0d688b697fb 0x1e9438980c500c2))) (q (q (w 0xf12600c6cf0d56 0x207a307c2230c1e 0x1602601c791035a 0x1bc4334c0587f6) (w 0x1bc1e44867943a 0x302606a82a6980f 0x25d611e8975169d 0x1f42605c1d50465)) (q (w 0x16cc45085010b2a 0x1f4642485df1326 0x2c72606c2c50e79 0x19ac2804b1d83ea) (w 0x303e108822c8cd7 0x1894608c23d063d 0xc72609c8391012 0xeec2b24c15857a)))) (q (q (q (w 0x36c072818e982f 0x3066294876c81cb 0x51a60dc06f0fc9 0x1844984c1d80de) (w 0x18143444c1f8476 0x13e427a85c08c0b 0x262c41887bc8d13 0x262e0ee82689063)) (q (w 0x27ea610c00b04fd 0x308e19c83370686 0x309616d82e317bd 0x2802613c2790b21) (w 0x1eaa470c2bd11c2 0x68c4ce4c2983f6 0x30ae41c8142933b 0x1d1a616c1b30461))) (q (q (w 0x2712617c24d04a6 0x70451d49c588d6 0x143c4568b809477 0x30ce53b83509863) (w 0x50a61ac1ad0a01 0xc0c0064c378186 0x30ee0fe822e9873 0x8ba49cc0711271)) (q (w 0x2b545854c3d80fa 0xd6c42688b0987f 0x2040de8230909b 0x310e29085c29883) (w 0x2d7a622c4870b89 0x15fa5afc4e7036a 0x93c3a3436586ca 0xe742a54c4784aa)))))) (q (q (q (q (q (w 0x106a625c5571893 0xaa2626c5930d62 0x1741184c4f8356 0x20e432b8a1c98a3) (w 0x167416c85c498a7 0x31561c1836c85b3 0x2cc262bc0d10ba9 0xf5428a4c598a4a)) (q (w 0x16544aa4c5b8462 0x234e46987fa98bb 0x51254dc0271535 0x189460a4c5f9072) (w 0x318652b8839182b 0x157c29786d50b8d 0x12a44654c6385c6 0x319e1f1885e98cb))) (q (q (w 0x3012634c4c90fc5 0xee41a84c6b8a2e 0x2552636c57f128a 0xa840a349559092) (w 0x9961328c0498df 0x140262bc0cb18ad 0x258a638c6650316 0x139c0d34c738b4a)) (q (w 0x1ac03385da98eb 0x31e6059827e98ef 0x30ca63dc5550afd 0x1c72619c4e70b3e) (w 0x10c46364c7d97e2 0x31fe44a822298db 0x11ba640c4e71615 0x191219ec33d0c9e)))) (q (q (q (w 0x11be2bf85810ac6 0x11bc2b1c3ff0b05 0x98c12e874688df 0xabc0238b428b07) (w 0x2d12322c1bf158a 0x67c188464f808e 0x2fb41c88054958b 0x79451140558c0e)) (q (w 0x2d0e1388a6e9447 0x30c0884b4589ce 0x30ce2ad8c329907 0xd42642c1e50af9) (w 0x6c43904c878a62 0x1216242857c9913 0xb4429082571451 0x8ec03282229917))) (q (q (w 0x323602587c30fe6 0x1e4c647c2bf0639 0x8ec4e04c918f86 0x25cc02587c31927) (w 0xc5c1488a54992b 0x2afc1794c979302 0x325464b8c8d03d6 0x132426886610bca)) (q (w 0x325e230882c992b 0x20aa64acb3b192a 0x52c64a4c9984f2 0x7b264ac181029e) (w 0x8408846158c2a 0xafc32386408043 0x1743e187930e5a 0x9040ca4c9b905a))))) (q (q (q (q (w 0xc7418f82b90576 0x55464d8972832b 0x8ec4b74241992a 0x13541f2871a8577) (w 0x18ac41c88c50c82 0x184468496f8c4a 0x1e4c396823b057e 0x904025882d0f86)) (q (w 0x1342120cc9502aa 0x28c4468cae70926 0x18ac41c88f1118a 0x1cb415f83210c4a) (w 0x20b411a87c30f26 0x32540aa8241192e 0x326e11d8b548483 0x327600481bd0c9d))) (q (q (w 0x7e40938bb3008d 0x2ece40d8c9d11ae 0x160428b84a50d0d 0x209c1ec83ef074e) (w 0x1a54268889b09aa 0x12c11d8b550cc2 0x20643e1882d1766 0x22f21d3c9430fbe)) (q (w 0x2f6411980c300ba 0x7e40938bb103aa 0x235c3e1881b0e5a 0xfbe11a8943111a) (w 0x1a1e13382091761 0x20aa5d8cbbb1055 0x1a1c0ea8bb386ea 0x206c5d888d7024e)))) (q (q (q (w 0x325c1d383ef1286 0xe9e64a81550482 0x1b0a1f7cb3b1431 0x90436143a7874e) (w 0x2ec61808afc8483 0x1c006818d0569 0x32565d281a90022 0xc844138a8d0c55)) (q (w 0xadc5d88235049e 0x1a1c2c04a8d9036 0x44c28b882707b2 0x5142db889b09aa) (w 0x18ac41c8849118a 0x18419086250c4e 0x3254546804b0476 0xadc230881b0e5a))) (q (q (w 0xc045c946878302 0x2c02343c1810d0e 0x1a1e0c086870602 0x1d665d18b050eb1) (w 0x134c23083e50fe1 0xbac3e14a8d89a2 0x12c54686611086 0x55459d87591302)) (q (w 0xadc343814f0992 0x90416482d3020e 0x132a120c6c3074e 0x82c18b43a780f2) (w 0x1604413468785e6 0xc8428b856b046a 0xf6442486250b6e 0x50c43d85fb1072))))))) (q (q (q (q (q (q (w 0x1cb415f80d5022e 0x15ae23087930e16 0x20b21d4c3a910e5 0x2e6404e456b8ad6) (w 0x1d661fd80770afe 0x56c0b3856b0f85 0x2cec4e0456b8482 0x7e4038822f046a)) (q (w 0x22344a1846111ae 0x20e40618a109733 0x2e9431282b105e6 0x6c411a824d063e) (w 0x7e40388233045e 0x2e6440b872b0c66 0x89a508c943111a 0x7ac44ac147112a))) (q (q (w 0x2ec62ed8a969733 0x10fc64bc40f184d 0xac434380c3053a 0x4545d84c9d84f2) (w 0x50c4e0806700d6 0x1a1c0618285028e 0xe8426541158562 0x2b4a142c317129a)) (q (w 0x7d42748bb195d6 0x13941598ba50386 0x9bc14288d701c6 0x22144788c9d022a) (w 0x10ec26886610cae 0x20643ef804b1286 0x1cb438587571036 0x4562308a111676)))) (q (q (q (w 0x50c0618c990561 0x2cec2688661110a 0x118439681150226 0x1894398809c822b) (w 0x20e41ec80450086 0x38c0a1833b0c66 0x56c39580c3020a 0x45441640438226)) (q (w 0x15ac3e1815b02ce 0xfbc3e141158482 0x45441682b708c2 0x22da08ac24102ce) (w 0x20ec0a2424180c2 0x45608a880e850b 0xfbe535852f0f19 0x15ae195832f0885))) (q (q (w 0x6ac10f82310095 0x185210fc23500ba 0x1602050c1890142 0x2a241eb41898a5e) (w 0x22f4312805d11e2 0x23d45184615863e 0x12444e848f581aa 0xddc1f584b093a3)) (q (w 0x11040ca84d50822 0x23ac312865715ce 0x12c606a85fb1072 0x18ac47888c511a1) (w 0x17c08e81950c4a 0x17e25886411462 0x209c12383f10c59 0x11642e385170a5e))))) (q (q (q (q (w 0xbf4180890900be 0x1b0c3ab88190fbe 0x1e4c0aa872d02ce 0xc04484405f822a) (w 0x45402f82db05c6 0x47603e898280bf 0x65615981db175d 0x25042e285c30212)) (q (w 0x76c2e344b185ae 0x234603088bc8c5b 0x8b44c480c30096 0x76c0f0852f0566) (w 0x171c18082ef174a 0x9e413784b10eea 0x59c36182d71282 0x2422258c1550e5a))) (q (q (w 0xbf418081090c5a 0xb5c25882b1055e 0x259a02fc11500be 0x14bc24244b186b2) (w 0xea23bac2630c5b 0x4d4101828903a6 0xc5c099831f063a 0x1f7c089859d03a7)) (q (w 0x171438587571032 0x116422f845b1056 0x35459d833b09a2 0x195c31285f90be6) (w 0x44c3c98a311072 0xea611e88268407 0x844522846f0096 0x452237c317063e)))) (q (q (q (w 0x28c2101c05f0406 0x80c15b87930c8e 0x80e0a5872d0226 0x1714207845907d9) (w 0x2ed21f6c59d14b2 0x162c28e4a1183f6 0x8441c04a898b12 0x45c47a4baf8432)) (q (w 0x117c22d81d2976b 0x189432b83ed09a2 0x17e441c882b0be6 0x1f7c08b869b0676) (w 0x35438587571032 0x117c1ef88fa993b 0x2cec64e435586aa 0x1a1c1358bb4993b))) (q (q (w 0x1c2c64e82b705b6 0x45402f82030f26 0x7ac0fd8c8c8407 0x8d41178776976b) (w 0x17945da831f0476 0x1b0c26986611086 0x13240ad8b5d1676 0x17c101872d029e)) (q (w 0xac408488a68407 0x2ed616b82790d0e 0x134420f845f03a5 0x195c2378b3b09a6) (w 0xa7400785f30c4a 0x171446b85f91072 0x42407182f10286 0x250c4a082b10186)))))) (q (q (q (q (q (w 0x1d5c40c87df05ae 0x1cb40c081130e16 0x20aa0e9cc990296 0x17c10181d3176a) (w 0x8ca02fc7c3022a 0x8ec46841158102 0x8b41358c4e83a7 0x17c407420385e6)) (q (w 0x11844ea869a80bf 0x117e4128705083f 0x273c26888651565 0x1b02237c8f90de2) (w 0x219654684d108c2 0xf063848b630781 0x1e4a316c2610c59 0x107e416870b083e))) (q (q (w 0x2c8c35983e30d79 0x273e130818891a3 0xf641f88909104e 0x45c415833b07da) (w 0x1c2c3c986c301aa 0x5a40b982f71676 0xfb60ae872d05c2 0xfb43968b3b083d)) (q (w 0x321f6c15d02d2 0x32641f6441f853a 0x107c46b4a8d80be 0x38c41a8a0d03b6) (w 0xac415782f70212 0xb3c4a18941151a 0x63241ac05f07da 0x2a361578c230126)))) (q (q (q (w 0x11844ebc11713ad 0x30c59d870b105a 0x5a441a8c990562 0x2f3402f83ed059e) (w 0x1d2202fc05f02ba 0x17c40743ed8a52 0xfae1f5895280bf 0x12a1abc3570549)) (q (w 0x3244bd48359226 0xe44246497b857a 0x17142e184311647 0x14bc1318580976b) (w 0x9341174c4f87f6 0x1d40c84c8d83de 0x257451586cc993b 0x25744c786d09457))) (q (q (w 0x2fc406486c692bb 0x7d4575498f8876 0x32860638c1c993f 0x328e12981b10461) (w 0x32960d88a130461 0x2f6e0d4800d17b5 0x329e2d382db0b89 0xa0414980ab0221)) (q (w 0xb8c4e686070b4a 0x3e2654cca70072 0xc140c08ca90606 0x1a2402f8ca70992) (w 0x166433c4cab88b2 0x329c65480f8995b 0x156c6244ca98d12 0x166433c83390daa))))) (w 0x31264a08483098a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1188999232510689289),(13,479173073410974450647488144720672986374158),(14,1094490171595145262),(15,164713781428663573040849641862955673337890),(16,65288783413194361027068039),(17,133606166216734),(25,139104395952309),(33,337590517220126879566627320044458770923585),(35,96768768655499),(37,1425454),(42,76473745663680668939780273),(47,1135030263950286935),(67,927837191354318991),(68,963870386419859607),(73,1094477526070411403),(80,2435204432949642608646),(83,133606502359213),(91,1279072873654460435),(94,623993417178057513059625566343),(103,15052993570294320398402),(105,1121530463808970968),(107,8966162581944348033224),(112,139104530260141),(114,7932973744041330139274),(119,824246153117778006),(123,129757540368588),(124,1026919683100868776),(133,63475431626800710542344339),(138,932341341542989959),(140,9335174031210079281335),(142,932341341543014539),(151,102265185861787),(152,64080595611984007657504902),(158,14832279698),(160,255042247670909128711262617617),(189,9335174030106943537182),(195,163830185680906),(196,1121528812326486185),(197,2900067),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,576948973978616288482086330518),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(211,1139547611231699126),(212,107214464712872),(226,819750800968704134),(227,1035927981531660455),(228,1035923583082487942),(229,1035927981128999046),(230,1035927981531652230),(232,1026942225236975816),(233,292759816382890001),(246,168228769128466),(256,837765199746654346),(257,767579348133044891700750114838),(271,3288653839),(277,788223404620783751),(288,1771099121151404851217),(289,2951834876848101343246),(290,12618036865563303231567),(293,564559297937638673671957897362),(306,1085495067438227601),(310,96218408804491),(319,837769598330101906),(320,1089971177462849682),(321,1089973376486105234),(322,176473696845838),(325,138554572824763),(329,116560246309013),(349,11806461178466844139537),(364,1121529912375124149),(372,1116998273120780440),(373,1441187618644942865),(413,3579082725447916797974),(414,2434136767347830231678982132613144),(426,436896997912944662),(427,1589801458478759958),(429,13577312604388730871887),(431,7674777890850203615367),(434,72846377854967832542462128),(437,1035945575865450695),(438,963883583378350214),(439,1035941177416278150),(440,569515289851756770775348134022),(441,1035945575865442438),(442,1094477526137757862),(448,1121528814205984944),(454,132506990485680),(460,1094477526137757735),(461,5111783787408652626005323712725159),(465,113263389532298),(467,8265105211560008229007),(468,1135039051855175727),(469,1139547609419415733),(472,15168282794),(475,1135039063399211180),(480,871584748658485019619367772188),(494,7674498634683864121393),(496,1116994972370542679),(501,136129065361747252246513225262754831613958),(502,75264229494203686082412640),(503,75264229273503114548084790),(505,1044962121035997319),(516,1080987069898670224),(517,8265100726655300206736),(518,170980568432728),(525,117661972979858),(526,133055135768722),(527,1103507264575438987),(535,1121523865061171383),(539,3247018808625449869326),(548,14564352151),(553,1008889887535603799),(558,122408203798455938494070850),(559,5030631840076710720213665880399903),(562,1094498417932353582),(567,337597330710339251349895452273822281416735),(570,1085494518957400233),(572,4169319983513908494353),(574,8412692696941886718105),(576,75264524646614667106132162),(578,75264524646614665025487024),(581,9335169526510806311126),(592,4464634540575601393744),(599,76473561164708137047490754),(600,108202661326189092844003375),(605,138553499295900),(606,1121523865060974745),(626,100616656593031),(628,16242229475),(629,80273610948675),(631,200118431744044),(641,869295345343209638),(653,1121529911972389045),(654,1121530463943147702),(657,1117015867252736089),(666,8523350641186648252554),(667,1117024664621465768),(668,1080992019110232232),(669,1117020816129196200),(670,1117024664621220008),(678,927828394320977935),(681,100949475365906288218857546),(689,8892357580805304238225),(690,1135039063399170220),(692,1035923583082487945),(693,188022327369750),(694,1008923974476701785),(705,8892294512816187121750),(715,204517015191604),(724,9298262511619103187123),(725,1135043461982617780),(746,14351864145614343323654),(747,4464580488031405129753),(748,14647165183078376472610),(749,14942159955973048975366),(750,15089887040847405711394),(751,3449143),(752,3023169),(753,235851754471504),(754,3547439),(755,98417969029258),(756,3350793),(757,3481873),(758,3547409),(759,3449113),(760,3547417),(761,3416349),(762,3547421),(763,1292586424738635790),(767,8560329705972183711912),(768,193528073035864),(769,3186987),(770,3055923),(771,1139547611231617208),(772,711649014735487006),(773,1445681871819456550),(774,3481903),(775,24181431311148993462222862),(776,9150548936445525671993),(778,4219253765789812504959487639281686),(779,1035908187906162790),(780,9187577559523492823249),(781,157786428899408),(784,3547447),(785,133050705985670),(790,75264524628581574751223977),(791,702641815480746012),(792,132506319446221),(793,1116972981198831736),(794,176478126571608),(795,3579082724901046706193),(796,1010189298781407367250928271426),(797,1121528814205984976),(799,36574175471427284195876889),(800,1288077325875011598),(802,8523269561548874842287),(803,19260776504),(805,950360688727310483),(807,7158165463547868733606),(809,1121523315305160857),(810,1035941177416278159),(814,9150670557827942441133),(815,108205650081569638412247138),(817,175929981149209),(819,1121523315976560841),(820,2941263),(821,1400676665629884454),(826,9187505488733838868674),(827,1589832797848731696),(828,1099011914909532372),(831,4169450606599229603919),(832,4169432588351825117201),(833,70126220951343373106135234),(835,76169411027718040785748122),(836,16711983320),(837,1035943925054292115),(839,136905574064312),(840,508966136890007600),(843,7896134288640320413774),(844,1896081970556502072),(845,1288077325875011613),(846,1139544311555645621),(850,133605831188693),(856,133605831123122),(868,684627416971264024),(869,11437373169657520111641),(874,9187505488733100589209),(878,810742502202212376),(886,9187573055923462873301),(887,1026942225639678146),(892,1022417731398590602),(902,1026942225639629000),(903,2066283061724846432270),(912,8929061902373466046630),(919,1044962122311000233),(920,21476286529),(922,819735405792378934),(924,102264380407942),(925,864771402066083904),(926,36574175471422335386845231),(927,72846488431799447537066040),(929,927821796849270862),(931,963869287847886934),(932,1008905284121591904),(933,3383607),(934,7121276478999942758446),(936,4169319985712931749905),(938,1288077324264382489),(940,4888573274855399165251401295134855),(941,6899902035466106880046),(942,1950089428668301334),(945,76473745654662473696542925),(949,9335119979767274209474),(950,1121523865061171369),(951,626472924476854022259514900667),(954,75264524628581574147121297),(959,1040432131183337622),(1000,8539496118570289373311757392994342),(1047,8264925050529462878257),(1048,8855301942176215605295),(1049,12322934001327489499206),(1050,102816149717038),(1051,3383655),(1052,3383583),(1053,2629919),(1054,9150621011627119288416),(1055,27649384504),(1056,9150666047626010296409),(1057,3547457),(1058,2941215),(1059,157784281120816),(1060,3449209),(1061,3088705),(1062,911224822558414989117568442382),(1063,4464634540573453647920),(1064,8966180596343327277250),(1065,299616552525258935523852427281),(1066,96722330359095831046922296),(1067,133606233923782),(1068,3383599),(1069,207260022423574),(1070,623997044361371742119478616244),(1071,36574175471427284195803161),(1072,4464634536726706651192),(1073,13872496542763753201752),(1074,106394622638968621897580631),(1075,34155733486838173420216342),(1076,1933507),(1077,3579060207452397428761),(1078,3579064711049407315982),(1079,3088743),(1080,1094475876803010707),(1081,2028448957264014187371642338213922),(1082,3481959),(1083,824256599686439062),(1084,100617260703894),(1085,3579064711049407315990),(1086,74962256293719262832951494),(1087,1026940026280878283),(1088,842273746773524627),(1089,9187518998433074962585),(1090,3547423),(1091,102816082608270),(1092,11142297321521979711530),(1093,8412670174545636294850),(1094,828762948495417479),(1095,9335147008512400974026),(1096,1441214007528063023),(1097,1080949679992873053),(1098,1734183115005848895502),(1099,1139544312227045589),(1100,157236404150286),(1101,1585329197751664657),(1102,12987471685631076999248),(1103,8965991420966902775942),(1104,11437526296992653131814),(1105,129754184671371),(1106,3023207),(1107,1121529912375042229),(1108,36574175493949131160223792),(1109,596757225119620152176533700742),(1110,128104850071694),(1111,166578092195854),(1112,12322934001327489499150),(1113,139104396050640),(1114,2398328957552807952398),(1115,1771099121151404851214),(1116,1121523864993988761),(1117,1139547611231568050),(1118,292760366138703886),(1119,16913014941),(1120,1286208),(1121,963850593868234838),(1122,3514721),(1123,2892097),(1124,176478126571600),(1125,436899746759057456),(1126,3481935),(1127,3514703),(1128,1080977169931051089),(1129,9003105600339402604630),(1130,123157852954720),(1131,138548264124550),(1132,9335079445721964413122),(1133,23689961520),(1134,36574286156372784414244886),(1135,544999332492353592),(1136,34154552728568326877552662),(1137,2398324453952576495638),(1138,2810167),(1139,1292563883072208918),(1140,16980418780),(1141,3449175),(1142,2810143),(1143,3247018808625449877526),(1144,3383639),(1145,1540347081171599447),(1146,3209985700644520189978),(1147,1292563332980850710),(1148,9150593984536427307062),(1149,3579064714900986707990),(1150,29319845722928921377816598),(1151,3514655),(1152,9187573042176412975271),(1153,9150593972441799458873),(1154,932341891634380959),(1155,14315123807345938333762),(1156,138550546104488),(1157,111230030706449573086756912),(1158,133606032556210),(1159,16309330098),(1160,29319845686878681667256334),(1161,102816149790886),(1162,129755929600175),(1163,1139547611231699122),(1164,133606502359210),(1165,292760367212576782),(1166,3383631),(1167,4169401058206027431950),(1168,1139547611231748312),(1169,1121523865061089449),(1170,1085494517078286505),(1171,2941271),(1172,1504253408201793550),(1173,11437526291494759243798),(1174,15503745190),(1175,13208413754460270542886),(1176,2398328957551734079502),(1177,73450729886136926427529384),(1178,1008892084880662555),(1179,16309330130),(1180,842269899086766219),(1181,1085491217066959015),(1182,74962293209726508034556072),(1183,869295345141883022),(1184,16711983288),(1185,842274297670213779),(1186,132505715417264),(1187,3481969),(1188,129753781854347),(1189,74962367014717751138255046),(1190,1654957),(1191,1080987070167130256),(1192,7084382987553988771984),(1193,2028448957264014187361744988487686),(1194,1896143544348737592),(1195,13872496542762679066649),(1196,27649384496),(1197,292760367212609550),(1198,1116998270905163831),(1199,138550948733084),(1200,1121523315305275561),(1201,8892357580805304344770),(1202,13872496542762075086873),(1203,13208332681418425950255),(1204,8006792252681929171110),(1205,15167873163),(1206,15167774859),(1207,6511163561824520722253077811437582),(1208,139104396001450),(1209,102816149790862),(1210,36574175493948579860906031),(1211,139104597450972),(1212,7084261359569871495198),(1213,391848905400533017),(1214,67707483638682556216574095),(1215,139104060407989),(1216,11745468558),(1217,96218677321870),(1218,7416487435123968778406),(1219,8560226104488653357120),(1220,1080959577744744497),(1221,8855301948225745174700),(1222,13208413754460270772294),(1223,6715326495140123959319),(1224,1085494518957596873),(1225,3449191),(1226,9335169526511208620205),(1227,74962293209726508034818248),(1228,864793395117564060),(1229,9187505493132019597506),(1230,1116998273120706712),(1231,7626800096939443895885715120914528),(1232,13872496542762007986201),(1233,31435871654542306642878486),(1234,75264635363109006095352008),(1235,828762948696940713),(1236,69519986937908557633470598),(1237,8486326530506415587462),(1238,8892357587952331268290),(1239,3247018815222519644185),(1240,1094477526070509718),(1241,1094477526070542490),(1242,139104060383445),(1243,1017924578943811722),(1244,8486186851289478258712),(1245,1103503417626951836),(1246,7822338328240803946633),(1247,977398780709626007),(1248,436899747295928368),(1249,3514711),(1250,1585333595798102089),(1251,132505111232685),(1252,1585320401323089945),(1253,1121530462063894697),(1254,136905573990569),(1255,1121528812326625449),(1256,3431490762308021600278),(1257,1139547611097399465),(1258,157786428899416),(1259,3579082729845963333654),(1260,1288077324264357913),(1261,1094498968359362743),(1262,544999332492353561),(1263,134156727935186),(1264,170976138674190),(1265,1121522216330772632),(1266,1139547611231781084),(1267,1693488165703065688),(1268,9335174029561080512725),(1269,1121528813870252208),(1270,76473450466229296280797378),(1271,842273192386732086),(1272,1099011914909311159),(1273,1288072926217846801),(1274,1121523315976634537),(1275,8965991420966903046278),(1276,3579064711052628934726),(1277,9298276039463033012434),(1278,1589819052812132374),(1279,292764764185247766),(1280,11806425149669825175577),(1281,4464503924087350042638),(1282,3247018808627060531226),(1283,101167352135815),(1284,235859270705244),(1285,1035925232752582790),(1286,1121530462130938039),(1287,29058670648),(1288,842269348726972551),(1289,824256049930616982),(1290,23689961528),(1291,4169401058206027432006),(1292,436899747295928376),(1293,1950088878576943126),(1294,1585329197751697487),(1295,193528609906780),(1296,13577312604388260962352),(1297,1040455771153162409),(1298,129755929501835),(1299,623996742240588306150480822446),(1300,8486331036855090659496),(1301,1116992773347090489),(1302,1585329197751697425),(1303,1008925627905581208),(1304,1288077325875011610),(1305,75264229494205337832972438),(1306,35364769950886800243834932),(1307,1121529913046130869),(1308,70126220951341723301773506),(1309,1040455772629491847),(1310,9298253519815964197066),(1311,6715299456500600873014),(1312,1044962122311344343),(1313,12618009843415447429145),(1314,7158129430352400441490),(1315,23018872888),(1316,21476352065),(1317,4169432579004432842800),(1318,129757540491469),(1319,235851754438736),(1320,176478126538832),(1321,132505111208081),(1322,102816284008602),(1323,1288059732078313497),(1324,1121529911972421813),(1325,127008760471591),(1326,9335079443521531822237),(1327,1094507216106086601),(1328,968374537145409671),(1329,132506990485703),(1330,1008927826257715356),(1331,76171477315283916290687186),(1332,133606502359242),(1333,819754099772031030),(1334,1139544311555875029),(1335,1139544311555596466),(1336,1040432681274646678),(1337,1585329197751664719),(1338,157240564899854),(1339,127008761258150),(1340,238046348001302),(1341,1121529913046393045),(1342,1085497266528657577),(1343,9335137994166119268546),(1344,1085495067505270953),(1345,9187577559523157213353),(1346,1094477525197996179),(1347,9187577558973266985127),(1348,1121529912039489715),(1349,133606166577322),(1350,41875712506501938774722934555836301446),(1351,102816283836555),(1352,544988887400325145),(1353,1445681871819456526),(1354,436897546729029661),(1355,122105197422654854925770786),(1356,102816485294234),(1357,1049465169229701263),(1358,133605831155925),(1359,792729753027223687),(1360,8892272006913349509262),(1361,133606166700245),(1362,1085463729074946190),(1363,119311374639250),(1364,8486322025257252274310),(1365,124258639757450),(1366,1121529913046163637),(1367,1040428282691272873),(1368,132506990543021),(1369,157232243384334),(1370,1950150451093954574),(1371,1661885444017373222),(1372,571996609764109550677930729494),(1373,963876435344416913),(1374,8265082710607321956496),(1375,1135012671227568284),(1376,873796744135131270),(1377,8966135548799832473746),(1378,864793394580627612),(1379,4624869764775942602002249773301894),(1380,8523413684433464967302),(1381,67707557569739948162424879),(1382,69823804979450584575099014),(1383,837748703111815215),(1384,15369437304),(1385,138554573078698),(1386,127008760782983),(1387,1117025214175510701),(1388,1040455769877831815),(1389,8486511180284925698087),(1390,1099001468475031648),(1391,1121528813870399654),(1392,75263897389755017530163356),(1393,12322888959833724805134),(1394,13577312602188029493265),(1395,12617969311018801094687),(1396,31132238179530654429159446),(1397,132506319167658),(1398,4685796232026425186603036470329518),(1399,15168020650),(1400,911186135677808726171221499951),(1401,515045322516393907422360887311),(1402,7600923336362504347663),(1403,1089970077414260882),(1404,8412584591307564245127),(1405,1026922981702860968),(1406,8412526042313250930856),(1407,810742502202261534),(1408,864790096045736000),(1409,824256600088977543),(1410,76171477315281164759933111),(1411,7084391984856363483200),(1412,102816283992218),(1413,8523413693231168536710),(1414,133606166544550),(1415,8486466149785069477952),(1416,133606233923750),(1417,101716571013289),(1418,1860043827621675046),(1419,121510397894802),(1420,139104597278893),(1421,100949106403997718168330257),(1422,139103389049005),(1423,139103388950701),(1424,833262149740863630),(1425,8597191663976556691608),(1426,138548934877277),(1427,102266662387880),(1428,9150287705671201398812),(1429,72846340947976033335263408),(1430,36574175471427282584936465),(1431,123157785837661),(1432,139104396050608),(1433,9298276039463032750258),(1434,1017926778034184330),(1435,124258371461295),(1436,29319845718421472788291606),(1437,138553498763357),(1438,102816753770665),(1439,1040455770549117063),(1440,96768768532615),(1441,1139544311555612853),(1442,1139544311891157173),(1443,132506319184045),(1444,128106460790951),(1445,1085497268139139241),(1446,13577348635934797389872),(1447,111225640025577860217970735),(1448,8892141388778314014750),(1449,134705611301043),(1450,29058670640),(1451,436897547735801904),(1452,133606166700233),(1453,977399328988913830),(1454,1135020365459497041),(1455,1121529913381609641),(1456,1508732266602610702),(1457,7600761199081552486428),(1458,7896161342680993431751),(1459,68613661539609205741576364),(1460,616567892451844588970341572791),(1461,114912791191690),(1462,101167352160406),(1463,15369781454),(1464,1876174),(1465,599232499111751435999570624679),(1466,16175112368),(1467,1135033563759697991),(1468,614091105974070521880817033383),(1469,101167351849095),(1470,75264635363083714307678358),(1471,1094475325906346131),(1472,9150666051479267508390),(1473,1135043460975173737),(1474,1099011914909589718),(1475,1062973769357050028),(1476,8966180596340978229422),(1477,136904768422069),(1478,8265069165717538734161),(1479,1135039062660710570),(1480,9150611980242568675448),(1481,1116991675178483832),(1482,133056746537130),(1483,711654513434615946),(1484,6308998163283954548750),(1485,8412584595155787833512),(1486,968375087236792473),(1487,1085495068780265643),(1488,73450729886136926427553966),(1489,124806650757288),(1490,8412557571359201657000),(1491,564559297457987292910505246854),(1492,8412526040113757872262),(1493,136903694680245),(1494,13872496542763753201720),(1495,136905372786861),(1496,138553633120426),(1497,1135009922784092326),(1498,75264635291046463315312792),(1499,842270998262898835),(1500,896317493198766215),(1501,1094477526137757831),(1502,828762948696760467),(1503,1017916331868340363),(1504,124256693625002),(1505,1135039062660751530),(1506,5829819707764255350814),(1507,1040432681274720431),(1508,69823878640316744065187990),(1509,69823804974949733793865862),(1510,106115422732318),(1511,1040437629345456297),(1512,7600770183740147687454),(1513,1022418831984132266),(1514,1121521114201645228),(1515,19260776496),(1516,824254950418882710),(1517,1026919682631098536),(1518,623995229164649726271867469996),(1519,927840490828922958),(1520,792729753094529159),(1521,8892199934474763706503),(1522,626470506219332370287616721040),(1523,8486430115490425069607),(1524,9335137994163635978408),(1525,1139547611097211064),(1526,1139547611231748280),(1527,139104932995265),(1528,963870386016215063),(1529,68917036670121387039621213),(1530,102265050619931),(1531,963872585443115031),(1532,69518842685763405895426071),(1533,564555065922452710034360025104),(1534,1089996466230231208),(1535,31131869213123432016953358),(1536,569508638951742760314328186927),(1537,9150620988537844391975),(1538,1085495067438088337),(1539,12322780866295170981919),(1540,11437373169657520111647),(1541,797233352721899662),(1542,36574175471422335386771481),(1543,96218878656678),(1544,175929444278319),(1545,10589512085371596841007),(1546,226503757848601),(1547,1135039063398908045),(1548,1121523315305357481),(1549,8265069139324829949967),(1550,1288072927291629590),(1551,2398328957001978265617),(1552,837769598330101899),(1553,138555110088899),(1554,9187406391946964574286),(1555,1099011913835569335),(1556,136351187296376),(1557,227051231723542),(1558,792729753027199111),(1559,7896017208799139078230),(1560,74962256293718159898493070),(1561,626471715551038915079331922086),(1562,13208337187768711438383),(1563,157240296464410),(1564,9335079424828491759755),(1565,96768768458891),(1566,932341891634380939),(1567,8523413693231168536719),(1568,932345739992227975),(1569,1121530463808970936),(1570,1121530462734844057),(1571,8892294512816187367510),(1572,626472924476768444518866698393),(1573,132505044361386),(1574,1094498968627724434),(1575,1121528812259319953),(1576,96768768655375),(1577,1292595221972615247),(1578,963885233048445062),(1579,117570471175457090184601610),(1580,1139543212379472041),(1581,8523413689380864647334),(1582,1693488165703065656),(1583,227051231723534),(1584,292764214429433881),(1585,626472924403071551762119073945),(1586,436893148682518557),(1587,36574175471427284128694297),(1588,117658415185998),(1589,1085481321462112361),(1590,72846193342493847952310448),(1591,10551794345579810906126),(1592,1819651069019217958),(1593,626472924550663518751311913154),(1594,1139547611231740086),(1595,122406174417886809864421391),(1596,950361788171845811),(1597,139104395854000),(1598,7896026205551489368087),(1599,1292559484488859662),(1600,8966158068998334627974),(1601,7969822186296535220247),(1602,1085497264984948905),(1603,72846377841457033391915177),(1604,73146875104243433854066857),(1605,616566985941803192001534238888),(1606,842269349196734606),(1607,175929981149239),(1608,1441290432110051449),(1609,3579082729848245182481),(1610,68915671624575129729958038),(1611,1099011912292032595),(1612,138551015956659),(1613,238048629874705),(1614,58639506973898111863349386),(1615,132506319282349),(1616,10551929466763308425241),(1617,824254950418817166),(1618,824254950418858126),(1619,1139547609419391129),(1620,5132066189152146416907261819691153),(1621,41376765141121936121696932060249923671),(1622,9335174031210079502548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083882,get4 s2083882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2704657c23d1045 0x32c425487069963 0x250407c8c4f1892 0xbfc1778ca9021e) (w 0x17c18281810606 0x32c6264804b1956 0x275634d84a913a9 0x1c543bd83050dea)) (q (w 0x13246558cb11967 0xc1402f4cab80be 0x2fb418183ec9963 0x6b4403880b04e6) (w 0x17ec15b85df0552 0x1bfc49a869b11ea 0x1c7c3c280d51962 0x1324025826b1956))) (q (q (w 0x27345d143ed80be 0x4b2655c599122e 0x2e5265ac011001a 0x32d44e686530b9a) (w 0x1a2465384c905e2 0xcd444542f18606 0x13a4299888b8a8e 0x194c2e385a50b9a)) (q (w 0xbcc5ed82e3139a 0x329c1818cab05e2 0x32de22c82f18d12 0x1c9c65cc23d1381) (w 0x1ba40bd8cbb8952 0xfb418282f0997b 0x32bc18f42f180be 0x32be51888390c4a)))) (q (q (q (w 0x32bc3c689ef1971 0x44c65a8c4f1892 0xbfc18184c905e6 0x19043c64c499282) (w 0x2704330823d110a 0xdc4251805d09a2 0xfd42ad839d13ca 0x14a455386d5000a)) (q (w 0x245c5f685910672 0x250424484c50b32 0x8f43c643f5989e 0x12a408b89c1195e) (w 0x2f6c62783f50e0e 0xbfc181804b1892 0x12c6598cbd1282 0xfd608783030992))) (q (q (w 0x1d2434d8c4f1825 0x1c7c3db87850dfe 0xc0c17f82f107ea 0x13240c08cb70096) (w 0xbc602f83ed060a 0x2e521f6c2791015 0xbbc2e68ba512c2 0xb5c4a085c50606)) (q (w 0x173444543f584f2 0x2f2462784e9150e 0x120c1598303174a 0x25041fa81090912) (w 0x9e4264818105ae 0xfd61788cb100be 0x63417981f50351 0x171c0ed8c39025a))))) (q (q (q (q (w 0xabc5038109194e 0x250c65883f50562 0x132417882d71282 0xbfc3a442f180be) (w 0x9e43ff43f58606 0x258618288029117 0x152a609c4c51005 0x1b542ad839d05de)) (q (w 0x1f2c3fc87ff0c0e 0x17842b74c49898a 0x43c1818ca8989f 0x604609888b1892) (w 0x131417884c912c2 0x131417888029117 0x6b458a865692c3 0x116428b87fb09a2))) (q (q (w 0x181c5f68c7509c6 0x1e0c02587ff122e 0x1d1a609c4c50952 0x304c16d82e30606) (w 0x13143fa83050dfa 0x171c0ed8c389827 0x281c08488c3194e 0xb5c4a182b1055e)) (q (w 0x1fe444589611826 0x1032178c4c505e2 0xafc47a82a50932 0x2a2a206c0d508c2) (w 0x14541e8836713ee 0xaa40d58c0309ce 0x1c2434d85fb0bbe 0x35420688290fba)))) (q (q (q (w 0x98c07c488b84d6 0x1e341fd8c7b04ba 0x210c3c782731822 0x1bc425484d10cc2) (w 0x1314445878911f2 0x222e23089d48f13 0x25863e086f50ef6 0x31ac39347898f12)) (q (w 0xc8444885b7046a 0x198432c88431092 0x118415f84a909a2 0x1c54388872b0dd2) (w 0x12c65881810f12 0x1e2602f82f10992 0x2092609c2b705d5 0xe842a54c398aaa))) (q (q (w 0xe8427281909893 0x15242a583391746 0x221461b8bc8995f 0x13442a7866109d2) (w 0x12a408b81ff0742 0xb4c27287070c46 0x118413b8303174a 0x188e27b82791052)) (q (w 0xc0c31182ef195d 0xc14137827700be 0x1ca4178805f0f12 0x188e264878904f2) (w 0x117a3c4c3fb0e7d 0x117e382878d0952 0x31341e880051591 0x30de26284e714d2)))))) (q (q (q (q (q (w 0x28222fc45f0e4d 0x212451885b5050e 0x189431380671072 0x35411e88911262) (w 0x138c34e40a1857e 0x207c6018b930a02 0x30dc28b825d04c6 0x117c61c88b318f6)) (q (w 0x264c31283d91822 0x45c2fd88390676 0x20a406a869b0952 0x13243c8872b0e12) (w 0x15ac0504caf8096 0x1894206806b11e2 0x118411e88911262 0x117a035c0d5057e))) (q (q (w 0x1e32050c06b0aaa 0x198442185551822 0x28437884a909a2 0x1ac38240a188c2) (w 0x118415f89d50f12 0xfec3988c7a80d7 0x19844218c1108be 0x1ac37884a909a2)) (q (w 0x1ae23084c90142 0x16dc11a8c6b08bd 0x210c42483211122 0x12a426886610cb2) (w 0x1ac38886e9057e 0x12c2648caf08c2 0x1ac4b0871480d7 0xbc426483050302)))) (q (q (q (w 0x2d5a035c62300be 0x3252050c61507b2 0x3122206c2d30592 0xc0c64a445f83fe) (w 0xbca30ac2d30592 0x139c34582b10086 0x163c61382d30a82 0x205c17f85cd1722)) (q (w 0x1c2425488290606 0x13944a186328087 0x117c1818b9105a6 0x10e40b804305fe) (w 0x275a206c40d0561 0x8f405047318952 0x1cc431787050742 0x32ec37440a18aaa))) (q (q (w 0x38c06c85550142 0x13dc181840d0186 0x286230804b0992 0x103407180d90c5d) (w 0x27c4409462f8e06 0x1034381c4f309f2 0xc0c31787310186 0x65a317c46108be)) (q (w 0x2bfc3c4c0e301b2 0xbfc22f8303081a 0x28431787230e32 0x1032021c4c90086) (w 0x1cc406180a18606 0x1c543e086f508c2 0xc140c080430f72 0xbc4264862300d6))))) (q (q (q (q (w 0x2b2c63d404380be 0x22441908809046a 0x1bfc34d88390c4a 0x35460f86b702ce) (w 0x1ae3db87851206 0x2022311c26318f5 0x155418f862f847a 0x30c0a188390c4a)) (q (w 0x20140258303081a 0x10343c487488e33 0x1c6417f845f0606 0x1ac46a893507da) (w 0x20143e7871f0f6e 0x1324025805f0086 0x11ac1f5404385e2 0x1344269811f08d2))) (q (q (w 0x32c41c88c5028a 0x307c312862b01a2 0x602035c0610576 0x296c2b743eb860a) (w 0x139c3a589471142 0x22443fd86250c52 0x15543fe823d12ea 0xfa44a947198aa2)) (q (w 0x19c065846908d6 0x2acc0a184d109a6 0x18943158839118a 0x19e08b84a91122) (w 0x19c3fe85830eb1 0x1c6422f889f002e 0x9ac13980f90072 0x1d143fc87f70f92)))) (q (q (q (w 0x1bf4264871d0f96 0x234a00bc303098a 0x15543fe85cd12ea 0x30aa01cc4c50aa2) (w 0x2244033862501a2 0x12e40194067822e 0x265c2c18345068e 0x19c3fe83fb18f6)) (q (w 0x1ffc00b8039186e 0x18441f581670dfa 0x1fe43fb87c90f06 0x200c40087b50e8a) (w 0xbc402187f50e3a 0x5e26284c90096 0x132402183eb1005 0x14c1ee4039898a))) (q (q (w 0x17cc3128135063e 0x17e441c83d900e6 0x3640a1833b1186 0x12a4061810501c6) (w 0x1c740b386fd022e 0x9e405084c50992 0x200c00b80390ffe 0x10c3fc87f50f6a)) (q (w 0x30942e14017898a 0x15c457883e30a2e 0x8f418f8629128e 0x14bc131857c8073) (w 0x14e4098bfc8087 0x1ce5d18bdb0a91 0x10ec068c0170995 0xce42ad86d481c7))))))) (q (q (q (q (q (q (w 0x3e44e684830cf2 0x41627b859904e6 0x3e40098c631045 0xbfc2e680390502) (w 0x12c181855109ee 0x10ec18181050f7e 0xebc36a89cc8073 0x152c19c84f31746)) (q (w 0xbbc4f28599034e 0x1c1a178c2ff026b 0x18ec22c8831152a 0x13a45d183ad0ca6) (w 0xbbc2a585490746 0xc0c17882810016 0x1efc025803905fe 0xe601c830305e2))) (q (q (w 0x251c18f85710f79 0x1354330865b1086 0x170c29788d11062 0x2f6c4e682e308b2) (w 0x12c27b85510b9a 0x20c418f890a8503 0x14bc421894711a2 0x170c330865b0a2e)) (q (w 0x128c22c810f09a2 0x245c4f28cab1746 0x256a178c04b0b32 0x31ea1eec23b00ca) (w 0xf7435f446b87b2 0xbc43df804b0fde 0xbcc18181eb0502 0x17c00b803905fe)))) (q (q (q (w 0x38c0ad814b02aa 0x9cc08281348073 0xf72082c43b1016 0xc0c08282f303d6) (w 0xe43db87e50d6e 0x5c071814b02b6 0x10a01cc04b00be 0x12a41e0410598c6)) (q (w 0x12a4649413590ca 0x1b0415f86a88503 0xf0646d813485e3 0xc7c18e823b05e1) (w 0x12c09a86611086 0x1a740ed8bda8b07 0x139c28a854f0a1a 0x1efc3dd839706a6))) (q (q (w 0x247458d83c5078e 0x4d41f280650cae 0x160c3dc87b30d5a 0x2bb22c1c04b0606) (w 0x139c54583b114ee 0x7ac0d581ad100e 0x216411182251016 0xbac11d80650c4a)) (q (w 0x1f943c289030d6e 0x5540ad85830f6e 0x17c21d80170996 0x288201cc0390096) (w 0x6341574583847a 0x1c66003800d0ca7 0x8943d980650d59 0x198442185e5063e))))) (q (q (q (q (w 0x2f94468883109aa 0x76c2e384590912 0x12c18180f903aa 0x6ac13782d71282) (w 0xac415982791016 0xb5c071814d02b6 0x38e01c805f002e 0x155402588310781)) (q (w 0x13cc5e484e884df 0xc0c177826f0a92 0x23a2137c2b104f2 0xf061a6834f0972) (w 0xac413782790f7d 0xf0430a82b107da 0x132c0aa814d02b6 0xe402f843b002e))) (q (q (w 0x25d43f5403981c6 0x52c180818081c7 0x44405180be84df 0x2fa01dc3470076) (w 0x28721f6c0a30872 0x115a391c3e30cee 0x25c2bf85390a0e 0x68c01d81110132)) (q (w 0x2c406d8167033a 0x8640268549025a 0xfb40a581f5129a 0x22e42e281a302ce) (w 0x9bc0a584cb08fe 0x15cc413403b802e 0x20c411188590cf6 0x232a04cc04b11a2)))) (q (q (q (w 0x1ad459d83e50476 0x131c3fa87b50fc6 0x5c180826f8302 0x1c8a1f6c04b0072) (w 0xa4a283c827047a 0x314c55942938872 0x1c5457a86f50f7a 0xffc07b44398a0e)) (q (w 0x974290857f16a6 0x56c02587f30872 0x11fc2e288b90a2e 0x132c59d880f02ce) (w 0x1a1c10c815b02ce 0x5c01d83ed02ce 0x2324175403b8346 0x1f8c35a8b3b07ca))) (q (q (w 0x60426387f50f6a 0x12c01c80170602 0x1cb21f6c03b056e 0x514396450780de) (w 0x44c41f87459072 0x1c123c4c5070f86 0x231c4484865822e 0x7cc02848c3943a)) (q (w 0xc419b80b30322 0xf1c1cb835308ae 0xf6404a8091078a 0x9741c0857f038e) (w 0x512028c219033a 0x230c028872710ca 0x141c41f8839123a 0x200c3f987890d0e)))))) (q (q (q (q (q (w 0x1ef2048c1a30096 0x233432b8051143a 0x1bd455985fd1072 0x1a1c048871515ea) (w 0x200c59d87f30f12 0xc72028c1a30096 0x24d4048c06f050a 0x14438f87b70fca)) (q (w 0x4341f6816702b6 0xec15b810f020e 0xee0258039002e 0x4e40f38c8303a5) (w 0xa7409b82f301f2 0x14bc17e8bda80a3 0x1cb402881eb0132 0x1714344854d0d86))) (q (q (w 0x55445c851708fe 0xbca028c7c30096 0xb8c07c8bdb026e 0x11fc344805105b6) (w 0x55401d80170996 0xbac637822480a3 0x8ec42185e5110a 0x9bc028880e812b)) (q (w 0x1460258039002e 0x2c404cc36f08ad 0x41e096800501b6 0xa74086c0f90d0d) (w 0x14b4290841f020e 0x171428b84390a5e 0x41e23f86891172 0xb6c1718cb50219)))) (q (q (q (w 0x11fc34487f3020e 0x56c40784cb1676 0x5c01d805102ce 0xafc035403b8096) (w 0x1d5c41687930d86 0x14639687df1032 0x254035c6431251 0x1b0c39683e50f26)) (q (w 0x15343f987c300a2 0x146401880f098e 0x2acc41c86251921 0x1cb4037882d0e16) (w 0x1440b3815b0fe6 0x12c01c80170076 0x55463286fc8077 0x1ad41f2823b0996))) (q (q (w 0xe400b87b50fc6 0x131c1f540518096 0x14601d8051012b 0x41e03588851131) (w 0xe402880950fe9 0xc0c61240518076 0x43623f87ef0c0e 0x134c28b84bd17e5)) (q (w 0x18ac4a388c50ae6 0xf8c11e831f0c52 0x2f6c65a82f2821f 0x208c08787be8273) (w 0x4e417188b90a5e 0x4341818ca91956 0x132c23f83c1194e 0x18ba086c15b02ce))))) (q (q (q (q (w 0x20141fa831f020a 0x51441c86250f9e 0x1c7c037871f126a 0x59c08687b70fca) (w 0x12ac067410582b6 0x11ac26940cf895a 0x98c087c8c5021b 0xbfc18e8bdf0c56)) (q (w 0xafc03387ed0606 0x1d043f386fb0952 0x1e043d987f10f8a 0x56c0b387e50e36) (w 0xe5c2a8854a80cf 0x24744a388b10b06 0x256c312862903d6 0x7ce037823d063e))) (q (q (w 0xf7c137c3db10e5 0x13441448423046e 0x4cc18e831f09a6 0x20e42f986250cae) (w 0x45c55981cf0bf2 0x1d4c3848b930952 0xa1603787db102a 0x13441ed8469120d)) (q (w 0x47c24c8c5709a6 0x271437b87010dd6 0x23140a281471566 0xc74312862b1072) (w 0x8dc137411f857e 0x134c26882890846 0x4cc18e831f138a 0x20e42f986250cae)))) (q (q (q (w 0x2acc08b81cf0bf2 0x1df43788a6b0952 0xa1408f87870e66 0x2d44086411f80de) (w 0x230c3158727118a 0x1ba415f84a9063a 0x43608f87110e56 0x134c3de83d90c45)) (q (w 0x12a441c8657143a 0x1c5457a8b011566 0xc0c17f810d0dea 0x45c048410d8096) (w 0x1edc37f871f1206 0x56c0828067021a 0x12c01d805102ce 0x840e4403b802e))) (q (q (w 0x76c23f88830176 0xb5c45c80e70566 0x22e40ca81808043 0x1f8c2638b9d01ce) (w 0xb5c4a08039002e 0x55426540518076 0x171401085a880cf 0x131c5ce847f0302)) (q (w 0xec16b80391006 0x12a40d589108043 0x1bf40a680918566 0x19411d80670302) (w 0x1fd43da86b507ca 0x144010809505ae 0xec01c80170096 0x840ad80d08043)))))))) (q (q (q (q (q (q (q (w 0x142c20e845680a3 0x44401a81c91106 0x171415981db0526 0x11fc07388b904f2) (w 0x840b38051173a 0x8601d82d71286 0x18543308ab50565 0x19c0c0814d113a)) (q (w 0xf94032823b1006 0x1fd43fc803b0d6a 0x1f8c01088010f6a 0x8601c804b002e) (w 0x5c010815b0995 0xadc64c8b9c8043 0x6ac4d8882a8073 0x15340738039116a))) (q (q (w 0x6ac1134039898e 0xe411d86c280a3 0x1ac26940398096 0x1ae64d80678cc2) (w 0x60401d83050071 0x230400b8021098e 0xe601084c70302 0x1a1c312811318bd)) (q (w 0x2e7415b82c9063a 0x1cb4037882b04f2 0x28204ac4c70fe6 0x39c3f780a184f2) (w 0x2e4a05dc1670782 0x15fc17f825d04c6 0x3461ec88251872 0x208a050c0e70141)))) (q (q (q (w 0xacc0ed81d51662 0x7cc2068ba505a6 0x28407383c10606 0xf04050880b0782) (w 0xf0405041058096 0x4365d2840c8143 0x2ec08280a10e51 0x131c0258017012a)) (q (w 0xe40b3803b0042 0x1ef411a89c6812b 0x134c50e822507b2 0x183432b840d0356) (w 0x17f441c82791362 0x2bd455984a90f7e 0x1edc3d986f50e2a 0xe40b380950f72))) (q (q (w 0x12c01084c701ce 0x1aaa00bc0170076 0x2f5a010c04b00c2 0x1de435586410476) (w 0x1e7402580210073 0x132400b8713002e 0x138c28b8c348043 0x69c4c985c10f4a)) (q (w 0x17ec22c859918ea 0x1bcc34d89d50f52 0x1e7c025803b8ef2 0x59c389879d0f5a) (w 0x25600b84c90042 0xe609f854d0071 0x1e92050c13f0995 0x24743d48b1b18ea))))) (q (q (q (q (w 0x1bcc25484d30cae 0x1c4c35583e502aa 0x1eb43ce879f0f36 0x5c02580950142) (w 0x6b45b08ae28177 0x134c22d8638820b 0xae42ee80cf09a2 0x22f418e82370472)) (q (w 0xd5441c86250cae 0x1bcc03780d50c82 0x1c4c39b87970f42 0x59c02587790f36) (w 0x25405d879f02b6 0x1e7204ac0170f3a 0x25bc15d40398072 0x1cac351871f08c2))) (q (q (w 0xaec35540bb8a9a 0x4d433088430f56 0x2ee05d81550f3e 0x55411d8a950de1) (w 0x1e1438886a911f2 0x12c01080390176 0x8604a80170f3a 0xe63d5888b0de5)) (q (w 0x2ee3ce87790f3e 0x12a423082bf1431 0x1ba4395871f0e22 0x59c0ad879d0176) (w 0x1e5400b80950042 0xc3c5d14021802e 0xac433c81db04e2 0x2fb408484830566)))) (q (q (q (w 0x1eb43d485990c0e 0x256264818105ae 0x28600b80210142 0x5540a680910de5) (w 0x24405087128123 0x2543cd83e500ca 0xb5c02586ab0476 0x2a1a04ac0170042)) (q (w 0xc4410586d51896 0xac419c8a3304e2 0x42424186790566 0x1ea4303859917da) (w 0x132c16b89410f5a 0x5c04a816702b6 0x25600b879f0042 0x2e24050c3cb0afd))) (q (q (w 0x99a05dc55514d2 0x31ec459830f03c2 0x226c26a87a707b2 0x1aac0c08c9b0cc2) (w 0x4263d6813f0096 0x1e9428b82b70cbd 0x2ec2aa88b30e7e 0x30440c587a707f6)) (q (w 0x20dc0a28c770cca 0x198432b8843110a 0x13443d480c3019a 0x1bcc59781170e62) (w 0x11843d6810902ce 0x12c3d587370f2e 0x25401080170f3a 0x3360dc87208177)))))) (q (q (q (q (q (w 0x2ee00b80bb0f3d 0x16c2084cc7b0fd9 0x132a08fc4f109da 0x1c4a05dc13f0176) (w 0x62e05d80170992 0x56c37d82810d65 0x1fc438d846102aa 0x2444218c12832b)) (q (w 0x8ec1f280650cc2 0x5540ad86ab026a 0x12c0c581950e26 0x25401080170f3a) (w 0x8600b879f0176 0x139c54583d10a29 0x5c01087948123 0x31ec1c68abc8043))) (q (q (w 0x1aa04ac5550a96 0x15343cd86ab07ca 0x5c02584c7098a 0x1ae00b879f0042) (w 0xc7c11a8c7b0f59 0x134c50e83d90f4e 0x2acc41c86250cae 0x1e6c379806f165e)) (q (w 0x8426280170096 0x5c3cf806b02ce 0x8426380170e26 0x11ba00bc0170f2a) (w 0x1432010c6f10952 0x2742035c3390666 0x2ee4fe84d10932 0x9e45dd81931899)))) (q (q (q (w 0xc002812c826b 0x4e607c81388317 0x7a4294852f1039 0x2fea0cac1ab035a) (w 0x3e20f9c0070022 0x14bc2e34237852a 0x181c0ed87208473 0x3e438c425d8b8e)) (q (w 0x9be0c8865284cf 0xe8c22b800306dd 0xa1613c840c8503 0xa2616482711739) (w 0x2f2a149c2d314e1 0x75c28742b989ce 0xb8c11c42bb83ca 0xb6c2ce85c48473))) (q (q (w 0xe06011872486ab 0x19a1efcba31555 0x231c50e40679086 0x341ef43eb863e) (w 0xfb626483df97b6 0xfd63c082bf0fe1 0x2aaa206c5290b85 0xc34593441d92da)) (q (w 0x25043ba441f861e 0x10e60ec85688847 0x116e2a4820b170d 0x11a62c68c790b1d) (w 0x26da235c4b30621 0x11be19c800f066a 0xaa2241c8c10de9 0x27dc1d844ab84d6))))) (q (q (q (q (w 0x12ce1a2894a895b 0x1bd225ec5870b85 0x9ec0c844f18952 0x15a61048bda8a0f) (w 0x1bc55945a983c2 0x3e40088c4c8bbb 0x1e9458d86aa8be7 0x1e9c5d687aa8bf3)) (q (w 0xc1c5d146158f4a 0x186c55946238612 0x2f14393462f8952 0x194e07c8c4c8c73) (w 0x197e148829d0b1d 0x99a332c0df0565 0x1c4a133c1a90022 0x1e9a375c79b00de))) (q (q (w 0x13dc22d4701959e 0x1bcc31787128e33 0x31ec1ec854d0e83 0x5743d6804b064e) (w 0x1d4e00b816902e6 0x1734008846915ed 0xc24311845b09ee 0x17a400d4775860e)) (q (w 0x2acc379401b819e 0x15340b487408f13 0x1d4c468804b02ba 0x1d063cf801702e6) (w 0x5143a9c49f0789 0x198432b8885123a 0x2cec3f98b5d09a6 0x5740b48bcd02e6)))) (q (q (q (w 0x5740b9854d05f6 0x4e23e7c2fb101e 0x1d023f3cba316de 0x1d0600b804b0f9e) (w 0x2e8c5558b6f17b5 0x2e8c38c80f88f9f 0x1eb43ba80168e33 0x205600b82fb0eeb)) (q (w 0x131402fc05f1005 0x1dd63ba88150e82 0x20561f880610c5d 0x5a4025803b0e25) (w 0x13143ce80170992 0x3ec088403b8e82 0x25dc001800b027a 0x13a42a5859f0402))) (q (q (w 0x116c0f383cb12c6 0x122c62c8b3118f6 0x1324262846f0aaa 0x8209ec1a1033a) (w 0xec389879d0072 0x5c0b98169098a 0x1ca2010c7410992 0xbec01040398992)) (q (w 0xbec09e4021802e 0xee5f782dd04c2 0x7ac40380911015 0x22dc11181ab035a) (w 0x28c42fe860d01aa 0x13143fa84c90e3e 0x18401d8809105e 0x1e1438f86b7126a))))))) (q (q (q (q (q (q (w 0x1d0426481690042 0x5c3ba81730096 0x5a402f83148043 0x1d04262819d033e) (w 0x8601080170eea 0x132401dc2fb0e25 0xc2418382668123 0xb3c0b483c1027b)) (q (w 0x18ba010c0170042 0x1bcc63d806107b2 0xbec0b480910d56 0x5cc3a082610096) (w 0x1e9a010c0170042 0xbec35586f3102a 0x5c0b481730122 0x8602587410042))) (q (q (w 0x8400b82fb0f3d 0x131402f87ac802f 0x27d200bc741002e 0x118c05d40219482) (w 0xb54206405f818e 0x1b4402f87b48123 0x133410e80170e2a 0x2e8c32940bb898a)) (q (w 0x14641c0440d8022 0x14a45f687208703 0x1cc4384446f8372 0x194e538813c8917) (w 0x1e743a0c05f0d9d 0x5c3a0477585f6 0x5c26287748e83 0x1c4a3bac4cd043a)))) (q (q (q (w 0x2ec3ba8815979a 0x1dd61ac881c8177 0x1fc2417c4cd0995 0xf7a41fc6d708da) (w 0xf0416382cd0612 0xbec3cd43df899a 0x220e1308c7a90e7 0x13541ec83e31126)) (q (w 0x1e2441c865709a2 0x4f417d887300de 0x21ce26683c107be 0xf641f188831081) (w 0x2ca441f806f0c5e 0x5c1ef813d10e6 0xf7e26683c1043a 0xacc0ed8bed0f51))) (q (q (w 0xc1c09e825d089a 0xf041ef82d105f6 0x4f640a84cd105e 0x1a7a1efc46d0f55) (w 0x20fc1f286c108da 0x4f2417c4d109a6 0xf8c4c3413d8616 0xb2c1d5487387b2)) (q (w 0x4f4460817e8757 0x133410e80170176 0xf0418483ec8177 0x4f618384cd02b2) (w 0x194c2fcc5f90f39 0x6840a6891d05f6 0x195c263813d059a 0x13243cd465382c2))))) (q (q (q (q (w 0x13542548b629107 0x5644418653105e 0x5c264816105f6 0x17e2329c4cd043a) (w 0x135432b879b123a 0x194c5f5846f11a2 0xb340b082fb033e 0x11be26384c9027a)) (q (w 0x11bc22c825d0a45 0x4f40cf82cd05f6 0x133410e8017098e 0x7ce35c81f2827b) (w 0x1e52237c3030f29 0x4f42378b0105fe 0x23cc613446f8176 0x23c43df87951362))) (q (q (w 0x135443086570b2a 0x7943e088730f6a 0xadc16a81dd03ae 0x1b4423184c90f66) (w 0x1ed4266821d002e 0x11bc05d84c7027a 0x4d4583809288df 0x21c426387951776)) (q (w 0x2ec09e846f0f7e 0x1b9c236882c8177 0xf7e1ef86ce827b 0x200a237cb5d09a9) (w 0x11ba2fcc6e708c6 0xbdc484446f827a 0x20be3d682f50ca7 0x194e16386530f59)))) (q (q (q (w 0x116421781db1765 0x67c18a82cd09a2 0x20bc45f8b25033a 0xcdc4ed885c90e7) (w 0x67c316852f0672 0x1fca42ec2cd0342 0x22142eec70b0bba 0xc545e688730cc2)) (q (w 0x20bc0ce819f117e 0x200c3aa870a90e7 0x134433088850dce 0x21cc2628b3b0bf2) (w 0xc545e6821d002e 0x20bc0ce819f117e 0x4f42684873899a 0x222e41c86571107))) (q (q (w 0x67c18a85dd1799 0x2cec417888b033a 0x87400b8873117e 0xf8c42045dd899a) (w 0x133426884d3107e 0x3d400187589117 0x79c15982af0156 0x9840be826503b6)) (q (w 0x16c2132c2cd033a 0x122c61385951706 0xac407a80c30d16 0xdd413c8bbb0372) (w 0x212413288271056 0x2cec29184d10cb2 0x2f3443985dd098a 0x87400b88bf062a)))))) (q (q (q (q (q (w 0xb340ce819f099a 0x122e0ac8265905e 0x313417a84f30019 0x21c413c813505ee) (w 0x99441587ad098e 0xbdc5e445dd8ca6 0x9e41cd4653829a 0x53432982b30562)) (q (w 0xb340d0819f10ba 0x4d40958a8c829b 0x20ac43882791776 0x6741668315029a) (w 0x131c24585dd033e 0x2ee05d87c304ca 0x245a0a6cad101f1 0x14cc246426581f2))) (q (q (w 0xe6e5f68607153a 0x13a2245c0251361 0x2f72299c19f019a 0x64a2eec2c701f2) (w 0x332075c0eb01e2 0x1c5d340cd833e 0x1632329c00d0352 0x1a2e2cc86070892)) (q (w 0x2a1a3acc3e30f35 0x1484217482f8b32 0x21ce59d84d290bb 0x1c6651482710e31) (w 0x22665148b730e41 0x143a340c23f0d01 0x22760dc889b83c2 0x293a457c8af0445)))) (q (q (q (w 0xc6405d48b187b2 0x1b8423187fc9173 0x86e10d8c16918f 0x263a418c21d1061) (w 0x13143f948c9853e 0x107e182841e91a7 0x322a010c5290041 0x2dd449e48d58a5e)) (q (w 0x23e627c8c3291e7 0x22aa12ec2d504b9 0x2dd424248ab96ea 0x9760cf825c890b) (w 0x18b2483cb7518d9 0xd1c205462d8342 0x3b4074818e8817 0x242e1078bda81d3))) (q (q (w 0x2172488cbd10e49 0xcdc2c6485d8902 0xbdc17a8b929253 0x250e1f38ae2927b) (w 0x244a4a9c56b0f91 0x6fc5c049618362 0x1e74230879e92df 0x203c230880292eb)) (q (w 0x16cc07f85b0930f 0x19f42f68849011a 0x14641f38ae50d0a 0x17b60f8822e81ff) (w 0x3324c7c19f1911 0x269c51449c7859a 0x274645c879e934f 0x1b1c35180ff0e35))))) (q (q (q (q (w 0x18e4393872b0e4a 0x118440440ff8a9a 0x2bf231cc8250ffa 0x25d43d549d7859a) (w 0x27f618480f893ef 0x30ea50cc1b1008d 0x63c5c74a2180e2 0x9e44d489b09467)) (q (w 0x22064d488809483 0x32d40d88b2106e9 0xbcc17f8303008a 0x256a4d4c27903f2) (w 0xc7a4adc2f303d6 0x210c448460b8c16 0x296e2f08890949f 0x1642535c15b0d55))) (q (q (w 0x9dc4404a71882a 0x286612a8a189103 0x2a3612a81b10459 0x192a32ec5590cb9) (w 0x1e40c0464b8166 0xe141c48110952b 0x2ad658787b28713 0x2af629889bd0729)) (q (w 0x2b2e05780b10b25 0x1b1a1e6c3cd0745 0x12ba567c727181a 0x29c2571c3450ab6) (w 0x10642c94a718b3e 0x13dc2bd4ae584f6 0x8d41164aed89ea 0x23264648c7c95e3)))) (q (q (q (w 0x2bde1d783b90a8d 0x1e3440e81ad1141 0x64c0cc8a32960f 0xe540ef803e9467) (w 0x84c02d403f8b02 0x1dc658387708427 0x24aa583c1f91551 0x4c561492b84d6)) (q (w 0x3da58dc339066e 0x25743bd4b218aaa 0x2d4603787f29653 0x2bd43dd8bff0ef5) (w 0x5b43554b538e2a 0x2d761608ab896af 0x63a5b0c59d01a5 0x27ca5b1c07504f6))) (q (q (w 0x265a30dc3e50c36 0x2621dac3b50772 0x248a04cc0050156 0x1a244d24b6f8a5e) (w 0x2dce4628a1c934b 0x303a433c0c510cd 0x6fc4b78ba30416 0x5c14480e717b2)) (q (w 0x239c0a14b91897e 0x24dc227850c974f 0xe3227ac4f309ea 0x15541c6493784b2) (w 0xee453684b89767 0x29925e2c85109ce 0xf8c3934a65868a 0x2b144794bc98e36))))))))) (q (q (q (q (q (q (q (q (w 0x2b162aa865d04b2 0xa0249bc555126d 0x1cc4a683af03a2 0x2f144d28555052e) (w 0x2734344860714ca 0x28720e8c4bf0b32 0x31444a4281942a 0x2f464c687249797)) (q (w 0x29c4183809904fd 0xac25eec4b90856 0xb3c1448bd913fa 0x11dc46c428981ce) (w 0x29945e283b4859f 0x27f653f84b508ef 0xd041a184bf096d 0x2f96515831c896f))) (q (q (w 0x12ea52bc11714ad 0x2acc38d44bb897e 0x6b448d4beb8df6 0x1e340ca8bca97e7) (w 0x26c20cac6e10e4e 0x28ac45a4bfb81e2 0x2ff60928192916b 0x2ffe1b481c10a29)) (q (w 0x1e0436b86351401 0x18d63f287b30fda 0x32500c12717f9 0x31460e4bfd8602) (w 0x303e3c687270dc2 0x2452609c65714e5 0x1f4260bc3b9075e 0x153411147d1857e)))) (q (q (q (w 0x10ac21a8c26984b 0x12ee09d84ba886b 0x30ae40e81ad0f19 0x283a471c0c511c5) (w 0x13443678661057a 0x1e7c251845908fe 0xa0614087a69867 0x1e6c3d184a308ee)) (q (w 0x9fa61ac4bb0f3e 0x29c421880990522 0x2f1461a84b90856 0xafc25f84bb14ca) (w 0x30d63d587790f2a 0xf7c3558937002d 0x231426984d107ca 0x2ecc11a83210c56))) (q (q (w 0x297414089378f3e 0x128c3ca82bf186a 0x1de43cd87a30976 0xa0625f879f0f56) (w 0x2f725d9c6eb0c5d 0x29943d1847713fa 0x12fc14084bb178a 0x20dc2ed8c7097bb)) (q (w 0x1a4036821f0196 0x18bc19d87230cae 0x1e9c1f18519143a 0x131c389811717ba) (w 0x128c3798bc50f4a 0x1e5c3cd87370976 0x12fc3cf87ab0ef2 0x18dc24f861a8197))))) (q (q (q (q (w 0x131c3898b570677 0x1e6c25182810196 0x18aa065c4bf0f3e 0xc4418e8211021e) (w 0x181c4d282b7052e 0x1e7c2518a651866 0x181a087c7950b32 0x19d44e58ba3052e)) (q (w 0x43c25a8a5d061e 0x69c2cc87790f46 0x2e4099410f98ea 0x19cc2ea85d90236) (w 0x81c27781af0ce2 0x145c391867f0a02 0x2dc0e782df17da 0x195c31185f5106e))) (q (q (w 0x133c36783a50cc2 0x269422c847f0cea 0x1e8c2518a650de6 0x16643cb87a10e6e) (w 0x1e9c1f187a509c6 0x43c185879f17de 0x12fc06581a718ea 0x2de25d879b0ef2)) (q (w 0x189a05cc8e71839 0x31439840cb8bde 0x46e36b883f021f 0x2f12099c047113d) (w 0x1f420d7c4bb097e 0x2e2103c6270a32 0x6b43e84281818a 0x201c41e862708ff)))) (q (q (q (w 0x133e15f88c31122 0x102c1d182591441 0x13be2aa8997122a 0x17411a884717d5) (w 0x17560fd8887045a 0x17540d5866b1141 0x9ac27787ed0a32 0x12e43528a7109c6)) (q (w 0x1c6c08d8017182e 0x1bec1fa87810fd6 0x131c53287e50fe2 0x5c0bf411b8782) (w 0x299423b84b909de 0x11de25d83c1098e 0x30c443865508ad 0x1d2c45082a50356))) (q (q (w 0x13be15f831d0c4a 0x323411782530fcd 0x18bc30d805d0d82 0x1cac40683e3022e) (w 0x9cc2778709104a 0x10ac538843104d6 0x128c0fd8c170972 0x13be2638a650976)) (q (w 0x1c9c420810f0dc1 0x2032087c7051012 0x257408784cf1186 0x128c277804b002e) (w 0x8d43ad410f898e 0x18bc391805d00de 0x1e3438883e30a32 0x1e4437887850f16)))))) (q (q (q (q (q (w 0x131c08d8477021e 0x6bc05b84bb0946 0x25cc3af410f897e 0x18bc11a805d00de) (w 0x1ef428c83e30e46 0x128c26384770e2a 0x1f043dd86f50f66 0x6bc05b810f0f6e)) (q (w 0x12ec05b8305097e 0x1e3423c86a8821f 0x2bdc25c411b8e22 0xbec08741af94da) (w 0x152087c4bb016e 0x2e8c132405583ba 0x11de22288ba84cb 0x152c09c82ef139a))) (q (q (w 0x174417f8303075e 0x131c25f85990972 0x27341818138899f 0x133c215843114b2) (w 0x2dc0d384f3098e 0xc1425d810f0b32 0x12a05bc4bb016e 0x265c56283d91766)) (q (w 0x1bcc38987a30aaa 0x1c8c10f8b14821f 0x287428c862f0cae 0x1aac08787a707c6) (w 0x45c27187a50c36 0x1bcc0d78a65178a 0x1eac3cd84bb0946 0x12fc3cf84c70e26)))) (q (q (q (w 0xf7c28b867e821f 0x2e4442b85510f4e 0x2dc1b0885114be 0x87e25f879f0f36) (w 0x39c5ce858b08ad 0x3dc15b82c50d9e 0x155449b89fd14c6 0x1e8c05b84bb0946)) (q (w 0x133e25f87ab0f36 0xad4118827b1939 0x3ac27185010356 0x12c2a888a301ee) (w 0x251c11a823d06b6 0x196c39186ab106e 0x287428c833b0cae 0x87c3d284cf0f4e))) (q (q (w 0x1c4c08784b514ba 0x1e5425f84c70f3e 0x128c3d1879b0f56 0x3042087c0b70976) (w 0x6dc520421f9076 0x7fc09c80eb1362 0xebc60b854b05fe 0x6bc5e284b90772)) (q (w 0x2dc18184350782 0x10d626384bf0976 0x43e25d810f060a 0x26545bc8b670c9d) (w 0x193a267c55504ae 0x140415b82350356 0xf8c28c885f0ae6 0x138c3d284cf0f4e))))) (q (q (q (q (w 0x20dc3cd81af178a 0x134432d89470cae 0x12c14486cf07be 0x1e8c18c87ab0176) (w 0x43c25d84bf0f3e 0x12ec18584a3016e 0x123c22b410f821e 0x43c09d84348513)) (q (w 0x272c4538b26821f 0x12d41878a5d0cea 0x74221ac7a30b32 0x31ec45186ef01d6) (w 0x6bc08780b704b2 0x74625d8555097e 0xf645298bd50e31 0x74402586eb0c5e))) (q (q (w 0x1bcc3d185550086 0x12fc5e2879f035e 0x12ec05b810f086a 0xc420d7c4c70e26) (w 0x1c34222894d0a36 0x186c35581af134a 0x29945e28713022e 0x1bcc25f84c70f3e)) (q (w 0x128c3d1879b086a 0x12ec0878599016e 0x181c22482b0835f 0x9e4613830317aa) (w 0x3aa08cc5990232 0x2df4128868b1146 0xc1c184804b164e 0x19d43cf83b91172)))) (q (q (q (w 0xb445f78a0d059e 0x166408c87a3035e 0x2de25d80b7021e 0x12dc2c685cb10d1) (w 0x2de05b8339066e 0x2e94087c2970561 0x2c4c1594119992a 0x266a0d7c1190362)) (q (w 0x18642e941d18ec6 0xee6297876c859f 0x19ba21ac3391251 0x232438844499436) (w 0x30043bc44b597e2 0xce427989ac896f 0x133e0178bb88977 0x110a277c59b1399))) (q (q (w 0x1d7432645cb91da 0x176601381ca8bab 0xff61fe857501ed 0x15d61168a9b045d) (w 0x51a2edcbf50285 0x6ac45b45ef80c6 0x186614c82e48beb 0x169417281dd1655)) (q (w 0x12a30dc29917de 0x18de11a823f0c8a 0x134a322c83b1565 0x2621edc3db094e) (w 0x31fc0a34099898a 0x2c07a465580c2 0x32c080466b8006 0x18ec27440cb9122))))))) (q (q (q (q (q (q (w 0x19ce2b08ab08ce3 0x27aa2d2c5a501a5 0x2a3a345c63b042a 0xf8c52846a58256) (w 0x1c3616286468e0b 0x8f40378bd70289 0xa341f48a348e33 0x1354268851f084a)) (q (w 0x212446285b70b6a 0x224406586270c56 0x18140f640cb858a 0xeb41e641ed8b2e) (w 0x14c62c84e8879b 0xfec17f830301ee 0x208c2aa8c7b07fe 0x8d411d823d0d7e))) (q (q (w 0x1c1a1f4c7a91056 0x134c25483ff860a 0x147e23684d0884b 0x1b8a2cbc2ff00a5) (w 0x131400b87ff00be 0x54c39446059016 0x1efc02e80c3117a 0x6c411a8251110e)) (q (w 0x204c0d7859712c2 0x1ea4415830303f6 0xc7c322870682a7 0x1fbc394806f060a) (w 0x130426187a907d2 0x221a0a9c1530ee6 0x1d40c14597837a 0x19160388c8c80eb)))) (q (q (q (w 0x3213bc277176d 0x1b8e0fc89811306 0xac23adc595192d 0x2ec3db475d85aa) (w 0x1d7e16482b08177 0x2d4a3b1c5cb0291 0x103c56e476d818a 0x21062978a829077)) (q (w 0x171a423c6d50471 0x14bc49185c10c36 0x135c26d81d08c37 0x321c4f641d18c36) (w 0x120e08b84828c37 0x169c428c2970b89 0x74424382389143 0x15fc0f08b9283a3))) (q (q (w 0x1d1a11cc6730af6 0x2b1a45bc79d05fe 0x2a92464c00d000e 0x10fa473c8c903e2) (w 0x17560d680c90baa 0x1dea476c52100d5 0x2ca2494c6d10192 0xf641e249379456)) (q (w 0x274c5d78bde92bb 0x4c24d2c0d30b4e 0x34003855f0cce 0x1a2c31d8ba30022) (w 0x13e42d389a512c6 0x1694290806b13a6 0x2bb45f440d381a6 0x25c2098c8b30a5e))))) (q (q (q (q (w 0x19cc09845a589d2 0x13e463941319142 0x1b6c49a8c608b4f 0x232a31dc7b70f0a) (w 0x20145ba84a3046a 0x1722333c7b911d2 0x2fa2339c52f1696 0xf641fc86671142)) (q (w 0x173e2e885cf0ce6 0x199e421831d0f29 0x181c15b84d30cc2 0xf642e783030f3e) (w 0x173c10585a507f2 0x21a42d389768b4b 0x169a2d2c5a50aaa 0x128c16785cd10d2))) (q (q (w 0x4c606981310b4a 0xb3e2a383ad01ed 0x2f7c1d6c3030f35 0xeae0988b6f0756) (w 0x2e8a2d2c1a70fdd 0x181c1d6c297075a 0xeac2d284e913a6 0x1e6a069c0d30262)) (q (w 0x16642c781a704f2 0xeb21d5c7ef0263 0x13a4303892103ca 0x139c09843ab8756) (w 0x193a098c3ab0fde 0xeb616a83ab8362 0x14322d2c2c50dad 0xc7a2d3ca390706)))) (q (q (q (w 0x22145f545cf848e 0xc1427185010cde 0x8bc55581ab00ba 0x1d940fd8a21045a) (w 0x1fcc0bc87b3047a 0x1fc426185190f36 0x2aba339c2350982 0x8f42f9876503f6)) (q (w 0x139c3d9869d163a 0x1e6c3f987ef02f2 0x8d426087e9097e 0x17ce26086730fd6) (w 0x1bec31288390ea9 0x5d40b783210dae 0x5e40ba87b30b4a 0xbec18f87b28b4b))) (q (q (w 0x1fb42f985a48ce7 0x1fc4261871b0fc6 0x1e022d2c4c1097e 0x31c06a86d7050a) (w 0x1eca142c7e90186 0x216c4d043f587ea 0x1e0416080c70b2a 0x10fa2f9c7f10dae)) (q (w 0xa123b2c467018e 0x1e6c3f987ef0606 0x20e43128672850b 0x12fc3f182850286) (w 0x1c6c0b586fb022e 0x5dc3d982470986 0x1acc3cd87f30982 0x1fb42d286d70982)))))) (q (q (q (q (q (w 0x218c3f542858982 0x309c4ed859509ce 0x164413588f48b4b 0x16943c085f30582) (w 0x17ec20788490fde 0x3f408b8755135e 0x16963cd87f108ce 0x1bec26083050fe5)) (q (w 0x1fb4142879b0b4a 0x12fc261871b0fc6 0x6d400642858982 0x1245df89810cbe) (w 0x13042738a8b1556 0x22b428745a583f6 0x266a2f9cb81187e 0x1664490867395c6))) (q (q (w 0x13043f487c70fe6 0x1d5626087ef050a 0x181a402c4c10fdd 0x1f1c3f985990ce6) (w 0x1fbc14284c10fd2 0x19cc2e247c78982 0x16fc09887f28ce7 0x13043aa87c7050a)) (q (w 0x9e45de81348eab 0x1fa614885908f8f 0x7c4577485b853a 0x6c4023808490c7) (w 0x1bc0a448cb927e 0x1b1406385ee934b 0x1a860bc81770d42 0x171a4e9c5511229)))) (q (q (q (w 0x15fa4dfc2b3137e 0x134c3fa49eb87f6 0x27f6292858093db 0x1bf250dc2971715) (w 0x12a451cc803060a 0x210422c860094a3 0xc0c2cc88b71242 0x294e014836c8c03)) (q (w 0xe1426080170919 0x1f2c4fa850d0d06 0x18642e343858a52 0x139c55645c18b82) (w 0x218c5c746198f3a 0x139c63a868383f6 0x29a431c5670f3a 0x166c1c287470432))) (q (q (w 0x186443184e70a3a 0xe160bb8016814f 0x8f4448806f1525 0x224417d87b48c33) (w 0x135440186611086 0x1fd400b852307c6 0x1d9c26484c30fc6 0xe161c286d890c7)) (q (w 0x32a52fc2fb1005 0x5c29186d9096a 0x20043e487f70fea 0x2acc51c40cb8ece) (w 0x20e4065828500de 0x297c3da88910c4a 0x29c2b388630e3a 0xe12065c7670f3a))))) (q (q (q (q (w 0x1e0c06586110582 0x2aba053c0a71002 0x1d1c065c1b51136 0x29c0fd89190432) (w 0x29e3ce84e70cbe 0x251c0d58af11699 0xc7431386290fa2 0x20043da86110a32)) (q (w 0x2e3c2a881a705f6 0x1e743c181fb0a92 0xe1605387fb0ace 0xf9c1f882850fe9) (w 0x200430885191496 0x1ed412387b50ace 0xe160ce8384850b 0x176611785d90459))) (q (q (w 0xe143a381ef1782 0xe16053879d0cbe 0x1f463ce82ff1005 0xc5a431c2110e8d) (w 0x170c2c38a55026e 0x9440f0828517da 0x1ad4431819d1626 0x7ec3fd87d1185e)) (q (w 0xa163ce80a7070a 0x2004103c2070639 0xbec41787b50c22 0x1fec2b387831006) (w 0x176411681d70356 0x29c3ce81fb050a 0xe1601381cc850b 0x1ed23e8c23d11c5)))) (q (q (q (w 0x5c36c87d114be 0x1e7438e806f0eaa 0x1f463b385670f06 0x218e15e8a511185) (w 0x1ad443181610f69 0x1fd400b80650db2 0x1d9c26484c30fc6 0x1e0c0d6879d0fa2)) (q (w 0x297c3ce47d18ece 0x226e36a860690c7 0x246a471c4c3002d 0x1e0c0d687b5047a) (w 0x1f463e888630ece 0x1f443fd80a70ffd 0x29c14287fe814f 0xa160fd8970814f))) (q (q (w 0x8c4288838314a5 0x144629281b513fa 0x15ec11a8517109d 0x12a426947d18afe) (w 0x218e4aa8626909f 0x21024aac2fb0f39 0x1802420c9cd0dde 0x74415b87f5142a)) (q (w 0x1fe43e5852f17da 0x25dc3fe4a398f6a 0x12bc4f64a51814e 0x17442bf838d07b2) (w 0x18ac4628a510946 0x1f2c51c8611063a 0x25543da87ff0ff2 0x1ff43ce82ff188e)))))))) (q (q (q (q (q (q (w 0x218c18e438d814e 0x173440086110afa 0x311c1c685950b32 0x1ff43ce82ff0e8e) (w 0x25543da87ff014e 0x33e2f480ce871b 0x8ec26989570035 0x1ad43fa8065138a)) (q (w 0x21242f588c50fc6 0x258c2b189ad123a 0x189c314862b07b2 0xc7437e87d10c4a) (w 0x1f2c3fb83050b9a 0x6e2ca87f90f92 0x6a2f4c5630b01 0x16642cf88010c22))) (q (q (w 0x1ffc05387fd0f06 0x1d9c4aa87b50f3a 0x1b6200dc1cf071a 0x1d9e3fa80171522) (w 0x1d9c257840114f9 0x1fe43e584a30ba2 0x1ed405387fd12ee 0x7443fa440192aa)) (q (w 0x1004400852f0c02 0x1f2c18e862b118a 0x1ffc4aa87b50ff2 0x7463ce80a70ffa) (w 0xadc308852f17d9 0x1ff43a3801b03a2 0xe344aa87ff014e 0x6c0cf88b68037)))) (q (q (q (w 0x6e401879d0606 0x187c47f86410e25 0x7460ee8568814f 0x2aaa1c6c46309a9) (w 0xbdc4eb440189ce 0xafc3ca46018c9e 0x158447946118f56 0x8f41104767833a)) (q (w 0x1f2e12a8aae8f07 0x1f4602381b11735 0x2e6c0cf81b10c01 0x1ae43e880150026) (w 0x944166893f16f6 0x5617a82f703e6 0x1ffa069ca7f01a5 0xf8c3f78461098a))) (q (q (w 0x17842c141f39052 0x26f41c5809c8bc3 0x7f42a7460186a2 0x178460846b98742) (w 0x31ec0f088b28bc3 0x1f8e1ef8a728fa3 0x24c23fbc2fb0f7d 0x221a414c2bd018a)) (q (w 0x218e0fd822f03aa 0x22de3d482fb1055 0x87e45b821f0f7d 0x1efc0a986410f1d) (w 0x12fc3ff882b116e 0x1ca426087ef00de 0x25743e8493f8986 0x7ac2a58073072e))))) (q (q (q (q (w 0x208c11185550066 0x17f410f860d119a 0x204c03783e9127e 0x130c39484c10fde) (w 0x1ea441584d90606 0x107210fc8b70f7e 0x22f411a8aaf09d2 0xbfc3f3886300ba)) (q (w 0x87c3b981fb060a 0x1efc0a9878f01aa 0x1ca43ff8303116e 0x1ea426084c3097e) (w 0x17240f941539056 0x208c2688a1f0b9a 0x13a459886570a92 0x2c4c55781db1072))) (q (q (w 0x4e4254862f1566 0x8b418283030e0e 0x54c40588131056 0x87e09f87a903f6) (w 0x1afc1f8862f07fd 0x14c12a82531046 0x1ea40a9880b1056 0x1ea4415821f0606)) (q (w 0x87e3d4882b05fe 0xfc63d482ff1055 0x218c1f883031191 0x204c415821f00ba) (w 0xfaa10fc7a90fb2 0x1c1c41182350952 0x13a418287cb155e 0x1ec04187ef166a)))) (q (q (q (w 0x54c405882b10c6 0x14a1f5c7a903f6 0xbfc41587a90606 0x1ea410f872907d6) (w 0x3194383421f9056 0x14c3e883d9060a 0x202c41587a90606 0x87c02583e902a6)) (q (w 0xf8c01c87ee87d7 0x12c1f488da8073 0xe440543ff843e 0xfc41f5882302a6) (w 0x1c1c25483ff09a6 0x202c41587a9060a 0x87c302403982a6 0xf8c3f781530072))) (q (q (w 0xe60a9880b1046 0xe4415803307d5 0x1ea433084248073 0xe40a9880b1056) (w 0x87c02583e916aa 0xe641587a90fee 0x14c2a48aaf09d1 0x7ec17f83030ba2)) (q (w 0x12c1f487f6843f 0x20ac3d48235043e 0x27340f9421f8072 0x134c1ec8c7b1046) (w 0x27043158459118a 0xc0c4dd8053063e 0x202c41587a9060a 0x87c01c84a302a6)))))) (q (q (q (q (w 0x7cc26843e98632 0xfa20f9c62b118a 0x1fdc41587a905fe 0x1ea21f4c82b0f52) (w 0x1f421f5c82b0fee 0xc7c5ed862b1412 0x202c40987a905fe 0x87c01c84a302a6)) (q (w 0x102a1f8c82b07d6 0x2e8c13187d10796 0xebc18282ff0972 0x1ea41f889710a96) (w 0x15541f4803902a6 0x20ac3d483031056 0x20ac18187a887e3 0x270422c85c887ff))) (q (q (w 0x20ac3d483051376 0xe425181531016 0x9a40f0898b043e 0xfac18c83f107fe) (w 0x7cc2f1426987d2 0x9a418f81f38c56 0x54c40583f11046 0xfac10f80390946)) (q (w 0x7cc12a882284d3 0xc0c17f831f00a6 0x54c405882b0f52 0xfa410f80390946) (w 0x14a0f9c26907d6 0x1e464682531142 0x287451687ef0d7e 0x1ea413483e91056)))) (q (q (w 0x23144e0845903e6 0xfac10f831f0c56 0xe425181531016 0xa142aa867080a7) (w 0x134c1ec80531046 0x1ea418f862b118a 0x128c0a9880b1056 0x9a41f5821f0072)) (w 0x3983e6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,7121285486199264378896),(11,15033811097),(12,1188999232510689289),(13,14362787926),(14,1094490171595145262),(15,164713781428663573040849641862955673337890),(16,1121523315976626345),(17,133606166216734),(25,139104395952309),(28,242),(29,139101174218782),(31,4888635183947949998675866315522182),(33,1121528814205477009),(35,96768768655499),(37,1425454),(40,1360178899841269774),(42,76473745663680668939722921),(47,53332152672281),(51,1445708812069232654),(53,15571148995),(57,1062974868466008232),(58,67706930236360344661516423),(67,927837191354318991),(68,963870386419859607),(72,1121530463137489065),(73,1094477526070411403),(74,76473450430188401345249424),(76,69521204589670402100715667),(80,1085497266461565104),(83,11474712570245289533454),(91,133605495595214),(92,23878351220449002249248790),(93,1008911881928704047),(94,623993417178057513059625566343),(101,1040455770481967273),(102,8929264565456276480169),(103,80095025335184220712615965),(104,76473708517938708203044945),(105,626472924403031006171333394510),(107,8966162581944348033224),(112,139104530260141),(113,4665464276710245268115962200522799),(114,7932973744041330139274),(116,7158160953350030549130),(117,1022435325195247754),(119,824246153117778006),(123,129757540368588),(124,1026919683100868776),(127,41210936217151952041760599673294675998),(130,255041945181199821217651351566),(131,418878751112421390),(132,9334989363281035919438),(133,63475431626800710542344339),(134,68915671624570731414888598),(135,100617462104214),(138,932341341542989959),(140,8412557571358731862166),(141,594266230811594686652995780634),(142,932341341543014539),(143,206716307021912),(151,102265185861787),(152,1139547609419595854),(153,601697498894834647785387901062),(154,73450139590326567721648266),(156,68915671611059932532818076),(158,1135043455740551257),(160,255042247670909128711262617617),(166,6789212565475876470904),(189,9335174030106943537182),(195,163830185680906),(196,1121528812326486185),(197,86871888846983),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,22747295570864065900159207174642895652196312236046),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(211,1139547611231699126),(212,107214464712872),(215,68915671624572380950904982),(226,819750800968704134),(227,1035927981531660455),(228,1035923583082487942),(229,1035927981128999046),(230,1035927981531652230),(232,1026922431947088043),(233,292759816382890001),(246,526967339380793362),(256,837765199746654346),(257,767579348133044891700750114838),(259,601675433268166223291373510694),(265,918831641232777354),(269,138554573168781),(277,788223404620783751),(283,1103507265045233832),(284,76473708761183121766252664),(288,1771099121151404851217),(289,2951834876848101343246),(290,12618036865563303231567),(293,564559297937638673671957897362),(302,9335174016363987919017),(306,76473745663674068514472104),(307,8412544060560386654376),(310,96218408804491),(311,7158165463545855164550),(315,842273747041968275),(319,837769598330101906),(320,23878351220449002249248793),(321,1089973376486105234),(324,5030592243830799285141530316308630),(325,138554572824763),(329,1040432130579177622),(348,73450766901234358413500550),(349,127008761127081),(359,129757540393166),(364,1121529912375124149),(372,1116998273120780440),(373,1441187618644942865),(376,9150404794861318774800),(413,436899746691670033),(414,2434136767347830231678982132613144),(426,1121529912375025817),(427,1589801458478759958),(429,13577312604388730871887),(431,7674777890850203615367),(434,72846377854967832542462128),(437,1035945575865450695),(438,963883583378350214),(439,1035941177416278150),(440,569515289851756770775348134022),(441,1035945575865442438),(442,1094477526137757862),(448,8965829255092004266014),(450,1035927981531652239),(452,7416487435122425118868),(454,1585320400987488281),(460,1094477526137757735),(461,5132066197314019215469570044534936),(465,113263389532298),(467,8265105211560008229007),(468,1135039051855175727),(469,7158165463547868733609),(470,9187352347652193116329),(472,15168282794),(474,74962293182703810289180872),(475,1135039063399211180),(476,1121528812863496361),(480,139103590678684),(486,114912589373578),(493,193520556695629),(494,355820107844632593),(495,1116994972370608217),(496,1116994972370542679),(502,1026919682631073951),(503,75264229273503114548084790),(505,1044962121035997319),(506,9150512907648506642489),(510,8892380106501096349902),(512,1094501716869857418),(516,1080987069898670224),(517,1008923428546789520),(518,8966144558197707735208),(525,117661972979858),(527,16979919005),(529,9187564022882530304145),(535,1121523865061171383),(538,16376553667),(539,3247018808625449869326),(540,126455515504777),(548,1616822506151526422),(553,1008889887535603799),(557,129757540204718),(558,122408203798455938494070850),(559,129756265144459),(562,1094498417932353582),(564,9003105606937009897652),(565,76472712510878161151885484),(567,106394770402106484475428961),(570,1085494518957400233),(571,9335174031209475530930),(572,4169319983513908494353),(574,8412692696941886718105),(575,1042418959786412277015595376687),(576,75264524646614667106132162),(577,105557411487771),(578,9187564043773922443440),(581,8965959893569615552647),(592,4464634540575601393744),(597,1396214294466838550),(598,73450582393254627870400646),(599,76473561164708137047490754),(600,108202661326189092844003375),(601,74962367014717751138296006),(602,963870386419859479),(603,569508639837213501854170087471),(605,1085492319867273425),(606,9187573050975391776947),(615,109413756493959),(626,100616656593031),(628,16242229475),(629,80273610948675),(631,1121529912375287977),(632,864776896872423488),(634,133606166798551),(641,869295345343209638),(643,8965991418767879520390),(648,596756922740528242234702028969),(653,1121529911972389045),(654,1121530463943147702),(655,1585333595798208537),(657,1117015867252736089),(665,8929246551057766998185),(666,8523350641186648252554),(667,1117024664621465768),(668,1080992019110232232),(669,1117020816129196200),(670,1117024664621220008),(678,927828394320977935),(681,100949475365906288218857546),(689,8892357580805304238225),(690,1135039063399170220),(692,1026919682966642856),(693,188022327369750),(694,1008923974476701785),(698,8597218666330316988586),(705,111225344855148633803726895),(715,842273747377438855),(722,8966158076696191262895),(723,70126220951341723503149250),(724,1049464069583937707),(725,1135043461982617780),(736,75264192533143952200892568),(741,1292580927314640918),(743,175929444278289),(746,255042247670922653255986438169),(747,4464580488031405129753),(748,8486322025807343861928),(749,1288131758478581782),(750,623995230455957841328267952296),(751,3449143),(752,4169450602749730758703),(754,3547439),(755,98417969029258),(756,72846340947968885301575825),(757,3481873),(758,96768768712846),(759,1288072926217814033),(760,3547417),(761,614090803558139187331616596134),(762,6161428719241707831310),(763,1292586424738635790),(764,1135024764042879065),(767,8560329705972183711912),(768,37887399687702333822171507468845301900),(769,3186987),(771,1139547611231617208),(772,711649014735487006),(773,292760367212609574),(774,3481903),(775,24181431311148993462222862),(776,1116998273186865207),(778,113648177709826069249294392),(779,1035908187906162790),(780,34155069282441685553725471),(781,626470506071762924596371144873),(784,3547447),(785,139103456207016),(790,9187564022883134406825),(792,132506319446221),(793,1116972981198831736),(794,39881383643388025501506792008601681967),(795,69822624248208378479124497),(796,9150666047630171045977),(797,67706930267884442541096991),(799,36574175471427284195876889),(800,1288077325875011598),(802,842269349196734603),(803,19260776504),(805,116010826260627),(807,7158165463547868733606),(809,1026919682631073959),(810,1771099123350428106769),(814,1117025214175502509),(815,16309305525),(817,175929981149209),(818,828762947891486873),(819,238057153839160),(820,2941263),(821,963857191877664907),(825,76473745668177671161921720),(826,9187505488733838868674),(827,1589832797848731696),(828,1099011914909532372),(831,4169450606599229603919),(832,4169432588351825109009),(833,1135039062660833455),(835,76169411027718040785748122),(836,16711983320),(837,1121528813870252205),(839,136905574064312),(840,508966136890007600),(843,7896134288640320413774),(844,1896081970556502072),(845,1288077325875011613),(846,1139544311555645621),(848,708169711669736661961190662172),(850,102816283877515),(856,133605831123122),(860,124258706907275),(868,684627416971264024),(869,11437373169657520111641),(874,9187505488733100589209),(878,810742502202212376),(881,8412557569709665534091),(885,927843788423290895),(886,9187573055923462873301),(887,1026942225639678146),(892,1022417731398590602),(896,1080966174814380079),(897,15369461943),(898,1445717609303179343),(902,157788039290905),(903,2066283061724846432270),(908,4169319980766203207706),(912,8929061902373466046630),(913,4169432588352093806640),(919,1044962122311000233),(920,436897544447172630),(922,819735405792378934),(924,102264380407942),(925,864771402066083904),(926,36574175471422335386845231),(927,72846488431799447537066040),(928,8264979110216591925279),(929,927821796849270862),(930,1860125195172528142),(931,963869287847886934),(932,1008905284121591904),(933,3383607),(934,7121276478999942758446),(936,4169319985712931749905),(937,1504246261308678158),(938,16107970638),(940,927843785403801681),(941,1094477526070108243),(942,1121496924475957398),(943,824258249557745814),(945,26297162157915291007500302),(946,12618117929806504124441),(947,9335169526511208628397),(949,9335119979767274209474),(950,313094009082828149800383817430622663860249),(951,626472924476854022259514900667),(952,6288141257870824840332470433357874),(954,8855473044873370263623),(959,1040432131183337622),(961,11142342363015744405542),(964,1288131758478581774),(995,73450139590326567721721994),(997,1085494515534741673),(999,927840490828923018),(1000,139104395853993),(1009,106394622548901028470464591),(1012,134156727763125),(1026,16242188366),(1034,12953305118),(1044,2398324453952106733582),(1047,76473745663680668939780263),(1048,1080969473349263407),(1049,12322934001327489499206),(1050,102816149717038),(1051,3383655),(1052,3383583),(1053,1099001466326876243),(1054,9150621011627119288416),(1055,9150512885652569923662),(1056,75264635367611505741152425),(1057,3547457),(1058,2941215),(1059,75264524628587072376348825),(1060,3449209),(1061,3088705),(1062,911224822558414989117568442382),(1063,193520556703773),(1064,136905573990581),(1065,299616552525258935523852427281),(1066,96722330359095831046922296),(1067,133606233923782),(1068,3383599),(1069,16309174453),(1070,5050916748534422449210336013197495),(1071,36574175471427284195803161),(1072,4464634536726706651192),(1073,102816082632846),(1074,1080949679992332315),(1075,279803768724178321057532600345),(1076,1933507),(1077,3579060207452397428761),(1078,3579064711049407315982),(1079,3088743),(1080,1094475876803010707),(1081,12987642858153393791056),(1082,3481959),(1083,824256599686439062),(1084,100617260703894),(1085,3579064711049407315990),(1086,74962256293719262832951494),(1087,1026940026280878283),(1088,69520134534379144305860742),(1089,12987642871347264888924),(1090,3547423),(1091,102816082608270),(1092,11142297321521979711530),(1093,106394622792125097779667036),(1094,828762948495417479),(1095,9335147008512400974026),(1096,1441214007528063023),(1097,1080949679992873053),(1098,1734183115005848895502),(1099,1139544312227045589),(1100,599232499111769452597506064552),(1101,626472924476817982466171535513),(1102,1040455771018895529),(1103,8965991420966902775942),(1104,139104932790453),(1105,129754184671371),(1106,3023207),(1107,1121529912375042229),(1108,36574175493949131160223792),(1109,72846340956976084891861126),(1110,128104850071694),(1111,1771099123350428139534),(1112,235859270705240),(1113,139104396050640),(1114,614073271218444040752331014158),(1116,106115153797167),(1117,1139547611231568050),(1118,292760366138703886),(1119,16913014941),(1120,1286208),(1121,34155733486838174628380719),(1122,3514721),(1123,8855401009271242760281),(1124,68915929865478614002499726),(1125,4178654278522258553625329458610310),(1126,3481935),(1127,3514703),(1128,1080977169931051089),(1129,16913195086),(1130,75264524651099022461124785),(1131,138548264124550),(1132,9335079445721964413122),(1134,36574286156372784414244886),(1135,544999332492353592),(1136,34154552728568326877552662),(1137,11678245017),(1138,2810167),(1139,72846193220876314833387662),(1140,16980418780),(1141,3449175),(1142,136905372786883),(1143,3247018808625449877526),(1144,3383639),(1145,9150670557827942449320),(1146,3209985700644520189978),(1147,1292563332980850710),(1148,76473598089726430063116454),(1149,3579064714900986707990),(1150,29319845722928921377816598),(1151,3514655),(1152,9187573042176412975271),(1153,9150593972441799458873),(1154,932341891634380959),(1155,8892326058356624605360),(1156,138550546104488),(1157,1067478468093370536),(1158,133606032556210),(1159,16309330098),(1160,8486430102296889712670),(1161,102816149790886),(1162,129755929600175),(1163,1139547611231699122),(1164,133606502359210),(1165,292760367212576782),(1166,3383631),(1167,4169401058206027431950),(1168,1139547611231748312),(1169,1121523865061089449),(1170,1085494517078286505),(1171,2941271),(1172,7084369463005371957271),(1173,11437787536557365993494),(1174,15503745190),(1175,13208413754460270542886),(1176,2398328957551734079502),(1177,73450729886136926427529384),(1178,1008892084880662555),(1179,1116998272919207993),(1180,842269899086766219),(1181,1085491217066959015),(1182,1116998823010697336),(1184,16711983288),(1185,100949475365900790123339790),(1186,132505715417264),(1187,3481969),(1188,129753781854347),(1189,74962367014717751138255046),(1190,1654957),(1191,1080987070167130256),(1192,7084382987553988771984),(1193,188030850195478),(1195,13872496542762679066649),(1196,27649384496),(1197,56523849801464234482458638),(1199,138550948733084),(1200,842273747444818089),(1201,8892357580805304344770),(1202,13872496542762075086873),(1203,13208332681418425950255),(1204,8006792252681929171110),(1205,15167873163),(1206,15167774859),(1207,74962256293718160435437736),(1208,139104396001450),(1209,102816149790862),(1210,1008923976758403161),(1211,139104597450972),(1212,7084261359569871495198),(1213,391848905400533017),(1214,67707483638682556216574095),(1215,139104060407989),(1216,11745468558),(1217,96218677321870),(1218,7416487435123968778406),(1219,1135030265761964121),(1220,1080959577744744497),(1222,13208413754460270772294),(1223,8929061902373466005673),(1224,1085494518957596873),(1225,3449191),(1226,9335169526511208620205),(1227,74962293209726508034818248),(1228,864793395117564060),(1229,9187505493132019597506),(1230,1116998273120706712),(1231,7626800096939443895885715120914528),(1232,13872496542762007986201),(1233,31435871654542306642878486),(1234,10551893420373029634070),(1235,8486331036855090684078),(1236,5132051337498636936644635561001099),(1237,8486326530506415587462),(1238,8892357587952331268290),(1239,3247018815222519644185),(1240,1094477526070509718),(1241,1094477526070542490),(1242,139104060383445),(1243,1017924578943811722),(1244,8486186851289478258712),(1247,616564265157791339876579729574),(1248,436899747295928368),(1249,3514711),(1251,8929264569304701395113),(1252,1585320401323089945),(1253,1121530462063894697),(1254,136905573990569),(1255,1121528812326625449),(1256,1008912431886819375),(1257,111063225196653),(1258,3579064714899308666909),(1260,1288077324264357913),(1261,1094498968359362743),(1262,544999332492353561),(1263,134156727935186),(1264,170976138674190),(1265,1121522216330772632),(1266,1139547611231781084),(1267,1693488165703065688),(1268,9335174029561080512725),(1269,1085497266461343889),(1271,842273192386732086),(1272,1099011914909311159),(1273,1288072926217846801),(1274,1121523315976634537),(1275,1117015867253014617),(1276,3579064711052628934726),(1277,9298276039463033012434),(1278,1085494517749383337),(1279,292764764185247766),(1280,1022419930287661190),(1281,4464503924087350042638),(1282,3247018808627060531226),(1283,101167352135815),(1285,1035925232752582790),(1286,1121530462130938039),(1287,29058670648),(1288,842269348726972551),(1289,824256049930616982),(1290,23689961528),(1291,4169401058206027432006),(1292,1085468127255666827),(1293,16712007861),(1294,1585329197751697487),(1296,96768768483467),(1297,1040455771153162409),(1298,129755929501835),(1299,623996742240588306150480822446),(1300,8486331036855090659496),(1301,1116992773347090489),(1303,1008925627905581208),(1304,1288077325875011610),(1305,9298239983722609852550),(1306,35364769950886800243834932),(1307,1121529913046130869),(1309,1040455772629491847),(1310,9298253519815964197066),(1311,6715299456500600873014),(1312,73450729886136376067539078),(1313,12618009843415447429145),(1314,7158129430352400441490),(1315,23018872888),(1316,21476352065),(1317,4169432579004432842800),(1318,129757540491469),(1319,1950120765420929071),(1322,102816284008602),(1323,1288059732078338073),(1324,1121529911972421813),(1325,1661890389269217327),(1326,9335079443521531822237),(1328,968374537145409671),(1330,123160135016604),(1331,76171477315283916290687186),(1332,133606502359242),(1333,102265252945936),(1334,1139544311555875029),(1335,1139544311555596466),(1336,1139544310817661106),(1337,1585329197751664719),(1338,157240564899854),(1339,127008761258150),(1340,238046348001302),(1341,1121529913046393045),(1343,9335137994166119268546),(1344,1085495067505270953),(1346,1094477525197996179),(1347,9187577558973266985127),(1348,1121529912039489715),(1349,133606166577322),(1350,1085468127255675049),(1352,544988887400325145),(1354,67707483715253095864959119),(1355,122105197422654854925770786),(1356,102816485294234),(1358,133605831155925),(1359,792729753027223687),(1360,8892272006913349509262),(1361,133606166700245),(1362,1085463729074946190),(1363,119311374639250),(1364,8486322025257252274310),(1365,124258639757450),(1366,1121529913046163637),(1367,1040428282691272873),(1369,157232243384334),(1370,8486466157489234174016),(1371,1661885444017373222),(1372,571996609764109550677930729494),(1373,963876435344416913),(1374,40047374898444427758836872034806734993),(1375,1135012671227568284),(1376,873796744135131270),(1377,8966135548799832473746),(1380,8523413684433464967302),(1381,133605830647955),(1382,69823804979450584575099014),(1383,4868169539872460803255099275468830),(1384,15369437304),(1385,138554573078698),(1386,127008760782983),(1387,1117025214175510701),(1388,1040455769877831815),(1389,8486511180284925698087),(1391,1121528813870399654),(1392,75263897389755017530163356),(1393,9335151504965538259138),(1394,1094498968694874259),(1395,12617969311018801094687),(1396,31132238179530654429159446),(1397,132506319167658),(1398,16175112400),(1399,15168020650),(1401,515045322516393907422360887311),(1402,7600923336362504347663),(1404,8412584591307564245127),(1405,1026922981702860968),(1406,8412526042313250930856),(1407,810742502202261534),(1408,864790096045736000),(1409,824256600088977543),(1410,76171477315281164759933111),(1411,69520134529876093897367686),(1412,102816283992218),(1413,8523413693231168536710),(1414,133606166544550),(1415,8486466149785069477952),(1416,133606233923750),(1417,101716571013289),(1419,121510397894802),(1420,139104597278893),(1421,133603750527158),(1422,139103389049005),(1423,139103388950701),(1424,1139543212044173516),(1425,8597191663976556691608),(1426,138548934877277),(1429,72846340947976033335263408),(1430,36574175471427282584936465),(1431,123157785837661),(1432,139104396050608),(1433,9298276039463032750258),(1434,1017926778034184330),(1435,124258371461295),(1436,29319845718421472788291606),(1437,138553498763357),(1438,102816753770665),(1439,1040455770549117063),(1440,96768768532615),(1441,1139544311555612853),(1442,1139544311891157173),(1443,132506319184045),(1444,128106460790951),(1446,13577348635934797389872),(1447,111225640025577860217970735),(1448,1135020358949396495),(1450,29058670640),(1452,133606166700233),(1453,977399328988913830),(1454,571996609764109550677863374870),(1455,1121529913381609641),(1456,9187573055923462799541),(1457,4929105909737559610537468450955402),(1458,7896161342680993431751),(1460,616567892451844588970341572791),(1461,114912791191690),(1462,101167352160406),(1464,1876174),(1465,1932106369059225679),(1466,16175112368),(1467,1135033563759697991),(1469,101167351849095),(1471,1094475325906346131),(1472,9150666051479267508390),(1473,1135043460975173737),(1474,1099011914909589718),(1475,1062973769357050028),(1476,8966180596340978229422),(1478,8265069165717538734161),(1479,1135039062660710570),(1481,1116991675178483832),(1482,133056746537130),(1483,711654513434615946),(1484,6308998163283954548750),(1485,8412584595155787833512),(1487,1085495068780265643),(1488,73450729886136926427553966),(1489,124806650757288),(1491,2066283055127776673814),(1492,8412526040113757872262),(1493,136903694680245),(1494,13872496542763753201720),(1495,136905372786861),(1496,138553633120426),(1498,75264635291046463315312792),(1501,1094477526137757831),(1505,1135039062660751530),(1507,1040432681274720431),(1508,8855364983771751915550),(1509,16624464202816157001129998),(1510,106115422732318),(1511,1040437629345456297),(1512,886434587192676242981432901662),(1513,1022418831984132266),(1514,1121521114201645228),(1516,824254950418882710),(1517,1026919682631098536),(1519,927840490828922958),(1520,792729753094529159),(1521,8892199934474763706503),(1522,1441288232415461441),(1523,8486430115490425069607),(1526,1139547611231748280),(1527,139104932995265),(1529,3800322043399738089486),(1530,102265050619931),(1531,963872585443115031),(1532,69518842685763405895426071),(1533,8966085996559346221191),(1534,8412557569709195894923),(1535,1040455773166362759),(1537,9150620988537844391975),(1538,1085495067438088337),(1539,12322780866295170981919),(1540,11437373169657520111647),(1541,797233352721899662),(1542,36574175471422335386771481),(1543,708174244735740890134583304239),(1544,175929444278319),(1545,1855545175393894479),(1546,226503757848601),(1547,121509793718447),(1548,1121523315305357481),(1549,8265069139324829949967),(1550,1288072927291629590),(1551,2398328957001978265617),(1552,837769598330101899),(1553,138555110088899),(1554,91281500151110780208930858),(1555,1099011913835569335),(1556,136351187296376),(1557,8855473083357954695207),(1558,792729753027199111),(1560,74962256293718159898493070),(1564,1139547061072363632),(1566,932341891634380939),(1568,932345739992227975),(1569,1121530463808970936),(1570,1121530462734844057),(1573,132505044361386),(1574,1094498968627724434),(1575,1445717610041507888),(1576,96768768655375),(1578,963885233048445062),(1581,8523413689380864647334),(1582,1693488165703065656),(1587,36574175471427284128694297),(1588,117658415185998),(1594,1139547611231740086),(1597,139104395854000),(1600,8966158068998334627974),(1602,1085497264984948905),(1606,842269349196734606),(1607,175929981149239),(1615,132506319282349),(1616,10551929466763308425241),(1617,824254950418817166),(1618,824254950418858126),(1619,1139547609419391129),(1622,9335174031210079502548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x442029c5191495 0x7ac457408f811e 0x514089895a82a7 0x8f460886251072) (w 0x87e02483cc83e7 0x13541bc80cf0031 0x8941e3808d09a6 0x216448e85eb118a)) (q (w 0xf9431286290c56 0x23606288e08033 0x1902067c4c1002d 0x241a134c0d50b96) (w 0x19fc38f42858dde 0xf3612780f886f3 0x1ada1f4c2790071 0x30921f5c69f00be))) (q (q (w 0xedc16743f19062 0x14bc64f8006876f 0x201c02f86de87ff 0x1a7a20ec7250ff6) (w 0x1d443f9442588c6 0x3d22e4c8270d86 0x20222e5c6750daa 0xde439345d1918e)) (q (w 0x209c11e87c286f3 0x23445c688088bc7 0x1c9432a86ba8bd7 0x5c26280f48c0b) (w 0x19c60ff8ad28c5f 0x1a7e4a082d713c5 0x99a35fc1fb0a91 0x203a377c2f50362)))) (q (q (q (w 0x1bbc17d804b1172 0x1c1e1f482af05ee 0x1c1e38382fb1035 0xb1c0d282fb1211) (w 0x2e6a394c707059a 0x1d323b9c2cd0646 0xb3416387491172 0x1c1c394877305ee)) (q (w 0x1ca626280b68e0f 0x6c416688690c9d 0xc8c133474984a2 0x1d241e0832395fa) (w 0xf06184830b060e 0xb344c784350c9d 0xc1c19182510362 0xc8e27b83090b9a))) (q (q (w 0xabc3a6c2710071 0xce419a854e8ee7 0x1c1c19183c08f1f 0xf062638c688647) (w 0x1eb23afc2910ebd 0x1b3a191c7070646 0x29e433747a990be 0x274402547bf8a0a)) (q (w 0x1aa2191c7070646 0x1bc031804b191a 0xa5c5ed47d980ba 0x32422047e783ae) (w 0x9023fbc4630fdf 0x1c04355871317ee 0x1fee5718b688483 0x1ffe19184c10f35))))) (q (q (q (q (w 0x202e19184d90065 0x2ea240dc7070ffd 0xabc0d881bd05ea 0xb444a082f707d2) (w 0x206e3aa881a9057 0x1c1c26082f517bd 0x201438348318ffe 0x24ec28148058ffe)) (q (w 0xbdc41848b784c2 0x9e440d8707116e 0x26c2383c7ff100a 0x122a3ffc02f005a) (w 0x119c220448b804e 0x1f9c5d1890c900b 0x75c13c89b30416 0x1d1431247e7852e))) (q (q (w 0x206e18e87c28e8b 0x20c602e87458e8a 0x63c0c9833713b5 0x1f044d086d0916f) (w 0x20e44248625063a 0x1f9c15a48b98bf6 0x1d923f3c2790562 0x1bc0f9475b8eb6)) (q (w 0x236e23084d091a3 0xaba470c2590b01 0x1845f9490787d2 0xb5448340618476) (w 0x1d6c3e0490d836e 0x1b443da82d51172 0x23ac312831d1602 0xadc0a185fb1072)))) (q (q (q (w 0x22e627b890a8eb7 0x1632485ca47087d 0x1ca45c2493b8b32 0x22060028880927f) (w 0x1afa423c1a1108d 0x2dd414249418432 0x18be260862e850b 0x18b24aacaed132d)) (q (w 0xb342ee462d85be 0xed61a283b48bbb 0x169a30dc1a10c35 0x6a446445a780d6) (w 0x26605980988353 0x2af2059cbef01a5 0x68430040d3868e 0x144612a85108343))) (q (q (w 0x18ba00cc0650031 0xd341da46018992 0x34e20280d2869b 0x1b8a1dac3f907f9) (w 0x94446543f980f6 0x101611d865487fb 0x30b2317c5210909 0x27c0f646e38102)) (q (w 0x4041528287084e 0x119c06482c112ca 0x1a3432686210be2 0x14642eb409f91e2) (w 0xbfc5d141ed835a 0x25e438844278606 0x232611a8c508baf 0x1cb419181650075)))))) (q (q (q (q (q (w 0x1bf201dc32302ca 0x2acc25f81710d42 0x9dc5cc804a8d43 0x3d406181ab0dde) (w 0x177450382b1055e 0x2dc417b827900c6 0xefc01c87ad0d86 0x5e40b281770e0e)) (q (w 0xc8c2eec4bf0076 0x1bc2f6804a8ddf 0xc2403945ed80ba 0x155426f880b0fa2) (w 0x174a3fcc7f90ffa 0x13e427b8813016e 0xabc06185f4816f 0xb345c945f58562))) (q (q (w 0x202c11c42c7858e 0x1ca11cc8251872 0x25fc17d8a69019a 0xb1c31b85710aa2) (w 0x250c1cb881f129a 0x233411c83e70ea2 0x45c55985fd128e 0x1f7438486c11002)) (q (w 0xec0bc81710e0e 0x136447484df097e 0x902066c6ef0646 0x14cc2c385030356) (w 0x99c3a4804b170e 0xbec2e98309064a 0x12fc0bc816502ee 0x1bbc19184d911d2)))) (q (q (q (w 0x250c3ce42398ace 0x5e417d86ab0f4a 0x17f446686ef097e 0x1c1c191803b0d42) (w 0x139c56c82b28483 0xb3412081b90572 0x12fc38383bf081a 0x157419184d911d2)) (q (w 0xc1c01c86ef0472 0xc9c63d42398dde 0xc8c26f86ef1046 0x96c20642418472) (w 0x215a12dcc7b0fa2 0xd4c40e89df13ce 0x10dc0a0840f1092 0x119c0638a030bf6))) (q (q (w 0x219437086bd0d42 0x5060bc817102ee 0x1fe40a0880b04b5 0x1c1c06682390482) (w 0x23a426f84bf0076 0x336377832309b2 0x1bc35380150d55 0xec38380cd00c6)) (q (w 0x24ba00ac32302f2 0x1cac39387251222 0x2dc4006403b8e3a 0x2fb44e340cd8f9e) (w 0x50600a82d10a52 0x2b440a68653055d 0x53600a82d10b5a 0x1c842cc84350ff5))))) (q (q (q (q (w 0xc1c16885ad15a2 0x20bc01c4239802a 0xb4417d82390483 0x53211cc0150bba) (w 0xc1c17d83090282 0x50619185dd0472 0x1b0a11cc82b0029 0x1bc032872d02c2)) (q (w 0x26b42cd8a0c84cf 0x53410c857f09c2 0x16b456882910506 0x50412b82390646) (w 0x3d211cc01505a2 0x2c11c82b1097e 0x5941fe8085001e 0x5dc38383bf02f2))) (q (q (w 0x541688b7b0646 0x2354476885c82cb 0xb442d68ad1134e 0x50412b8323002a) (w 0xa0e1f487ac8473 0x50400a8bef0472 0x5040b28aa48473 0x2fbc14141658416)) (q (w 0x18ba141c0150282 0x13842c042c791da 0x8e41918141085e 0xa7434742cd802a) (w 0x504166852f029a 0x53600a82d10646 0x5340ce81651451 0x50411c8283058e)))) (q (q (q (w 0xffa00ac01505a2 0x241c49981c909d2 0x6740d281a30f5a 0x8442be4141975e) (w 0xa120a0c1410432 0x166430389e5086a 0x68c0a083031132 0x8645d78211033a)) (q (w 0x69443f854a8283 0x864108857f0416 0x16440388506829b 0xf3c0a684290816) (w 0x16e42bf843509b6 0x6f410c82110afa 0x5041058aa5045a 0xf3c2bf414d8422))) (q (q (w 0x21c42b1808482cb 0xcd42a540138026 0x17142cd801304de 0x5340b288a3037a) (w 0x82c552822d034a 0x84410c81410afe 0x4c1058b948027 0x1eb2009cbaf0432)) (q (w 0x5061a18347095e 0x5040bf830f0f59 0xb5c2be85bb034a 0x86410880150026) (w 0x26cc2748c9e8283 0x152c5b5804d0282 0x8442bf8baf0416 0x82c2a583cb0432))))))) (q (q (q (q (q (q (w 0x50610c82110afe 0xd64403838d0dbd 0x1fd442786fc829b 0x247446283c3029a) (w 0x27e20a6c6250c56 0x1b4455a87b508c6 0x55c0a6831d0f6e 0x541df8407098e)) (q (w 0xf641cb834b068e 0x8e600a80ba829b 0xa0e21d85f909a9 0x1984421831d0471) (w 0xf041ec880f0506 0xadc0d2814d0166 0x12c0a0834b0686 0x8442bf821f154a))) (q (q (w 0xb5c10582190a96 0x5042618baf0026 0x75c2c382b48027 0x147c39541419446) (w 0x15840bd414d8e3e 0x28740a6872713ca 0x29245f6414d8e3e 0xd6c17d85170e2a)) (q (w 0x8640bd87270e26 0x198442189e50aa2 0xde20bdc65b128e 0x1c9c395871b0702) (w 0x1c5400a8710834b 0x174c2ca866312ae 0x15442aa81a48473 0x5ec395846d0472)))) (q (q (q (w 0x198432c88431092 0x1ba4254871b029a 0x1314394872d0e3e 0x53626386c7097e) (w 0x3e20bdc96d10c5 0x246411782150522 0x6440da81fd12da 0x113c2c78bff0a2a)) (q (w 0x2dc44ef84e70832 0x2cd20d2c435098a 0x1494397417b82f6 0x2cca11ccb47019a) (w 0x250458f84011842 0x8e4066896f03e2 0x1504589428389ce 0x19c459a42c78afa))) (q (q (w 0xb462b280f6859b 0xc8e4b68bc3045d 0xb3c2bf85a90af5 0x922167c3b10aae) (w 0x61c301861317ca 0x7ac10284010082 0x210c2f28227044a 0x234c03783c70c86)) (q (w 0x27f41ec84070116 0x215c0d581d506a6 0x73c29284751622 0x156400b804b019a) (w 0x29ec1a385670472 0x131407b84bf14da 0x10626380230696 0xe8c045c6710f59))))) (q (q (q (q (w 0x13145368041147a 0x22c55540418696 0x3dc5368565041e 0x115a045c34b098a) (w 0x9e43d641878052 0x8163588a6d039f 0x89637380c50f25 0xc1b780f308ad)) (q (w 0x5ec00b82ef1556 0x156406682051586 0x3dc02080990116 0xd1c25f84c7098a) (w 0x10543588a9d0696 0x1b3c16287aa8083 0x113c0d28ac88117 0x9e402089fb0b56))) (q (q (w 0x78449681328133 0x2b32099c1b50e5e 0x12b4066835102f6 0x13d402084c5163a) (w 0xa2204cc09904f2 0x26419f83370666 0x9e40798041097e 0x115a04cc4c704fa)) (q (w 0x1ac21a81a58b72 0x1632102c3370666 0xbdc0bf41a5834a 0x3e4102889f17fa) (w 0x131c07980990042 0x9f413c84f5097e 0x2ff432281808133 0x844a080f882ff)))) (q (q (q (w 0x12fc04c801709ea 0x131c17b817e8043 0x5fe07c84bf002e 0x5fc44f83031845) (w 0x8404c84f501f2 0x12fc04c80170266 0x9ac47b8c1c8043 0xc0437d4099818a)) (q (w 0x12ac30f88ff14ae 0x6ac26280c50132 0x7ac20040998a2a 0x4ce2fe860d044e) (w 0x4cc55983010de1 0x131404c87810fb2 0x26628a81ab04f2 0x4cc1808ab30d89))) (q (q (w 0xc04c86d700de 0x6ac27a81bb01f2 0x5c02583690a2a 0x131425f802117fe) (w 0x1002010c4c70046 0x194c584896b03ea 0x113c286851503b6 0x13d426280210b26)) (q (w 0x8448b87ac8043 0xac400b82ec8133 0x116a099c0150efe 0x26459982830aba) (w 0x143428a81db0ca6 0x13d42628593089e 0x15743d640998042 0xaac13781f71232)))))) (q (q (q (q (q (w 0x6e407c83370386 0x106413f851509ea 0x5fe0108099089e 0x14542dd84550565) (w 0x142c2e341bb8a1e 0x69428642058896 0x6ec15682ab040a 0x115428a41a58b1a)) (q (w 0x3e415d81b90566 0x1040d285ab01c2 0x5fc2c6809909ea 0x1e9c1ef891e81c3) (w 0xe5c02e879f0f36 0x14945c38a69115a 0x3e40f3811111f2 0x69628785991636))) (q (q (w 0x6940ce82cf1701 0x2c6c53b83510b32 0x3e418482e6834b 0x145422581a503ca) (w 0x10425f84c50a1e 0x2b0c05580a509ea 0x166404c802101c2 0x1002052c17f0b1a)) (q (w 0x6960ce81b50402 0x69407c8b1f0389 0x1427a84c5014a 0x5fc0708ac30016) (w 0x100204cc0990042 0x2643d640a583e2 0x86407b40218042 0x2660ce8539068a)))) (q (q (q (w 0x89c5f38a1d101d 0x17f441c860d0cae 0x6543858117028a 0x113c519803100ba) (w 0xbbc2c984510832 0x53418a86710516 0x240402580171676 0x79c5c781eb0b72)) (q (w 0x16ec04c80cd03c2 0x131c25f80210a3a 0x251c42640e1898a 0x287432b865b123a) (w 0x12fc407819511a6 0x86c07b417f898e 0x1742a6809d00ae 0x8fc24c88ae80af))) (q (q (w 0x178c30741a58d86 0x6961f181a502da 0x1a1444284970289 0xe5c2a3855106b6) (w 0x5fc39688d3034a 0x3844078057032a 0x3340f581e703c2 0x12c04c8b8f076e)) (q (w 0x12fc01084c5002e 0x14742dd8517098e 0x3340f885d880af 0x131416687ac8133) (w 0x151a02bc05701c3 0x2f0a0bfc3bb0766 0x12540d2419583a2 0x209c407872d1676))))) (q (q (q (q (w 0x69446187c2834b 0x12fc40788d3104e 0x65416f8af3098e 0x2dc426382b703c6) (w 0x5fc5c781eb076e 0x5fe262819d05a2 0x164c1778c210401 0x2e3c0bf85c7088a)) (q (w 0x5fe070804b033a 0x131406681f50f59 0x15c0bf80cd15de 0x179c5554057898a) (w 0x16ac2348671059a 0x10426280571666 0x7d44868bda80af 0x27c4555818f144e))) (q (q (w 0x2dc4338828b04f2 0x5fc00a831282ff 0x104010805715ca 0x384569820b098a) (w 0x7c41918aaa80af 0x22dc48685aa81c3 0x60a0bfcae513e2 0xd4433a836301a6)) (q (w 0x12fc00b80090c5a 0x15640668041098e 0x15c5b882cf01ee 0x1bc5e54195898a) (w 0x1d0c30486c9035a 0x164a0d2c7350c2e 0x1420ddc41904fa 0x153433080310bca)))) (q (q (q (w 0x203c069846f010e 0xdc1b1844508a2 0x240ca835113f6 0x7ac0bf81bb034a) (w 0x840208aab0402 0xb3c07b8559019a 0x12fc00b84c516e2 0xde26380570096)) (q (w 0x14601b81ff0f59 0xdc4b580930f59 0x24d432b846e810f 0xbe41e28243123a) (w 0xba4396827f11a6 0x131c262854d1666 0x18b40c1417f897e 0x15e41c781e902fe))) (q (q (w 0x113c069803f07b2 0x2c263804b088a 0xd4429884bf002e 0x15640668041001e) (w 0x13145b882cf01ee 0x1442a7839700ae 0xc0108087039a 0x774455403f806e)) (q (w 0x27ec33a85c708ae 0x14c404380f3007e 0xc007800b06a2 0x12fc2638017006e) (w 0x156406680210082 0x15c5b882cf01ee 0x158c0c1400f898a 0x16ac423862d0312)))))))) (q (q (q (q (q (q (q (w 0x10425f8b1b08d2 0x3c0bd8255098e 0xb3c07b8559019a 0xde262805716e2) (w 0x193c0c782d300e9 0x2a3457284bf098e 0x6c411880151432 0x3340078255006e)) (q (w 0x2dc416780f70ab2 0x5ec3cc8057098a 0x3dc2ac80cd001e 0x13145b88057059e) (w 0xde0ea8a12801f 0xfe002800b0109 0xfa028c1170de1 0x95411785750bd2))) (q (q (w 0x5c0738bd880af 0x111412e4075897e 0x279410c80f8810f 0x20f44cf40d3922e) (w 0xcf2079c809101a 0x16bc1bf87db07b6 0x175c39540f989da 0x60e308877882ff)) (q (w 0x1e343de82bf1049 0x1c945d6872a831f 0x1fac5d687f0832b 0x1aac0b983de834b) (w 0x14641f1833b0942 0x1c4c3d287a7165e 0x8423485950f36 0x1eac26284c7097e)))) (q (q (q (w 0x1a4a0ddc00f0616 0x1e9c597861516e6 0x199c34a41c5897e 0x16540c1861503a3) (w 0x1e7c01081bb08d2 0xb3c59041bb897e 0x14640e885b683c7 0x1e9c3ca808b07be)) (q (w 0x1eac3cf87a5002a 0x3dc2ae80cd00ea 0x74625f84c503c6 0x123c2c481871949) (w 0x65c03a8a6101e2 0x116c105839f019a 0xec42ad85d30a8e 0x2b940e883450682))) (q (q (w 0x10439484bf0376 0x3c05b81e30042 0x21c0694041898a 0x1ca4020893b034e) (w 0x106262800f016e 0x24ec06984451399 0x3c05b87290b32 0x2343724087898a)) (q (w 0x2363c888250f82 0x1c3a069c5e101c5 0x38e3bd86d115ea 0x34c312874b0ee1) (w 0x18ec04680e3063a 0x5c0258937029a 0x131405b81e302f6 0x21c4f8858f04d6))))) (q (q (q (q (w 0xc142e985510042 0x10439482fb098e 0x2912046c4bf001e 0xbcc09680451816) (w 0x12fc0bd801681a7 0x692071c4c50082 0x231444588930c32 0xc74313862b1092)) (q (w 0x120c1f1824281e3 0x3c43d98af50f7a 0x18ec0f18547072e 0x3c649b85950b9a) (w 0x173407881eb0a91 0xbec0a6817b0096 0x3c05b84bf098e 0x840438041098a))) (q (q (w 0x1b4463387bc8043 0x1edc3d987bb0f82 0x1a8c1608b2c810f 0x1c4439586c70e4e) (w 0x8205bc71f0e4a 0x10400780e3060a 0x21dc4d84021811a 0x114404685890042)) (q (w 0x17342a440218082 0x164c2c6800f05de 0x1caa010c0410042 0xc0c066408d959e) (w 0x131400780410042 0x222c50a8086801f 0x14e2010c8f3126e 0x11cc23d887f0afe)))) (q (q (q (w 0x18ec01085c50b86 0x26400b82e5029a 0x86459d84e7129a 0x109c17b8301157e) (w 0x12fc262858704f2 0x860078ba309e6 0xdbc2d58ae108ad 0x10641a2834b0b22)) (q (w 0x1340c983a3172e 0xbdc180894d0316 0x12fc26384c509ce 0x2e8c0108b090606) (w 0x10cc2d54021801e 0x13627380988083 0xc24071c0210f59 0x2792078c00f1746))) (q (q (w 0x84402641878432 0x2e8c25f84c5002e 0x7143cd404d801e 0x174c10885950ece) (w 0x61c262830f0aba 0x61c49b84e70e52 0x134071800f1746 0x1e7c394802101e2)) (q (w 0x28a2026c021097e 0x157410884e71146 0x2c642c382b101d6 0x1eb43948187133a) (w 0x228c085818c8377 0xac453082b50422 0x15742c38585025e 0x39c0718b19061e)))))) (q (q (q (q (q (w 0x3c402681bb002e 0x12fc2638ba30042 0x8600783390e52 0x3ac15a8b630459) (w 0x3c19c81b11946 0x2a7a026c02104a6 0x26141b740e384a6 0x115c4b4848e81cf)) (q (w 0x12fc26282e901ce 0x39e12980e302ce 0x1de43ca8c150d9d 0x36c38981471072) (w 0xc442cf80e70186 0x150402e89e50ba6 0x1ca4116823103f6 0x13427384c7033a))) (q (q (w 0xce407181970832 0x841298a21001e 0x1b3c42f87aa81b7 0x1e943cf89370f4e) (w 0x1e7c3d3879b07c6 0x39c0b3831081cf 0x2cc40ce84bf098a 0x36c0ed81d717da)) (q (w 0x2884026800f09ce 0x1c9a073c02104a6 0x3c638d871f123e 0x224c25483e30df5) (w 0x195c07984d509a2 0x5142fd88391092 0xdbc22b845901e2 0x24541cb83a3068a)))) (q (q (q (w 0x44c5cb85950b9a 0x1741828a850b22 0x39c4b981fb113e 0x75c0ed8bed1662) (w 0x131c25f84c501b6 0x65c20c804d09ce 0x2884007833901c6 0x2a12026c02104a6)) (q (w 0xc5c3d681fb1402 0xce40718197033a 0x841298a21001e 0x15042ba404d809a) (w 0x13ba06dc57f0b02 0x29543d640e788e6 0x5fc029872a81e3 0x272c3b540538e2a))) (q (q (w 0x42e2cc89e501ce 0x1c9c123872d00a6 0x1c5439286a31792 0xce439484c50e3e) (w 0x3c273802109e6 0x42a0b3c4bf098e 0x3c27983390e52 0x6ac103410b8042)) (q (w 0x1aa436086bb05e2 0x1a4411a8247045a 0x6ee24a824282ff 0x1af403181070675) (w 0x41e0bf88090fda 0x120c03181bb0675 0x41c3db87b30d5a 0x139c2e985510a82))))) (q (q (q (q (w 0xc744258bac820f 0x1b0435d86bd05e2 0x69424c89f282ff 0xfd407e80f8834b) (w 0x134c21081a5126e 0x2314079857309aa 0x18ac41c8849128e 0xc7c31286270c52)) (q (w 0xc143d340f3848e 0x20243f6833b1126 0x13c2079c17f01e6 0x1ab43ca833b060a) (w 0x165407987b70f66 0x131421d810b020e 0x12fc00784e70e52 0x173a079c04d02ce))) (q (q (w 0x209c361806300ce 0x12fc026880f0fe6 0x59c07987c3098a 0x7741ba4067809a) (w 0x12f2079c1b112c2 0x2f541d682af03c2 0x3e60d8819d0672 0x22c3d287a90f4d)) (q (w 0x1e7c07c87950f56 0x17ac033807501e6 0x3c2738021098a 0x3212033c4bf009a) (w 0x6c4546864f0a82 0x30a203ac2550672 0x165422b84590942 0x1ca43d68977111e)))) (q (q (q (w 0xa428b879f03f6 0x1514042857d1682 0x11c11881fb0a82 0x12fc26384c5045a) (w 0x30c4f082a8808f 0x41e135858b08ae 0x1741c5879301e2 0x15c1178407148a)) (q (w 0x22ac39685410aae 0x76c0d98b310afa 0x13cc19c80470356 0x1d406d840b098e) (w 0x139c010806704aa 0x12fc02684c5001e 0x14bc1638484808f 0x8412a800f0672))) (q (q (w 0x1341ec8046809b 0x19c12a807501b6 0x11e00784e70042 0x21b2026ca1508dd) (w 0x23144414057827a 0x15c18e862b0932 0x24dc02588d300de 0x1cb43e184bf002e)) (q (w 0x2b6c1404057898e 0x19e3f287850db6 0x2cc402bc72d00ae 0x139c263804b098a) (w 0x3c625f8017126e 0x131c02584c500ad 0x15e25f8017126e 0x1fac3d980610d65))))))) (q (q (q (q (q (q (w 0x11fc35d40618f02 0xf7431386a90d82 0x31446e4167863a 0x1eec36887c1035a) (w 0x24dc03081670ef6 0x1c6c0b3871480c3 0x24dc04a81eb00c2 0x1842b187d080c3)) (q (w 0x15c4bb85950b3e 0x1ca426280f10a2e 0x139c01084f30672 0x12c25f8017001e) (w 0x25da02bc4c7008e 0xdd415783130b0e 0x1860ce81db03ca 0x26cc50081b717f5))) (q (q (w 0x15f418b83130a82 0x3c39480611662 0x15c030c021033a 0x161c4bb87ac80af) (w 0x7742738ba1134e 0x1f0c112893081e3 0x28fc43041678e5a 0x22d44988c0317f2)) (q (w 0x1dec3b686d082ff 0x5fe49b806702fe 0x1c5439281ad1169 0x25dc2ca817f0e22) (w 0x1534078893702ce 0x131402b823504c6 0x3c27380210e52 0x11c02584bf002e)))) (q (q (q (w 0x54c2a54057898e 0x15ec4ad887f0226 0x161c33a85570f5a 0x98c2e185c70a9a) (w 0x131c262823503ba 0x14bc00784f30672 0x3c6085802101ce 0x115c0618c1f0d85)) (q (w 0xd444e683830b0a 0xadc2b185570cea 0x3c424285810afa 0x13cc19c872d0f86) (w 0x131c023804b001e 0x42c01080e70a5e 0x22f4389405780ae 0xdc5d0854d0186))) (q (q (w 0x18411a81dd04c6 0x12fc05d84e7098a 0x8426380470096 0x7842bd4061801e) (w 0x191c0a340e78afe 0x24dc3f9806f0f86 0x894263872d098a 0x5c025852f0e5a)) (q (w 0x1f4426384bf008e 0x8402b83d900c2 0xf9402686ac81e3 0x13649b872d00ce) (w 0x234c02686750b8d 0x3c42c081dd04c6 0x1f44073855700c2 0xce4262805707b2))))) (q (q (q (q (w 0x3c273802109e6 0x12fc02380170096 0x20a4373404d898e 0x1cb43e185e30f26) (w 0x306c38f4057898e 0x1cb403788d280c3 0x303202bc4c700ae 0x1fb436b87f1107e)) (q (w 0x8f402940f18fd6 0x1c7c3928bc90e4e 0x230c24c871880a7 0x54c3238c0e82a7) (w 0x21c029806701e2 0x131402b810b126e 0x5c025800f09ce 0x13426384bf008e))) (q (q (w 0x30c08987e680a7 0x1e9c3238c1d028a 0x1bc3708825058a 0x17d413c808a80af) (w 0x15c11e8153056e 0x2ec26280f100de 0x9e40f94057897e 0x15c404879f00c2)) (q (w 0x5c00784e7098a 0x12fc02980bb009a 0x42c26380470096 0x1b1c31f872a80af) (w 0x1c7c3928bc90e4e 0x139c262810b00ae 0x2ec0268017001e 0x11c02584bf00a6)))) (q (q (q (w 0x2a1c5ad4047898e 0x11344804057939a 0x15c2c3875d055e 0x840ce800f17aa) (w 0x24c0ff894880af 0x16ac1a585650f5a 0x67422880eb0b22 0x14c02b8021008e)) (q (w 0x21e400784e7009a 0x11c0e780530042 0xc2c396404780a6 0x13602384c7029a) (w 0x218a029c8bf008d 0x15e0a3804b00ba 0x19844428225183a 0xc5459d813d09a2))) (q (q (w 0x13402988d3033a 0x5400783390c5a 0x203c25f8021008e 0x158c0be404d897e) (w 0x1f444bb830b0b3e 0x1ca425f84c7009a 0x8400784f30672 0x1354406404d808e)) (q (w 0x20e442486570b62 0x116438987890bf6 0x21402e802908ae 0x161428b88ad01ca) (w 0x2cc404a88a30b2a 0x131417d855512ee 0x5cc19c862d0e52 0x36c1ec84c702d2)))))) (q (q (q (q (q (w 0x139c00a84bf002e 0x84130804d001e 0x41c3c94029808e 0x6ac455855708fa) (w 0x8b45f1891501a6 0x17410f803f0aea 0x257c396886303f6 0x5a406d840b0052)) (q (w 0x139c026801702e6 0x12fc26384c504c2 0x8400784f30672 0x1b0a014c047002a) (w 0x2f3459d88d30676 0x67418a84c702e6 0x12fc010804702d2 0x1e22026c4bf101e))) (q (q (w 0x1e940318505108a 0x6ac389879b0d56 0x115c1a88353130a 0xef42c2859f08fa) (w 0x151407280590ba6 0xce439481fd0a82 0x5a40ce84f309c6 0x131c26281730812)) (q (w 0x13417d84e70052 0x12fc00b825105ba 0x14e023800f0042 0x16441ca84510711) (w 0x17341a880bf08fa 0x9fc4518a710ab6 0x7640d9803f010a 0x14c116822f03b6)))) (q (q (q (w 0x5a4204804d05f6 0x5c0b982dd04a2 0xce425f84c7098a 0x54010800f09e6) (w 0x1e22026c029008e 0x1f8a029c3e30bee 0x2d202cc8390cae 0x167c2ed80c10186)) (q (w 0x15042e9858700b2 0x1064029805d045e 0x1e7c51080e3032e 0x53409787a70f36) (w 0x1ca4262830b02fa 0x42c01484bf009a 0x3c19c82fb04a2 0x1662638021008e))) (q (q (w 0x1e6c3cf806f00a5 0x134262814d0f4e 0x12c1858029097e 0x11c17d8059008e) (w 0x14c263872c80a7 0x2cec433883480b3 0x24042e381e105f2 0x319a030c2df033a)) (q (w 0x230438540678582 0x20b403084590e62 0x208406287ad00ce 0x1e4c41386e70fe6) (w 0x1340148319098a 0x840298047002a 0x16400784e7097e 0x3e25f8053101e))))) (q (q (q (q (w 0x1e7a010c4bf101d 0x1684148858f084e 0x12fc007819f0042 0xa4423b88a08043) (w 0x16844164029801e 0xbd43d640478b3a 0x442026c00f060e 0x3a029c44508a2)) (q (w 0xa6c029405990b6 0x3c14b800f00b2 0x1342638181012e 0x131c0c04059897e) (w 0x66a030c04d097e 0x23c01a822f03fa 0x1114228841900a6 0xa442c882970536))) (q (q (w 0x16425f8017001e 0x3c14e843500c2 0x134450a87c2806b 0x13449b8021027a) (w 0x14e25f8b3b006a 0x1b3c3ca8a910f55 0x3c02982ff165e 0xd425f804d0042)) (q (w 0x296422288508043 0x842ce80290f5a 0x6b43c94021801e 0xbf43d640299042) (w 0x841868021001e 0x11440874021801e 0x216c010800f04e2 0x9541e6400f801e)))) (q (q (q (w 0x151c45c854e8043 0x1363ba87ec806b 0x14e3c580d50e49 0x2ce202cc8f11825) (w 0x2d1463a40618192 0x2160cf8a1b0a72 0x992043c9270885 0xd242448ca705c6)) (q (w 0x25609d8310811f 0xa5c01c826505be 0x1ef41f187b2812f 0x2fe4cd85c6816b) (w 0x1eb42cc84e7127d 0xc3c04740c18072 0x23e1a28a651136 0x3e422c89d50ef1))) (q (q (w 0xe4007879d139a 0x1de40618b6c818b 0xb6c22c89d50e62 0x2534062840d194e) (w 0x5c0478a5d0de6 0x1e7c389805f0d9e 0xd643cd84c10992 0x3c3ce80c10f4a)) (q (w 0x166449f87a30f32 0x1e52047c0390f5a 0xa145f782351382 0x121c5f6879f0a72) (w 0x329c16d84590912 0x24fc27387990946 0x67c01c87ad0b32 0x3c14b8bb48183))))))))) (q (q (q (q (q (q (q (q (w 0x30401c87ad0b32 0x283c33784fe81b7 0xb6415b85170f2a 0x36c26b86731242) (w 0x1e9427187a30f32 0x1eb42cc893f09ce 0x1d6403040db8072 0x2f5438987790992)) (q (w 0x128c3678bb500be 0xe449f800f0f3a 0xc440ae871280c3 0x5c52e86f3018a) (w 0x1e9c3cf80610912 0x9944e6884109ae 0x1e8c3cc894d01b6 0xe43d68599127e))) (q (q (w 0x1bac0534061811e 0x6b426087131812 0x1764025801711c6 0xb5c20f89990ef2) (w 0x226c4e682b705c2 0x3c3ce80c10daa 0x15141d787a30f32 0x166449f84e70f4a)) (q (w 0x23e01c87ad00c2 0x12e4172801313d1 0x2734206841f0c46 0x16645da829709ce) (w 0x12e418780968027 0x13645da80130862 0x24fc03083af011e 0x3c3d187ad0b32)))) (q (q (q (w 0x9540c440138072 0x16602c824480c3 0x23e2ce8a370a39 0xc204bc8cf0aa5) (w 0x212053c0dd00fe 0x228450d83910aaa 0x1124280408593ca 0x1e943bc80c9035a)) (q (w 0x1e9a060c26b0d9e 0x31633788431822 0x1324389805f0f3d 0x31427f83590f36) (w 0x2ec2aa86cf0f4a 0x8b402580c1002a 0x138c45d81e10a82 0xe4424684290736))) (q (q (w 0x156c36a85171336 0x3c3ce843513ca 0x273429481db0b7e 0x23a40c3808504ca) (w 0xe43d685990026 0x1de44bd87948183 0x1e7445d826b0d9e 0x27342ad86d5001e)) (q (w 0xb5416f8599086a 0x9940608bed13ca 0x4c4748187010a 0x1de2062c0390f5a) (w 0x103c36787a50baa 0x1504116804b018a 0x75c16a8b11034e 0x3045f682b703ba))))) (q (q (q (q (w 0x10d44f2855b0daa 0x273422c800f0f3a 0x23a40c3808504ca 0xe43d685990026) (w 0x1de2060c7ab0027 0x2d3c514867d08fe 0x30428c84fb043a 0x8d4627831a818b)) (q (w 0x13ec3bc85d9057e 0x1e6a06dc0c10a32 0x2d341ac8235187a 0x20dc4e1867b0886) (w 0x30c0d585010cda 0x192c15882af0e72 0x31402580db140e 0xa4453784e30a82))) (q (q (w 0x13dc007879d081a 0x1464207855d0aa2 0x2bec18387950182 0x29ba062c4f70aba) (w 0x3143d284e70522 0x1fa427b855d15f6 0x13dc57d85a10f4e 0x2632062c5550aba)) (q (w 0x1caa06dcb4d114a 0xeaa06ec6c7058a 0x94c57f40e384aa 0x8fc08240e5849a) (w 0x149c46c40eb80ca 0x3e62cc89cc81e3 0x15a082c31d0da1 0x119c4d740579942)))) (q (q (q (w 0xf24334898c820f 0xe5c27187a506b2 0x17b44a685491232 0x30410582110432) (w 0x25fc14b80c48217 0x1e9c0858311033e 0xe425f879d09b2 0x42e2aa80c58eaa)) (q (w 0x15fc2be84bb0769 0x42c4bf88971332 0x1c4c26c8039018a 0x130c38940c58986) (w 0x225c4d6825a8217 0x23a425f85550066 0x26b4073412f89b2 0x18c4a187a681cf))) (q (q (w 0x17ca09dc7a50d56 0x5362738b87036a 0x17f446681790275 0x12d40a6813b8bb6) (w 0x1034073875502ee 0x16642cf83090b9a 0x12fc3ce88e90982 0x5458d84c30216)) (q (w 0x53626c80c5060e 0x54e00a84e708d1 0x14c0b983590235 0x4bc09d84b501aa) (w 0x42c5fa879d02a6 0x53400a8b1b0986 0x1e6c0628307097e 0x12a029c0390982)))))) (q (q (q (q (q (w 0x1dec57a86ad1946 0x50415940c580ba 0x225c30d410b8372 0x12744ec411b8aaa) (w 0x1eac045890b0e1a 0x1e743ca801307c2 0x12fc5fb87130d9e 0x5ac02981710986)) (q (w 0x3e4132405380a6 0x23a420f81388117 0x23a40458038825f 0x137426c805305fe) (w 0xf426e83948277 0xce4590403d8806 0x31208dc4c10236 0x46c09740c593e6))) (q (q (w 0x1364029803905fe 0x157c073411b8986 0x23a408d834b0682 0x136402982ff025e) (w 0x1ffc1b640e78986 0xdd40f285128237 0x65439341418372 0x26cc0fd8465183a)) (q (w 0x189c5cb88391092 0xb4c18e866b0c4a 0xea0a6c0c3056e 0x54e41c8837183a) (w 0x219454b845d11dd 0x20443a782c3009a 0x20943fe87270fae 0x189418e831f1822)))) (q (q (q (w 0x6ac0d8846502a6 0x46c0a0814d055e 0x130c13c88790186 0xd143aa84bf0982) (w 0x5d4178404d874a 0xc7c0c78937048e 0x39c17d813b063a 0x29d4179414d80a6)) (q (w 0x25cc0fd889f00ba 0x59e0ea81b31146 0x14606a80510289 0x59c232815300de) (w 0x189441c88370076 0xd143aa81ab029a 0x16541a0804d0036 0x136417f812f0ba6))) (q (q (w 0x4ec01c83050986 0x39c26084bf00a6 0x6c0288c1c8077 0x30440c7405180de) (w 0x2eb43924167863a 0x14439587270bae 0x189431388391092 0x94c01f417382ce)) (q (w 0x7ec2c3822d01a6 0x5cc02588870d7e 0x1343aa84c10076 0x39c2e985950682) (w 0x136417f812f05f6 0x4ec01c83050986 0x8a01dc4bf00a6 0x59c312883900a2))))) (q (q (q (q (w 0x13401d85a508ca 0x16541a2875511d2 0x4bc17d80e70ba6 0x14c18284d905fe) (w 0x130c25f813b0072 0x1a6c06281448077 0x126c3b1404d8e2a 0x30c5878af5180e)) (q (w 0x3cc43c814108ca 0x1ed426082790236 0x3162618715097e 0x46e1e4849b04d1) (w 0x5061a9894b1569 0x17457a88630095 0x1dec0a0811b02ff 0x1342fe88cd018a))) (q (q (w 0x1ed438a84830dea 0x23a425f84c10076 0x4bc18280390276 0x14c17d84d905fe) (w 0xd1407387550986 0x26244ac403b8ab6 0xdd40d5817502a6 0x26cc0c580f505a6)) (q (w 0x150402580c3015a 0x3cc43c8c2709ce 0x1304261827913e2 0x1c920a9c755097e) (w 0x1cac3938023169e 0x18a441c894700a2 0x2f42011c1670c4a 0x190437841679222)))) (q (q (q (w 0x59c39541899566 0x20e441b81890e4e 0x59c312814c82cf 0x5ec43184e300ba) (w 0x23a4011804b0b4a 0x6c3aa84c10aa2 0xbec07385cd02a6 0x130c26c82ff025e)) (q (w 0x14c09d8039060a 0x234435e4023897e 0x1ffc0f2803d01fe 0x5cc1ee84e51776) (w 0x2954179804b03d6 0x1d5426184bf0316 0x21641f840ff8982 0x79418e803d0c4a))) (q (q (w 0x53626184c1056e 0x76c305803d1311 0x7ac0a683750356 0x21e402580f504ee) (w 0xf626184bf01e6 0x1894431805d02cd 0x24dc0b9831d0096 0x1d54261803d0036)) (q (w 0x130425f80ff06e6 0x218c01f80d2807b 0xe6448d403f83f6 0x26240b9854d05a6) (w 0xf40ba803f0096 0x3dc27184e70b0e 0x225c2ca886906a2 0x12fc26080230ba6))))))) (q (q (q (q (q (q (w 0xc1401c813b11d2 0xbec26c82ff025e 0x39c3aa84c300a6 0x14ac42b40238076) (w 0x201201ec353156a 0x1ab40ba86d1018e 0x17ec475803d08f2 0x1ec42608351009a)) (q (w 0x12fc26c88e90f6a 0x1bd426187150906 0xf602982fb060a 0x2334062811b0ef5) (w 0x12fc3da804d0bfa 0x130c260817f0e2a 0x1bd401e83470282 0x1c543e087bd0906))) (q (q (w 0x39c3aa803b0046 0xbfc17d8305025e 0x23a425f84c10986 0xe409d805309b2) (w 0x110c24e81488047 0x190c31e888511d6 0xf606a87908077 0x8e011830300a5)) (q (w 0xb1437880150de9 0x1e3a01fc6c50582 0xa5c132404d83f6 0x14e30380f90d12) (w 0x2e02062c4e71595 0x127c3b140d39446 0x3d644f8a5481cf 0x2c82029c18700a5)))) (q (q (q (w 0xe207fc555149a 0x2d641a8412f801e 0x543ca413b9546 0x5426080ba8283) (w 0x165a0a4c04b0177 0x1cec0a4814d8102 0x1a8a0a0c0150282 0xe20a4c6b507d6)) (q (w 0x70c1b38153961a 0x26cc1808b9682cf 0x1c0fa80391362 0x243400189070596) (w 0x4b4180865282e7 0xc5dd87e70596 0xe4015890d000a 0x1cb20b9c69f02e6))) (q (q (w 0x5fe00a83050eb6 0x18140a486550119 0x7ac2a0857d1312 0x4b2046c5230096) (w 0x2344d9811302fe 0xc17688790186 0x25440028279189a 0x5400b8173133a)) (q (w 0x59c5dd82971776 0x50426484c1029a 0xd7a046c003000a 0x14dc47983f70a7e) (w 0x7944a88c4d0a76 0x2eec13c808d133a 0x59c0b980390916 0x1324260814d002e))))) (q (q (q (q (w 0x4b2046c005002a 0xf5c2a289b3026e 0x1ffc03b80050006 0x1cf440441498992) (w 0x17c3fe414d901a 0x210c44881050e4e 0x10740a684d50cc2 0x148c0a483d907f6)) (q (w 0x130400b82b7189a 0x545dd82790992 0x23400180050282 0x4160b380390096) (w 0x23408281bd1421 0x4165dd8038811b 0x132458483010259 0x1c1f48003000a))) (q (q (w 0x23448681050596 0x131400980078e06 0x536458862a8293 0xb14367888d002d) (w 0x11aa0b3c0c1056e 0x161c4b189770416 0x281c26783d704e2 0x1c004801516f6)) (q (w 0x15542a58547001e 0x80403a807282e7 0x1cc104876680e7 0x152c5348173052e) (w 0x1c3d685550a8e 0xe40a48003001e 0x5c291873e80e7 0x50426081490cba)))) (q (q (q (w 0x281a0b9c003000a 0x5ca0bfc29704e2 0x5fc57d88e71712 0xf4c1e587d118f6) (w 0x3040b3855500e6 0x1c0a087ad0f46 0xc01c84c1001e 0x1a52039c009000a)) (q (w 0x1e920a0c5b7149e 0x1e9c28b851907e6 0x5020b9c0c100e6 0x31020a0c2c508ce) (w 0x2244190804b046a 0x11842db86951086 0x3c0b3879f0f3a 0x3043ca81730982))) (q (q (w 0x1cc00a80390f4e 0x1cc262808c80e7 0x2b43f340738292 0x276c626808d8162) (w 0x26040d4416784f2 0x21e4058885b02e7 0x151413b82f31102 0x1cc1d083d30326)) (q (w 0x3c0b384e7121e 0x253409c417f84f2 0x2a4092829910f2 0x3c13c890f0f8e) (w 0x17c39540a98016 0x200440686e5024b 0xfc39886da8317 0x62c46f80dd058a)))))) (q (q (q (q (q (w 0x165434385990a46 0x3762b689dc807f 0xdd411e81ab0c15 0x62c0218bd5104e) (w 0x101436186e701ba 0x2ec01f83050e5a 0x7ac2a08bdb0096 0x2c2406180d910b6)) (q (w 0x2a43f389b314aa 0x132400a8c270b2a 0x5fc13c890f0982 0xfe046800f02ce) (w 0x1592021c1af1481 0xd1c1a583711542 0x26a45d1885b0836 0x114021860101e6))) (q (q (w 0x7fc0498219024e 0xce401f819308be 0x243c0b384e702fe 0x1cc13c84c9001e) (w 0xa5c008403f8072 0xad415881b10087 0x23613d890f03e2 0x1cc4d584c10265)) (q (w 0x6740d1803f0026 0xfc13d808d0402 0xfc03987390072 0x24e43c8010811b) (w 0xad415881d70085 0x1eb42a5855d121e 0xfc046873904f6 0xf4c0b9404380e6)))) (q (q (q (w 0xac44d581d7052e 0x139c0218073056a 0x1cc39c827b121e 0x15740494043807e) (w 0x1eb402185491686 0x23439c827b121e 0x10e01c8073007e 0x1e9428b81b91621)) (q (w 0x1b3c2918c0d0282 0x130400780170f3a 0x1e5406080390026 0x2360258015007e) (w 0x151c01a85550f4e 0xfc3d68b430d72 0x24e02183a10072 0x1e7c26487410e25))) (q (q (w 0xe4007879d0982 0xac415b88a88153 0x343d382710a32 0x8d410a85510aaa) (w 0x32940fe822f0a96 0x1e7423080a900fa 0x1e94260800f0f3e 0x1eb41d0809309ce)) (q (w 0x10c01c80c10f46 0x2adc5a6400d807e 0x8cc27182350356 0x1f40fe86b9045e) (w 0x165406e40438a32 0x2b406c85910d9e 0x10c39c80ab0127 0x30400680730aa2))))) (q (q (q (q (w 0x13040548039001e 0x10e00a803f0f2a 0x1e5439c8ac10125 0x24e0608039002a) (w 0x24c05dc3a11449 0x34039804310d2 0x13040548039001e 0x16840084043807e)) (q (w 0x2b42c9859100ea 0x21a405d87391582 0x10c3d389950aaa 0x4c03987a50152) (w 0xe43d687a3001a 0x15a40504011807e 0x15544b8847514d2 0x24a021cb4509ce))) (q (q (w 0x1cc4348a690742 0x44260800f001a 0x316a006c03f0072 0x103404681b1113a) (w 0x10c3d3800d0aba 0x3c00884e7168a 0xe401f87ad0f46 0xc03e8b06801b)) (q (w 0xfe13980388023 0x10e56a81c11861 0x1ce0e180d30565 0x2b7a03ac7051121) (w 0x171a046c6531746 0x3132049c52f1502 0x19dc26940a184e2 0xd6423084408153)))) (q (q (q (w 0xac01288868177 0x37623387ee81a7 0x14443e58525173d 0x8bc1e9854e824f) (w 0x49e12a81268267 0x15d20a0c21117a5 0x5045e341738aee 0x24820a0c1bf045a)) (q (w 0x241a078c05301e2 0x69c01c417f837e 0x1b0403187f08317 0x6564e187f6831f) (w 0x1adc40480eb0fc9 0x17ac3b488070f0a 0x1cac0f68724834b 0x69e36387110e4e))) (q (q (w 0x6be37080c90f19 0x23ea0d9c05f0e21 0xe20dbc35907ca 0x13e411b41bb9622) (w 0x73e2c98038838b 0x1f52023c0470071 0x1c0425b406b80d6 0x7b645d803883a3)) (q (w 0x3aa0f9c0631285 0xf4c48a40eb87ce 0x3144168aa90b9a 0x1401c800d0b22) (w 0x1caa057c0af0162 0x44c0a181ff8992 0x20c0a3872a840b 0x814179420780ba)))))))) (q (q (q (q (q (w 0xc7c14886251072 0x8bc4c082351726 0x80a102c93d0f82 0x2bc45e85df046a) (w 0x81c319872b0bf6 0x17403e80830102 0x24f43e08791040a 0x2a1401c4083801a)) (q (w 0x18cc057c0af0407 0x4764c1811d0102 0x260461e80810331 0x1f7454c8b930422) (w 0x2002102c0af023a 0x30c2628119007a 0x47440b82110106 0x8143ee80af148a))) (q (q (w 0x274c348403d83fe 0x1b043e0882507ce 0x12411a824b0042 0x1f74119822d00e2) (w 0xbcc542803d0fe2 0x17ba024c8171532 0x3c400407191ee 0x9ac3f8807101aa)) (q (w 0x2a641fc872b05e6 0x1b040d58791102e 0xc0e581d51272 0x12601e80491366) (w 0x1c657c8be11279 0x9e116802712e5 0x1b040a283e70ea5 0x8ac41c891d031e)))) (q (q (q (w 0xc7c4128b930c4a 0x9c11a80210422 0x1cac01e87f1102e 0x1c43e08a9905e6) (w 0x260a010ca99102e 0x1fc4c0402780fe 0xf40138b92807b 0x2a64024889f0042)) (q (w 0x8601c87dd05e6 0x20b454c83031725 0x7840dd402783f6 0x9c0108aaf036a) (w 0x2d84046402183f6 0x8c3e140278d16 0x3c00684ca807b 0xc0c0454049807a))) (q (q (w 0x1b441aa87c30f2a 0x116423084630f82 0x1ed401e87b70f72 0x1243bd89d5001e) (w 0x1bd438a803d0f6e 0x1cb201ec00f0f6a 0x6ac3df40498046 0x9e415883750186)) (q (w 0x67c14b893280e3 0x26cc13c81fb0d0e 0xafc15e84708107 0x41bd831d0ca2) (w 0x1044034806d0786 0x110c08d849b0826 0x20e447588cd0c4a 0x1a6c50285fb0bfa))))) (q (q (w 0x1e4c5bb811701aa 0xf43ab87df0e16 0x12401184c1099a 0x8c3f9800f0036) (w 0x13043f940018982 0x20c5fa40698046 0x402480230226 0x20e418898080db)) (q (w 0x1b401181fb17a6 0xadc007800102ce 0x12c03787448117 0x138c03882b70116) (w 0x2084034804902ce 0x1b440184c116ee 0x1eb400780230002 0x18046))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8966153571445081620636),(3,963884132261617799),(6,1695927),(7,1990871),(8,8486434621845811880075),(9,2039994),(10,1581239),(11,15033811097),(12,53337301812014360908795231627752177681),(13,14362787926),(14,1094490171595145262),(15,164713781428663573040849641862955673337890),(16,1116995523670392952),(17,2072801),(19,616567590700032066022876512424),(20,1135033562148757543),(25,139104395952309),(26,124258371403944),(27,100617193595030),(28,242),(29,12359710381037968343054),(30,1094480273171775552),(31,12550840499),(32,1135043461982658740),(33,9150666051479267565703),(35,16443154552),(36,15100788766),(37,1425454),(38,13087760559),(40,86446092128650433069965343),(41,1139547611231650008),(42,76473745663680668939722921),(43,708158225988695854670416125974),(44,34155954870290006558785615),(47,53332152672281),(48,1121528812326477993),(51,36574175471427284128686105),(53,15570853990),(57,74962256293718160435232903),(58,34155733468823776118898735),(65,76169410973670995623608346),(66,1139547611231649973),(67,1616840100485316630),(68,963870386419859607),(71,136905506963637),(72,1121530463137489065),(73,1121528812863619241),(74,995401083248869548),(75,129661463581753731118129226),(76,69520835506153645921394856),(79,1544801198480482329),(80,8966135550998654394514),(82,8966158064598207799434),(83,59848285179034902077702279),(84,4169432588352093814832),(89,76473745654666870870523982),(90,8855365002463449587776),(91,5030631862445970836599073125040158),(92,23878351220449002249248790),(93,103367622153040725921095702),(94,623993417178057513059625566343),(95,75264192587205291147804856),(96,1523832),(98,133606166192275),(101,1040455770481967273),(102,113261778665640),(103,13892960409),(104,76473708517938708203044945),(105,102816082485383),(107,8966162581944348033224),(109,36574175493948582075613232),(110,12618117929805699014681),(112,9298240001318822731949),(113,8892204443023065866409),(114,6641625099887354978334),(115,26297162180454729956638734),(116,7158160953350030549130),(117,34155954825249060334985233),(119,824246153117778006),(120,626472924476831506461273817282),(121,1094477526070583465),(122,73449401720558669591036038),(123,129757540368588),(124,1139547611231617193),(127,1139543212044296398),(130,102816686727303),(131,4464503924087350050841),(132,9334989363281035919438),(133,9039999097833006637206),(134,68915671624570731414888598),(135,100617462104214),(138,932341341542989959),(143,206716307021912),(146,9150296695278270079001),(147,8892371092703496495273),(151,215),(152,1139547609419595854),(153,1017927327051800746),(154,73450139590326567721648266),(156,68915671611059932532818076),(157,8966158076695654531266),(158,1135043455740551257),(160,8523418179786486702250),(164,136903090692231),(166,176485642805336),(169,15503769766),(178,1085497266461343887),(179,1094498968627798199),(185,72846525437937515333279914),(189,1017926778034184361),(191,1040434330609311919),(193,1116998273187889209),(195,1139547611231649965),(196,10552357351061790646286),(197,139104932872374),(198,873790146729820294),(200,873796743799586950),(201,124804368777350),(202,15827743312240104103961),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(208,4401807832231444413006250855481484),(210,4868347825001918953402195382108247),(211,5030631862444421202007187568058398),(212,8412526041763293757582),(215,8855256894083166822423),(217,6715326464903554187289),(219,31133418919791602167889937),(221,15571148966),(226,134702188298408),(227,1035927981531660455),(228,1035923583082487942),(229,1035927981128999046),(230,1035927981531652230),(231,15168323762),(232,594280738954618910552880185391),(233,292759816382890001),(241,9335137994166723264692),(246,139104932741298),(249,100949475365900790123454481),(256,837765199746654346),(257,102815746965651),(265,918831641232777354),(284,8892371099300566302895),(288,9335174029561080250535),(307,1135013214271430671),(308,3210102802481504575502),(310,96218408804491),(315,842273747041968275),(319,837769598330101906),(321,74962366974171607375143080),(329,1040432130579177622),(348,73450766901234358413500550),(360,9298240001318822969516),(373,1441187618644942865),(422,1117025214175879373),(426,1121529912375025817),(427,1589801458478759958),(434,72846377854967832542462128),(437,1035945575865450695),(438,963883583378350214),(450,1035927981531652239),(454,1585320400987488281),(465,113263389532298),(467,8265105211560008229007),(468,1135039051855175727),(472,15168282794),(476,1121528812863496361),(480,10671013966),(494,355820107844632593),(500,12550856883),(502,1026919682631073951),(503,75264229273503114548084790),(508,8412557569709665673355),(512,1094501716869857418),(518,8966144558197707735208),(525,117661972979858),(529,9187564022882530304145),(530,5608458770086332391440),(531,139103456157864),(538,16376553667),(540,126455515504777),(553,1008889887535603799),(557,129757540204718),(559,129756265144459),(564,9003105606937009897652),(576,75264524646614667106132162),(578,9187564043773922443440),(581,1094477526070321287),(600,108202661326189092844003375),(601,74962367014717751138296006),(602,963870386419859479),(629,80273610948675),(632,864776896872423488),(653,1121529911972389045),(654,1121530463943147702),(657,1117015867252736089),(666,8523350641186648252554),(670,1117024664621220008),(690,1135039063399170220),(692,1026919682966642856),(693,188022327369750),(698,8597218666330316988586),(705,111225344855148633803726895),(722,8966158076696191262895),(723,8560329705974331482318),(736,75264192533143952200892568),(740,76171182000697711633096730),(741,5050884557558932928429125058838662),(744,8855446079355061403737),(748,8486322025807343861928),(751,3449143),(753,1135039060378001455),(754,3547439),(757,1080987069696835665),(759,1288072926217814033),(760,3547417),(761,614090803558139187331616596134),(764,1135024764042879065),(767,8560329705972183711912),(773,292760367212609574),(774,3481903),(784,3547447),(790,1121528811387101353),(792,132506319446221),(794,39881383643388025501506792008601681967),(796,9150666047630171045977),(805,116010826260627),(809,1026919682631073959),(815,16309305525),(817,175929981149209),(818,828762947891486873),(824,1135039062660833419),(828,1099011914909532372),(831,4169450606599229603919),(832,4169432588351825109009),(833,1135039062660833455),(835,76169411027718040785748122),(843,7896134288640320413774),(844,1896081970556502072),(845,1288077325875011613),(846,1139544311555645621),(848,10552551026186195820558),(850,102816283877515),(856,133605831123122),(860,124258706907275),(863,129757540212911),(869,11437373169657520111641),(874,9187505488733100589209),(878,810742502202212376),(881,932341891634372743),(886,9187573055923462873301),(892,1022417731398590602),(913,4169432588352093806640),(920,436897544447172630),(924,102264380407942),(927,72846488431799447537066040),(931,963869287847886934),(933,3383607),(934,12282405043),(938,16107970638),(943,100617461899414),(946,12618117929806504124441),(951,626472924476854022259514900667),(953,101167352160422),(961,11142342363015744405542),(1000,139104395853993),(1011,1094477526070411414),(1019,12618009843414642122777),(1034,12953305118),(1037,175938773450808),(1049,12322934001327489499206),(1051,3383655),(1052,3383583),(1053,1099001466326876243),(1054,9150621011627119288416),(1057,3547457),(1060,3449209),(1065,299616552525258935523852427281),(1066,96722330359095831046922296),(1067,133606233923782),(1068,3383599),(1069,16309174453),(1073,102816082632846),(1076,1933507),(1077,3579060207452397428761),(1079,3088743),(1080,1094475876803010707),(1081,12987642858153393791056),(1082,3481959),(1084,100617260703894),(1085,3579064711049407315990),(1086,74962256293719262832951494),(1090,3547423),(1091,102816082608270),(1092,11142297321521979711530),(1096,1441214007528063023),(1098,1734183115005848895502),(1103,8965991420966902775942),(1104,139104932790453),(1107,1121529912375042229),(1113,139104396050640),(1115,73449143448125039587704966),(1122,3514721),(1123,8855401009271242760281),(1124,96218407903247),(1126,3481935),(1127,3514703),(1131,138548264124550),(1133,1585333595798208599),(1136,1085495067505189009),(1137,11678245017),(1138,2810167),(1139,72846193220876314833387662),(1141,3449175),(1144,3383639),(1146,3209985700644520189978),(1149,3579064714900986707990),(1150,29319845722928921377816598),(1151,3514655),(1152,9187573042176412975271),(1153,9150593972441799458873),(1154,932341891634380959),(1155,102816686727334),(1156,138550546104488),(1161,102816149790886),(1162,129755929600175),(1164,133606502359210),(1165,292760367212576782),(1169,1121523865061089449),(1170,1085494517078286505),(1172,7084369463005371957271),(1173,11437787536557365993494),(1177,73450729886136926427529384),(1179,1116998272919207993),(1183,134156727894237),(1184,124257364730029),(1186,132505715417264),(1187,3481969),(1189,74962367014717751138255046),(1190,1654957),(1191,1080987070167130256),(1193,188030850195478),(1194,9150670557827942711496),(1201,8892357580805304344770),(1203,13208332681418425950255),(1206,15167774859),(1208,139104396001450),(1209,102816149790862),(1210,1008923976758403161),(1211,139104597450972),(1213,391848905400533017),(1214,67707483638682556216574095),(1216,11745468558),(1219,1135030265761964121),(1222,13208413754460270772294),(1224,1085494518957596873),(1225,3449191),(1226,9335169526511208620205),(1230,1116998273120706712),(1232,13872496542762007986201),(1233,31435871654542306642878486),(1234,10551893420373029634070),(1237,8486326530506415587462),(1239,3247018815222519644185),(1240,1094477526070509718),(1241,1094477526070542490),(1242,139104060383445),(1243,1017924578943811722),(1244,8486186851289478258712),(1247,616564265157791339876579729574),(1248,436899747295928368),(1249,3514711),(1252,1585320401323089945),(1254,136905573990569),(1255,1121528812326625449),(1258,3579064714899308666909),(1260,1288077324264357913),(1261,1094498968359362743),(1263,134156727935186),(1269,1085497266461343889),(1271,842273192386732086),(1274,1121523315976634537),(1275,1117015867253014617),(1276,3579064711052628934726),(1278,1085494517749383337),(1279,292764764185247766),(1280,1022419930287661190),(1282,3247018808627060531226),(1285,1035925232752582790),(1287,29058670648),(1291,4169401058206027432006),(1301,1116992773347090489),(1303,1008925627905581208),(1304,1288077325875011610),(1306,35364769950886800243834932),(1309,1040455772629491847),(1310,9298253519815964197066),(1313,12618009843415447429145),(1319,1950120765420929071),(1322,102816284008602),(1323,1288059732078338073),(1324,1121529911972421813),(1325,1661890389269217327),(1331,76171477315283916290687186),(1332,133606502359242),(1333,102265252945936),(1337,1585329197751664719),(1339,127008761258150),(1343,9335137994166119268546),(1347,9187577558973266985127),(1348,1121529912039489715),(1349,133606166577322),(1352,544988887400325145),(1354,67707483715253095864959119),(1358,133605831155925),(1362,1085463729074946190),(1363,119311374639250),(1364,8486322025257252274310),(1365,124258639757450),(1366,1121529913046163637),(1370,8486466157489234174016),(1372,571996609764109550677930729494),(1373,963876435344416913),(1377,8966135548799832473746),(1380,8523413684433464967302),(1385,138554573078698),(1386,127008760782983),(1387,1117025214175510701),(1395,12617969311018801094687),(1396,31132238179530654429159446),(1397,132506319167658),(1406,8412526042313250930856),(1409,824256600088977543),(1410,76171477315281164759933111),(1412,102816283992218),(1413,8523413693231168536710),(1416,133606233923750),(1417,101716571013289),(1419,121510397894802),(1420,139104597278893),(1421,133603750527158),(1422,139103389049005),(1423,139103388950701),(1425,8597191663976556691608),(1426,138548934877277),(1429,72846340947976033335263408),(1432,139104396050608),(1433,9298276039463032750258),(1435,124258371461295),(1437,138553498763357),(1438,102816753770665),(1439,1040455770549117063),(1440,96768768532615),(1442,1139544311891157173),(1444,128106460790951),(1448,1135020358949396495),(1450,29058670640),(1454,571996609764109550677863374870),(1455,1121529913381609641),(1458,7896161342680993431751),(1461,114912791191690),(1464,1876174),(1467,1135033563759697991),(1471,1094475325906346131),(1472,9150666051479267508390),(1473,1135043460975173737),(1479,1135039062660710570),(1483,711654513434615946),(1488,73450729886136926427553966),(1489,124806650757288),(1491,2066283055127776673814),(1493,136903694680245),(1496,138553633120426),(1510,106115422732318),(1511,1040437629345456297),(1513,1022418831984132266),(1516,824254950418882710),(1517,1026919682631098536),(1526,1139547611231748280),(1538,1085495067438088337),(1539,12322780866295170981919),(1540,11437373169657520111647),(1544,175929444278319),(1547,121509793718447),(1548,1121523315305357481),(1553,138555110088899),(1555,1099011913835569335),(1557,8855473083357954695207),(1569,1121530463808970936),(1570,1121530462734844057),(1573,132505044361386),(1574,1094498968627724434),(1575,1445717610041507888),(1578,963885233048445062),(1582,1693488165703065656),(1587,36574175471427284128694297),(1594,1139547611231740086),(1597,139104395854000),(1600,8966158068998334627974),(1606,842269349196734606),(1607,175929981149239),(1615,132506319282349),(1622,9335174031210079502548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083882 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c00781670f59 0x3da034c00109ce 0x106c021834b0aee 0x31345618b111512) (w 0x3c0028b3f0382 0x15dc117404389ce 0x7f44b6887d01ee 0x19e40cd83470696)) (q (w 0x2dc4141829504ea 0x32045a481b509ce 0x12cc168406d801e 0x1eb2038c4e716e2) (w 0x1494206408b8046 0x139c007865f193e 0x18341d48222811b 0x14420085fd03d6))) (q (q (w 0x3c3aa867100de 0x169402584e70046 0x27f2028c4c116e2 0x2c442d380af83aa) (w 0x14464f808d081a 0x2dc4007808b0cbe 0x403484e70982 0x5a000c03d0092)) (q (w 0x9340d4400f874e 0xbdc000404984a6 0x277a028c4c30602 0xe2034ca670b46) (w 0x32436b41179232 0x23a08cc8e30782 0x9d401c411b89ce 0x63e2ce8038823b)))) (q (q (q (w 0xe20d4c5a10071 0x163401c41ff8b1e 0x81e2c88038840b 0xe2104c4e70071) (w 0x166401c421b913e 0x88e20a8038843f 0xe2112c4170071 0x166c01c422b8832)) (q (w 0x90e13e8038846f 0xe2122c9010071 0x26c401c424993b6 0x94e28d80388497) (w 0xe212dca670071 0x215c01c425d8dda 0x996438803884c7 0xe200ec01d0071))) (q (q (w 0x29a401c426f8d62 0x9ce3b7803884e3 0xe213ac6790071 0x24cc01c4279914e) (w 0x9f64a5803884f7 0xe2140ca9d0071 0x28f401c42858a3a 0xa2e55680388513)) (q (w 0xe214dcb050071 0x35c01c42ad9666 0xad65d0803881af 0xe215dcc230071) (w 0x2fb401c42c3984e 0xb3652c8038858f 0xe2167cac30071 0x2d1401c42d18d3a))))) (q (q (q (q (w 0xb66626803885a7 0xe2170cc750071 0x2d7c01c42e59516 0x4d609a803885cf) (w 0xe2174c4690071 0xae401c42f18cbe 0xc1e4ef80388573 0xe2184cb1b0071)) (q (w 0x15401c430b9512 0xc364d9803880ab 0xe2187c40d0071 0x10d401c4313995a) (w 0xc8e20080388637 0xe2192c5a50071 0x24fc01c432790b6 0xcee45b8038866b))) (q (q (w 0xe219ec7e70071 0x61c01c43418916 0x2960528038830f 0xe2047c08f0071) (w 0xa0c01c4085810a 0x42e08580388507 0xe207cc0f90071 0x28401c40f381e6)) (q (w 0x31606280388143 0xe209dc13b0071 0x3d401c405380a6 0x59e0b3803881eb) (w 0xe21a4cb7f0071 0x3c401c435b9902 0x9e013803881e3 0xe21aac3550071)))) (q (q (q (w 0x10c01c403d807a 0x1b603680388087 0xe2038c0710071 0x401c408d811a) (w 0x14602880388003 0xe2034c0690071 0xafc06040398236 0x7f4554411b8ef2)) (q (w 0x1e4a03dc00300f6 0x1a0c2ff41fd85f6 0xd8e104868286bf 0x1e7c4ba89d50e25) (w 0xd9e14f801b0de6 0xdbe608823d189d 0x1c421b8c34701ad 0x14f403543738992))) (q (q (w 0x53c552406b867e 0x704119433f83de 0x1a5c3f2437580fe 0xdee21286b686f3) (w 0x13e4279812f04e9 0x261c416434f869e 0xf5c260894e86ff 0x150c2e987ac8703)) (q (w 0x130400b811501a6 0xb401580890702 0x2c5c00680fb004a 0xe06056841b085a) (w 0x25dc3d680d3002d 0x10b400680fb0112 0x2c5c1c084c10836 0xa4413740d3815a)))))) (q (q (q (q (q (w 0x151404d83d68523 0x5d400b80490522 0x5c5a08115069e 0x9420d80d302ea) (w 0x3ec044802b005a 0x96262800d015a 0x20843e18ae90dcd 0x92015c5e30f26)) (q (w 0xd3c1a840258992 0x26e1a7825a8113 0x1b52056c34f14fd 0xd3c24040d3869e) (w 0x4561a7827c81f7 0x2caa0bac34f12c5 0xd3c57e425b869e 0x4361a7810c84fb))) (q (q (w 0x2f6a09cc34f0271 0xd3c1f64291869e 0xe061a788e686a3 0xfe2187c34f061d) (w 0xd3c1924389869e 0xe3e1a78568864b 0x194a059c34f0165 0xd3c2e54395869e)) (q (w 0x2fe1a780be8733 0x4ea0f1c34f03c5 0xd3c078413b869e 0x2361a7808c81e3) (w 0x1a2024c34f0091 0xd3c0134069869e 0x1f2406a8952804f 0x260417e8394869f)))) (q (q (q (w 0x1b4a1cdc88710c6 0x1bdc1cd80cf00be 0x9a434d805d0f2e 0x1934442832f0656) (w 0x13143e480d50ad6 0xe7e09784ca8737 0xe6e3e6839b027e 0xe6c1d2c0230fbd)) (q (w 0xe9e63d87de8737 0xea61cd84c90e2d 0xd442d380af0375 0x1c5c1d482f1011a) (w 0x4bc1048c9f0736 0xc843d740af8f2e 0x1e5a1cdc23504ae 0x9a41d4c05d110e))) (q (q (w 0xeae0d5832f0656 0x254c32686211812 0x1f24264871701aa 0x145c47086ae875b) (w 0xf0c27f806307b2 0x192446688750792 0xcb419580d512a6 0x2bc3e987c90662)) (q (w 0xea60d583a880c7 0x188446682a70792 0xcac4a9864d0c92 0xea428243af865a) (w 0x192446688750792 0xea6198832d0656 0x1f6c1aa80610701 0xca40af87cd08c2))))) (q (q (q (q (w 0x22cc3ef415f88b2 0x18f44c984ff0a2e 0xcb40af805d0792 0xcbc1d4843d0662) (w 0x2cc43ef415f8656 0x264c27f85170736 0xf0c321863d1086 0x324369815f07b2)) (q (w 0x1f140318717075e 0xcb419587c9075a 0x4bc05787d30662 0x2cc64787da80c7) (w 0x210c19483bf1896 0x1e5c3ef82fb0f5e 0xcac19885050cde 0x1f4c0318761035a))) (q (q (w 0x1f4421340b3815e 0x2cc3e283c307b2 0x19b4467832d12e2 0x6b428287df0f2e) (w 0x18c3b0832b0662 0x1aba059c0af0fa6 0x1ebc3e2823b13d6 0x31ec1ec82fb0786)) (q (w 0x2cc0f58221046a 0x233c3cb87df0aaa 0x1414337866d0bca 0xcac0318761035a) (w 0x2bc3e98331065a 0x1ebc11d86ae80c7 0x8d42aa82fb13d6 0x19bc2f288890fbe)))) (q (q (q (w 0xcc419581ad0a0a 0x1f22059c0af0fa6 0x17438b8269098a 0xcbc1958973120a) (w 0x34c2e3415f83f6 0x7ec62583290443 0x22411b85c484d3 0x1b4c06982690a5a)) (q (w 0x1ebc15f82bd0fb6 0x34e625815f04ae 0xca4059876103f6 0x1b4a059c063056e) (w 0xafc15e87db0442 0x15ec12b85570f5e 0x18c15b83290b02 0x31141f287cc82bf))) (q (q (w 0xa741e187db0da6 0x2e8c46782bf057a 0x1afc33687af0d5e 0x93c12b825504b2) (w 0x145c2ba817309fe 0xa7c198832d0656 0x7ec05787d3056e 0xa84097895282e7)) (q (w 0xf0c31e89930a0a 0xea40b9815f07b2 0x18c198832d0656 0xe9a0afc0af0fa6) (w 0x22241e1823507b2 0x19bc33685e5119e 0x57c3b081ad0a0a 0xcb419580b30f8a))))))) (q (q (q (q (q (q (w 0x2ce05787d30662 0x1b4c15e81610f5d 0x19438b86af02b6 0x233c19683c9180e) (w 0x1d840d685050cda 0x2bc3e9832b0662 0x33c25a895282e7 0x5cc3e284c9025e)) (q (w 0x6b4282866d1386 0xa7c198832b0ec2 0x2be03180af0fa6 0x2bc0af80d30f89) (w 0xadc19480b303d6 0x259a031c79700c6 0x1f7a057c3310656 0x19ba059c29f05c2))) (q (q (w 0x2cc3e980af16aa 0x18c3eb87af047a 0x293c33740af8ec2 0x1f5c198832b131a) (w 0x45a059c2bf00c6 0x16542a881ff05de 0x18c3eb85b30ade 0x7fa067c2090fb6)) (q (w 0x9ac08b8b8f0b9a 0x6743c182a303d6 0x145c0dd85ff0356 0x1d2c4248947019e) (w 0x1894313862910b2 0x2cc3e982090642 0xa7c05787db057e 0x18c3eb87af047a)))) (q (q (q (w 0x7d414840af8ec2 0x14a42b78551022e 0x2ce104828b0a2e 0x1e5c05782fb0fbd) (w 0x21d41d58504815f 0x132438b834f0c92 0xcc419584c50f92 0x1c5a067c7d3015e)) (q (w 0xf9c357834f02c6 0x270c41983c30f9a 0x1f5c196832b119e 0x4bc06787c500c6) (w 0x13ac09480f481a7 0xd3c38b807b00fe 0x1741e4863d11d6 0xa7c194832d110e))) (q (q (w 0x1e5c06787c5015e 0x19b428281ab025e 0x1f4c195833101a6 0x32c1ca8b80819f) (w 0x7ec17082d1163a 0x1e5c065c20906c6 0x33c0578063053e 0x2be12a823080c7)) (q (w 0x21e2067cbd30535 0xbfc5d186a50df2 0xfa418181670996 0x18c3be800d0f2e) (w 0x18e09783a50fbe 0x51a069ca01062d 0x210c44283211192 0x1341248ac8828f))))) (q (q (q (q (w 0xce400483370666 0x714028827e8013 0x2344db415f852a 0xd1c1a581150746) (w 0x4bc16c815f04ea 0x98c0ed82090982 0x140a981c10386 0x57c16c41158006)) (q (w 0x82408a8285097e 0x70c002826303b6 0xc2c036411582a6 0xc2410482cf05b2) (w 0x9bc1b2807082bf 0x334114811d0072 0x57c00580a51556 0x130401183250612))) (q (q (w 0x824564812f09be 0x4540a9826303b6 0x2aac2a1845a80e3 0x2960978167136e) (w 0xd41ca804f1761 0x8c052800b0142 0x76c104812f0982 0x54c03881bf04c6)) (q (w 0x2fc2ae809a806b 0x45c0dc82ab038a 0x8241d8808914ee 0x27d4013835e80e3) (w 0x1c416780230136 0x9d400582d90836 0xe0c1c383610746 0x4ec172808906ba)))) (q (q (q (w 0xd419982090762 0x9740788ad2804f 0xd419983b10276 0x35a038c209004e) (w 0x14f4017818d0742 0x8242b2819d1702 0xc1b640a58666 0xb9411184c10746)) (q (w 0x9c1a380350762 0x4bc1b640bf8412 0x45c57584c1017a 0x9c1a380350762) (w 0x1c405f80690412 0x2f409780a4817b 0xd41d882e5022e 0x1c41048027068e))) (q (q (w 0x2c26083a2804f 0x8241d882e5004e 0x111c5b240278046 0xd741ce808880e3) (w 0x16e406b40a58666 0x1c4102809b097e 0x1c601180350412 0xb42dd82b304fd)) (q (w 0x1440e78005005e 0x9d45b2836d01ae 0x23c4fa84bf061e 0xb603880350412) (w 0xab41b4822b0335 0xb404d853516ca 0x82405280f7068a 0x13c01180350666)))))) (q (q (q (q (q (w 0x3da027c02704e2 0x824027834b0982 0x23411889b6809f 0xc56a802f0aee) (w 0xd4097836d01ae 0xd2c14484c1068e 0x9c02785430046 0x4bc5b2402f8412)) (q (w 0x8c01a802d0136 0x2c100402d805e 0x7142ff82d902ce 0x96c13a81d50452) (w 0x29dc1c383610512 0xd41998209068a 0x13c10785430046 0xb2013c02f004e))) (q (q (w 0x2ba013c0270982 0x341cf402d836a 0xd615e80b8805f 0x8ec17580fd0031) (w 0x1f0c40c86c3030a 0x1c2c00687f3002a 0x203a00cc063101e 0x99c113404f89a2)) (q (w 0x218c0e54071835a 0x8bc0e3408d910e 0x16c109819d041a 0x4cc0f8827c80b7) (w 0x26e17382090072 0x6ea052c2250111 0x3ec04940af8a52 0xda05cc52f09be)))) (q (q (q (w 0x54407a403781be 0x4c026808d017b 0x171c244836b014e 0x77c0f0803704da) (w 0x1324171812f03aa 0x63201bc01705ce 0x7ec03f81510406 0x23602689731226)) (q (w 0xdc173807b0026 0x6c43324037802e 0xde1718017006e 0x29e00b88630025) (w 0x2cdc05fc0d301e9 0x4c0ce819f009a 0x195c22c804e81a7 0x6244898839048a))) (q (q (w 0x6c0b483151676 0x67c0698015102a 0x20402e82e3033a 0x29c1e9812f00fa) (w 0x13e00b8037073e 0x13c12089130025 0xb8c05383cf00c2 0x5c1738037073e)) (q (w 0x20403e80be809f 0x4c02688630d06 0x13c12a825100aa 0x5c01b839f05ce) (w 0x201bc19d033e 0xdc261817702d6 0x6e44df8512806f 0x1b0a026c52905aa))))) (q (q (q (q (w 0x17f446681f302de 0x31c05c8057104e 0x20843f088030fe6 0xdc00986e70e5a) (w 0x9c09784c10046 0x1e4a027c4c30002 0x2084361882701d6 0xc54122891280af)) (q (w 0x67c128817109ba 0x18616f8023033a 0x273c01180570ea9 0x5e400d80610096) (w 0x137c013804f002a 0xd0c246404f825e 0x9841dc89450c5a 0x5f417c81d080c3))) (q (q (w 0x2ddc47e40a7802a 0x5640d285eb1676 0x4bc00d80a70992 0xc205cc21d002a) (w 0x6442a5807707a2 0xc5422f82ef0486 0x5840b68abb073e 0x540ce819f025e)) (q (w 0x1a04361403190d2 0x12d40d784c9034a 0x145c0f380310172 0x10cc2e18a87040e) (w 0x116416f801b0852 0x1594434813b002a 0x18410e8a2f033a 0xc60978037009e)))) (q (q (q (w 0x58402bc0570fe5 0x68203bc0150992 0x12d405c816d00b6 0x7341c2800300ee) (w 0x12341c8839303d2 0x1594434813b0062 0x6c0ce8459145e 0xdc0278061002a)) (q (w 0xc616f821d025e 0x16e373805f101d 0x5840b68315179a 0x1c8a05fc19d033e) (w 0x8fc0d283791676 0x17441bd84c902b2 0x6c05f80b9014e 0x13c030821d002a))) (q (q (w 0x12d2053c12f006e 0x171c28b80a700ee 0x6c16f80311832 0xdc0278061002a) (w 0x16c40a4031825e 0x97c05780570992 0x5400d803103aa 0x4bc01b804f00c2)) (q (w 0xc417d80128063 0x53c4be839e8063 0x12c009886305f2 0xc602780370062) (w 0x15e09782810625 0x1dec27883571391 0x1863db86d11252 0x1d2c151897b1371)))))))) (q (q (q (q (q (q (q (w 0x134203bc31d0c4a 0x231403b878513de 0xc14030831d0c56 0x2c4c00d801d0026) (w 0x116401882b705aa 0x28bc10f831b0276 0xd1c0978037009e 0x9ac02b89b50a82)) (q (w 0x18607c842903da 0xdbc370897b07dd 0x1de28b819d033e 0x13c433f84c90c69) (w 0x1dc3db87bd007a 0x4c18283e90036 0x9ac2a884590062 0x74163851703da))) (q (q (w 0x1540308241045a 0x13c51780ad0276 0x87c18d812f006e 0x10a402b89b50a82) (w 0x42200ec34701f2 0x187426488750962 0x6bc02f82a70e4e 0x202440e8c2b0f1a)) (q (w 0x9ac0f640618dc2 0x1d2c21f82a5081e 0x12c408c407791e2 0x12d406484c90dbe) (w 0x874097801b00ee 0xdcc3c040a7906e 0x1e14366858300be 0x18943148947014e)))) (q (q (q (w 0x4c13985511122 0x1352053c12f0036 0x1c5432b84c9016a 0x24a43bd805f00ee) (w 0x18405387b70da2 0x186097801b09c6 0x2cf42a080950ba5 0xb54030804b1626)) (q (w 0xe2c1c882c7056e 0x4ec02a801d091a 0x28bc18d8057015a 0x4bc07c821f08b2) (w 0x13c01b819d033e 0x324015401d8062 0x2cf402586e70f26 0xc400e801b0026))) (q (q (w 0x28bc2de831b0276 0xae0978037009e 0x1b9c01486cb0f25 0x1504116804b00ab) (w 0xa1409d802b0afa 0x6c01b804f145e 0x79415b801d025e 0x16f418d81dd03ae)) (q (w 0x7440d402b8e96 0xac31282b70062 0x4bc517813a8057 0xdc027801d0fc2) (w 0xf8c21188268063 0x2ddc0db886b0d86 0x17c39684c90fe6 0x1b9c06480311042))))) (q (q (q (q (w 0xac3c9880f0fc2 0x13c01b812f0036 0x285a015c459003a 0x4a018c0590936) (w 0x14bc24280e3056a 0x1fcc5bb8031104e 0x116402f872d0992 0x13c407802b05aa)) (q (w 0x208401b86e70fc2 0x15e00e812f1006 0x1661f486a50269 0x52415780ab0731) (w 0x2440dc810b0992 0x743f08057009a 0x4bc01b804f145e 0x162015c02b05aa))) (q (q (w 0x4a026c265025e 0x67416a8245120e 0x2bc5bb40578056 0xf640ba81d710d6) (w 0x8dc29780930b8e 0x27d202cc7e1139a 0xf8c4358b770412 0x13243f98059104e)) (q (w 0x1b9c3c9805b0e5a 0x15c097801b101e 0xdc027801d0056 0x2ddc04f80dc803b) (w 0x28d2015c82d0dce 0xde03184a7094a 0x7401582090559 0xbf410d8b09019a)))) (q (q (q (w 0x238c26388030f5a 0x2c002821d0fc2 0x1fda002c7930242 0x3f45bb805511ca) (w 0x9ac4bd400b853e 0xae104880305b2 0x31412180050d0d 0x2c10482f10056)) (q (w 0x16c39687ad0992 0xa7c07e84cd1006 0xab2002c2bd0632 0x222005c82d1256) (w 0x8dc29381f50762 0x7414285ff019a 0xd4c0ca402b8412 0x20b40058b5d0c3e))) (q (q (w 0x1f8410482f10056 0x874064829f0f5a 0x16c39685f90992 0x13e07e84cd1006) (w 0x9ac27186a51555 0x1c415484b103d6 0x19242f2862110ea 0x2ddc01487f70c9a)) (q (w 0x13243f9804f1042 0x16c39680050f86 0xa7c3d680fd099a 0x203c002c8030192) (w 0x24244a080510eee 0x1eb4178800b003a 0x2f2005c8030192 0x6ac443804f80fe)))))) (q (q (q (q (q (w 0x1fdc32488750a0a 0x12c264807b16ee 0x1f8402f80050e5a 0x208414f87ad1006) (w 0x1f0c15e814680a3 0x1c2c36181ab02da 0x21d452b85ef0a0a 0x1563268649110a)) (q (w 0x264127824d0b91 0x20b4166801d1212 0x374207849d0936 0xa7c3d680550886) (w 0x2ddc3f988210192 0x1f0c44286a080ab 0x1bc25880350cde 0x1fcc02a87770052))) (q (q (w 0x203c26184c10e5a 0xa7c00584e300a2 0xa641088030192 0x1fcc02a84b10eed) (w 0x130c26088750e5a 0x2084014880f0c3a 0x200c271820900a2 0xf4c0bd4029825e)) (q (w 0x2cdc4a0830f10c6 0x110a01ac12f05e2 0x1fcc5bb89a5093a 0x130c26080270e5a) (w 0xd43bb8005101e 0x2c30f88ff1386 0x4bc40180c90052 0x126c07340058f5a)))) (q (q (q (w 0x2e037803b0792 0x8240dd8c5d03fd 0xa94153826b0356 0x43a013c5df1092) (w 0x3fc01940298e9a 0xc3c5e98baa8077 0x1ec04681fb0422 0x146263801d006a)) (q (w 0x304028814b0041 0x131c00d846108b2 0x6a4183402189f6 0x1b41b8405180d2) (w 0xa0c02381ff04ea 0xd40218b0b036a 0x11843ee84c90412 0x118440f84c70036))) (q (q (w 0x11e01084c70036 0xe411c80e106a1 0x7426482e10412 0xd44108809880ab) (w 0x15436f835500af 0x118c0108047003a 0x131c00d84c908b2 0x132400e80568043)) (q (w 0x20ec043404780aa 0x145c064828f09fe 0x170436d84e30b8a 0x1e141aa808f031e) (w 0x74263801b0986 0x1544038359008e 0x11e263801b0986 0x165460b85d306fd))))) (q (q (q (q (w 0x20dc34685b30f3e 0x201c406883d131a 0x130c0ad852280af 0xd43cf4059898e) (w 0x7ec3cf405b8986 0x255431c40618986 0x2dac1d1834500ae 0x15e26484c3098e)) (q (w 0xd6402b80610a95 0x36a02bc4c3100e 0xdfc2aa8639048e 0x201c1ac80570aa2) (w 0x16c271820900f6 0x203448180590d6e 0x843db8459008e 0x86263801b0986))) (q (q (w 0x145c023c01d0b81 0xaf440383591346 0x1e1436d80c90f6e 0x15e263801b0986) (w 0x148440480b30181 0x16415e8a5a80b3 0x17042908809047a 0x1edc36d8057003a)) (q (w 0x114c02584590f0a 0x8447185230036 0x1b9a02bc4c70986 0xf8c05484a300a6) (w 0x109c0c54059847a 0x231c29780c10dce 0x114c22c851700b2 0x6c23184c30a46)))) (q (q (q (w 0x118c3688047098e 0x12c471852300ae 0x6c26184590042 0x13243f94021898e) (w 0x1fc42648131008f 0x843f284610992 0x6c26184c908b2 0x85408b4021898e)) (q (w 0xc3a02bc09b03e2 0x16e17e80598602 0x76c4834061825e 0x78a034c2d51246) (w 0x6fc1a4403b8076 0x1344143803680db 0xddc42486570b6a 0x21ec47a85fb1072))) (q (q (w 0x1c606a8a31140a 0xc3200fc063003d 0x130c0004063826e 0x1de09782b88003) (w 0x94c165864b154d 0xb54484407b84f2 0x70c5008000810f 0x1eb419e824b002a)) (q (w 0x20dc5c185008113 0xc7456b8625104e 0xadc00a87c30422 0x236410829b09c6) (w 0x103c25f81071005 0xb2414c86e7040e 0xfa4044808d1212 0x75c0d5829b105a))))))) (q (q (q (q (q (q (w 0x1eb419e81130496 0x23609788028113 0x4f4103840f135e 0xfa416482990dce) (w 0x25cc00b408f8f5a 0x189441c814500ba 0xbb44848211063a 0xadc00a87c3011e)) (q (w 0xcf4089824b03ae 0x6202ec4cd0f5a 0xadc00a899d02b6 0x235c0de804b0246) (w 0xfa4352833d0252 0xa5c48440198496 0x75c02e872d0032 0x6626687ad0496))) (q (q (w 0x2245bb80c30015 0x1fcc097839f1006 0x1eb414d8209001a 0x44c041400b827e) (w 0x12c0fd8a55019e 0xfa400a813f0016 0x203a005c2b70f5a 0x1a9437c80190986)) (q (w 0xfa414d800b0e5a 0x21cc407400b8f5a 0x6604e83d902c6 0x1b0c11d80651235) (w 0x12c21c81ab0032 0x3b43f989730496 0x4a446b81490682 0x543e183e90d4a)))) (q (q (q (w 0x23200cc063061a 0x231400c872d13b2 0x45c312862b1072 0x8641088113063a) (w 0x543e181f5061a 0x5245a84019842e 0x30c41c89ab028a 0x2c18e89ff0c4a)) (q (w 0x1f0c1f4827b056e 0x44c08b804b002a 0xc0410582190d0e 0x541f481a3033a) (w 0x94000839e80bb 0x242414e82fd040e 0x5448382b10372 0xa5c043406587d2))) (q (q (w 0x30143f940838016 0x182c44a85e300de 0xc5c361806303d6 0x30c0cf81db03a6) (w 0x1940d581c91416 0x20c48381050562 0x543e183e900ba 0x25ca02ec04b027e)) (q (w 0x20e4312831f046a 0x44c46b8143008a 0x30c0fd830d04ee 0x1f0c1f481050562) (w 0x1b9a022c05d002a 0xb5c16a89090032 0x2e15b800b0596 0x2c945484019808a))))) (q (q (q (q (w 0xa7413d8c43105a 0x58c343880f033e 0xf742f186c302ae 0x7ac0fc804b0c16) (w 0x37c09586e705e6 0x41415881ab11ae 0x11c0058265120e 0x1f0c1f480190e5a)) (q (w 0x663d6800b802a 0x2a000c16b0001 0x382005c08b0046 0x1241184045963e) (w 0x8cc0ee838e808f 0x23141c640498462 0x87c291405d87b2 0x4bc36d85f9025e))) (q (q (w 0x228458c86dc80c7 0x4c2914065939a 0x109c19a406f825e 0x2734032806f0107) (w 0x1b6c2fc806308b2 0x20a031c12f0a46 0x1d1c0c38065843e 0x6c3ce806904f2)) (q (w 0x116429185f9025e 0x18e0318463025e 0x1bc407806500a5 0x18c2918459003a) (w 0xa5c5d54053825e 0x196011808c80c7 0x8c034c0050f25 0x14c005c00b00df)))) (q (q (q (w 0x14e02980230dce 0x323c39f805d0c55 0xa4176405d8aaa 0x21e40148394810f) (w 0x1a9418180ef0496 0x1e741f4802f1006 0x7dc08b4029825e 0xd6c03b83950aba)) (q (w 0xe001812f05a6 0x30400a82c50f29 0x12c036873880ef 0x1e9c074807500e6) (w 0x824001803b0646 0x27e2001c4c90f36 0x7e1ec801f092a 0x155401d873f09c6))) (q (q (w 0x1e941ac8c670f4e 0x1cdc3d087990006 0x1dc3ca84c90f36 0xbc0608029002a) (w 0x21a001c7ad00a6 0x1a9437c804d10f2 0x4bc0b383e9002a 0xe01780030053)) (q (w 0xe3433088430cc5 0xb142aa873f07b2 0x165420782c2809b 0x193434a87651342) (w 0xa0a039c2c5141e 0x1324097806d0142 0x132409781270412 0x132409782090be6)))))) (q (q (q (q (q (w 0xa438f406d837e 0x4bc3fa879f00e6 0xc00a87b7101a 0x6c02f87128007) (w 0x196203bc003025e 0x19c53987a5004e 0x1de402e80c90f4e 0x1dc264879b0f5a)) (q (w 0x6c0298a2b0182 0x2052013c12f0006 0x82455c405d80be 0x2ec1a987a500cf) (w 0x27c16080c90fee 0x1de402e84c90f36 0x14c01380c10f2a 0x9e09780030036))) (q (q (w 0x2684146837d006d 0x40408184d1023e 0x23c42f886570d1a 0x3243fb88fb0c9a) (w 0x1e40728972806f 0x17c0d380b70096 0x1fdc17f835300ce 0x6cc002809f009a)) (q (w 0x14c1cf84b5024a 0x28ac013812f0036 0x1d441240058006 0x1fc401a803b0096) (w 0xc406886c0809b 0x207c1ac81b710d6 0x324416804d0412 0x4bc00d87910fe2)))) (q (q (q (w 0x12c03a878c809b 0x1763c080350076 0x1e342aa801f0e7d 0x8243c5835918ce) (w 0x1e043c9805d09c6 0x4bc00d87330f0e 0x290c2488a90803f 0x4bc00d801f013e)) (q (w 0x14264804d00a6 0xc515802700a6 0x17c5e68714800b 0x9c09780030036) (w 0xbec416401f800a 0x7f43bd404d8f82 0x2ad417d8b7680bb 0xb0401b835300ce))) (q (q (w 0x4bc00d805d0192 0x14026801f0992 0x160298003004e 0x2e9c2fd84fd0d31) (w 0x1f94264871f1462 0x1274033880706b2 0x27c06e843f06a6 0x20343c280c90582)) (q (w 0xc00d8053000a 0x1cc3964003825e 0x543e184c30116 0x8c416806f0046) (w 0x1b3a001c00300ca 0x14c39886c5060a 0x1600186e70006 0x14097800d0969))))) (q (q (q (q (w 0x1b1c09786db0996 0x8c37340058006 0x1b3a002c003000a 0x3600180050052) (w 0x1d436780cb0095 0x14c104803b0dc2 0x1b5c36884c30db6 0x24dc00180050992)) (q (w 0x53439f401b801a 0xc43708555191e 0x14c00d86df06b2 0x1b6c09786d90dca) (w 0x132436b86d10986 0x24dc00186cd000a 0x1600186e7001a 0xc00282fb0d9d))) (q (q (w 0x1ea001c0030dce 0x2c8c2e14005825e 0xb3403182970852 0xc0c7812f0026) (w 0x6ac153400b8016 0x20c009400d828e 0x6e001821f030e 0x4bc002830f0032)) (q (w 0x212002c003003a 0xc0c780130106 0x1a200cc003003a 0x2c18780050036) (w 0x16001801d025e 0x2401c80550055 0x1b72004c4c90026 0x74373801b0032)))) (q (q (q (w 0x2602001c0050006 0x5fa002c94d07a6 0x5a4001400b85ae 0x6e0bb80028033) (w 0xc0df82c90ee5 0x1de41b387aa803f 0x2644052819a8047 0x14435c86311476)) (q (w 0x188400640278412 0xb41ea8924801b 0x2b9c24988da8053 0x1c4006864d0cc2) (w 0x1eac0c189f701aa 0x1e7c3bc87950f42 0x4bc3ce8003002e 0x363898013005e))) (q (q (w 0x4bc00680150045 0x4c006800302d2 0x8e0aa8002801b 0xd6a015c20905e1) (w 0x4bc1418043036a 0x34264802b00da 0x1d7a017c003002e 0xc9a018c00301be)) (q (w 0xcc1a684b90856 0x32019c02f0f5a 0xc42011c0330046 0xc00b87ad132a) (w 0xc0aa8023005e 0x21bc4c64023801a 0x46c28c83590b6e 0x3043cd87a50f4e))))))))) (q (q (q (q (q (q (w 0x138c17840338f2a 0xbc264879d0066 0xc40108023025e 0x25c3364031801a) (w 0x138c2a5898d072e 0x1140f8855d06b2 0x3043cd87a50f4e 0x4bc3ce8003002e)) (q (w 0x8c017800d0992 0x37c5ec83510f3e 0xc40068003002e 0x1e9c4298a6a806f) (w 0xc3ca80c10f4a 0xcc27182e90b2a 0x132401780230042 0xdc097879d001a))) (q (q (w 0x5743d6879f0062 0x36009800d0006 0x50406c807d0675 0x1c483824b0092) (w 0x6fc00f816707d2 0x4e2003c003025e 0x4e01482ff0606 0xe7c00982bb004d)) (q (w 0x4e0018017001a 0x93c552821902c9 0xa4009813903de 0xe7c0068003002e) (w 0x4bc00780468027 0x32a00fc003002e 0x341cf80070026 0x162009c003002e)))) (q (q (q (w 0x341cf80290056 0x4c0978003002e 0x5c1cf80070196 0xc3a009c00d0006) (w 0x5c006812f067e 0x1fc62a40218006 0xb412a892513fa 0x4bc01580218042)) (q (w 0x4c2648003002e 0x66409482028047 0x1ac18781ef06ea 0x9e1c484fb025e) (w 0xb600180df0525 0x9c0da82090be5 0x5c09780230056 0x4c264800d0006))) (q (q (w 0x5c09780208027 0x8c2010c4c90006 0x14244e08235152a 0xbfc22c85c31676) (w 0xbc41aa818f05b6 0x4c1cf803d001a 0x3232011c003002e 0x8c1878181001e)) (q (w 0xc0068017025e 0x2c0048013003a 0xc00680170026 0x4bc009801d00b6) (w 0x434008400f801a 0x81c0588025025a 0x68c01f829d14aa 0x1762009c003033e))))) (q (q (q (q (w 0x1418740238422 0x81a002c013025e 0x245418b80b10b9a 0xf4c0cb80f50436) (w 0x4c19c88630102 0x140798011033a 0xc00b839f006a 0xbe0078025801a)) (q (w 0xc601f814b14a9 0x2c0c18681290325 0xc097816707d2 0x4bc18781ef0046) (w 0x218a011c0310712 0xe2401a8339009e 0xbc01880230067 0xc00b800d001e))) (q (q (w 0x5c002839e805f 0xba002c00d0006 0x4bc187800d0602 0xde006802f05fa) (w 0x3d201cc12f00b1 0xce443180811402 0xd60798011006a 0x3c017839f006e)) (q (w 0x5540018017001a 0x240a007c003005e 0x1c3db831d00ae 0x3c0018017001a) (w 0x7c42a8808805f 0x740da80291206 0x1894015802f0272 0x1fd437f869b1072)))) (q (q (q (w 0x1e1438f87b7025e 0x5c006839f000e 0x32007c00f0006 0x3401c800f05fa) (w 0xa4065400f801e 0xc00b8007001e 0x94003c39f001a 0xd4030800c801f)) (q (w 0x5c1cf8007001e 0x9a003c00d0006 0xc00b802b0042 0x22007c007001a) (w 0xc00b800f0016 0x32a004c007001a 0x240cf802d0042 0x1c0068003002e))) (q (q (w 0xc00b800d0046 0xc40194009800e 0x1c0018017001a 0xbd400640078012) (w 0x2f3c1874009800e 0xc00b82f70012 0x26097800d000e 0x76410380410221)) (q (w 0x244c5cb80b10146 0x1b8c0cb821b14aa 0x7416e82510576 0x2400880050026) (w 0x6417d8015073e 0xc00b800d000e 0x16001800702ba 0x600280010005)))))) (w 0x801b0009 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h59 h61 h80 h94 h95 h109 h117 h119 h123 h125 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u62 := (R u63 (R u61 (R u45 Z3127 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have good : Claims4 f s2083882 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4122,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1070,Z2054,Z3467⟩,⟨Z345,Z1285,Z2261,Z3830⟩,⟨(R Z588 u16 16),(R u94 Z1534 94),(R (R Z2616 u55 55) u59 59),Z3953⟩,⟨(R u80 Z827 80),(R u34 Z1814 34),(R (R Z2910 u119 119) u128 128),Z4038⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4157 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3579⟩,⟨(R u1 Z423 1),Z1349,(R (R u45 Z2298 45) u47 47),Z3896⟩,⟨Z645,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2678,Z3973⟩,⟨(R u82 Z909 82),(R u117 Z1894 117),Z2998,(R Z4057 u29 29)⟩⟩,⟨⟨Z194,Z1196,(R (R Z2195 u47 47) u59 59),Z3686⟩,⟨(R Z511 u66 66),Z1404,(R u127 (R u111 Z2416 111) 127),Z3916⟩,⟨(R (R Z746 u16 16) u47 47),(R u98 Z1731 98),(R u117 Z2733 117),Z3993⟩,⟨Z962,Z1971,(R (R Z3118 u123 123) u128 128),Z4077⟩⟩,⟨⟨Z308,Z1226,Z2229,Z3764⟩,⟨Z545,Z1439,(R u80 Z2479 80),Z3936⟩,⟨(R u80 Z811 80),Z1780,Z2794,Z4020⟩,⟨(R u82 Z1009 82),Z2017,Z3335,(R Z4102 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4137,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1103 82),Z2061,Z3517⟩,⟨Z351,(R u18 Z1302 18),Z2269,Z3849⟩,⟨(R u80 Z598 80),(R u94 Z1541 94),Z2624,Z3959⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),Z2948,Z4043⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4165 u57 57),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1156,(R u98 Z2145 98),Z3617⟩,⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),(R u45 Z2333 45),Z3901⟩,⟨Z656,Z1659,Z2682,(R Z3978 u57 57)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1918 34),Z3016,(R (R Z4062 u29 29) u57 57)⟩⟩,⟨⟨(R u65 Z233 65),Z1208,Z2200,Z3721⟩,⟨Z522,Z1423,(R u127 (R u111 Z2428 111) 127),Z3921⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1737 98),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4000⟩,⟨Z966,(R (R Z1984 u47 47) u55 55),(R Z3123 u128 128),Z4081⟩⟩,⟨⟨Z315,Z1230,Z2235,Z3787⟩,⟨Z550,Z1443,Z2538,Z3940⟩,⟨(R u80 Z815 80),Z1792,Z2875,Z4025⟩,⟨Z1021,Z2025,Z3359,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4145,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 (R u82 Z1113 82) 94),(R u45 Z2065 45),Z3543⟩,⟨(R u80 Z388 80),(R u94 (R u82 Z1319 82) 94),(R u61 (R u45 Z2282 45) 61),Z3861⟩,⟨Z615,(R u94 Z1547 94),(R Z2643 u119 119),Z3964⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),Z4048⟩⟩,⟨⟨Z139,(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3632⟩,⟨(R u65 Z450 65),(R (R Z1390 u95 95) u123 123),Z2369,Z3905⟩,⟨(R Z668 u109 109),(R u34 (R u1 Z1669 1) 34),Z2692,Z3982⟩,⟨Z948,(R u98 Z1937 98),(R (R Z3092 u59 59) u64 64),Z4066⟩⟩,⟨⟨Z244,Z1213,(R u111 Z2209 111),Z3729⟩,⟨Z529,Z1427,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3925⟩,⟨(R u111 Z765 111),(R u98 (R Z1745 u66 66) 98),Z2753,(R Z4012 u57 57)⟩,⟨(R u18 Z973 18),(R u111 Z1995 111),(R u94 Z3223 94),Z4090⟩⟩,⟨⟨Z329,Z1265,Z2249,Z3810⟩,⟨Z558,(R u94 Z1481 94),(R u34 (R u18 Z2561 18) 34),Z3944⟩,⟨(R u80 Z819 80),Z1796,(R (R Z2883 u55 55) u64 64),Z4030⟩,⟨(R u117 Z1053 117),Z2031,Z3439,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4151 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u94 (R u82 Z1120 82) 94),Z2106,Z3572⟩,⟨(R u80 Z397 80),(R u82 Z1329 82),(R u61 (R u45 Z2286 45) 61),Z3868⟩,⟨(R u45 Z625 45),Z1606,Z2652,Z3968⟩,⟨(R u82 Z902 82),(R u45 Z1854 45),Z2992,(R Z4052 u29 29)⟩⟩,⟨⟨Z184,Z1187,(R u98 Z2163 98),Z3641⟩,⟨Z471,Z1395,(R Z2377 u109 109),Z3911⟩,⟨(R u94 (R u80 Z709 80) 94),(R u98 (R u65 Z1695 65) 98),Z2696,(R Z3986 u29 29)⟩,⟨Z952,(R u98 Z1948 98),Z3111,Z4072⟩⟩,⟨⟨(R Z294 u66 66),Z1218,Z2223,Z3760⟩,⟨Z541,Z1433,(R u111 (R u80 Z2465 80) 111),Z3929⟩,⟨(R u80 Z806 80),Z1763,(R u117 Z2783 117),(R Z4016 u62 62)⟩,⟨(R u82 Z999 82),Z2011,Z3323,(R Z4098 u57 57)⟩⟩,⟨⟨Z336,Z1274,Z2256,Z3823⟩,⟨Z563,(R u94 Z1529 94),(R u98 (R u82 Z2587 82) 98),Z3948⟩,⟨(R u80 Z823 80),(R u34 Z1803 34),Z2901,(R Z4034 u29 29)⟩,⟨Z1063,Z2045,Z3462,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4123 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1076,Z2055,Z3491⟩,⟨Z346,Z1286,Z2265,Z3831⟩,⟨(R Z590 u16 16),(R u94 Z1535 94),(R (R Z2619 u55 55) u59 59),Z3954⟩,⟨(R u80 Z828 80),(R u98 Z1826 98),(R Z2911 u128 128),Z4039⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4162 u57 57),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2132 34),Z3613⟩,⟨(R u65 Z437 65),(R (R Z1363 u31 31) u59 59),Z2329,Z3897⟩,⟨Z647,(R u94 Z1643 94),Z2679,Z3974⟩,⟨(R u82 Z910 82),(R Z1900 u109 109),Z3001,(R Z4058 u29 29)⟩⟩,⟨⟨(R u65 Z225 65),Z1197,(R (R Z2196 u47 47) u59 59),Z3688⟩,⟨Z512,Z1407,(R u127 (R u111 Z2418 111) 127),(R Z3917 u62 62)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1732 98),(R u117 Z2736 117),Z3994⟩,⟨Z963,(R (R Z1979 u47 47) u55 55),(R (R Z3119 u123 123) u128 128),(R Z4078 u62 62)⟩⟩,⟨⟨Z309,Z1227,Z2230,Z3765⟩,⟨Z546,Z1440,Z2488,(R Z3937 u57 57)⟩,⟨(R u80 Z812 80),Z1781,Z2795,Z4021⟩,⟨(R u82 Z1010 82),Z2019,Z3337,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4138 u57 57),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u94 (R u82 Z1107 82) 94),Z2062,Z3536⟩,⟨Z353,(R u18 Z1303 18),Z2270,Z3854⟩,⟨(R u80 Z603 80),(R u94 Z1542 94),Z2630,(R Z3960 u62 62)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),Z2958,Z4044⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4166 u57 57) u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1176 u95 95),(R u98 Z2148 98),Z3618⟩,⟨(R u65 Z446 65),Z1369,Z2342,(R Z3902 u29 29)⟩,⟨Z658,(R u34 (R u1 Z1663 1) 34),Z2683,Z3979⟩,⟨Z917,(R u34 Z1922 34),Z3017,(R Z4063 u29 29)⟩⟩,⟨⟨(R u65 Z237 65),Z1210,(R u111 Z2201 111),Z3722⟩,⟨Z524,Z1424,(R u111 (R Z2430 u109 109) 111),Z3922⟩,⟨(R u111 (R u80 Z754 80) 111),(R u98 Z1739 98),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4004⟩,⟨Z967,(R u111 Z1986 111),Z3220,Z4082⟩⟩,⟨⟨Z317,Z1235,Z2240,Z3789⟩,⟨Z554,Z1445,(R u34 (R u18 Z2551 18) 34),Z3941⟩,⟨(R u80 Z816 80),Z1793,Z2878,Z4026⟩,⟨Z1023,Z2026,Z3395,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4148 u57 57),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1114 82),(R u45 Z2077 45),Z3545⟩,⟨(R u80 Z393 80),(R u82 Z1322 82),(R u45 Z2283 45),Z3863⟩,⟨Z618,(R u94 Z1548 94),(R (R Z2645 u119 119) u123 123),(R Z3965 u29 29)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125),(R Z4049 u62 62)⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3633⟩,⟨(R u65 Z452 65),(R (R Z1392 u95 95) u123 123),Z2374,Z3906⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 (R u65 Z1689 65) 98),Z2693,Z3983⟩,⟨Z949,(R u98 Z1938 98),(R (R Z3093 u59 59) u64 64),Z4067⟩⟩,⟨⟨Z247,Z1214,Z2211,Z3733⟩,⟨Z530,Z1428,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3926⟩,⟨(R u111 Z768 111),Z1746,(R (R Z2778 u53 53) u62 62),Z4013⟩,⟨(R u18 Z981 18),(R u111 Z1999 111),(R (R Z3224 u125 125) u128 128),Z4091⟩⟩,⟨⟨Z330,Z1268,Z2252,Z3813⟩,⟨Z559,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),(R Z3945 u29 29)⟩,⟨(R u80 Z820 80),Z1798,(R (R Z2884 u55 55) u64 64),(R Z4031 u57 57)⟩,⟨Z1057,Z2040,Z3452,(R Z4113 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4152 u62 62),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1121 82),(R Z2112 u109 109),Z3575⟩,⟨(R u80 Z399 80),(R u94 (R u82 Z1331 82) 94),(R u61 (R u45 Z2293 45) 61),Z3875⟩,⟨(R u45 Z627 45),(R (R (R Z1628 u30 30) u31 31) u64 64),Z2653,Z3969⟩,⟨(R u82 Z903 82),(R u45 Z1867 45),Z2994,(R Z4053 u29 29)⟩⟩,⟨⟨Z185,Z1190,Z2170,Z3680⟩,⟨Z498,Z1399,(R Z2378 u109 109),Z3912⟩,⟨(R u94 (R u80 Z713 80) 94),(R u34 Z1723 34),Z2697,Z3988⟩,⟨Z953,(R u98 Z1950 98),Z3112,Z4073⟩⟩,⟨⟨(R Z298 u66 66),Z1223,Z2224,Z3761⟩,⟨Z542,Z1436,(R u111 Z2466 111),Z3931⟩,⟨(R u80 Z808 80),Z1766,(R u117 Z2787 117),Z4017⟩,⟨(R u82 Z1000 82),Z2013,Z3325,Z4099⟩⟩,⟨⟨Z340,Z1277,Z2257,Z3826⟩,⟨Z564,(R u94 Z1530 94),Z2594,Z3949⟩,⟨(R u80 Z824 80),(R u34 Z1810 34),(R (R Z2906 u119 119) u128 128),Z4035⟩,⟨(R u117 Z1064 117),Z2047,Z3463,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),Z2056,Z3495⟩,⟨Z348,Z1288,Z2266,Z3832⟩,⟨(R u80 Z596 80),(R u94 Z1536 94),(R (R Z2620 u55 55) u59 59),Z3957⟩,⟨(R u80 Z829 80),(R u98 Z1827 98),Z2946,Z4041⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4163,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2134 34),Z3614⟩,⟨(R u65 Z440 65),(R (R Z1364 u31 31) u59 59),(R u45 Z2330 45),Z3899⟩,⟨Z650,(R u94 (R u80 Z1644 80) 94),Z2680,Z3975⟩,⟨(R u82 Z912 82),Z1905,Z3003,(R Z4059 u29 29)⟩⟩,⟨⟨(R u65 Z231 65),Z1200,(R u111 Z2197 111),Z3716⟩,⟨Z518,Z1413,(R u127 (R u111 Z2425 111) 127),Z3918⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1735 98),(R u117 Z2745 117),Z3995⟩,⟨Z964,(R (R Z1982 u47 47) u55 55),(R (R Z3120 u123 123) u128 128),Z4079⟩⟩,⟨⟨Z310,Z1228,Z2231,Z3773⟩,⟨Z547,Z1441,(R (R Z2513 u53 53) u57 57),Z3938⟩,⟨(R u80 Z813 80),Z1782,Z2805,Z4022⟩,⟨(R u82 Z1011 82),Z2020,Z3339,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4139,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1108 82),Z2063,Z3540⟩,⟨(R Z378 u16 16),(R u18 Z1308 18),Z2271,Z3858⟩,⟨(R u80 Z608 80),(R u94 Z1545 94),(R (R Z2641 u119 119) u123 123),Z3962⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),Z4046⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4167 u62 62),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3619⟩,⟨(R u65 Z447 65),Z1381,Z2344,Z3903⟩,⟨(R Z666 u109 109),(R u34 (R u1 Z1666 1) 34),Z2690,(R Z3980 u62 62)⟩,⟨Z935,(R u98 Z1932 98),Z3071,(R (R Z4064 u29 29) u62 62)⟩⟩,⟨⟨(R u65 Z238 65),Z1211,(R u111 Z2203 111),Z3724⟩,⟨Z525,Z1425,Z2435,Z3923⟩,⟨(R u111 (R u80 Z757 80) 111),(R u98 Z1740 98),(R (R u117 Z2751 117) u125 125),Z4006⟩,⟨Z969,Z1988,(R u94 Z3221 94),Z4085⟩⟩,⟨⟨Z318,(R (R Z1260 u29 29) u57 57),Z2242,Z3791⟩,⟨Z555,Z1446,(R u34 (R u18 Z2557 18) 34),Z3942⟩,⟨(R u80 Z817 80),Z1794,(R (R Z2880 u55 55) u64 64),Z4027⟩,⟨(R (R Z1048 u29 29) u53 53),Z2028,Z3399,Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4149,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1115 82),Z2093,Z3560⟩,⟨(R u80 Z394 80),(R u82 Z1323 82),(R u61 (R u45 Z2284 45) 61),Z3864⟩,⟨Z619,(R u94 Z1551 94),(R (R Z2646 u119 119) u123 123),Z3966⟩,⟨(R u18 (R Z900 u2 2) 18),Z1850,Z2965,(R Z4050 u29 29)⟩⟩,⟨⟨Z172,Z1182,(R u98 Z2160 98),Z3635⟩,⟨Z455,(R (R Z1393 u95 95) u123 123),Z2375,Z3907⟩,⟨(R (R Z695 u16 16) u30 30),(R u98 (R u65 Z1692 65) 98),Z2694,Z3984⟩,⟨Z950,(R u98 Z1942 98),(R (R Z3094 u59 59) u64 64),Z4068⟩⟩,⟨⟨Z275,Z1215,(R u111 Z2214 111),Z3756⟩,⟨Z531,Z1429,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3927⟩,⟨(R u80 Z804 80),Z1751,(R u117 Z2781 117),Z4014⟩,⟨(R u82 Z997 82),(R u111 Z2002 111),Z3317,Z4092⟩⟩,⟨⟨Z332,Z1271,Z2253,Z3816⟩,⟨Z560,(R u94 Z1527 94),(R u98 (R u82 Z2583 82) 98),Z3946⟩,⟨(R u80 Z821 80),Z1799,Z2897,Z4032⟩,⟨(R u117 Z1058 117),Z2041,Z3458,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4154,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1129,(R Z2115 u109 109),Z3577⟩,⟨Z402,(R u94 (R u82 Z1332 82) 94),(R u61 (R u45 Z2295 45) 61),Z3881⟩,⟨(R u45 Z631 45),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z2655,Z3970⟩,⟨(R u82 Z906 82),(R u117 Z1881 117),Z2995,(R Z4054 u29 29)⟩⟩,⟨⟨Z186,Z1191,(R (R Z2191 u47 47) u59 59),Z3683⟩,⟨Z501,Z1400,(R Z2379 u109 109),Z3914⟩,⟨(R u94 Z716 94),(R u34 (R Z1729 u2 2) 34),Z2699,Z3991⟩,⟨Z960,Z1955,Z3113,Z4075⟩⟩,⟨⟨Z300,Z1224,Z2226,Z3762⟩,⟨Z543,Z1437,(R u111 (R u80 Z2468 80) 111),Z3933⟩,⟨(R u80 Z809 80),Z1778,(R u117 Z2788 117),(R Z4018 u29 29)⟩,⟨(R u82 Z1007 82),Z2014,Z3328,Z4100⟩⟩,⟨⟨Z342,Z1280,Z2258,Z3828⟩,⟨Z565,(R u94 Z1532 94),Z2604,Z3950⟩,⟨(R u80 Z825 80),(R u34 Z1812 34),(R (R Z2907 u119 119) u128 128),Z4036⟩,⟨(R u117 Z1065 117),Z2051,Z3464,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1089 18),Z2059,Z3496⟩,⟨Z350,(R u18 Z1297 18),Z2268,Z3848⟩,⟨(R u80 Z597 80),(R u94 Z1539 94),Z2623,(R Z3958 u57 57)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2947,Z4042⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4164 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2137 34),Z3616⟩,⟨(R u65 Z441 65),(R (R Z1366 u31 31) u59 59),(R u45 Z2331 45),Z3900⟩,⟨Z652,(R u94 (R u80 Z1646 80) 94),Z2681,Z3977⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),Z3004,(R Z4061 u29 29)⟩⟩,⟨⟨(R u65 Z232 65),Z1202,Z2198,Z3719⟩,⟨Z519,Z1421,(R u127 (R u111 Z2427 111) 127),Z3919⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1736 98),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3996⟩,⟨Z965,(R (R Z1983 u47 47) u55 55),(R (R Z3122 u123 123) u128 128),Z4080⟩⟩,⟨⟨Z314,Z1229,Z2233,Z3784⟩,⟨Z548,Z1442,(R u117 Z2525 117),(R Z3939 u62 62)⟩,⟨(R u80 Z814 80),Z1791,Z2859,Z4023⟩,⟨(R u82 Z1012 82),Z2021,Z3341,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4140 u62 62),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1109 82),Z2064,Z3542⟩,⟨(R u80 Z384 80),(R u82 Z1316 82),Z2275,Z3860⟩,⟨(R u80 Z610 80),(R u94 Z1546 94),(R (R Z2642 u119 119) u123 123),Z3963⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125),(R Z4047 u57 57)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2152 98),Z3620⟩,⟨(R u65 Z449 65),(R (R Z1389 u95 95) u123 123),Z2367,Z3904⟩,⟨(R Z667 u109 109),(R u34 (R u1 Z1668 1) 34),Z2691,Z3981⟩,⟨Z937,(R u98 Z1936 98),Z3091,Z4065⟩⟩,⟨⟨(R u65 Z239 65),Z1212,(R u111 Z2207 111),Z3726⟩,⟨Z528,Z1426,(R (R Z2456 u47 47) u64 64),(R Z3924 u29 29)⟩,⟨(R u111 (R u80 Z759 80) 111),(R u98 Z1742 98),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4009⟩,⟨Z970,(R u111 Z1993 111),(R u94 Z3222 94),Z4086⟩⟩,⟨⟨Z320,Z1262,Z2247,Z3792⟩,⟨Z557,(R u94 Z1478 94),(R u34 (R u18 Z2560 18) 34),Z3943⟩,⟨(R u80 Z818 80),Z1795,(R (R Z2881 u55 55) u64 64),Z4028⟩,⟨Z1051,Z2029,Z3434,(R Z4111 u57 57)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4150,Z88,Z88⟩,(R u94 (R u82 Z1119 82) 94),Z2100,Z3561⟩,⟨(R u80 Z396 80),(R u94 (R u82 Z1325 82) 94),(R u45 Z2285 45),Z3866⟩,⟨(R u45 Z622 45),(R u94 Z1552 94),Z2647,Z3967⟩,⟨(R u82 Z901 82),Z1852,(R (R Z2990 u57 57) u62 62),(R Z4051 u29 29)⟩⟩,⟨⟨Z177,Z1184,(R u98 Z2161 98),Z3639⟩,⟨Z460,Z1394,(R Z2376 u109 109),Z3909⟩,⟨(R u94 (R u80 Z700 80) 94),(R u98 (R u65 Z1694 65) 98),Z2695,(R Z3985 u29 29)⟩,⟨Z951,(R u98 Z1943 98),(R (R Z3096 u59 59) u64 64),Z4070⟩⟩,⟨⟨Z288,Z1217,(R Z2220 u123 123),Z3758⟩,⟨Z532,Z1430,(R u111 Z2462 111),Z3928⟩,⟨(R u80 Z805 80),Z1754,(R u117 Z2782 117),(R Z4015 u62 62)⟩,⟨(R u82 Z998 82),(R Z2007 u119 119),Z3318,Z4095⟩⟩,⟨⟨Z333,Z1273,Z2254,Z3817⟩,⟨Z561,(R u94 Z1528 94),(R u98 (R u82 Z2586 82) 98),Z3947⟩,⟨(R u80 Z822 80),(R u34 Z1800 34),Z2898,(R Z4033 u62 62)⟩,⟨(R u117 Z1059 117),Z2043,Z3460,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4156,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1135,Z2117,Z3578⟩,⟨(R u1 Z414 1),Z1341,(R u61 (R u45 Z2296 45) 61),Z3895⟩,⟨(R u45 Z633 45),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),Z2664,Z3972⟩,⟨(R u82 Z907 82),(R u117 Z1888 117),Z2997,(R Z4056 u29 29)⟩⟩,⟨⟨(R Z188 u66 66),Z1192,(R (R Z2193 u47 47) u59 59),Z3684⟩,⟨(R Z510 u66 66),Z1401,(R u127 (R u111 Z2414 111) 127),(R Z3915 u57 57)⟩,⟨Z724,(R u98 Z1730 98),(R u117 Z2732 117),Z3992⟩,⟨Z961,Z1958,Z3117,(R Z4076 u57 57)⟩⟩,⟨⟨Z305,Z1225,Z2228,Z3763⟩,⟨Z544,Z1438,(R u111 (R u80 Z2470 80) 111),Z3934⟩,⟨(R u80 Z810 80),Z1779,Z2793,Z4019⟩,⟨(R u82 Z1008 82),Z2016,Z3333,(R Z4101 u62 62)⟩⟩,⟨⟨Z343,Z1282,Z2259,Z3829⟩,⟨Z585,(R u94 Z1533 94),(R (R Z2615 u55 55) u59 59),Z3952⟩,⟨(R u80 Z826 80),(R u34 Z1813 34),(R (R Z2909 u119 119) u128 128),Z4037⟩,⟨(R u117 Z1069 117),Z2053,Z3465,(R Z4121 u57 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
