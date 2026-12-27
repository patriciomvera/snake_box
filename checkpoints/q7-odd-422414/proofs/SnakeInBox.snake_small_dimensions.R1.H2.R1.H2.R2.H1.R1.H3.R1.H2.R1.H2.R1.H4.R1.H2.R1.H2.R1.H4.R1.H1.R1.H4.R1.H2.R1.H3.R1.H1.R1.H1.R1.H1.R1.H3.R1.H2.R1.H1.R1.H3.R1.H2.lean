import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 100065759117336) (lf 90119) (lf 90119)) (lf 1400875) (lf 7315497035) (lf 7315529777)) (node (node (lf 139279) (lf 105565330604086) (lf 139279) (lf 139279)) (lf 100617462112403) (lf 6241820755) (lf 16376365244)) (node (node (lf 819738705199775878) (lf 16241279077) (lf 819738705199775878) (lf 819738705199775878)) (lf 94300641436780481642561560) (lf 8265118743802991411352) (lf 3424567)) (node (lf 53328528777241) (lf 106115557105825) (lf 958565) (lf 3309923))) (node (node (node (lf 4765048839) (lf 12214255644) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 5436432399) (lf 133605898215603)) (node (node (lf 7674638256168252850316) (lf 12483076154) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852171315) (lf 48934106587207) (lf 3285391)) (node (lf 7969822190145161576596) (lf 7084382990303170461848) (lf 120960977551514) (lf 3506497)) (node (lf 1368227) (lf 1876181) (lf 128108608413863) (lf 3441009))) (node (node (node (lf 110511187435657) (lf 12482723875) (lf 110511187435657) (lf 110511187435657)) (lf 11879702699) (lf 6510223433) (lf 16443662549)) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 1777753) (lf 3244315)) (node (lf 50031738707987) (lf 102816351084699) (lf 14832853197) (lf 3408207)) (node (lf 56628540153895) (lf 5973286983) (lf 1117020816129425608) (lf 3449251))) (node (node (node (lf 11476770955) (lf 16643981347) (lf 11476770955) (lf 11476770955)) (lf 106114751783057) (lf 102158438002440724053245970) (lf 136905641238745)) (node (node (lf 5838675991) (lf 14630559834) (lf 5838675991) (lf 5838675991)) (lf 101167352037526) (lf 123709622509781) (lf 3162407)) (node (lf 157232310468622) (lf 106115557187757) (lf 123709823844560) (lf 3359067)) (node (lf 3825541159) (lf 1663051) (lf 1062978719843958954) (lf 100065222246416)))) (node (node (node (node (lf 1335431) (lf 117657945423896) (lf 1335431) (lf 1335431)) (lf 10994736873683535806474) (lf 5436448781) (lf 1657395038865129520)) (node (node (lf 96216999387271) (lf 123157516910646) (lf 96216999387271) (lf 96216999387271)) (lf 102816619585683) (lf 5973385237) (lf 3129472)) (node (node (lf 963870385950048390) (lf 128658296356966) (lf 963870385950048390) (lf 963870385950048390)) (lf 106115288719513) (lf 51133398278171) (lf 3326265)) (node (lf 53330676293657) (lf 106115489988768) (lf 2007269) (lf 3424615))) (node (node (node (lf 10134610055) (lf 14630469660) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 183623811153934) (lf 1099011914909499570)) (node (node (lf 1812111379) (lf 133053390143546) (lf 1812111379) (lf 1812111379)) (lf 7852236853) (lf 1540279456911474758) (lf 3449251)) (node (lf 1269787) (lf 9150449853405299277976) (lf 53332555817045) (lf 3195205)) (node (lf 10773348927599370633250) (lf 6912811079) (lf 1044962122311188646) (lf 3359091))) (node (node (node (lf 900812294115631238) (lf 14362001443) (lf 900812294115631238) (lf 900812294115631238)) (lf 792729753094504590) (lf 114912656949392) (lf 16443416757)) (node (node (lf 14161240211) (lf 15704342595) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828646) (lf 66526963769431) (lf 3359007)) (node (lf 102264984453258) (lf 102816283967642) (lf 1843297) (lf 3539279)) (node (lf 100617059377319) (lf 7047094345) (lf 59930565173323) (lf 3416479))) (node (node (node (lf 11476885643) (lf 12886327360) (lf 11476885643) (lf 11476885643)) (lf 1466419) (lf 133605361361107) (lf 136905574121688)) (node (node (lf 5838659603) (lf 133055537627226) (lf 5838659603) (lf 5838659603)) (lf 35737953558569) (lf 136904298930391) (lf 3162411)) (node (lf 2214830105) (lf 12953559221) (lf 1859683) (lf 3490139)) (node (lf 7046897705) (lf 6107521035) (lf 13429720636300764741676) (lf 119856431841296)))) (node (node (node (node (lf 89070240874630) (lf 15369175064) (lf 89070240874630) (lf 89070240874630)) (lf 102816082649227) (lf 15906480331) (lf 1990771)) (node (node (lf 95667176464518) (lf 128655075131446) (lf 95667176464518) (lf 95667176464518)) (lf 6863008549520194945170) (lf 16443416787) (lf 1056865)) (node (node (lf 101715631349911) (lf 136355146301546) (lf 101715631349911) (lf 101715631349911)) (lf 136901614297241) (lf 1558296054712582170) (lf 3506491)) (node (lf 123708011454609) (lf 680003) (lf 1612345848116297798) (lf 3359083))) (node (node (node (lf 13355901063) (lf 15435874332) (lf 13355901063) (lf 13355901063)) (lf 15906218155) (lf 6510223437) (lf 66528306159701)) (node (node (lf 5570224147) (lf 119859653066816) (lf 5570224147) (lf 5570224147)) (lf 12148170901) (lf 119311441748119) (lf 3383707)) (node (lf 6107144219) (lf 11584825526706189451290) (lf 53332555767837) (lf 3162439)) (node (lf 1417385) (lf 98531217821732469624815622) (lf 7047274537) (lf 3539315))) (node (node (node (lf 1812045835) (lf 15033172003) (lf 1812045835) (lf 1812045835)) (lf 35737416572945) (lf 50033618231379) (lf 66528306077753)) (node (node (lf 46732801122323) (lf 123159664394326) (lf 46732801122323) (lf 46732801122323)) (lf 101717107957927) (lf 66526963769429) (lf 3490079)) (node (lf 33537051025421) (lf 35738222026781) (lf 12987084341976316444752) (lf 3342675)) (node (lf 100617059360903) (lf 15638012103) (lf 1630362445917470762) (lf 3441023))) (node (node (node (lf 15944059559947) (lf 15033811040) (lf 15944059559947) (lf 15944059559947)) (lf 63225878454323) (lf 133605092909203) (lf 136904768684216)) (node (node (lf 84023517546404981246148614) (lf 126458870415456) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524279136281) (lf 136903762043033) (lf 3326251)) (node (lf 2214797329) (lf 35738222010417) (lf 106994141370980030466244642) (lf 3318163)) (node (lf 15637749927) (lf 120410282221707) (lf 1067481769849749676) (lf 126453501706256)))) (node (node (node (node (lf 1543626759) (lf 136349643374616) (lf 1543626759) (lf 1543626759)) (lf 8633859947400709554314) (lf 14027432077) (lf 1666395641519685682)) (node (node (lf 82209907429036952849055752) (lf 12482797626) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1482805) (lf 16443482325) (lf 3187075)) (node (lf 119309428007061) (lf 106115288604825) (lf 121510733373595) (lf 3350935)) (node (lf 319523) (lf 1745097) (lf 15638257891) (lf 3244397))) (node (node (node (lf 22541666230281) (lf 1425443) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 794705) (lf 13724918087123332661300)) (node (node (lf 82814444134824463330082835) (lf 126456722931776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16443187381) (lf 118761685926038) (lf 3162391)) (node (lf 6107127827) (lf 1414162721943142426) (lf 123709890978005) (lf 3162443)) (node (lf 1876141) (lf 126458200129735) (lf 108807751456828358694338600) (lf 3342709))) (node (node (node (lf 2885902347) (lf 15704342563) (lf 2885902347) (lf 2885902347)) (lf 106114751783085) (lf 50033618214931) (lf 13872528070710125199416)) (node (node (lf 1677910035) (lf 128657222615126) (lf 1677910035) (lf 1677910035)) (lf 828762948696850582) (lf 53332287234073) (lf 3227941)) (node (lf 2214780943) (lf 35738221912093) (lf 123709890961617) (lf 3473751)) (node (lf 8486285992611741450374) (lf 14027399305) (lf 15906726091) (lf 83572547584016))) (node (node (node (lf 112161729912970) (lf 15704899690) (lf 112161729912970) (lf 112161729912970)) (lf 63225878437907) (lf 1089988771796639890) (lf 16443482301)) (node (node (lf 118207768879239) (lf 15435874405) (lf 118207768879239) (lf 118207768879239)) (lf 66524816023577) (lf 136904298930377) (lf 3309875)) (node (lf 6509830161) (lf 11806492703664571285536) (lf 1089999767986790562) (lf 3490145)) (node (lf 12416524425) (lf 128656552321162) (lf 15705358510) (lf 10200776728))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102264782405656) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831877675) (lf 5167996941) (lf 8657903697)) (node (node (lf 122891) (lf 12214362166) (lf 122891) (lf 122891)) (lf 133602945179827) (lf 7852433491) (lf 15839494332)) (node (node (lf 963853893275631750) (lf 16242221170) (lf 963853893275631750) (lf 963853893275631750)) (lf 106115288719541) (lf 9150562459341049888920) (lf 3506487)) (node (lf 53328528777233) (lf 106115288670369) (lf 1876195) (lf 3342691))) (node (node (node (lf 9597689991) (lf 12482723868) (lf 9597689991) (lf 9597689991)) (lf 3020251149) (lf 5436399631) (lf 134156727894226)) (node (node (lf 7674638256168252850312) (lf 15369453626) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094107701) (lf 48934106587159) (lf 3293443)) (node (lf 7969822186296669536392) (lf 9150449853405433594008) (lf 990912328639266970) (lf 3522881)) (node (lf 1400995) (lf 125358554317000) (lf 15504007367) (lf 3457393))) (node (node (node (lf 110512261177481) (lf 12483584058) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 6510223377) (lf 16443662517)) (node (node (lf 12013723795) (lf 14630469699) (lf 12013723795) (lf 12013723795)) (lf 31339772796967) (lf 53332287348821) (lf 3391773)) (node (lf 85232590957988797898440714) (lf 103366643826858) (lf 15101305045) (lf 3440975)) (node (lf 56628540137479) (lf 7047028807) (lf 1117020816129425576) (lf 3539321))) (node (node (node (lf 10403045515) (lf 16644333688) (lf 10403045515) (lf 10403045515)) (lf 106114751766673) (lf 102158438020455122562727954) (lf 136905641238713)) (node (node (lf 47830433718279) (lf 15369715802) (lf 47830433718279) (lf 47830433718279)) (lf 100617260679318) (lf 136903762043093) (lf 3211559)) (node (lf 157232310435854) (lf 12953559227) (lf 123709823844512) (lf 3391835)) (node (lf 3825606697) (lf 6107537483) (lf 1941613) (lf 102264245534736)))) (node (node (node (node (lf 1204363) (lf 119856968712216) (lf 1204363) (lf 1204363)) (lf 102816082665643) (lf 7315628109) (lf 1657384043480219696)) (node (node (lf 783705509597364358) (lf 12214640694) (lf 783705509597364358) (lf 783705509597364358)) (lf 133603213631667) (lf 7852499029) (lf 1056889)) (node (node (lf 1253401) (lf 133056342933606) (lf 1253401) (lf 1253401)) (lf 136902151184567) (lf 51133398212635) (lf 3359035)) (node (lf 106113677861009) (lf 106115221553312) (lf 1892455) (lf 3457383))) (node (node (node (lf 11208351879) (lf 15033171996) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 183623811121166) (lf 1099011914909499570)) (node (node (lf 3422724115) (lf 136351925076026) (lf 3422724115) (lf 3422724115)) (lf 93091568025198314593337364) (lf 1540279456911474710) (lf 3482023)) (node (lf 1946378259) (lf 1531963) (lf 53332555817037) (lf 3227973)) (node (lf 1384611) (lf 6912925767) (lf 1908841) (lf 3391859))) (node (node (node (lf 900812294652502150) (lf 14362632278) (lf 900812294652502150) (lf 900812294652502150)) (lf 1450033) (lf 123159329734800) (lf 9150688575524852891828)) (node (node (lf 14161436819) (lf 16241279043) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828630) (lf 53332287348761) (lf 3408159)) (node (lf 119857170497674) (lf 1548349) (lf 53332555800657) (lf 3162451)) (node (lf 96218610196615) (lf 7047159881) (lf 59930565173291) (lf 3359103))) (node (node (node (lf 13624369291) (lf 1425475) (lf 13624369291) (lf 13624369291)) (lf 32439284441139) (lf 120410819158163) (lf 136905574121656)) (node (node (lf 3691175943) (lf 136354072559706) (lf 3691175943) (lf 3691175943)) (lf 35737953558553) (lf 123709622509721) (lf 3195179)) (node (lf 2214830097) (lf 12953559213) (lf 63229100089443) (lf 3539291)) (node (lf 11879653543) (lf 7181262859) (lf 15906726093) (lf 123154966773776)))) (node (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 13758980237) (lf 64329148555347)) (node (node (lf 1187857) (lf 133053121708086) (lf 1187857) (lf 1187857)) (lf 8929061901273753084066) (lf 14295916693) (lf 1056833)) (node (node (lf 119307817394327) (lf 136355683172466) (lf 119307817394327) (lf 119307817394327)) (lf 106115288703129) (lf 1558295504352788506) (lf 3522875)) (node (lf 105563922038928) (lf 811075) (lf 1612345848116297766) (lf 3391851))) (node (node (node (lf 13356032135) (lf 15704342556) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 663629) (lf 66528306159669)) (node (node (lf 3422773267) (lf 123158187999296) (lf 3422773267) (lf 3422773267)) (lf 16443154611) (lf 118211661586583) (lf 3457297)) (node (lf 50029725442067) (lf 1414163272303001642) (lf 53332555702301) (lf 3211591)) (node (lf 1482921) (lf 127008023060679) (lf 66527500754985) (lf 3178869))) (node (node (node (lf 1812062219) (lf 15033720928) (lf 1812062219) (lf 1812062219)) (lf 4362477609) (lf 63227757764691) (lf 66528305946681)) (node (node (lf 46731190542357) (lf 14362124374) (lf 46731190542357) (lf 46731190542357)) (lf 101717107957911) (lf 53332287332377) (lf 3522847)) (node (lf 85837127537679366701088780) (lf 33539064504349) (lf 12987084341976316444704) (lf 3359063)) (node (lf 127005875364007) (lf 13490512009) (lf 1630362445917274154) (lf 3473791))) (node (node (node (lf 24740957921293) (lf 1425509) (lf 24740957921293) (lf 24740957921293)) (lf 32439284424723) (lf 133605361344659) (lf 1121530463204868280)) (node (node (lf 100615582834835) (lf 128657893703776) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542169) (lf 136904298930389) (lf 3309873)) (node (lf 4362346521) (lf 35738221944865) (lf 133606435250403) (lf 3375457)) (node (lf 12416589993) (lf 129207314768011) (lf 1925351) (lf 128652524994576)))) (node (node (node (node (lf 2617368583) (lf 286748) (lf 2617368583) (lf 2617368583)) (lf 8633913990596238000266) (lf 15906611405) (lf 1666395090623021106)) (node (node (lf 114908697059465) (lf 117660227125306) (lf 114908697059465) (lf 114908697059465)) (lf 3825639475) (lf 14832803989) (lf 3195139)) (node (lf 119309428072601) (lf 136902151184553) (lf 120410684874907) (lf 3375425)) (node (lf 352291) (lf 1876169) (lf 128108608643271) (lf 3342701))) (node (node (node (lf 84122371432583) (lf 1425571) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 6510223377) (lf 16712114419)) (node (node (lf 10134659219) (lf 128655746220096) (lf 10134659219) (lf 10134659219)) (lf 12685058197) (lf 972895731106496662) (lf 3211543)) (node (lf 3959644171) (lf 103916399648939) (lf 123709890977997) (lf 3244363)) (node (lf 1876149) (lf 126457260597382) (lf 136904835915977) (lf 3252619))) (node (node (node (lf 5033385995) (lf 15704809578) (lf 5033385995) (lf 5033385995)) (lf 97318524526737) (lf 63227757748243) (lf 13872528070710125068344)) (node (node (lf 47830433718291) (lf 133055269191766) (lf 47830433718291) (lf 47830433718291)) (lf 101167352135846) (lf 66526963769369) (lf 3260709)) (node (lf 1812127759) (lf 11658617006051033448476) (lf 123709890961569) (lf 3490135)) (node (lf 8486322021408760414342) (lf 15638143177) (lf 15906726059) (lf 9663905808))) (node (node (node (lf 1171471) (lf 16241770610) (lf 1171471) (lf 1171471)) (lf 92487031301390908245950482) (lf 1089990970819895442) (lf 15906611389)) (node (node (lf 118209782161559) (lf 15436914790) (lf 118209782161559) (lf 118209782161559)) (lf 66524279021593) (lf 123709622395033) (lf 3391797)) (node (lf 6510092321) (lf 11806492703664302850080) (lf 827491) (lf 3514795)) (node (lf 15637881001) (lf 1679437) (lf 7315726417) (lf 10200834072))))) (node (node (node (node (node (lf 1138823) (lf 105563317338136) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 6241787981) (lf 7047094321)) (node (node (lf 122887) (lf 117659958689846) (lf 122887) (lf 122887)) (lf 102816485367955) (lf 6241853525) (lf 134156258083004)) (node (node (lf 963870386017198226) (lf 16643981413) (lf 963870386017198226) (lf 963870386017198226)) (lf 136901614297269) (lf 9150593986187708924056) (lf 3522871)) (node (lf 53330676293661) (lf 106115490054320) (lf 1908965) (lf 3359079))) (node (node (node (lf 10134560903) (lf 12885426204) (lf 10134560903) (lf 10134560903)) (lf 7315234859) (lf 5033746447) (lf 134156727894194)) (node (node (lf 7674638256168252833928) (lf 126456320278586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852204085) (lf 48934106488855) (lf 3326211)) (node (lf 7969822190145161576584) (lf 9150418326558640242840) (lf 120410617757850) (lf 3547567)) (node (lf 1466531) (lf 1630279) (lf 15504007335) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 12885426211) (lf 110512261243017) (lf 110512261243017)) (lf 11745452199) (lf 123709085556881) (lf 16712114389)) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (lf 31339772796951) (lf 66526426882133) (lf 3490077)) (node (lf 120409073868947) (lf 103366643826842) (lf 15101305037) (lf 3457359)) (node (lf 10846928731713944436742) (lf 4899528713) (lf 1049465172316979368) (lf 3187075))) (node (node (node (lf 11476787339) (lf 12215238710) (lf 11476787339) (lf 11476787339)) (lf 106114751733905) (lf 120410953392339) (lf 136905641107641)) (node (node (lf 47832447000599) (lf 126458467762266) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 119311441764505) (lf 3309863)) (node (lf 157231907782670) (lf 12685107381) (lf 123709823778976) (lf 3440987)) (node (lf 3288670217) (lf 7181279307) (lf 7315742797) (lf 105562780467216)))) (node (node (node (node (lf 1335435) (lf 123155503644696) (lf 1335435) (lf 1335435)) (lf 102815948431499) (lf 14027432139) (lf 1657395038864932912)) (node (node (lf 79174434898054) (lf 15369420854) (lf 79174434898054) (lf 79174434898054)) (lf 133602945163411) (lf 14564368595) (lf 8658034785)) (node (node (lf 84628054252200188107210772) (lf 136354877866086) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107875993) (lf 1558296054712647754) (lf 3391803)) (node (lf 123705863905425) (lf 581699) (lf 57731273482311) (lf 3506535))) (node (node (node (lf 13355835527) (lf 827420) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 183623408467982) (lf 133605831098546)) (node (node (lf 1812127763) (lf 12885450816) (lf 1812127763) (lf 1812127763)) (lf 12416622771) (lf 1540279456911376406) (lf 3514795)) (node (lf 1946378251) (lf 33539064487979) (lf 53332555816989) (lf 3293509)) (node (lf 1417379) (lf 5839052807) (lf 8121032807) (lf 3424627))) (node (node (node (lf 1138699) (lf 14630469667) (lf 1138699) (lf 1138699)) (lf 35737416605713) (lf 123159329702032) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 16643981379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501730326) (lf 66526426882121) (lf 3440927)) (node (lf 119859250946194) (lf 35738222026805) (lf 53332555800609) (lf 3277139)) (node (lf 100616656707719) (lf 14027399367) (lf 58830516477995) (lf 3383707))) (node (node (node (lf 13624500363) (lf 14362722390) (lf 13624500363) (lf 13624500363)) (lf 63225610018867) (lf 133605361377491) (lf 136905573990584)) (node (node (lf 5838659591) (lf 15033213024) (lf 5838659591) (lf 5838659591)) (lf 66524816023607) (lf 136903762043081) (lf 3244331)) (node (lf 4362346525) (lf 864795044787683500) (lf 106993846205060452603936802) (lf 3244381)) (node (lf 12416524455) (lf 99740291233316286277107722) (lf 15906726061) (lf 9664503824)))) (node (node (node (node (lf 1006706695) (lf 128653061865496) (lf 1006706695) (lf 1006706695)) (lf 129205167022219) (lf 14832771277) (lf 1666395641519816786)) (node (node (lf 82209907429036952849072140) (lf 136351656640566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8929043885775664726162) (lf 14832836821) (lf 8657838145)) (node (lf 101715094462601) (lf 136902151184565) (lf 121510733439179) (lf 3178813)) (node (lf 123156108083344) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3457387))) (node (node (node (lf 7305658333200028598407) (lf 16241279004) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 6510223433) (lf 66528305913909)) (node (node (lf 5570256915) (lf 12885729344) (lf 5570256915) (lf 5570256915)) (lf 12685090997) (lf 118761685926086) (lf 3522833)) (node (lf 50031738724379) (lf 1414163272303001626) (lf 12839352759550854397980) (lf 3293511)) (node (lf 1876137) (lf 118210990497927) (lf 8121032777) (lf 3228021))) (node (node (node (lf 2885804043) (lf 15435874339) (lf 2885804043) (lf 2885804043)) (lf 4362477585) (lf 63228026200147) (lf 66527500640313)) (node (node (lf 116560313360530) (lf 15369683030) (lf 116560313360530) (lf 116560313360530)) (lf 101717107859607) (lf 66526426865689) (lf 3178789)) (node (lf 85837127663781805736280084) (lf 33539064438813) (lf 12987084341976316379168) (lf 3408215)) (node (lf 127005875298439) (lf 14564335817) (lf 1630361895557480490) (lf 3506559))) (node (node (node (lf 95117487743115) (lf 1876142) (lf 95117487743115) (lf 95117487743115)) (lf 63225878470707) (lf 1089990970954121427) (lf 16443613405)) (node (node (lf 118207768879251) (lf 133055940280416) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023605) (lf 123709622493337) (lf 3162419)) (node (lf 6509830169) (lf 11806492703664571351088) (lf 1053968771944571042) (lf 3440993)) (node (lf 11879653513) (lf 128657491853515) (lf 1925295) (lf 133050571571216)))) (node (node (node (node (lf 4764852231) (lf 1335324) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 14832738445) (lf 134706483716307)) (node (node (lf 6493974569610265067656) (lf 119859250413626) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074931) (lf 16443416725) (lf 3227907)) (node (lf 119309428007049) (lf 136902151184537) (lf 120960977617098) (lf 3440961)) (node (lf 417827) (lf 1745101) (lf 15638257863) (lf 3285391))) (node (node (node (lf 92918464454791) (lf 12214255651) (lf 92918464454791) (lf 92918464454791)) (lf 8707709976289488486540) (lf 663569) (lf 136905641320661)) (node (node (lf 10403094675) (lf 133053792796736) (lf 10403094675) (lf 10403094675)) (lf 16443220149) (lf 118761685827734) (lf 3375385)) (node (lf 6107127819) (lf 103916399648923) (lf 15101305051) (lf 3342667)) (node (lf 1026919682631073954) (lf 1646665) (lf 136904835915945) (lf 3375481))) (node (node (node (lf 9597722763) (lf 16241279011) (lf 9597722763) (lf 9597722763)) (lf 106114751783081) (lf 63228026183699) (lf 13872528070709319761976)) (node (node (lf 1677910023) (lf 136353804124246) (lf 1677910023) (lf 1677910023)) (lf 101167352135830) (lf 66526426767385) (lf 3309861)) (node (lf 1288047087359016974) (lf 11658630518499183001628) (lf 123709890896033) (lf 3539287)) (node (lf 1384489) (lf 15638012041) (lf 130307900137643) (lf 10939924496))) (node (node (node (lf 1140973579) (lf 16644423800) (lf 1140973579) (lf 1140973579)) (lf 92487031319405306755432466) (lf 1744981) (lf 16376496348)) (node (node (lf 118209782145171) (lf 15704342629) (lf 118209782145171) (lf 118209782145171)) (lf 94298575369917379513745432) (lf 136904298930329) (lf 3359031)) (node (lf 18143888220177) (lf 106115557171377) (lf 860261) (lf 3539297)) (node (lf 15637749897) (lf 5436448843) (lf 7315726385) (lf 10939990040))))) (node (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 10994520700901422022666) (lf 7315529805) (lf 1657395038865129552)) (node (node (lf 96216999387275) (lf 119858981978166) (lf 96216999387275) (lf 96216999387275)) (lf 133603213615283) (lf 7852466261) (lf 134156258083004)) (node (node (lf 963870386017198214) (lf 16644874360) (lf 963870386017198214) (lf 963870386017198214)) (lf 106115288719529) (lf 1794139) (lf 3211577)) (node (lf 53328528744465) (lf 106115490054304) (lf 1941733) (lf 3408231))) (node (node (node (lf 13355786375) (lf 14362001436) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 183623811153990) (lf 134156727763122)) (node (node (lf 1204243) (lf 128655343566906) (lf 1204243) (lf 1204243)) (lf 4094074901) (lf 47834326425623) (lf 3350935)) (node (lf 7969822190145161560200) (lf 9150449853405433495704) (lf 1810525) (lf 3178821)) (node (lf 1859747) (lf 5839069255) (lf 15503777959) (lf 3506545))) (node (node (node (lf 756688309946753158) (lf 12886237248) (lf 756688309946753158) (lf 756688309946753158)) (lf 11745452175) (lf 123709085524113) (lf 16712114357)) (node (node (lf 12013756563) (lf 15435874371) (lf 12013756563) (lf 12013756563)) (lf 30239992635415) (lf 53332287348809) (lf 3522845)) (node (lf 120409073868939) (lf 103366643761306) (lf 1008927827197329612) (lf 3490127)) (node (lf 10847144904496058220550) (lf 5973352521) (lf 1925227) (lf 3219847))) (node (node (node (lf 13624270987) (lf 12483674170) (lf 13624270987) (lf 13624270987)) (lf 797232803100295312) (lf 133605092925651) (lf 136904835801273)) (node (node (lf 3691175955) (lf 128657491050586) (lf 3691175955) (lf 3691175955)) (lf 35737953558581) (lf 123709622509769) (lf 3326247)) (node (lf 1318945) (lf 12685107373) (lf 123709555343520) (lf 3473755)) (node (lf 7046832169) (lf 7181393995) (lf 7315742765) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 10201374744) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 14832738507) (lf 1657395038596497456)) (node (node (lf 95667176464522) (lf 126456051843126) (lf 95667176464522) (lf 95667176464522)) (lf 133603213598867) (lf 14832804051) (lf 8658034753)) (node (node (lf 84628054252200188107210760) (lf 133056611369066) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297257) (lf 1558296054712647706) (lf 3440955)) (node (lf 123708011454617) (lf 614467) (lf 57731273482279) (lf 3342697))) (node (node (node (lf 11208417415) (lf 1875996) (lf 11208417415) (lf 11208417415)) (lf 12684992683) (lf 1712209) (lf 2007157)) (node (node (lf 3422740499) (lf 117660629778496) (lf 3422740499) (lf 3422740499)) (lf 12685058227) (lf 1540278906820018198) (lf 3547567)) (node (lf 3959660571) (lf 33539064487963) (lf 51133398294557) (lf 3342661)) (node (lf 1482915) (lf 6912794631) (lf 7047274569) (lf 3473779))) (node (node (node (lf 1006739467) (lf 14631067738) (lf 1006739467) (lf 1006739467)) (lf 4362477613) (lf 1728595) (lf 66528306077785)) (node (node (lf 15944596496403) (lf 119861129461846) (lf 15944596496403) (lf 15944596496403)) (lf 1396146124410372118) (lf 66526426882073) (lf 3473695)) (node (lf 119859250946186) (lf 35738222026797) (lf 53332287299617) (lf 3293523)) (node (lf 127005875314855) (lf 14564270279) (lf 1630362445917470794) (lf 3408255))) (node (node (node (lf 7453250302387237781643) (lf 14631157850) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439150206995) (lf 120410953375891) (lf 1121530463204868280)) (node (node (lf 5838921751) (lf 15369764960) (lf 5838921751) (lf 5838921751)) (lf 66524279136297) (lf 119311441666201) (lf 3309867)) (node (lf 6509830173) (lf 1581121) (lf 106994141352965631956762658) (lf 3342685)) (node (lf 11342766217) (lf 129207314784459) (lf 15906480301) (lf 15369109520)))) (node (node (node (node (lf 4764803079) (lf 133051108442136) (lf 4764803079) (lf 4764803079)) (lf 6862972516324592599178) (lf 15906513101) (lf 1666395641519816754)) (node (node (lf 82209907429036952849072136) (lf 105565599039546) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8929061900174174208146) (lf 16443449557) (lf 3162371)) (node (lf 119307280507017) (lf 136901614280857) (lf 121510733439131) (lf 3277117)) (node (lf 123158188531864) (lf 1679561) (lf 1612345298024710182) (lf 3178861))) (node (node (node (lf 1122313) (lf 16643981340) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 663625) (lf 13724904574675183108148)) (node (node (lf 5570453523) (lf 15369502784) (lf 5570453523) (lf 5570453523)) (lf 12416622741) (lf 972895731106496662) (lf 3424531)) (node (lf 3959644179) (lf 1414163272302936090) (lf 12839366271999003951132) (lf 3342663)) (node (lf 1482925) (lf 127008023044231) (lf 8121032745) (lf 3309941))) (node (node (node (lf 5033287691) (lf 15436374118) (lf 5033287691) (lf 5033287691)) (lf 11215908654132547092496) (lf 63228026216531) (lf 13872528070710125199448)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 100617327796375) (lf 66526963769417) (lf 3195173)) (node (lf 85837127663781805736280076) (lf 35738221977629) (lf 12987084341976047943712) (lf 3424599)) (node (lf 6715398561535624495238) (lf 15638077641) (lf 15906726115) (lf 3539327))) (node (node (node (lf 112709673787531) (lf 15436464230) (lf 112709673787531) (lf 112709673787531)) (lf 63225610002451) (lf 981902380739747986) (lf 16443613373)) (node (node (lf 100615582834823) (lf 136354475212896) (lf 100615582834823) (lf 100615582834823)) (lf 66524816023593) (lf 136903762026649) (lf 3277107)) (node (lf 4362346513) (lf 11806492703664571351072) (lf 1089997568963535010) (lf 3473761)) (node (lf 15637815465) (lf 119860459298954) (lf 1892527) (lf 136349106503696)))) (node (node (node (node (lf 2617434119) (lf 1425436) (lf 2617434119) (lf 2617434119)) (lf 3288703019) (lf 8707854109071898132620) (lf 134706483585203)) (node (node (lf 7674638247921714299016) (lf 123157785346106) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187605) (lf 1761367) (lf 3260675)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 120960977617050) (lf 3473729)) (node (lf 811043) (lf 1876173) (lf 15638257831) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 12215148598) (lf 92919001391241) (lf 92919001391241)) (lf 97318524510375) (lf 6510223437) (lf 136905641320629)) (node (node (lf 12013707411) (lf 136352327729216) (lf 12013707411) (lf 12013707411)) (lf 16443154581) (lf 118211594469526) (lf 3522841)) (node (lf 6107389979) (lf 103916399583387) (lf 14832853205) (lf 3359055)) (node (lf 1368103) (lf 5436416071) (lf 136904835670185) (lf 3424633))) (node (node (node (lf 10403029131) (lf 16241680498) (lf 10403029131) (lf 10403029131)) (lf 97318524493969) (lf 102157552558725185994768402) (lf 113643749955257345633878072)) (node (node (lf 3691192343) (lf 123159932829786) (lf 3691192343) (lf 3691192343)) (lf 828762948696850582) (lf 103972048106303450790821912) (lf 3326245)) (node (lf 157232310468630) (lf 106115557187765) (lf 123709622460577) (lf 3211609)) (node (lf 3288670247) (lf 8560262142083443769480) (lf 15772442795) (lf 11678122000))) (node (node (node (lf 1140973575) (lf 102266795671606) (lf 1140973575) (lf 1140973575)) (lf 102816619602099) (lf 5973385299) (lf 16376496316)) (node (node (lf 118209782145159) (lf 15705350250) (lf 118209782145159) (lf 118209782145159)) (lf 94300641405253634983526424) (lf 136903761928345) (lf 3408183)) (node (lf 35736342732825) (lf 106115557171361) (lf 893029) (lf 3162467)) (node (lf 8560118009301034123400) (lf 6241755211) (lf 8657936465) (lf 11678187544))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a248ac46d0969 0x95443449178afe 0x10e421349198fbe 0x17a248ec8f71237) (w 0x15fc303860f0452 0xe341c98590923f 0x6640cf85929243 0x24961ea83a29247)) (q (w 0x183a493c2550fed 0x1f343c249299232 0x1b263e686c89257 0x24be0af892d8e36) (w 0x24c647885ad11ed 0x1c6a499c4db1025 0x4fc0af49358f9a 0x23ac455817b126f))) (q (q (w 0x1c8e35787229273 0x24ce486893311e1 0x1b441bd86ad0e41 0x24f63e087be9277) (w 0x1f043d0493f8e3a 0x227a4a1c7bf1283 0x1abc3e14945827e 0xe8a4a3c6d30cb6)) (q (w 0x16b443b44ef89de 0x1efc3e087749293 0x253632d85571297 0x195a4a7c17b0aad) (w 0x4fc45249518b5a 0x1b243b9495391ca 0x1ac43e5868892ab 0x255e3e687bc8d63)))) (q (q (q (w 0x1dcc4acc7cd0f95 0x25762ab895b8d12 0x25442c8892b0f79 0x1f34385495f8b5a) (w 0x258622187f08e17 0x6a439687710db9 0x1aac3c54963872a 0xb724b3c59712cb)) (q (w 0x25643de496983da 0x25444b5c68912b3 0x255e4ab86fc92db 0x24924b7c2e505b9) (w 0x1f343cf4971881a 0x25ce344860f0f96 0x1e624bac6af0da5 0x17a436c87998f76))) (q (q (w 0x1e6439549778352 0xd1a3ccc3950bd2 0x1f5434449798252 0x1a2435787d692f7) (w 0xd44414497d8da6 0x35c16e497f86ee 0x260e0df82e29303 0x5824c2c0f90979)) (q (w 0x16b44944987827e 0x262632a860e9253 0x1dcc3cf837b0aae 0xa3c008498b8e36) (w 0x1f1437a498d834a 0x9ee0d4827b0daa 0x12f237ac2ed0591 0x58a4c7c3cd07aa))))) (q (q (q (q (w 0xa424c8c17501be 0x8c433f4993855a 0x14f44594995845e 0x12344b849979162) (w 0x148428f85630aca 0x266e31d86269333 0x24b61bc892d02c5 0x424cec3130379)) (q (w 0x1dec3bc499f9096 0x268e3d287449343 0x269e21589a58fa6 0x241c18e84fd0ce5) (w 0x1d1a4d4c5850b12 0x1aa438047478ef6 0x1c064aa85548d53 0x1dcc4aac7cd0ec1))) (q (q (w 0x26b635687109357 0x1da2386c7c90e19 0x1a5444f49ad935a 0x1a5445849af912e) (w 0x213c00849b191be 0x211e4238010909f 0x424d9c8530021 0x1f4434448439086)) (q (w 0x26de2a183a2936b 0x8d41c449b98a8a 0x26724ddc36b0d06 0x1394277499d8632) (w 0x26f629e899889df 0x161c2c4836d0cfd 0x5324dfc1b90376 0x1bf20a6c14f0016)))) (q (q (q (w 0x255c166414f8f9a 0x24fe49f865a8dfb 0x1c0a4abc14f0e35 0x1b4416689c18d5a) (w 0x161c2c4867c9387 0x159428e8971138b 0x1f043ab49c78a7a 0x12b44e5c6cd1393)) (q (w 0x273e3e68752939b 0x1aa436649d18f7a 0x192c20b867c93a7 0x20fc00849d58746) (w 0x275e4e48742907f 0x27661b582590711 0x22bc44282ed11b9 0x27760e982e293b7))) (q (q (w 0x22524efc5410745 0x278644488850992 0x1b424f1c9cf0ee5 0x13c433646ad8d5a) (w 0x22cc17688f68da3 0x1f1c36b49e59112 0x6f2383c1a90e0e 0x212c436835f04ba)) (q (w 0x279e119889b11aa 0x26624f4c2590379 0x27340ae4999938a 0x9f435086f693d7) (w 0x212c0de46a18db6 0x1c9c1ca46f791aa 0x68c0d283429097 0x161c2c4867e93db)))))) (q (q (q (q (q (w 0x26764f6899d13df 0x1b7a4f6c36b0711 0x19b2353c1a90d4e 0x9744f446df8c76) (w 0xe14116834293d3 0x162431249f186c2 0xd124fac58313e7 0x69417149f786c6)) (q (w 0x1c3437f49f98342 0x27ee31d86248dff 0x1dcc4fec7cd0e7d 0x28063e4876293ff) (w 0x18ec3344a038eaa 0x1a2c34988be940b 0x28264d186ce940f 0x1a4447b4a0b8856))) (q (q (w 0x1a3445f4a0d8d16 0x1a3c47b4a0f9166 0x27b2507ca0f0d2a 0x23bc43881bd13d2) (w 0x7dc0de485390a6 0x8cc3368671057a 0x6840d282da93d3 0x193427e89a913d2)) (q (w 0xc240c783870716 0xaec24d80d493d3 0x27b650581628577 0xaea508c9cd02c5) (w 0x115c47242bb8176 0x24d43e54a139216 0x20c250ac68906f2 0x22a250bc8a506a2)))) (q (q (q (w 0x22f250cc83506a2 0x165250dc8b108ae 0x24ec0b14a1d8b5a 0x241438382fe943f) (w 0x288641d801085ff 0x23ca4fcc9f90021 0xac406a4a238ad6 0x20ac09888de8563)) (q (w 0x160c2c48622944b 0x28a60d081d8944f 0x28ae452812f1061 0x58a3eac77b0fa9) (w 0x9fc1a14a2d92fa 0x16243354a2f86be 0x1aac3d14a318b0a 0x21b4264887c9467))) (q (q (w 0x1e463e68790946b 0xc8e19381b30645 0xc9e0d881b70649 0x1c3c3d6c7c10f59) (w 0x184032809c946f 0x1ea63e687a880cb 0x147c292840f07f1 0xab415a83449473)) (q (w 0x28f60f986f69477 0x1b5451fc7c50d2d 0x196a520c1a90006 0x1f243d54a438c62) (w 0x1eac3e48786948b 0x1a6434b80028f0f 0x1a66116821a8d2f 0x1eae17582ed1031))))) (q (q (q (q (w 0x291e43282ed10d1 0x15da357c6af0e25 0xdea2bbc1a70b06 0x16b432e471385da) (w 0x1aae355871e9493 0x1e8a525c62f0cf9 0x9d444f46ab8d56 0x18bc1a58680949b)) (q (w 0x16b4221860e949f 0x277e29f89de94a3 0x11bc2924a538a3a 0x125c3254a55828a) (w 0x255e4ab82ca94af 0x296630a85e31495 0x147a52dc517068d 0x1e943ca4a5d828a))) (q (q (w 0x1a0c15e867c8f2b 0x19f415e864a94bf 0x9d419a4a618d06 0x1e4e3e4879294c7) (w 0x1a0a532c49108f1 0x1f143a54a678932 0x1642534c7270e97 0x1f1439c4a6b8b56)) (q (w 0x29b61b186808e73 0xeea537c2f1117d 0x12fc25c8a71879e 0x29d6236852494e7) (w 0x28a253bc7c10f11 0x14ec1d1496992d2 0x29ee29d851c94f3 0xbc42d686fd0cb1)))) (q (q (q (w 0xbc01984be8dfb 0x29fe24a83a294fb 0xe8a540c0c10971 0xe8a541c4e109ce) (w 0x158425e840d079a 0x2a1e27c83a2950b 0xca2544c26905c5 0x103c28f4a8b8362)) (q (w 0x14e629c8a78951b 0x21a253cc4cf0cb5 0x15ac45d4a8f8bea 0x29642e74a919172) (w 0x16ac317866894b3 0x2a5615683209527 0x19a433681fb0b89 0x2a660fb8670952f))) (q (q (w 0xb8a54dc7950ba5 0x1ff40084a9d92d2 0xe2c15a83888ffb 0x1e863d0860e953f) (w 0xe540018a3f0e4d 0x17dc2fa85748e4f 0x9ac1398a40947f 0x6ae0d580109543)) (q (w 0xe241c381f30649 0x2a9614582e29547 0x2a9e2b384150ac5 0x2aa61cb839d0a06) (w 0xe8c24b85f10cf9 0x2ab62d5866a9557 0xd1a557c28b0691 0x8cc1c34ab186c2))))))) (q (q (q (q (q (q (w 0xf542b14ab38716 0xd2c3414ab58aca 0x2ae624b867c956f 0x2aee4678135104d) (w 0x15d255ec5bf0cd1 0x10c1d145758b06 0x110c2ab4043836a 0x2b063bd87a6957f)) (q (w 0x2612561c46d0971 0x1264311498589de 0x2b1e234851f158b 0x19b2564c53d0d01) (w 0x12e20fdc66903f6 0x6a2565c4bf079e 0x107404f46a18d42 0x2a342924acd882a))) (q (q (w 0x31c19e8148951b 0x2b46070815e959f 0x1b2a569c28b0c59 0x11142b24ad58f92) (w 0x256432d4ad78322 0x256c2a949598d12 0x2b6e50087ce95b3 0x43a56ec6890a1a)) (q (w 0x1c9a56fc03905f6 0x12e2570c3e307d2 0x1ac1fc4ae389d2 0x58a572c51f0a3a) (w 0x192a573c2cb13a6 0xdda574c2b30c3e 0x155a49fc68f127e 0x1d8a4f1c4ad13c6)))) (q (q (q (w 0x144449b8ad595aa 0x11443934aeb827e 0x1f4c3444aed88b2 0x1e2c578c7a515df) (w 0x13ec27a83a28f17 0x2a1e2798a8695e7 0x2bd61f381310a21 0x2bde15982bd0685)) (q (w 0x1fe257cc12f02bd 0x12a57dc7d902d6 0x2bf605280a10046 0x2bfe3ff82f90cb9) (w 0x1892560cac10ef1 0x11043034b018516 0x9a43134b038b5e 0x2c1e4ff8426960b))) (q (q (w 0x27043ad4b098aae 0x2c163178b049383 0xb2a585c34510cd 0x2c3e0af8b0d93a6) (w 0x2c4625589cb02c5 0x57a589c4390c0d 0x10d42ab49cd939a 0x2c5e0f58a28962b)) (q (w 0x2c663c085710b21 0x1d6a58dc1750ffd 0x12b43eac6890faa 0x2c7e3e78688963b) (w 0xb82590c52d103d 0xe52591c1cd061a 0x1e2c2c8472f8e5e 0x10bc2b0478b8b5a))))) (q (q (q (q (w 0x2c9e2eb8622964b 0x2ca6072818913c5 0x2c9a3adc77b0eb5 0x3bc58e4b278c82) (w 0x2cb60c684489657 0x159a597c5610ac6 0x10bc2134b31831a 0x20407789ec9667)) (q (w 0x59c0c6842f0fbe 0x1f5a59ac5630ac2 0x1a2419c8b378d5e 0x25444a186069673) (w 0x1c124a1c8770b5a 0xb2c3eb87058e4a 0x2cd43ff4b3b8d12 0x12d401884b8966b))) (q (q (w 0x2cfe0c48ad8967b 0x250a5a0c3110cd9 0x63c1c349438872 0x10bc0b385649687) (w 0x1e7c366860702be 0x1d4c3ab87cd0f82 0x13042678b34968b 0x2cf41dd84b4966b)) (q (w 0x2d261878670968f 0x15825a5c4e9152d 0x17ac1d14b4d89d2 0x28a2593cb2710ea) (w 0x2d3e16d82dd005e 0x2a5a5a8c3110ffd 0xe8c2468b538922 0x2d5659388750bd6)))) (q (q (q (w 0x181c3d1caf10f45 0x16b42f186910872 0x21dc4388b5510fa 0x2d5e077815e95e3) (w 0x2d6620d84170ac1 0x2d4e1d18a8716a5 0x21a25adc96b0cb9 0x10f417c87df15ae)) (q (w 0x1e7c3de86070cba 0x1ffc34487cb0f9a 0x130443e85ad09d6 0x10f44a0860a96bb) (w 0x12a43ef89190eae 0x140c1d5818f031a 0x15842608b5d10da 0x2c9c22785e30aca))) (q (q (w 0xe7443e85ad0d16 0x1ffa305c4170836 0x197448c82f9031a 0x21a43cf87bd0c12) (w 0x2d543058af08eaf 0x2d14254460b90ee 0xeac26780e10262 0x16b459787ff103e)) (q (w 0x1234247886f10da 0x182c1d1846908ce 0x2c9c22785e310ea 0x2d5443e868b15e2) (w 0x16b42c8460b90ee 0x2bc60f982e09283 0xb6a593c9c90955 0x31416e4b45860e)))))) (q (q (q (q (q (w 0x2d465a8886496ab 0x182a395c72b0729 0x63c3ff460b8be6 0x2d7e4ad855096bb) (w 0x182c31d867d0a4e 0x2d8621c8b470982 0x2c6a5b1c63b0cf9 0x2d9641d801101ea)) (q (w 0x2d9e21c84c116bd 0x21c45b4c4e9168d 0x5bc40f4b6196c2 0x21c44dc8b6296d7) (w 0x15525b6c8750d22 0x1f2c3e6877302de 0x2dbe40f84390d12 0xfbc53d4b718a4e))) (q (q (w 0x16bc3b88b1894f7 0x640018aed0d46 0x12a425683e908b2 0x1cfc3a9891b0856) (w 0x1dcc3bd87cd0f1a 0x10e41d585510ef2 0x1cfe0f885c48b5f 0x130443785af10e1)) (q (w 0x2a5c29389df0a8a 0x20e4435863b16c6 0x21dc2e3861110e6 0x21b443a83a307f6) (w 0x16be3058b6d16c2 0x14123a9c13f0a21 0x1de625a84bf01f6 0x188a396c72d0729)))) (q (q (q (w 0x1644317878d8ad2 0x1f043de878912a2 0x1a2c3e587d10f9a 0x21f434586890b5a) (w 0x1f0411487a08f13 0x250c3cb87bf0bd2 0x1dfc31787c50cae 0x21ac2b485710c46)) (q (w 0x171c30888731072 0x10e443b85ad0d16 0x1544293867c8bd3 0x1e1431787cd0ee6) (w 0x16b4345859112be 0x292a3c2c43910ee 0x1ef42a889510a4e 0x1304358868b0ee6))) (q (q (w 0x182c4388b470872 0x21dc2d7887d0d16 0x13044b586568f43 0x26e433e862f168e) (w 0x1a2c43a860b0f42 0x21dc2d7887d0b5a 0xeac2f487848f43 0xfec43b860b146a)) (q (w 0x24a22f4c86d10fa 0x10bc222818f0f46 0x133c2b085630ffe 0x21f434587890982) (w 0x21c44dc83ab10da 0x21dc3d0886d0bd2 0x16be2d788750746 0x15522f4c2290f31))))) (q (q (q (q (w 0x1e16040842913fe 0xe523c4c131103d 0x12545b1479994d2 0x18f43058875152e) (w 0x1da63bd87688f43 0x14923d0c7a10b5d 0x2cdc34447a3828e 0x1d8649a87608f7f)) (q (w 0x16ba3e8c0ef0595 0x1e2c43b49358c82 0x257e4b688769287 0x1f340c7879f1251) (w 0x1a2426787cb0ffe 0x19f23e5c87712be 0x182c49a85af092a 0x21b41d5878a8f9b))) (q (q (w 0x188c2b4887d10ee 0x1f3449a87a1168e 0x1efe3df83348f17 0x19043e6c5430cf9) (w 0xe1249ac68d10e2 0x24d43c549ff8696 0x182c2d787a110fa 0x1a2404089a68b5f)) (q (w 0x1a2456d850e8f17 0x159a49ac1350f43 0x19f24d3c565092a 0xeac2134a699372) (w 0x2c661d5891a95b7 0x250a2d7c5f30b5d 0x4c42874b378756 0x1a243e787c90ec6)))) (q (q (q (w 0x1f3e0408a2c8ec7 0x29a25b0c7d50951 0x16bc30588750c3a 0x26964d2868896e7) (w 0x10342b084c112bd 0x18bc248887d0746 0x17844dc8a6916c6 0x2dcc2d7860b10ea)) (q (w 0xb8c0f681d896eb 0x274425441d985ba 0x21945238b350cba 0x31410b81d906c6) (w 0x11dc2d680070016 0x124430f822f10fa 0x26e4534868316c6 0x20ec43683ab16ea))) (q (q (w 0x16bc227860b10ea 0x113c3b141d990ee 0x16bc437881f0a4e 0x20ee0408160842f) (w 0x1b4c40f89d18262 0x1a243ef87d70e4a 0x187c53446d382ce 0xe942154b3590ea)) (q (w 0x35c3d284bd0e8a 0x1d163448a2d0fa6 0x2dd60b387d38102 0x158c21784450fbe) (w 0x257c43e4b778ac2 0x18bc5bb84c109d2 0xe8c10b8b350c4a 0x182c43a81d908ce)))))))) (q (q (q (q (q (q (q (w 0xb6a0eccb730b5e 0x1e2a10bc2dd005e 0x1f7c21788770756 0x1e2e29d8561088a) (w 0x257e0408a0b02c1 0xeac3c584c116c1 0x11b4234886d0746 0x16bc227887503b2)) (q (w 0x1a2c43e41d990ee 0x76459acb6d0f17 0xc2c33641d98c16 0x2fe05f82b08c17) (w 0xa5a158c1a70ae9 0x6840eb4297834a 0x15d62c4864a83af 0xa522bcc1a70af1))) (q (q (w 0x68c10d4295834a 0x8660d182188437 0xa4a0edc1a103b5 0x6941484293834a) (w 0x17c62c385f08523 0x17022e1c5850b85 0x16142e245c18b0a 0x192e0d289928b8b)) (q (w 0x295a4c9c36f1231 0x68c34c4a578b12 0x28fe0d38a3e8d33 0x822574c58915d1) (w 0x1a2c4a842098336 0x18de2c0863692a3 0xec24a7c695129d 0xe3c1f643b1871a)))) (q (q (q (w 0x16e62be85b887db 0x9f231cc5810c71 0x6640e2427d833a 0x118e1c88462838b) (w 0x118222fc39108bd 0x66c10344618722 0x71e0cc81c6840f 0x15b22b7c19f0add)) (q (w 0x67c2b8456d833e 0x2c8e07b8b228ae3 0x2afa4cec3631339 0x67413d4abf8d22) (w 0xbfe43082fe84f7 0x2bb2570c38f15c1 0x132c5944aed8722 0x262e347898a9653))) (q (q (w 0xa4eac9c513a9 0x1a9400146a38d46 0x1a6e34d80028d4b 0xa34ec69d0005) (w 0x1adc05c40038d3e 0x1a7e36a81a88173 0x6a235bc6d70351 0x1b6c0d446d58db2)) (q (w 0x6a636e81a88daf 0xe52155c6fb0555 0x1f5c34443958e52 0x1b0e3e486c28d13) (w 0x2e2155c7c90555 0x1e9435940b98f82 0x1b163bd86c48d67 0x1afa35ac7250d69))))) (q (q (q (q (w 0x1c9436346bf8e4a 0x1b663e2877e8d8f 0x1ae236dc7c50e61 0x1f1437046b98f8a) (w 0x1b863e286e88dbb 0x1a6a374c7c70dd5 0x1f1c35b469b8f8e 0xe563e383948d6f)) (q (w 0x1a72375c7bb0f69 0x1eec36a469d8f76 0x1bee3dd872a8dab 0x1b5a001c79d0005) (w 0x1dc439a46d78f3a 0x1ca63b8874e8e4b 0x1cb2351c7710d45 0x1c64373472b8ee2))) (q (q (w 0x1bc638c86f08dcf 0x1a92384c7190e11 0x68400846a58e32 0x6be0d780108343) (w 0x420d3c1a70021 0x69400841a38346 0x6b60d68010834b 0x4238cc8570021)) (q (w 0x2074008472d90be 0x1cd643180108e63 0x423a7c85b0021 0x240de40118fba) (w 0x3600681bc8013 0x15ba007c00f0379 0xe4c2b641bd8726 0x15be1c985708adb)))) (q (q (q (w 0x15b20dec57b0379 0x15ec2b7456d8af6 0x15c62c185788adf 0x2ba22bcc583147d) (w 0x105c2f847718922 0x1dfe34589288ef7 0x2bfa16fc2df10c9 0x10b23cec4c109d6)) (q (w 0x268c28984af02b6 0x26d45778a011392 0x17cc0ec47a5963e 0x1ed61f38ada83b3) (w 0x1d023ddc1d90bf1 0xb4c32547419402 0x1f161b886588f83 0x6923e3c0cb0c49))) (q (q (w 0x11da3e4c00d0012 0x2cea3e3c6230f8e 0x144a3ebc2f101be 0x207609f87dd87ce) (w 0xbe442bc35106ed 0x217e09a881e90b7 0x2b72431ca01163d 0x26943da492987ce)) (q (w 0x2b6e0348218947f 0x2a7600380c51539 0xd1456ec0690295 0x2bfe358871a95d3) (w 0x1be25b0c4b105b9 0x1ab456846f98d46 0xfc42904b6d92f6 0xd44097833496e7)))))) (q (q (q (q (q (w 0x2de607084aa96ef 0x105c59a4b7b8faa 0x2dfe040816296fb 0x2e0e3ef8b8181c2) (w 0x2b125c2c13116ad 0x12443164ac5891e 0x28240b04b878c4a 0x25ec3b48af49713)) (q (w 0x2e364dd8aaa9717 0x1f320a0c141040d 0x2bbc3ca85cf0bc6 0x21bc32083e70ad2) (w 0xe8c2a1887915ca 0x188a5c7c1d910ea 0x21d41d18b8f0c82 0x1bbc0a08696971f))) (q (q (w 0x894205872b1096 0x144c02a83ad074e 0x109c2e785d50a1a 0x268c3ca87690852) (w 0x21ac4398aef12f6 0x17c20a0c3e71072 0x2e4e3408b918472 0x4e435147cd8f9a)) (q (w 0x144c3c083ad00a6 0x1da40de8429084e 0x2bbc4bd81411346 0x18441f3883910d6) (w 0x21b423e858b10f2 0x21bc2a18561085e 0x113c2348467091a 0x1eec43a83a3171e)))) (q (q (q (w 0x113c3c6414183b2 0x11da3c6c5130b9e 0x15a43164b8f818a 0x2e5e57f837a972b) (w 0x2e6600784770c45 0x1d425cdc1e304f5 0x245104b9d8d4a 0x189a5cfc00d001e)) (q (w 0x10a25d0c269089e 0x25ec1f387470102 0x2e8e21784450fbe 0x2e962a288790ac2) (w 0x29025d1cba310f1 0x3a41ab835905ee 0xde41bd801900fa 0x1ab438d816102be))) (q (q (w 0x2e9e4c9897b0d62 0x207c43487df0262 0x15940b3818f031a 0x21f45d285031746) (w 0xe7441c886b10e6 0x21b40a0854503b2 0x16642de8b989747 0x18ec1bf83690cd6)) (q (w 0x2e964be815e9733 0x1ffc0b380e10f12 0x105c2b0856509fa 0x15144368ba316c6) (w 0x17bc56d4ba38282 0x151434183450686 0x2e265c484289753 0x2eb63c48bab8102))))) (q (q (q (q (w 0x2ebe3ef8aa702ce 0x2eb25d8c2f112b1 0x1ffc3ef881f02fa 0x11141f38baf09d6) (w 0x2e8c0ec8879085e 0x10f45c44bad8282 0x2ebe0988b898102 0xf9c56b87df103e)) (q (w 0x2ece2a2856502ce 0x36424085b50e4d 0x144c32f80830032 0x24f40b0815f0a22) (w 0x1c6c38e86c912aa 0x18bc1a5878906ee 0x21cc43a8a690d06 0x15141fd883910d6))) (q (q (w 0x1e3232fc2f90282 0xddc38d89550f22 0x1e262f1834b0cee 0x2e523c6c28b1751) (w 0x144c2e78269089e 0x1c2c4aa8791066a 0x219c1a883770e36 0x18bc5d888650f1a)) (q (w 0x207c09887890d02 0x13041f3865f0bc6 0x21a417c856502ce 0x1ffc43e88791766) (w 0x15145d6856109d6 0x197e0ec8ba30282 0x197c5b184171699 0x197e0a085451746)))) (q (q (q (w 0x207c3c4c13115a1 0x1e360b3818f0ffe 0x25ba3c8c1711711 0x133c593496f84d2) (w 0x5743ff8b278d9a 0x75455280d701ee 0x288440f816b0102 0x1a0a5cac129028e)) (q (w 0x3bc5164ba386c6 0x207c432816b0102 0xb944ff4ba9972a 0xa6c2db827a93ff) (w 0x256432b82c5015e 0x1d6c35887bd0956 0x2d745534bad92f6 0x2eb25aec4c1099e))) (q (q (w 0xd2c19b83350406 0x2d7453486830c5e 0x2ea44338b1f0e1a 0x21e4308887310ea) (w 0x21bc29d87bb03b2 0x2d7609481410cbe 0x5b404080ef143d 0x2e5440f8865148e)) (q (w 0x19545d64a1f90d2 0x18bc1a5833506ea 0x183c2f38a690d06 0x1c3438d879f0c1a) (w 0x287c4338b1f0d62 0x21d45ae88691232 0x76443c861110e6 0x197c437853b0f76))))))) (q (q (q (q (q (q (w 0x21b409487df0282 0x1484227846d08e6 0x111420684170a3a 0x197c437853b085e) (w 0x1e4232ac87d0282 0x2a3428e812907c2 0x1f7c3ff850308da 0x15941ce8ad7031e)) (q (w 0x285250fc53b0ac2 0x104434149939326 0x264c094834b0a42 0x207c3ef853b174e) (w 0x21cc4368503031a 0x21f41ce883910d6 0x14ec2b0856502ce 0x21bc32a8a1f10d2))) (q (q (w 0x24fa523c1410cbe 0x29a4341862f0696 0x1ffc28e82f90822 0x21a452384eb08da) (w 0x15840b384c1143e 0x21bc29d88750aca 0x195443e81410cbe 0x24fe0f582da8cab)) (q (w 0x4a450fc44f0a3d 0x1d6c0708ad10956 0x1472523c97b0d5a 0x2d342368b5d881a) (w 0x16f40064b958a76 0xd8c1bf866b0292 0x4a45b64ba786d2 0x158427e87ff02ce)))) (q (q (q (w 0x104420b85210aca 0x19545ca886d16c6 0x50432f886f0a76 0x195623884be8283) (w 0x1f3232fc3b7097d 0xe8c3e6c6410a86 0x2cd20ecc1d910ea 0x2ea60a081d90836)) (q (w 0x14742908473174d 0x21a431d86811732 0x2cd434984110bde 0x21f4274839d10ea) (w 0x15843dd85650d16 0x5040ec8b7d1752 0x76643a89b68283 0x10aa3ddc16b12bd))) (q (q (w 0x2b8203fc07f075e 0xe9421349b788ba 0x2df61728386966b 0x2e663ff813116d9) (w 0x2e7a5d3c167031e 0x2ea643a83150636 0x143a5d6caff06ed 0x6345cc4bb395aa)) (q (w 0x12a25ccc1670892 0x3b42128ae1099a 0x1ab45d2816101d2 0x2804289897b0eb6) (w 0x12443404bb5963e 0xddc25c834b176f 0xbe45d2871b01ae 0x21a43ff81310d62))))) (q (q (q (q (w 0x112440f8191031a 0x59c2b088750746 0x2c3a5dcc1d90ac6 0x7642b14b0f84ea) (w 0x2ef65cc881e9777 0x21b25dfc0d70979 0x7642b08bbd1772 0x2c9a5dcc87d1776)) (q (w 0x1ffc22b878d01c2 0x178c3034b27831e 0x26025e0c67d177b 0x2524303498184d2) (w 0x19f45c685e30be6 0xe8c24b86b10f3e 0x14c289494990ea 0x1a7c57086970852))) (q (q (w 0x94c2da80db01c6 0xdd430384ab049e 0x28043a3875b0c66 0x25ec4ac871b0f3e) (w 0x21ac43986b1163e 0xbe421784571072 0x19f41a585e310d2 0x159421789490d02)) (q (w 0x125c26081d908fa 0x138443684f50ffe 0x50443d88750746 0x2eb206dcbb910fa) (w 0x21a417c86810696 0x1ffc06d8167164e 0x138427a849710da 0x76443a83a31772)))) (q (q (q (w 0x36e0a0887b10fa 0x2c4223ec62f0c29 0x252626780e102e2 0x2ed2593ca450c29) (w 0x20e4439881f0262 0x293c32d4b8d82ce 0x273c39187bd06ee 0x25f40b04bb98eba)) (q (w 0x1e543ac4bc38262 0xeac2b584a90b9e 0x21da5e2c45707ce 0x2044f54bc78be6) (w 0x2cb43ff49eb8756 0x3045104b2d899e 0x1ac5e4c4b9167a 0x11945e5c51d0a3e))) (q (q (w 0x76443a83a3179b 0x113c5dc84aa979f 0xbe45b681290a3e 0x63443487ff01c2) (w 0x2cb40b384490322 0x158c2b08bcf10da 0x36c437887d03b2 0x1ffc0408948965b)) (q (w 0x25f441d4949831e 0x15400e8a409773 0x16dc13c8271043e 0xcd419b8429084e) (w 0x1abc3a386070c1a 0x1ac4344897b0f3e 0xd2c1b185e310ce 0x21ac4398ac90cfa)))))) (q (q (q (q (q (w 0x5cc5d64bcf9072 0x2f4617c8ac90696 0x21a45e7842f0ac9 0x4a428e83e117a2) (w 0x5c45684bcf8a3e 0x2f3c0b38b6c97a3 0x21b43ff851f0252 0x138424684f5092e)) (q (w 0xe8c06d886f165a 0x21ec43e81d910ea 0x4bc41d40db8282 0xe2c125860e89c3) (w 0x99a328c2e50ca2 0x2cb61c583870466 0x1e7c3de86510cb9 0x2eea328c7bd0cae))) (q (q (w 0x21d41d180db09e6 0x2eee224856096db 0x19145c9cb930cf9 0x2da45cc886c979f) (w 0x2db42f98b53103e 0xe8c27981d90ac2 0x2e6643780db10ea 0x1a042f682b5173d)) (q (w 0x19140fd866d0cfa 0x7645e74bd390ea 0x2e6443a83a301b6 0x2b44094851e9733) (w 0x1a243ff8b5312ea 0x2db40b38b2f0be6 0x13cc5cc8bcd10da 0x21d41d181d901b6)))) (q (q (q (w 0x15842178bc0965f 0x19a42d581d916a7 0x21d41d180db09e6 0x2b9424886b10f3e) (w 0xe8c0ec8b99165e 0x2d5c5a840db90ea 0x2cbe1f0851c83b3 0x1d1c2578427089e)) (q (w 0x2d464da897b1392 0x183a5b6c44f0971 0x2a72355c37b0d56 0x27443ef4a9d8196) (w 0x21e45008af493a3 0x21d44dc4b99963e 0x105c52f89d4979b 0x5044eac0db073a))) (q (q (w 0x2804297850e94bf 0x2ed60988b1f176a 0x15825eac2bd0ae9 0xd1252fcbcd14be) (w 0x1d925e6c12904d2 0xb425f4bd78f5a 0x19f45ea868297b3 0x2684590855097ab)) (q (w 0x10b25edc43912f6 0x21d45cf4bdd80f6 0x1e663cc8460973f 0x1c9a5efc01d0761) (w 0x2c844384be1810a 0x2d7e21c8b5e97c7 0x2dba5f2c37710d1 0x2d9c4384b219642))))) (q (q (q (q (w 0x2f6e5ed887096cf 0x2c2a55cc4951571 0x2f725f3c129026a 0x2ae45ea4bdd874a) (w 0x109c3998bde9573 0x135c2a583950852 0x183c0f1865897d3 0x113c25a4beb8b6e)) (q (w 0x246c28683a517db 0x2fc60ef81a897df 0x12f425a80c508f5 0xc641898b9e97e7) (w 0x10a45ef842697eb 0x12b400c842c97bf 0xa9431b4bf7875a 0x119c3114bf98cba))) (q (q (w 0x2fe432b4bfb8c82 0x2ff607d84bc97f3 0x109a5ffc6430c49 0x1a92600c40507fe) (w 0x10ac21380570032 0x12a4256845b1807 0x1db43b786fb074e 0x300c3a84c058a6a)) (q (w 0x12a425680b108c6 0x302620883f8980f 0x302e21a83a7180d 0xe2c1b48265173d) (w 0x21a43ef89bb070e 0x30360b381850306 0x149c607c2e5103e 0x1ffc10e8bf49823)))) (q (q (q (w 0x60460681a910d2 0x21cc602872b030a 0x3016293883910d6 0x173c0ac86130955) (w 0x301420583ff0852 0x197431985b70b6a 0x24f44e48c1112b2 0x1d1c58f8793136a)) (q (w 0x10e44bd89a10aae 0x1bec3b68534980b 0xc644dd8b9e9827 0x18dc43487ff0532) (w 0x1edc0c28181181a 0x21ac439872b1826 0x188a60ac1670a4e 0x5642b484ab089e))) (q (q (w 0x102c1ff84290b9e 0x30444ac862f182a 0x21e4602887b1816 0x20e443588770be6) (w 0x2c7c3c989b51392 0x25ec4d085570e8e 0x21f44368a350872 0x184c6034c059642)) (q (w 0xeac4a889430952 0x20e44358c050b16 0x28d44368b2110fa 0x26d449e89c90872) (w 0x207a309c97b0e8e 0x117a309c6130a62 0x250e30b8615016e 0xfcc1f784ef1791))))))))) (q (q (q (q (q (q (q (q (w 0x28d643a851d0a3e 0x10ac213805707d9 0x149c60789589793 0x30164bd89a10aae) (w 0x30344348bf50ffd 0x8e440f81850302 0x30143178a4b0d02 0x268421c85570a4e)) (q (w 0x2c6a525c87d12f6 0x197a58dcb6501f2 0x11bc510465f81fe 0xfbc43a8a35130a) (w 0x41d84a3587e6 0x1ccc39d83ed1792 0x135c1ca86fb17d2 0x207a000c54b09a2))) (q (q (w 0x21cc2e380010a66 0x57a000c49f10d6 0x173459c43ed81ae 0x2e9460182790c36) (w 0xedc510814710ce 0x4a41f684bd074a 0x1474290844f08de 0x21cc3978be907c2)) (q (w 0x127c293883910d6 0x153426884d70982 0x1eb434489750a96 0x21dc4bd8747136a) (w 0x6a4138820687db 0x15410f86190dd2 0x193c2db87330e4a 0x10a45ef85d3089e)))) (q (q (q (w 0xffc57286070c1a 0x21e41f683fb0816 0x127c41c88730002 0x26d43d6854b09ae) (w 0x25ec3a38b1f0f26 0x21f45258aef1466 0x2c8443785270c26 0x183c20585e88003)) (q (w 0x17a62d683ed8c0e 0x21f443588730b8e 0x1c961d284bc8dd3 0xffc2e747338b22) (w 0x179c5f8440b8816 0x193c2c986070c1e 0x212c3a589430c66 0x21e42b5840b0e56))) (q (q (w 0x1e4c51980010dd2 0x2c7c5778a770f5a 0x20e44358873136a 0x135c5908613093e) (w 0x21f4525854b09a2 0x193e2368bca8003 0x1304327800110f5 0x21bc29386131496)) (q (w 0x1a9c3c740019642 0x1ba61d984b48c27 0xecc48d89df165d 0x2dba3a5c4b5074a) (w 0x2fc09140018002 0x292e1b183468f1f 0x12f2590c0830e4d 0xabc14a43b7876e))))) (q (q (q (q (w 0x2d961a48347165f 0x58404185330e4d 0xed425e454d8a9a 0x2fa619e86829797) (w 0xb2a5f8c70102bd 0x32423c4bf584d2 0xfbc53d8c058a42 0xb721f7c39d0a76)) (q (w 0x11e428e4a7b818e 0x2cde59b8876980f 0x12a2605c0ed15c1 0x113c2544c0f8756) (w 0x305612781a89823 0xe1c09282bb024d 0xe641e68bf28577 0xe641d98bf2982f))) (q (q (w 0x306e60b85669833 0x186260ec0d716d9 0xf842904c1f889e 0x219c1b183889843) (w 0x143c307824b10be 0x2c7c5778a011466 0x217e43785270b5a 0x275655a89d50ac9)) (q (w 0x306a3b1c4570ec5 0x21bc3b1886d09ce 0x149c4dc853d103e 0x4438887513aa) (w 0x18cc60a476390f6 0x290c4ac837b0e56 0x1d5c17c85b70b6a 0x20e4435887310d2)))) (q (q (q (w 0x26d449e86b102ce 0x1f7a2dac6890e46 0x1ffc2da81911076 0x1304356847909d6) (w 0x15844bd80c90252 0x104420b851d0a42 0x44388bd50bc6 0x1d8c0b3887d10f6)) (q (w 0x20ea3abc3fb073a 0x14bc3ef81311766 0x115c5c6818d103e 0x59c43e886d0a06) (w 0x443880db073a 0x1e742fe837a8a5f 0x59c43485b505f2 0x24f427587ff0982))) (q (q (w 0x16d63448723136a 0x207c2da819113a1 0x297c297897b0d5a 0x36c1fd875710de) (w 0x21f443d800110e2 0x1ffa297c76302ce 0x183448c818f1702 0x2bbc4bd8a330d5a)) (q (w 0x111c2dac7df02ce 0x178c3b18561085e 0xe64000887117aa 0xfe429047578a5e) (w 0x11e400580c90f3b 0xd2c56449d195ca 0xbe44ac83770c5e 0x2e0a4eac6890e46)))))) (q (q (q (q (q (w 0x1ab44ea88690322 0x4438887d12f6 0x13ec4eac7ff02ce 0x443887570982) (w 0x1d5e436852f0ec6 0x21bc22b8bb5103d 0x20e4439886d0eae 0x1d8c0b3887d10f6)) (q (w 0x10bc5ba87628eaf 0x139c2b084470fbe 0x4438852f0eae 0x117406e8ae08a5f) (w 0x143c288815f08aa 0x21cc0c687ff0262 0x1b4c3abc1671072 0x21bc4bd86ad0ed2))) (q (q (w 0x26e429e83bd103e 0x21d43b1852f0a4e 0x14be43d800110e2 0x1b641f18797122d) (w 0x2cdc1d5856f084e 0x21dc297861110fa 0x21b45f6885e8da7 0x181c30782290da6)) (q (w 0x17cc43b85ad0efe 0x111c1e68b8b10f2 0x149c43e8567085e 0x2ad429e886f103e) (w 0x4438852f0282 0x1b4e5778a331346 0xbc407186e70389 0x1654256878305f6)))) (q (q (q (w 0x16b41d5856f0cba 0x171c2f98877166e 0x2724297861110fa 0x2e644da893d14ee) (w 0x139c27d886d0ffe 0x207c29386d30982 0x50455a853d10de 0x38e00088710a5e)) (q (w 0x35217dc28b05b5 0x2ee09281270176 0x1b4e4ac8a4f06ed 0x1b9e3c6886905f2) (w 0x264c227894910d1 0xd2c3e585f315ca 0x178c33e86830c5e 0x111c43685b50fbe))) (q (q (w 0x21f42b0864f085e 0x59c2978141072e 0x193e000887101c6 0x139c27d89d510d9) (w 0x14bc0a0864f0982 0x193e071800110e2 0x24642f18ab706f1 0x50421784470b6a)) (q (w 0x1a2439181670a5e 0x25ec356878d10d2 0x21c4071864f10de 0x443885610002) (w 0x1d8e3e987de8b6b 0x21b42b0842f088e 0x21c429781410b6a 0x16d607181670002))))) (q (q (q (q (w 0x1b9a3bfca090851 0x25ec34486ad0e46 0x139c27d886d0ffe 0x193c43785b50982) (w 0x4438814110fa 0x16d607181670a5e 0x11645d28c0b0a21 0x28045da813108a2)) (q (w 0x21f441c8873163e 0x207c2938167077a 0x38c2da853d10de 0x4438852f0282) (w 0x2e9460e850e88a3 0x59c58f8a010262 0x21bc40f855b0a4e 0x21c407185b50a7a))) (q (q (w 0x6228886d0002 0x36406e80831481 0x584113835704a6 0x25d41bb837b02be) (w 0xb941bb40e38e46 0x1b54376820888a3 0x16d64ad85548a5f 0x1ce4425464f8872)) (q (w 0x131c1d583ff1792 0x1b5624284391632 0x2962373c30b0709 0x147c290844f07c2) (w 0xb8415682968f97 0x10e42aa485f85c6 0x25ec4d085271293 0x264e227851c92b7)))) (q (q (q (w 0x275622d80e9095d 0x114c21a84311641 0x27542548427085a 0xe8a521c3ab17ee) (w 0x1552271c4ed09c6 0x10ac0ac85570daa 0x268c2e383ab16a2 0x10e44bd89a115de)) (q (w 0xede07f83b682b3 0x13b627f84f70745 0x2f8227bc31d0715 0x290c21684c30106) (w 0x10c421a83ab13aa 0x125420a892489ff 0x249609783368dab 0x1472521cb6f10e1))) (q (q (w 0xad45cf4a4f980a 0x26845b5855694b3 0x297e260843912f6 0x16ac2c6847d0cd1) (w 0x155c2aa84d307da 0x12f43ff844f1636 0xe941d48a35096a 0x21cc1f083f3084e)) (q (w 0xfb621c85c710d6 0x1e5c1e5891f1605 0x2f2439d87390df6 0x121425e83a51802) (w 0x155c0af855501ae 0x14840948b6b0872 0x21cc0ac886d07da 0x26d43d685c710d6))))))) (q (q (q (q (q (q (w 0x1ab45778a331346 0x4437897b1342 0xfb618e867082b3 0x17cc43b8a5f02b1) (w 0x21c45b8887110f6 0x1d1c27f842682b3 0x76227fc3ab0eb6 0xf84291812915a2)) (q (w 0x18bc30a844f09fe 0x16442d586710cd2 0x20e443588730756 0x2a4c2c841d98d5a) (w 0x12f422783a50c2a 0x4a45d280d70972 0x40ec886d0f96 0x26d43d68a7712f6))) (q (q (w 0x7662b58b1f0f26 0x246c43384a515f1 0x293c5cf83e106ce 0x1a0c60986450c8e) (w 0x181c2f185e50cfa 0x21ac43985ab0b7a 0x131c242843910de 0x2adc1bb44ff90da)) (q (w 0x2e7c43489d10bde 0xae418e831f0c8a 0x13fc338866905ca 0x1ffc000886f10f2) (w 0x1c6c438886d0996 0x25ec3a386ad0f3e 0x1dcc21c85570aaa 0x13fe43881590d62)))) (q (q (q (w 0xd9c40f892510cd 0xd2c30a8b9f0b96 0x19f4341862f0c8e 0x16ac2de86070bc6) (w 0x7b416a81d68a47 0xb5625e85a9005e 0x9dc09483cb0a99 0x21942908607103e)) (q (w 0x246c17183e10b92 0xb541d285a70966 0x18bc30a861904d2 0x113c29186710cd2) (w 0x13fc3a2874b010a 0x21d42ab8555090a 0x1dcc41c886b10e6 0x1d1c35686b10f3e))) (q (q (w 0x1c344da87ad12f6 0x21e42b88439163e 0x21c443d886f02b2 0x12ce4388b6b0002) (w 0x12cc43b8b6b03b1 0x56443c887110f6 0x19845e0415990de 0xc1433541d98b56)) (q (w 0x1a8c37244b38c8e 0x21c452f815889ff 0x1a0a0acc87116e2 0x1a02291c5ed06ce) (w 0x293a2a6c64706ca 0x31c14a45a787c2 0x19dc39cc343068e 0x17cc2bb473b8bb6))))) (q (q (q (q (w 0x109c1cc85a68e8b 0x21b41f783ab01b6 0x214352873c8e97 0x27542158bc90106) (w 0x1b8410347978756 0x11143b146e18d3e 0x10bc2b1816707de 0x564437853d0ac2)) (q (w 0x1d1c3a58bc687df 0x14f42b0842f12f6 0x1f7c3e9815910de 0x59c1f780db088e) (w 0x14f42b0842f0ac6 0x293a1f7c15910de 0x111420687df0fa6 0x10bc2b18167073a))) (q (q (w 0x564437853d0ac2 0x26d43d686148e97 0xb5443b856b0ec7 0x274433486710c5e) (w 0xe641eb83cd089e 0x15c43a580db15ca 0x14f42b083ef10f2 0x21bc0ac800110f6)) (q (w 0x4a42278a8c87df 0x59c070815f0956 0x130452789710aca 0x13f43ff853b09e6) (w 0x2a1c4bd875b0d5a 0x13a4436886f10ea 0x5660ac800107de 0xfbe07e828905c5)))) (q (q (q (w 0x2e923a5c3050cd9 0x16f45a4491f8252 0x28d65f18158924b 0x36a52fc87116de) (w 0x2d32549c399073a 0x219258dc40d081e 0xc14590c7ff01ca 0x2cde323866d062e)) (q (w 0x17b406d85bf173d 0xb1c16f4b518bd6 0x18bc331861904d2 0x178216fc1bf01ae) (w 0x2e7c286899507c2 0xb7c33e81fb0a4e 0x165422b8b3716a2 0xc7c59042df8b56))) (q (q (w 0xf842894b21861e 0x207c43385e1026a 0x17b43418523045e 0x143c5f3881e96a3) (w 0x2e7c5a885270cf2 0x18bc30c82691642 0x115c59b86690ce2 0x29dc3d684af05be)) (q (w 0x25ec4da875b0ed2 0x17cc43b85770756 0x297c43d815908ae 0x2dd455342df8002) (w 0x2d3421784450fbe 0x21d41e880db1372 0x2a4c0ac850717e6 0x416f886d14be)))))) (q (q (q (q (q (w 0xdfc1a58be4966f 0x17ac553868302ce 0xb9443a80db1372 0x1f7c21e87d296a3) (w 0x149c0b3881f0eae 0xef460b8b4d0ace 0x1c6c356876916a2 0x56428386b112f6)) (q (w 0xb7c436867110f6 0xb7e52f8b370002 0x21b23abc42f1669 0x1d1c3b4845717de) (w 0xf9c43d897b1252 0x21c40ac82df10f2 0x2fcc43647d3946a 0x246251ac3a50756))) (q (q (w 0x158c2b0878d088a 0x36c0ac8b250c1e 0x24663e988751372 0x21b45a6875717e5) (w 0x1e7c35687471232 0x141c00086b112f6 0x56416f887907ce 0x1f4c43a89b91526)) (q (w 0x1d5e00085ab0b76 0xddc1a5832f1615 0x158c0b3878d10d2 0x1864293812904d2) (w 0x18bc22b89290a26 0x1c6c33882e50cd2 0x1eb43b486ad0d62 0x1d5c43d897b136a)))) (q (q (q (w 0x21e40ac83e70fa6 0x2d323c6c00105be 0xb544dc83a51666 0x1d1c3c6886d1832) (w 0x15c4283887512f6 0x56416f887907ce 0x43e987570ce2 0x16442fd85ce8eaf)) (q (w 0x1d1c53b8793084e 0x28d44bd89b5163e 0x2a4c3ab88770ad6 0xb7c43c83e70fa6) (w 0xb7e43d81590a0e 0x303a3abc455136d 0x1f4e3ea878d88ae 0x21b43ff845716f5))) (q (q (w 0x130452f84e909fa 0x443d815905be 0x16bc1e884b482b3 0x16be31f874a85bf) (w 0x1d2e145820f0685 0x18b23eac45105b9 0x277c5b1491988e6 0x297e11c8680936f)) (q (w 0x2a4e4fe895517dd 0x1472585c0df02bd 0x2d8a592c41b0822 0x2c942714b338a82) (w 0x26842ab4b3588da 0x76440f87a7181a 0x76626086670872 0x188a333c28b0689))))) (q (q (q (q (w 0xa1c31347a79822 0x13045ed4b378c7e 0x138c59a8b3296a3 0xb2c5d084aa9667) (w 0xddc38d814f139e 0xc3c3ff88650312 0x2e7c434831f1642 0x19ac17282b51752)) (q (w 0x1a041a5823903b2 0x21c45b3852716c6 0x2ccc436863b0982 0x40ac8b5110de) (w 0x151c5b141d990ea 0x1a0411c8a589643 0x19b4521852716c6 0x5640ec863b03f6))) (q (q (w 0xd841c241d98002 0x143c071876a9487 0x21cc18588690262 0x59c172883910d6) (w 0x158429e886f103e 0xf4425e81110ffe 0x19b433483d70ace 0x7640a084f90c76)) (q (w 0xd22071c00102b2 0x4a409a88670bbe 0x1da4134850f0c4a 0x38c432897b1676) (w 0xb7c25e844f01ae 0x207c33682e507a2 0xf5c2b0853d10de 0x50427c863b0cd2)))) (q (q (q (w 0x38e0ec800102b2 0x77c2b786d90d3d 0x16542c8835906ae 0x1c6c53b837706f6) (w 0x2e9c35889b510d2 0x21cc071886d0756 0xb942d586111072 0x59c2dd88770cda)) (q (w 0x14f4437881f0ace 0x18ec33483d70ac2 0x40ac814109f2 0x402071c5c703b2) (w 0x38c2fc456f800a 0x13e431d86690b76 0x40ac81d90282 0x19a41eb85610a4e))) (q (q (w 0x7640a084f90c76 0x1712000c00102b2 0x191454b40e383ee 0xa8431c41598732) (w 0x19fa0ecc6150c36 0x2f3c1d142a18bda 0x1b661eb86688b2b 0x20e61d185eb17a9)) (q (w 0x2e7a439c94b0aa5 0x151a4a5c36b06d2 0x94c3534a598732 0x7042c94b35849e) (w 0x3bc0b145b38b66 0x2d9e14d827a96a3 0x29fa5b5c30b070d 0x98c4ce4b6f881e)))))))) (q (q (q (q (q (q (q (w 0x2dc61b183870712 0x2dd623880fd0971 0xd225bdc2af0521 0x1cac3db4b81851e) (w 0x181c56085569707 0xf261e48590971b 0x11ea5ccc2050ba9 0xc7c3384b9f891a)) (q (w 0x105c5c84ba18b7a 0x1a5a5c8c6810cfa 0xbd43534ba780fa 0x2f061ce85f0976b) (w 0x155c32e860506f5 0x1ac44d0893d0e36 0x183a5e3c97b136a 0x115c2554ac19582))) (q (q (w 0x2f6e2d6860e979f 0x2c4607084571621 0x2f862868a03095d 0x2a1c274853b149d) (w 0x20e64dc883897c7 0x1a025f2c6470cd9 0x1a444384be78c8e 0x1f7c098879097db)) (q (w 0x63c0c887ff103e 0x2fbe000869310d2 0x159c2b284f91371 0x156c2f5867c97ef) (w 0x21b2602ca870cc2 0x21dc1d58a3505be 0x26e428785bb089e 0x30142b085270a86)))) (q (q (q (w 0x21d45f68bf710de 0x301651a887685bf 0x2b9a588c0811621 0x2c443ef4c0b81be) (w 0x21a2588c1670322 0x21ec5888c0d8d26 0x13f40a0886d0ffe 0x21d45fb84f909d2)) (q (w 0x2fb43c584c10002 0x19a2588c86f0002 0x28d4500863b05be 0x21dc0b0895f0d96) (w 0x17cc21e80810262 0xf9c0c888790fbe 0x59c3498bef10d2 0x158440f85430ace))) (q (q (w 0x21bc0008bed1622 0xcda16fc0010f16 0x1d741008b118d5e 0x21dc2bb878d0bc2) (w 0x1e42608c87b0be6 0x4d4608887907ce 0xd2c1b18867103e 0x21b43ff86830fbe)) (q (w 0x13f420b840d088a 0x21f44348a8709d2 0x1b540a0868b0d26 0x443a84c107aa) (w 0x50431d86d89823 0x17cc5e98c048db3 0x1f7c098895f10f2 0x2fbc0c8881f07ce))))) (q (q (q (q (w 0x21a4217856302ce 0x21bc60886d90d26 0x2f4e0008bed05be 0x28d42f083e117c1) (w 0x115c2f988770aee 0xb3243bc86f10f6 0x14340df876b0e0a 0x15c42fc83e70b52)) (q (w 0x8b4072887710f2 0x1ffc22b838910ca 0x19e4172830b1752 0x19c41f6886d0cea) (w 0xf341eb8c170cd2 0x149c2a189b90aba 0x21a436c887b17a6 0xb7c60888750d26))) (q (q (w 0x1e2c437800117da 0x1a4400040e58002 0x219c097879085bf 0x6441b1881f0fbe) (w 0x1a0c60684fd0ffe 0x50452783e10822 0x13e454384e909e6 0x39429e856510ea)) (q (w 0x1e2c16f88710002 0x103452747918002 0x1e2c54384e909e6 0x14f43c883d50282) (w 0x443a82df10e2 0x14f42b0414181ca 0x394000869110e2 0xc6c33847918282)))) (q (q (q (w 0xb7e16f8870903f 0x15dc2fc80690bc1 0xd8c23785bd0292 0x293c290851d1296) (w 0xe745ac840d0d06 0x158c0c883d70892 0xb522bbc6d90a7a 0x15c44e885f9074a)) (q (w 0x37c20b85ed13da 0x2ea41bf88650d06 0x19a433886450616 0x1e4421786d90aee) (w 0x2040c787ff02ce 0x1a4c43481910fbe 0x504072853d0ac6 0x43c582df0002))) (q (q (w 0x39611a867e8003 0x19620a0c1350a1d 0x14b441042d593ca 0x15de108834685bf) (w 0x225236cc4eb0979 0x1a40d1478b85f2 0x4dc09d86a48f23 0x4e409e86a290cf)) (q (w 0xd34179837690eb 0xd1c157834890ef 0x3c006883e9297 0x188a4f6c009111a) (w 0x11da51ac497091a 0x32428e4ba9891a 0x3845084bd38a42 0x2e3e2468b8e9423)))))) (q (q (q (q (q (w 0x26ae2a989ab0a19 0x2fe25f0c2870685 0x22344f64b839706 0x99418c838a93db) (w 0x2fbe189838697db 0x25ea602c28f0689 0xf7457e4c0d8d2a 0x25420fec0a503fa)) (q (w 0x263448c43dd927a 0x18fc3124afd907e 0x31c1a14c11850e 0x4c40b04c15868e) (w 0x2794278880c9837 0x277c28f4c2385d6 0x1e4c52287ca984b 0x30a653b8592984f))) (q (q (w 0x185a615c2b30529 0x125428f47878f0e 0xb5c1a44c2d8746 0x2e7e5cf84bc985f) (w 0xa42618c0c30349 0x30ce31686230566 0x18b261ac46f14e5 0xacc3164c3788da)) (q (w 0x18b261cc46d0c46 0x30ee2368c390522 0x30b261ec21116c9 0x12fc25c8a8d079e) (w 0x30fe0e982e0985b 0xe8a611cc231111 0x254447b4c418766 0x19fc20d85469887)))) (q (q (q (w 0x9d430c4c458d02 0x31265188906988f 0xb22625ca450c31 0x15ec5204c4d84ea) (w 0xf4425e4c4f8726 0xdfc1904c5187b6 0x314e33681fb056a 0x8ee118823b00dd)) (q (w 0x12fc25c802d14e1 0x1c96260872494e3 0x17c262ac63b0c45 0x315e1c2867f046a) (w 0x11a61d184691849 0xe6429f8bb71849 0x31662f78682976f 0x23a2544c1bf1511))) (q (q (w 0x1cc5204c5b8ad6 0x33c0aa407180e2 0x15ac30b41338266 0x317e31d8b0098bb) (w 0xabc2f0833b0521 0x17ac33e867f081e 0x145419d85e098c3 0x296a28ac67d0cfe)) (q (w 0xcf4290467b8cf6 0x17642ed867b0d02 0x1f1c335864b0a2a 0x31841d184e307b6) (w 0x18ec31286230196 0x13ac19045db946a 0x14541b187c71642 0x161c62482910cfe))))) (q (q (q (q (w 0x28d42ed81bb036a 0x188c0658c610c9a 0x19fa28ac63b0c4a 0x16143e485ed06ce) (w 0x7ec334864b055a 0x188c06585150cda 0x10aa28ac63b0c4a 0x10f430745db8756)) (q (w 0x1a4421c8b8c8cf7 0x2c8607784aa94b7 0x2b9a5c6c5f50001 0x10e42144ae781de) (w 0x2c4e3488b1298c3 0x318e10386a30ddd 0x31963fa82611179 0x240c00680090e59))) (q (q (w 0x178c2938ba298cf 0x97412c800898d3 0x97412c87c898d7 0x34004884298db) (w 0x17dc0ed4c6f9146 0x3c63741db8492 0xd1c10881a298df 0x145c247847a98e3)) (q (w 0x19fc24c857498e7 0x31de007884698eb 0x22dc10582110012 0x240068c7698f3) (w 0x3dc1714c77916e 0x11bc25b4c7b83a2 0x196e439865a98fb 0x22ba434c5f710d1)))) (q (q (q (w 0xd0a439c8b90756 0x31d42914c7f856a 0x1ce263ac3670bda 0x123c23b4c8186ce) (w 0x299e53385749907 0x19fc642c41b0be1 0x32264ca8c878d02 0x1a0c645c2310be1)) (q (w 0x3236644839d0932 0x145c52fca5f0cf9 0x17cc2b84c8f8ee2 0xab463f4c918b52) (w 0x7cc0f6824898ff 0x32562bc86249927 0x325e41b84db0ff1 0x326647584db1015))) (q (q (w 0x326e25c86650c45 0x109a64ec5f714e5 0x11c45394c9f87ce 0x76e64981da9943) (w 0xc82651c247068d 0x7441714ca583f6 0xc5418d8008994f 0x32ae31d80e49953)) (q (w 0x223a656c63b0cfd 0x106403c4caf8ad6 0xe1a20cc09d0146 0xf8c5764cb186be) (w 0x84c64243e987d2 0x31fc642c6810cfe 0xd941a14cb38572 0x32de18d838a996b))))))) (q (q (q (q (q (q (w 0x32e660280c90c4d 0x32ce1af8cb3070d 0x32ee25c8b3d0201 0x72c65ec0890491) (w 0x111c1d14cbf84be 0x277c2a34cc1888a 0x330e24c84151372 0x19ac33683db0e7d)) (q (w 0x112c1cb844c998b 0x11362d686088897 0x331e25489d7084d 0x1a0a664c3630709) (w 0x522661c67f1986 0xd9433f4ccb80d6 0x1a5459f4ccd8c8e 0x333e18d8cc8967f))) (q (q (w 0xeea668c3e70a21 0x334e23d8bf3000e 0xe8a66ac7b90c6d 0x18403c4cd78b76) (w 0x1861cb83d3013e 0x2e5a66cc30b05b5 0x6260c4869505d6 0x259e2b5896715dd)) (q (w 0x336e45584cf1005 0x337644a84cf1001 0x164a66fc4570281 0x133c4064ce1838a) (w 0x132c47b4ce38992 0x2022671cce31032 0xe2a672c8d109b6 0x33a612e8ce7860e)))) (q (q (q (w 0x1122675c0cb052d 0x2372676c399073a 0xb6a672cce319ca 0x14f46134cef8566) (w 0x12d41e88b46984f 0x1ebc4b2859299e3 0x23cc26588148f5f 0x9641b5838499e7)) (q (w 0xb6c061829699eb 0x1ec1244cf785c2 0x17c43434cf98402 0x12267dc39d0a86) (w 0x5a45854cfd87b2 0x33fe18e8b429617 0x3406260867119c9 0xd141a382111861))) (q (q (w 0x341654185669a07 0x2e3a3bdc2350ef5 0x3246394b8f8962 0x1cfe2c2873e98e7) (w 0x1f22683c18b17d9 0x3fc65347c9801e 0x305e1ea8c16994f 0x308a3c4c1690f11)) (q (w 0x67c6274c2386de 0x34263488948989f 0x1e6263ac1b718e9 0xe840ac47998722) (w 0x318e0cd8c6282b3 0x32ca5dbc3a1176d 0x28c46624cb3836e 0x342e2fa8ae4998b))))) (q (q (q (q (w 0x2d7a4b6c68b12d9 0x1a2c5f54b5f8d22 0x2f8e2798be297d7 0x242328c68b0ca1) (w 0x41a047c08f000a 0x2c0a048c105000e 0xa3c65c41058d22 0x2c0e34a8b28820f)) (q (w 0x17a2594c00b1879 0xd4450a45e98d16 0x32e61938a42987b 0x2f62637c8a318dd) (w 0x74442f4bd98052 0x1400381489a1b 0x34462fb888e9a1f 0x149c28f4d1390ca))) (q (q (w 0x345e2fa88649a2b 0xe1268cc56b0b25 0xe1268dc30306d2 0x2a1c3054d1d8606) (w 0x34862278a729a3f 0x28a614b80071451 0xb82691c3bb0979 0x74c6624d258052)) (q (w 0x34a651a85009a4f 0x2dca695cd2705c1 0x2eea234c46913be 0x2dce1cc839d091e) (w 0x16e25ddc6e30389 0x10f43f545b98c26 0x242c2d689128c27 0x149c66f89969a5b)))) (q (q (q (w 0x3400787349a5f 0x1752698c9070012 0x3040a54d3387ce 0x5741f3877e9a6b) (w 0x34de0e482d882bb 0xd1269cc0c10689 0xd7c0db8a2f15b6 0x34ee29e8ba295b7)) (q (w 0x185269ec0fb05b9 0x14f43414d3f88ae 0x92416883429a83 0x3400781a69a87) (w 0x1f226a2c5830012 0x3c0d04d4784fe 0x28bc6a5c00d1a93 0x9645214d4d848a))) (q (q (w 0x354621e87f49a9f 0xd7c517823f0709 0x1b5e36b87169aa7 0x1c5e18d825d0709) (w 0x52a6aac5f70561 0x355e60a834700d6 0x188a6acc5ad0cb1 0x11b459e4d5b88da)) (q (w 0x4b409586a49abb 0x357e06e86a48257 0x1e8a6b0c4430aa9 0x1d142f04d6387e6) (w 0x98c1328d468bc3 0x359614583428e8b 0xa2c17d802f05b9 0x7346a382dc9acf)))))) (q (q (q (q (q (w 0x2cd43974d69805e 0x35b615c86249ad7 0x1a02533ca670cfd 0x29fa6b7c77118e6) (w 0x29fe25c84bf079e 0xd841078d6518e9 0x35c628b847698eb 0x15d26b9c4c11679)) (q (w 0x35d66438a671782 0x35d26bbc4431299 0x14646ab4d798572 0x35ee2fa8c869aaf) (w 0x19c2015c02b1a49 0x164a692c3d707aa 0x3041a447878f0e 0x35d411a8a669afb))) (q (q (w 0x360635b8bba9aff 0xb72292c3e10a49 0x113c68a4d8381fa 0x361619d83849a2b) (w 0xe2c2b181f50575 0x63c1c541f5831e 0x19aa6c4c3191b0f 0x9d41654d8b8636)) (q (w 0x362c18a8d449b1b 0xc3c6a24d8b8cd6 0xd941a24d8f860a 0x25ec3a3842c9b23) (w 0x1a40368a749b27 0x3400787fc9b2b 0x365e40880091022 0x3c00680090e9d)))) (q (q (q (w 0x25f44c34d9991fe 0x30526cec0811b37 0x240d14d9f8416 0xa0416d4da1801e) (w 0x368e09788288503 0x1b326d2c161130e 0x18ec3354da78f5a 0x36ae2b588e49b53)) (q (w 0x368a6d6c3e711bd 0xf9c5754da3827e 0x36c61b183429b5f 0x20226d9c3630cfd) (w 0x16d26dac0ef01be 0x244d94db78d1a 0x1f626dcc00d001e 0x25726ddc1830302))) (q (q (w 0x4c44114dbd8d1a 0x200c070889a9b7f 0x200407088849b83 0x5d43f54dc39b6a) (w 0x340084dc582e2 0x36e64778db89b8f 0x3400780090e31 0xda41c34dc991f6)) (q (w 0x319e0078c669b97 0x2452616c46d1859 0x24526e6c3d107b6 0x33c26e7c3cd07aa) (w 0x2dbc56289150b36 0x2a3453a8dcd0746 0x2c2a5b7c46d0a3e 0x3bc1664947928e))))) (q (q (q (w 0x374e0978b0a9ba3 0xd26eac28717fd 0x5cc1bb4dd7874a 0x3e40d14dd985d6) (w 0x16f440f4ddb81ea 0x377606f880c903f 0x1efa623c457188d 0x26c0244ddf825e)) (q (w 0x1614334409b87b2 0xf9c4844de18b12 0x378e21584290756 0xe226f2c2ed172d) (w 0xa2c3134de784c2 0x37ae06184b89bd3 0x37b62bc85df0431 0x2a2a6f7c2630711))) (q (w 0x370c5874a8b836e 0x25ac32c4b0f910a 0x37ce130886c9be3 0x37d626884d70e55) (w 0x37d26fbcb350f71 0x28cc3038dbd0bca 0x135c58a4df595de 0x162b))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(21,101167351849095),(33,954875282531164297),(48,515043812207750698914360205454),(50,6494024117452704669832),(56,16616688715103144019930474951534026758),(63,1504258905759424519),(71,11678122127),(72,117659959230615),(77,941344690694856838),(92,127242468005662085500534803),(93,65289816507438526505361544),(95,14228545685),(109,1013422079767593088),(113,128108541313201),(114,134153036505261),(130,1657384043413250121),(131,1099011912359174291),(149,15089733908563463725062),(153,703177750965524787600633831443),(160,12765561280206010277917),(166,14631256219),(167,3383607),(172,136904634466517),(174,32342123342418309682479118),(196,436884901674221593),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(222,194621209362531),(226,1324087979945549830),(227,1324114368224616454),(235,819750800968704134),(236,112443752355270242096283730),(237,55919534564749182701256838),(250,8302007716804031750297),(253,136905573990569),(254,70427603630808318149271692),(259,1342104577746755594),(260,1342130966025822218),(267,101167352135815),(268,1053937981860438154),(269,1053944578930204810),(285,8744666513181148037259),(317,282280554095039643588122443794),(318,11289920815357093109778),(320,828762948898177171),(328,837769598330101906),(329,1089973376620331187),(330,1089971177462849682),(331,1089973376486105234),(336,134156190711981),(341,126034796609696959604080660),(344,15705358563),(349,66801121396443998319747208),(362,62478746394127924395127306217507848288),(367,819708464737247286),(381,1094477526137757862),(383,614054529363309102598229131288),(401,1116998273120780440),(403,1116994424628682904),(458,14499591248083033849922),(472,12027736550504451858438),(475,1040450275608289415),(484,13208332681419164295238),(494,1896081971361931352),(500,247615514129579596624601300998),(502,1121523865061171353),(503,968376736504135827),(517,1630361895557636173),(524,53199082463660704275710088),(549,15034097808),(550,13577380165530235494448),(552,11806749443478283321376),(559,12470404365078758055954),(560,12470512451469814947858),(561,12470512453668838203410),(564,8966144560947828834443),(574,1666466560019808338),(601,136904768413877),(624,1288061931168702481),(625,1121521666105204940),(630,1121521666105114777),(631,1026940026482163865),(635,1121502421899804825),(639,10883876259756947619846),(650,1121529913650462902),(657,129207381745837),(658,120410617364555),(663,262473513392650549699564290058),(668,1026944424931451080),(678,136903963140277),(694,194620672491619),(695,819738705199775883),(696,16242262243),(698,1117027414004367540),(699,846779546028163211),(700,1859759),(714,9187532516379252588744),(723,8929215044004330766411),(727,1121529912375042229),(729,13208413748962376736809),(730,576514084792041504),(732,2434149150677748454006948261855266),(736,136355080093896),(737,136355080093864),(738,128108541313192),(749,1504258906229702670),(752,1090000867967975594),(756,61146942240142593863819813062277922882),(760,130307833036972),(773,1121530462130938039),(777,123154966773841),(795,1675403390463148084),(796,1675405039931916340),(805,837771247731761298),(807,70375254491168),(808,124526480584161724694462544),(810,1094492920239800467),(813,316949224343182217754622492704),(815,1040449725516931207),(819,1094478076094898330),(829,1657395038596235281),(836,3539072),(843,14351864145614343323654),(844,1053944579265749130),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,3449143),(853,38689463510759173253365792),(854,3514655),(855,3547451),(856,3383424),(857,3481873),(858,3547409),(859,14499591230488700059682),(860,3186967),(863,3547417),(865,3416349),(866,3514653),(867,3547421),(868,3383583),(872,1121530462063755417),(873,792348120785633647347479543840),(874,125359158403281),(875,11695686131284848214050),(876,1013428126947156118),(877,3187015),(878,3186983),(879,136905506881720),(880,247605539200120032794440384522),(883,1121502422705299632),(884,1040450275608510665),(885,3252597),(888,3350827),(890,11437526296992653131814),(891,963869287847886934),(892,11326598117525976858630),(893,14647165200672710262850),(894,316949224343209219008065904662),(895,2580791),(896,10589007612394074669088),(898,3547447),(899,11548112178695171801122),(900,3350841),(901,3383611),(902,3416379),(905,96718788480624496352821280),(907,1121502422705234089),(908,1035908187906162790),(913,3547457),(914,118207567044679),(915,2028448957264014187361744988487686),(916,3318099),(917,14942313105852063088706),(918,1089951383434608754),(919,15052993570294320398402),(920,80273610948636),(921,108206830817305543899406434),(922,1116972981198831736),(924,8929070911221921120426),(925,74055635743010029227655348),(927,128108541313191),(928,2842959),(930,68915893003520062491336849),(931,3514703),(933,8966176069101918019757),(935,1053922586415644778),(937,1558296054712582203),(939,284756435538809090376894529542),(941,3514711),(944,2842945),(945,576524531696156754),(948,3514715),(952,136355885244595),(956,614085967264501865862003212471),(957,130307833077937),(959,157785287901198),(962,38689205310393584393125905),(963,35063091988392191935791142),(964,1288079527045734425),(965,9150404751430072582169),(966,12618090917005437370455),(967,65289816507437976279761032),(968,94018647244934),(969,3416427),(970,3481963),(971,465561775549407417097021457150760245018658),(972,282280555275775397087943393298),(974,8634067138824306376842),(976,576511335945879578),(977,986403780672577675),(978,4722776358269995270214),(979,103372160682657724869828678),(980,3383667),(981,1116976274834137143),(982,3449203),(983,1670892643272114214),(986,12322906983029065572432),(989,360326455042981905),(991,576493741612089370),(992,837771247530205330),(994,930969599633468175431185702961),(995,9003105606939157643476),(996,1026919683100868776),(997,916185044975410292786373419106),(998,1094503367412719820),(999,70370891841553),(1000,1396163716999209010),(1001,4722884453457749278807),(1002,792336940066607245777995005984),(1003,576527276448301081),(1006,1558304301049856026),(1022,684627416971264024),(1038,1558304301049856059),(1039,1121523315305357481),(1052,74962330098709956113629384),(1053,157232310468625),(1055,819735405792378934),(1057,837749804301860922),(1059,864771402066083904),(1061,14315123807345938333762),(1063,981864992377716826),(1065,8265010638717283729504),(1067,96718788228419618752167965),(1069,792320315233275876320261414937),(1071,8929061901822569136274),(1073,2842752),(1075,15089733922307694616582),(1076,15503720512),(1081,1035945574924869696),(1082,14942272563556993163270),(1083,96718788228419618550841369),(1162,1094495120471548102),(1163,1639370194860736556),(1164,1094498968963268755),(1165,183624952004678),(1166,12323542057098924343366),(1167,85220741349398),(1168,196819561537603),(1169,196819561537571),(1170,1121523315305275561),(1171,1116971880478679089),(1172,576519582350270546),(1173,3383655),(1174,38688024574640083901267982),(1175,176473763954710),(1176,1117019166458323040),(1177,9150621011629736509529),(1178,4722780864068645773341),(1179,1288079525166710806),(1180,708176663915671775896394014742),(1181,10589007594799472443424),(1182,3449209),(1183,828762948696940713),(1184,1612355193965133894),(1185,916177787583101432530488442964),(1186,1008908577555570715),(1187,2596448045819016524304810349117465),(1188,1585337444088905760),(1189,102816485294234),(1190,316949224343182215555062366240),(1191,1585320401054597185),(1192,1693419988130259032),(1193,1035947773545725979),(1194,3383643),(1195,1445686270402904086),(1196,576527280542253112),(1197,121504625598496),(1198,576514084523606048),(1199,360326455244308497),(1200,1035907085978312785),(1201,2028448957264014187371642338213922),(1202,3481959),(1203,4722884455657577693222),(1204,69519986937908557633470598),(1205,3088512),(1206,66528238952536),(1207,100615380738099),(1208,1026940026280878283),(1209,70375724154928),(1210,3547423),(1211,269902968788123804504984715298),(1212,103366643761179),(1213,3506304),(1214,2351232),(1215,792347516322584215799657332768),(1216,101167351095319),(1217,100617260548135),(1218,8412683683694915035271),(1219,1288079525166710798),(1220,111225898316013242266624048),(1221,124523823969265791388745760),(1222,1094477525801844870),(1223,118211527385238),(1224,1288082823433101326),(1225,120960977551443),(1226,16375980203),(1227,995401077208334400),(1228,1013430877135569050),(1229,136905506832562),(1230,869297544836251801),(1231,963850593868234838),(1232,3514721),(1233,3481935),(1234,2744448),(1235,123709354016928),(1236,1031448022679232632),(1237,316941969902793790644325793824),(1238,2842939),(1239,1008911882130563130),(1240,1008926176184377434),(1241,1008886590141939808),(1242,3440768),(1243,9187573053174482428104),(1244,125359426871496),(1245,120959232483488),(1246,1026944424796749978),(1247,15369502906),(1248,2810167),(1249,1292563883072208918),(1250,1876188),(1251,8302021240798932779168),(1252,3449175),(1253,2810143),(1254,3247018808625516986390),(1255,3383639),(1256,73148646153823890047664332),(1257,2547999),(1258,1540294300318351379),(1259,2810191),(1260,106114617548960),(1261,9150548936445525671993),(1262,1040432131183337622),(1263,125359158419656),(1264,9150593984536427307062),(1265,316941969755201819257287737366),(1266,9150593972441799458873),(1267,7896075762191498395706),(1268,1121520015226888345),(1269,31133086873864435642056721),(1270,819754099772031030),(1271,1876156),(1272,869297544769192109),(1273,133606032556210),(1274,16309330098),(1275,106115422896282),(1276,824241204979908742),(1277,136905506963634),(1278,3383631),(1279,106114683740217),(1280,3416411),(1281,2842967),(1282,136905507012824),(1283,16644571265),(1284,2744607),(1285,157785287868430),(1286,16644833409),(1287,136354475802753),(1288,3247018808625516978190),(1289,8929260079443331440723),(1290,576496490458251296),(1291,1035930175722233917),(1292,1089973372055986237),(1293,8929206021953145167936),(1294,1612355193964904486),(1295,120960977158227),(1296,95667310641286),(1297,8634085096041432768608),(1298,123159932829723),(1299,16309330130),(1300,599232499111751435999570624679),(1301,126456320278555),(1302,70370891841550),(1303,869297544702107818),(1304,16711983288),(1305,3481969),(1306,133605831155925),(1307,3039547),(1308,1053962723422060682),(1309,102816753819802),(1310,7896039728446677811286),(1311,4722848424660730306640),(1312,2028404384168011861222355525255174),(1313,869297544769175725),(1314,3416435),(1315,66499000329218026046226457),(1316,13872528070709252653112),(1317,106115422830746),(1318,8264979077780931534899),(1319,8929215044004330766538),(1320,111225898316020939988795409),(1321,1026941125658230984),(1322,986406529451647123),(1323,1117027414004408500),(1324,1008927827197264073),(1325,486445940870938656),(1326,990912328639144083),(1327,16376365229),(1328,9150675061427435962580),(1329,11585073225236054728730),(1330,1103514963975757970),(1331,1117025764334076084),(1332,1099008066753142984),(1333,1612416766616289350),(1334,134155184119995),(1335,9150449786876590481433),(1336,1035946125889290383),(1337,1035946125889290374),(1338,1094495120404332698),(1339,3449191),(1340,113643749955257344492765209),(1341,828762947153215635),(1342,118211594215559),(1343,8412710711340798935190),(1344,972895731106144403),(1345,1026944424662982860),(1346,564568668109027016408521334934),(1347,1121521666642092236),(1348,100615380688935),(1349,1116998273120706712),(1350,120410617782426),(1351,15772155968),(1352,8634112159971199967296),(1353,124829560836977557188075594),(1354,7084382990303103352984),(1355,9187577553475574890696),(1356,1121515066820534441),(1357,1914089222441615402),(1358,1035943925054292115),(1359,106115020226720),(1360,16616688732438838669006218255830958086),(1361,74960522106096258303393944),(1362,1094477526070509718),(1363,123709555318944),(1364,9150598488137598763160),(1365,70730573153664647000817836),(1366,136905573728361),(1367,1094477526070542490),(1368,869297544030929050),(1369,106115221528736),(1370,123709823721632),(1371,15839494205),(1372,1117025764334338265),(1373,981902372282785819),(1374,1121530462131003561),(1375,1585320401054203921),(1376,1589841044185940016),(1377,1094495120471548054),(1378,133605831188693),(1379,1094498968963555482),(1380,134155519877308),(1381,118211594494102),(1382,8154384215269987958920),(1383,103915862581386),(1384,1288077324331466777),(1385,1094498968359362743),(1386,2842911),(1387,1013430876196315281),(1388,576514084792107040),(1389,70729281732942006387622062),(1390,119858244313234),(1391,693282995252667918627511648273),(1392,247615514018863101733507317766),(1393,1121520016703504534),(1394,1053963273782313164),(1395,3209985700644520198158),(1396,8043627195683594133650),(1397,3394610777814538125334),(1398,2028466291749516060052333485178886),(1399,3473536),(1400,824256049930616982),(1401,1026944424662892697),(1402,1558304301117038621),(1403,134702725243050),(1404,1288061931168702486),(1405,83572547657752),(1406,601707171482019217629267410998),(1407,2629760),(1408,1099011914909311159),(1409,29319661219450040407744537),(1410,133604756594739),(1411,194069171617862),(1412,38689205292379185883955232),(1413,1288059731944095769),(1414,1292563883072307222),(1415,4340886311299181632979644197371930),(1416,1950091627960025114),(1417,202317388120161),(1418,12987084355170791399456),(1419,1035925232752582790),(1420,1504258906900848714),(1421,1121520016703463627),(1422,576509136654090262),(1423,3408000),(1424,1540279456911474743),(1425,100616656593031),(1426,130306826453197),(1427,1878064824006230098),(1428,8929066404873044705419),(1429,576509136654090295),(1430,7121271970452110311568),(1431,1089975025887764626),(1432,1013428677374058641),(1433,9187573048775831920855),(1434,15089887047994768236578),(1435,1121529911972421813),(1436,576493191252230170),(1437,576491542320398358),(1438,118761685926023),(1439,436899747295928345),(1440,1121530462130856089),(1441,1013416031648415897),(1442,869295345343209638),(1443,1035946675981140168),(1444,1121523865061089449),(1445,75264635318071910108684488),(1446,1121520017039089872),(1447,8486331036855090659496),(1448,1288077325875019790),(1449,111230178429084731268137064),(1450,950360688727310483),(1451,1288077325875019802),(1452,130307229155533),(1453,576527279736946744),(1454,990912328639324365),(1455,6510313560),(1456,8006855317920656318642),(1457,136905507045596),(1458,8929066404872709161106),(1459,282280554205729115229634494482),(1460,9187514500331140169928),(1461,1121502422705299616),(1462,118761685434451),(1463,8966167083895043580058),(1464,869297543158374545),(1465,1013428677710078096),(1466,1094493471136735379),(1467,1414166021082071069),(1468,1540279456911474713),(1469,851282596369686674),(1470,106115489857593),(1471,157232310435857),(1472,1094477525197996179),(1473,511805949951477851509452113648690531991618),(1474,10551947485560401297437),(1475,133605831123122),(1476,40684077924369),(1477,576519582350270493),(1478,235),(1479,119861331779735),(1480,134156123865297),(1481,134156123865292),(1482,9187573047126564462797),(1483,576496490189815840),(1484,13355924648406880313355),(1485,2312442300053332916468614301057042),(1486,12507189738243388162054),(1487,73148055835491134084399250),(1488,1121523315305160857),(1489,129757137608891),(1490,70370891874326),(1491,117570471080872700977209350),(1492,981904030141407378),(1493,360328654267564049),(1494,576496490458316832),(1495,409868250168664081),(1496,4722911482202137485337),(1497,1292583676697788442),(1498,1012671525831125987456742391842),(1499,120410818969754),(1500,70370891874321),(1501,1765440743427858438),(1502,1657454963591020624),(1503,118761685827607),(1504,130307833110700),(1505,576510782230208526),(1506,34760602292582301121052759),(1507,38690090776631518031183904),(1508,100957481266341228285886534),(1509,972895730502123655),(1510,103366642786331),(1511,12618090910408166268950),(1512,1288077323928805393),(1513,120960977551507),(1514,1117025764334338260),(1515,3039579),(1516,118211594018951),(1517,13577380165529899761712),(1518,183631797674058),(1519,100957333674372041076719688),(1520,1094478076094881962),(1521,75264561522086766345658570),(1522,136903694680245),(1523,136903963148469),(1524,1062970470889316507),(1525,13873608934620693921833),(1526,869287647553724561),(1527,869298094323531929),(1528,38689205310393581574504470),(1529,8929206035155875692742),(1530,1396214294534086678),(1531,1121521666642018464),(1532,931043344366741608341088960596),(1533,133605831139541),(1534,972895730301067417),(1535,133605830860978),(1536,183624683593798),(1537,1012735900393173226457181380626),(1538,1094478076094660755),(1539,73148129640483477639479442),(1540,130307833028746),(1541,2066283061724913541134),(1542,28723388481),(1543,1540287703315832914),(1544,1121529913046163637),(1545,247616118703174372530829410332),(1546,103366643761299),(1547,1089990971021205705),(1548,8929264583050610270409),(1549,1288079523354746894),(1550,118761684885527),(1551,1666447868389384242),(1552,120960977158219),(1553,67707852753721205614714937),(1554,1026941125658214554),(1555,126038818716031249269219426),(1556,1896072624640639014),(1557,1103514961828012178),(1558,8966144560948835467414),(1559,6899906535768877908119),(1560,98416425255046),(1561,8966135548799832473746),(1562,8486488680432355401862),(1563,1094498968963571890),(1564,1094498968963571893),(1565,73450582456316567458594962),(1566,4722659249284238802973),(1567,1040432681274695830),(1568,8523422700980582056135),(1569,113648177637705797478383704),(1570,1099001469012181180),(1571,111829918476942290041921591),(1572,15369437304),(1573,1878064824006098994),(1574,11437499272096421175334),(1575,29922832695026112912244742),(1576,128107534688406),(1577,75264635255000071962632344),(1578,136905506963666),(1579,9003065062446205468856),(1580,120960037912749),(1581,8929205975224974860378),(1582,13651113095330943262770),(1583,1121529913046163639),(1584,183624952004622),(1585,19949416044135956002979846),(1586,8929021365024385925136),(1587,8929251051358054056050),(1588,106115422330973),(1589,8412584591307564245127),(1590,68915892971992665942253714),(1591,837768498281513018),(1592,6936818041062713081990),(1593,133055739748507),(1594,9150643512587792605357),(1595,864790096045736000),(1596,58035339234529919429312576),(1597,824256600088977543),(1598,8080646800015084404883),(1599,102816753819818),(1600,8929066404873380405418),(1601,995415378779332754),(1602,9002857887516289499307),(1603,134156123603116),(1604,134156123603115),(1605,130307833036971),(1606,128657156178091),(1607,9150571464888822374555),(1608,1089998668676251814),(1609,833262149740863630),(1610,134156727500975),(1611,1116976276981882908),(1612,9150566928848098377817),(1613,75264598406562216347639958),(1614,968389380350853254),(1615,1504261105521393734),(1616,8966153565944704819334),(1617,846779546028163215),(1618,616567892008974101967443230872),(1619,968374537145409671),(1620,9187505475537685807239),(1621,1121529910495944877),(1622,136905507045564),(1623,8486321992267675230262),(1624,869297544769216672),(1625,869297544567840928),(1626,102816485359786),(1627,1121502421899878560),(1628,74960522101592658407694488),(1629,7969961829223346929810),(1630,6494042137350181625991),(1631,788223404620783751),(1632,1026944424327389329),(1633,1062974870412394684),(1634,1121530463070388391),(1635,3247018815225808371782),(1636,106115422945456),(1637,111612913737874),(1638,136905036882101),(1639,1121502422638133417),(1640,1558304301117038618),(1641,599232500292505206097327055048),(1642,1837532977048485940),(1643,9187528014429429596364),(1644,1121502422369714342),(1645,9150422813659485626426),(1646,9150404799260976144438),(1647,104576326562183576145059869),(1648,886453928013460644045013712902),(1649,1117015863091470423),(1650,1117015867252736089),(1651,869295345208991904),(1652,869295345141883040),(1653,1089987120784113843),(1654,14295900304),(1655,1103483076057931942),(1656,1049465171511795922),(1657,8634085116382599127127),(1658,106115221545133),(1659,8929061902373466046630),(1660,792729752825061391),(1661,9003065073992419737772),(1662,941344690761965702),(1663,1121520015226929305),(1664,8560298174177856389209),(1665,6936818041062713122950),(1666,8412728725739174199456),(1667,106114214731921),(1668,193520556802080),(1669,990912328639283375),(1670,73146875099735434166681735),(1671,12483518599),(1672,100067303014454),(1673,12214648886),(1674,120406858768467),(1675,15772074038),(1676,13208386729564038815782),(1677,106115154485424),(1678,869298094457921712),(1679,75264635309063060177035447),(1680,1035946121862627411),(1681,8486475169636828758150),(1682,136903225057464),(1683,9187577528183787217063),(1684,73450582478835666986270872),(1685,9187577528183787217046),(1686,1117025763930816617),(1687,7018260950393524629799805219463197),(1688,1116991675178483832),(1689,1630361895557619754),(1690,119857170538634),(1691,6789226075725204103318),(1692,846779546229465235),(1693,1062973221815984315),(1694,968375087236792473),(1695,13651113095330339184727),(1696,129757473366204),(1697,465521978879489530049099808910),(1698,124806650757288),(1699,8412557571359201657000),(1700,68915413320611904489603206),(1701,8412526040113757872262),(1702,4624867291011779376985480034050182),(1703,869297544769167533),(1704,133050571571281),(1705,58337570707452373950128295),(1706,15705333935),(1707,8154375214670621786267),(1708,13872528070710125191224),(1709,1099011914909573335),(1710,1094495120471548039),(1711,123615100178949695544115210),(1712,12987084341976315985937),(1713,1058466323049701515),(1714,1094478076094898346),(1715,1094477526137757831),(1716,68915671629080378624761991),(1717,2028448957264014187378789700739106),(1718,1094498966681591986),(1719,9150675047680855924891),(1720,8154424767462272884882),(1721,118211593953369),(1722,9150675060325239652524),(1723,316949224343182215553451556881),(1724,74962440810702891814166700),(1725,134153036488876),(1726,842270998262898835),(1727,9150675060325239652529),(1728,247604330274300416515931127814),(1729,968375087236792467),(1730,7121285486749288890539),(1731,1013416031379914905),(1732,1013416030842986649),(1733,9187577554575019221164),(1734,11437499272096421175318),(1735,1121521114201645228),(1736,102816485359770),(1737,70373710807054),(1738,1094495120404078731),(1739,810742502202212376),(1740,1053941280395296874),(1741,576510784042172430),(1742,576510784042172433),(1743,846779546028318867),(1744,8412526040113959207050),(1745,14630215707),(1746,1288149344155074574),(1747,3039519),(1748,136905507012792),(1749,8486484121854260568154),(1750,1008926170479853643),(1751,3948017612971300880406),(1752,106115422896298),(1753,134156257861819),(1754,117657945169943),(1755,544988887400448032),(1756,1008905284121591904),(1757,684626314707345437),(1758,544988887132012576),(1759,102260688764955),(1760,963872585039691799),(1761,117659959230487),(1762,123154966257689),(1763,564555065922452710034360025104),(1764,1035926881885814886),(1765,106115221594272),(1766,1094502817254269129),(1767,1094495120404390089),(1768,1396163716999208998),(1769,1288061932712206361),(1770,133605830910133),(1771,6124994650490130194503),(1772,11806492703664571342873),(1773,968367938397724810),(1774,1008889885857603607),(1775,576493741612089373),(1776,16711983320),(1777,100953940049925980071526414),(1778,4722911454162376327200),(1779,869298093920878737),(1780,1099011913835569335),(1781,972895731106341011),(1782,124806113878154),(1783,869298093786661009),(1784,576527280542384184),(1785,963876435008823382),(1786,67294763734654465589679396156875489312),(1787,13761721474687680520226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71a6fcc61119ed 0xf843a94dfb803e 0x1a7c36e81c69bfb 0x38063ca85d09bff) (w 0xec2701c0cb0c45 0x4ec34b43b18e6e 0x381627e866c8e6f 0x209a703c5f511b1)) (q (w 0x2c443444e09825e 0x382e0bd8bac9623 0x2e92706c16d104d 0x19ea707c7bf058a) (w 0x2e1c23b4e1184aa 0x6fc1674b878c5a 0x29443f34e1381ae 0x385618c86f694a3))) (q (q (w 0x92270bce090f7d 0xb3c03d8e19837e 0x38760b788269c37 0x387e3f3816b104d) (w 0xc543364e2184c2 0x35da712c63f1c47 0x37626bbc8d119ca 0x33042b3495792ae)) (q (w 0x38a607586969c4f 0x4dc09d80850d2d 0x96415686f69c57 0x38b61c4838704ba) (w 0x37c2717c5f711ad 0x10fc6b54df18b5a 0x38ce56a8af49c63 0xde438d86c91075)))) (q (q (q (w 0x10e46db4e3584aa 0x23744ed8df09c6f 0x32544fd88d70c5e 0x22bc34985790bee) (w 0x38e61978b3a9be3 0x1e6271dc52d0281 0x4cc0a0840301a6 0x1b0c500815702aa)) (q (w 0x38f624186388267 0x233a36ec6dd0d3d 0x4a409f844f0a3e 0x1c2c3d483350c32) (w 0x38be2b58e2e8e17 0x221446d82751bbd 0x209c34988af06a2 0x37c644d8df1115e))) (q (q (w 0x38fe15782b30d01 0x226c6f882691c2d 0x209a6f8c8af0d26 0x22bc44d8df106a2) (w 0x385e3178c1e9be3 0x39c075804f0d2d 0x13e0978af902c2 0x15c19c89ad0ea5)) (q (w 0x39c075869700aa 0x26b609f815f02c2 0x3302720c63b1929 0x390e2b1856509ea) (w 0x212a722c63b0d01 0x26b428880990806 0x25d435a8955006e 0x35c3be87730246))))) (q (q (q (q (w 0x4bc2968bf10aaa 0x293c1f08b88806f 0x9d401b8099919e 0x236c26084d709a2) (w 0xafc15c894d1aee 0x1a0431786430c92 0x1a2c42488d31182 0x4bc468844311ba)) (q (w 0x26b41aa869e806f 0x1df43b989750e16 0x234c460852d0aaa 0x236c04c82751092) (w 0x18bc321864905de 0x209c0978681006e 0x2374345824b110a 0x97437b83690532))) (q (q (w 0x23442218e2104b2 0x209a01bc2610fce 0x15543be897509c2 0x110c01b85270133) (w 0x1a2c13087e711a2 0x2c3a01bce2111ba 0xae446d8387031e 0xda434083690c86)) (q (w 0xe1c0c788088807 0x100a35ac2e505e2 0x1ad47108827025e 0x97437b8369006e) (w 0x100e44288dd04b2 0x2e92385c3131685 0x14f455d870b1b86 0x1a2c71080370806)))) (q (q (q (w 0x97437b836911ba 0xde6f8889b04b2 0xda41c282b90d01 0x9ac31b86588807) (w 0x1edc29887bd04ea 0x36dc70786b10f7e 0x23642d684391bea 0x23042fb85f511ae)) (q (w 0x2374346888511a6 0x234470e8827025e 0x212a135c34b1136 0x3ac2998161174e) (w 0x135c26886ad01ce 0x36f44bd8ba51b6e 0xc940c587e70886 0x221442488d31182))) (q (q (w 0x4bc46e88d10d1a 0x202467289468f6f 0x1a0431787b70632 0x100c46e868d110a) (w 0x234470e8827025e 0xe1417283891136 0x9ae01b826b1be2 0x2ef2201c6af14c5)) (q (w 0x18bc5a947b7885e 0x16b432e86590982 0x24f451988d70d16 0x2c2c36686cf0bee) (w 0xbc4413889b025e 0xdac37b8d891012 0x37c4135803706d2 0x35624a3c88511ba)))))) (q (q (q (q (q (w 0x26b6317894d8d16 0x17dc49e868111ae 0x237435a8b0b0d9a 0x4bc0c78809110a) (w 0xdc4a38389104e 0x9ae44d826b1be2 0x387446e868d12b6 0x2c3c099494791a2)) (q (w 0x370c0b486cb15d6 0x149c44288d31616 0x202417881339012 0xda41b586f71b12) (w 0x23746f888850696 0x26e41de8827006e 0x14f455d88cf11aa 0x256e13589471136))) (q (q (w 0x54c39480d308c1 0x70c0e080710352 0xb2c16688d704e6 0x280435485f70282) (w 0xd5436586cd0d86 0x2c2c6e18b0f06a6 0x64409988090fce 0xe2435a8167031e)) (q (w 0xef44678abb12b6 0x251c4dc853d104e 0x230401b826b0a4e 0x226c42488d511a6) (w 0xde46e8df1110a 0x96437b836917cd 0x1a445dc407184ba 0x38740c587e711a2)))) (q (q (q (w 0xdac37b8cb711a2 0x226c413812f06d2 0xf6c2bc8d2881a7 0x298c46d86df1b52) (w 0x20246e986cb0e1a 0xd2c038888501a6 0xda41b586f70636 0x37c4413812f006e)) (q (w 0x9d459d40d39136 0xb9418e88db1b86 0x221406983851c8a 0x2344348889b00e2) (w 0x16d2069cdf1006e 0x15e470141338a5a 0x236c31d8e410522 0xdc442889b14c6))) (q (q (w 0x54e6f883690696 0x54c38886ad1ba5 0x2024413812f110a 0xdac37b80d31b12) (w 0x226c01b807106d2 0x2c3c46d426b9be2 0x391467f816705ca 0x4bc1358389070a)) (q (w 0xdc03880d3104e 0x1bda038cdf11136 0x110c04c40d386d6 0x1a4429382610fce) (w 0x212a04cc8d11c3a 0x12240278409078e 0x5540ab85530aaa 0x4bc36286ad1342))))) (q (q (q (q (w 0x13c3888152809f 0x23041a58827025e 0x149c442884911a6 0x1c44688e1d0d22) (w 0x10e45f8404f9136 0xc746e18827025e 0x387404c804f070a 0xdc44d88d10d22)) (q (w 0x13e03885271be2 0x1bdc18d85bf0ce5 0x13e41b4836b0cf2 0x388a04cc8d51372) (w 0x23544dc84f90c8e 0x18ec2bc862282a7 0x33d41728b0f11b6 0x50422781530dee))) (q (q (w 0x5a46e986cb1402 0x26438b8cff1012 0x14f441388cf1576 0x37c4442889b009e) (w 0xde0388527006e 0x1a7c027c1370e6d 0x2660738e2880e3 0xe1a0a9c4d70aa1)) (q (w 0xdc436426b862a 0x185c71e861a806f 0x10262b9851484e7 0xa42069c36901a5) (w 0x121c66a44898196 0xc7470245158d4e 0x19ce34a8e0a8ae7 0x137e1ca875f09bd)))) (q (q (q (w 0xcdc19980b316cd 0x1b0e2b5861a8d6b 0x38a362c0f3133d 0x38e36f8da907b6) (w 0x191c2e283db0cd9 0xa0c5ff47378966 0x197424386368ebf 0x190c37b44878cb2)) (q (w 0x2c7c3c985d48c6f 0x21b24adc56b128f 0xad416d4abb8bea 0xea42c84aeb855e) (w 0x24661468918961f 0x1a3c2d687c50899 0x2d0e0e48cf68f8b 0x1f525a9c49115c9))) (q (q (w 0x2e9438d826901ae 0x2d9e2fb886c8fab 0xb825d3c5271841 0x111c4dc4bbd81ae) (w 0x30860c68e4297cf 0xdc35887d51bbd 0x209c44d812f06a2 0x22bc70688af0d26)) (q (w 0x1bdc0698dee8fab 0xdc3ea8303060e 0xe2c13280d299ab 0x33563ea8cd5070e) (w 0x9f2694c2ed1041 0x2f34165427d8df2 0x1a7436081428df3 0x674059827c8287))))))) (q (q (q (q (q (q (w 0x1a76128837a84fb 0x1b060778b0d16ad 0x1a7a1adc6d706b5 0x2140a146d785ce) (w 0x16fc3384d778106 0x19e43364ddf8746 0x12541ed85009be3 0x20026fac66d0cd6)) (q (w 0x20123c5c7ab0f16 0x36823d5c7ab14de 0xc5c3364a6f801a 0x18ec3e34da18c8e) (w 0xfc18f81229c07 0x1da4251850e807f 0x3c006814a9c17 0x25ec7058ba49c1f))) (q (q (w 0x14242554e0b95b2 0x25ec56c8ba50eb6 0x387651389028a13 0x319a710c43f0e4d) (w 0xbb43f04c679206 0x17746044e238fee 0x68416d45dd80da 0x2f424e80d49813)) (q (w 0x10e45608d08817b 0x2b064708c12893b 0x1cba714ce331835 0xdda71ec5330a62) (w 0x24a44644e4186ae 0x19c2721c3911186 0x4fc7054e4785ca 0x392e09f8ba49c93)))) (q (q (q (w 0x195a726c1cf19ed 0xdda32bc5810afa 0x221a727ce3d176a 0x3882728c8cf01de) (w 0x131c70585b50272 0xff42884e218986 0x14ac58f85b51402 0x14003814a9ca7)) (q (w 0x346a38d909cab 0x240078dc69caf 0x396609f887e9b8f 0x33da72dc6450cd9) (w 0x302272ec6df03e2 0x1aec0784c09834a 0x397e13a87be8d77 0x54a730c3e71065))) (q (q (w 0x1d5c2874153886a 0xeac2cb47578a22 0x399614383449cc7 0x20da535ca6b0ce1) (w 0xbb46984d299a52 0x3c3984e6793da 0x30f2398c00d0012 0x258a734c695030a)) (q (w 0x258e470884d1186 0x188c31280cb0c95 0x13b403b809c9cd7 0x5646ef4077822e) (w 0x377e0648344822f 0x2b62180c7070601 0x114c39347079c42 0x39b60b788249c43))))) (q (q (q (q (w 0x2bd2737c52d1049 0x8b45374e718a5a 0x229c73888229ce7 0x39de0b788229ceb) (w 0x2eba73cc3631ae9 0x35644884baf87ce 0x35644554e7b9212 0xda46a24e7d914a)) (q (w 0x1c0460d4e7f86d6 0x5e43ed47018a5a 0xda46984e8182de 0xda46434e8386d6) (w 0x12ea743c1b71d0b 0xda45f74e898c3a 0x3ec3c78d3c97df 0x6cc0db82668f1f))) (q (q (w 0x59c270882a9d17 0x3a3e0b78af89d1b 0x1f6a748c16b1055 0x226a749c7e3025e) (w 0x1c043f44e099c12 0xd846f747018fb6 0x5ec0ba88049d2b 0x132c07085089d2f)) (q (w 0x34004884e8a13 0x5bc3fc484f801e 0x238c4274e9982ea 0x3a6e26d88aa909f) (w 0x36c274ec30517c9 0x27bc6a38e9f94de 0x371e3f78dc69d43 0x36ec3fc81870fb5)))) (q (q (q (w 0x36ee74d8802830f 0x1f2274dc4cb1025 0x1f244fd4ea39892 0x28d42df85009d4b) (w 0x291a753cda90dbe 0x132c0ba8ad90a4e 0x291e1d58a108997 0x1d2a754c48b1705)) (q (w 0xcc5394eab86c2 0x2572756c2e1097e 0x3a3c64b4eaf8872 0x3fc0d34eb19b76) (w 0x10e42ab4eb381fa 0x1104269872e9d6b 0x6cc7264eb7887e 0x2b6e13f8ada9c9b))) (q (q (w 0x352600680091a91 0x188a072c0e5190d 0x3ae631d86df171e 0x1412150c36b0541) (w 0x3aee25c84bf079e 0x2d6a75ec63b1989 0x17bc5a94ebf8b5a 0x2d4e34086830aea)) (q (w 0x68a760c2b3052d 0x29bc54e83071ace 0x3aac2ef875f15a6 0xd1403489ef0bf2) (w 0x177e1b18d650516 0xb7417081eb1a8d 0x2a761b189ef1992 0x3aa2755c07b1459)))))) (q (q (q (q (q (w 0x25b43de843f0882 0x16b43588dbd15b2 0x3b0e11a82669d53 0x208c762c1311139) (w 0x48424980be9d8f 0x48607d8d3d0972 0xb8423381ef0f1d 0x33da0f7c0fb0972)) (q (w 0x20a2249cb4f1452 0x1f2a3c7caf9126e 0x20bc39847cb8ad6 0x28a667988d88e63) (w 0x27405083d90095 0x8e011809a8097 0x2dba04dc2bf0179 0x1a4c70840a18b0a))) (q (q (w 0x2dbe0618d38817b 0x11320fac31903e9 0x1a340a9444d8d16 0x1861e6806082a7) (w 0x2dca2dcc57d0b71 0x66c3704b73891a 0x230e4618ac08dc3 0x2a82560c16b175d)) (q (w 0x355c1a34aa1833a 0x2e0e32b8b82975f 0x127258ac68d1629 0xc0c6a9449d8d22) (w 0x34e63478de499e7 0x1da6a9c18f1d19 0xe743ce40778226 0x1e7651c8479091e)))) (q (q (q (w 0x2e7e5ec802d173d 0x3a7a5ecc23114dd 0x3a2c68e4d578f92 0x8b410c4de586d2) (w 0x339e1328ce68433 0x3ab26e5c3031b95 0x20aa675c2dd19d6 0x14f43e34e11825e)) (q (w 0x292c1188e789d17 0x58273cc36314ce 0x25ec35681671c22 0x15d467685609d1b) (w 0x3b2629e8ac914ae 0x147c28e828d1995 0x38457c4ecb8c5a 0x32c61818cb09d9b))) (q (q (w 0x11242b389a70a05 0xfdc2f049a79552 0x336e66d889a9d9f 0x1f6a768c4571269) (w 0x149c6104ed382e2 0xd841af8d309dab 0x15944b88a4e9daf 0x3b660b48af892e3)) (q (w 0x3b4a76dcaf30acd 0x266257dcafb02d2 0x10f42ed49998a7a 0x236426788149da7) (w 0x3b7e29e85649dbb 0x16241d08e8b1389 0x3b8612e80009d17 0x692771c5f70001))))) (q (q (q (q (w 0x8fc16d4ee58512 0x2240ca423f8686 0x226c264889e9dcf 0x235c26788129dd3) (w 0x3840978ba49dd7 0x237440c88ab106e 0x28ac5dc87f09ddb 0x3bc67578db89ddf)) (q (w 0x2be42b584a51281 0x3bce26787f9102e 0x1fe477ac12f1771 0x3be62678ef78fb2) (w 0x3a067408e910fd5 0x49e2b38cfd024d 0x22944098ecd1061 0x3b3441b4cfd91ae))) (q (q (w 0x3a4646e88191156 0x3bee44f8abf0fc5 0x20aa77eceaf11ed 0x4c40ae4eff82d2) (w 0x4a40b38ba482bb 0x3c0e04382489e03 0x2efa755ceab0491 0x2be44194bbf874a)) (q (w 0x325e64b882a9e0b 0x39325a1c1b31685 0x11b428e4e4d860e 0x205c0b488349e0f) (w 0x1ba637483a29e13 0x48618484eb0241 0x2d0a5b6c4c116d9 0x9045174f0b860e)))) (q (q (q (w 0x3c02786c3631afe 0xe0c67982d901ae 0x9646a38d7f1b22 0xd8c4f7800104ba) (w 0x26cc2d68a5a9e03 0x339477387190e6a 0x3b9e0318d9f02ce 0x3b9c0a5853d16a5)) (q (w 0x2f646cf8d4300c6 0x299c7508e790bc6 0x332468e8309060e 0x41b189ef1e02) (w 0xb4c6b78a7096a7 0x39e45ec8db11a86 0x332468e830714ce 0x17d41b189ef1e1a))) (q (q (w 0xe246588d7e94e3 0x17d41b18a7116a6 0x2d147504a718002 0xac45ff82450416) (w 0x29c42fa828b1aca 0x3b2a538c3630002 0x24fc5a74b538a7a 0x2d3e2368b52927f)) (q (w 0x98c6cb81690e61 0x33bc6434b5395f6 0xda45ffc3850486 0xe12677cc6f1963) (w 0x3bc40ca836904c2 0x33d45a1816719ca 0x38f268eca710002 0x78417e84410e12)))))))) (q (q (q (q (q (q (q (w 0x154c31989210b26 0x25442d68ebf12ba 0x37246dc856b0cae 0x1cc46338d991a62) (w 0x29dc49e897b1342 0xdbc1608cb1136a 0x29c40008cf51686 0x34c42648db885fb)) (q (w 0x294446b47098dee 0x1f43524a518992 0x58407680e91c7a 0x131c0978e8f1ac2) (w 0x241445588370fee 0x294446e8861119a 0x2be4252859094a3 0x23cc41589310ad6))) (q (q (w 0x227c46888f511e2 0xda41c2824b14a2 0x42c0c582fd0e12 0x268435681671a3a) (w 0x28cc4da8a7712f6 0x467a8b4315de 0xe0407242fd94e2 0x3b346cb4a518c5e)) (q (w 0xda4069873118de 0x24f4528895081a7 0x2d0c0698385136a 0x59c0c78cfd19ea) (w 0x1f9a528c97b0d5a 0x336c76e8ef30cf6 0x34c1c2824b14a2 0x6447488cfd0b5a)))) (q (q (q (w 0x33d45a182fd031e 0x25ec35681670002 0x2bbc51989b514ee 0x3afc67e40d394e2) (w 0x59c67282fd9d22 0x2ee2528c97b0d5a 0x3bcc658c7e71c12 0x33f417e8cdb1dba)) (q (w 0xc2452881911d22 0x1ab453b80d305ca 0x59c538897b136a 0x1e9a069c0010bea) (w 0x33f44b683ab0c5e 0xac40b382fd9dda 0x1e9e4bd875b0d5a 0x3abc3f580811d19))) (q (q (w 0x59c3d3818b1df6 0x23423d3c97b1342 0x234c46e88d71d52 0x18440b387a71182) (w 0x294677488aa8f4f 0x1abc19982011d55 0x35c52881670d12 0xe1417082690696)) (q (w 0x1c2412e81c9168a 0x1e9c672830919ea 0xbf2199c2b10ebe 0x32c44bd86ad0eb6) (w 0x6440c782b102ce 0x406985f50666 0x3be477642fd94e2 0x64417e8cb119b6))))) (q (q (q (q (w 0x34c2fa8333031e 0x34e0008a7102ce 0x194217ec25d0715 0x37242d686b10872) (w 0x27646748db91a62 0x34c6e580010667 0x33a44ec8dcb0e12 0x213a384c00101a6)) (q (w 0x1cc4293853d19be 0x1da4328842f0aca 0x31bc633897b0d62 0xb9460446518b5a) (w 0x24006800f1d7e 0x351437b86511d16 0x19464ec8dcb19d2 0xc241c5824b12e5))) (q (q (w 0x133c2b38d97085e 0x16b438486510982 0x33a437b8d311b92 0x29c40698dcb13b2) (w 0xb9467a40d38002 0x3abc4788db91d7e 0x1c260b38efc8ca3 0x6dc1b4830317fd)) (q (w 0x29c478586510f4f 0x17d400081670e12 0x3b644154b458002 0x3abc44f880d17ff) (w 0x72417080d701f6 0x19444bd86ad060e 0x2d14158875f0e12 0x34c00085f502ce)))) (q (q (q (w 0x372c199465194e2 0x186a199c0010ca2 0x9a422781bf0f5e 0xc2469e84b905c2) (w 0x200c2b585ad01f6 0x194645488a5114e 0x2be42b580d70e65 0x130464b8817102a)) (q (w 0xe940df8a1c8e13 0xc2425e82e10f5f 0x16b43848b4581f6 0x1ab426d81670982) (w 0x1c264da8a7712f6 0x33d43b88e851b91 0x3ec1848d3d0972 0x136c32887091266))) (q (q (w 0x17d478583330982 0x1946538800101a6 0xe9425e80d717fd 0x29dc5a28591101a) (w 0x15ac4bd89b50d5a 0x23c4479893111ea 0xccc2608651113e 0x29c400080d30bea)) (q (w 0x186c54485968ca3 0x12e425e844f074a 0x35c07d8eb08b2f 0x291453b85970e13) (w 0x25ec58f89b50d5a 0x244c48888f70ad6 0x17d45388651121a 0xccc260800101a6)))))) (q (q (q (q (q (w 0x7bc67a8c6e8ca3 0x3382544c8030612 0x1ad412b85cb00fe 0x1b94379865917d6) (w 0x1a0c395862f0696 0x178c2f285e70cfa 0x10e458985270c1e 0x248440a880f1292)) (q (w 0x24f453b8a33168a 0x2bbc3a389a10d5e 0x2a244bd8689136a 0xb0426d84d109ae) (w 0x59c26085f506de 0x109a03fc5ad0c22 0xe944258dad0866 0x12e425e869708da))) (q (q (w 0x35c06c80dd0106 0x23b40978af902c2 0x13744158851118a 0x29dc5a2880d09aa) (w 0x25ec4da86ad0e8e 0x17d403f889f11e6 0x1f2203fc1670982 0xc2469e81ef19ea)) (q (w 0x37626088fb1266 0xf4c63681ff0f91 0xb5c1dd8cf51b9a 0x245451384b905a6) (w 0x1d7c2368c371aba 0x4cc41b41ef96ea 0x23dc47582578872 0x3740f7816700fe)))) (q (q (q (w 0xac453886510ebe 0x130400080d30bea 0x29dc5a2407f8666 0x34c426d8d97136a) (w 0x276467488531b92 0xccc260807f1b96 0x13fa03fc00101a6 0x210c0e280cf009a)) (q (w 0x3fc07e8adf021a 0x164c2cb802101ae 0x1afc49587a91282 0xb0432e87c30f7a) (w 0x37642088990b5a 0x3741728cf519dd 0x229c454856b1e16 0x17bc34340dd8bea))) (q (q (w 0x1e9c6378a5706d6 0x1f8c06e855b1506 0x59c45188031046 0x17d47858191031e) (w 0xcce0df8d1881bb 0x135667b8d9918ce 0x28740df8bbd0f1d 0xe942ad8bf289bb)) (q (w 0x11342f184dd0d0e 0x346c5648cfb0496 0x18bc67a84d506d2 0x1ab453b8a3305ca) (w 0x26d45778ebf12da 0x59c2d680dd12f6 0x59c77785f51e16 0x4069807f0322))))) (q (q (q (q (w 0x3bd43fb40dd94e2 0x29c406e88ab106e 0x37603f819102ce 0x208c3f18ac11139) (w 0x368c3df44dd914e 0x321c27fc2690696 0xb943178cf50c4a 0x194626e8ebf12da)) (q (w 0x20c43f88ac111c9 0x2b0447546b59212 0x1afe48888370fee 0x3745a786b50ca2) (w 0x34c2fa82b114e2 0x37603f81910002 0x2c7c44e8129184d 0x1f8c2b58ac11772))) (q (q (w 0x59c45488a71046 0x42fa807f0322 0x32c4c1465194e2 0x2dcc1d2847b143a) (w 0x1e3c06b84b9097a 0x181c2f18bd48de7 0x14f42b0842f19da 0x1ab453b8a330de6)) (q (w 0x19444bd89b515de 0x1fc0c881670b5a 0x194606980dd0982 0x291453b80d70b2d) (w 0x4bc58f89b5174a 0x244445588370ad6 0x29c477786511226 0x59c00080d30bea)))) (q (q (q (w 0x374260807f0322 0x1dc464482488b2f 0xb84171838306fe 0x12f41d28a1d037e) (w 0x369406b807b0972 0x26d43568a770f1e 0x13040b384dd12f6 0x2d3c35a86bf0bea)) (q (w 0x29c40c880dd0b2e 0x406985f50562 0x150c23d40dd80fe 0x12d42b180fd0a7a) (w 0x2d6c1d284c1097a 0x13542b582e51282 0x29dc2d68d9918ce 0x356c27f44d5936a))) (q (q (w 0xb9431783870c4a 0x334226ecebf12da 0x213c39884ff826a 0x13042b181ef0a4e) (w 0x25ec3b484d509ba 0x37246cc8c6f1a62 0x3746e589d919d2 0x34c2fa82b114e2)) (q (w 0x37ba03fc07f0002 0x3b8c03f40d386d6 0x3761448d8280ff 0x340a0f7c3a51281) (w 0x29ba26ac1030182 0x125c75d44dd8416 0x2dd414680fd0c4e 0x10e42ed459788e2))))))) (q (q (q (q (q (q (w 0xa2c4b48aa48ca3 0x1afe07d89f88d6b 0x1bce17180cb10bd 0x395a3d3c5c90b21) (w 0x31e23d4c34706ce 0xbea429c3491b22 0x18c70781c91926 0xd241b28367028e)) (q (w 0xbee14582111aca 0x1ea63d4820d1cad 0xd1c1a282890345 0x1b1607d86c49133) (w 0x25264528e4b11c9 0x152c30385c90bd1 0x13442d685130a1e 0x12e43ea45c989ae))) (q (q (w 0x1ff24b4c4c10992 0x186a4c1c0c10d8a 0x14b452288b1143e 0x15ac6db8b1f0a4e) (w 0x22f42fa88bb0872 0xa2c13488b9104a 0x3aaa50fc2110692 0x3422538c0d705ae)) (q (w 0x2a2646788270a5a 0x110456fcb351c79 0x234c56f8d08968b 0x2b7e41388491182) (w 0x6fc0e48a1d1b91 0x2b7c25e82e1074a 0x3abc26084c909ae 0x29c41bb82e505ea)))) (q (q (q (w 0x92c38d877314ee 0x84450a86b1136a 0xd2c1b28367143e 0x1fc10883470692) (w 0x12f42e481ee943f 0x13244b487d5089e 0x4fc06b8eaf0982 0x225c45a88ad1c96)) (q (w 0x25ec3b486b10f3e 0x217a0f7c9b514ee 0x30b4456c4bd0f5e 0x136c3ea880501f6) (w 0x22c475784c10992 0x22e44da8a7703de 0x1132538c00b116e 0x2cd43538a150456))) (q (q (w 0xbdc17a848b0e5e 0x24844918ebf12da 0x26d453b879f0b5a 0x2b7e35887bd0cae) (w 0x3ec6dd89371931 0x37dc2434b4f81ae 0x19641bb837b0552 0x217c170861105ca)) (q (w 0x28744a081bf0af6 0xcd25dec5ad1246 0x262c0578b35069a 0x212c397854b0d2e) (w 0x4fc00c8e530a1e 0x22944728949130e 0x2ef442a88c711f2 0x25a425e844f074a))))) (q (q (q (q (w 0x134426b87d5169e 0x1fc75784c10992 0x1ef438d804d0016 0x25ec3b486ad0d62) (w 0x26d453b86890d5e 0x25ec35687089293 0x12f41d28bbc8e13 0x1ef438d800b0e12)) (q (w 0x13044da8a770d62 0x1c2603f84c90faa 0xe946848ba71235 0x1c2449980fb097a) (w 0x3abc26084c90faa 0x25ec3b987471292 0x1fc53885490d62 0x25260858eba8e13))) (q (q (w 0x1c260008a1f0e11 0x1c6c3de8a771779 0x38da50fc6b1136a 0x20944588a718a5a) (w 0x110456f4b4f828e 0x2b7e6de8ad9087e 0x239a5d3c0d71749 0x17242fa8aa518b6)) (q (w 0x28744a081bf0af6 0x12e425e844f074a 0x13042648ba71512 0x1da453b892115be) (w 0x25ec4da87730f3e 0x23922e4c5ad0d62 0x2d3c2e4883114e2 0x1726094807f028e)))) (q (q (q (w 0x25a43ea846d1159 0x35c75784c10992 0x26d45d288b114ee 0x7be00588b903de) (w 0x2e9c25e83a5143d 0x2b7c26084c90faa 0x38f45da8672915b 0x94c1278831142e)) (q (w 0x21543588db71316 0x7bc45688f9118e 0x135c03f800b0252 0x42e484391b7a) (w 0xfbc45741ef8e12 0x214c0e48eaf0992 0x34da1f7c8470512 0xd9c1bb800f05ca))) (q (q (w 0x22643628d910696 0x267c40488d50512 0xb9406e8c088b93 0x172444c834b06ee) (w 0xfbc56f84c909b6 0xfbe03f86b10e36 0x1c6c12784411c9d 0x1ac450a8dbd15b2)) (q (w 0x235c1868d3c8b93 0x7742e484c91266 0xd2c1b38a6f1062 0xa2444c83491b22) (w 0x23e445c88fb0e32 0x1fc1f78855118e 0x1ebc37943ef8a92 0x3f45ba8969097a)))))) (q (q (q (q (q (w 0x130426487d50b93 0x26d453b88471d5e 0x1afe35f87fc8d8b 0x132426d87d50b92) (w 0x29dc3628adf0982 0x38ec41845c9936a 0x11bc4bd88e50ed2 0x1f5407d8969089e)) (q (w 0x229475784c91266 0x1fc1f785c90e32 0xfbe0f780010a92 0x6ac0d7810b0651) (w 0x27e2085c6bf1812 0x2b7c26484db1306 0x22c22e4c8470e32 0x2b7c56c86bf9cde))) (q (q (w 0x6435c80f08d8b 0x394c60d8ba51096 0x1ab446788d3104e 0x134426b84b912f6) (w 0x1b1426084c909b6 0x16b44da8a771242 0x132456c40f18582 0x20c42968c9d11ae)) (q (w 0x4a40a280f111ca 0x172406480c1014e 0xfbc03f800103de 0x3044b48eae81e3) (w 0x3c41f785c90192 0x39b2078c07f03de 0x5ec45c41ef82f6 0x136e0bd884687df)))) (q (q (q (w 0x1726078807f03dd 0x1ae645d87dd1161 0x1ea2362c5c910f9 0x1fdc04382490392) (w 0xd2c50a824b04aa 0x1fc45f8907068e 0x1c2636282110b92 0xa6416c81c9001d)) (q (w 0x132c40c82ff01e6 0x94c17280dd11ba 0x82c50a8377049e 0x23ac44c83490696) (w 0xb04358871b04ae 0xa2403f88bf120e 0x1b142e487090e6a 0x11fc14d8d6a81bb))) (q (q (w 0x2b6472987bf0882 0x4d40998e3b06ee 0x1c6c1a8852d1cd2 0x20dc4bd87690d62) (w 0x2414466886111d6 0x374455807f117e 0x35c57c41338b92 0x109c3ea83a5097a)) (q (w 0x20dc29083e11632 0x130429384391156 0x1d1c0998eaf1a12 0x1ac44bd87730d5a) (w 0x172406e890d00fe 0x4ce058879881bb 0x143a12bc1970095 0x25ec3b48ad916da))))) (q (q (q (q (w 0x2e94076870685ff 0x2414466886111ba 0x2e9406b82fe8997 0x23ac29684cb05ff) (w 0x4a42e48147106e 0x25ba265c0dd009a 0x2e9433987bf01ae 0x22fc455883706a2)) (q (w 0x172426586c580fe 0x2372265c0dd0252 0x23ac29682ff1c16 0x1cd40948145106e) (w 0x1b1406e85c90996 0x5ec06e81290b92 0x37603f85c9117e 0x11ec1cc848d1a45))) (q (q (w 0x6740cf861a85ff 0x172622b86c28997 0x22e445e89671175 0x12b41d5890a8d87) (w 0xbfc53946c5979e 0x1a7617b869c85ff 0x1b4a383c2f914f1 0x2262369c6b10e36)) (q (w 0x1f2c45d45778aee 0x1ebe0658b548e13 0x1c2645c87091179 0xf3e1e783d30245) (w 0x267a339c2e50ce5 0x324316410b8216 0x15ac69947cb818e 0x116e22d8e208ffb)))) (q (q (q (w 0x1c441bb896f0669 0xdb434047218e42 0x1c5cf485394be 0xe5c2f58a6890fb) (w 0x22b610883489133 0x18b2490c63d1695 0xf7a4b4c28d08e2 0x3782023c5c3008e)) (q (w 0xfc428e43df89d2 0xe742088a4e8b87 0x260e07e8c3492df 0x27e61f881470a41) (w 0x15c40d38eb30ca9 0x287e2378a5c8cab 0x2ae22e1c5c315c9 0x29762748a83082e))) (q (q (w 0x298a538cb5d15c9 0x29c45a64a37946e 0x29e62bc800094e3 0x2452544c1110dbd) (w 0x2a543124adf9882 0x28c254ac66d03f6 0x2d2e0dd81b50642 0x2d3e31d8c531c89)) (q (w 0x2d5624784990c51 0xfe25aec3cd0969 0x167425e4b6d881a 0x49415b80d48b3b) (w 0x1bfc5314125823e 0x1eac44042b79b1a 0xfd620783f48dff 0x12f23d5c86319a1))))))))) (q (q (q (q (q (q (q (q (w 0x1f6a016c02d0052 0x20425cfc17702da 0x143a5d3c88d01be 0x113c4944bb5827e) (w 0x24dc56a8bb4977b 0x2fae4318bb495ab 0x61e0c38dc51019 0x2ffe479817b1175)) (q (w 0x20a260dc17b1161 0x5a44024c2782da 0x5cc3fc4c35904a 0x316e3488ad89883) (w 0x264263cc4c10a4e 0x1d841bd4c978102 0x376406f892e8ec3 0x306e60d88de925f))) (q (q (w 0x1ba23d5c7ab11e5 0x111c2b346e9944e 0x32c623882909933 0x1ba3e0c0c30f81) (w 0xc4469e408f811e 0x2a5e6f08a9699b7 0x337e20a841d03f9 0x3386334859b0c45)) (q (w 0x188c31283151961 0x32da305c60b0cda 0x12d254cc31b1532 0x5b46204ce199c2) (w 0x33be03f82909883 0x2d7a17ec31905f9 0x20ca67dc4c10a4e 0x2c7c50089290282)))) (q (q (q (w 0x1fa42d680bc9a07 0x1e7c47588b111ca 0x42fb86b11a06 0x12e406b878e9a3b) (w 0x25ec3568d03089e 0x22c442d88289a47 0x1c8c69188eb1016 0x326457d485b8d12)) (q (w 0x20ea42dc85b02ce 0x348c35687e91b46 0x111c5984d3792f6 0x12d42278d1c9663) (w 0x34dc0b38567079a 0x26e4293885b1662 0x261242dc32b137e 0x281c42d4d1d876a))) (q (q (w 0x1bfc59d888090b7 0x13fe27f882a9a7b 0x28044798af51055 0x283c6918b1f03de) (w 0x22cc0b6882a95eb 0x193c46f41ef83de 0x283c29381ef15ea 0x36b43a9485b90b6)) (q (w 0x30c3164af591e6 0x57a691c4b91866 0x218c57a49c39386 0x216e5c6885a95eb) (w 0x2962243c7b9090d 0xbd434f4a59872e 0x2f2e07f8bca9ad7 0x27ea49ac9351055))))) (q (q (q (q (w 0x1abc19a82691aaa 0x35be0008cd10ed6 0x22cc415813506a2 0x2a526c1c8f311be) (w 0x2fdc544862505a6 0x16ec1eb8c510562 0x19a46f086df1372 0x23c0d64a958c76)) (q (w 0xc841db85f719be 0x2fc2047c41d032e 0x10e456a89b11b46 0x27ec2cd84bd01ae) (w 0x265404783110c96 0x311415a836d0466 0x113c238848f0a8e 0x360c1fa81fb19c2))) (q (q (w 0x149c31d86690dbe 0xcac42d8a95029a 0x2a5452c863b152e 0x216c54a81ef10b6) (w 0x11c4677408f971a 0x289c483868b0c4a 0xc864dc81bb0b06 0x17dc5a38cb11929)) (q (w 0xc84506807f0002 0xede0478e870656 0x23aa42dc68b1221 0x325400049b18d16) (w 0x3254658862297e3 0x4658c5f70562 0xac266fce870656 0xe5c3118cef8dd2)))) (q (q (q (w 0x2f740234d838732 0xc1c11d855d0322 0x19fc64383890612 0x268c19a834b18ae) (w 0xf9c3b587670d5e 0xe5c293813f176a 0xd2c07280010bee 0x2fc413481a5066a)) (q (w 0x4fc5da876b0d5e 0x216c6c1844f1362 0x337c03f8b751796 0x149c1db8a59029a) (w 0x11e195808f07ea 0x340a11dcee3168d 0x5bc68443b7941a 0x1dcc1db88df1052))) (q (q (w 0x283411d844f0d62 0x11c2c485271372 0xede6778d228477 0x2cc469b816b0fd1) (w 0x25ec3568dd31016 0xfd65f58829110e 0x6445bac68b0fed 0x20ec06b898f0ace)) (q (w 0x5ac0084bdd9b5e 0x26140fa800d0e62 0x40b38aa313b2 0x59c2b38cc1079a) (w 0x4fc3b5897517ba 0xfd442d89b1176a 0xcac1db844f08e2 0x330457d4011872e)))))) (q (q (q (q (q (w 0x2f740b385670242 0x4fc3a9876b12ea 0x1fc42d89b107ce 0x149c11d8a590022) (w 0x19e43208589011e 0xe8a008c0470c86 0x150c2a283210b12 0x4860c88c98808f)) (q (w 0x1fda11dc68b1219 0x42190c68b087a 0x341c3984011971a 0xcd21facbef13b2) (w 0x123c25a4641827e 0x106c2dd859b0746 0x39fc1508cad0562 0x7ec30583151a8a))) (q (q (w 0x18ec36f8de10cd2 0x46195808f0022 0x23fa047c4e71371 0x23ca2cdca27177a) (w 0x2c7c0478a0109fe 0x23a27fc5270b36 0x13fc008460b937e 0x13fc2608b5e89ff)) (q (w 0x13fe0088a070a4e 0x113c4b68b050f7d 0x24d4478813506a2 0x281c47b88b31056) (w 0x149c27f85f316be 0x44195860b0982 0xb840e880f089ff 0xbb444380fb187e)))) (q (q (q (w 0x4391837705ca 0x6141a885530efa 0x23ac45888df1052 0x182c52c850509fe) (w 0x1254260832b0a4e 0x2bd2078ca070022 0x139c02344ff8a4e 0x11c50684fe808f)) (q (w 0x13fe07880110656 0x188c5c18569161d 0x18bc24187bd14ee 0x113c4b686b1136a) (w 0x24d4478893107f6 0x184429385f30a8e 0x231447b84950982 0x3c427f8047141a))) (q (q (w 0x42023c32b0022 0x237a023c04719f6 0x11c471808f19f6 0x4d46b740478022) (w 0x3c627488f31056 0x13fe34884390aa1 0x113c0a08e610a19 0x42fb82b10c46)) (q (w 0x130427f877312aa 0x1254622834b01e2 0x4402384e90c76 0x3ae469540f18a4e) (w 0x32c42fb830b0562 0x362a2a8c63b1d0e 0x261615889358b7a 0x237a513c5510001))))) (q (q (q (q (w 0x130429380f116be 0x2e34023801109d2 0x11e5c588248023 0x310461a40f19176) (w 0x1aae21e86aa95eb 0x2254582c1311615 0x1f8a587c819106e 0x2d7e45388231582)) (q (w 0x2e0e143820b0f91 0x32ea3c2c43b0f09 0x2e0c1a24bdd9bd6 0x13443cc4b83868e) (w 0x75407f8aa48f33 0x363c0e782da97d7 0x5e43c24bef8516 0x123c24a8b4682f3))) (q (q (w 0x2fc60bb883a8f0b 0x2a54455868f1251 0x229c44e8527112e 0x15142a183b7089e) (w 0x24a261ac8a3011e 0x42a888ab0d16 0xedc453844f186a 0x150c2a2889d0a4e)) (q (w 0x121a1dbc8a3011e 0xd5c49e81c10d4e 0x24bc36689c306b2 0xbb43478b0b01be) (w 0x2e341db41c182da 0x10c43cc43598022 0x2d40bd85550aa6 0x1dcc3b4815319a2)))) (q (q (q (w 0x22ac49486b112f6 0x227c4508527093e 0x54e4d78897114e 0x229c1588bbd0c45) (w 0x26bc0a9863b1dc6 0xd6444e86110a4e 0x3d453941538022 0x2d1c6198505000e)) (q (w 0x3b8c1588785177a 0x1a3444e88a70a4e 0x2964008889f1156 0x2e340a98a2706b2) (w 0x22dc347859a81eb 0x22ea0a9c8e3120e 0x2fd21acc8251c52 0x29fc316870501ae))) (q (q (w 0x149c494844f0d12 0x121e12a86aa876f 0x70440a8b310fe6 0x24240b681310b5a) (w 0xedc42c88fd1066 0xede158861105da 0x154641b8b8b1221 0x281c2a883b701e1)) (q (w 0x18b2078c52702a6 0x390413e43b797ba 0x28b459d8723010a 0x704096816d0d12) (w 0x2134470880b01be 0x4b647585ad05da 0x4b459884870fd1 0x2394176816d0b5a))))))) (q (q (q (q (q (q (w 0x3c441488eb1162 0x390c2a280110c22 0x54c4dc808f140e 0x2242078c5271dc6) (w 0x3c444388211716 0x16d2078ca070a4e 0x23ca096c439030a 0x7bc327882b1716)) (q (w 0x13444b14153941e 0xddc32e835709ae 0x93c1298723127a 0x342424e877d0eea) (w 0x239446f85ad05da 0x54c41488eb1162 0x151c1fd81ef141e 0x3c477182b117f6))) (q (q (w 0x4b444041538a4e 0x149c0a988211112 0x3c65c680f1141e 0x68a096c17b11ed) (w 0x36c41a282111caa 0x54e1b184710c3e 0x31b4664811b0711 0x2d1c3168505051e)) (q (w 0x1e146ea8c4502a6 0x27bc4dc85f70af2 0x46e07a80f106c6 0xd8c64380e51971) (w 0x46e08d80008383 0x40430f8e550689 0x16a2243c3630382 0x75c07283d70c3a)))) (q (q (q (w 0x34740fa83890ace 0x12f42388487031e 0xe641d985f70dd2 0xd8c4f783971506) (w 0xd8c5748db083af 0x7040a983b68767 0x27647078b8282a7 0x17e40a9818f03ea)) (q (w 0x2a0c0eb82b11baa 0x27bc08d839714b2 0x2e3407880f506c6 0x46e1f3817881e3) (w 0x38a0a9c4e91529 0x2b043f5417983e6 0x75e46f882b11e6 0x2f41acc3591161))) (q (q (w 0x16ac124807b0e02 0xede3488da91d7a 0x324c1bb807b06b1 0x1c8c51983b705ca) (w 0x10e427f877d0eee 0x5e40f781d70d22 0x7f40fc8da886b3 0x65c0bc8359014a)) (q (w 0x107426084f10f92 0xd9c19d839f082a 0x31142a38a970696 0xac464a8bfb1822) (w 0x18ec07a85270bee 0x4078815314b2 0xd666a28ea483fb 0x31420fecb8d03f9))))) (q (q (q (q (w 0xede4dc8e550202 0x311454b848f19c1 0x292c60a83b714b2 0x7ec18a831d17b2) (w 0x106c27186df0cd2 0x7f41b18db313de 0x3c6078863b01ea 0x225c3478bbd1b05)) (q (w 0x39f207ac8a71156 0x3d43178ee312d6 0x225c347880305f2 0x2cc45af40f59156) (w 0x149c30589b901ea 0x113c3bc40f59146 0x246c2868495074a 0x1dcc4fe89551526))) (q (q (w 0x6141f385271a12 0x3d452c8897113e 0x229c44e80f11046 0x2f2c3c840f58022) (w 0x26e404786671aca 0x25a458085890cf2 0x3d40788a7903fb 0x199c0348d64876f)) (q (w 0x329c33c810b083b 0x3b8c15885f91602 0x3c407a828b093e 0x19542d18a7281eb) (w 0x165c23880f312d2 0xedc07a80070016 0x1d2a07acb8d01e2 0x1a2c03f410b86ce)))) (q (q (q (w 0x3c407a80111156 0x168c7598e88876f 0x28340fe808f0562 0xa2c6d8807f1912) (w 0xd8c4f780f1083a 0x177a0fec0f5076e 0xa2c6d882130be6 0x3c407a83b703fa)) (q (w 0x1c8c22886de81eb 0x14344d5876b0982 0x188c622844f0696 0x61477182b10f0a) (w 0x18ec293882314b2 0x227445383e7112e 0x3d40a989af113e 0x3512008cb8d0022))) (q (q (w 0x10741b2836717de 0x11c462f8beb034e 0xb720a9c63b1bd2 0x363c36f81fd971e) (w 0x37a40a982b10216 0x42e31d8c5f0516 0x17dc75c85f50561 0x4418580011a56)) (q (w 0x3c407a863b0216 0x2d1c3c28cd28023 0x3f40d140f18022 0x57a07ac2e3194e) (w 0x3844e6410b92ea 0x3c629c80f082a7 0x12ba0fec1fd0c51 0x2b9c44743b79396)))))) (q (q (q (q (q (w 0x2b9c400445191ae 0x12565048162890f 0x36fa24ecdf10ac1 0x1ce227fc15f126e) (w 0x15466648363062a 0x354404084950bb5 0x12563fa88db1216 0x154418a820b0ded)) (q (w 0x3b4a2cbccc9199e 0x27bc26e459b8102 0xd8c6678551062a 0x2dcc23b44dd9992) (w 0xd8c31181071592 0x6442d1c5790c76 0x3a8c74f45df89ba 0xd0a305c25d04b2))) (q (q (w 0x171230ec5df0702 0x19b433584f90bee 0x18a62ef838304ba 0x18a415982410c39) (w 0xe0c3268a310c16 0x2c9c36545df8bbe 0x183411585b88c17 0xa443e461d8c1e)) (q (w 0x193e5df842a8c53 0x195604082551259 0x1cba355c53d182d 0x21ea269c4d309b2) (w 0x319443d46e98bea 0x1d2e29e8b4c8e03 0x1de6218852b0aa9 0x8440a38c2f0491)))) (q (q (q (w 0x1e6662885c48f23 0x1a9243ec12f02c1 0x2c081492d81b2 0x2d4393492f800a) (w 0xc3c63349558902 0x25a60f485b892c7 0x36408680a902bd 0xc641898c668153)) (q (w 0x26ae0b7883492d7 0x1b5608f86d50149 0x21ea4bec97d02c9 0x1c024d7c38904b2) (w 0xe2c380c83502d6 0x20d24e6c36f02ce 0x25ac13187f502d6 0x1b5461049fd9e12))) (q (q (w 0x8dc41a816b0fea 0x46408e89fd0712 0x26ac47a81671206 0x46678489cd12d6) (w 0x1cb43b48dfd00dd 0x3344bd80230076 0x123c474814d023e 0x111c66085390936)) (q (w 0xa4c41a816b0fea 0xd8411b822f1152 0x26bc29381671206 0x1a2c08c85630ace) (w 0xc74189896b1226 0x59c4e683090632 0x8e78489ab11ea 0x1fd404e807b12f9))))) (q (q (q (q (w 0x22a441a812f02d6 0x27f41c48361046e 0x25ac08a89130d16 0x35c7848167063a) (w 0xdbc38040238046 0x8e0b380230716 0x20d2037c4fb0241 0x8e01188bd02da)) (q (w 0x22ea04ecbaf0bc1 0xa246be40cd951e 0x144c3a08428822b 0xa241a0879c8233) (w 0x5140628a38823b 0x74414481a0829b 0x18b211bc2e105ba 0x275c3c643098af2))) (q (q (w 0x17cc43943618bb6 0x3ae459986de8937 0x1c0622b87a08dab 0x144a3a0c1311049) (w 0x10f43dd478d88ae 0x201418888808f77 0x26ae51b8c4692d7 0x1bda4d7c56b1221)) (q (w 0xfda4e6c7d50a9a 0x282c5bf43f7881e 0x1a4c459440f8102 0x1a4c45e49d78d22) (w 0x22bc22b899693fb 0x29ba504c6910d26 0x1ce218bc31f062e 0x1a4c63b4a0b98fe)))) (q (q (q (w 0x289e1b38346941f 0x283a51bcee302b1 0x13e44eb4a0f856a 0x22dc1d14a59940e) (w 0x1a4c44b4a8f8d26 0x2a5634988249527 0x2012573c6931161 0x1a4c4574ae98d26)) (q (w 0x2cdc6f48ca4964f 0x28244fe863b0dbe 0x1b2c500850f089e 0x281c2938b2715a2) (w 0x1bfa504cae915ce 0x14f44e846ff8f16 0x13a46aa8e02966f 0x171c4eb8a0709e6))) (q (q (w 0x1a4c4394b8b8a0e 0x13a459384c1198e 0x2e3e1f389d7140e 0x1a4c2ff8bc51171) (w 0x115c26085f7171e 0x13a45938b8b13fa 0x22e22ffc9d7140e 0x2e3e2fb8b8b8d26)) (q (w 0x57a2ffc5ff0001 0x113c09484ab1396 0x272e2088b250a42 0x1854000856b171d) (w 0x113c2558755148a 0x19f43178b6313fa 0x2ba407081731396 0x13042748b2709fa)))))))) (q (q (q (q (q (q (w 0x2a3c2a285ff15ce 0x281c4eb8a5909e6 0xeac7718b8a971f 0x2e3c546812902a6) (w 0x13a459384c102e6 0x13cc54784fd15d2 0x2b9c4eb8a59140e 0x3b8c4394b8f8bfe)) (q (w 0x13f457484c102a6 0xe7c4b88167171e 0x2a3c2a285ff15ce 0x13a45938a5909e6) (w 0x2a3409489d7140e 0x2b9c2798a59151e 0x2ebe4eb8a070bfe 0x1e545228ee30e11))) (q (q (w 0x38425587590eaa 0x13f45748b270982 0x13cc547854509d2 0x146c50389d714b2) (w 0x13a45278baf089e 0x281c2798a8f0a8a 0x2b9c2e389d714b2 0xac2384cb8f0bfe)) (q (w 0x3844e545998b32 0x2d8c20b8bf702ce 0x13042ff8ae70e12 0x13f457484e9164e) (w 0x13cc5478545073e 0x3344eb8a59140e 0x3b5428745ff8d26 0x25d45008789100a)))) (q (q (q (w 0x115c5e7875d0eaa 0x54a384c131116e 0x16ec5748af510e6 0x275c24f8a071662) (w 0x17cc5c941538bfe 0x26e45348a9716b2 0x27f4502863b02a6 0x17fc54a81310e12)) (q (w 0x54e45b89d7140e 0x268c25583e90851 0x1b3c1d683a71392 0x2040b1840f0d9a) (w 0xe9c0b58a94874f 0x22d40a987e5087a 0x17cc45d4153908a 0x2e2c54a8ac1074f))) (q (q (w 0x27f421e808106c2 0x38440283110dbe 0x54c07788810bfe 0x2cc44dc4361940e) (w 0x20141b087e51842 0x275c2ff815301c2 0x16445c54153916e 0x380c30185f30ad2)) (q (w 0x22ec4fe80850856 0x36bc69783e90942 0x29dc4d18753176a 0x1b343678a931402) (w 0x3843c48a090d96 0xef45988ae915ea 0x1a4429389b90a86 0x211445a88b7140e))))) (q (q (q (q (w 0x4c40a9849f0a0e 0x54e2ff89d7152a 0x54c2b08a371981 0x22dc4eb8a070bfe) (w 0x1eec24d88ba82a7 0x1f9424f81311582 0x3320a9ca9502a6 0x1d943d686150ad6)) (q (w 0x3321b0c1310a1e 0x57c3658a0119a2 0xd8422784b901ae 0x4c40b386690c5e) (w 0x27f45fb8b8b07a2 0x305c60c8bf3152a 0x149c4dc85430022 0x141c45b89d70bfe))) (q (q (w 0x3365038153164e 0x1b3c4d18c9f074d 0xe941e683bb02be 0x12e425a8b3d01ae) (w 0x15842178153164e 0x17fc066856302ce 0x1b621b0c13113ae 0x1eec1d28bf31512)) (q (w 0x22dc66087e50326 0x281c0a98b270a0e 0x17fc06685630ac2 0x1ae21d3c13113ae) (w 0x16721d6c5070be6 0x1dac4ba815f01ae 0x19140ac8669075a 0x4c41b0844f074e)))) (q (q (q (w 0x59c5038153164e 0x275c2ff80cd0ac6 0x1dfc5bf40cd952a 0x2a143f280d70102) (w 0x10bc45b84651982 0x17fc2b181670ac2 0x54e29083e10a3e 0x2dfc5a880e112d5)) (q (w 0x204214874912ea 0x330454787e51a4a 0x59c21788b7140e 0x158420683e10ac6) (w 0x275c34880cd132e 0x7ec50743618bfe 0x19145db8a5f0cda 0x17fc0a98b2706c2))) (q (q (w 0x265c29089d7140e 0x54e0668ae70d22 0x111c22285f30b29 0x275c2b088b7140e) (w 0x2d642ca43a78bfe 0x28145b1840907ae 0x21cc1d38ced08f2 0x281c22780c9095e)) (q (w 0x17fc4eb8561116e 0x63462943ad964e 0xd843228ced1592 0x2b9c50383ad0a3a) (w 0x1b344e48b270ac2 0x265c2b1816702be 0x275c2ff8691019a 0x5621d6c1530252)))))) (q (q (q (q (q (w 0x10341b083f90be6 0x265c2b08a0700d6 0x17fc4eb8691019a 0x297c63b440982a6) (w 0x33b423c863b0b5e 0x12bc43983a7124a 0x102428e8bd3089e 0x57c36689c9075a)) (q (w 0x59c2b08ae7140e 0x1a4406689970ac6 0x54c09489d70bfe 0xd8452743a7964e) (w 0x30841888ced0dbe 0x38407788051102 0x22dc5038b27074e 0x3344cb856115ce))) (q (q (w 0xd862ff89d70d22 0x2a4a1d3c0fb0325 0x2a3c4fc861904ea 0x19b469288470c5e) (w 0x22040c9811101f2 0xe9452284bd074e 0x1f9441d895f0d96 0x113c23289fd1982)) (q (w 0x281c28e8bd31e0e 0x15842178ae7116e 0x3344cb856302ce 0x4a44eb85ff0d22) (w 0x211a088c36102a6 0x146c25c8b3d0182 0x54c1b0811100d6 0x3362ff80cd15ce)))) (q (q (q (w 0x4466978bd7188d 0x103a0a9c1351355 0x1a4c066436181c2 0x47e06a811e819b) (w 0x11d21d3ccf10cd1 0x2f5c28743ad99a6 0x102613481290c32 0x1a021b0c3ab06c1)) (q (w 0x115c257447593be 0x227c42b882a8937 0x2272250c0cd1166 0x26d228dc78f09fe) (w 0x19b22cec6170f5a 0x2de22ffc64718fe 0x9543064603899e 0x2e5c51989888cd3))) (q (q (w 0x5cc568470995de 0x1d563ad84ae8e93 0x243a3acc36718b1 0x1d7666888d90e02) (w 0x115c3bfcc4b163d 0x66c0cf85d48f13 0x59421284ae8f1f 0x5ac5dc41658a26)) (q (w 0xc640b48808924b 0x3834457496b904e 0x275e0b38cd49397 0x27f60b38df3153d) (w 0x1bdc132896b0715 0x59c4eb8e9513fa 0x275e54d8aee92d7 0x25ae70f896b1395))))) (q (q (q (q (w 0x1bdc7398cab0e71 0x235434588dd062a 0x47a4e5c1f3006e 0x2c2a08fc39907aa) (w 0x20244428dc3161a 0xd2c3178c8693fb 0x282627686de940f 0x2342507ceb70aa9)) (q (w 0x25ac293853d1a12 0x29660658294946f 0x26e4534c4fb1661 0x62c74a4a899842) (w 0xc4c70a4a8f933a 0xa7405786a09527 0x1c141bb82c9059a 0x1a24129824f0e46))) (q (q (w 0x234c17286a1972e 0xcac442896b1092 0x2a5601b88af019a 0x25ac42488d30d41) (w 0x3ad44684a9b8656 0x2b9e4b584c109fa 0x202435887730dbe 0x2a5454d89db05d6)) (q (w 0x33401b888511b6 0x3343584a95915e 0x259c5d088d69537 0x1e6c1b38917139a) (w 0x178c1148b350d06 0xf2c1e08b130c1e 0x14cc21c855709be 0x234c01b85270a62)))) (q (w 0xbb44b588c11092 0x1dcc573879f05ce 0xbac4048a951536 0x3344ed88af110a) (w 0x1dcc4b588d11a12 0x3cdc8271536 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,133605495619799),(17,16241279009),(21,101167351849095),(22,118761685377159),(27,117660227911766),(31,75263602025642968384438417),(33,954875282531164297),(35,7084126243886818091072),(37,435805674616520401644369838214),(39,14351864159359312551942),(48,60755865032504556324528270),(50,6494024117452704669832),(55,1013420430030217361),(56,2028404386283927211470834052063238),(59,5050884557557899726109563908374667),(63,136352395354240),(71,1026944424931434711),(72,117659959230615),(76,14351864157160289263626),(77,16442941589),(78,73148720008355277063020714),(80,1094502817254269082),(84,86448526675474819022266387),(92,127242468005662085500534803),(93,65289816507438526505361544),(94,202317119365137),(95,14228545685),(102,1572993),(105,106114483224721),(109,1013422079767593088),(110,9150620989088540393569),(113,1121529913314574513),(114,134156123603121),(120,69521647356570215791648968),(122,64986515114354248252702858),(130,1657384043413250121),(131,1099011912359174291),(133,238046415110166),(136,300841516183052708932779621001109019484189),(138,842273747041968275),(139,75264118800224048507191465),(140,3357676760570014154766),(141,4722848421362262564881),(142,4908922546218674473202130250719370),(143,517519691585273116622387822728),(144,1013428676904624273),(146,65289816399337291370348680),(147,4564077006535383658608659358941318),(149,15089733908563463725062),(150,1117015860943790113),(153,282280555275775397087943393303),(160,12765561280206010277917),(161,1825580289944514897476308764278790),(166,8634062617628936134794),(167,3383607),(169,287236849089221411937397956637),(172,136904634466517),(174,32342123342418309883805710),(178,856757880895007686586844528662),(188,1121529913314517161),(195,123155504037921),(196,436884901674221593),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(222,194621209362531),(224,74962403881163407320596632),(226,1324087979945549830),(227,1324114368224616454),(235,1053965472737919072),(236,112443752355270242096283730),(237,55919534564749182701256838),(247,15033958433),(250,1013428676367556761),(253,136905573990569),(254,604188189753717388217981264050),(259,1342104577746755594),(260,1342130966025822218),(267,101167352135815),(268,1053939631262097546),(269,1053944578930204810),(283,6899911046515867697290),(285,136354877939814),(287,56826413432934087280435375),(299,4543735173391994614669063132119174),(309,1121502422705283232),(313,112443752355270242096021554),(317,282280554095039643588122443794),(318,282270278373146871828672757766),(320,828762948898177171),(328,837769598330101906),(329,1089973376620331187),(330,1089971177462849682),(331,1089973376486105234),(336,134156190752941),(341,126034796609696959604080660),(344,15705358563),(347,34758831188952601950634006),(349,66801121396443998319747208),(362,62478746394127924395127306217507848288),(367,819708464737247286),(381,8966144543354502111371),(382,869290946692645017),(383,73148498570861897797746822),(384,2434136759790973803798492227059736),(388,133604757094575),(395,9187505471138766872729),(400,136349106577489),(401,1116998273120780440),(403,1116994424628682904),(409,13208620921142909927527),(428,9187573048773214306472),(429,247606446115881701997610811420),(432,3800421136334361665553),(458,14499591248083033849922),(467,9187577553474769576146),(470,73148498570862451714842824),(472,15053002578592818323462),(473,981890834189664402),(475,1292580927314640918),(484,13208332681419164295238),(487,7416487435122425118868),(494,1896081971361931352),(495,136904567431383),(500,247615514129579596624601300998),(502,1121523865061171353),(503,1035933474257379361),(506,7121231430357875826716),(507,121510666264714),(513,15975398314778928013338),(516,54105149440898290397438034),(517,1630361895557636173),(519,360326455244275729),(524,53199082463660704275710088),(526,1094478076094898315),(549,15034097808),(550,1657391190574424112),(552,569517102317698549896393785358),(557,19109680895795185690677187267669344262),(559,12470404365078758055954),(560,12470512451469814947858),(561,12470512453668838203410),(564,8966144560947828834443),(570,1099003668102447292),(574,1666466560019808338),(579,450656116691009473866453155854),(580,950361788171845811),(585,599232499111769452597506064552),(586,73148498552808464208625686),(589,12618090910408099020822),(590,9187491977384731058360),(592,96722330575308745335046176),(601,136904768413877),(613,203417369329699),(617,123314123386405014953541657),(618,64684468167423723425685638),(621,7084207325725359611937),(622,75264561364439886183399599),(623,2434136767347830231678982132613144),(624,1288061931168702481),(625,1121521666105204940),(630,1121521666105114777),(631,1026940026482163865),(635,1121502421899804825),(639,1288131754116513814),(644,4722803382067117948953),(650,289712427268387664956875931682),(653,1288149352677900310),(657,129207381745837),(658,120410617364555),(663,262473513392650549699564290058),(668,1026944424931451080),(678,136903963140277),(680,75264561364439886183399594),(694,194620672491619),(695,819738705199775883),(696,16242262243),(697,1121530462734917785),(698,1117027414004367540),(699,6936818045462168944774),(700,1859759),(714,9187532516379252588744),(715,5050919218972932694484227169050710),(716,15705383139),(717,183625354764305),(718,576524531696156722),(721,616567590109659675227105648784),(723,8929215044004330766411),(727,1121529912375042229),(729,13208413748962376736809),(730,576514084792041504),(732,297137347494716228791800496162),(736,136355080093896),(737,1053963273782313099),(738,128108541313192),(740,111829881547431942942285874),(749,1504258906229702670),(750,15906463915),(751,616562149537548460883164127393),(752,1090000867967975594),(756,61146942240142593863819813062277922882),(760,130307833036972),(767,1121515067021893802),(769,1540297598853333017),(773,1292596872448065618),(777,123154966773841),(782,500916914189695693259441549689642331471906),(788,1089990971020664967),(795,9039999088486419595350),(796,1675405039931916340),(800,1414180314800414770),(805,837771247731761298),(807,12323397936960361390094),(808,1504258906900848654),(810,4722659249832920793105),(811,1693423836756484184),(813,316949224343182217754622492704),(815,1040449725516931207),(819,1094478076094898330),(820,13577380158381530554385),(825,101711335661628),(829,1657395038596235281),(836,3539072),(843,14351864145614343323654),(844,1053944579265749130),(845,14499438098204019736582),(846,96718788480624495413166097),(847,14315123789751604543522),(848,21269960374861125298608580023606853664),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,3449143),(853,8929237563102046331081),(854,3514655),(855,3547451),(856,3383424),(857,3481873),(858,73450729886136376067539078),(859,14499591230488700059682),(860,104580717454782197068726298),(861,118477903405421912725274630),(863,981890278393356352),(864,3209985700644520198170),(865,599233709660938544266187636774),(866,103372086837060417840930838),(867,3547421),(868,3383583),(872,1121530462063755417),(873,66495642990271412040040480),(874,75264598415575463251869847),(875,960671696029278924051612762146),(876,1013428126947156118),(877,3187015),(878,10884029392041627942946),(879,136905506881720),(880,30225285546889652440727562),(883,1121502422705299632),(884,16242270322),(885,3252597),(888,3350827),(889,8929174493463661822102),(890,11437526296992653131814),(891,963869287847886934),(892,93698687838109396166205462),(893,14647165200672710262850),(894,316949224343209219008065904662),(895,1116998272919207993),(896,4722884447410435317786),(898,3547447),(899,113643749955257344492838937),(900,38690090740598322965643296),(901,1013416031648391321),(902,3416379),(905,96718788480624496352821280),(907,1121502422705234089),(908,1035908187906162790),(912,8681324441756734285428465414176794),(913,3547457),(914,118207567044679),(915,2028448957264014187361744988487686),(916,3318099),(917,14942313105852063088706),(918,1089951383434608754),(919,15052993570294320398402),(920,98967590600732),(921,108206830817305543899406434),(922,1116972981198831736),(923,9187514477789004079272),(924,8929070911221921120426),(925,74055635743010029227655348),(927,128108541313191),(928,105559223697435),(930,68915893003520062491336849),(931,3514703),(932,1288077326546059289),(933,1121520016971981008),(935,1053922586415644778),(937,1558296054712582203),(938,1932092074401251350),(939,7017998479299053705291418459914246),(940,120960037904557),(941,3514711),(942,856727655831609902486510067738),(943,133605830877365),(944,12802616883644618637344),(945,576524531696156754),(948,3514715),(952,136355885244595),(956,12987084341976249245728),(957,130307833077937),(959,576524531696025650),(962,1035949424760234184),(963,35063091988392191935791142),(964,4722888963654446407730),(965,1116992773347090489),(966,12765664862997775466522),(967,199018785882147),(968,542274261241364605049249054859),(969,3416427),(970,3481963),(971,465561775549407417097021457150760245018658),(972,1049465171444301974),(973,67707741969673971256729638),(974,73148646149317537614151818),(976,576511335945879578),(977,986403780672577675),(978,4722776358269995270214),(979,108202882727659721464569926),(980,8412557571358463312011),(981,70730425165314363635752986),(982,3449203),(983,116010826260627),(986,12322906983029065572432),(987,1657454969027035240),(989,38484853342225),(991,576493741612089370),(992,102266997989527),(994,931042135182645055383241498685),(995,9003105606939157643476),(996,1026919683100868776),(997,133605830647955),(998,1094503367412719820),(999,70370891841553),(1000,1396163716999209010),(1001,4722884453457749278807),(1002,117660630597718),(1003,576527276448301081),(1006,1558304301049856026),(1022,13355960682153648021546),(1038,1558304301049856059),(1039,1121523315305357481),(1052,74962330098709956113629384),(1053,157232310468625),(1055,819735405792378934),(1057,837749804301860922),(1059,864771402066083904),(1061,14315123807345938333762),(1063,981883686357368922),(1065,1098999268243882164),(1067,96718788228419618752167965),(1069,136355146375274),(1071,8929061901822569136274),(1073,2842752),(1075,15089733922307694616582),(1076,15503720512),(1081,1035945574924869696),(1082,14942272563556993163270),(1083,96718788228419618550841369),(1086,1288061931168702478),(1100,1099007516997329101),(1110,842270998598467723),(1121,65889888668765151050661916),(1162,1094495120471548102),(1164,1094498968963309715),(1165,183624952004678),(1166,12323542057098924343366),(1167,85220741349398),(1168,616567590294190183953049755848),(1169,196819561537571),(1170,70370690547729),(1171,1116971880478679089),(1172,576519582350270546),(1173,3383655),(1174,123615100178949695544049670),(1175,117657945956491),(1176,1117019166458323040),(1177,9150621011629736509529),(1178,75264635322574957832405161),(1179,1288079525166710806),(1180,708176663915671775896394014742),(1181,10589007594799472443424),(1182,3449209),(1183,8486331036855090684078),(1184,1612355193965133894),(1185,916177787583101432530488442964),(1186,1008908577555570715),(1187,576519582752784426),(1188,74961665925842512922198041),(1189,102816485294234),(1190,1693419988130259000),(1191,1585320401054597185),(1192,1693419988130259032),(1193,1035947773545725979),(1194,16617236416925606785221221818539524102),(1195,316932297315487608762469130262),(1196,576527280542253112),(1197,4722884455657577725994),(1198,576514084523606048),(1199,360326455244308497),(1200,1035907085978312785),(1201,75264561328408890006929522),(1202,3481959),(1203,4722884455657577693222),(1204,297137347494716231541116469282),(1205,14362001441),(1206,66528238952536),(1207,8929291605748087439565),(1208,4908907692751813283123541860581536),(1209,70375724154928),(1210,3547423),(1211,269902968788123804504984715298),(1212,103366643761179),(1213,3506304),(1214,70370489188366),(1215,792347516322584215799657332768),(1216,101167351095319),(1217,8486488680434569994374),(1218,75264635336085756714516649),(1219,1288079525166710798),(1220,111225898316013242266624048),(1221,124523823969265791388745760),(1222,1094477525801844870),(1223,118211527385238),(1224,1288082823433101326),(1225,120960977551443),(1226,16375980203),(1227,995401077208334400),(1228,123709756276890),(1229,136905506832562),(1230,869297544836251801),(1231,963850593868234838),(1232,3514721),(1233,3481935),(1234,2744448),(1235,74961702814820460288737424),(1236,1031448022679232632),(1237,287236849089221411937397956634),(1238,1693488158186725432),(1239,9150638968851158327395),(1240,136354072633434),(1241,1008886590141939808),(1242,3440768),(1243,9187573053174482428104),(1244,125359426871496),(1245,120959232483488),(1246,1026944424796749978),(1247,15369502906),(1248,2810167),(1249,2066283055127843782678),(1250,1876188),(1251,8302021240798932779168),(1252,3449175),(1253,529896674421748201227797143638),(1255,3383639),(1256,73148646153823890047664332),(1257,2547999),(1258,1540294300318351379),(1259,576520133112578090),(1260,106114617548960),(1261,9150548936445525671993),(1262,1040432131183337622),(1263,125359158419656),(1264,9150593984536427307062),(1265,316941969755201819257287737366),(1266,9150593972441799458873),(1267,7896075762191498395706),(1268,1121520015226888345),(1269,31133086873864435642056721),(1270,819754099772031030),(1271,1876156),(1272,869297544769192109),(1273,133606032556210),(1274,16309330098),(1275,106115422896282),(1276,990912328303599755),(1277,136905506963634),(1278,529893348547132762049613111322),(1279,106114683740217),(1280,3416411),(1281,2842967),(1282,136905507012824),(1283,128654404132925),(1284,9187573048774825017497),(1285,8929070911222122463402),(1286,16644833409),(1287,67797767510154071687713836008361689113),(1288,3247018808625516978190),(1289,8929260079443331440723),(1290,576496490458251296),(1291,1035930175722233917),(1292,1089973372055986237),(1293,8929206021953145167936),(1294,1612355193964904486),(1295,990912328974688403),(1296,95667310641286),(1297,8634085096041432768608),(1298,123159932829723),(1299,102815948423322),(1300,8634085150470546735193),(1301,126456320278555),(1302,70370891841550),(1303,869297544702107818),(1304,16711983288),(1305,3481969),(1306,133605831155925),(1307,1585388579567878230),(1308,1053962723422060682),(1309,102816753819802),(1310,7896039728446677811286),(1311,4722848424660730306640),(1312,2028404384168011861222355525255174),(1313,869297544769175725),(1314,3416435),(1315,3800425643782279733262),(1316,13872528070709252653112),(1317,106115422830746),(1318,8264979077780931534899),(1319,8929215044004330766538),(1320,9150593984536695742522),(1321,1026941125658230984),(1322,986406529451647123),(1323,1117027414004408500),(1324,1089987120515678387),(1325,486445940870938656),(1326,73148424815413553627062481),(1327,16376365229),(1328,9150675061427435962580),(1329,11585073225236054728730),(1330,1103514963975757970),(1331,1117025764334076084),(1332,123708548259985),(1333,108208048306936699987705926),(1334,134155184119995),(1335,1026919682631098536),(1336,75264266360668039331635410),(1337,1035946125889290374),(1338,1094495120404332698),(1339,3449191),(1340,227),(1341,828762947153215635),(1342,118211594215559),(1343,8412710711340798935190),(1344,972895731106144403),(1345,1026944424662982860),(1346,564568668109027016408521334934),(1347,1121521666642092236),(1348,125359426314385),(1349,1116998273120706712),(1350,120410617782426),(1351,869297544836096145),(1352,8634112159971199967296),(1353,7896075759992140144726),(1355,1121530463070650568),(1356,1121515067424448672),(1357,3383488),(1358,7121285486749557293206),(1359,106115020226720),(1360,2028404386284037923462673126735878),(1361,74960522106096258303393944),(1362,1094477526070509718),(1363,123709555318944),(1364,9150598488137598763160),(1365,70730573153664647000817836),(1366,136905573728361),(1367,1094477526070542490),(1368,869297544030929050),(1369,106115221528736),(1370,123709823721632),(1371,15839494205),(1372,1117025764334338265),(1373,15772336214),(1374,1121530462131003561),(1375,1585320401054203921),(1376,58829979230225),(1377,1094495120471548054),(1378,133605831188693),(1379,1094498968963555482),(1380,134155519877308),(1381,118211594494102),(1382,8154384215269987958920),(1383,103915862581386),(1384,1288077324331466777),(1385,1094498968359362743),(1386,3394610782212584636438),(1387,1013430876196315281),(1388,576514084792107040),(1389,8633945524040772264110),(1390,119858244313234),(1391,601708682971479263127449272524),(1392,247615514018863101733507317766),(1393,1121520016703504534),(1394,1053963273782313164),(1395,106394659582034851883122774),(1397,103916131229862),(1398,2028466291749516060052333485178886),(1399,3473536),(1400,824256049930616982),(1401,1026944424662892697),(1402,12886147105),(1403,134702725243050),(1404,1288061931168702486),(1405,10201727009),(1406,601707171482019217629267410998),(1407,2629760),(1408,1099011914909311159),(1409,29319661219450040407744537),(1410,1288079524898250777),(1411,194069171617862),(1412,38689205292379185883955232),(1413,1288059731944095769),(1415,10552654602935211065435),(1416,576493741612023834),(1417,202317388120161),(1418,1585333595798052896),(1419,1035925232752582790),(1420,1504258906900848714),(1421,1121520016703463627),(1422,576509136654090262),(1423,3408000),(1424,1540279456911474743),(1425,100616656593031),(1426,130306826453197),(1428,8929066404873044705419),(1429,576509136654090295),(1430,7121271970452110311568),(1431,1089975025887764626),(1433,9187573048775831920855),(1434,15089887047994768236578),(1435,73148646176341888184516812),(1436,576493191252230170),(1437,576491542320398358),(1438,118761685926023),(1439,436899747295928345),(1440,1121530462130856089),(1441,8929061902373466005673),(1442,16617317571324333113519618804934787101),(1443,1035946675981140168),(1444,1121523865061089449),(1445,1121522214183026840),(1446,1121520017039089872),(1447,75264598379541166459986072),(1448,1288077325875019790),(1449,7121253957702868205601),(1450,1094498969097773234),(1451,1288077325875019802),(1452,130307229155533),(1453,576527279736946744),(1454,972895731106586825),(1455,1053944577050501178),(1456,8006855317920656318642),(1457,136905507045596),(1458,8929066404872709161106),(1459,15503900758),(1460,9187514500331140169928),(1461,1121502422705299616),(1462,128656887865482),(1463,103366643605651),(1464,869297543158374545),(1465,123709354041488),(1466,136349106577424),(1467,1414166021082071069),(1469,851282596369686674),(1470,106115489857593),(1471,157232310435857),(1472,1094477525197996179),(1473,73450656103665879947215002),(1474,10551947485560401297437),(1475,8966135553199758000274),(1476,40684077924369),(1478,235),(1480,134156123865297),(1481,134156123865292),(1482,9187573047126564462797),(1483,576496490189815840),(1484,13355924648406880313355),(1485,2312442300053332916468614301057042),(1486,12507189738243388162054),(1487,9664208929),(1488,1121523315305160857),(1489,129757137608891),(1490,70370891874326),(1491,125906296438807),(1492,981904030141407378),(1493,360328654267564049),(1494,576496490458316832),(1496,4722911482202137485337),(1497,1292583676697788442),(1498,1558296054712647739),(1500,70370891874321),(1501,1765440743427858438),(1504,130307833110700),(1505,576510782230208526),(1507,38690090776631518031183904),(1508,100957481266341228285886534),(1510,103366642786331),(1511,12618090910408166268950),(1512,1288077323928805393),(1513,120960977551507),(1514,1117025764334338260),(1516,1067478468093370536),(1517,13577380165529899761712),(1519,100957333674372041076719688),(1520,1094478076094881962),(1521,75264561522086766345658570),(1522,136903694680245),(1523,1026944424931369105),(1524,1062970470889316507),(1526,869287647553724561),(1528,157234525061137),(1529,8929206035155875692742),(1530,1396214294534086678),(1531,1121521666642018464),(1532,931043344366741608341088960596),(1533,133605831139541),(1534,972895730301067417),(1535,1053965470992777249),(1536,183624683593798),(1537,1012735900393173226457181380626),(1538,1094478076094660755),(1539,73148129640483477639479442),(1540,828762946549137542),(1541,2066283061724913541134),(1542,28723388481),(1543,1540287703315832914),(1544,1121529913046163637),(1545,247616118703174372530829410332),(1546,103366643761299),(1547,1089990971021205705),(1548,8929264583050610270409),(1549,1008926176184057889),(1550,118761684885527),(1551,1666447868389384242),(1552,1026944424863801489),(1553,67707852753721205614714937),(1554,1026941125658214554),(1555,119852807757857),(1556,1896072624640639014),(1557,1103514961828012178),(1558,8966144560948835467414),(1560,98416425255046),(1561,8966135548799832473746),(1563,1094498968963571890),(1564,1094498968963571893),(1565,73450582456316567458594962),(1566,4722659249284238802973),(1569,113648177637705797478383704),(1571,111829918476942290041921591),(1572,15369437304),(1574,11437499272096421175334),(1575,29922832695026112912244742),(1577,75264635255000071962632344),(1578,136905506963666),(1581,53332488683552),(1582,13651113095330943262770),(1583,1121529913046163639),(1584,183624952004622),(1585,19949416044135956002979846),(1586,8929021365024385925136),(1587,1089970077414260850),(1588,106115422330973),(1589,8412584591307564245127),(1590,68915892971992665942253714),(1591,837768498281513018),(1592,6936818041062713081990),(1593,133055739748507),(1594,9150643512587792605357),(1595,864790096045736000),(1596,121510598287392),(1597,824256600088977543),(1598,8080646800015084404883),(1600,8929066404873380405418),(1601,995415378779332754),(1602,9002857887516289499307),(1603,134156123603116),(1604,134156123603115),(1605,130307833036971),(1606,128657156178091),(1607,9150571464888822374555),(1608,1089998668676251814),(1609,833262149740863630),(1610,134156727500975),(1611,1288082823433101329),(1613,75264598406562216347639958),(1614,968389380350853254),(1615,1504261105521393734),(1616,8966153565944704819334),(1617,846779546028163215),(1619,968374537145409671),(1620,9187505475537685807239),(1622,136905507045564),(1623,8486321992267675230262),(1625,869297544567840928),(1626,102816485359786),(1627,1121502421899878560),(1629,7969961829223346929810),(1630,6494042137350181625991),(1631,788223404620783751),(1632,1026944424327389329),(1633,1062974870412394684),(1634,1121530463070388391),(1636,106115422945456),(1637,111612913737874),(1638,136905036882101),(1639,1121502422638133417),(1640,1558304301117038618),(1643,9187528014429429596364),(1644,1121502422369714342),(1645,1121514516997619865),(1646,9150404799260976144438),(1649,1117015863091470423),(1650,1117015867252736089),(1651,869295344739156113),(1652,869295345141883040),(1653,599232500181689616621871988886),(1654,14295900304),(1656,1049465171511795922),(1657,7121285486199667286183),(1658,106115221545133),(1659,8929061902373466046630),(1660,792729752825061391),(1662,86446682568592477425287200),(1663,1121520015226929305),(1664,8560298174177856389209),(1666,8412728725739174199456),(1667,106114214731921),(1668,193520556802080),(1669,990912328639283375),(1670,73146875099735434166681735),(1671,12483518599),(1672,100067303014454),(1673,12214648886),(1674,120406858768467),(1675,15772074038),(1676,13208386729564038815782),(1677,106115154485424),(1678,8412683683695116361863),(1679,75264635309063060177035447),(1680,1035946121862627411),(1682,136903225057464),(1683,9187577528183787217063),(1684,1116992767508553756),(1686,1117025763930816617),(1688,1116991675178483832),(1689,1630361895557619754),(1690,119857170538634),(1692,544971292731113504),(1693,1062973221815984315),(1694,614076294640189578897028169750),(1695,13651113095330339184727),(1696,129757473366204),(1697,465521978879489530049099808910),(1698,124806650757288),(1699,8412557571359201657000),(1700,1026919682631073959),(1701,8412526040113757872262),(1702,4624867291011779376985480034050182),(1703,869297544769167533),(1704,133050571571281),(1705,86445317270822096967524369),(1707,8412584595156056244392),(1708,13872528070710125191224),(1709,1099011914909573335),(1710,1094495120471548039),(1711,123615100178949695544115210),(1712,12987084341976315985937),(1713,1058466323049701515),(1714,1094478076094898346),(1715,1094477526137757831),(1716,68915671629080378624761991),(1717,960678044181140015910979174434),(1718,1094498966681591986),(1720,8154424767462272884882),(1721,118211593953369),(1722,9150675060325239652524),(1723,222849156487367541195838472207),(1724,74962440810702891814166700),(1725,134153036488876),(1727,9150675060325239652529),(1728,247604330274300416515931127814),(1730,7121285486749288890539),(1731,1013416031379914905),(1732,1013416030842986649),(1734,11437499272096421175318),(1736,102816485359770),(1737,70373710807054),(1738,1094495120404078731),(1739,810742502202212376),(1740,1053941280395296874),(1741,576510784042172430),(1742,576510784042172433),(1743,846779546028318867),(1744,136903694655641),(1745,14630215707),(1747,3039519),(1748,136905507012792),(1749,8486484121854260568154),(1750,1008926170479853643),(1752,106115422896298),(1753,134156257861819),(1754,117657945169943),(1755,544988887400448032),(1756,1008905284121591904),(1757,9150422813660022513722),(1760,963872585039691799),(1761,117659959230487),(1762,123154966257689),(1763,810742502202146832),(1764,1035926881885814886),(1765,106115154485408),(1766,1094502817254269129),(1767,1094495120404390089),(1768,1396163716999208998),(1769,1288061932712206361),(1770,133605830910133),(1771,6124994650490130194503),(1772,11806492703664571342873),(1773,968367938397724810),(1774,1008889885857603607),(1775,950362888019001491),(1776,16711983320),(1777,100953940049925980071526414),(1778,869295345544577168),(1779,869298093920878737),(1782,124806113878154),(1786,75264635291046463315312792),(1788,6863017558368784269427),(1789,1324114368224616471),(1791,252569993078367505851036745734),(1792,1914089222441812010),(1793,9187573047676253159636),(1794,1121530462734844057),(1795,117659489091670),(1796,117660227125275),(1799,8412697181297912905883),(1800,123151745245211),(1801,1396207703839662130),(1803,1666466566462398514),(1804,792729753094307879),(1805,767576023550124882096065527823),(1806,15369650290),(1809,9150404794861318774800),(1810,1121529912375124149),(1811,8412728726289198088337),(1813,14351864159359312551951),(1814,64684652639370260715405398),(1815,7895994656711577985110),(1816,16617317549041412627748213487919570978),(1817,1292591923102179357),(1818,4722659249832920825873),(1819,66526963793952),(1820,38687876996188294187540502),(1821,12765583798204147130397),(1822,123314123386407213708361757),(1823,14765433011),(1826,136905506914492),(1827,136904768684089),(1828,38689205310399632579715104),(1829,576510784042172438),(1830,8929264569304701395113),(1832,981902378725490711),(1833,4722803382066446860314),(1834,14631002247),(1836,837769592356388891),(1837,136903694917816),(1838,616564567462943139589759860905),(1839,4722884429816101527578),(1841,1612345298024849446),(1842,1094478076094881946),(1843,74960116241692341310070841),(1844,436884901942657053),(1845,9003105606937009922230),(1848,1558304301452582941),(1849,1026919682966642856),(1850,12766200843580906102842),(1851,102261091418145),(1853,931005871577534198519868244024),(1854,931005871429762087546587136056),(1856,15033565217),(1857,1116998823144915064),(1859,134156123644085),(1861,1094500618700857558),(1863,1288082823701569558),(1865,102264245280784),(1866,869297544030847121),(1867,105563317608481),(1868,10201341985),(1869,8486186877131357364311),(1870,136903694672053),(1873,6789212565475876470904),(1875,616567590146598210915469172888),(1876,2596448045215107215001184356548640),(1877,53199193189172686738423830),(1878,8486470663287348846742),(1879,70375254458400),(1882,1585337444088872992),(1886,1121529913314574503),(1887,576527279669837880),(1888,1103514962096447634),(1889,1067450430144184464),(1890,981886977240703003),(1891,119859250151451),(1892,74962330053669009554309264),(1894,10551929455767185498137),(1895,73148720008353628869181578),(1896,38689869393186286123573277),(1899,9150454359204419666040),(1900,1288061930967343126),(1901,8412728721890614706329),(1903,123709756670112),(1904,12953460905),(1905,231),(1906,842273747645841542),(1909,8486466127797655748697),(1915,5608458787126748905496),(1919,123151745032217),(1921,6494042137350181625995),(1922,10552591510752744177686),(1923,1094495670428688586),(1925,8929093428670369226921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245e33885ab0179 0x23543cd8a890fce 0x1dcc573879f05ca 0x221417588091536) (w 0x1e6e06689db115e 0x21240b080830131 0xd14094896b1182 0x1ab416482cd04d2)) (q (w 0x1a7c4da897b0d52 0xd2c113835704a6 0x234c38d837706f6 0x1e6c413896b1092) (w 0xdc44280cd115e 0x35d23cdc0cd0d62 0xd8c4ec8cb319fe 0x18324e6c611031e))) (q (q (w 0x1f9c2218d6118d2 0x2674664824b04c2 0x27344688db10416 0xb2416682691b86) (w 0x21b4442896b006e 0x28cc4da86a90f36 0x27364bd89a115de 0x110c55f898911b9)) (q (w 0x98437b87e70c8e 0x3324643824b04ba 0xb946a7896b06c6 0x2c2c5e682ce8887) (w 0x1c2c4048dc3104e 0x221412e89e70dee 0x262601b8d4f0656 0x2024178859711b9)))) (q (q (q (w 0x23444c4838b031e 0x26844e682e50886 0x25ec3548a330d5a 0x21b444289b515de) (w 0xbc6308879b006e 0x165c2ef89cb070d 0x1a2c46888dd06c6 0x110e01b886d0d22)) (q (w 0xbc63cd861105e2 0xe244ec8cb31479 0x18dc0724597870e 0x274c41d45df84b2) (w 0x82c6d882690592 0x177c1c282e5133a 0x23544b58b830252 0x97418c83848bbf))) (q (q (w 0x24c2cb81950bbe 0x339452440938a92 0x2e0c3de831b11ba 0x270c1668129029e) (w 0xe140c582e51b86 0x22144b582611bce 0x236c5b388d711aa 0x1e6c178803710da)) (q (w 0x1f9a2efc6910a92 0x236c44285df0126 0x1e6c178803710da 0x24e3cd803706c6) (w 0x177e3cd8363006d 0x2374317868b0df9 0x20245b388d70382 0x24c468818f1b86))))) (q (q (q (q (w 0x168c01b88850f36 0x21b401b88db0322 0x24c468879b05e2 0x7cc6b68e728127) (w 0x38b41c383890686 0x2d9c15885df0126 0x21b446a82f111b6 0x21b42fa879b006e)) (q (w 0xbc622189248127 0x267418e8c8f0a39 0xe1417289fd146e 0x209c178828718d6) (w 0x2e241f083e7119e 0x31c4cf80890fce 0xdc43688d504d2 0x1dcc0318abb11b2))) (q (q (w 0x4a403d81610d92 0x91c1a142f192d6 0xbc601b886d05e2 0x19646e1810b0f85) (w 0x9741c282e51526 0x190c34585ad14de 0x27ec64388dd0c5e 0xac446b88d512d6)) (q (w 0xd0c1058abb16ce 0x922085c86d006e 0xd04063828718da 0xdc43688d50216) (w 0xbc40948093037e 0xbc604087e68217 0x370c0b085970316 0x110c4bd8ba50d5a)))) (q (q (q (w 0xdc436896b0216 0x370c59d410b8252 0xb94549868b0887 0x97438b838511ba) (w 0x9a446a88851706 0x42c1a3820b068a 0x29ba2cbc03710da 0x321c1598d750e2e)) (q (w 0xd141a385970416 0xdc43688d50216 0x42e01b83631576 0x9ca2cbc8d51511) (w 0x2e8446d88d70ad6 0xd9457386f70dbe 0x2cd440487b906ce 0xbac17682e70586))) (q (q (w 0xddc1bc82e513b6 0x212446980370696 0x22bc049888512d6 0x26d43d687730e36) (w 0x31722d1c10b019a 0x2e8464388d70c5e 0x236a2efc5c70362 0x18042aa46379c5e)) (q (w 0x1a0c1618527172e 0x174437b85e30bbe 0x25ac39c82010416 0x22bc049886d110a) (w 0x26d43d68aef0f2a 0x42c0668ae7006e 0x191c643409391b6 0x18dc04942c3836e)))))) (q (q (q (q (q (w 0x24e2e382c310da 0x41c23b85171705 0xac43118159063e 0x2d9c36f8e450c76) (w 0x21b446a8ae70126 0xdc2e3810b019a 0x38f421f8db68127 0xd5c0d486a70e56)) (q (w 0x94c12784d109ae 0x276c69c8bc706ee 0x230442488d311ba 0x22bc066888512d6) (w 0x283c59f41078216 0x110426c8556863f 0xd5c353831f1c7a 0x6241bb8253049e))) (q (q (w 0x41c049880905d6 0x25ac460884911a6 0x42c45780cd110a 0x24e2d187730e36) (w 0x41e1ad829d0885 0x245a049c093104d 0x276c175880915ce 0x25ac12a837b05ca)) (q (w 0x1dcc38d88af110a 0x62608580cd0f3e 0x221417585971011 0x2c2a14ec10b115e) (w 0xdc4428dc30df2 0x165c08385971012 0x2e5c1bb8253049e 0x23440c487e7053a)))) (q (q (q (w 0x1ab438285a30126 0x2124469897b0d12 0xdc195888512d6 0x1c6c08588af019a) (w 0x18bc2f187c4806f 0x33435880368127 0xde4368e070216 0x41e1b28af70cfd)) (q (w 0x275a028c0510285 0x3ac095410b87ce 0x35c20c4c16102c6 0xa761a2862d0f96) (w 0x123c28b80c908ed 0x10fe50d86b8863f 0x2244221c4570fb9 0x194c6234477910e))) (q (q (w 0x1c140778b211b1a 0x1d943d689c90ed6 0x59c50a455788ae 0x1f8427088208b2f) (w 0x22c22d1c1670322 0x1c9a2efc0cd12fe 0x1d4c058847f00ae 0x643b48e530282)) (q (w 0x2e944bd86ad02c2 0x16d456c83c7025e 0x194e4a088b88c6f 0x15400c82031481) (w 0x1ab45d28161066e 0x1be658f870d12f6 0x1bf626184c70e5d 0x22543458a49111d))))) (q (q (q (q (w 0x10dc219872e8ecb 0x11bc23682948f37 0xe1c0f98e728f87 0xeac58e47c58712) (w 0x89c1538a40910b 0x2a408681e5002a 0x560b1810f06f6 0xddc12682511ad5)) (q (w 0x2acc06640a986f2 0x147c3b88344821b 0x43e29e836314da 0x79628e8ccb0a3d) (w 0x9365a684e901e1 0x215a128c5f701b9 0x18c12442a782da 0x215e07b82d71862))) (q (q (w 0xd2200ac01506ed 0x23061088c9300c6 0x221453b84c114d5 0x245e1d5856b136a) (w 0x22c24bfc0cd163d 0xbb444b4989984e 0x26242ef49c39156 0x5b441b45df913a)) (q (w 0x3a5c45949cb917e 0x274e33c851e939b 0x23224ebc2751671 0x23261c783930b9e) (w 0x12b4257847f08c5 0x279e1a681a893b7 0xba41a7807102c1 0x28544ba80eb05ce)))) (q (q (q (w 0x3343448a2d172e 0xd3434f407186de 0x27f60ad8099066a 0x2e9459d804f0dad) (w 0x1a243578aa113fa 0x21436bc36f019a 0x1c41a782e90106 0x1ac438d837906f6)) (q (w 0xdda038c36f019a 0x77c0f182c9065a 0x1e24fec36f019a 0x283e05180a500ba) (w 0x12f2104c6ef0411 0xe5c68e46ef8202 0x28de6dd8eb49437 0x20e627a84fb1071))) (q (q (w 0xede07783b716a1 0x195251ecc291369 0x40a32ac69302ee 0x2ac2520c4e91c0a) (w 0x8b43a2808b00c6 0x9fc3e48a431a9e 0x22e1698a310052 0x22c000825d1991)) (q (w 0x15ac2ce408b85a6 0x2344523880c8b3b 0x1d141c54a4391e2 0x20340b989cc8e8b) (w 0x61c3a289cd9d2e 0x288c478418782ce 0x23c428488128e8b 0x12aa511c8e511ae))))))) (q (q (q (q (q (q (w 0x26d44e48ad91a2a 0x31b408e8248948f 0x9fc144828b0bea 0xac16b8a310002) (w 0x47677280ff05a6 0x28c40c3891f0f39 0x3dc06b82890516 0x42fa80cd01fe)) (q (w 0x4761698ee5023a 0x23d4468891711e5 0x92419d8682922f 0x181c30785e30496) (w 0x3abc2938d010b56 0x268448b84391a12 0x288c577897b1466 0x61c00085f50bee))) (q (q (w 0xb5c06b80cd1462 0x3fc07b82d30056 0x476145811d1dca 0x245e6368d850491) (w 0x29265188a238002 0xb5c772802b023a 0x476144827f05a6 0x9fc169802b1491)) (q (w 0x292616b8ee50512 0x165224dc3ab0935 0x16ec00489b90eb2 0x1d62535cc910b7a) (w 0x9044bc47598a8a 0x19840b381ff174a 0x1a0c20b8b5917ee 0x19863ac8545190e)))) (q (q (q (w 0x28544bcc7411161 0x28e457a824b174a 0xd2c19d833d0492 0x11e43ac87c90cc2) (w 0xd1a23cc0cd073a 0x1274004820b0296 0xe8c59b8d250b7e 0x11e4543867102b2)) (q (w 0xa241458a6b0bf2 0xac16b80d704fe 0xc401280ff01ee 0x2924169811d1462) (w 0x40a08ecb8d1dca 0x239a23cc4e309da 0x20ca276c8e918ba 0x13b4098883518ba))) (q (q (w 0x20c409888e48cc3 0x25fc5d28a450cc2 0x115c2764661819a 0x12c455e44ed8c32) (w 0x1e8c3d489df0cf2 0x142bb80670a42 0x27e23d1c11d028e 0x19c433584790cf2)) (q (w 0x1e4411987c903ee 0xa240a385770f46 0x28c408e800504fe 0x3abc0eb479185a6) (w 0x97c33884c1019a 0x245c11987c903ee 0xa2413f82d31462 0xb5c08e82110492))))) (q (q (q (q (w 0x39431786608f47 0x17dc12487a31493 0x9fc1448269122e 0xb4c51882d701ae) (w 0xa2c3c8811d0422 0x22c0668a2c922f 0x61c06b891700f6 0x40c2fa82d31462)) (q (w 0x61e144811d000a 0x33c248bc49108f5 0x19b433889170bee 0xa2c3c8818709d2) (w 0x474002810305a6 0x288a0c3c0010512 0xb5c13f82890116 0x2922045c2d31462))) (q (q (w 0x15dc0a388570bee 0x1406b828b04d2 0x4742fa8211030e 0x7bc3c8c08b0002) (w 0x2a343d14a238116 0x107a3d1c33d0bea 0x19dc3d1806700ba 0x112c23c8a650cf2)) (q (w 0x7dc12f86710cd6 0x3ec00282890516 0x28c419e87a9030e 0x288c0f7811d05a6) (w 0x7bc755808b0002 0x84406682d701ae 0x1760458001023a 0x17d461281670cc1)))) (q (q (q (w 0x1ea42b185f70b7e 0x35c134833d0cf2 0x22c0008a31023a 0x3ec7028a650c5e) (w 0x13f4338828b0512 0x19e169818700ba 0x1e440fb8167024d 0x15dc54488570136)) (q (w 0x381427e867100ce 0x61c000821100ba 0xb4c518811d000a 0x19e10a809c80bb) (w 0x396a045c20d0479 0x2904336409d89e6 0x61e21c8612824f 0x12e00280750095))) (q (q (w 0x33da106c68d0cb5 0x389a0bcc1eb02f2 0x96c00042159bc2 0x107e21e842a847b) (w 0x112e0f68a3b14dd 0xa0c31f81fd0b5d 0x13f433841fd860a 0x9841c542838622)) (q (w 0x38ac5d244798322 0xd8c5b545af945a 0x196e54386708c7f 0xb746a781c91a8d) (w 0x18ec072466185c2 0x34c6e58ea28cd7 0x2cb23c8c19119ce 0x23d1c38b03d6)))))) (q (q (q (q (q (w 0x1a2c69848578392 0x339c6e580d31447 0x2069ca0d0322 0x98c3734a3b84c2) (w 0x215c170426386d6 0x1c5c0004a41860e 0x9cc1a986409493 0x2320ca450e1a)) (q (w 0x29ae1858a6599ea 0x33da549c6471d0d 0x1efa54ac0091a96 0x24fa4c0cba51302) (w 0x9fc1818adb0be6 0x7446a6493f9a36 0x198402e82db0392 0x19861858a311a9e))) (q (q (w 0xb822d0c5a10e7d 0xc2c66c873f80ba 0x4541178b6e9537 0x112c6a289f29543) (w 0x7b41458aaf045e 0x37b4569444b856a 0x2c08a80c51542 0xb8c2258666822b)) (q (w 0x1ad2225c28b05ba 0x112c3e585790b4a 0xa2c003811505c6 0x16961088000822b) (w 0x24ec3a446b58346 0x22f42e488b08e93 0x24ee45d88b9115e 0x22ec45c859d1179)))) (q (q (q (w 0x6dc640459d819a 0x2a860a3872c93e7 0x2ace64589f30be1 0xd2255dc24109b9) (w 0x27e40368b930ee2 0x51c29e851f0a42 0x2a860a28aa080db 0x2afe1cc864508e9)) (q (w 0x14256dc4c90aa5 0x25405680ed02a2 0x14641d808116fe 0x30920a8c73f05b5) (w 0xb6239fc39908ca 0x2b9e07b81cd061a 0x734574c30f02a1 0x125c52e8970839b))) (q (q (w 0x2f6224bc5631dbe 0x5ac3f249718b0e 0x332586cb9f104a 0xe743e640d381a6) (w 0x2c860b48ecc8f9b 0x2afa4c1c0071305 0x1a4475a4abf8742 0x2cb62c18e8a964f)) (q (w 0x2262346c68d01b9 0x106c4b7439f873e 0x25be5a98af49133 0x1a720a6c00b0299) (w 0x6c4025469d8d1e 0x1cfe1d0873e8097 0x2482598c9ef1985 0xe643c249218732))))) (q (q (q (q (w 0x5c60b883608f0b 0x47a1b0c19b0a5d 0x13f441c411f87b2 0x14260ba85088a5f) (w 0x116a41cc39112a9 0x2d5414e43918722 0x116e34a8bc6853b 0x1b4a34ac0cd1a79)) (q (w 0x3341bc468f8d1e 0x193434646d386de 0x25561cd8a1a8d1b 0x1b0a50dc68b1d7d) (w 0xe8449046c3819a 0x1cde18287369243 0x3aba59fc85b1cf5 0x156452e4b538d22))) (q (q (w 0xeac04083b694bb 0x2d5633c8626876f 0x39525b3c5bd0561 0x51c4564b6b8a7a) (w 0x14c00d827c915b 0x37443e8835704fb 0x1c141bb8b5116ae 0x27c25bcc72312ea)) (q (w 0x283403f49f1864e 0x2b925c5c53d1707 0x31d43ac8db10ee2 0x2e0c03f8a2312e2) (w 0x2e3e5c58ba314da 0x190c2ee80f5180d 0x9fc6798649145e 0x28be5d18a6d1bca)))) (q (q (q (w 0xc1c0d58d671d91 0x51c0a28a2f171e 0x2e2c5c18363021e 0x28bc7858000945f) (w 0x2e4a5c7cb830322 0x1dc433e84110bb2 0xbc68782db0a42 0x2e3c2368a410206)) (q (w 0x28bc0c78b8b03ca 0x40e1838b830322 0x176608183070f5d 0x304063885705b1) (w 0xc1c08185d90a3e 0x30453d41039716 0x17663d78b8b0a3e 0x1a0c2f685ef07f1))) (q (q (w 0x1764181837f001e 0x2e2c4e2800b17a6 0x4bc45545d98206 0x2372520c68b106e) (w 0x17dc11d83ab0d16 0x2b242ba846d0002 0x2dcc03f830306fe 0x2262181cb830322)) (q (w 0x1dc43af8b5916c2 0x2b241588a230be2 0x474185f719ea 0x29ee5c1807f0d16) (w 0x1a2c53d8e830d05 0x257c0f281030606 0x29040b3832116ea 0x6445178b8b00fe)))))))) (q (q (q (q (q (q (q (w 0x15d2181c5d91706 0x2b2423685f51bca 0x2e0c5b98e8311ba 0x17cc11d83ab0d16) (w 0x29045ba895f0606 0x40c19085d903ca 0x28bc0b38b8b00fe 0xb6a081cb830322)) (q (w 0x33a433e87a30ee2 0x288c20b89c7060e 0x2ad4069844919da 0x3b7c4dd85631b96) (w 0x40c5c58b8300fe 0x240c008867c81a7 0x216a081c5890b0e 0x6443fb8ac1171a))) (q (q (w 0x1a2c4758b83106e 0x371a069c07f01a6 0x27bc6ab43038102 0x1a2c41b430786c6) (w 0x1e8e6d18ec48bb3 0x24ddc68b1155 0x24e3c0d319d2 0x271c5118a2f93b2)) (q (w 0x1fe069807f1b96 0x333c67b40d394d6 0x1b7c6e381f703e2 0x28442608e9d0ce2) (w 0x59c185843d0fb2 0x271e0c8807f13d2 0x35a40f584d504cd 0x5446648363153a)))) (q (q (q (w 0x1fc185864d1892 0x365c0b88dc689ab 0x29062c5807f0e6e 0x6cc03f830b02f1) (w 0x1b7c26084ac82f3 0xc2c1708cf701ae 0x6cc535c85700fe 0x1d0c4e484d51482)) (q (w 0x27a40c889c70bb6 0x271e1d5849f00fe 0x33240f5824304cd 0x99e03f830b02a2) (w 0x29aa520c7371b71 0x176c3a189c904ce 0x29040d983ab0c26 0x1d0e03f86910b16))) (q (q (w 0x290c2608e5d1a01 0x1d0c132818b1992 0x59c4e38a410366 0x127c348807f0616) (w 0x5e454a47438b16 0x18fc1c58dcb01c6 0xc2c3268c490e86 0x34c3a1c58b00fe)) (q (w 0x290e42b8d48938f 0xf842908de311c9 0xe7c3f8843d0852 0x52468f855b0b7a) (w 0x24bc31d86df1b52 0xb8467b8ea3051a 0x1b3c4d18a4319b2 0x31240b1819509aa))))) (q (q (q (q (w 0x127c03f830b0c9a 0x36a4726492f82ce 0x16f603f830b0b7a 0x16f440980e1125d) (w 0xb6a26ac49f09aa 0x19346248ea31a92 0x16f2497c07f0616 0x13544f488f104ce)) (q (w 0x99e497869100fe 0x9944788cc90b79 0xc2c49782670322 0x1a1a133c69100fe) (w 0x37d428085f31782 0x1fc18581910316 0x13542fb8de489ab 0x2f941b487370b76))) (q (q (w 0x99c0d986470966 0x99e24f807f0616 0x24bc26ac5bd02f1 0x29ee1c58a6b9b96) (w 0x1fc18582670c7e 0x1fc1858a65138e 0x1fc3308000938f 0x16861e885a08cc3)) (q (w 0xcd41348a4305b5 0x1b9c68d834b06d6 0x1fc185864d1892 0x2902521c691113e) (w 0x6520bcc07f02f2 0x191c368887104c2 0xc2c0bc85bd125e 0x1c3452180d300fe)))) (q (q (q (w 0x234443e812f0d96 0x19840b38691113e 0x167c2494179938e 0x7dc67b892f19ea) (w 0x13a43388e9d0dbe 0xec20cac07f0616 0xa6439b86a70b16 0x1cc06984d50dee)) (q (w 0x25400b83c50072 0x1eec36786b3012e 0x1f9c704887d087a 0x226c46988491012) (w 0x19840b3824b032a 0x64403f89e9138e 0x9242fc401782f2 0xac1cf821b0073))) (q (q (w 0x18ec0938d1f000a 0x33641708cf70186 0x16f4185864d1892 0x1b9c1b58d1b125e) (w 0x1ce42b802b80fe 0x346c04ac36b125e 0x1fc33080170dce 0x434535401782f2)) (q (w 0x43631f80978716 0x5e03f830b002e 0x49e03f830b012d 0xb82039c4d500e5) (w 0x3c2c0e485790daa 0x312403988d110e2 0x5e603f830b0c9a 0x17cc23a8a3b03ad)))))) (q (q (q (q (q (w 0x346c323864d1892 0x12cc1ed873706d2 0x34c0bc892f17ca 0xbc21cfc07f0616) (w 0x346c1cf8191032a 0x49c0698179125e 0x17dc39b41278d22 0x1cc181800102f3)) (q (w 0x3c2a039c07f0322 0x17dc49782b11d4e 0x17d40c582611a36 0xc2c04088710fd6) (w 0xbc6069807300fe 0xe7e03f830b14f5 0x49c24f82f1012d 0x25e348807f0616))) (q (q (w 0x351c183823f127d 0x33241b180d303d6 0x312400b809702a2 0x5e03f830b0c9a) (w 0x44c1ed86d50a01 0x1b7c6d48a3505c2 0x16f478581c90562 0x312467a85f5125e)) (q (w 0x25e03f830b0c9a 0x37d2069c6d51d4d 0x175c5b189b70022 0x36a41ed85f901a6) (w 0xb8467b863b0dbe 0x1fc185864d1892 0x96400040d38b7a 0x1fc185810c824f)))) (q (q (q (w 0x191c6938de4821b 0x209a11fc07f0616 0x20c45a4874309d2 0x1fc49781cf03e2) (w 0x5c11f87db0102 0xc2c532810d0322 0x5c348882b00fe 0xe147618cac821b)) (q (w 0xdac67a826319ee 0x2a6c18581b70362 0x44c06941cf80fe 0xb8467b892f0dbe) (w 0x2a6c0e7839f0616 0x2d4c41540d380fe 0xc2c0698be50982 0x73c1cf8167002e))) (q (q (w 0x34e03f810d1536 0x44e03f81b302f1 0x73c1cf80d3012e 0x34e03f810d1536) (w 0x103c41383ab04cd 0x10f40b3802b032a 0x1e443ed839f00e6 0x336400b864d039e)) (q (w 0x43417080d71536 0xae069807f0616 0x1b9c68d8cc90129 0x124a039c07f0616) (w 0x135439b892f19ea 0x25603f830b01c6 0x292c58b8b6b0d05 0x24bc7398cf5046a))))) (q (q (q (q (w 0xd8c66281eb0c8e 0x3124039809502a2 0x1ce03f830b0c9a 0x1a0c2ad859f0ce1) (w 0x7ac0e981911d86 0xc2c0a8863f06c6 0x24ba04ac07300fe 0x4069ccf50226)) (q (w 0x1fc185809509aa 0xdac2de892e812b 0x2543738d1b1992 0x1ce03f830b00e6) (w 0x346c66480970001 0x1cc03f830b0716 0x1fc18580d2812b 0x25e000809509aa))) (q (q (w 0x1f7c43c811b10dd 0x98c015814710e2 0x8d45d185f30a4e 0x24fc7398a4b125e) (w 0x193462480730486 0x254185815103d6 0x754510809700fe 0x90c49f8e73182a)) (q (w 0x5440f5864d1892 0xd8c04a807f0616 0x14641fb4073812e 0x1cc2fc85e100ce) (w 0x292c6b282351746 0x90c49f8e73125e 0x25c0a8836303d6 0xc2c3268c49012a)))) (q (q (q (w 0x1d1451e407380fe 0x284a03fc8f111ea 0x2563bf8a4509da 0x25e74c8eff1019) (w 0x34e40580df110d 0x222440687d711ed 0x200c17c88aa821b 0x11c4147862c8227)) (q (w 0x5e60f58af08237 0x656003800b0119 0x2e920e7c1311041 0x756444880d01be) (w 0x39145b182390f91 0x24c416a41eb93f6 0x22fa0f8ca0d11ee 0x270c43f412d825a))) (q (q (w 0x90e2968636847f 0xf9c3f586131755 0x2d8a131c8df11e6 0x184a11cce450472) (w 0x225a133c42918c2 0x33445887e51b3a 0x37145bf87ea85ab 0xc2e649812285e3)) (q (w 0xe7e16789c1095d 0x2ea1d8c0ef111d 0x1cc01b4045808a 0x14c00a40bb8faa) (w 0x3040d3862c802b 0xfcc25c851f1862 0x69e783846d167a 0x12ac25483ab0761))))))) (q (q (q (q (q (q (w 0xf6e1b18af4878b 0x38121f9c4cf1109 0x18ac48143f78622 0x1efc72f844f04d2) (w 0x1a2c1a588a30f42 0x26a46f3830713da 0x5b440888b700e6 0x20bc47181690262)) (q (w 0x160c0da85890372 0x11d629e85270376 0x28c052808700f1 0x2a246cb8cc103f2) (w 0x98423c89d906d2 0x28e2a285431bce 0x5a40518a8915e9 0xfcc41b40a388ea))) (q (q (w 0xda43988cb70bb2 0x379c13089d901c2 0x25ac5448af50ff2 0x28c4188cc11a0a) (w 0x28e23a85450a86 0x1cc2052c3690e15 0xbf40528dc702d6 0x28c57d8b0d13b2)) (q (w 0x2bcc02289b88147 0x150c0d981b50632 0x28c00040458a8a 0xfce5ac85f08147) (w 0x20843f08ac11121 0x2244389891088eb 0x2f6c45f44939176 0x1a0a255c0cd1172)))) (q (q (q (w 0x133e11984b3846a 0x15142a181b919ad 0x49c06644d5899e 0x14345008b1f09db) (w 0x115c267852707ce 0x4d41a388a68a03 0x13b438045198252 0x8b428088330a32)) (q (w 0x140626785270466 0x33fc45889891879 0x162e4148b211016 0x19fc39c866302a1) (w 0x164c0df858b113a 0x1a24577897512ca 0x8b40db824b09da 0x8cc11a8cad0b56))) (q (q (w 0x239c26a88e50ad6 0x1406267853d0a02 0xac09a89f31151 0x1d9c5778511019a) (w 0x1ed411e8d508057 0x8b41f3802b1346 0x20d429e88e90a4e 0x32b4485890f099e)) (q (w 0x13542808233046a 0x8f65f988da8057 0x54413481bf0f0d 0x15ac31786630686) (w 0x235c46c80370cfe 0x8f45f985ab0176 0x13544dc83d10056 0x32b42a1822d0372))))) (q (q (q (q (w 0x133c29e8233046a 0x30f445e402b971a 0x21ec1258259019a 0x8d465688350046) (w 0x5fc5cb44d58466 0x3340118b968a03 0x162e33882e5117a 0x22a42c5807313e5)) (q (w 0x32b4116824b09aa 0x13560158233046a 0x19c41728aff06e9 0xdd61a8802b0496) (w 0xdd44408111132d 0x33433f862f0a92 0x4462678233046a 0x208422b82750efd))) (q (q (w 0x133c29e81111052 0x8cc11a867f0c5e 0x38456a4111819a 0x20a422b87f912de) (w 0x14f429381b1036e 0xac0888283099e 0x162e2938ed086eb 0x162c40585011161)) (q (w 0xa0c33882e506ea 0x92c09380cd0222 0x133c29e84d50056 0x22c406687488223) (w 0x22c41a3817f0252 0x8b4125889d1016 0xa0c11984cf0a7a 0xac33882e500e6)))) (q (q (q (w 0xf9c2f085188507 0x2804287850d07c2 0x1cc0668cad163e 0x149c116828308ae) (w 0xa0e1198235099e 0xd1c1a184570811 0x8b414188231052 0x19fc317853d0a4e)) (q (w 0xa0e1198235099e 0x143a1bac9f31045 0x1026098816d0ec2 0x8d4656822d13e5) (w 0x149c20445018466 0x102409388968813 0xdd422b85010496 0x8b42678235195a))) (q (q (w 0x391c27682830466 0x27cc44e43758056 0x1354088828306ea 0x8cc11a8cad045a) (w 0x2e5a088c4cf0a7a 0x1cc45780cd12d6 0x44433882e5006e 0x11a088c02b0496)) (q (w 0x22ea023c0cd172e 0x22c2116c0cd172e 0x8b2141c0cd172e 0xa0c2938b8d008e) (w 0x159c0b383830a7a 0x19c44dc83cd05ca 0x32b4015811117e6 0x8cc11a81b90496)))))) (q (q (q (q (q (w 0xae267853d0a86 0x2502023c3e70851 0x142088c3ab0ad6 0x25ec50a86b30d5a) (w 0x4fc411405195de 0x22dc4dc422d8262 0xdd641789b88507 0x3b1a1c1cb2d1205)) (q (w 0xac55144099b46 0x1cc0db836b0712 0x9940218a0e899f 0x9965d9815e8087) (w 0x7ea26ac5bb1371 0x115c40e44ed8c76 0x334431843e8a03 0x1ab441d87e0887f))) (q (q (w 0x143e5d2897b01de 0x1c346c689ff14c5 0x146636686a90d96 0x20c2c5c08515d9) (w 0x16f60bb8e348b3f 0xd622ebce59110d 0x2f43fa45e189da 0x15d45c94613917a)) (q (w 0x243a315c3970732 0x18de08588d90f12 0x22c447587071015 0x173a31fc0cd119e) (w 0x22ec1f38aef0f2a 0x19a2323c0cd1162 0x1ec01c4661887a 0xf5c0b082d10b52)))) (q (q (q (w 0x15840b38d25079a 0x15c42ca8a87156a 0x1cc066897b0d5a 0x8d429187590372) (w 0x8c41a183470252 0x2b9201cc3670d06 0xd0c3b885230eb2 0xe41b386830462)) (q (w 0x22467642d194be 0x33406d81d10492 0x33406d457180e6 0x117463186368cc7) (w 0x2a24042877f0c7e 0x181c67681611a5a 0x28cc46486630bee 0x2bbc3c986ad127a))) (q (q (w 0x1344bf897b136a 0x8740dc8571035a 0x1d641958073019a 0x305411a85e30c5e) (w 0xd1c094834304d2 0x1a0c291862b0462 0x1584217857506ce 0xe452b856302ce)) (q (w 0x87616881b714be 0x12d41dd85f701b5 0x295c315821d167a 0x3340db80390ee2) (w 0x148c52f875900e6 0xd9c34182310686 0x83c0338ece8073 0x14f41b387590bda))))) (q (q (q (q (w 0xac04540678072 0x1d640dc805f150e 0x82c1a3814b06ce 0x6dc53385f91b3e) (w 0x19c01c853d06ce 0xd1c60a814a8057 0x233c08888e480bf 0x23a4045c8eb11ce)) (q (w 0x26d45008a770eba 0xb5c7568d2712fe 0x3342fc82491a86 0x18c09483430a4e) (w 0x305423d805f068e 0x19d411a82310a86 0xe429e80670056 0x3062015c07306ce))) (q (q (w 0x2f343bf405f9506 0x149c1b384570e02 0xe43178073019a 0x19e01585f710da) (w 0xd1c094870110d9 0x149c1b38067132a 0x1cc066802b0bee 0xac2fb887b0072)) (q (w 0xac2fb853d10de 0x17c4dc40678072 0x1d640dc802b00ce 0x52a015c0390a7a) (w 0x45411886830a7a 0xac6b2841d0cce 0x2d4c47b402b86ce 0x253c2638e3c8073)))) (q (q (q (w 0x280c0a040678aaa 0x2e6a06dc457179e 0xde411180ab053e 0x1c8c0ab815506ee) (w 0xd4458840ab8d8e 0x1c6504115826a 0x5561e0872e8283 0x55e1fe84070b9d)) (q (w 0x83e0f481e10b25 0x13b46f082b506b1 0x12e210ece450dbe 0x19b2111c46709ca) (w 0x317c1b642359cd6 0xa7e3af82391c8a 0xb46453856b1149 0x151a1b6ccaf1121))) (q (q (w 0x1a04311848f0a2e 0x119e264895c883b 0xdc36089e112b9 0x22544f0896c891f) (w 0xdc24789610d82 0x1b04444448f941a 0x192c1a38129091e 0x123e01b82e504d2)) (q (w 0x872272ca690a71 0xd7c73244ed8472 0xd7e1af8be08a47 0x282436f8a871be9) (w 0x155c5da45478c76 0x4fc289455788ae 0xbe450d457188ae 0x257462188f08bdb))))))))) (q (q (q (q (q (q (q (q (w 0x2712315c6b10f7a 0x34fc46946378a4e 0x16042bd88e11202 0x25604a8b1e8c7f) (w 0x3432331c1731031 0x3142254667800e 0xa2c5698b870192 0x22dc0b6882e8897)) (q (w 0x14612a80508cd3 0x19d61b18ddf0765 0x30cc6ad8679068d 0x2d52359c46d0a3e) (w 0x95445d46c196f6 0x13a42b346c78fe6 0x1b9e5ae8b468dab 0x1894383c47116f5))) (q (q (w 0x24da385c63b18aa 0x1c2c722471381be 0x1d2671d88328e87 0x21623aece9b11e1) (w 0x1d860cd819f1a66 0x96c3fb8177172d 0x924649824b0f92 0xab445f80cd120e)) (q (w 0x9545cb42ad85ca 0x1d9e45f80cd02ee 0x1fdc01d8acd0d05 0x255411183a30ece) (w 0x86c11782311516 0x2a9417282ad0d32 0x74407f8ca705c2 0x88e0398907000a)))) (q (q (q (w 0x2dc117c81d11d5 0xa6c0f1827b186e 0xde41bb820304d2 0x280438d8337066a) (w 0x241436586c90e1a 0x22fc06682c11226 0x2de48880730562 0x1da4227846d045d)) (q (w 0x4111872114e6 0x244403988bf019a 0x9a4316422380f6 0x57c06b8222845f) (w 0x2de30880b702c2 0x9c413c81e30df1 0x244c3df8a15175a 0x24144668861016e))) (q (q (w 0x244403988bf019a 0x78e0978836816f 0x1cc45f8351106d 0x174205bc1e3016e) (w 0x2212111c19b033e 0x2b5c543427b81c2 0x9ac3e242ad8ac6 0xcde27e81f484d7)) (q (w 0x2941b581f518cd 0x2df20faccff09fa 0x10d439743798696 0x134c56c895d0a52) (w 0x1a664bd89a10ef2 0x4e45d280b10a25 0x21ea390c97b0ed2 0x101c4bb47678bee))))) (q (q (q (q (w 0xd2402e80dc880f 0x247a3c3c5f716ca 0x8443c386910046 0x35c43d80050016) (w 0x474672400b8d22 0x30c59780ff01ee 0x2c9c1a483471862 0x1ac45d287730252)) (q (w 0x1e1e348854901ae 0x6f421a83a9193d 0x1a5c3c089471096 0x14ac43a85290a16) (w 0x232c42e88e90272 0x25ec3a3890f1202 0x103404f41bd8d22 0x1484209c3f90826))) (q (q (w 0x14c0948025037a 0x1fd45168085174a 0x35c01186910f9e 0x5340de47818a4e) (w 0x342404287810e5a 0x2e94516877300a6 0x80412082470d62 0x35c011887b0f0e)) (q (w 0x21ec2fa800b0d22 0x244c63285508017 0x1a4c34583e71712 0x20d45d280cd002e) (w 0x8c0948aa111d2 0x844374890f01ae 0x3c0c309401790f6 0x1ac450a879f0496)))) (q (q (q (w 0xd2c06688bd1a5a 0xd1c039805d05ae 0x8442fb8b290692 0x5e011801710f6) (w 0x20d20dec9f70199 0x25ec356815f0262 0x35c011814d11d2 0x1cb406081bd0dd2)) (q (w 0x57a00bc0171862 0x536465816304fa 0x31940c88e950831 0x6f61b7887b0fea) (w 0x9f601180d70f9d 0x140128029037a 0xa600588f5002e 0x244c55d82c30e71))) (q (q (w 0x1cc01483630d16 0x35d2014c6e910f6 0x322461582b3023a 0x4761a283470416) (w 0xbe444981cd1225 0xd9c5d68dd918ce 0x205c08e834b06ca 0x240c3e787f51512)) (q (w 0x1c6c003800510f6 0x35c5d281290d62 0x5c01480cd117a 0x8c374800b11ea) (w 0x5e1098af68017 0x27ca014c31105b9 0x2ba208ec20b0056 0x2bdc6a38d750392)))))) (q (q (q (q (q (w 0x21ea0decc870686 0x258c6ba42b3846e 0x6f410882b30572 0x6f6643887b1206) (w 0x1a8406f814d0595 0x2c08e81bd1126 0x20d450c835106ae 0x1ab43fa8a89102e)) (q (w 0x26d44bd82550d52 0x240442e86e9172e 0xd2c349887b1206 0x11640748164829b) (w 0x10e4252842a82cb 0x1c8435241bd96a6 0xf9c0238083010a 0x327c0aa8aef1346))) (q (q (w 0x232c42e8aef1346 0x14ac4ae84851202 0x243c34880230b6a 0x80412440478dd2) (w 0xace49684d282ab 0x137c1e587a70209 0x4a4042815f0566 0x30041f083eb0a42)) (q (w 0x21741d2891b0856 0x26d453b89011196 0x2bbc4d186b10f3e 0x1214293897b0d5a) (w 0x8c348895d0b6a 0x242c326804711d2 0x102c2c68b12820b 0x212a16bc5e51802)))) (q (q (q (w 0x232c42e83c10b5e 0x35c24280231202 0x148222cc00b1152 0x116448d83e1123e) (w 0x236c08284bd01ae 0xb5c293895d0982 0x11c47485f71216 0x8c2da890f10f6)) (q (w 0x1e7c57789a30f2a 0x2c62082c6910d62 0x564082849f0b4e 0x268c43d85f71216) (w 0x149c4ae84c115de 0x23a434880230b6a 0x11945304105808e 0x178c48183e10a3a))) (q (q (w 0x2c2d788a888b3 0x246c1d284bd01ae 0xb5c589884b08b2 0x232c42e890b1a5a) (w 0x268c358879f1202 0x149c2608aef0f2a 0x11c47485b5090a 0x244c26488db09ae)) (q (w 0x17dc011869112ba 0x1ba4082890f10f6 0x16fc63340478872 0x1a32082c67117ca) (w 0xb5e2fb82e103a2 0x74e0e881d30d19 0x2eb222ccab5134d 0xdbc0668ba51c72))))) (q (q (q (q (w 0x23d448189b88a3b 0xd2c3418551808e 0x8c1b780cd142a 0x319c1b48b308b1b) (w 0x163445e825d04b2 0x169e43d824b0ef6 0xfca2d7c0230f9d 0x23d443d8ba3023a)) (q (w 0x343c37743f3808e 0xf841d28bd30a42 0x10a420788db11d2 0x8c0b8808102ba) (w 0x1b3c4d187671216 0x20d440b88a91db2 0x1fd406f83f3081f 0x6442ae855f102e))) (q (q (w 0xb0402388f5031e 0x244a1f9c42f121e 0x158c65b84c11436 0x240c4ec89b918ce) (w 0xb9454f87671216 0x21ec02388f50716 0x2d6a1f9c5a707e6 0x13d44898d2d0dfe)) (q (w 0x1d9c02388f509e6 0x163227ac4c1019a 0x105c2c6c7f504aa 0x158c27a83a31982) (w 0x11c47a89031372 0x13d61f988bd0582 0xe8c6608b590b19 0x33b402388f51206)))) (q (q (q (w 0x11c47a84f50abe 0x2f322afc3f3117a 0x376459d88a90696 0x37c58582eb1ba6) (w 0x23d40c68835102e 0x25d4358871b008e 0x22f427a855f0d12 0x205a1f9c3f3019a)) (q (w 0x34e4175891309fa 0x11c47a8023172e 0x158227ac36f019a 0x11c47a89031372) (w 0x13a424a455f87e6 0x37c2d7868b1226 0x63c0c888170fea 0x15942af87670046))) (q (q (w 0x11c47a83f30aa2 0x58c17580148b1b 0x63440b80df1616 0x25d412a87f5106a) (w 0x1a2427a871b0d7a 0x163406688bd0d62 0x157c26085510aca 0x8c48088cb10ba)) (q (w 0x561f9804711ea 0xbac0a6c14d1759 0x23d40118a69102e 0x4120c6c015008e) (w 0xb944898a19023a 0x28545cb8d3909ea 0x21ec0c687f504aa 0x5402388f50046))))))) (q (q (q (q (q (q (w 0xfce0c78eda831b 0x242c47487b50479 0x9f44c7423d8ece 0xe5c487823d166e) (w 0x10bc4bd87470732 0x111c3fa83cd07aa 0x9f602388f5002a 0x14f441a8b0511d1)) (q (w 0x23d41cb83f3102e 0x1fd227ac903008e 0x139c0c88dc30b5e 0xfcc16085610aca) (w 0xe5c0c688bd04fa 0x240c02388f5002a 0x63445e827d09ea 0x63600a868912ea))) (q (q (w 0x236a13ece331609 0x272426084e70d8a 0x2c1429386cd0ac2 0x20d4487876704fa) (w 0xe5c1f9881701be 0x9f6481804711ea 0x14f42b084e7166d 0xe641cb827d11d2)) (q (w 0x9f602388f5019a 0x12544c7800b081d 0x1d9c011855d01be 0xf54217890f0582) (w 0x7d440b84470fea 0x5413e868b1226 0x11c47a818d019a 0x20d456088e88017)))) (q (q (q (w 0x1fd40058ab50a7a 0x540c6827d088e 0x1ba402388f5121e 0x244c2f688168017) (w 0x23d44818a8715e6 0x22f43b3890b008e 0x1304005889300e6 0x4540558334802b)) (q (w 0x24044548a19026a 0x1a2435788bd0046 0x2c4498073019a 0x349459840ab906a) (w 0x1834172834b0bc6 0x22f40118b97142a 0x334358879f085e 0x456005889300e6))) (q (q (w 0x1fd466084f302b1 0x23d4481811504aa 0x1cc45e8767008e 0x53208ac00b1126) (w 0x184c544881705f2 0x240c08a89131a5a 0x1ac43cf88bd0046 0x1cc066804711ea)) (q (w 0x4563b3800b1126 0x11c47a80230299 0x224c03988bd019a 0x2a2440b40238016) (w 0x240c2d682f90c26 0x1d9c485804711ea 0x2c4498073117a 0x23a41f08be2829b))))) (q (q (q (q (w 0x236c1d587b5084e 0x1d9c485890309d2 0x23d443d85f5121e 0xf4411e418d808e) (w 0x158433889b90a7a 0x2742fa890f031a 0x8c172814d1226 0x11c47a887b1206)) (q (w 0x1d1c358879f022a 0x224c03980cd12f6 0x414489418d8016 0xac01182e5029a) (w 0x26e429e88e90156 0x23d448185610a4e 0x1ac43cf8115008e 0x2c4498073019a))) (q (q (w 0x93413d88da8157 0x2a241cb8913102e 0x8c6a88015029a 0x45402388f51206) (w 0x1cc06686b10f3e 0x1d9c485800b1126 0x2e05584c1031a 0x70200ac07310d1)) (q (w 0x17d43ff402380e6 0x2ae2fb87fe808f 0x188c31281c10e0d 0x25b2082c0730d02) (w 0x206426081050c5e 0x2ac158881309d2 0x139c40889b9008e 0x2c043af8852820b)))) (q (q (q (w 0x2d6c4b686ff0c5e 0x139c26089b9020a 0x1a2c02382b11022 0x204c27488190b5a) (w 0x2cd42cb41058156 0x1cbc1a588050aca 0x1d646438a6d14ba 0x18c44a083a91372)) (q (w 0x25b453b82a50c5e 0x201c3fd89b516b6 0xfec27384c1101e 0x16b434588111506) (w 0x2c2b584e91032 0x20540558813020a 0x80c2e84115808e 0xea439786a70bce))) (q (q (w 0x83c31887951282 0x25b45778a77054a 0x45440189b516b6 0x16b4082800b0ad6) (w 0x203c40387fb0d16 0x204454183fb0982 0x2ac4098047102a 0x327a055c4e91032)) (q (w 0x13545024105934a 0x373c29c411589da 0x643b48756829b 0x2c5e1897b174a) (w 0x149c066880f0ff6 0x20444dc83bd15ea 0x1fe429e880b0262 0x2e4a0c6c53d0022)))))) (q (q (q (q (q (w 0x17dc2fa86e70922 0x204466084450002 0x706055818d0ac2 0x6340e081930ac5) (w 0x323c4f8418d8156 0x287c5ac85f11976 0x202c69d810f0a7a 0x1cc05587f91582)) (q (w 0x11e0238815031a 0x484087c9b90ac5 0x63405588110322 0x70402387d88383) (w 0x133c2ff8306808f 0x7061b1826b1532 0x15345ac873b1565 0x1cc5d18a6d169e))) (q (q (w 0x2fcc1d287ba83eb 0x4211ec80b0262 0x8f43ec426b8a7a 0x14f42a1826b0322) (w 0x20440e087f903ea 0x11e023818d0156 0x2dfa0a6c14d0021 0x202a0e0c0810c9e)) (q (w 0x1b9c492846d0262 0x5345a7856283eb 0x63403980ab1022 0x14846878100847b) (w 0x12f425a8bf3018a 0x257c5d583a507c2 0x1fe43ec8ced025e 0x2ac2b181670322)))) (q (q (q (w 0x634039823d085e 0x1122062c0471006 0x26e213dc4150d56 0x8f4062827b0242) (w 0x3160c680ab1022 0x113c5da853d1015 0x1b2c1d28a01096a 0x204097887d12be)) (q (w 0x6443fc87d9087a 0x15842b3852702ce 0x200c0c680ab018a 0xa8415840c5808e) (w 0x45431d85e1046a 0x43a08ace2500e6 0x20441cc8ced0322 0x3242087c18d0156))) (q (q (w 0xf341eb898f1c26 0x2a9c0b381c0846b 0x33043ec82350892 0x25d43828747021e) (w 0x2c13a868912f6 0x11c40180ab1022 0x200406288190d16 0x43e217818d00e6)) (q (w 0x59c0c881c10fb1 0x25ec2b189750e8e 0x2044087814d0d12 0x31440c868b0156) (w 0x1f62087c42f031a 0x2ac0c887f903ea 0x2064345818d021e 0x5342b141f5818a))))) (q (q (q (q (w 0x7d6055881103ea 0x7d440886ab01e1 0x43e0558563021e 0x6443fc84e10fb1) (w 0x1a244ba810f02ce 0x206434580471006 0x3bda087c18d018a 0x43c2b381670322)) (q (w 0x200c06288190d16 0x11e055818d008e 0x131c2a783e9084d 0x1d1c1d58885095e) (w 0x186a055c97b0eb6 0x14ac42540b38166 0x30dc00540c58a52 0x6366bc8c86821f))) (q (q (w 0x302c66e89eb0fc1 0x370c24384510112 0x4a40318269131a 0x1ec1238ca30686) (w 0x18e2fb8167006e 0xd42f883970771 0x1f2c14e81ab1746 0x375418383630682)) (q (w 0x302c66e8a1083eb 0x1f8211ac037090e 0x2043fb423d8102 0x1a2c6ac8eea84f7) (w 0x1d6c3de84ad04f6 0x8f43e88703029e 0x370c0b38037046a 0xe941dc806100e6)))) (q (q (q (w 0x27dc134898d006a 0xe24172809103ea 0x18ec317899d00e6 0xc1c0fc81ed190e) (w 0x8441b183851baa 0x18ec0f680630492 0xb944ce8c87060e 0xd8c2fa8389070a)) (q (w 0x1cc2fb85791baa 0x391418f8c54806b 0xc7c30f8a6c80c3 0x188c317848e80c7) (w 0xc9c0c78a8f00c6 0x367c558834300c2 0x17dc2bc80350416 0xe240b3838500e6))) (q (q (w 0x190c642403586c6 0x97412c830706be 0x35ea01ac363006a 0x90457b406186c6) (w 0x18612e830700c2 0x137450582130319 0xd8c0398061070a 0x82c4f94061806a)) (q (w 0x4039803500c2 0x1863488888806b 0x13b2031c6911019 0xb0c274873904d6) (w 0x2460398363006a 0x138c20e85991409 0x18ec6568e450836 0x292c16189ef0e72)))))))) (q (q (q (q (q (w 0x1cc5068363006a 0x1a2c44a414f819a 0x1220f6c0cd00e6 0x12dc09183cf004e) (w 0x7d634888f28093 0x45211ac0df008d 0x32b42ad89710122 0x10a048c31b1c8a)) (q (w 0x33466085650a8a 0x36a45b38c548087 0x9ae29e851e822b 0x315415889351a89) (w 0x2dec14980cb0c76 0x1cc506836306d6 0x2a13ec2af019a 0x14640af42938c5a))) (q (q (w 0xecc33a8a80853b 0x227a150c03513ee 0x1a44415435f8d22 0xf3e3488db88773) (w 0x4a409a89bd1361 0xdac1e743d5941a 0xf5e0668cb70712 0x1c4a1f4c69111e1)) (q (w 0x33406f813f0a32 0x2fdc5f382ac87f7 0x26141ac440f8322 0x3a1a20ac9fb0c76) (w 0xda4511441d8c86 0x374a228c0cd06d6 0x15ec243c6171b4e 0x314a247c2750b02)))) (q (q (q (w 0x334039855b0cf2 0x33c22e80b88923 0x2e609780d904f2 0x33e1a982710669) (w 0xada1a9c68b1031 0x3341c583d505ca 0x3bc01b42b783da 0xc6c18a83ce892b)) (q (w 0x138c08b44ad819a 0x3c1c2ba41179462 0xe7420880371362 0x37c040817102ba) (w 0x17642f8823b0572 0x7b41a9832116ea 0x17d4643868310b6 0xc9c0c881670bee))) (q (q (w 0x1cc5068389031e 0x5760668001070a 0x26ec13a83090015 0x4c42938265089e) (w 0x1aa4165826902ce 0x14f44d88b050d9a 0xe1417285d902ba 0xe240c7835301be)) (q (w 0x28340f680cd0002 0x1aa416582690542 0x26c406f8b050d9a 0x14f40f683530bb2) (w 0xb940c7815d0ab6 0x283406683850712 0x90457b80e482bb 0x96412e8a230bea))))) (q (q (q (q (w 0x5c6066800102ba 0x2c13a856b090d 0x216c20e85d90c5e 0x17dc2fa823b01ca) (w 0x288c052835303da 0x26ec506825904ba 0x334000815d02e2 0x6c010842c82bb)) (q (w 0x1ee432085cd189e 0x193424780b90d4e 0xd5406786cf1346 0xce4102819b14c6) (w 0x78409886cb0e1a 0x1b3435482cf1b1a 0x9d4283832b0a36 0x2e440783008173))) (q (q (w 0xb3c1aa819b03c2 0x298c19c80cf1b1a 0x1b2c366870d0d52 0x1934066836f0a36) (w 0xcac57d81310a0e 0x8d46da40b984ea 0xb0c1838c6e82e3 0x98412c87170172)) (q (w 0x33fc0b8866b0016 0x2e6066800102ba 0x57438b82c30e61 0x96405c80cd0002) (w 0x27b205cc0cd0002 0x96438b80730586 0x8d6066800102ba 0x8d405c82c31b31)))) (q (q (w 0x33400082590e2e 0xb0c1e740b982ba 0x2e400082590e2e 0xd7a05cc0cd02ba) (w 0x430883fb09ba 0x8d6066807300c2 0x113c3548bf51335 0xd7c3898ad50d9a)) (q (w 0x39144ca8527029e 0x37c11a800b0c76 0x1cc1e7806100c6 0xc7418a82e50e2e) (w 0xe240b3815d070a 0x8d606680010172 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(1,14794586003383372562438),(4,1026919682631073927),(5,1982578),(6,1026919682631073931),(7,1026919682631073939),(8,133605495619799),(10,15503646784),(11,1103511113872875695),(17,9150684067524829995160),(20,1121496924475826326),(21,123707608981677),(22,118761685377159),(26,14362878139),(27,14362787926),(28,1117015860943978528),(31,75263602025642968384438417),(33,564568667813680927553306632321),(34,8302030234801161896089),(35,123709487775768),(36,4381532852081048213366829793575056),(37,53199119357152700186869899),(39,14351864159359312551942),(40,21269473564848730404110512226602057745),(46,1121499123834839191),(47,599232802892935525274926809289),(48,123157517180982),(49,123155503915032),(50,6494024117452704669832),(51,555399311443182155265567236607367430012957),(54,9150639026582498795659),(55,1013420430030217361),(56,247607957531442168561255333920),(57,1581239),(59,5050884557557899726109563908374667),(63,599233709661082659456545456166),(69,886440030163260558108099764314),(71,1026944424931434711),(72,41377150573764049359224147712926974113),(73,931042139757982528364947710013),(74,4908922549543367785345734207529010),(75,15033630753),(76,14351864157160289263626),(77,16442941589),(78,136904298897592),(80,1094502817254269082),(81,1035951624185708577),(82,123708011618457),(84,64474048483590812123112580156039102481),(85,21269737268365157754415542545311514630),(89,13651108582383788711955),(91,614088990132466720596331814944),(92,1053945678777032795),(93,14362820694),(94,202317119365137),(95,14228545685),(98,117269494288334069109948482),(102,1572993),(103,11585073224685896048666),(105,981884784526180375),(109,284754017687192385712879280150),(110,9150620989088540393569),(113,1121529913314574513),(114,134156123603121),(120,69521647356570215791648968),(122,64986515114354248252702858),(129,125908712874098),(130,576519582283071558),(131,129754922918058),(133,576520133112717354),(134,74961665777190734366769202),(135,1017933926738837618),(136,13208413755560050876503),(137,9150422813657874776121),(138,9187573052073762554025),(139,9187514494832843620521),(140,3357676760570014154766),(141,1094498968694907027),(142,1089994817432576173),(143,63173790476717909743943826),(144,1013428676904624273),(146,65289816399337291370348680),(147,12953460909),(149,15089733908563463725062),(150,1117015865776078881),(153,282280555275775397087943393303),(160,1094501167717859475),(161,1825580289944514897476308764278790),(166,8966144564247773503697),(167,1053965470657757313),(168,1121499123901980838),(169,287236849089221411937397956637),(170,792729752825872427),(171,1630361895557537869),(172,136904634466517),(174,16644538497),(178,104584702257691367991099411),(184,123705259122711),(188,100617193595030),(195,15033565265),(196,1012721392766761445256486690830),(198,9150675060325239693484),(202,9866182799),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,8966176086696251818199),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(222,12322861938232738897934),(224,100955858448327420332474385),(226,1324087979945549830),(227,1324114368224616454),(230,1121499123834757255),(231,100061665476635),(233,824254950284402785),(234,67706561197879582607540250),(235,1053965472737919072),(236,112443752355270242096283730),(237,55919534564749182701256838),(241,136347495391259),(242,990912328639135890),(245,75264598415575463587381416),(246,16644055094),(247,15033958433),(248,931005871429933259521228963936),(250,128657893892202),(253,136905573990569),(254,9187573047676252905653),(259,1342104577746755594),(260,1819512526527094794),(262,36574286124867380446691360),(263,1612345298024603689),(266,9187491977384999256209),(267,101167352135815),(268,1053939631262097546),(269,1053944578930204810),(270,1121529912643748012),(273,199018853261347),(278,12482994203),(279,133605831098419),(282,1053965470724530267),(283,6899911046515867697290),(284,136905506914477),(285,136354877939814),(286,100065222246415),(287,9150449853955188408377),(289,2596396046595079620666413895909405),(294,75264118800228997047910600),(296,9150409315508007469153),(299,4543735173391994614669063132119174),(305,70730425570664718646116378),(307,1504325430508339214),(309,123709756686490),(313,112443752355270242096021554),(317,136349106503695),(318,1053965470792048769),(320,828762948898177171),(321,1013431425616576576),(328,837769598330101906),(329,124258908258418),(330,1089971177462849682),(331,1089973376486105234),(334,477898052143236709364678213654),(335,9187573047676387197111),(336,981903478976110770),(339,11806492703664504242205),(341,126034796609696959604080660),(342,75264044999739153071734929),(344,15705358563),(345,16617317561419301641822431885672923142),(347,41210692694525280261891038736984285206),(349,66801121396443998319747208),(353,136904902672565),(360,8634112156672665083962),(362,8043645209530065223712),(363,6789226074074258546785),(367,819708464737247286),(376,10552546495649674371094),(381,8966144543354502111371),(382,869290946692645017),(383,73148498570861897797746822),(385,810742502202146831),(387,869297544500707496),(389,4381433804788093716920691017760904),(395,9187505471138766872729),(399,121510397894811),(400,136349106577489),(401,1116998273120780440),(403,1116994424628682904),(409,13208620921142909927527),(411,1121520015226773657),(425,136349643448344),(428,9187573048773214306472),(429,247606446115881701997610811420),(431,123157785616442),(432,32040223802813787805122570),(438,8634112154473641828406),(442,123709890822172),(444,106113609998393),(449,125909182627954),(456,2332724718724998253256490438705158),(458,14499591248083033849922),(463,26297162157928486757777430),(467,9187577553474769576146),(470,73148498570862451714842824),(472,1035927976699158551),(473,981890834189664402),(475,3800421137435416854545),(476,15033442332),(482,12618608874393092939858),(484,13208332681419164295238),(487,1008905284121591937),(490,74961813252051483226251291),(491,9187487453991746666625),(493,103916399427617),(494,1896081971361931352),(495,136904567431383),(500,126458870636646),(502,1121523865061171353),(503,1035933474257379361),(505,8412728721890614976665),(506,7121231430357875826716),(507,1121530462734835865),(513,15975398314778928013338),(515,269902968788146322503121567778),(516,14631256091),(517,1630361895557636173),(519,1121521666641895569),(521,70729650618262991339077768),(522,616567590441764118948191027372),(524,53199082463660704275710088),(526,133606367830197),(527,183623139598350),(543,73148646144801838861910042),(545,12765664871794137030682),(549,8966135553199758074039),(550,1657391190574424112),(552,136352126795905),(556,74961702841849754634354832),(557,4464548963384440586272),(559,12470404365078758055954),(560,12470512451469814947858),(561,12470512453668838203410),(563,4722911471756710117408),(564,8966144560947828834443),(570,1053942378027245622),(571,856725237389530740534217719834),(572,1013416031379906705),(574,1666466560019808338),(580,950361788171845811),(584,75263934301243267727163521),(585,6490985162157264901185089604812832),(586,117659958435863),(587,74055635702472137238077600),(589,12618090917005437362198),(590,9187491977384731058360),(592,96722330575308745335046176),(597,111230326025539916791283760),(598,1121519464934113409),(601,120958896971949),(613,203417369329699),(617,123314123386405014953541657),(621,7084207325725359611937),(622,75264561364439886183399599),(623,2434136767347830231678982132613144),(625,1121521666105204940),(626,8412728729038446862481),(630,136905506914520),(631,1026940026482163865),(635,1121502421899804825),(639,1288131754116513814),(640,12765664871794137030715),(644,576514084724989977),(647,6715263431551201050650),(650,289712427268387664956875931682),(652,710635919714376543991970873366),(653,1288149352677900310),(654,2398342472750273396758),(657,1094480824873951386),(658,120410617364555),(663,8929282602947281887385),(668,1026944424931451080),(675,75264598415572714405855416),(678,136903963140277),(683,36574249208860685067837495),(694,194620672491619),(695,819738705199775883),(696,12765664862997775466555),(697,1121530462734917785),(698,1117027414004367540),(699,6936818045462168944774),(700,1859759),(709,2028466291749516060052333485219850),(714,9187532516379252588744),(717,183625354764305),(718,73148646198845036336513074),(719,247615514129579597174357114895),(720,15637995687),(721,86446498006573949735362614),(722,12550758539),(729,13208413748962376736809),(730,576514084792041504),(732,297137347494716228791800496162),(734,576496490458071057),(736,136355080093896),(737,1053963273782313099),(738,128108541313192),(740,111829881547431942942285874),(747,981886985562406939),(748,16644055068),(749,1504258906229702670),(750,15906463915),(751,11806898097458479054904),(752,9187573048775630291116),(756,61146942240142593863819813062277922882),(760,130307833036972),(769,1540297598853333017),(773,1292596872448065618),(782,500916914189695693259441549689642331471906),(788,1089990971020664967),(789,614087780984894327079274414112),(795,1876061),(796,1675405039931916340),(799,1666464917665529957),(803,8634058116775201751104),(805,837771247731761298),(808,1504258906900848654),(809,108207347222540873015803968),(810,35738154614801),(811,1693423836756484184),(813,9187523509180333392056),(815,1040449725516931207),(816,1657395038864810001),(817,1116976278525190177),(819,8929061901823173116039),(820,15369502753),(825,101711335661628),(829,1657395038596235281),(836,3539072),(838,1035928528602734689),(839,8117112376369988698144),(842,74960485185570012660121622),(843,14351864145614343323654),(844,1010197761372883686389249736729),(845,14499438098204019736582),(846,11806461178465904492561),(847,14315123789751604543522),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,3449143),(854,3514655),(855,3547451),(856,3383424),(857,601707171482145318420981432466),(858,102815814008966),(859,14499591230488700059682),(860,104580717454782197068726298),(861,118477903405421912725274630),(863,981890278393356352),(864,73450397948329140065583250),(865,73148646198845033249505318),(867,1053947875585507377),(868,3383583),(872,1121530462063755417),(873,1441187618913386528),(874,1121520016703488160),(875,1115127105272572548936901141727482351823437830),(876,1013428126947156118),(877,3187015),(878,10884029392041627942946),(879,136905506881720),(880,30225285546889652440727562),(883,1035946675981140177),(885,3252597),(888,3350827),(889,8929174493463661822102),(890,11437526296992653131814),(891,963869287847886934),(892,1427393350175690777636576004053539818221813778),(893,14647165200672710262850),(894,123314123386405015691821122),(895,1116998272919207993),(896,4722884447410435317786),(898,3547447),(900,38690090740598322965643296),(901,75264598406562214938362038),(902,3416379),(907,1121502422705234089),(908,1035908187906162790),(912,576510785048805395),(913,3547457),(914,118207567044679),(915,2028448957264014187361744988487686),(916,3318099),(917,14942313105852063088706),(919,15052993570294320398402),(920,98967590600732),(921,108206830817305543899406434),(922,1116972981198831736),(923,1121522763334852776),(924,8929070911221921120426),(927,120410953392282),(928,105559223697435),(929,75264598406564965462261942),(930,8634112177563386011744),(931,3514703),(932,104580716950326812605038651),(933,1121520016971981008),(935,1053922586415644778),(937,1558296054712582203),(938,1932092074401251350),(941,3514711),(942,8486511163792654278743),(943,133605830877365),(944,199027308847139),(945,576524531696156754),(946,113648177664763678119362614),(948,3514715),(952,136355885244595),(956,12987084341976249245728),(957,130307833077937),(959,576524531696025650),(962,126458670014677),(965,1116992773347090489),(966,12765664862997775466522),(967,199018785882147),(969,3416427),(970,3481963),(971,465561775549407417097021457150760245018658),(972,1049465171444301974),(973,1837523629186359362),(974,73148646149317537614151818),(977,119859249913883),(978,4722776358269995270214),(980,8412557571358463312011),(981,70730425165314363635752986),(982,3449203),(983,116010826260627),(987,1657454969027035240),(991,576493741612089370),(992,102266997989527),(993,8080642294215360282803),(995,9003105606939157643476),(997,133605830647955),(998,133606368092373),(999,70370891841553),(1000,1396163716999209010),(1001,4722884453457749278807),(1006,1558304301049856026),(1022,13355960682153648021546),(1038,1558304301049856059),(1039,1121523315305357481),(1052,2028471242300489109506482273075206),(1053,157232310468625),(1055,819735405792378934),(1057,837749804301860922),(1059,864771402066083904),(1061,14315123807345938333762),(1063,981883686357368922),(1067,12282306727),(1069,136355146375274),(1071,8929061901822569136274),(1075,15089733922307694616582),(1081,1035945574924869696),(1083,96718788228419618550841369),(1086,1288061931168702478),(1090,576517383058546710),(1100,1090001416650145997),(1110,986391134678147211),(1120,6899915547366716153995),(1121,65889888668765151050661916),(1124,199027308986435),(1162,1094495120471548102),(1163,1103514964244193426),(1164,1094498968963309715),(1165,183624952004678),(1166,12323542057098924343366),(1168,9187573049875746185429),(1169,196819561537571),(1170,70370690547729),(1171,1116971880478679089),(1172,576519582350270546),(1173,3383655),(1176,1117019166458323040),(1177,9150621011629736509529),(1179,1288079525166710806),(1180,708176663915671775896394014742),(1181,7505090787060779112545626662371378),(1182,3449209),(1184,1612355193965133894),(1185,916177787583101432530488442964),(1186,1008908577555570715),(1187,576519582752784426),(1188,74961665925842512922198041),(1189,102816485294234),(1190,1693419988130259000),(1191,1585320401054597185),(1192,1693419988130259032),(1193,1035947773545725979),(1194,118210990121095),(1195,316932297315487608762469130262),(1196,576527280542253112),(1197,4722884455657577725994),(1198,576514084523606048),(1202,3481959),(1203,4722884455657577693222),(1204,297137347494716231541116469282),(1205,14362001441),(1209,70375724154928),(1210,3547423),(1212,119859652853787),(1213,3506304),(1214,70370489188366),(1215,3408064),(1216,55617339787097661344317466),(1217,1035948325248360595),(1219,1288079525166710798),(1221,124523823969265791388745760),(1222,1094477525801844870),(1223,118211527385238),(1224,1288082823433101326),(1225,120960977551443),(1227,995401077208334400),(1228,123709756276890),(1231,963850593868234838),(1232,3514721),(1233,3481935),(1235,74961702814820460288737424),(1237,287236849089221411937397956634),(1238,1693488158186725432),(1239,9150638968851158327395),(1240,136354072633434),(1241,1008886590141939808),(1242,3440768),(1244,125359426871496),(1245,136351925149754),(1247,15369502906),(1250,1876188),(1252,3449175),(1253,136352327729185),(1254,123158188458017),(1255,3383639),(1256,73148646153823890047664332),(1257,1103502319323422874),(1258,1540294300318351379),(1259,4722884429266077171738),(1260,106114617548960),(1261,846853145309220564801958363154),(1262,1040432131183337622),(1263,125359158419656),(1264,9150593984536427307062),(1265,316941969755201819257287737366),(1266,9150593972441799458873),(1267,1000285777286429109445917474850),(1270,819754099772031030),(1271,1876156),(1273,1089973926376087722),(1274,16309330098),(1275,106115422896282),(1276,990912328303599755),(1277,136905506963634),(1278,6491138615640113003696900110884896),(1280,3416411),(1282,136905507012824),(1283,128654404132925),(1286,16644833409),(1290,576496490458251296),(1291,1035930175722233917),(1293,66527366414392),(1294,1612355193964904486),(1295,990912328974688403),(1298,123159932829723),(1299,102815948423322),(1300,8634085150470546735193),(1301,126456320278555),(1302,70370891841550),(1303,12953428128),(1304,16711983288),(1305,3481969),(1306,133605831155925),(1307,871584747920597233476382965792),(1308,1053962723422060682),(1309,12953460881),(1311,4722848424660730306640),(1314,3416435),(1315,542264285573855104046893105174),(1316,136902151209129),(1317,106115422830746),(1318,8264979077780931534899),(1319,8929215044004330766538),(1320,9150593984536695742522),(1321,1026941125658230984),(1322,986406529451647123),(1323,1117027414004408500),(1324,1089987120515678387),(1325,486445940870938656),(1326,8929251076100085965009),(1327,16376365229),(1329,11585073225236054728730),(1332,123708548259985),(1334,134155184119995),(1335,1026919682631098536),(1336,75264266360668039331635410),(1337,1035946125889290374),(1338,1094495120404332698),(1339,3449191),(1340,227),(1342,118211594215559),(1343,8412710711340798935190),(1345,1026944424662982860),(1346,564568668109027016408521334934),(1348,125359426314385),(1350,120410617782426),(1352,8634112159971199967296),(1353,136904902713525),(1355,1121530463070650568),(1359,106115020226720),(1362,1094477526070509718),(1363,123709555318944),(1364,9150598488137598763160),(1365,70730573153664647000817836),(1366,136905573728361),(1367,1094477526070542490),(1368,869297544030929050),(1369,8929291613443661979830),(1370,123709823721632),(1371,15839494205),(1372,1117025764334338265),(1374,1121530462131003561),(1375,136903896244412),(1376,58829979230225),(1377,1094495120471548054),(1378,133605831188693),(1379,1094498968963555482),(1380,134155519877308),(1381,118211594494102),(1383,103915862581386),(1384,1288077324331466777),(1385,1094498968359362743),(1387,1013430876196315281),(1389,106390195037559124419862560),(1390,119858244313234),(1391,601708682971479263127449272524),(1392,247615514018863101733507317766),(1393,1121520016703504534),(1394,1053963273782313164),(1395,824256599686324359),(1397,103916131229862),(1399,3473536),(1401,1026944424662892697),(1402,12886147105),(1403,134702725243050),(1404,1288061931168702486),(1405,10201727009),(1406,601707171482019217629267410998),(1408,1099011914909311159),(1409,29319661219450040407744537),(1411,194069171617862),(1412,38689205292379185883955232),(1413,1288059731944095769),(1414,12886081569),(1415,10552654602935211065435),(1416,576493741612023834),(1417,202317388120161),(1418,1585333595798052896),(1420,1504258906900848714),(1421,1121520016703463627),(1422,576509136654090262),(1423,3408000),(1424,1288077326143430681),(1425,100616656593031),(1426,130306826453197),(1427,193520556769312),(1428,8929066404873044705419),(1429,576509136654090295),(1431,1089975025887764626),(1433,9187573048775831920855),(1434,15089887047994768236578),(1435,73148646176341888184516812),(1436,576493191252230170),(1437,576491542320398358),(1438,118761685926023),(1439,113648177682804466787369016),(1440,1121530462130856089),(1441,8929061902373466005673),(1442,16617317571324333113519618804934787101),(1443,1035946675981140168),(1445,1121522214183026840),(1446,1121520017039089872),(1448,1288077325875019790),(1449,6510280736),(1451,1288077325875019802),(1452,130307229155533),(1455,1053944577050501178),(1457,136905507045596),(1458,8929066404872709161106),(1460,9187514500331140169928),(1462,128656887865482),(1463,103366643605651),(1464,869297543158374545),(1466,136349106577424),(1467,1414166021082071069),(1468,589390329467408093705331727093138150653981),(1469,851282596369686674),(1471,157232310435857),(1472,1094477525197996179),(1474,10551947485560401297437),(1475,8966135553199758000274),(1478,235),(1480,134156123865297),(1481,134156123865292),(1482,9187573047126564462797),(1483,576496490189815840),(1484,13355924648406880313355),(1486,12507189738243388162054),(1487,9664208929),(1489,129757137608891),(1490,70370891874326),(1491,125906296438807),(1492,981904030141407378),(1493,360328654267564049),(1494,576496490458316832),(1496,4722911482202137485337),(1500,70370891874321),(1501,1765440743427858438),(1505,576510782230208526),(1508,100957481266341228285886534),(1511,12618090910408166268950),(1512,1288077323928805393),(1514,1117025764334338260),(1519,100957333674372041076719688),(1521,75264561522086766345658570),(1522,136903694680245),(1524,1062970470889316507),(1526,869287647553724561),(1528,157234525061137),(1529,8929206035155875692742),(1531,1121521666642018464),(1532,931043344366741608341088960596),(1533,133605831139541),(1534,972895730301067417),(1535,1053965470992777249),(1536,183624683593798),(1537,1012735900393173226457181380626),(1538,1094478076094660755),(1540,828762946549137542),(1542,28723388481),(1543,1540287703315832914),(1544,1121529913046163637),(1545,247616118703174372530829410332),(1546,103366643761299),(1547,1089990971021205705),(1549,1008926176184057889),(1550,118761684885527),(1551,1666447868389384242),(1552,1026944424863801489),(1553,67707852753721205614714937),(1557,1103514961828012178),(1558,8966144560948835467414),(1560,98416425255046),(1561,8966135548799832473746),(1563,1094498968963571890),(1564,1094498968963571893),(1565,73450582456316567458594962),(1574,11437499272096421175334),(1575,29922832695026112912244742),(1578,136905506963666),(1581,53332488683552),(1584,183624952004622),(1585,19949416044135956002979846),(1590,68915892971992665942253714),(1591,837768498281513018),(1592,6936818041062713081990),(1593,133055739748507),(1595,864790096045736000),(1596,121510598287392),(1597,824256600088977543),(1598,8080646800015084404883),(1601,995415378779332754),(1603,134156123603116),(1604,134156123603115),(1605,130307833036971),(1606,128657156178091),(1609,833262149740863630),(1610,134156727500975),(1611,1288082823433101329),(1613,75264598406562216347639958),(1614,968389380350853254),(1615,1504261105521393734),(1619,968374537145409671),(1620,9187505475537685807239),(1625,869297544567840928),(1626,102816485359786),(1627,1121502421899878560),(1630,6494042137350181625991),(1631,788223404620783751),(1632,1026944424327389329),(1634,1121530463070388391),(1636,106115422945456),(1638,136905036882101),(1640,1558304301117038618),(1645,1121514516997619865),(1649,1117015863091470423),(1650,1117015867252736089),(1653,599232500181689616621871988886),(1654,14295900304),(1656,1049465171511795922),(1658,106115221545133),(1660,792729752825061391),(1662,86446682568592477425287200),(1663,1121520015226929305),(1666,8412728725739174199456),(1667,106114214731921),(1668,193520556802080),(1669,990912328639283375),(1671,12483518599),(1672,100067303014454),(1673,12214648886),(1675,15772074038),(1676,13208386729564038815782),(1680,1035946121862627411),(1682,136903225057464),(1684,1116992767508553756),(1688,1116991675178483832),(1689,1630361895557619754),(1690,119857170538634),(1692,544971292731113504),(1696,129757473366204),(1699,8412557571359201657000),(1700,1026919682631073959),(1705,86445317270822096967524369),(1709,1099011914909573335),(1710,1094495120471548039),(1711,123615100178949695544115210),(1713,1058466323049701515),(1716,68915671629080378624761991),(1721,118211593953369),(1722,9150675060325239652524),(1723,222849156487367541195838472207),(1727,9150675060325239652529),(1728,247604330274300416515931127814),(1731,1013416031379914905),(1732,1013416030842986649),(1734,11437499272096421175318),(1736,102816485359770),(1737,70373710807054),(1738,1094495120404078731),(1739,810742502202212376),(1740,1053941280395296874),(1741,576510784042172430),(1743,846779546028318867),(1744,136903694655641),(1745,14630215707),(1749,8486484121854260568154),(1750,1008926170479853643),(1752,106115422896298),(1753,134156257861819),(1755,544988887400448032),(1756,1008905284121591904),(1760,963872585039691799),(1761,117659959230487),(1764,1035926881885814886),(1766,1094502817254269129),(1768,1396163716999208998),(1769,1288061932712206361),(1771,6124994650490130194503),(1773,968367938397724810),(1774,1008889885857603607),(1776,16711983320),(1779,869298093920878737),(1788,6863017558368784269427),(1789,1324114368224616471),(1791,252569993078367505851036745734),(1792,1914089222441812010),(1793,9187573047676253159636),(1799,8412697181297912905883),(1800,123151745245211),(1803,1666466566462398514),(1804,792729753094307879),(1805,767576023550124882096065527823),(1806,15369650290),(1809,9150404794861318774800),(1816,16617317549041412627748213487919570978),(1819,66526963793952),(1821,12765583798204147130397),(1822,123314123386407213708361757),(1823,14765433011),(1826,136905506914492),(1828,38689205310399632579715104),(1829,576510784042172438),(1832,981902378725490711),(1833,4722803382066446860314),(1834,14631002247),(1839,4722884429816101527578),(1841,1612345298024849446),(1843,74960116241692341310070841),(1844,436884901942657053),(1848,1558304301452582941),(1849,1026919682966642856),(1850,12766200843580906102842),(1851,102261091418145),(1854,931005871429762087546587136056),(1856,15033565217),(1863,1288082823701569558),(1865,102264245280784),(1868,10201341985),(1876,2596448045215107215001184356548640),(1878,8486470663287348846742),(1886,1121529913314574503),(1888,1103514962096447634),(1899,9150454359204419666040),(1903,123709756670112),(1904,12953460905),(1905,231),(1906,842273747645841542),(1922,10552591510752744177686),(1923,1094495670428688586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57418a89ef0121 0x14645af4091819a 0x59c18e817109fe 0x1374116800b0322) (w 0x57403983850122 0x405c8389046a 0x8d40c88475019a 0x33403980b90712)) (q (w 0x102428c8dd28173 0x20a4069889d1016 0x8b60668073110e 0x404016802f0491) (w 0x2744685898f08de 0x17bc11885610746 0x2b2455f86830cca 0x1374005822d0a7a))) (q (q (w 0x1cc4ec82590122 0x27bc0ae8cff0172 0x1482016c0cd0002 0x4043ce853d150a) (w 0x213c32286650292 0x321c006800f06b2 0x1cc0168ca9060e 0x27bc67f80b90e2e)) (q (w 0x334000815d1526 0x9d45228c1e805b 0x52400586cb04d6 0xd644278dd30c5e) (w 0x31bc643800d001e 0xc1c6cb89ed0e62 0x27bc549802d19ea 0x33fc05c871700e6)))) (q (q (q (w 0xb6066800102ba 0x18ec048c2691929 0x1464354800b0596 0xd7c6e9812f0d9a) (w 0x18c06f82e504b2 0x2a4c1e78cf5063a 0xb403080010e2e 0x2e6066807302ba)) (q (w 0x526000820b029d 0xf3c0a480b90771 0x438b802d1526 0x2f92016c0cd02ba) (w 0x17d401640b989c6 0x54c01b402d8002 0x18bc24b84e9109e 0x11244dc867d154e))) (q (q (w 0x2fdc0058d250ef6 0xf3c2fb8a3101c6 0xe041be84510e62 0x4039825d04c2) (w 0xb41b4836b0696 0x2a0a4cb8d019a 0x1abc53183350122 0x213c09a8cd10ed6)) (q (w 0xd2c29386790a7a 0x45c68d990e62 0x334016836b06d2 0x103c04682488123) (w 0x29bc6a4800d0012 0x5240008091138a 0x334016836906d6 0x368c4d5822c8123))))) (q (q (q (q (w 0x33401683630696 0xa74066414f8292 0xe7a0a9c1670292 0xeac0ca844f1c32) (w 0x4a4515879d151a 0x27441f8821b02a6 0x1cc01b8dc3149e 0x6445c6836306d6)) (q (w 0xb419b84910bee 0x2740008149196e 0x9d406680910636 0x4a4201415d8016) (w 0x103430c85210f62 0x29c45a68117089e 0xc6c5c6834b02ba 0xb419b84910bee))) (q (q (w 0x40a48091196e 0x2c13a862f019a 0x34941d6415d8c76 0xdc2748b4d0dce) (w 0x18ec005815d029e 0x12442fb80730c5e 0x52465b802d066e 0x24418d809d0002)) (q (w 0x368c0a9414f819a 0x2e345c9800b1132 0x370c01684910cfa 0x32dc0a781fb09d2) (w 0x24419b80730292 0x32c5bd414f819a 0xc6c0a78115082a 0xdac0398091036a)))) (q (q (q (w 0x334016836306d2 0xedc5ba4091971a 0x11c408ac0370476 0x17dc0488073029f) (w 0xe2c0b38479089e 0x54e06681490002 0x17dc04880730229 0xe2c0b38479089e)) (q (w 0x45606681490002 0x20419083e70231 0x368c4d8885b16ea 0x54c5bd8115186e) (w 0x244016836300e6 0x113c5c685f70562 0x456066800108f2 0x2eaa08cc4510059))) (q (q (w 0x269c61b89b107ce 0x192c64a8679156a 0x17dc158836300e6 0xc845c6885b06fe) (w 0x17645ba817d0002 0x53c1a980cd005a 0xf540218b7502fa 0xdfc2ec87cd06a6)) (q (w 0xdac039844f022a 0x36240da8b8d005a 0x17dc0a480910232 0x116208ac0cd0002) (w 0x10c33c87c10282 0x1f34311862d1866 0xd8c1b5807306fe 0x17dc15881b5005a)))))) (q (q (q (q (q (w 0x10e5c680cd0002 0x1b2c386822f0669 0x17640b8812f02be 0x17dc158802d0696) (w 0x10c1c58167171a 0x24408c8d89022a 0x10e06681490002 0x17640b8812f0539)) (q (w 0x24408c8d8902ce 0x10c0058149019a 0x17640b882b6822b 0x6d4016834b022a) (w 0x33404881191b12 0x10e021800b0292 0x1b440314091941a 0x1cc5ab8dd3006e))) (q (q (w 0x1eb430b862f019a 0xfa42b582750e1e 0x1c4435681f50bee 0x6d420a800b14c6) (w 0x59c1a58b8d04fa 0x12b41dc800107ae 0xdac0218091079e 0x524066802d06d2)) (q (w 0x10e02183b9025e 0x186066807300c1 0x8f4227860b02c1 0x2c6928b6906da) (w 0x1b7c24e881f0c5e 0x2e3401b84e903f6 0x59c446840f0636 0x9740f68cb7025e)))) (q (q (q (w 0xda41b589ed0002 0x1cc021882100c2 0x223a031c0cd005a 0x1b3c2fb89a30b36) (w 0x4bc031880117a2 0x36240f6840f0fc2 0x27b4410825d00c2 0x40398043111a)) (q (w 0x334016836906d6 0x1f8c2cd88a48087 0x412e8cb70322 0xd7c1b4836b18de) (w 0x33401683630086 0x3b8c5bf86cf1346 0x5c40c887e302ce 0x412e8cb7031e))) (q (q (w 0xd7c1b4836b18de 0xd8c039804310fe 0x20ea030c0cd005a 0x15ac22781290c16) (w 0x18bc67883ad0a42 0x19c41cb8b1b0016 0x124404e870b03f6 0x18401b84e9022e)) (q (w 0x59c0c781910fc6 0x1cc65b831b06be 0xdac637825d114e 0x2e34158800106d2) (w 0xd8c0218ee3114a 0x10c4dd80cd005a 0xb6066802d06c6 0x274a021c0fb0651))))) (q (q (q (q (w 0x18aa030cd5b0f86 0x40431784c109d6 0x15e464e8623096a 0x4c441b4063805a) (w 0xe94031844f0a26 0x23ac48883e7020a 0xb42fa897b0ed2 0x1fdc6108b0e80c7)) (q (w 0x18c21c843d11ee 0x23ac008897b0d5a 0xb42bc890700c2 0x10dc219858a80c3) (w 0x28fc3d28a2d00c7 0x218448288eb07ce 0x24601683ab1222 0x21c02084c10615))) (q (q (w 0x2c0c3fb89e31032 0x34c447b86550872 0xd9c03680bf117e 0x2445638a4b08d2) (w 0x237408480ef0756 0x2e04486890700c2 0x2abc44a894b0692 0x13400283470696)) (q (w 0x10601685f50af2 0x59c4e582fd1dad 0x20640b4883680c3 0x1061a3804100c2) (w 0x32fc0b4827b1459 0x1860168ed7106e 0x18445f86ff12ad 0x22541a5881901be)))) (q (q (q (w 0x386c5164061805a 0x1b601686890e0a 0x92c1248089124d 0x1b6426080388123) (w 0x23740488033097a 0x92c03680d701de 0x22541a5802d142a 0xd1c1a4826900c2)) (q (w 0xd8c45f89cb155e 0xd24020898d068e 0x285459186628067 0xd2c12482331a62) (w 0x1cc45f81d10122 0x5dc50a4041805a 0x24402080890fee 0xabc03981d1117e))) (q (q (w 0x1c019834b165e 0x2372020c347005a 0x32c61885c9193a 0x2c48680410e6a) (w 0x9a44da87ad0066 0x28e44754061805a 0x1cd4065891100c2 0x2f0a030c5f50082)) (q (w 0x117463189cb010a 0x34cc30d85cf044a 0x17d4488856b07ce 0x2bbc3d68795106e) (w 0xcac46688eb136a 0x9a45948073009a 0x184019890d0016 0x94447b406d805a))))))) (q (q (q (q (q (q (w 0x186c227802d04d6 0x24442b589b50f5a 0x184594806d0bea 0x2c48682690082) (w 0x412019c02d0066 0x1bb41d786fb0792 0xf9c4a3820718c6 0x10601689b514ee)) (q (w 0x2492019c0330691 0x2e040054061805a 0x2460a0800a80db 0x2bd458686691511) (w 0x98427b409d83de 0x336016897a817f 0x142084c02d12e5 0x112c01b4051805a))) (q (q (w 0x4e40b241158176 0x4664a088a4822f 0x333401a85eb0171 0x2e618a81bb1526) (w 0xa5a0a0c46d0015 0xa1c00541498c22 0x54e312800a829f 0x2a0aec6230015)) (q (w 0x18442ba41658c4e 0x7b64c6800a832b 0xdea0fac6210015 0x184414a41fb805a) (w 0x8b6308847a8437 0x2a117c02d0aa5 0xb432e42318c76 0x8d601686588467)))) (q (q (q (w 0x2a11dc4730015 0xb430642518c3e 0x996016860684b3 0x155213ec02d0c11) (w 0xa2c0054287805a 0xa5631e800a8517 0x2a147c28f0015 0xb41bb428d851a)) (q (w 0xa76016860e852f 0x2a15bc02d1459 0x184452b430194ea 0xc2e569800a8613) (w 0x2cea190c02d1611 0x2d8c0054329805a 0xce6552800a866f 0x2a1a9c02d1655))) (q (q (w 0x2e5400543598f9a 0xdde3088bd486bf 0x2a1bdc61117e5 0xb43d2437d97f6) (w 0xe0601686b086ff 0x1a221c2c02d12b1 0xb44da4389805a 0xe8e0168b1e873f)) (q (w 0x24a21dbc02d15dd 0xb45fc43b9805a 0xf3e0168b388793 0x2e921eacac50015) (w 0x245400543d7805a 0xfc630889d087d3 0x293a1fdcb330015 0x184460b44038c22))))) (q (q (q (q (w 0x10de3e3800a882b 0x2ae2228c02d0fa5 0x28d400544598c22 0x11b63088be288d3) (w 0x2a238c02d10ed 0x30e400544739876 0x121e308885e88f7 0x2a247c02d12b9)) (q (w 0x184459444919822 0x12b657e800a893b 0x31ca25acc9b0015 0xb44b344b78c22) (w 0x1356602800a899f 0x19ea26ec02d0ec5 0x27ec00544e1805a 0x13ce6ae800a89cf))) (q (q (w 0x16d227acd5b0015 0x2c0400544f7805a 0x153e3088d748a33 0x2a2a8c6111afd) (w 0x365400545539866 0x156e01687be8aab 0x2a050c0a10015 0xb46c9455d985a)) (q (w 0x15d66e6800a8abf 0x2a2c5c02d1429 0x1b7c005458d9c8a 0x38e071800a8b2f) (w 0x2a2ccc75f0015 0xb45dc45a7970e 0x16d6016895a8b5f 0x195a2dfc02d1c91)))) (q (q (q (w 0xb472945c9805a 0x17660168b108b9b 0x14222f5c02d0f9d 0xb473e4509805a) (w 0x17be0168e5e8bdb 0x33aa2ffc02d1d51 0x3af400546078c22 0x182e3088b428c13)) (q (w 0x2a306c6110d85 0xb406e460f9242 0x184e48c800a81bb 0x226230fc02d1c95) (w 0x184431446218c22 0x189630886f28c47 0x2a17fc61105fd 0x184452e42fb85f6))) (q (q (w 0x18a63e5800a8c4f 0x2a008c0110015 0x1844597462d9e0e 0x18f656f800a8c77) (w 0x1c02320c02d0ef1 0xb430e4643805a 0x1916557800a8c3b 0x2cda325c6110f39)) (q (w 0x184439c464f8c22 0x195e0168b968cab 0x2a1d6c6110759 0x315400546599c06) (w 0x198e502800a8cbb 0xa9a335c6111855 0xb44eb42a7805a 0x19ee01686f88ceb)))))) (q (q (q (q (q (w 0x1c22344c02d146d 0xb4054468b805a 0x1a4601688848153 0x251a349c02d1785) (w 0xb408546a1805a 0x90e01682428217 0x2b6a355c02d147d 0xb452346b1805a)) (q (w 0x1b0e3088ab28d7b 0x2c72362c02d12f9 0x184449d46cb805a 0x1b7e0168b788d9f) (w 0x1672374c02d1301 0x18445b2459d8c22 0x125e30884968ddb 0x1fe016861100fd))) (q (q (w 0x1dfa297c6110a5d 0xb42de46ef805a 0x1bce4fa800a8b7b 0x2a37cc611122d) (w 0x18444f941fd83fa 0x8e611c800a8e03 0x143a10ec21d0015 0x184421f450f805a)) (q (w 0x17862f0800a887f 0x17a0d3c1a70015 0x7ac005405f8c22 0x1c0e0168bac83d7) (w 0x2ec2330c02d0cc1 0xb40864707805a 0x1c260168d9a821b 0x752033c02d00cd)))) (q (q (q (w 0x46c00541d5805a 0x124e01684928237 0x2a385c02d0f6d 0x151c005470d8e86) (w 0x148e291800a8a8f 0x1eaa360c6c10015 0xb404a470f805a 0x184431f40958c22)) (q (w 0x1a6601686988c7f 0x2a333c6110ccd 0x2b0c00544ed89da 0x1c4e3088ec08e23) (w 0x2962315c02d0c55 0xa7c005472d8c22 0x112e225800a853f 0x1c82359c6b30015))) (q (q (w 0x184408e4721805a 0x119e0168466823b 0x2a082c02d0209 0xb4055414d829a) (w 0x2ae308818c805b 0x2a0c6c41d0015 0x388c3f2400b822a 0x10762728c20822b)) (q (w 0xd3c198821f0da5 0xba417382c50d3e 0x7fa198c6af0e46 0x1ff445841ff807a) (w 0x135463844e59172 0x18460a08a3889ab 0x19ba175c2eb0e05 0x96c006466f8982))))) (q (q (q (q (w 0x11bc51c425f84be 0xedc2b58e008e73 0x42c6d585d08e77 0x22923a1c3b70f2a) (w 0x1e7a3abc8a7099e 0x63c0b847598702 0x1d8e2d68d188ebf 0x38c239bc1b30e6d)) (q (w 0x9d42ce47678882 0x10e4190459d9102 0x1dae5a9889e8643 0x316a3bcc16f1065) (w 0x2234047888902de 0x1dee41084c10a4e 0x22340478c791111 0x22045b887e08eff))) (q (q (w 0x6040c281831002 0x23c444877f02ce 0x3442047c821111a 0x5c10088910e76) (w 0x2e8c18485e315ee 0x2d4a00bc08f14da 0x13ac44481818982 0x5c440882102da)) (q (w 0x60c3c5868e8307 0x225400b888102da 0x5e04788210982 0x222427880970301) (w 0x220200bc01709d2 0x5f40bf87e115ae 0x5e00b8000811f 0x316c24782f51689)))) (q (q (q (w 0x222c44a87031cd2 0xd442608883107a 0x5f6410818510fe 0x39a424782f30ecd) (w 0x220c41e888b0e06 0x14c40c283510982 0x13c4400882110fe 0x61462d801702fa)) (q (w 0x1c0a0bec8210982 0x13ac02386ff011e 0x5f444484e90a8a 0x21fc410835106de) (w 0x614381408f802e 0x138c27788890dfe 0xd441b7888d1506 0x23c00b887f1042))) (q (q (w 0x1dec3138564811f 0x33435685a3111a 0x23c440801710fe 0x22240b78b52802f) (w 0x5e41084c1002e 0x602047c34b0b15 0x1f820bec82102de 0x178c330417f9512)) (q (w 0x26e43f084590307 0x223427e84fb1512 0x5f444483810f3e 0x3343ad8bcf1b86) (w 0x5c44380370982 0x370c2978476830b 0x220401a887f026a 0x1d6c3b48bcf030a)))))))) (q (q (q (q (q (q (q (w 0x13044468887019a 0x222400b80371042 0x13f46e1413582fa 0x61600b817d1112) (w 0x11643108af31b85 0x4d429e888d030a 0x4d600b817d1112 0x130409a86911a25)) (q (w 0xe7a00bc017006e 0x5f65e781359392 0x61640081691041 0x5bc0b5817f1111) (w 0x5fe4108185111a 0x187a0aec44f02b9 0x1a1a0c2c17f1b86 0x1c0c44b42f386ea))) (q (q (w 0x12864f284a089f7 0xb261658dfb0591 0x20da297c4c91435 0x14c641488230aae) (w 0x5a440180db1015 0x4845fb84c10a62 0x5c457d8167088e 0x25ac04b807302fe)) (q (w 0x149c4dc8af5006a 0x20ba06dc0970a7a 0x34120b4c81102d2 0x15140b480db1982) (w 0x59c57d80970a86 0x5a6382838881b7 0x14c65868167145d 0x34c4427855718dd)))) (q (q (q (w 0xd415d831d0626 0xf64051805f12d6 0x151429e85270736 0x5fc06d8167008a) (w 0x15642988b0d00e6 0x5ac3f7405f9d02 0xfca051c3751372 0x2c34051839b00be)) (q (w 0x17e06d8e810a8a 0x4c42f7834b13dd 0x6e4471830718de 0x14f40228a890376) (w 0xa0c039817f02ce 0x36c534837502da 0xda46dc404580be 0x379c4ec82fd0147))) (q (q (w 0x4c60b3816f10e2 0x59c09883f50001 0x17c06d804503de 0x15a431784f480bf) (w 0xe94447894112a2 0x36e44683e90c7a 0x36cc33f80c30d81 0x296c31785e302ca)) (q (w 0x1d9437f85ad12a2 0x36c2f984ef111e 0x14fc2a0814114fe 0x24f43b9892b111a) (w 0x5fc293822f0eea 0x30c2ae40db912a 0x4c6239810f0c52 0xd1c63685550431))))) (q (q (q (q (w 0x83417286ff1992 0x2a0c44a86791112 0x5fc26084ef09c6 0xa3c27a862f08f6) (w 0xac44468131021e 0x50428f8527151a 0x10e4583828682cb 0x14f4444416b82fe)) (q (w 0x5941f483a502d6 0x147c180852707c2 0x2fa454641658282 0x504541853b164a) (w 0xf74366416b821e 0x15d42d4888f02be 0x5fc32e88950a0a 0x11a426080d70c5e))) (q (q (w 0x4a427a83e902d6 0x51c25680f9005e 0x12fc44681310a3e 0x358c0b2402f8282) (w 0x138c279863d107e 0x43c1478141151a 0x223a07cc88d0262 0x225449e85a912a2)) (q (w 0x19743ba8575076a 0x5ac444822f13be 0x12b42798a7d0982 0x4c40a0817f028e) (w 0x149c27a862f111a 0x16a406d8164841b 0x13cc53e80310982 0x2224446855d0142)))) (q (q (q (w 0x5041ea80f90a7a 0x20fc2aa86b28063 0x4c4087828f0062 0x2222018c20d111a) (w 0x13cc260816b0642 0xf840a383a5095a 0xc4316851f005e 0x504446817f0262)) (q (w 0xbc2bc8864805f 0xc63328308805f 0x2860bf8b531111 0xa5a06dc4c715c1) (w 0x5f447140f985da 0x5ae29e89c482cb 0x23fc4e285270771 0xd44179417d8bea))) (q (q (w 0x161c2c4839b0696 0x2f3c28c88a2841b 0x160c36489cf126e 0x59428c42198b12) (w 0x1c6c14b820d1146 0x1bdc0b980e10432 0xf7c40884c105ca 0x160c1fb8de11462)) (q (w 0x6d44718c770b12 0x5f20b2c1bb0372 0x160c2c4851908ae 0x6e437b88e30002) (w 0x23fa0b9c1b50376 0x280400085f5103a 0x1bdc22b88a30746 0xe0c0da81bb0372)))))) (q (q (q (q (q (w 0x20420b9c8e302e6 0x1304275823305f2 0x15ac4a083a506f6 0xe842d68b8d11fe) (w 0x5cc0b2890718ee 0x14641cf8a77127a 0x37242c18589137e 0x3b8c0dd81b50372)) (q (w 0x35c36c8ba682cb 0x31dc1ef8e67059a 0x22340dc81bb036a 0xb945188e6682e7) (w 0x5f60dc81b50376 0x8365a584fd1bc1 0x29dc50e8ee311f5 0x23540b983a5073e))) (q (q (w 0x31dc0be81691ba2 0x241c0dc81bb036a 0x5a60b2888d041a 0xe942d483ab1b91) (w 0x160c0dd8457095e 0x6fc2c281b9036a 0x16242c184371392 0x1bdc07788e30742)) (q (w 0xe7c0da81bb0372 0x5a60b48165111a 0x27bc1a5805f0e05 0x6d463b817d138a) (w 0x40c0b281b90376 0xb94374405f82d2 0x17e0b5805e8207 0x6ec37984891c39)))) (q (q (q (w 0xbb4264845a82cb 0x5ae07f866682d3 0x1d9c27b417381ba 0x30344d08d0882fb) (w 0x6e40dd81b518ee 0x18dc334805f11de 0x156c097882e80bf 0x5944f782750696)) (q (w 0x1cc18388a3111a 0x6d40dd81b900be 0x26ca0b2ca8900bf 0x1d5406641b589b6) (w 0x6ee17282da8373 0x2106ce3f0521 0x8b400842198492 0xaee02f89b88507))) (q (q (w 0x2aaa166c05f13bd 0x17c54142f380be 0x3e02f800e8603 0x22006c05f0019) (w 0x17c271400980be 0xc8602f85948613 0x11b21b4c05f07f5 0x17c529437580be)) (q (w 0xe6e02f8cc08707 0x35a21d0c05f1a8d 0x17c53f43b980be 0xf7602f855c87ab) (w 0x383a1efc05f1841 0x17c53743e980be 0x1de02f807687e7 0x14e21fac05f0f51))))) (q (q (q (q (w 0x17c18b43fb80be 0x3c602f80f0862f 0x39ca236c05f1a09 0x17c126447380be) (w 0x11ee02f8d48849b 0x178224bc05f092d 0x17c0f544ad80be 0x12fe02f865a83d7)) (q (w 0xab226dc05f0a8d 0x17c20742ad80be 0x107602f841c881f 0xbea0a6c05f0299) (w 0x17c12f42fb80be 0x17e02f813084bf 0xe2c1c3825d0145 0x113c51c40a399ea))) (q (q (w 0x97609781d48263 0x276418a831b1b71 0x32cc52643158146 0x4340398889031a) (w 0xc6e18a80730626 0xc6e18d89d91b71 0xbc21c3c097056d 0x23041c3807b0832)) (q (w 0x25d41348275113e 0x6c418a8389021a 0x203406f81f903e6 0x1cc444831b0632) (w 0x23c44d681528363 0x17dc2bc893d04d2 0xc640d8839f021a 0x23dc03982e50636)))) (q (q (q (w 0x99a051c0a3062a 0x20aa086c7eb0102 0x59c039818b04ba 0x17ac6a98ddc82a7) (w 0x33435681530fd6 0x1cc0b38889113e 0x203406f82b682a7 0x1cc44480a302ce)) (q (w 0x23da0d8c7eb0102 0x13c4397862b0c62 0xf741f283a90982 0x4ac086841f0382) (w 0x1d1c06b80eb0252 0x3342f585af0d5a 0x2040d8882b03ae 0x231442887eb030e))) (q (q (w 0x28c0b3888911da 0x1cc2fb88f111e6 0x186c13489f6821b 0x12743a28a39089e) (w 0xe7c3d680a302a6 0x18420d8c0730bee 0x6c408d83dd0ade 0x59c0ea8129144a)) (q (w 0x62c03981530af2 0x54c01a80a3021a 0x2e7423140a38146 0x1a440dc847f016a) (w 0xf5c02980850756 0x149c27640b5856e 0xee40a8410d8982 0x23220a9c1b7060a))))))) (q (q (q (q (q (q (w 0x164421385fb0bea 0xedc53b89a30f2a 0xe4c1c7838d073e 0x21ac2fb88c710d6) (w 0x6de29f83208363 0xfca0eac0351165 0x5820ebc153039a 0x357a09ec083027a)) (q (w 0x1a8206cc1b101b2 0x2d320f9c5c71522 0x37c1eb425d8736 0x7340044267901a) (w 0xbc621f88ae839b 0x1fc212dc25b1979 0x5dc32b431597e2 0x113c25d417784aa))) (q (q (w 0xc662c8861b074a 0x147a18dc431050d 0x86a190c4650f0a 0x11a432c43879c7e) (w 0x6c41b9817c871b 0xdce56b830082fb 0x178c33b8aad1625 0x54e0a981cc871f)) (q (w 0x1c9a0e6c5dd06ed 0x143428980531802 0x13342628ae10abe 0x21521c9c1b108ae) (w 0xee60cc819f1cc6 0x31205fc18b017d 0x1ab421a813d0132 0x6c4066848f18b6)))) (q (q (q (w 0x3141e081048317 0x37e221fc1b10a96 0xe8465a44638502 0x30404840098012) (w 0x1b2c211848e8183 0xeac60084f688d3 0x1b9437e81c70862 0x21423486a30d4a)) (q (w 0x1d1c1eb82b70276 0x3720e3c1b1019a 0x1592014c9dd0052 0x1122236c46d0a8a) (w 0x2a9c69282950736 0x13f418e85730ace 0x6c4001418f831e 0xa560d886a28007))) (q (q (w 0x17a223fc1b10d49 0x6c460944bb8362 0x13be0d886fa89c7 0x212a282c1b10e55) (w 0x6c4397450d8362 0xe560d883948a33 0x1a6a298c1b10d2d 0x6c460145398362)) (q (w 0x14fe0d887968a77 0x318a2a1c1b110cd 0x6c409545458362 0x2660d880988257) (w 0x38f2027c1b1009d 0x6c40a145478362 0x152e0d88d768287 0x134a2aac1b10bfd))))) (q (q (q (q (w 0x6c433d44d38362 0x15660d886d68aaf 0x1c20c4c1b10311 0x6c426f40718362) (w 0x15760d886fc89bf 0x90a2b4c1b10f35 0x6c436f42438362 0x19e0d880668adf)) (q (w 0x1022b9c1b10d31 0x6c406240418362 0xace0d882b2818b 0x2d2028c1b100a1) (w 0x135400040b58362 0xc615c80308363 0x168a141c2831905 0x1cc14f42b980e6))) (q (q (w 0x90e0b78242853f 0xcca26ac12f0bb1 0xcce33884630b56 0x300426384c309c5) (w 0xedc4d184f7129e 0x147a2bac3810ee6 0x14c428645798282 0x161608d805e8b07)) (q (w 0x2872044c0890001 0x15122c3ca1b0e4a 0x34cc2e78225844a 0x7d432f458987ce) (w 0x84c00041f58562 0x7460e880008427 0x18722cacc010ab9 0x162c3cf81e9069a)))) (q (q (q (w 0x7a61c081090cae 0x1b242d1c773164d 0x1f92234c46902c6 0x152a2d4c8b90b36) (w 0x152e24d83ab13aa 0x2544607862f02b9 0x17861f58b9882bb 0x18d4068826f0555)) (q (w 0xe5435b834d05ea 0x3460e286e30a72 0x9be2ad82c507ad 0x1a7a155c05506c1) (w 0x59c54f42c58a62 0x17a60bd8896872b 0x25a22f5c3ab0abd 0x7ec59382a30796))) (q (q (w 0xa8e38d87730da6 0x15c22a84d70b05 0x38ec117828707fa 0x1da44d081610ea6) (w 0x11fa117c52d0d5a 0xadc1eb80850272 0x20f4445857301b2 0xa1e06686ad027a)) (q (w 0x10c421483ff09ed 0x14c21e5c0cd0e8e 0xadc1eb80850272 0x334356813d01b2) (w 0x96411582a287fb 0xebc21643ff853a 0x4fc44b442d810a 0x14c4062452d9162)))))) (q (q (q (q (q (w 0x10a400e83c10b07 0x4f409c850b084e 0x142e29c86ba8273 0x4f44c38937010a) (w 0x62c268850c8be7 0x334356813d0132 0x5d60ba88188bef 0x9d42f783790651)) (q (w 0xde66f380008653 0x28a2fdc0471019 0xaec2b145ff8bea 0x11b422284470602) (w 0x17fc57d830182ce 0xdcc2b144459d32 0x1116222800086e7 0x111427580450ac5))) (q (q (w 0x5342b1404582ce 0x111402284eb0ace 0x3b8c078404582ce 0x1be03784eb0ac6) (w 0x1112043c0870001 0x36e2078c16717da 0x20a6c73102de 0x59c1bc44458146)) (q (w 0x114078814c86f3 0x5363bc88f281e3 0xe541bc836b01e1 0xdae2788da081e3) (w 0x1147408a3b01e1 0x3c61f788f0808b 0x7ba1bcc5e9113d 0x3241164395808a)))) (q (q (q (w 0x17a6353851887df 0xc4433885a1090d 0xe5207dc0fb17fa 0x1160228b0d0602) (w 0x308a180c49d0001 0x11433884c116a6 0x13c42cb439585ca 0x7dc239449d863a)) (q (w 0x2f941b18cc90caa 0x13c41f6831d00e6 0x35c78241f7893a 0x9d4377844f0972) (w 0x33435681f7114e 0xc74368862f093a 0x1cc448877909e2 0x82614a820883ef))) (q (q (w 0x19d42f7805506aa 0x21f409780eb01ce 0x216445388331d1e 0x25d403988910ef2) (w 0xc4c09143558712 0x26c0ca84bd004e 0x32246468ddb0e9e 0x27dc1508069028a)) (q (w 0x7dc13483631b62 0x113c377402786aa 0x32246ed862f0972 0xd8c6d889f700d2) (w 0x19ac5b784b880d3 0x106c361409b8ee2 0x1a404d8db314da 0xd54013807306c6))))) (q (q (q (q (w 0x1de45a9402783ee 0x9e01384c100d3 0x134421c84bb1a11 0x1e7c2aa809b89ae) (w 0x1de447e83810ee6 0x7dc01389091222 0x187c32085f6804f 0x9a091c3810ee6)) (q (w 0x17dc1eb40279dc6 0x3bc3bc83d683ef 0x1cc448802711b2 0xa8409788328543) (w 0x9e0138035114e 0x40400280250825 0x11bc48d83a5097a 0x984290851f07c2))) (q (q (w 0xf5c03d87f30252 0x149c06f8991192e 0x33427b86ad0e8e 0x1cc44887790872) (w 0x20542a48a290982 0x2142a14025804e 0x9601280688203 0x15cc27b83fd0189)) (q (w 0x1de447e88590872 0x9c40a84d911ce 0x96000802500d2 0x9e293862f0d01) (w 0x250c626858f0ad9 0x1e0c2a3852b06b6 0x6a435387290a0a 0xb2c60e861880d3)))) (q (q (q (w 0x8d40f3806904da 0x1ef447e8859004e 0x1c141d18a450702 0x134426b84c10712) (w 0x89c1a584c911b2 0x1a63028234804f 0x13dc034863302f9 0x22ec2498703004e)) (q (w 0x23f442c802509a2 0xe043de871b0582 0x7426740278c9a 0x16c35040698036) (w 0x9d4167405980b2 0x3a4252853a818b 0x79e105800082fb 0xb32105c2e50e05))) (q (q (w 0x89e27686630b76 0x9b629686431161 0xa8642680b511c9 0x1b4a0bac17511ed) (w 0x73c1eb4313869e 0x11a44784355910e 0x94479435b8d22 0x58402d85ea804b)) (q (w 0x10d460783910106 0x25d44e489a31802 0xedc62d848f01da 0xeac3488389073e) (w 0x104e125865687fb 0x31220dc94511bd 0x300429f40c581de 0x10d668484390756))))))))) (q (q (q (q (q (q (q (q (w 0x1cd410881470065 0x3bc41e83fc8423 0xe42234c0ef1116 0xeac04281b91802) (w 0x1dcc43089051a12 0x132406687470702 0xadc1eb8053098e 0x5f42ca8d0880a7)) (q (w 0x241421c84a502fb 0xe043b9805310c2 0x14e26480cd0e8e 0x25631782690129) (w 0x14321adc46906b5 0x2142c885310afa 0x27541f585db0ad6 0x2c6421c84351802))) (q (q (w 0xfae1dc8d090756 0x142220c441091d 0x27840504051887a 0x11be5ab847688d3) (w 0x2252239c4c90aa9 0x11de447888b0aaa 0x345a249c4390d55 0x95408a449d81de)) (q (w 0x243208ac6d3052e 0xb22252c861016a 0x172448242c98dba 0x208412188868a57) (w 0x14fe445883d10fe 0x108627b84210a21 0x17da29fc53f1111 0x2284455887f162a)))) (q (q (q (w 0x15b606689a10c82 0x14c22c7c099087d 0x224428683e70e42 0x334356813d1116) (w 0x9ec0b281708b2b 0x1e2c15345a1912a 0x16ee11e882102ca 0x279a2e4c1650fc5)) (q (w 0xa54054869d069e 0x26434f40a98a62 0xd3402a82530bb7 0x1c4384861f069e) (w 0x225413a855b079e 0x17fe09f890510c2 0x48e09184d70315 0x62e0b2817109fd))) (q (q (w 0xa72091c1230c3d 0x3002151c4390546 0xd4425e88c3074a 0x135c26880bb01ae) (w 0x147438187470982 0x3345a9816909ee 0x70227fc2ed113a 0x123c4ba87470982)) (q (w 0xa8a302c389019a 0x2142ac42a38f3e 0xadc12782530106 0xc4c151461980e2) (w 0x199c00042a38e36 0x18760b287da8627 0x227a313c1650fc9 0x2dda314c8ab1c6e))))) (q (q (q (q (w 0x22ac44a883704ea 0x10ee21d86048c57 0x18162a383571669 0x18d62be857f1625) (w 0x21f457c80830131 0xa9a31bc4e30a1a 0x1c6c097835104de 0x3ac0b1426f8702)) (q (w 0xf5c09486bc8c7b 0xadc08083d68c87 0x3ac073847e8203 0x2e4476f465b8202) (w 0x1a5224bc53d092e 0x2ea32fc88102e2 0x2be441246618af2 0x227473a889e8cc7))) (q (q (w 0x19a638788de8ccb 0x19de473874911e5 0xe0438d881d0bbd 0xbfa2efc0cd0ed2) (w 0xb9400086670f5e 0x12e422786770bbe 0x1994356851b01ae 0x1e322efc0cd0ed2)) (q (w 0x1a3233bc8df1b5a 0x1a56000867b82d6 0x48a26ac35109a9 0x9bc0cd8829105a) (w 0x1994250862b0cea 0xe0438d82c10812 0xe2435780cd0ed2 0x14142a3831a8943)))) (q (q (q (w 0xc6e1ab81a90d4e 0x21abc1550001 0x199c06e45059c32 0x24e444a800101ae) (w 0x119a315c0cd0d5a 0x282332c0bb0872 0x19ec447888b0136 0x1dcc31580010cca)) (q (w 0x26e77183810f3e 0x1a7a2ffc5ff11d5 0x19d2027c04f0c6a 0x77c027816119f2) (w 0xd3c0df8199003e 0x1bd4125851d069a 0x17fc69c82ed01f2 0x26c16082750002))) (q (q (w 0x1ab41c0879f0e36 0x7e1cf86a9019a 0x1ebc0df82e50b0d 0x5ac53982ff0c4a) (w 0x303c1d58392809f 0xd8204dc0e908ae 0x34e4319821f13fa 0x13c44481f10cea)) (q (w 0x21406b809b0176 0x1c2430f813d0002 0x214447688f711e2 0x1c6c00f88df0836) (w 0x1d1c35683810f7a 0x1aa406687690eb6 0x7e771839f14ee 0x94c075834d1bfd)))))) (q (q (q (q (q (w 0x186407c86f5049e 0x215444782751a72 0x1aa41c0871b11f2 0x134425d409b873e) (w 0x10e45a98d09162a 0x5ac4d943618c6a 0x1a5433244bb9306 0x147677182c10c56)) (q (w 0x21fa2c3c5ff1155 0x402250cb8d0942 0x143428c80d10132 0x17842c8840b075e) (w 0x15ac0cc824f04a6 0x1d8c34584d10b5a 0x10e45a98d090136 0x2c54250801f0c6a))) (q (q (w 0x1e7c3b9851d0b0e 0x1e4c1cf8a770702 0x143200fcee312fe 0x102c390853108aa) (w 0x36b42f0881d0752 0x237c06687690cd2 0x84476885111e6 0x23dc47889410ec6)) (q (w 0x1d1420d88f3113e 0x1e4c1cf8a77003e 0x7e7718b8d12fe 0x40b980530175) (w 0x192a0b9c90d0072 0x5cc000867b1a1e 0x2e3406e8005000e 0x138a0b9c01f1dc6)))) (q (q (q (w 0x16cc268824f0636 0x2c542058d3901f2 0xb44314887f0ed6 0x210445588a7114a) (w 0xe043b9871b1142 0x1dba18dc39f14ee 0x178420585350cb6 0x15ac684848504de)) (q (w 0x24344888039112a 0x11561c0877310c2 0x93c129802101a1 0x4244a085e10816) (w 0x1d8c58a84391a12 0x1dcc448888b06da 0x16b449187930702 0xc62068c39f14ee))) (q (q (w 0x35c26080270ad6 0x5a4165845b0176 0x16b4068827505da 0x5cc18d84550136) (w 0xe7c3d68a770d52 0x3b8c5c6897f0f26 0x55200fc01f0a0e 0xa742ea80278496)) (q (w 0x1e7c21184250002 0x6fc068c07b0702 0x25043b1893102c2 0x227c47b88f11c22) (w 0x1e4c00f874511e6 0xe7c4bf86ad14ee 0x7e7718b8d019a 0x4a409f826b11d5))))) (q (q (q (q (w 0x113c13c82710aae 0x218448284dd0c2e 0x17420aac39f0f5a 0xa520b9c2030452) (w 0x584350801900ae 0x9e4197832d07ae 0x1a9c0d487b904e6 0x334356834d069e)) (q (w 0x155a0d4c39f0f5a 0x1ee4139827903c6 0x162c0aa82a5166a 0x2184482820f0352) (w 0x15ac1cf87ad14ee 0x195c12981a882ab 0x24442b581550e06 0x218448688ab171a))) (q (q (w 0x55600f8ee3120a 0x9aa14ac1711b19 0x8ac20342a5889e 0xbdc1b8844d053a) (w 0x992115c5ad05ea 0x1a9c33f85e30ad2 0x94c31786330c62 0x8ac32b85ed049e)) (q (w 0xe043de879f0696 0x5542d688411142 0x8ae2e38ee3114a 0x162c08982550b91) (w 0x179c6c041138e06 0xbd417b8371089a 0x22841c0879f05da 0x71214ec1131082)))) (q (q (q (w 0x2b24371889d0316 0x18bc31987e30d6e 0x17b40bb824f04a6 0x464010829d0cae) (w 0x8ac45382d10ec6 0x210445281130696 0x1ef40aa801f1142 0x29dc06686ad0702)) (q (w 0x187208ccee3073e 0xaac43e418b82ee 0x8ae06686ad09aa 0x82214ec2550c39) (w 0x87c02a801904f2 0x2be443e8b770336 0x1abc06686ad09aa 0x845dd42098712))) (q (q (w 0xb2e35b89410557 0x206c416856b0ec6 0xe7c53b8a171066 0xd341a882f705da) (w 0xaac2c8431b869e 0x94c3b1856b0d6e 0x20cc40d882d0b5a 0x29dc3548295142e)) (q (w 0xd3c1a68351073e 0x286a14ac31b0cae 0x62c14a42ab8982 0xb2a0c5c3510636) (w 0x204c2b5876302e6 0x5ce40a880f0ff6 0x155c0df876311f1 0x1ec13c80010492))))))) (q (q (q (q (q (q (w 0x2ddc104819b0402 0xa7409784d510fa 0xe7c53b80cd0d5a 0xbdc17a83890d5e) (w 0x5cc2c5824b0e06 0x3e417a82f905ee 0x2e340c587030b16 0x1c6c0aa801f0232)) (q (w 0x1e4c1cf8a770702 0x99200fcee312fe 0x158208cc1570bca 0x18bc260867d0e16) (w 0x24f4519894d0466 0x16b414b871d0e3e 0x55e27580ba82ab 0x155a0b9c9970d05))) (q (q (w 0xf5c2ad80af04e2 0x82609788248317 0x19ec4404233912e 0x21cc58a85f70002) (w 0xe043b988b5108a 0x25fc3c988bb0232 0x16b454883810f3e 0x18dc44042799172)) (q (w 0x2c54000867b09a2 0x21144398b531a12 0x1dcc13c8897116a 0x1e7c4bf87930232) (w 0x22e42d686530702 0x8cc1eb839f14ee 0x3343568a911176 0x1cec125835684f3)))) (q (q (q (w 0x5c42ca4295889a 0x40b28481009e 0xb5435c83a919a2 0x4643b4884510e6) (w 0xe043cf897f0f26 0x22e42d685930042 0x35c066839f14ee 0x2a4445d823307ae)) (q (w 0x83c11a404f9162 0x19f41a5862f0316 0x13c283853d02e6 0x9e445982950bc6) (w 0x6fc119816100f6 0x2a4445d86530b26 0x1ef43568a77171a 0x3341cf85ad0f3e))) (q (q (w 0x225c45a88450702 0x3b8c00f88b9117e 0x10e409c8d08803f 0x1a0c0498680809f) (w 0x9e608981738696 0x15e414ac5271a11 0x15242aa8a510597 0x2b2218dc8ab1142)) (q (w 0x44c1a586830126 0x1ef418d889f0a7a 0x22941c087730f3e 0x24e00f8ee31156) (w 0x20aa089c26b1055 0x1dcc165431b8a7a 0xb5c23b42cb8702 0x122c1c282e50002))))) (q (q (q (q (w 0x113c25483bf09c6 0x101406b80ef0a3e 0x1ac429586bd0a4e 0xb2c05d84c908ce) (w 0x1ef43b9812f0a0e 0x78c066875b0702 0x7c20481290126 0x13843ed42cb9dc6)) (q (w 0x1fe42d68165053a 0x1e7c097882b1456 0x2ec3018ee30702 0x44c227801f0282) (w 0x3343ad8129025e 0x4a404981e30596 0x3fc34640938812 0x78e2088b928227))) (q (q (w 0x327a165c2e5052d 0xd840e9803b1bae 0x22ac34684390d12 0x9e444f403b914a) (w 0x20ec00087e30076 0x1e7c3b988a50022 0x35c3a383810f7a 0x1ab40b0807b07ae)) (q (w 0x9e6455889d019a 0xec1abc165113d 0x1ec41d80010fc6 0x1dcc13c8dc102c2) (w 0x1d1c35683810f3e 0x22741eb80d7019a 0x93c15485148077 0x13ec50d85ed04a6)))) (q (q (q (w 0xec43f823f1a72 0x24c00f83810f7a 0x229445588411142 0x17d405b403b9dc6) (w 0xf8c2ae40b78002 0x247423f88f70072 0x9ec1d5808302ca 0x20644758861120a)) (q (w 0x1d1c00c80e101d2 0x2ec06683d70e12 0x2de475890d016e 0x20c129824f0ab1) (w 0x264198407180e2 0xf5c1c4817700fa 0x1c24075807082ef 0x2dc44a83d704f3))) (q (q (w 0x3b8c482886111d6 0x1fc205bc03b0126 0xcc6478881302ca 0xdc644387dd1121) (w 0x142a03ec07d0151 0x2a6390844f1292 0x9a432b8027079d 0xb5c0e98ca705ca)) (q (w 0x40c0aa40278d1a 0x1e7c131831502e6 0x33435683810f7a 0xf9c054881c82ab) (w 0x127c47988df10a2 0x2a606b80cd0ed2 0x158417c84c10d1d 0x2a40b2839b0bf6)))))) (q (q (q (q (q (w 0x64008808302aa 0x1ec01382b106fa 0x35c06686ad02c2 0x7c160800107ae) (w 0xec05b8b8d1dc6 0xb9434740278126 0x132468482d70a4e 0x572054c3810ee6)) (q (w 0x237c40e81558946 0x74e15888f311e2 0xeac17b81c51439 0x14e43718331129a) (w 0x3b8c1dc883b0106 0x29dc1c087bd0582 0x3a407680e1073e 0x334356816107ae))) (q (q (w 0x74c1ac84370c5e 0x2e3415880010152 0x1ef43ad876901ae 0x2ec1c080cd07ae) (w 0x2dc00f8ee3004e 0x2392013c0930076 0x18d442a888f0246 0xe043cf877306c2)) (q (w 0x74e2dd88888247 0x1e7c41d81730661 0x37c06686ad0f7a 0xe0438d80f907ae) (w 0xe0438d801103a6 0x5ce06686ad02c2 0x5cc05d8b5703a5 0x1ab40b083810e36)))) (q (q (q (w 0x10e427f4173819a 0xdc40668769103a 0x1da40488553089e 0xac41eb80cd01ae) (w 0x2d5c23441d38b8e 0x152409181d30176 0x9c06686ad02e6 0xec05b801f1dc6)) (q (w 0x5dc19840278126 0x23e442a888f01be 0x334356816107ae 0x2de0b286fe8077) (w 0x3ab426082e51435 0xd5a091c1410e22 0x48c05d8dc10152 0x22ac04080010fc6))) (q (q (w 0x1ab40b080d7114a 0x24c77180cd07ae 0x156a0b9c01f004e 0x43c5928269156e) (w 0xb345c682b107f2 0x504565838300d6 0x1ae1eb80d707ba 0xe42ae83e51631)) (q (w 0x20c0b2847f11ee 0x2434488827b1032 0x6920bbc90510c2 0x14620e9c2930b86) (w 0x109c3f987ed07ca 0x13142b0842f0736 0xeac60784c1099a 0x20ec041833108fe))))) (q (q (q (q (w 0x2131c1610772 0x94c08440a98152 0x131437181c50ad2 0x57423f8539143a) (w 0x24c442880830756 0x42616088ed11e2 0x20ec13181550661 0x3a407081610032)) (q (w 0x4241ac853d0562 0x2e3415881770152 0x1d6c3a383810f7a 0x6406b839f14ee) (w 0x38406686ad02c2 0xf5c03580bb01d2 0x24c00f8ee302e6 0xaac388406b804e))) (q (q (w 0x21fc11f80ef0176 0x7c77188ab114a 0x9bc41b40a981ae 0xb340f24109912a) (w 0x5041ee8acb0182 0x22240b287e08183 0x222c41e847300fa 0x370c5ab83b101d2)) (q (w 0x2a408480c10176 0xe0438d801f004e 0x1ab40b0801901ae 0x3b8c03583d7019a) (w 0x149c0d340278126 0x1ae5938d090982 0x108203ec1030e05 0x24e38480cd0ed2)))) (q (q (q (w 0x20c58a80b10b05 0x22d442286b90126 0x22c430f87090032 0x3343b483810ee6) (w 0x2e3444b852d117e 0xf7c4024093804e 0x1d4423080e10153 0x2c4240852708fe)) (q (w 0xb5435c8cd10106 0x6445d852d108a 0x225c458861f0e12 0x24c45980cd0ed2) (w 0x24e013801f171a 0x22d438884c10aa9 0x30423980ba8183 0x8cc1eb80d7116a))) (q (q (w 0x7c04988b9117e 0x48a060cee3004e 0x17c10483d701ae 0x1f92081c8b9112e) (w 0x2014104883b083a 0x40c05d80b501c2 0x141c45c8897108a 0x30445980cd0d5a)) (q (w 0x22fc0498b8d0562 0x7e771801f004e 0x45c24d80ed0725 0x1d1c35684510756) (w 0x9e06687690eb6 0x1bac27784cd0791 0x992049c5370eda 0x24c060c5e5080a)))))))) (q (q (q (q (q (q (w 0x1e7c28985110902 0x3343b483810f7a 0x1f8c0b288028127 0x7e04e801e81db) (w 0x194a081c0c10a31 0xf2c29a41099522 0x12140ad81238ede 0x123c27b86190cb6)) (q (w 0x4ec09f884d11c2 0x18d209dc7a30bae 0x94c0fd41558eb2 0x21431e415d85d2) (w 0x199c69080ba82e7 0x3f607e809082ef 0xebc390813d0a61 0x13dc1f386ad087e))) (q (q (w 0x229c066848f020a 0x228442088a50872 0x207447e8572820b 0x29c22785f308fe) (w 0x20c3b082ff14e6 0x1da43c980d70032 0x25fc30f87090d5a 0x414160849f019a)) (q (w 0x3b8c5c6800102d6 0x11fc2ae8b52834f 0x173402b801901d2 0x4fc2b8861f0e12) (w 0x18fc2658b8d020a 0x3341cf87690f5a 0x3b8c0d380bb08ae 0x2ec26383ea834f)))) (q (q (q (w 0x29dc5c685df038b 0x130424287470eb6 0x13dc066839f0ee6 0x239421c8381091e) (w 0xb820d3cee3034e 0x197418781c90962 0x440e4c4ed03d6 0x1aac00080bb03cb)) (q (w 0x7f44528439114e 0x7f40e441eb8562 0x72600080110562 0x16fc293838d09d9) (w 0xac40f581c90176 0x69c00f8ee3171a 0x7265c681c883d7 0x14ec2a34209803e))) (q (q (w 0x3a42ba8747098e 0xeac0668b5309ee 0x10e410480bb0542 0x7ac472884d11c2) (w 0x20720d3cee3034e 0x35c000867702ee 0x227c06683d70ed2 0x5de479841b11be)) (q (w 0x18a0f2c1fd03c9 0x17ac355837f0106 0x40f280bb0756 0xac44798dad02ee) (w 0x214447688df171a 0x3b8c00f81a711e2 0x5641de83ac80c7 0x37c0bbc4b909be))))) (q (q (q (q (w 0x12141eb80bb01ae 0x19046848b570982 0x227443f876b009e 0x1dcc32688a11082) (w 0x3343a386ad0702 0x29c1de8ae0834f 0x8b41d684270996 0x12f425c83a5089e)) (q (w 0x5545a984c102b2 0x1d1c21085290872 0xe7c3d680cd0ed2 0x6406b801f027e) (w 0x5820f2c61f0e12 0x221c0b980710276 0x1ab442688e10872 0x132c06d413b819a))) (q (q (w 0x1e345a984c301d2 0x6405d863f08ae 0x187c384813f03ca 0x1da43d681a70276) (w 0x3b8c00f80cd073e 0x43427b40db80c6 0x36c086c43916a6 0x9e430f40db803e)) (q (w 0x214447688df1112 0x18e03180db113e 0xff206dc369044d 0x2cc23f413b8aba) (w 0x58c1eb80851072 0xb4420584d301b2 0x1342fa84d9114e 0x5ac07d88431006)))) (q (q (q (w 0x13dc42088a11306 0x1ab421c848f0982 0x7141cf87ad019a 0x1d1c3ad8a770f26) (w 0x25fc00084850ee6 0x123c1c080cd073e 0x7c452843909ee 0xc3c305404d8a0e)) (q (w 0x2cd42dc81028167 0x17d423884d91212 0x93c00080fb1026 0x3424260848504a6) (w 0x23e442a8b530546 0x1dcc38d89830c9a 0x20ca07dc3810f3e 0x1c0c197861b0ad6))) (q (q (w 0x29cc303844f05ca 0xadc0b0887d01ae 0xe7c3d680cd0d5a 0xa52081c5f502d6) (w 0x12a0d3c3810ee6 0x15ac3f9825f032e 0x297c227862f09ba 0x12e2fa800d0b86)) (q (w 0x68417284130491 0x69c0258c090346 0x52466d810300f6 0x3ec21d89830e6e) (w 0x5ac0318ee3009a 0x12e000801f0166 0x3343a381bd056d 0xfc41cb85c4809b)))))) (q (q (q (q (q (w 0xc442fa81590ce2 0x3424260875d0a4e 0x3ee1c0877316a6 0x10e431a80670ae9) (w 0xeac1c0879f0ee6 0x134042808308fe 0x3343ad83ab13aa 0x405980fa809b)) (q (w 0xe7c53b83b9009a 0x141c00f804b0176 0xb72025cee300c6 0x186c134832f0416) (w 0x58406b8a73089e 0x1eb406686ad056e 0x13cc0e940fb873e 0x1ac26085270562))) (q (q (w 0x1ae0a08b531a12 0xeac05a817d16a5 0x1dcc45088a50872 0xee406687470702) (w 0x432081c39f14ee 0xe9a025c01f0096 0x5f60a0823106d2 0x97c03a8cdb04ad)) (q (w 0x260c39b8db90292 0x2043f5807b0166 0x12ec2fa874501f6 0x227c031800102d6) (w 0x1d6025801f1dc6 0x1f42c885b10351 0x17d470888f30e8a 0xeac1cf8a770c9a)))) (q (q (q (w 0x214447888ed0002 0x7c77180750176 0x5f203ac04b113e 0x182417040b39dc6) (w 0x35c070880d0622 0x23c405980bb016a 0x12c42880751dc6 0x12e0318507003e)) (q (w 0x11fc1c8843100cd 0x27540dc80830a96 0x2d445ab8173098e 0x21fc1ad83ab01de) (w 0x1dcc4508841114a 0x3343ad86ad0702 0x71c2bd827280cf 0x4dc0f082e70f72))) (q (q (w 0x2d5c06287d10202 0x334356827501de 0x1d61cf87ad0d52 0xe043cf83ff0b15) (w 0x1c42a181608167 0x3ee06686ad02e6 0x2a5c0a4c44f08f9 0x36408041a7968e)) (q (w 0x69c1de851909be 0x22441b6840b0bc2 0x342400084850bea 0x21fc41e80170142) (w 0xe043b9864d1116 0x36624f839f0f5a 0x138c26f812b1615 0x102c0d383bd0a32))))) (q (q (w 0x12142fa88a705a2 0x5cc2608d090002 0x193445088410ed6 0x1ab41c087730a0e) (w 0x127c1cf87ad019a 0x3b8c4bf879301b2 0x40600f80630096 0x31342c985ab0729)) (w 0x1aa40cc819f10aa 0xdec39f14ee 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,174),(1,1805962143481282566),(4,6899906536868590977159),(5,1017933376915390550),(6,98967590600843),(7,98967590600851),(8,121510666362994),(10,15503646784),(11,119309226369078),(15,16644571322),(17,9150684067524829995160),(18,128657894416490),(19,36574249258405229039902754),(20,55314924076473582839971937),(21,123707608981677),(22,2089335806503787954629580826001414),(23,986406528108871734),(24,134704738541683),(25,74961887160650264221007992),(26,14362878139),(27,14362787926),(28,1117015860943978528),(29,569507427959635564420109959194),(31,75263602025642968384438417),(32,145657968881091017273216736967960660426762),(33,614083246332735893521032347799),(34,1761313),(35,123709487775768),(36,4381532852081048213366829793575056),(37,8265006138417197096992),(38,284757342454566262027281776672),(39,58492806847475847261495218802224529435),(40,27204040967563845791121425),(41,74957644031168055935164448),(44,58830448975883),(46,1121499123834839191),(47,8338914727845095194738),(48,1946370065),(49,8265123235306244939808),(50,6494024117452704669832),(51,38219848599136254302301379007441485856),(52,517972787932028935),(53,871579308972177813183197356064),(54,842266599142613106),(55,8302003213202793635985),(56,247607655078608310074991566854),(57,1581239),(58,2434173907966897240226894964867104),(59,616559730283776518244101374091),(62,6751801097942783492122),(63,70730646958599258543751206),(67,9731956875),(68,9731956871),(69,886440030163260558108099764314),(71,103908211294240),(72,1035946121862733938),(73,164715609259149500713049958810401129070618),(74,74055340563570306096980055),(75,15033630753),(76,1751930493898776586),(77,569507428660697427955360948256),(78,1572897),(80,123157516845110),(81,1053965471060451424),(82,123708011618457),(84,8302025730650167312408),(85,9150639006239251857523),(89,297136440615920113026936881184),(90,34458186293667913147875350),(91,9150598476041427230777),(92,136902151200949),(93,14362820694),(94,202317119365137),(95,1121502421832638609),(96,1657383493724512333),(98,11437499287489785290790),(102,428),(103,11585073224685896048666),(104,109413911476098753192583183),(105,981884784526180375),(108,492770244188396571565620423227072903036960),(109,1121523315506864242),(110,1117019163707097185),(113,1121522763401928818),(114,134156123603121),(118,1013412174632255504),(120,1035951072483262497),(122,64986515114354248252702858),(124,11806461178467179749408),(125,123616354697176990087397408),(126,1035946124077326450),(128,4543792123470168936747299074687008),(129,569508637328181554163715883040),(130,70730646787452576226295840),(131,129754922918058),(132,886435798775146764197513707584),(133,59380809293866),(134,136896848863264),(135,1017933926738837618),(136,13208413755560050876503),(137,8486470648441726771297),(138,792356585627828941550120304672),(139,12766687287315840819219),(140,13578434000146190319693),(141,1017931725836279922),(142,1013412732241027187),(143,63173790476717909743943826),(144,1013428676904624273),(145,1010188391939495726933248016398),(146,65289816399337291370348680),(147,12953460909),(149,1841990941238583302),(150,1117015865776078881),(152,1053962719663833171),(153,282280555275775397087943393303),(154,343),(156,454664764135704246773196207125195944886299),(157,8275507875632446811222146193571872),(158,157236269940747),(160,120410953375858),(161,222846737750257574251306500102),(164,1666466566462398562),(166,128657893703713),(167,102816485367922),(168,1121499123901980838),(169,1121499123834781831),(170,827489),(171,1013429225653477462),(172,136904634466517),(174,1441187618577784864),(178,15100747921),(180,4464548962834684764192),(181,7932937721842857205875),(184,123705259122711),(185,157233854021639),(186,1117015863091724321),(187,186344932257154049296303208483161003966071324629631000),(188,100617193595030),(190,1121522765751050354),(191,12214255649),(192,14563418144),(193,202326044844049),(194,7896026202248860622902),(195,15033565265),(196,123623216840922668328001550),(197,2332742053813708535521707353702426),(198,128655813943410),(199,1121520015226642546),(202,1117027411990839411),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,916150893189927583728305856610),(212,163354645944955315847759547251088553164832),(213,92918531571846),(214,95117554827398),(215,99515601338502),(216,846779544618713202),(218,8265006116423945207841),(219,9187532511430980501704),(220,47834259308566),(221,100617260679225),(222,41376886877676470506115944617481789475),(224,100955858448327420332474385),(228,9187514496482849251442),(230,9150575969039816155251),(231,100061665476635),(232,12282290311),(234,1008923976825307200),(235,9187320822454533054599),(236,112443752355270242096283730),(237,55919534564749182701256838),(241,1099008616911569099),(243,12550774955),(244,2434141716387387684655361838825504),(246,842271545871089778),(247,15033958433),(248,931005871429933259521228963936),(249,69520318695538267999698986),(250,70730536237639808068935794),(251,20106601917395091232701871271897727002),(253,1441187618644951072),(255,70124486732194071538966663),(259,1342104577746755594),(262,990894184818172050),(263,1612345298024603689),(264,614087780800692631159679533176),(265,15772115115),(266,9187491977384999256209),(267,101167352135815),(268,96768433111182),(269,819754100241612915),(270,1121517267991232626),(273,199018853261347),(274,4021651440487777779718),(275,1121523315506872434),(277,2150183025642155659743182840922141),(279,39187862002565851698234421603996783074103015915526),(280,16712114290),(281,105565599039515),(282,1693419988130267192),(283,6899911046515867697290),(284,136903963025522),(285,120410684416114),(286,100065222246415),(289,3689785713937504026653),(294,9187514500331140153544),(296,134704335839346),(300,202317387923504),(301,6457139642003507781767),(302,9187491979584224264337),(306,202317388120144),(307,8264825944945488822298),(309,123709756686490),(310,65893541556454353273544768),(311,292766415063351325),(313,112443752355270242096021554),(317,136349106503695),(318,202317388120112),(320,828762948898177171),(321,995415378645115026),(323,6715051742025534930969),(325,102816619585650),(326,100617327632498),(327,102816350888050),(328,837769598330101906),(329,124258908258418),(330,193528878342176),(331,1441187618913452064),(334,1013394033160364060),(335,1121520566794641522),(338,123709756227667),(339,1441187618846343197),(341,119305132630072),(342,9187491979582747443345),(344,15705358563),(345,2028481147634191950828891317288966),(347,2147663886),(348,10552551026191698976822),(349,15101305032),(353,136904902672565),(354,247603725516224686323537100806),(356,51509653890049997393332488773183012898),(357,1441253589946695712),(358,14832853192),(360,8634112156672665083962),(367,819708464737247286),(373,292766964819165209),(376,70730204191747825176412186),(377,8634067137724795125932),(381,842273747377414258),(382,869290946692645017),(383,69521278376613707965841523),(384,842273196212314227),(385,810742502202146831),(387,869297544500707496),(388,136903762043084),(389,1017928977057505394),(393,837770146072289395),(394,10552573517247841574938),(395,1121498023584948377),(396,61484056442545548688442607980019204146),(397,121510732496924),(399,121510397894811),(400,1035948325248606362),(401,1116998273120780440),(403,1116994424628682904),(404,58336574272455841167917078),(409,59488003666212613389503346504907972711),(411,136905037152370),(412,842273746773524594),(425,48384350666807),(426,981884777949036566),(428,128657961689202),(431,9187491979034468393074),(432,111234162457367611538415648),(437,136903627546777),(438,8634112154473641828406),(440,104580717454776699510505498),(441,8302025743297773043857),(442,9187491979034602586227),(443,1117022464725647475),(444,1008911882129981473),(445,8043753311868605218931),(447,409875400350056518),(448,413),(450,66528238829624),(451,990891985593319539),(452,432),(455,13577925164862258217057),(461,123709286916241),(463,420),(464,842273747646120104),(465,416),(467,9187577553474769576146),(470,69521278381151396816289907),(472,1035927976699158551),(473,981890834189664402),(475,424),(476,196828017123363),(482,12618608874393092939858),(487,32438948806682),(490,995413729243398294),(491,2147696662),(493,103916399427617),(495,123709823328401),(500,981883686357368987),(501,32705024531995672066387162856371779357748513800224),(502,1121523865061171353),(503,981901281160552563),(505,98967590625448),(506,842273746907775115),(507,1121530462734835865),(509,123709890977992),(513,8117553798412569755763),(516,14631256091),(517,1630361895557636173),(519,136904298733713),(522,981902930294153331),(524,53199082463660704275710088),(526,123709756219537),(527,183623139598350),(528,104575662479396918909943823),(534,183625354657799),(538,479174403896110727579026330042870368845856),(541,118204009807889),(543,117269752556264099083411545),(544,53332220125216),(545,12765664871794137030682),(546,128657894416480),(549,8338910223695779127410),(556,1117022464725688435),(557,4464548963384440586272),(559,12470404365078758055954),(561,6863017558367844589683),(564,1117015867252981814),(566,123709488234656),(567,7018421895296153251793295267594266),(569,36574212364917082023452704),(570,1053942378027245622),(572,1013416031379906705),(573,98967590600871),(575,1841990940500246534),(579,6863013045421294633075),(580,950361788171845811),(583,53332220182560),(584,1121520564580032626),(585,481941791487778903),(586,117659958435863),(587,1053966022560972915),(589,12618090917005437362198),(590,129204830789655),(594,614087777147908495059185827862),(597,111230326025539916791283760),(598,1121515066552057970),(601,120958896971949),(602,75263971167721363864731762),(603,121510196109427),(607,1121523865665241272),(613,203417369329699),(615,517972787932479526),(618,35738087669789),(621,9187473961886441472114),(625,30226576990133590396829724),(626,896338109720888330699430953002),(627,136904365719666),(630,136903963377778),(634,1099002568590942322),(635,53332488618016),(640,12765664871794137030715),(642,96768432914471),(644,53332421566489),(645,212942008510136900825406062598),(646,1747451636638908488),(647,819734302857363482),(652,1837523629186318408),(653,1288149352677900310),(657,869297544567668850),(658,120410617364555),(662,981890284365807643),(663,544992186270933048),(664,1751918947952836614),(669,123624987840963526472687634),(671,1008926175782158390),(673,1842004685469474822),(674,2140020494574620327942),(675,15052993577442286829597),(678,136903963140277),(679,9150639006238916313203),(680,9150639006238916354163),(681,8338874179505261527154),(682,36574212364917082023460896),(683,17780452833154253255857309269333590034),(685,32989308665882),(686,15052993577442018517068),(687,4966629390),(694,5030498150409932297276562105171991),(695,8782565635006665274859172003053597),(699,6936818045462168944774),(706,8338914727844826472562),(708,896300930824261708257597407238),(709,35738154827808),(710,136903963148402),(711,17780452924772093471508899635946250250),(715,136903694680178),(716,124257096343666),(717,183625354764305),(718,579425458704555253046377447483),(719,247615514129579597174357114895),(720,9150598470539707342863),(721,226505905602592),(722,12550758539),(723,8338910223695174844530),(724,12323460974715056349248),(727,2147696657),(729,13208413748962376736809),(730,517972787932512298),(734,35738154647569),(736,136355080093896),(740,1013412181007876112),(742,436899196801646618),(747,981886985562406939),(748,32989308600346),(749,247604632505755320172889169930),(750,15906463915),(756,247613398103517349159771635746),(757,56630687907854),(759,517946946456313882),(760,130307833036972),(769,1540297598853333017),(770,2028481148842970336122312218394653),(772,1121522763401846898),(774,70730646814484068185931814),(775,9187514500331140194418),(776,8634062633022300176498),(777,1017933924591100018),(780,30225543832837928475951126),(784,1067473522573025395),(785,981902925864427635),(786,7785363769252576936051),(787,1013415479542808592),(790,990912328974811250),(794,24696889441),(796,1675405039931916340),(797,851280397144834163),(799,1666451723256750181),(800,1585320401255899168),(801,8080110801832988901398),(802,842273747041992818),(803,8634058116775201751104),(805,70730241085215083955568755),(807,70730462468694956385599603),(808,1504258906900848654),(809,108207347222540873015803968),(810,6936818044912748806259),(811,35737886392352),(812,9187496482084272898162),(814,136904365981810),(815,74961702715731372344344626),(816,8117553783015513931862),(817,10552402336478650433558),(821,1103481976277581939),(823,1121530463204606041),(825,101711335661628),(826,517946396431958042),(838,1035928528602734689),(840,56630755123222),(841,50029926785038),(847,14315123789751604543522),(848,58830449360938),(851,15089887040847405711394),(852,3449143),(853,481941791085092944),(854,3514655),(855,3547451),(858,102815814008966),(860,104580717454782197068726298),(863,981890278393356352),(865,8744810645413869043827),(866,1745010702),(867,1053947875585507377),(871,7505070978810781986962331767668786),(873,1441187618913386528),(874,1121520016703488160),(877,3187015),(880,30225285546889652440727562),(883,1035946675981140177),(886,6899902032168378056819),(888,3350827),(892,1103501769634365555),(895,1116998272919207993),(896,842273197487636595),(897,35738154893344),(898,3547447),(899,544999332492271641),(902,75263971190242110848024690),(905,1103484175300837491),(907,1121502422705234089),(908,1035908187906162790),(912,50032745381907),(913,3547457),(918,950359589014364275),(921,108206830817305543899406434),(922,1116972981198831736),(923,136904634196149),(924,8634062633022300250250),(925,517973337956999210),(927,120410953392282),(928,105559223697435),(929,8486484121854327742506),(930,8634112177563386011744),(931,3514703),(933,1121520016971981008),(939,70730646787462470421659686),(941,3514711),(943,1013416029835419671),(944,199027308847139),(945,13208413755560050876454),(946,113648177664763678119362614),(948,3514715),(949,1008908577018429472),(952,136355885244595),(967,199018785882147),(969,3416427),(970,3481963),(972,1049465171444301974),(982,3449203),(1000,1396163716999209010),(1022,13355960682153648021546),(1038,1558304301049856059),(1055,819735405792378934),(1059,864771402066083904),(1067,12282306727),(1081,1035945574924869696),(1086,1288061931168702478),(1110,986391134678147211),(1121,65889888668765151050661916),(1169,196819561537571),(1176,1117019166458323040),(1177,9150621011629736509529),(1184,1612355193965133894),(1189,102816485294234),(1193,1035947773545725979),(1194,118210990121095),(1202,3481959),(1205,14362001441),(1210,3547423),(1212,119859652853787),(1215,3408064),(1221,124523823969265791388745760),(1223,118211527385238),(1225,120960977551443),(1228,123709756276890),(1231,963850593868234838),(1233,3481935),(1239,9150638968851158327395),(1241,1008886590141939808),(1254,123158188458017),(1260,106114617548960),(1261,846853145309220564801958363154),(1266,9150593972441799458873),(1275,106115422896282),(1276,990912328303599755),(1283,128654404132925),(1291,1035930175722233917),(1294,1612355193964904486),(1295,990912328974688403),(1298,123159932829723),(1299,102815948423322),(1301,126456320278555),(1305,3481969),(1308,1053962723422060682),(1314,3416435),(1316,136902151209129),(1317,106115422830746),(1322,986406529451647123),(1334,134155184119995),(1337,1035946125889290374),(1339,3449191),(1340,227),(1352,8634112159971199967296),(1363,123709555318944),(1364,9150598488137598763160),(1368,869297544030929050),(1370,123709823721632),(1374,1121530462131003561),(1376,58829979230225),(1383,103915862581386),(1384,1288077324331466777),(1390,119858244313234),(1393,1121520016703504534),(1394,1053963273782313164),(1395,824256599686324359),(1397,103916131229862),(1402,12886147105),(1405,10201727009),(1414,12886081569),(1417,202317388120161),(1418,1585333595798052896),(1424,1288077326143430681),(1426,130306826453197),(1427,193520556769312),(1434,15089887047994768236578),(1438,118761685926023),(1439,113648177682804466787369016),(1440,1121530462130856089),(1446,1121520017039089872),(1448,1288077325875019790),(1449,6510280736),(1451,1288077325875019802),(1452,130307229155533),(1462,128656887865482),(1471,157232310435857),(1474,10551947485560401297437),(1478,235),(1481,134156123865292),(1487,9664208929),(1492,981904030141407378),(1508,100957481266341228285886534),(1519,100957333674372041076719688),(1528,157234525061137),(1535,1053965470992777249),(1540,828762946549137542),(1543,1540287703315832914),(1546,103366643761299),(1549,1008926176184057889),(1574,11437499272096421175334),(1575,29922832695026112912244742),(1581,53332488683552),(1584,183624952004622),(1595,864790096045736000),(1597,824256600088977543),(1598,8080646800015084404883),(1601,995415378779332754),(1603,134156123603116),(1604,134156123603115),(1605,130307833036971),(1609,833262149740863630),(1614,968389380350853254),(1619,968374537145409671),(1626,102816485359786),(1631,788223404620783751),(1634,1121530463070388391),(1636,106115422945456),(1638,136905036882101),(1640,1558304301117038618),(1649,1117015863091470423),(1650,1117015867252736089),(1654,14295900304),(1656,1049465171511795922),(1662,86446682568592477425287200),(1667,106114214731921),(1668,193520556802080),(1684,1116992767508553756),(1688,1116991675178483832),(1690,119857170538634),(1692,544971292731113504),(1696,129757473366204),(1721,118211593953369),(1728,247604330274300416515931127814),(1731,1013416031379914905),(1732,1013416030842986649),(1734,11437499272096421175318),(1736,102816485359770),(1739,810742502202212376),(1743,846779546028318867),(1745,14630215707),(1750,1008926170479853643),(1752,106115422896298),(1755,544988887400448032),(1760,963872585039691799),(1761,117659959230487),(1764,1035926881885814886),(1768,1396163716999208998),(1773,968367938397724810),(1779,869298093920878737),(1803,1666466566462398514),(1832,981902378725490711),(1834,14631002247),(1848,1558304301452582941),(1851,102261091418145),(1856,15033565217),(1865,102264245280784),(1878,8486470663287348846742),(1904,12953460905),(1905,231),(1906,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c407d84850245 0x1dcc0aa8b531a12 0x1ab40b9826f0702 0x19f2038c507019a) (w 0x18bc2278b93164a 0x1c207dc6170c36 0x1e4c06c8101037a 0x3b8c025806312fe)) (q (w 0x20f40264071803e 0x66403a404d911e 0x2ec033804d018a 0x3b8c1cf86a900e2) (w 0x18c283801f0c9a 0x36c031404d8096 0xa9a033c01f009a 0x150426d882105ca))) (q (q (w 0xd2c165838e80e3 0x28cc038858d066e 0x2c9c3be87770e46 0x1d643f82270982) (w 0x3bc32184c1044d 0x18c03380bb00ea 0x19e00f804d0096 0x1974273823b0419)) (q (w 0x1c6c017887f00e2 0x2d424e82b10702 0x223c41e802f0176 0x1d7c28d40718a0e) (w 0x4841fd40758ac6 0x190a062c1910ac6 0x13c41f640d98992 0xe2c1308e8081b7)))) (q (q (q (w 0x13e41fd410182ce 0x1122090c0c5055a 0xa42091c565156a 0x225432e84e70476) (w 0x4bc410415588e6 0x157462d41bd80e6 0x15c341847f0a4e 0x16d42f184010696)) (q (w 0x18e20e2c73b0bb2 0x114c25382a91282 0x71e19a861b0c2e 0x1a7c2d881190275) (w 0x11fc3d981c704e2 0x71410282030a62 0x29dc1c0879f01d2 0xe24357839f0f5a))) (q (q (w 0x58400c83a30f26 0x3a61eb80cd0d5a 0x142c29382b318b5 0x2bc1a580570d06) (w 0x17642ea85e30802 0x20f4445873b079e 0x641d1879300e6 0xf5c06686ad02c2)) (q (w 0xaa42d882c48233 0x186c30b83190162 0xe7c3d68a77066a 0x71606b83890d5e) (w 0xcb42ab85b10e65 0x80c0e280af04e2 0x3a405d8119040a 0x3b8c447836d002e))))) (q (q (q (q (w 0x29dc039883d1116 0x58400c80d7073e 0x3a61eb80cd0d5a 0x17c0c681550175) (w 0x9415881bd01d2 0x3b8c44780010146 0x1cc29f80731116 0x4667718a2a81d3)) (q (w 0x186c30b848308bd 0x24343cc80da82ab 0x113c14a851e81b7 0x1dcc13a856b0c36) (w 0x6f61cf87ad0702 0x2ec077813f0169 0x206c03981bd00be 0xac408c8129025e))) (q (q (w 0x36a0dec4091dc6 0x9f206dc90d0e2e 0xbbc2db8c4d03be 0x36c41880cf0d3e) (w 0x15ec2b585cb1026 0x14c4001874d02aa 0xd2c110819b040a 0x17c2f782750cea)) (q (w 0xe043cf80730a0e 0x1abc1cf87ad0d52 0x20c2067c0bb0712 0x23e442a88e50486) (w 0xd74117815481b7 0x1c543d9874d04e6 0x26400185810552 0x8840cd82050c2e)))) (q (q (q (w 0x17bc13a86750ad6 0x1ab45ab839f0f5a 0xf5c07580e7019a 0x11fc2a388c282ab) (w 0x2c542d684d10182 0x23ac5a98d090106 0x1e7c3b9884d11c2 0x3343b4881d0702)) (q (w 0x2443868553089e 0x33c06d81550022 0x35c07380eb01be 0x2d5c1eb81610176) (w 0x3a406686ad037a 0x3b8c158807306de 0x9600080a3004a 0x150c3a883ab13b5))) (q (q (w 0x36340ce81190386 0x40417287d11ba2 0x3bc000813f026e 0x3343ad817f12d6) (w 0x94022839f0d52 0x3bc194409180e6 0x40418e80968183 0x5d417e8d30812f)) (q (w 0x40404b82e50a5e 0x20c4060818d13b2 0x25ac0bf816f0122 0x28c0128167008a) (w 0x9677180730002 0x70c15b801d1439 0x761cf8a7701d6 0x1102012c5f50049)))))) (q (q (q (q (q (w 0x94000409189ae 0x10ac1e08546804b 0x10e43b58d090286 0x1dcc44f88a1020a) (w 0x56c06687470702 0x21fc07380eb08fe 0x210445382d100b2 0x173c13b82248147)) (q (w 0x113c1f0861b0d42 0x2274293851f0a42 0x227c43f81051a12 0xe7c3d683810ee6) (w 0x1a416883a30f26 0x22944538073056e 0x1640518ee3004a 0x3b8c03988a705a2))) (q (q (w 0x15b2034c129004a 0x28e44e8841021a 0x149c44e81030cc1 0x22845a98d09009e) (w 0x1ab41c087731082 0x1a409480cd0e8e 0x1a60128ee3113e 0x2fc2868b151155)) (q (w 0x1f8c242840b0132 0x1dac2d78d090106 0x229c44f88411142 0xe8c3c983810ee6) (w 0x200c06686ad02c2 0x21fc03483d701be 0x9477182d100e6 0x2fc02f80a2817f)))) (q (q (q (w 0x1a41eb8b570176 0x1ab4158889f10fe 0x947718073019a 0x9444f8e770002) (w 0x16c6304025971a 0x49202dc08302c2 0x11241ec83cd18fa 0x13ac2b38aa719da)) (q (w 0x5c43af80bb083a 0x17e06b802501de 0x29415d800f023d 0x229424d889c80d3) (w 0x2662051c1350107 0x4a40408e930322 0x2fe01283d7056e 0x11e426082e50ec9))) (q (q (w 0x21f411e80c50242 0x17c43f88210572 0x1ef406686ad017e 0x17e403980250702) (w 0xbca02fcee3171a 0xc9c554853d156a 0x1074062812108f2 0x2e342fc802500e6)) (q (w 0x17c02281671dc6 0x10344c983c4817f 0x158c2b281230982 0x25ac05f853d00e6) (w 0x1d6c02f8167008a 0x17e7718025019a 0x1ab41eb8b7f1d25 0x3bc0ab40bf819a))))) (q (q (q (q (w 0x1bc05d40c182e2 0x941eb817101de 0x370a037c05f0812 0x33440b2852706e6) (w 0xd5403980cd0ed2 0x1cc0378891110e 0x17c2048b8d004a 0xbf44ec806880df)) (q (w 0x30400080750ace 0xf5c35680d702e2 0x17c2048025019a 0x1d623a888680d3) (w 0x2e34039806f00d2 0x1d7c1eb406980be 0x1a40c88075004a 0x10245c6802500e6))) (q (q (w 0x19420c406980be 0xad419281f91926 0x11e46f3826113b2 0x59c20781650002) (w 0x25ac07786c500f6 0x5fc022805f0812 0x196012807300d2 0xbf405289d90605)) (q (w 0x1b140328afb0002 0x1144b5817f01de 0x1cc204806902ce 0x2f7a012c05f004a) (w 0x197202fc43f0db6 0x1a82032c4e70912 0x1eb430d844f0a4a 0x72c0004069873e)))) (q (q (q (w 0x1d6123800080df 0x2052c2450001 0x327400040c18482 0x33e0ed8000818b) (w 0x206dccbf0001 0x329c00040e998f6 0x40e6cf80008203 0x2082c5770001)) (q (w 0x8dc00040f581ea 0x47e45680008233 0x2090c4790001 0xcc000411d823a) (w 0x48e17d80008067 0x2092c25b0001 0x84400040298052 0x25e04b8000826b))) (q (q (w 0x25aa000c16b0001 0x385c6784137808a 0x185a09fc6710cda 0x146a0a1c5810af6) (w 0x1f8c06f839b0e96 0x10f40e040ed81da 0xa92076c4e901da 0x28c0abc1b90252)) (q (w 0xe244ba80ef16ae 0x4fa051c8a50756 0x214016413f89d2 0x22d4459865101de) (w 0xb60668747026e 0xd340ef81990591 0x1c0c32b8c4d069e 0x1eb40a183890e0a))))))) (q (q (q (q (q (q (w 0x227a0b5c275073e 0xde40128897009a 0xf045e4416f804a 0x7a0bac73d0a32) (w 0xe640db418d804a 0x22ec11981548323 0x2e3401288b91166 0xc6c3a280fa82ab)) (q (w 0x940aa804d04de 0x5bc13a839f0f5a 0x18c0aa4199971a 0x7bc0cc816f004a) (w 0xd844844155804a 0x1e7c3b988f31222 0x26c486416f8702 0x13a40ac80ec8137))) (q (q (w 0x9400f80a3006e 0x1d1c1c489750582 0x20ca051c155019a 0x28ac01d40ed84de) (w 0x152416080ed0ad6 0x3ec5c680251522 0x2e341cf87ad0a7a 0xee051827502aa)) (q (w 0xb9430c813f0929 0x67c2b5816b0136 0x1eb413a81430582 0x23c343409b873e) (w 0x334421485270c02 0x18bc020805900aa 0x186c30b848308ba 0x1eb406687690e8e)))) (q (q (q (w 0x179c2f187fd073e 0x1e4c1f385cf0bca 0x13a41d340418746 0x18cc1d485e8811f) (w 0x23c45f89410b66 0x179c2f2844f0906 0x191c367861b0c5e 0x22e445d8a910b3a)) (q (w 0x50c53b82c1108a 0x4fe1cf87ad04ea 0xdc07783b90c31 0x9d40a18a770582) (w 0x634047839f0f5a 0x186c30b844f0c5e 0x1eb413a80ed0136 0xec051813f073e))) (q (q (w 0xee0128b8d02aa 0x3b8c01d80250139 0x19415782c28077 0xec5c682c109ce) (w 0x62a01dc18d14f2 0xe740c84065841e 0x94c14d822a811f 0x162c2ad8703043e)) (q (w 0x26e097835109aa 0x28e5d48c8309d9 0x94440804d1111 0x19c038404d8076) (w 0x2204444801f00c6 0x1c4a031c03b004a 0xc445a080290666 0x6418982b3100a))))) (q (q (q (q (w 0x8cc1eb816101ae 0x130400f88b5108a 0x5445c839f14ee 0x1e4c205805b004a) (w 0x25fc27b86ad0e8e 0x5454880cd091e 0x22cc01284391176 0x12c5c6804d004a)) (q (w 0x22ca00ac04d004a 0x9400f804b021a 0x100a00ac01500c6 0x7d4080402987c2) (w 0x3ab453984b5171a 0x15ac032404b8282 0x4bc153835112ca 0x20841db871b0136))) (q (q (w 0x20f4445888f0702 0xec012888110fe 0xeec1e6874a809b 0x225a031c4e9097a) (w 0xe244ba80250cc6 0x69c223874a80cb 0x2e343f182d100cf 0xe244ba84e916fe)) (q (w 0x18c06b839f0f5a 0x540c6804d0002 0x23f404d883280e3 0x26c2b580668137) (w 0x19e1cf87ad09d2 0x158437381491725 0x1eb427481a7072e 0x19c05f40ed873e)))) (q (q (q (w 0x18c06b806500e2 0x540268b8d0002 0x28ac1eb4065831a 0x403180d700ca) (w 0x600a818d009a 0x18343ab84cf0135 0x18941d281bf171a 0x13a40128ae3097a)) (q (w 0x18e00a818d009a 0x25d403180d70a35 0x1f2031c0010712 0x229401288b9142e) (w 0x134000806312a6 0x201459088248003 0x9444b85a9083a 0x37040ab83d680c7))) (q (q (w 0x1441d587e3083a 0x14628380bb1082 0x189417180c704d5 0x6a43814065890e) (w 0x1a44260867105ca 0x16ac2d8806501ae 0x133c2c881bf0afa 0x26c2b583b90756)) (q (w 0x2e341db89650c9a 0x2ec0318051009a 0xe244ba83b71346 0x14600a818d0002) (w 0x7a2031c41d19f9 0x10f405e841f0786 0x18c3f882550102 0x14445c88a510aa)))))) (q (q (q (q (q (w 0x28cc3268015004a 0xe244ba83b71346 0x3702028c18d0002 0x2ec041859b0b92) (w 0x3343ad83b71346 0x2b4429380a880cb 0x19e012852d04da 0x1f41a881650ff1)) (q (w 0x5428d8da301c2 0x19c038c38912ea 0x25d405d8015009a 0x19e02880010712) (w 0x166c3f485010fe5 0x1da41db89a3171a 0x540328067019a 0x19602880010176))) (q (q (w 0x22944a980710629 0x25d402880651172 0x13400080bb0712 0x10746e14001804a) (w 0x4bc05a850f009b 0x20f401788210176 0x146283803b10fe 0x43c67882d3097d)) (q (w 0x13a4025814106be 0x14f414f404b94f2 0x63453c801500a2 0x60c3f840518002) (w 0x25d4031853d066e 0x22e41db83891466 0x7c0258025003e 0xec0128051111e)))) (q (q (q (w 0x972025c0150002 0x612028c60f0022 0x16f43f0805102ca 0x7c2eb882106a2) (w 0x94440887f110e 0x12c00080150076 0x12c00081c8803f 0xd6432c401f803e)) (q (w 0xac4025801f00c7 0x400a818d171a 0x19bc34840019dc6 0x118c2d580d70e26) (w 0x6fc2c882e105b6 0x2e345ff84cf0ad6 0x25941d589cd0622 0x4dc01280f1076e))) (q (q (w 0xec000817f031a 0x3dc0e882e0802b 0x182403b82e0803f 0x5fc18880e30b2e) (w 0x6d4043803b0002 0x5fc4e68311003e 0x7e01280010076 0x7c079828d05b9)) (q (w 0x944e68311002a 0x63401d800102fe 0xf7c24c8214802b 0x5457a84fd07ee) (w 0x5fc0c68167004a 0x2c3200ac03b0002 0x52000c001004a 0x26ca000c0011dc6))))) (q (q (q (q (w 0x126c40940158d1a 0xcac000401f9016 0x2ac0608cc8804b 0xee000836303ce) (w 0x3054025c66b190d 0xd8c01d87011b62 0x6242a340658002 0x194c58a8d09084a)) (q (w 0x22cc54881f3104a 0x22fc4408845116a 0xe244ba83810ee6 0xdda033c3b712ca) (w 0x1dcc39d85e3052a 0x181468440718702 0x34e407c8b1500ef 0x223c48688f91062))) (q (q (w 0x1cfc22784cb00e2 0xe043b9871b1472 0x1c203ec39f0f5a 0x93c2ed40718402) (w 0x34e40ae83d700b6 0x223c486885511f2 0x153c324829900e2 0x1f4094833f190e)) (q (w 0xe244ba83810e36 0x410083b71346 0x7c450380f880e3 0x1ef438d888911ee) (w 0x5a4029890c80fb 0x1c401b846916a6 0x8041c0806700fa 0x1dc69c405382de)))) (q (q (q (w 0x2e34032805280e3 0x7bc00085a503ce 0x81a029cb8d00ca 0x9942a382290de2) (w 0x2442d68d090956 0x10e4033882500b6 0x22fc45a88b31172 0x25d41c0879f0ee6)) (q (w 0x7bc1db89a30712 0xbd46c04067804a 0x162c38180f904a6 0x179c08386550696) (w 0xe0438d85e30afe 0x248c0108b130002 0x1e7c2d687631282 0x15ac1db89650702))) (q (q (w 0xe1c65a8d3080ef 0x4d43fb852701b6 0x4a40a28bf11a12 0x20600087010066) (w 0x23e4418807101f1 0x24403b888f10aa 0xe043b9871b0102 0xe0403e838912ea)) (q (w 0x7bc0b780670e02 0x20f459a40718002 0xbb417a898b0a8e 0x1c203bc3810122) (w 0x14e5c6806500a6 0x2e41b18a49060d 0x14c0f380718002 0x1c04038407d8002)))))))) (q (q (q (q (q (q (q (w 0x1cb451c40818002 0x44a583490602 0x14c03e80808107 0x6c1738dd080fb) (w 0x190c2ae812b0d4e 0x17942f38b5716a2 0x223c47c88310762 0x7cc2da85d30f1e)) (q (w 0x1e541c4870512ea 0x200dc037076e 0xa14000408784fe 0x2a60a780008137) (w 0x205ac3650001 0x7b400040b98426 0x2f60a380008177 0x205fc1450001))) (q (q (w 0xcf400040c78682 0x38e1a1800081c3 0x2079c3470001 0xd2400040f7868a) (w 0x4361458000820f 0x2097c1e70001 0xd8c00041358b4a 0x5161478000827f)) (q (w 0x20a3c2890001 0xd9c00041498676 0x55619f8000829f 0x20abc30b0001) (w 0xce400041699562 0x60e2a6800082d7 0x2036c06d0001 0x12440004185982a)))) (q (q (q (w 0x62e18080008313 0x15120c6ca4b0001 0x33240004191804a 0x66e66680008333) (w 0x1b820cec3a10001 0x3644000419f804a 0x40e08180008353 0x20dacdb10001)) (q (w 0x41400041b787ea 0x6e64fc8000820b 0x2011c0230001 0x191400041bd8766) (w 0x46608c80008383 0x20e1ca6d0001 0x287c00041c58d86 0x47e08f8000838f))) (q (q (w 0x20e4c0250add 0x174000415182a2 0x72e376800080bb 0x20e9c7010001) (w 0xf6c000402b8056 0x46e08d800083b7 0x20efc5230001 0x112c00041e193ee)) (q (w 0xd601a800083cb 0x208ec11d0001 0x252c00040338066 0x48e091800083cf) (w 0x20f4c6b50001 0x3b9400041b18362 0x7560ea800083d7 0x20ebc1d70001))))) (q (q (q (q (w 0x2954000415382a6 0x7ce513800083db 0x1622000c0090001 0x940204009804a) (w 0x65c6ed803e804b 0x30401e80d50832 0x224097818307e6 0x71c0d18b3d08ca)) (q (w 0x10ec3f9803d826a 0x342446c84c10a4e 0x2164484843516a6 0xe043b9850711e6) (w 0x3343ad83b71346 0xfe03e8053171a 0xb3433c83091579 0x10629080f70a82))) (q (q (w 0x35c2a084b707a9 0x4a40aa83d70d06 0x66c0f6821b0082 0x10414a84028083) (w 0x178c1f0819b07e6 0x1dcc2b5873b0d42 0x6a044c2010702 0x9543f8803d0052)) (q (w 0x10e426085270166 0x21545a9815d1a12 0x1c6c044888f1172 0x1f432683810ee6) (w 0x23c01f812f0402 0x12ba00dc053171a 0x3bc1d581290262 0xfcc020803716ae)))) (q (q (q (w 0x1a842f183e10336 0x222447887450e76 0x1d6c1c489750036 0x8040298b8d019a) (w 0x7bc01f8135025e 0x11fc0ba401b80fa 0xf5c242853301ce 0x342421c817300b6)) (q (w 0x20cc041812916a6 0x2244479885911fa 0x25d41c087730a0e 0xa61db89a30712) (w 0x149c26782c701f5 0x15ac3508d09084a 0xe7c3d683810ee6 0xf5c1c4897502c2))) (q (q (w 0x372201ec0830252 0xc5440980db06d6 0x37c01e88b90e32 0x2f40e9838912ea) (w 0x20c09483d7017e 0x12f41da81a6807b 0xf400b836d107e 0x2fc05e839f0f5a)) (q (w 0x20c09483d701ae 0x131c26183ea807b 0xe043b98b530762 0x1d6c1db89651346) (w 0x96201fc3d7019a 0x1e7c2f3821f0872 0xdb430d40418702 0x22607380af0162)))))) (q (q (q (q (q (w 0x154020c0410321 0x141c01f8037007a 0x25d40b080190052 0x4a41eb80890712) (w 0xe7c3d681ef0106 0x13c44aa81a68053 0x26cc1338b57006e 0xe244ba88890e8a)) (q (w 0x4a4014839f0f5a 0x7bc04180bf017a 0xf602a81908053 0x14c03e801b0051) (w 0x13d401b401b971a 0x7c4415862f0392 0xa644488b313ca 0x7a405d823b0525))) (q (q (w 0x43c0638610807f 0xa406c84a480a7 0xe2423487bd01de 0xa601b85070702) (w 0x6c09a8053006a 0x321a03ecb8d0562 0x4bc11884e70292 0x2e3403e82b1015f)) (q (w 0x11140f8407d8036 0xe043b987bd00d6 0x161427a817d0c5e 0xc7c0f9406b8562) (w 0xf1426084ed095a 0x62432e875b089e 0xdc01a8029019a 0x6c5c682b100d6)))) (q (q (q (w 0x78c290401b80fa 0x38428b858c8053 0xb3c03d850480d7 0x1c144ba80ef16a2) (w 0x2c6022803480fb 0x6e00d80b3813a 0xc342b5893316a5 0xb84134819d0c36)) (q (w 0x28e408080ff089e 0x1c09a812f0c96 0xe7c3d680dd03a2 0x35605582d88177) (w 0x35406cc0d707ad 0x2ec09480c702aa 0x3740e8812f02de 0x3a4672848e8177))) (q (q (w 0x43402980fb8872 0x4d415880dd0176 0x9a406380688177 0x4440df88d101ea) (w 0x4d4100874500fe 0xedc4b288f311e2 0x2344301880c80d3 0x68c02980e9089e)) (q (w 0x1a4086861302ae 0x23dc49880cd0eb6 0x6c5c682b10176 0x61c2474053826a) (w 0x40457380db19ca 0x53c000406981ba 0x37407180690003 0xb943818a9080d3))))) (q (q (q (q (w 0x44c22782e10c36 0x3cc3258a390696 0xe7c3d680730066 0x2ee2a8821880ff) (w 0xe244ba807b02c1 0x4a407080bb01b7 0x1a4134808700fe 0x374002800703a2)) (q (w 0x12f417c82aa80d3 0x2b402c80d70a16 0xe940688161056e 0x25040df802111a2) (w 0x22cc3a287630222 0x23c442888f31262 0x25943ca806911ee 0xb041c483b712ea))) (q (q (w 0x3ec06e402180e6 0x303c0748ce280b3 0x16447889b311a2 0x43c22780cd0eb6) (w 0x4343098157023e 0x6c15880530042 0x215c0a84021971a 0xaf46624053861e)) (q (w 0x4141f983050502 0x4bc0eb81e9017e 0x16600d802100a6 0x1cc42386731811) (w 0x2fc1a580530002 0x1640718107023e 0x672034c01b0042 0x12ca03fc05303e6)))) (q (q (q (w 0x36c27b82190a4e 0x7ac0e88125030e 0x1fc09480bd01c2 0x14c034819d00b2) (w 0x492034c01b0042 0x1fac0a9807f83a2 0x4a405f85af1366 0x1faa056c107023e)) (q (w 0x2f42d781eb00fe 0x2b40ce81f30252 0x8402c805300d2 0x6c03981ef0036) (w 0x279438188b28037 0x243202cc4450043 0x5439a4069935e 0x1fe04d854e802b))) (q (q (w 0x1fc0f4409b8292 0x1dc475407f825e 0x39c431a84391a12 0xd2c02c82971a52) (w 0x1e7c3b983890e46 0x139406687690702 0x1de1db879502de 0x80403b807f01ed)) (q (w 0x1fe00d8b8d00ca 0x4bc03f80070095 0x194100807701ee 0x306a03fc01b171a) (w 0x1fc0a680f10ffa 0x1941db87950402 0x67a03fc01b171a 0xa5c10f82f500b6))))))) (q (q (q (q (q (q (w 0x1dc02c80670da6 0x7740f7814302de 0x74c007834b04d2 0x79c07981070396) (w 0x1eb4032807f0066 0xe7c39189750e8e 0x6c5c68389019a 0x9446b985a280cf)) (q (w 0x6c464380450702 0x2e409f81e1006a 0xb7c4434077825e 0xd2c68486bf01f2) (w 0xe043b983890e46 0x13c32081f680ff 0x22c442288b90aaa 0xe244ba8881116a))) (q (q (w 0x3343a383810ee6 0x2cf400540ad8122 0x9442d184c10992 0x1fc0d880f71912) (w 0xe0403b80b90562 0xf5a005c0670036 0x16c0278d090b1e 0x218444a803911d6)) (q (w 0x1dcc3a3800b120a 0xe04066816f12ea 0x2e05c801b0712 0x53407884931835) (w 0x6c03b800b026e 0x313a005c0b900ce 0x4f4390815d0552 0x23dc4448059003a)))) (q (q (q (w 0x1c8c22288b311e2 0x7bc02cc38912ea 0xe042f387bd03e2 0x237c6d6810b0d42) (w 0x2e4005844511e6 0xca005c01b0402 0x6c0c681ef00fe 0x7bc010800b01e6)) (q (w 0x2c0c680f30696 0x8605c803a8017 0xce44787fd110d 0x36dc31785270d09) (w 0x1ef42fe8601046a 0x34e417685e30702 0x24343fe88ea8077 0x1d0c27280330076))) (q (q (w 0x2e40aa802102de 0xedc3ca800b0402 0x2e3403240218036 0x61402580e280cb) (w 0x1de0e9807f00cf 0x3ac02d80890011 0x225403488eb07ae 0x25d4094816f00ee)) (q (w 0x1e5406687470712 0x841cf87ad076e 0x19400d800b171a 0x168c26084b88043) (w 0x35c56e81b504a2 0x46c005812907ae 0x70c5c683810562 0x8400d80350022))))) (q (q (q (q (w 0x2641f2850c80cb 0x174c22d805709a2 0x1e5401d82ed0446 0xf201dc091076e) (w 0x34e4073803b049e 0x1734099403b8032 0x221c1b8847309a2 0x58401d888f0142)) (q (w 0x1da41c4897507ae 0xe043cf8635019a 0x5bc03f80ad0122 0x342402d858e8077) (w 0x225401c88eb07ae 0x1d1c31a803b10c2 0x5bc4ba87730f3e 0x1941c48381019a))) (q (q (w 0x2c0948b8d0042 0xeac1a940218036 0x4dc09680f10992 0x84022817f006a) (w 0x93c02c80088043 0x1e540fd813d03e2 0x1c8439189750f7a 0xedc00e89e51166)) (q (w 0x11146d683890702 0x23c447b888911e6 0x24a00ecb8d11be 0x2e344798dad004e) (w 0x23c409481d502da 0x11446f885111da 0x23dc498801d026e 0x2e00d800b0042)))) (q (q (q (w 0xef428c812b09c5 0x1304242840b034e 0x2d4c0b98d090ad6 0x213447088e511ce) (w 0x1dcc1c48975110e 0x1eb41db87950702 0x4bc038401d873e 0x4e201cc18d0043)) (q (w 0x10e45a98d090ec2 0xe043b9838912ea 0xedc3ca80cd0e8e 0xee1c0879f0c6a) (w 0x76200ecb8d003a 0x1ecc3a6848508be 0xc5a98d090ad6 0x2394473805b0132))) (q (q (w 0xe244ba8887109a 0x3343a383810ee6 0xe1cf87ad0112 0x2d4c29484c102ed) (w 0x3343b4864d0842 0x57c06b8161093e 0x18d42e6838912ea 0xa1a01ec3810f3e)) (q (w 0x64001803d01be 0x127c00e815f02c2 0xe244ba8b8d0c9a 0x661f588e48007) (w 0x6422b84cb009d 0x2d4c23784c70986 0x1eb400180370c7e 0x1d1c3ad876912ca)))))) (q (q (q (q (q (w 0xedc1cf89750ee6 0x2e341c48381019a 0x8e40c0821c8007 0x19740a280a30022) (w 0x2e34158800309ce 0xfba001c01b0016 0x2200ec4b902b2 0x2114016403d8e42)) (q (w 0x25c0bd80f11836 0x2c00d800302fe 0x113c51285128007 0x243a288df0cba) (w 0x36b409e81730e42 0xedc4ba87690f2a 0xac44798389019a 0x237c444800b171a))) (q (q (w 0x167a005c01b0006 0x17ac1bf83c70866 0x36b41d586ab0d22 0x4dc0778b8d11e6) (w 0x23b442888df0016 0x6c001888911e2 0x130413483188007 0x15ac2d681130202)) (q (w 0x23ac472808b16a6 0xe7c3d683b712ca 0x1c84020400b81ba 0x25d41f387fd00b6) (w 0x1e5406687470712 0xb606e8013076e 0x342421c84c900bd 0x2440168b5307ce)))) (q (q (q (w 0x18d406687470ee6 0xf2016c3810f3e 0xb403483e700b6 0x3343a3838912ea) (w 0x37400983b70f2a 0x4b2005c16f0016 0x4dc0a680f10222 0xedc4b280730016)) (q (w 0x2e5c680030036 0x2404283af0abd 0x9c09b8721027a 0x23cc47b87451b5a) (w 0x23c4476885111be 0xedc4ba87950016 0x2e00d8b8d0712 0x40407e81230029))) (q (q (w 0xac4005810d03ca 0x2e001801b171a 0x6b418885091b2d 0x14c604899f035e) (w 0xf5c06b801c8027 0x4bc0eb81e8802b 0xf5c0948106804f 0x392016c0d700ba)) (q (w 0x7cc10c801d0062 0x74431180010232 0xb417f800502a6 0x65c68053004e) (w 0x76007814f0205 0x602987370002 0x126c09d81170a75 0x236421c86410756))))) (q (q (q (q (w 0x25d442c890911ce 0x1d6c3a387730712 0x1e7c31a80cd0ed2 0x131c00c40318702) (w 0x664678b530986 0xbc407182690049 0x6dc0068129029e 0xbc2006c56b00e6)) (q (w 0xb8c0948269004a 0x4c0a981d103e6 0x18d4039856b001a 0x9c01683810f3e) (w 0x2e340188053003a 0x235c01d8442801b 0x1cdc0188019001a 0x1d6c3a383810ee6))) (q (q (w 0xedc4b280cd0ed2 0x2c00d8b8d0002 0x10b400440018006 0xdfa004c3e70ad6) (w 0x306c1d5845707ce 0x3609b814d01e2 0x1e54009c13d0011 0x1c841db86ad0e8e)) (q (w 0x237c4798dad019a 0x2e34006800111e2 0x600180730036 0x4345c682b109cd) (w 0x6001800b0002 0xe05c873903d1 0xc005cb8d0105 0x2d641bb40038316)))) (q (q (q (w 0xf14260853d0c9e 0x334227846b0eb6 0x62c05c81e91472 0x2c0008003006e) (w 0x14f40e685208007 0x28e432584650017 0xc00381cb0172 0x9aa001c0010316)) (q (w 0xfa006c0010282 0x1dc45c94019826a 0x69429e826b0372 0x400c806d020e) (w 0x6e0018b8d0562 0x334260875b0789 0x14841fc840d0ac2 0x7651c844f0a7a))) (q (q (w 0x962908b6d0ac1 0x3401b801d0001 0xc5c6801b000a 0x14f4014867c8007) (w 0x6e0a4854e800b 0xa5a00ec4e51175 0x74013c115016e 0x1c6c07b81e10696)) (q (w 0xa61db87950702 0x2e340f482010136 0x12a016c12f0002 0xb400380290c76) (w 0x8040008003171a 0x1a4c0694029825e 0xb606686ad02c6 0x58c01681711041))))))))) (q (q (q (q (q (q (w 0xb3a016c0cd0d5a 0xb4134823d0ebe 0xe2c6c381bf020e 0x1c1406782190242) (w 0x79c00740318712 0xc40938ee10396 0x3c683802c8063 0x62c0e581e7011a)) (q (w 0x3e018807b02d2 0xa400780070395 0x9a007c0030002 0x22ea013c3810e36) (w 0x9c45888b90026 0x72c07980a70696 0x3343a386ad0052 0x45c683b70f2a))) (q (q (w 0x23aa007c00f0006 0x178c260810b070a 0x9443418b3f167a 0x440d882e50c5e) (w 0x4fc0f081990046 0xe043de8201006a 0xfcc7708d890172 0xc000812f03be)) (q (w 0x2e144124013801e 0xdc01388b11102 0x6c40f4834b0236 0x6a2011c0cd0d5a) (w 0x11d472840298152 0x1ae2016c2b716a2 0xa4c458844f0e82 0x1da41a58149004e)))) (q (q (q (w 0x7fc0c94031819a 0x13ac2e0846d0646 0x322c5ac8397082e 0xac400880310d06) (w 0x334356802c8063 0xbb42d4402d806e 0xb411e827b0fa2 0xe2438280cd0e8e)) (q (w 0x1f441aa402d806e 0xb40b286ff1b86 0xc401b85a704d2 0x1bc00383890e0a) (w 0x2e415880130046 0xa41f980010006 0x1e060812f001e 0x5845a881cf1ca1))) (q (q (w 0x3343568037056e 0x197c5608626801f 0x9c45888bb104a 0x45c6834b031a) (w 0x3cc08382690006 0x1c1c0344003800e 0x5c2758615008e 0x2c945ac844f0982)) (q (w 0x1a0c31781c50c42 0xe7c3d6853d190e 0xc0aa812f0002 0x32437c40078172) (w 0x5e01988908027 0xafc00981b30091 0x321c055854f02ca 0x1ab4237803709d6))))) (q (q (q (q (w 0x5c406b80cd0ed2 0x1e5409483d7002e 0x4bc0aa8007076e 0xc00082010172) (w 0x209403087e4800f 0x4e0b880f902ca 0x1682011c0271101 0x1c6c0b083d70026)) (q (w 0x8c06686ad0702 0xd2c00181290002 0x14f41c381b501c6 0xc00380bf0002) (w 0x22ec02a80088027 0x3e400e88b11172 0x41a5813f0046 0x3343a383810e36))) (q (q (w 0x16845c683b70f2a 0x41eb81610112 0xe7c3d680cd0d5a 0x408e8067171a) (w 0x2e3400380030252 0x104457240078026 0x2b3c29e86830c5a 0x4e05e8141021e)) (q (w 0x8e287804d07ad 0xda014c0370252 0x4c01440238046 0xc0038b8d0562) (w 0x46c0a540138002 0x5946e1402d826a 0xc601b850f07ae 0x4c00382b1005a)))) (q (q (q (w 0x40018129171a 0x395412880c4805b 0xd60de81c30067 0xd2c22780270d71) (w 0x3343b480e30526 0x3840198680804f 0x46c0088035004e 0x409483d701ae)) (q (w 0xac4009802d0006 0x4a40188007171a 0x2c4001c0010006 0x4e4398108800f) (w 0xe00180070139 0xe400140078042 0x1c04080028043 0x5840b8823c800f))) (q (q (w 0x9e06686ad07ae 0xb6273806b0cb9 0xf5c0118171005d 0x1c0108129031e) (w 0x9a011c0010006 0x63c094803100a2 0x1c01180210002 0xf1401b40078006)) (q (w 0x92010c4c109d2 0x28e422780210a7a 0x2e340c580cd0eb6 0x2d62010c0010006) (w 0x35040e285dd06ea 0xc0108b8d02aa 0x15ac36340238002 0xe6c54883150da6)))))) (q (q (q (q (q (w 0x4a40148b4d01da 0xe2439180cd0d5a 0x19c1a5853d011e 0x1c0108b8d023a) (w 0x8601180010006 0x8e20a83ad0dcd 0x1e418b809f0325 0xe5c1e883d30ce2)) (q (w 0xdec011824d0daa 0x13a40ac80750182 0x2546434023823a 0x2e143f4402781ee) (w 0x7c14e825502ca 0x9c1a582eb0b16 0x74011803701de 0x1e4c0018201002e))) (q (q (w 0x3343ad86ad12fe 0x4740108007171a 0xd5200bc18b0002 0x3c125815b00fa) (w 0xdc367858b0062 0x30c065834b15c6 0x72c08380f304d2 0xe240008003002e)) (q (w 0x1c5c6897f148a 0x13a400a40078042 0xc00080310252 0x1e00381290042) (w 0x2e34118802d0009 0x4001800714f2 0x13b40368282801f 0x2e34057865d06b2)))) (q (q (q (w 0xc003800f14f2 0x13a403140158002 0x263c72a83ba802f 0x4406b8b4d097a) (w 0x54094803107ae 0x2e3453c800f002e 0x2cc0008003000e 0xc8400580008007)) (q (w 0x6540024007801a 0x34190800703ce 0x3a428140078002 0xe5c0a480190017) (w 0xfe4246868308b2 0x14f429080250bba 0x1c15880030002 0x1e5c681351472))) (q (q (w 0x41c13587710009 0x165c68001000e 0x1e043801b0219 0x2e7a006c1bb0e05) (w 0x34007c1db02ca 0x7941db8795003a 0xd2c1f9885701ea 0x400380f70352)) (q (w 0x2e3400182b100e6 0x4d40978201000a 0x92c2c58978800f 0x58c1eb807b0432) (w 0x1cc008c0d70696 0x188c10c4015808a 0x215c00a82ff02f2 0xb9400882e0802b))))) (q (q (q (q (w 0xe244ba80730e06 0x3c00040118696 0x543678011001f 0x9a40a3819d10ae) (w 0x401580f3020e 0xe244ba800500e6 0x1c0e0839f0f5a 0xfca002cb8d0006)) (q (w 0xc029812f0e6e 0x46015819c800f 0x140298007020e 0x10a002c0030002) (w 0x1cc16d82e315d6 0x4f43908008802b 0x22e445d88b107ce 0x1e5406687470d5a))) (q (q (w 0x2c5ac4009876e 0x17c40808397073a 0xc05f8d4103d2 0x554063812f171a) (w 0x352005c001000a 0x31c09a8d35014a 0x5540978b8d0006 0x3d200bc00b000a)) (q (w 0x2c00b81e5014a 0x4d45c682b10006 0x22fa005c005018e 0x6ac00a40138026) (w 0x302200ac1010342 0x4c14b82e5042e 0x1cc071834b002a 0x25941c487230016)))) (q (q (q (w 0x2fc5c68003076e 0x153a009c005017a 0x4a00ac08701c2 0xac00a849702ce) (w 0xc5c680050002 0x1cc00680088027 0x11400782f08013 0x4c1f488570012)) (q (w 0x54071834b016a 0x2c002812900e6 0x4001802b171a 0x2e06c816a8013) (w 0x274005885708f5 0x401580090b32 0x1409482b100e6 0x32002cb8d0006))) (q (w 0xd2c05a8c7708f6 0x26039802b01c6 0x22003c0070009 0x1c0298073013a) (w 0x440018001000a 0xc00280530002 0x1dc6 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h23 h31 h39 h56 h59 h61 h78 h79 h95 h97 h119 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3923,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1023,(R u34 Z1911 34),(R u56 Z2875 56)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4035,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1264,(R u34 Z2122 34),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨(R Z559 u79 79),Z4147,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1420,Z2271,Z3575⟩,⟨Z790,Z1646,(R u34 (R u18 Z2561 18) 34),Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3944 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),(R u39 Z1962 39),Z2958⟩,⟨⟨Z403,Z4057,Z403,Z403⟩,(R u18 Z1297 18),Z2172,Z3324⟩,⟨Z614,Z1441,(R (R Z2326 u111 111) u125 125),Z3618⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),Z2630,Z3828⟩⟩,⟨⟨⟨Z185,Z3985,Z185,Z185⟩,(R u119 Z1159 119),(R u56 Z2028 56),(R u126 Z2997 126)⟩,⟨⟨(R u65 Z443 65),Z4081,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2223,Z3445⟩,⟨Z637,Z1490,(R u126 Z2363 126),Z3682⟩,⟨Z926,(R u34 Z1801 34),(R Z2694 u120 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4013,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1216,Z2088,Z3111⟩,⟨⟨(R u15 Z519 15),Z4125,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1392 u95 95) u123 123),Z2250,Z3498⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1528,(R (R Z2482 u111 111) u128 128),Z3733⟩,⟨(R u18 Z972 18),Z1852,(R Z2751 u125 125),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3929,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1046 u23 23),(R u34 Z1918 34),(R u56 (R Z2881 u55 55) 56)⟩,⟨⟨Z332,Z4041,Z332,Z332⟩,Z1273,(R u34 Z2132 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z564 u79 79),Z4153,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1426,Z2283,Z3587⟩,⟨Z796,(R (R Z1656 u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3787⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3951 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1089 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z411 1),Z4062,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1306 18),(R (R Z2191 u47 47) u59 59),Z3333⟩,⟨Z618,Z1446,Z2330,Z3633⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1752 39),(R Z2644 u123 123),Z3833⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3995,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1176 u95 95),(R (R Z2060 u103 103) u120 120),(R u126 Z3010 126)⟩,⟨⟨(R u65 Z450 65),Z4093,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u31 31) u59 59),Z2229,Z3460⟩,⟨(R (R Z665 u78 78) u79 79),(R (R Z1499 u95 95) u125 125),Z2435,Z3688⟩,⟨Z948,(R u34 Z1811 34),Z2706,Z3875⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4019 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1235,Z2096,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u15 Z525 15),Z4130,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1399,Z2255,Z3517⟩,⟨(R u15 Z778 15),(R u126 Z1539 126),Z2488,Z3739⟩,⟨(R u18 Z985 18),(R u39 Z1867 39),(R Z2778 u62 62),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3933,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1063,(R u98 Z1937 98),Z2912⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4045,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1282,(R u98 Z2151 98),(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨Z597,Z4160,Z597,Z597⟩,Z1430,(R (R Z2300 u47 47) u61 61),Z3595⟩,⟨Z823,(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3801⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3955 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1109 82),(R u39 Z2013 39),Z2968⟩,⟨⟨(R u1 Z421 1),Z4069,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1322 82),Z2200,Z3341⟩,⟨(R u15 Z622 15),(R Z1468 u31 31),Z2342,Z3642⟩,⟨(R u82 Z906 82),Z1770,(R u56 Z2654 56),Z3841⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3999,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1199,Z2065,Z3086⟩,⟨⟨Z469,Z4115,Z469,Z469⟩,Z1369,Z2235,Z3465⟩,⟨Z679,Z1503,(R Z2456 u47 47),Z3706⟩,⟨Z960,(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨Z249,(R Z4025 u23 23),Z249,Z249⟩,Z1242,Z2106,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z536,Z4135,Z536,Z536⟩,Z1404,Z2259,Z3525⟩,⟨(R u15 Z782 15),Z1617,Z2513,Z3756⟩,⟨(R u82 Z1000 82),Z1887,(R Z2802 u120 120),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3938,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1072,(R u98 Z1944 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z379,Z4051,Z379,Z379⟩,Z1288,(R u98 Z2160 98),Z3318⟩,⟨Z607,Z1437,Z2311,Z3613⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R u119 Z2621 119),Z3813⟩⟩,⟨⟨⟨Z158,(R Z3981 u23 23),Z158,Z158⟩,(R u82 Z1120 82),(R u56 (R u39 Z2019 39) 56),(R Z2991 u62 62)⟩,⟨⟨Z429,Z4073,Z429,Z429⟩,(R u82 Z1329 82),(R (R Z2219 u111 111) u123 123),Z3422⟩,⟨(R u15 Z631 15),(R (R Z1473 u31 31) u61 61),Z2356,Z3661⟩,⟨(R u82 Z912 82),(R (R Z1793 u97 97) u103 103),Z2671,Z3849⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4007,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1210,Z2077,(R Z3093 u59 59)⟩,⟨⟨(R u15 Z513 15),Z4119,(R u15 Z513 15),(R u15 Z513 15)⟩,(R Z1388 u95 95),Z2241,Z3491⟩,⟨(R u15 Z729 15),Z1514,Z2472,Z3721⟩,⟨Z966,(R u98 Z1838 98),(R u119 Z2729 119),Z3895⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),(R Z4029 u23 23),(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,Z1254,(R Z2114 u97 97),(R u126 Z3222 126)⟩,⟨⟨Z547,Z4141,Z547,Z547⟩,Z1413,Z2266,Z3560⟩,⟨(R u15 Z786 15),(R Z1630 u31 31),(R Z2539 u97 97),Z3762⟩,⟨(R u82 Z1010 82),(R (R Z1901 u97 97) u103 103),(R (R u119 (R Z2855 u103 103) 119) u120 120),(R Z3918 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3924,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1032,(R u34 Z1912 34),(R u56 Z2876 56)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4036,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1265,(R u34 Z2125 34),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨(R Z560 u79 79),Z4148,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1421,Z2273,Z3578⟩,⟨Z792,Z1649,(R u98 (R u82 Z2577 82) 98),Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3945 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1082 18),(R u39 Z1965 39),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z404,Z4058,Z404,Z404⟩,(R u18 Z1299 18),Z2174,Z3325⟩,⟨Z615,Z1443,(R Z2327 u125 125),Z3619⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2632 119),Z3829⟩⟩,⟨⟨⟨Z186,Z3986,Z186,Z186⟩,(R u119 Z1162 119),(R u56 Z2031 56),(R u126 Z2998 126)⟩,⟨⟨(R u65 Z446 65),Z4083,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1343,Z2224,Z3452⟩,⟨Z643,(R (R Z1495 u95 95) u125 125),(R u126 Z2367 126),Z3683⟩,⟨Z937,(R u34 Z1802 34),(R Z2695 u120 120),Z3864⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4014,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1222,Z2089,Z3112⟩,⟨⟨Z521,Z4126,Z521,Z521⟩,(R (R Z1393 u95 95) u123 123),Z2252,Z3500⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u126 Z1530 126),(R (R Z2484 u111 111) u128 128),Z3735⟩,⟨(R u18 Z981 18),(R u39 Z1854 39),Z2753,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3930,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1051,(R u34 Z1922 34),(R u56 (R Z2882 u55 55) 56)⟩,⟨⟨(R Z347 u79 79),Z4042,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1274,(R u34 Z2134 34),(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨Z565,Z4155,Z565,Z565⟩,Z1427,Z2285,Z3589⟩,⟨Z820,(R (R Z1657 u95 95) u128 128),Z2594,Z3789⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3952 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1094 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z2963 u125 125)⟩,⟨⟨(R u1 Z414 1),Z4063,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1311,(R (R Z2193 u47 47) u59 59),Z3335⟩,⟨(R u15 Z619 15),Z1447,Z2331,Z3635⟩,⟨(R u82 Z901 82),(R u39 Z1763 39),Z2647,Z3835⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3996,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1182,(R (R Z2061 u103 103) u120 120),Z3015⟩,⟨⟨(R u65 Z452 65),Z4097,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1364 u31 31) u59 59),Z2230,Z3462⟩,⟨(R (R Z666 u78 78) u79 79),Z1500,Z2446,Z3697⟩,⟨Z949,(R u34 Z1813 34),Z2707,Z3880⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4020 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1236,Z2097,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u15 Z529 15),Z4131,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1400,Z2256,Z3519⟩,⟨(R u15 Z779 15),(R u126 Z1541 126),Z2499,Z3741⟩,⟨(R u82 Z997 82),(R u39 Z1868 39),(R u126 Z2787 126),Z3909⟩⟩⟩,⟨⟨⟨⟨Z88,Z3934,Z88,Z88⟩,Z1064,(R u98 Z1938 98),Z2920⟩,⟨⟨Z353,Z4047,Z353,Z353⟩,Z1283,(R u98 Z2152 98),(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨Z598,Z4165,Z598,Z598⟩,Z1432,(R (R Z2302 u47 47) u61 61),Z3596⟩,⟨(R (R Z824 u78 78) u79 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3803⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3956 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1113 82),(R u56 (R u39 Z2014 39) 56),Z2969⟩,⟨⟨(R u1 Z423 1),Z4070,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1323 82),Z2211,Z3395⟩,⟨Z625,(R (R Z1469 u31 31) u61 61),Z2344,Z3644⟩,⟨(R u82 Z907 82),Z1780,Z2656,Z3842⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4000,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u56 Z1200 56),Z2067,Z3087⟩,⟨⟨Z472,Z4116,Z472,Z472⟩,Z1370,Z2236,Z3467⟩,⟨Z693,Z1506,(R Z2458 u47 47),Z3716⟩,⟨Z961,(R u98 Z1829 98),(R (R Z2724 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨Z261,(R Z4026 u23 23),Z261,Z261⟩,Z1247,Z2109,(R Z3123 u128 128)⟩,⟨⟨Z541,Z4136,Z541,Z541⟩,Z1406,Z2261,Z3550⟩,⟨(R u15 Z783 15),Z1620,Z2525,Z3758⟩,⟨(R u82 Z1007 82),Z1898,(R u127 (R u119 Z2843 119) 127),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3941 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1074,(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z386,Z4054,Z386,Z386⟩,(R u18 Z1290 18),(R u98 Z2161 98),Z3319⟩,⟨Z610,Z1438,Z2320,Z3614⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),Z2623,Z3817⟩⟩,⟨⟨⟨Z172,(R Z3982 u23 23),Z172,Z172⟩,(R u82 Z1121 82),(R u39 Z2020 39),(R u126 Z2992 126)⟩,⟨⟨(R u65 Z434 65),Z4074,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1331 82),(R Z2220 u123 123),Z3424⟩,⟨(R u15 Z632 15),Z1478,Z2357,Z3665⟩,⟨(R u82 Z914 82),(R (R Z1795 u97 97) u103 103),Z2681,Z3854⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4008,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1211,Z2080,(R Z3094 u59 59)⟩,⟨⟨Z516,Z4121,Z516,Z516⟩,(R (R Z1389 u95 95) u123 123),Z2242,Z3493⟩,⟨(R u15 Z735 15),(R Z1525 u62 62),Z2474,Z3722⟩,⟨Z967,(R u98 Z1839 98),(R u119 Z2730 119),(R Z3896 u78 78)⟩⟩,⟨⟨⟨Z300,(R Z4031 u23 23),Z300,Z300⟩,Z1259,(R Z2115 u97 97),(R u126 Z3223 126)⟩,⟨⟨Z548,Z4142,Z548,Z548⟩,Z1414,Z2267,Z3564⟩,⟨(R u15 Z787 15),(R Z1631 u31 31),(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨(R u82 Z1011 82),Z1905,(R u56 Z2871 56),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3925,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,(R u34 Z1916 34),(R u56 Z2878 56)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4039,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1267,(R u34 Z2128 34),(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨(R Z561 u79 79),Z4149,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1424,Z2275,Z3579⟩,⟨Z793,(R (R Z1654 u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3784⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3946 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1083 18),(R u39 Z1971 39),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z405,Z4059,Z405,Z405⟩,(R u18 Z1303 18),Z2179,Z3327⟩,⟨Z616,Z1444,(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,(R u119 Z2633 119),Z3830⟩⟩,⟨⟨⟨Z187,Z3987,Z187,Z187⟩,(R u119 Z1168 119),Z2052,(R u126 Z3003 126)⟩,⟨⟨(R u65 Z447 65),Z4085,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1344,Z2226,Z3456⟩,⟨Z663,(R (R Z1496 u95 95) u125 125),(R u126 Z2369 126),Z3684⟩,⟨(R Z938 u23 23),(R u34 Z1803 34),(R Z2696 u120 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4017 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1225,Z2091,Z3113⟩,⟨⟨Z522,Z4127,Z522,Z522⟩,Z1394,Z2253,Z3505⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u126 Z1533 126),(R (R Z2485 u111 111) u128 128),Z3737⟩,⟨(R u18 Z982 18),(R u39 Z1855 39),(R u56 Z2756 56),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3931,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1057,(R u98 Z1932 98),(R u56 (R Z2883 u55 55) 56)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4043,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1277,(R u98 Z2145 98),(R u63 Z3270 63)⟩,⟨⟨Z588,Z4156,Z588,Z588⟩,Z1428,(R (R Z2297 u47 47) u61 61),Z3591⟩,⟨Z821,(R u34 (R u1 Z1663 1) 34),Z2597,Z3791⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3953 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4065,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1316 82),(R (R Z2195 u47 47) u59 59),Z3337⟩,⟨(R u15 Z620 15),Z1452,Z2333,Z3639⟩,⟨(R u82 Z902 82),(R u39 Z1764 39),(R u56 Z2652 56),Z3837⟩⟩,⟨⟨⟨Z194,Z3997,Z194,Z194⟩,Z1196,(R (R Z2062 u103 103) u120 120),Z3071⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,(R (R Z1366 u31 31) u59 59),Z2231,Z3463⟩,⟨(R (R Z667 u78 78) u79 79),Z1501,Z2448,Z3703⟩,⟨Z951,(R u98 Z1826 98),Z2719,Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4023 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1239,Z2102,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u15 Z530 15),Z4133,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1401,Z2257,Z3521⟩,⟨(R u15 Z780 15),(R Z1547 u78 78),Z2511,Z3745⟩,⟨(R u82 Z998 82),Z1877,(R u126 Z2788 126),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3935,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1069,(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z377,Z4048,Z377,Z377⟩,Z1285,(R u98 Z2154 98),(R u63 Z3274 63)⟩,⟨Z599,Z1433,Z2307,Z3598⟩,⟨(R (R Z825 u78 78) u79 79),(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3806⟩⟩,⟨⟨⟨Z139,(R Z3958 u78 78),Z139,Z139⟩,(R u82 Z1115 82),(R u39 Z2016 39),Z2981⟩,⟨⟨(R u1 Z424 1),Z4071,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),Z3399⟩,⟨Z628,(R (R Z1470 u31 31) u61 61),(R Z2354 u62 62),Z3649⟩,⟨(R u82 Z909 82),Z1781,(R u56 Z2664 56),Z3845⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4005,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u56 Z1202 56),Z2070,Z3091⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z4117,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,Z1375,Z2239,Z3488⟩,⟨Z694,Z1508,(R Z2459 u47 47),Z3718⟩,⟨Z963,(R u98 Z1836 98),(R (R Z2726 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨Z276,(R Z4027 u23 23),Z276,Z276⟩,Z1248,(R Z2111 u97 97),(R u126 Z3220 126)⟩,⟨⟨Z542,Z4138,Z542,Z542⟩,Z1407,Z2262,Z3553⟩,⟨(R u15 Z784 15),(R Z1628 u31 31),(R Z2537 u97 97),Z3760⟩,⟨(R u82 Z1008 82),(R (R Z1899 u97 97) u103 103),(R u127 (R u119 Z2847 119) 127),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3942 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,(R u98 Z1949 98),Z2946⟩,⟨⟨Z400,Z4055,Z400,Z400⟩,(R u18 Z1293 18),(R u98 Z2163 98),Z3321⟩,⟨Z611,Z1439,(R (R Z2323 u111 111) u125 125),Z3616⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),(R u119 Z2626 119),Z3823⟩⟩,⟨⟨⟨Z173,Z3983,Z173,Z173⟩,Z1126,(R u56 (R u39 Z2021 39) 56),Z2994⟩,⟨⟨(R u65 Z437 65),Z4076,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),Z3432⟩,⟨(R u15 Z633 15),Z1479,(R u126 Z2358 126),Z3670⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,Z2682,Z3858⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4011,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1213,Z2083,(R Z3096 u59 59)⟩,⟨⟨(R u15 Z517 15),Z4122,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1390 u95 95) u123 123),Z2243,Z3495⟩,⟨(R (R u15 Z746 15) u47 47),(R Z1526 u62 62),Z2476,Z3724⟩,⟨Z970,(R u98 Z1841 98),Z2736,Z3899⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4032 u23 23),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1260,Z2117,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z554,Z4143,Z554,Z554⟩,Z1415,Z2268,Z3572⟩,⟨Z788,Z1643,(R u34 (R u18 Z2557 18) 34),Z3764⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),(R u56 Z2872 56),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1044 u23 23),(R u34 Z1917 34),(R u56 (R Z2880 u55 55) 56)⟩,⟨⟨Z329,Z4040,Z329,Z329⟩,Z1268,(R u34 Z2131 34),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R Z563 u79 79),Z4150,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1425,Z2276,Z3582⟩,⟨Z795,(R (R Z1655 u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3786⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3950 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1087 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z406,Z4060,Z406,Z406⟩,(R u18 Z1305 18),Z2185,Z3328⟩,⟨Z617,Z1445,Z2329,Z3632⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1751 39),(R u119 Z2639 119),Z3831⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3988,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u119 Z1171 119),Z2055,(R u126 Z3004 126)⟩,⟨⟨(R u65 Z449 65),Z4091,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1355,Z2228,Z3458⟩,⟨Z664,(R (R Z1497 u95 95) u125 125),(R Z2377 u78 78),Z3686⟩,⟨(R Z940 u23 23),(R u34 Z1810 34),Z2700,Z3868⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4018 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1231 u120 120),Z2093,Z3117⟩,⟨⟨(R u15 Z524 15),Z4128,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1395,Z2254,Z3506⟩,⟨Z777,(R u126 Z1535 126),(R (R Z2486 u111 111) u128 128),Z3738⟩,⟨(R u18 Z983 18),(R u39 Z1866 39),(R u56 Z2757 56),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3932,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,(R u98 Z1936 98),(R u56 (R Z2884 u55 55) 56)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4044,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1280,(R u98 Z2148 98),(R u63 Z3271 63)⟩,⟨⟨Z590,Z4159,Z590,Z590⟩,Z1429,(R (R Z2299 u47 47) u61 61),Z3593⟩,⟨Z822,(R u34 (R u1 Z1666 1) 34),Z2598,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3954 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1107 82),Z2011,Z2965⟩,⟨⟨(R u1 Z420 1),Z4068,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1319 82),(R (R Z2196 u47 47) u59 59),Z3339⟩,⟨(R u15 Z621 15),Z1453,Z2336,Z3641⟩,⟨(R u82 Z903 82),(R u39 Z1765 39),(R u56 Z2653 56),Z3839⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3998,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u56 Z1197 56),Z2064,Z3085⟩,⟨⟨Z460,Z4114,Z460,Z460⟩,(R (R Z1367 u31 31) u59 59),Z2233,Z3464⟩,⟨(R (R Z668 u78 78) u79 79),Z1502,Z2453,Z3704⟩,⟨Z952,(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨Z244,(R Z4024 u23 23),Z244,Z244⟩,Z1241,Z2103,(R Z3121 u123 123)⟩,⟨⟨(R u15 Z531 15),Z4134,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1403,Z2258,Z3524⟩,⟨(R u15 Z781 15),Z1606,Z2512,Z3749⟩,⟨(R u82 Z999 82),Z1886,(R u126 Z2799 126),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3937,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1070,(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z378,Z4050,Z378,Z378⟩,Z1286,(R u98 Z2157 98),Z3317⟩,⟨Z600,Z1436,Z2309,Z3602⟩,⟨(R (R Z826 u78 78) u79 79),(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3810⟩⟩,⟨⟨⟨Z141,(R Z3959 u78 78),Z141,Z141⟩,(R u82 Z1119 82),(R u56 (R u39 Z2017 39) 56),(R Z2990 u62 62)⟩,⟨⟨(R u1 Z426 1),Z4072,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1328 82),(R Z2218 u111 111),Z3405⟩,⟨(R u15 Z630 15),(R (R Z1471 u31 31) u61 61),(R Z2355 u62 62),Z3651⟩,⟨(R u82 Z910 82),Z1792,(R u56 Z2665 56),Z3848⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4006,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1203 u23 23),Z2076,(R Z3092 u59 59)⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,Z1381,Z2240,Z3489⟩,⟨Z695,Z1512,(R Z2460 u47 47),Z3719⟩,⟨Z964,(R u98 Z1837 98),(R u119 Z2727 119),Z3886⟩⟩,⟨⟨⟨Z277,(R Z4028 u23 23),Z277,Z277⟩,Z1251,(R Z2112 u97 97),(R u126 Z3221 126)⟩,⟨⟨Z546,Z4139,Z546,Z546⟩,Z1412,Z2265,Z3559⟩,⟨(R u15 Z785 15),(R Z1629 u31 31),(R Z2538 u97 97),Z3761⟩,⟨(R u82 Z1009 82),(R (R Z1900 u97 97) u103 103),(R u127 (R u119 Z2850 119) 127),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3943 u23 23) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1077 18),Z1955,Z2948⟩,⟨⟨Z402,Z4056,Z402,Z402⟩,(R u18 Z1296 18),Z2170,Z3323⟩,⟨Z613,Z1440,(R (R Z2325 u111 111) u125 125),Z3617⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),(R u119 Z2627 119),Z3826⟩⟩,⟨⟨⟨Z184,Z3984,Z184,Z184⟩,Z1156,(R u56 Z2025 56),Z2995⟩,⟨⟨(R u65 Z440 65),Z4077,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1334 82),(R (R Z2222 u111 111) u123 123),Z3439⟩,⟨(R u15 Z634 15),Z1481,(R u126 Z2361 126),Z3680⟩,⟨Z917,(R u34 Z1800 34),Z2693,Z3860⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4012,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1214,Z2086,Z3097⟩,⟨⟨(R u15 Z518 15),Z4124,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1391 u123 123),Z2247,Z3496⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1527,Z2479,Z3726⟩,⟨(R u18 Z971 18),Z1850,(R u119 Z2739 119),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4034,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1262,(R u34 Z2119 34),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z558,Z4144,Z558,Z558⟩,Z1418,Z2269,Z3574⟩,⟨Z789,Z1644,(R u34 (R u18 Z2560 18) 34),Z3765⟩,⟨Z1021,(R u34 Z1910 34),(R u56 Z2873 56),(R Z3922 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
