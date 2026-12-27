import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s2518805 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 100066161770526) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123708011454617) (lf 811075) (lf 15906660523)) (node (node (lf 25840603750411) (lf 119859653066816) (lf 25840603750411) (lf 25840603750411)) (lf 102816082649227) (lf 14027415695) (lf 16711884985)) (node (lf 30238650343447) (lf 1466419) (lf 14430134471) (lf 3277107)) (node (lf 120407194820755) (lf 136902151184553) (lf 139103053766869) (lf 3211625))) (node (node (node (lf 79187223900077411688054791) (lf 12483584058) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1417385) (lf 15503777927) (lf 16980484301)) (node (node (lf 11745353871) (lf 136353804124246) (lf 11745353871) (lf 11745353871)) (lf 11879686285) (lf 14027399313) (lf 139104597278908)) (node (lf 100615582834823) (lf 4094107701) (lf 103972048106303450790821912) (lf 3277117)) (node (lf 14832279693) (lf 103366643826842) (lf 1585320401323098144) (lf 3539315))) (node (node (node (lf 110511187370119) (lf 100067235512366) (lf 110511187370119) (lf 110511187370119)) (lf 100617059360903) (lf 14027399305) (lf 203417436569650)) (node (node (lf 7674638256168252850316) (lf 138555109113976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524510375) (lf 102157552558725185994768402) (lf 3522823)) (node (lf 84122774184073) (lf 11437233557518980268054) (lf 9150593986187843240136) (lf 3211591)) (node (lf 87971601793166) (lf 139101174472891) (lf 958565) (lf 3383707))) (node (node (node (lf 13624254603) (lf 123157516910646) (lf 13624254603) (lf 13624254603)) (lf 15637749927) (lf 7315497035) (lf 2039991)) (node (lf 12013756563) (lf 106114751783085) (lf 14564368595) (lf 3178789)) (node (lf 32437673615371) (lf 66524816023605) (lf 120960977551514) (lf 3490139)) (node (lf 12953329823) (lf 1441187618913452080) (lf 15504007335) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 117658348077086) (lf 1204363) (lf 1204363)) (lf 352291) (lf 1745097) (lf 15839543466)) (node (node (lf 87420906365063) (lf 136352327729216) (lf 87420906365063) (lf 87420906365063)) (lf 6862972516324592599178) (lf 13960298638) (lf 2072701)) (node (lf 47830836371475) (lf 92484965266054652776169490) (lf 972895731106496662) (lf 3424567)) (node (lf 120409073868947) (lf 9150418326558640242840) (lf 16980353243) (lf 3309933))) (node (node (node (lf 10134610055) (lf 14362001443) (lf 10134610055) (lf 10134610055)) (lf 1368103) (lf 5973286983) (lf 24562679854)) (node (node (lf 82209907429036952849072136) (lf 126458467762266) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218125) (lf 15101206733) (lf 3187075)) (node (lf 100615985488007) (lf 12685058227) (lf 123709622509769) (lf 3440961)) (node (lf 990895282853200020) (lf 1548349) (lf 123709622460577) (lf 3424633))) (node (node (node (lf 900812294115631238) (lf 117659421818926) (lf 900812294115631238) (lf 900812294115631238)) (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 8389599349)) (node (lf 1812111379) (lf 96768768688294) (lf 119861130461395) (lf 3277077)) (node (lf 101715094462601) (lf 1396146124410372118) (lf 51133398278171) (lf 3342667)) (node (lf 18144022437905) (lf 139100906021037) (lf 7047274567) (lf 10939924496))) (node (node (node (lf 11476885643) (lf 138550679928886) (lf 11476885643) (lf 11476885643)) (lf 15637881001) (lf 14027432139) (lf 136354878636214)) (node (lf 1243039680132456466) (lf 11879702697) (lf 14832836821) (lf 3309861)) (node (lf 50031738707979) (lf 94300641405253634983526424) (lf 53332555817045) (lf 3375457)) (node (lf 123705863954585) (lf 106115557171377) (lf 1908841) (lf 102264782405656)))) (node (node (node (node (lf 1105927) (lf 126454441230366) (lf 1105927) (lf 1105927)) (lf 1400995) (lf 56630687883271) (lf 1941613)) (node (node (lf 10671497359) (lf 15033172035) (lf 10671497359) (lf 10671497359)) (lf 7315234859) (lf 53331750395921) (lf 1711436585663037500)) (node (lf 47832447049751) (lf 102816619585683) (lf 66526963769431) (lf 3277113)) (node (lf 14832378011) (lf 33539064422427) (lf 15101305037) (lf 3244399))) (node (node (node (lf 13355901063) (lf 15033172003) (lf 13355901063) (lf 13355901063)) (lf 56628540203047) (lf 7047159881) (lf 15839592656)) (node (node (lf 88520417992841) (lf 126458870415456) (lf 88520417992841) (lf 88520417992841)) (lf 3288719403) (lf 123709085524113) (lf 3326211)) (node (lf 7895918115861830975622) (lf 12416622741) (lf 119311441666201) (lf 3547567)) (node (lf 1302559) (lf 68723570860085) (lf 123709555343520) (lf 3187075))) (node (node (node (lf 1812062219) (lf 126455514972206) (lf 1812062219) (lf 1812062219)) (lf 3825541159) (lf 1679563) (lf 139104933028021)) (node (lf 5570256915) (lf 96218677297294) (lf 1744981) (lf 3522841)) (node (lf 7969714099905612644488) (lf 35737953558581) (lf 1558296054712582170) (lf 3408215)) (node (lf 53328528793617) (lf 12953559213) (lf 6912794663) (lf 105562780467216))) (node (node (node (lf 11611021453) (lf 119859250413626) (lf 11611021453) (lf 11611021453)) (lf 32438747504683) (lf 14832771277) (lf 1693419988130267192)) (node (lf 14295408787) (lf 106114751766673) (lf 9003002018649834406036) (lf 3309867)) (node (lf 12550660251) (lf 106115288719529) (lf 68725718605901) (lf 3514795)) (node (lf 10805780625) (lf 869298094524989600) (lf 16712016103) (lf 119856968712216)))) (node (node (node (node (lf 2617368583) (lf 11678277678) (lf 2617368583) (lf 2617368583)) (lf 10773348927599370633250) (lf 13490512007) (lf 1941709)) (node (node (lf 11745222795) (lf 119861129461846) (lf 11745222795) (lf 11745222795)) (lf 11879686315) (lf 1712333) (lf 139104664527037)) (node (lf 118207768879251) (lf 3825639475) (lf 66526426865689) (lf 3440955)) (node (lf 12684845197) (lf 1414162721943142426) (lf 9298167940976811344076) (lf 3359091))) (node (node (node (lf 40133852274697) (lf 16643981347) (lf 40133852274697) (lf 40133852274697)) (lf 96218610196615) (lf 15638012103) (lf 15570960560)) (node (node (lf 114910844559501) (lf 16643981413) (lf 114910844559501) (lf 114910844559501)) (lf 3154468903) (lf 5839167571) (lf 3482023)) (node (lf 48932092846103) (lf 1499191) (lf 136904298930377) (lf 3260741)) (node (lf 1288046537603203086) (lf 11658900734477227950124) (lf 15436898466) (lf 3416479))) (node (node (node (lf 5033385995) (lf 105565330604086) (lf 5033385995) (lf 5033385995)) (lf 7046897705) (lf 1663115) (lf 136355885252788)) (node (lf 12013707411) (lf 35737416622097) (lf 5704933397) (lf 3440927)) (node (lf 7969822190145161560200) (lf 66524816023607) (lf 120410684874907) (lf 3293529)) (node (lf 53330676293657) (lf 16980091053) (lf 15638257863) (lf 123154966773776))) (node (node (node (lf 1171471) (lf 136351925076026) (lf 1171471) (lf 1171471)) (lf 102816082665643) (lf 14832738445) (lf 16712114393)) (node (lf 14295670933) (lf 12953460905) (lf 1540279456911474710) (lf 3457327)) (node (lf 12550627467) (lf 106115288703129) (lf 123709890978005) (lf 3228003)) (node (lf 15100813457) (lf 106115221553312) (lf 16712016041) (lf 138548666662936))))) (node (node (node (node (node (lf 1138823) (lf 102265185058846) (lf 1138823) (lf 1138823)) (lf 123708011454609) (lf 630857) (lf 15906463915)) (node (node (lf 25840603750407) (lf 123158187999296) (lf 25840603750407) (lf 25840603750407)) (lf 12550791339) (lf 13624729743) (lf 136905641238745)) (node (lf 47830836387863) (lf 3691421747) (lf 118211661586583) (lf 3326259)) (node (lf 102815008776331) (lf 136902151184537) (lf 14832853205) (lf 3309929))) (node (node (node (lf 9597689991) (lf 12885426211) (lf 9597689991) (lf 9597689991)) (lf 1482921) (lf 1035945575462789254) (lf 16980484269)) (node (node (lf 6420178585566483398790) (lf 138552827412566) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906250925) (lf 1843409) (lf 139104060407996)) (node (lf 118207768879239) (lf 7852204085) (lf 123709622509781) (lf 3350935)) (node (lf 14832607381) (lf 103366643761306) (lf 1585320401323032608) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 102266258800686) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 15638143177) (lf 203417436438578)) (node (lf 7674638256168252850312) (lf 97318524510351) (lf 120410953392339) (lf 3293449)) (node (lf 101715094462613) (lf 1396146674501828646) (lf 8265118743802991411352) (lf 3293511)) (node (lf 87971601760398) (lf 12685107381) (lf 1892455) (lf 83572547584016))) (node (node (node (lf 10403045515) (lf 12214640694) (lf 10403045515) (lf 10403045515)) (lf 12416589993) (lf 6241787981) (lf 1892567)) (node (lf 14161240211) (lf 97318524526737) (lf 14832804051) (lf 3195173)) (node (lf 50029859659787) (lf 35737953443865) (lf 990912328639266970) (lf 3539291)) (node (lf 15100813471) (lf 1441187618913452064) (lf 127008828350631) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 119857371365406) (lf 1335435) (lf 1335435)) (lf 417827) (lf 1745101) (lf 129757540335786)) (node (node (lf 96216999387271) (lf 138551351017536) (lf 96216999387271) (lf 96216999387271)) (lf 1417261) (lf 13960265870) (lf 68727329366077)) (node (lf 47832446984211) (lf 102816619602099) (lf 1777753) (lf 3506487)) (node (lf 120409073868939) (lf 1531963) (lf 139103322218709) (lf 3342701))) (node (node (node (lf 11208351879) (lf 14362632278) (lf 11208351879) (lf 11208351879)) (lf 30239724216359) (lf 5973352521) (lf 15906709713)) (node (node (lf 79724190736521) (lf 136354072559706) (lf 79724190736521) (lf 79724190736521)) (lf 8707709976289488486540) (lf 123709085556881) (lf 3227907)) (node (lf 118208171532423) (lf 12148170901) (lf 136904298930391) (lf 3473729)) (node (lf 990895282853200012) (lf 35738222026805) (lf 123709823844560) (lf 3449251))) (node (node (node (lf 900812294652502150) (lf 119858445107246) (lf 900812294652502150) (lf 900812294652502150)) (lf 8486322021408760414342) (lf 1663051) (lf 8121131093)) (node (lf 3422724115) (lf 792729753094504590) (lf 117661972979858) (lf 3375385)) (node (lf 101715094446217) (lf 12416639143) (lf 51133398212635) (lf 3211601)) (node (lf 35736342749209) (lf 16980091067) (lf 7047274535) (lf 95667175669776))) (node (node (node (lf 13624369291) (lf 105565599039546) (lf 13624369291) (lf 13624369291)) (lf 15637749897) (lf 14832738507) (lf 2039929)) (node (lf 10268876947) (lf 106114751783057) (lf 16443449557) (lf 3326245)) (node (lf 10404369013426299748362) (lf 94300641436780481642561560) (lf 53332555817037) (lf 3408225)) (node (lf 106113677910161) (lf 106115557171361) (lf 66527500755017) (lf 105563317338136)))) (node (node (node (node (lf 1006706695) (lf 136350046027806) (lf 1006706695) (lf 1006706695)) (lf 1466531) (lf 12027736542807803314182) (lf 68726792233005)) (node (node (lf 11745239183) (lf 15435874371) (lf 11745239183) (lf 11745239183)) (lf 4094042157) (lf 53331750363153) (lf 1711436585662906428)) (node (lf 47832446984199) (lf 819754100241744018) (lf 53332287348761) (lf 3326265)) (node (lf 10403094669) (lf 1414163272303001642) (lf 16980386013) (lf 3285391))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 56628540137479) (lf 7047028745) (lf 15839592624)) (node (node (lf 97316511015049) (lf 136354475212896) (lf 97316511015049) (lf 97316511015049)) (lf 26941189316623) (lf 14027399313) (lf 3350935)) (node (lf 7896026202252887867526) (lf 16443187381) (lf 136904298930389) (lf 3178821)) (node (lf 1288047087694594070) (lf 68723570860077) (lf 1013430876934635680) (lf 3219847))) (node (node (node (lf 2885804043) (lf 136351119769646) (lf 2885804043) (lf 2885804043)) (lf 3825606697) (lf 14698520779) (lf 139104664330421)) (node (lf 5570453523) (lf 1450033) (lf 5973385299) (lf 3244315)) (node (lf 7969822190145161576596) (lf 66524279136309) (lf 1558295504352788506) (lf 3424599)) (node (lf 53330676293663) (lf 139101174472877) (lf 15638257891) (lf 9664225296))) (node (node (node (lf 13758505101) (lf 123157785346106) (lf 13758505101) (lf 13758505101)) (lf 32438747488267) (lf 15906513101) (lf 1693419988130136120)) (node (lf 12147957909) (lf 12953460909) (lf 1761367) (lf 3326251)) (node (lf 14698143899) (lf 106115288719513) (lf 68725987057749) (lf 3539297)) (node (lf 12953329817) (lf 106115490054320) (lf 15638257865) (lf 123155503644696)))) (node (node (node (node (lf 4764852231) (lf 12214255651) (lf 4764852231) (lf 4764852231)) (lf 1384611) (lf 118210990497927) (lf 1941677)) (node (node (lf 96217938911367) (lf 123159664394326) (lf 96217938911367) (lf 96217938911367)) (lf 12684992683) (lf 14027432081) (lf 139104127525053)) (node (lf 87421443301511) (lf 4094074931) (lf 66526963769417) (lf 3473723)) (node (lf 14832328845) (lf 103916399583387) (lf 1843297) (lf 3391859))) (node (node (node (lf 9740205152083657228297) (lf 16644333688) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 127005338443943) (lf 13490512009) (lf 7852548147)) (node (node (lf 114910844690577) (lf 16912449637) (lf 114910844690577) (lf 114910844690577)) (lf 3154468879) (lf 6107603027) (lf 3514795)) (node (lf 48932092911641) (lf 31339772796967) (lf 123709622395033) (lf 3293509)) (node (lf 87421577519247) (lf 106115557187765) (lf 827491) (lf 3441021))) (node (node (node (lf 5033517067) (lf 12214362166) (lf 5033517067) (lf 5033517067)) (lf 11879653543) (lf 14698504331) (lf 138554908508340)) (node (lf 10403111059) (lf 35737416605713) (lf 6241853525) (lf 3473695)) (node (lf 1269787) (lf 66524279136297) (lf 120960977617098) (lf 3359067)) (node (lf 53330676293649) (lf 9298023808194401697964) (lf 15638257831) (lf 126453501706256))) (node (node (node (lf 17043571204107) (lf 138550948364346) (lf 17043571204107) (lf 17043571204107)) (lf 11745468587) (lf 15906480269) (lf 16712114361)) (node (lf 1237015) (lf 11879653521) (lf 1540279456911376406) (lf 3522863)) (node (lf 14698111115) (lf 136902151184565) (lf 123709890977997) (lf 3309923)) (node (lf 15101075617) (lf 581699) (lf 15638012073) (lf 10603487262))))) (node (node (node (node (node (lf 1204359) (lf 105563719991326) (lf 1204359) (lf 1204359)) (lf 1335331) (lf 11953940565911115726914) (lf 15235375275)) (node (node (lf 87420906365067) (lf 12885729344) (lf 87420906365067) (lf 87420906365067)) (lf 11745452171) (lf 13960298694) (lf 136905641107641)) (node (lf 47832447000599) (lf 3959873587) (lf 14430134423) (lf 3359031)) (node (lf 120407194820747) (lf 136901614182553) (lf 139103053766861) (lf 3342697))) (node (node (node (lf 11208302727) (lf 12886237248) (lf 11208302727) (lf 11208302727)) (lf 1482925) (lf 1646665) (lf 139104127393965)) (node (node (lf 1187857) (lf 123159932829786) (lf 1187857) (lf 1187857)) (lf 12684992653) (lf 15101206673) (lf 1139544861982818492)) (node (lf 100615985488019) (lf 7852236853) (lf 136903762043093) (lf 3375425)) (node (lf 846764701211852940) (lf 846779546229620890) (lf 1585320401054597152) (lf 3375481))) (node (node (node (lf 110511187435657) (lf 105564793733166) (lf 110511187435657) (lf 110511187435657)) (lf 127005338427527) (lf 14564270217) (lf 203416228479026)) (node (lf 7674638256168252833928) (lf 97318524477583) (lf 118211795902611) (lf 3457297)) (node (lf 119307280507029) (lf 1396146674501828630) (lf 9150562459341049888920) (lf 3342663)) (node (lf 87421510402190) (lf 139100906021045) (lf 7047274595) (lf 86871082516496))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (lf 11879653513) (lf 7315529805) (lf 1892535)) (node (lf 14161436819) (lf 11879702701) (lf 16443416787) (lf 3227941)) (node (lf 50031738740763) (lf 66524816023593) (lf 120410617757850) (lf 3244381)) (node (lf 88521357598865) (lf 1441187618913386528) (lf 15503777959) (lf 95667712540696)))) (node (node (node (node (lf 1335443) (lf 123155906297886) (lf 1335443) (lf 1335443)) (lf 811043) (lf 14228750536) (lf 15839346858)) (node (node (lf 9731956871) (lf 14362001475) (lf 9731956871) (lf 9731956871)) (lf 3288703019) (lf 13557612686) (lf 68727329235005)) (node (lf 30238650327047) (lf 100617462112403) (lf 53332287348821) (lf 3522871)) (node (lf 8043618172539877081226) (lf 33539064487979) (lf 15101305045) (lf 3162479))) (node (node (node (lf 13355835527) (lf 14630469667) (lf 13355835527) (lf 13355835527)) (lf 56628540153895) (lf 7047094345) (lf 15906709681)) (node (node (lf 97316511015053) (lf 138553095848026) (lf 97316511015053) (lf 97316511015053)) (lf 1433647) (lf 14027432081) (lf 3260675)) (node (lf 118209782210711) (lf 16443154611) (lf 123709622509721) (lf 3506497)) (node (lf 990895282450497676) (lf 35738222026797) (lf 123709823844512) (lf 3506553))) (node (node (node (lf 900812294652559497) (lf 123156980039726) (lf 900812294652559497) (lf 900812294652559497)) (lf 1384489) (lf 1486229663507824650) (lf 8389566517)) (node (lf 1812127763) (lf 96768768688270) (lf 119860996235410) (lf 3424537)) (node (lf 119309428007061) (lf 828762948696850582) (lf 1558296054712647754) (lf 3162451)) (node (lf 53328528793625) (lf 12953559221) (lf 6913024071) (lf 100065222246416))) (node (node (node (lf 13624500363) (lf 12482797626) (lf 13624500363) (lf 13624500363)) (lf 8560118009301034123400) (lf 15906480331) (lf 66528305946681)) (node (lf 117108257235091) (lf 12953460911) (lf 14564368533) (lf 3309863)) (node (lf 10671579283) (lf 106115288719541) (lf 68725987057755) (lf 3440993)) (node (lf 123705863954577) (lf 106115557105825) (lf 66527500754985) (lf 10201096216)))) (node (node (node (node (lf 2617319431) (lf 138549069316126) (lf 2617319431) (lf 2617319431)) (lf 1859747) (lf 14430052551) (lf 1639370194458083372)) (node (node (lf 96217938911371) (lf 16643981379) (lf 96217938911371) (lf 96217938911371)) (lf 7315267629) (lf 1513254010118275088) (lf 1711436585126035516)) (node (lf 87421443301523) (lf 837768498751226002) (lf 66526426882073) (lf 3359035)) (node (lf 12684845205) (lf 1414163272303001626) (lf 16980353237) (lf 3342703))) (node (node (node (lf 7305658333200028598407) (lf 15435874339) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88859811084653856798556166) (lf 14027399367) (lf 129757943038128)) (node (node (lf 114908697059465) (lf 138553498501216) (lf 114908697059465) (lf 114908697059465)) (lf 3288719399) (lf 15101206673) (lf 3416479)) (node (lf 7896026205551422750854) (lf 16443220149) (lf 123709622493337) (lf 3195205)) (node (lf 1288047087694594062) (lf 68723839311925) (lf 1859683) (lf 3375485))) (node (node (node (lf 5033287691) (lf 138550143057966) (lf 5033287691) (lf 5033287691)) (lf 7046832169) (lf 1794251) (lf 138555110105300)) (node (lf 10134659219) (lf 35737416622125) (lf 6241820755) (lf 3359007)) (node (lf 7969822186296669536392) (lf 35737953558569) (lf 121510733439179) (lf 3490135)) (node (lf 35736342700049) (lf 16980123837) (lf 128108608643271) (lf 117657408552976))) (node (node (node (lf 13758734477) (lf 12483076154) (lf 13758734477) (lf 13758734477)) (lf 10994466657705893576714) (lf 14027432077) (lf 1693419987324829752)) (node (lf 14295441557) (lf 11879686289) (lf 48934106587159) (lf 3359023)) (node (lf 12550627475) (lf 136902151184567) (lf 68725987057741) (lf 3162467)) (node (lf 15100813465) (lf 106115490054304) (lf 15638257833) (lf 126454038577176)))) (node (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 15503909063) (lf 16980484301)) (node (node (lf 10671480967) (lf 14362124374) (lf 10671480967) (lf 10671480967)) (lf 15906218155) (lf 15101206729) (lf 139104597410012)) (node (lf 100615985504407) (lf 3557187605) (lf 66526963769369) (lf 3506491)) (node (lf 14832607393) (lf 846779546229620890) (lf 53332555800657) (lf 3424627))) (node (node (node (lf 84122371432583) (lf 16912449571) (lf 84122371432583) (lf 84122371432583)) (lf 100616656707719) (lf 14564335817) (lf 7852417075)) (node (node (lf 6493974569610265067656) (lf 136354877866086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3154436111) (lf 6107619411) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 31339772698647) (lf 136904298930329) (lf 3342661)) (node (lf 720663361889681550) (lf 106115557187757) (lf 860261) (lf 3506557))) (node (node (node (lf 9597722763) (lf 117659958689846) (lf 9597722763) (lf 9597722763)) (lf 12416524455) (lf 5436448843) (lf 2040039)) (node (lf 12013723795) (lf 35737416572945) (lf 6241820693) (lf 3490079)) (node (lf 32437673615379) (lf 66524279136281) (lf 990912328639266970) (lf 3391835)) (node (lf 10805829785) (lf 1581121) (lf 128108608413863) (lf 136349106503696))) (node (node (node (lf 17043571204103) (lf 12885450816) (lf 17043571204103) (lf 17043571204103)) (lf 102815948431499) (lf 8707854109071898132620) (lf 16712016089)) (node (lf 17044108140563) (lf 12953460881) (lf 1540278906820018198) (lf 3211569)) (node (lf 14698373275) (lf 136901614280857) (lf 139103322218715) (lf 3342691)) (node (lf 106113677861009) (lf 614467) (lf 1117020816129196200) (lf 10940039198))))) (node (node (node (node (node (lf 1335431) (lf 10603749406) (lf 1335431) (lf 1335431)) (lf 319523) (lf 1679561) (lf 15839543498)) (node (node (lf 9731956875) (lf 126456722931776) (lf 9731956875) (lf 9731956875)) (lf 12550758539) (lf 114362766901390) (lf 1121530463204868280)) (node (lf 30238650327059) (lf 3691405331) (lf 14430036119) (lf 3408183)) (node (lf 120409073901723) (lf 9150449853405433594024) (lf 14832853197) (lf 3244397))) (node (node (node (lf 13355786375) (lf 1335363) (lf 13355786375) (lf 13355786375)) (lf 98967590600866) (lf 5436416071) (lf 843823)) (node (node (lf 82209907429036952849072140) (lf 14630559834) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906349229) (lf 1712273) (lf 3162371)) (node (lf 118208171532435) (lf 12416622771) (lf 119311441764505) (lf 3408193)) (node (lf 990879889287708812) (lf 102816283967642) (lf 123709890961569) (lf 3408249))) (node (node (node (lf 900803498022609030) (lf 11677491246) (lf 900803498022609030) (lf 900803498022609030)) (lf 6715398561535624495238) (lf 15638012041) (lf 2007157)) (node (lf 1204243) (lf 96218744414351) (lf 120410953375891) (lf 3178773)) (node (lf 119307817394327) (lf 1396146674501730326) (lf 1794139) (lf 3162443)) (node (lf 1318945) (lf 12685107373) (lf 57731273482279) (lf 9663963152))) (node (node (node (lf 13624270987) (lf 136351656640566) (lf 13624270987) (lf 13624270987)) (lf 15637815465) (lf 7315628109) (lf 1761463)) (node (lf 7748434236364146507923) (lf 106114751783081) (lf 14295916693) (lf 3260709)) (node (lf 50031738707987) (lf 66524816023577) (lf 1810525) (lf 3318163)) (node (lf 106113677910169) (lf 1441187618644951072) (lf 1044962122311188646) (lf 100065759117336)))) (node (node (node (node (lf 89070240874630) (lf 10604027934) (lf 89070240874630) (lf 89070240874630)) (lf 1368227) (lf 1630279) (lf 15168258218)) (node (node (lf 96217938927759) (lf 14630469699) (lf 96217938927759) (lf 96217938927759)) (lf 4094009387) (lf 1712209) (lf 1711436585663037532)) (node (lf 47830836371463) (lf 102816485367955) (lf 53332287348809) (lf 3211577)) (node (lf 12684894363) (lf 33539064487963) (lf 139103322218701) (lf 3211631))) (node (node (node (lf 11208417415) (lf 14631067738) (lf 11208417415) (lf 11208417415)) (lf 30239724199943) (lf 5436416009) (lf 15906513073)) (node (node (lf 114908697059469) (lf 15033213024) (lf 114908697059469) (lf 114908697059469)) (lf 26941189349415) (lf 15101206729) (lf 3293443)) (node (lf 6715326495144419672198) (lf 12685090997) (lf 136903762043081) (lf 3522881)) (node (lf 990895282853150860) (lf 68723839311931) (lf 123709823778976) (lf 3539321))) (node (node (node (lf 1812045835) (lf 11677769774) (lf 1812045835) (lf 1812045835)) (lf 3288670247) (lf 14698520779) (lf 139104933028053)) (node (lf 3422740499) (lf 96768768655502) (lf 119861130453138) (lf 3490073)) (node (lf 6789122479188201341064) (lf 1515577) (lf 1558296054712647706) (lf 3359063)) (node (lf 35736342749201) (lf 139101174472885) (lf 6913024039) (lf 102264245534736))) (node (node (node (lf 9731940491) (lf 117660227125306) (lf 9731940491) (lf 9731940491)) (lf 1400875) (lf 13758980237) (lf 1693419988130267224)) (node (lf 12147925139) (lf 11879702673) (lf 16443482325) (lf 3244331)) (node (lf 10671579275) (lf 101717107974297) (lf 68725718605909) (lf 3490145)) (node (lf 123708011454623) (lf 106115288670369) (lf 13282128667113555558440) (lf 117657945423896)))) (node (node (node (node (lf 4764803079) (lf 11677319203) (lf 4764803079) (lf 4764803079)) (lf 368681) (lf 15503794375) (lf 2072813)) (node (node (lf 10671480971) (lf 16912449603) (lf 10671480971) (lf 10671480971)) (lf 7315365933) (lf 15101206733) (lf 139104664527069)) (node (lf 100615582834835) (lf 1482805) (lf 66526963769429) (lf 3391803)) (node (lf 14832328853) (lf 1414163272302936090) (lf 16980353229) (lf 3482023))) (node (node (node (lf 1122313) (lf 15436374118) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 14564270279) (lf 15839396016)) (node (node (lf 97317584773263) (lf 15435874405) (lf 97317584773263) (lf 97317584773263)) (lf 3288719375) (lf 1728595) (lf 3449251)) (node (lf 1253401) (lf 9002857885867424759956) (lf 136903762026649) (lf 3227973)) (node (lf 1288047087694561294) (lf 68723839311917) (lf 13060754226330580041762) (lf 3391869))) (node (node (node (lf 2885902347) (lf 102266795671606) (lf 2885902347) (lf 2885902347)) (lf 3825541129) (lf 14698504331) (lf 138555110105268)) (node (lf 10403094675) (lf 35737416622121) (lf 7852433491) (lf 3408159)) (node (lf 7969822190145161576584) (lf 35737953558553) (lf 121510733439131) (lf 3539287)) (node (lf 53328528744465) (lf 16980091061) (lf 128108608643239) (lf 119856431841296))) (node (node (node (lf 918828891648401546) (lf 126456320278586) (lf 918828891648401546) (lf 918828891648401546)) (lf 10994520700901422022666) (lf 15906611405) (lf 16712114409)) (node (lf 117110136316053) (lf 106114751733905) (lf 1540279456911474758) (lf 3440943)) (node (lf 14698111123) (lf 101717107875993) (lf 12839366271999406669900) (lf 3195235)) (node (lf 12953329809) (lf 106115489988768) (lf 16712016073) (lf 136349643374616)))) (node (node (node (node (lf 4764917767) (lf 12482723875) (lf 4764917767) (lf 4764917767)) (lf 1482915) (lf 14430036103) (lf 16980484269)) (node (node (lf 11745222791) (lf 126458199326806) (lf 11745222791) (lf 11745222791)) (lf 12685025453) (lf 1712329) (lf 139104597409980)) (node (lf 118208171548823) (lf 7852171315) (lf 66526426767385) (lf 3522875)) (node (lf 12684796045) (lf 103366643826858) (lf 1585320401323098192) (lf 3506547))) (node (node (node (lf 92919001325703) (lf 16912769148) (lf 92919001325703) (lf 92919001325703)) (lf 127004935774343) (lf 15638077641) (lf 203417436569682)) (node (node (lf 7674566190327676371080) (lf 138553901154406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11142049619144025096206) (lf 6107586579) (lf 3383707)) (node (lf 84628054252200188107210760) (lf 30239992635415) (lf 136903761928345) (lf 3162439)) (node (lf 87971601793174) (lf 12953559227) (lf 893029) (lf 3539325))) (node (node (node (lf 10403029131) (lf 119858981978166) (lf 10403029131) (lf 10403029131)) (lf 11342766217) (lf 6241755211) (lf 2040023)) (node (lf 14161207443) (lf 11215841098488869093392) (lf 7852433429) (lf 3522847)) (node (lf 50029859659795) (lf 35737953542169) (lf 120960977617050) (lf 3440987)) (node (lf 10805829777) (lf 35738222010417) (lf 15504007367) (lf 138548129792016))) (node (node (node (lf 25840603766799) (lf 117660629778496) (lf 25840603766799) (lf 25840603766799)) (lf 12550774955) (lf 14027415751) (lf 16712016057)) (node (lf 17044108140551) (lf 7084346957107568115856) (lf 14564384967) (lf 3244337)) (node (lf 102815008776339) (lf 106115288604825) (lf 15101305051) (lf 3178857)) (node (lf 123705863905425) (lf 680003) (lf 15906660555) (lf 95668115193886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1222461c43d0819 0x1b52462c48d086a 0x231e39286d58f82 0x1eac37b48c98366) (w 0x232e28e87f48def 0x6ca466c8c707c9 0x126c24448cf82ca 0x1cba469c09311a3)) (q (w 0x23561f3872f8d7a 0x232e45e88cb1161 0x1b741f386bb0e59 0x23663d587a891af) (w 0xf9c33888db8e52 0x237e0b2887291bb 0x1bd2470c5310819 0x1eac3b646f58f82))) (q (q (w 0x1694472c7a911c7 0x59443b48e78ce6 0x1b543b448e99152 0x23b63e087a491d7) (w 0x23be35b87a90ce5 0xf9a38ac7c10e29 0x1c12478c67311b6 0x11542ad48ed91da)) (q (w 0x11a623488c291e7 0x128420648f58916 0x1af436f449b8936 0x23de14182d08dbf) (w 0x1b6a47cc16d0381 0x123247dc6f90f2e 0x44446748fd881e 0x24060bf83a091ff)))) (q (q (q (w 0x6d2481c11b0385 0x241e0e9890582ca 0x1f6247ac8f50919 0x70a484c1d3039e) (w 0x4b40e2490b83da 0x243e1ac8342921b 0x244621c85dd0bf9 0x1032489c3af07c1)) (q (w 0x245e21a89158932 0x24660e68101036d 0x246e14d829d0d3d 0xe4c48ec7150e49) (w 0x74c1d783e3123f 0x7cc0fa88829243 0x220c2be888a9247 0x185c31849259102))) (q (q (w 0x16bc2708468924f 0x11a62b0855f0b5a 0x10143b287a30e6d 0x185c30345778aee) (w 0xf9446381b68e6f 0x222c1df887a8ecb 0x24ae1bc82269253 0x21aa496c53b0b61)) (q (w 0x24a649483d50796 0x24be3db87b90ed5 0x6fa498c4a30b61 0x47c0e14933823e) (w 0x1ffc4998848926b 0x24de05081c09267 0x210249cc82b001d 0x1afc3da493b8142))))) (q (q (q (q (w 0x24fe1bb814e927b 0x1cb43b7c7710edd 0xfe24a1c5a31283 0x12bc2d8494585f2) (w 0x252635b8708928f 0x23ac2d1494b868e 0x1edc3dc8726929b 0x5dc0bd800e929f)) (q (w 0x254e3e0875a92a3 0x1aec38e49558ed2 0x25663dc871692af 0x255c3b0495b8dae) (w 0x20844a8887092af 0x20be417800e92bb 0x25740be817502f2 0x257e41f800e92bb))) (q (q (w 0x3a412c825001d 0x208400748339066 0x25860b6816f1043 0x1bac20286b30e79) (w 0x259624e840c92c7 0x16c44b3c58f0b16 0x107424249698b5a 0x25962bd896492d7)) (q (w 0x10342c784970b5d 0x25b64b4853b0a6a 0x25be2c7858b0819 0xf4c35182a307ed) (w 0x24ae1bf892a92e3 0xf92470c52711c1 0x28442549739282 0x1ae635c86f892eb)))) (q (q (q (w 0x1c1237cc4970819 0x236c33949778f82 0x25ee39783e492f3 0xd1c4bec9770e49) (w 0x260635d870a92ff 0x1d4a4c1c6dd068e 0x261e36c89858f56 0x1f043a7498989f6)) (q (w 0x1b624c6c7a51317 0x26041a4498f9292 0x36c09a49918dba 0x207640e800e9327) (w 0x26561b9811d029d 0xfda37dc6bd0df5 0x26661e9899785c2 0x21fc42e83591141))) (q (q (w 0x16162c2840c9337 0x219a4cec3050691 0x267e430885d0a22 0x1eda4d0c98b0ed1) (w 0x1aec36e49a38f72 0x220c1ac88b28d77 0x1ecc37146dd90c2 0x702387c2190e1e)) (q (w 0x20fc49549a5812e 0xb324d3c3bd0782 0x20ac11349a98142 0x26ae39984049057) (w 0x24ac1088213073d 0x20fe41f8226935b 0x1baa4d7c6270bdd 0x6fa359c2190d66)))))) (q (q (q (q (q (w 0x26c60bf86eb822a 0x20924d9c1e71329 0xa0c16449b5812e 0x26e604a81c4936f) (w 0x7124ddc2830c19 0xbb41f949bd8142 0x27064ac8706937f 0xc141ca49c3872a)) (q (w 0x271e0c081be938b 0x1d444e4c7b90eb9 0x20524e6c54f1397 0x1054245496792ce) (w 0x274625e854e939f 0xfda37bc6f70e11 0x274e1e9870985e6 0x122c24280670145))) (q (q (w 0x1214235840c93ab 0x26240db49d78b5e 0x276e3ff884913b3 0x4744ca8195037d) (w 0x26561b9820107ea 0x6da4eec4bd1151 0x1c3c1b449df91ae 0x206400743699172)) (q (w 0x245e48b863893c3 0x17f2124c20f0491 0x278e31b8633087e 0xb3a4f2c32d0629) (w 0x18e24f3c23705ce 0x214a4f4c43d0886 0x18324f5c8490a22 0x19ca4f6c29b054e)))) (q (q (q (w 0x108424549ef8c92 0x884112838893e3 0x27be3d289ee93e7 0xe4a4fac2d907cd) (w 0x1eac3ce47178e2e 0x1e624fbc7190f3b 0x27ee39289f98f82 0x27f608f81dd037d)) (q (w 0x27fe1108225070d 0x1edc500c6490d25 0x280e39387b78d6a 0x1a4c502c94f07c5) (w 0x120c4708508940f 0x131c08c8565089e 0x1e6c3dc87069413 0x24f649e87989417))) (q (q (w 0x1eea506c2690891 0x1ade3d486930d6e 0x1ea60958127001d 0x283e193832f0741) (w 0xd0a508c9a30f4d 0x1ec435346f78dee 0x86400086e11427 0x285e2f48670942b)) (q (w 0x19ca50cc64b0ce5 0x120431c4a1b8a3a 0x287e3248812943b 0x18da3cdc7b90f35) (w 0x19744504a2185a6 0x228c44f86491447 0x1afc3cc8640944b 0x289e39283010f33))))) (q (q (q (q (w 0x122514c0b3029d 0x198c4504a2b888a 0x197c44f4a2d917a 0x28b65168a2f8cba) (w 0xd3250fca1f1029 0x1a9c0004a318602 0x10d421146a78d52 0x5cc0f081c08d53)) (q (w 0x28d6018848a9467 0xd2251bc6490c85 0x122251cc3931382 0xd1251dc48d0d52) (w 0x1afc3828a3d860a 0x1c161d783e30e4a 0x28fe107821105a1 0x29061ab83590fed))) (q (q (w 0x2112521c91d072d 0xa22522c84106b2 0x1940be8951013e 0x291e24f840c92a3) (w 0x14042618477090a 0xe62280c5650ac2 0x1af438f4a49860a 0x1c7e30886948d7b)) (q (w 0x16e250dc35d1435 0x1c543da4a4b842a 0x293e04e81c2949b 0x2946034806b0c1d) (w 0x181a529c4550919 0x198c52584550a02 0x194033860e8a03 0x29561ac83e680cf)))) (q (q (q (w 0x190252bc6170c11 0x9bc1684a598c8e 0xcc1674a5b8452 0x297e14182cc94bb) (w 0x2012530c6170d39 0x197c42e4a6386b2 0xc143224a658cc2 0x1a403281c094cf)) (q (w 0x29ae32e85b894d3 0x1612536c6650b71 0x46428445858b02 0x27041c94a6f91c2) (w 0x1a8c19a869c9383 0xa6c14f82cc94e3 0x29d612d82cc94e7 0xb4412d802f0495))) (q (q (w 0xcb432c4a77859a 0x29ee1b883f294f3 0x18c253ec49f0915 0x18443184a7f8be6) (w 0x2a0e27786a29503 0x1ccc3a6c7b10e99 0x2a1e3238672950b 0x2592544c7b10e8d)) (q (w 0x128c2d549658af2 0x27405089e09517 0x18c4ba8181151b 0xb3a4bac1c3037e) (w 0x2744814a8f85a6 0x2a462f485e69207 0x9b2549c3c10d41 0x222254ac43b0872))))))) (q (q (q (q (q (q (w 0xbc0e24a9786ba 0x15ec2064a99813a 0x2a76274840c9537 0x121254fc0a10911) (w 0x1ad438b4aa1882a 0x26d235ac70704de 0x99c2fe4717813a 0x10324dac6310c6e)) (q (w 0x14a42064aa389d6 0x78c2d74aa58a46 0x2aa62518636954f 0x2882555c5390819) (w 0x138c2064a218c22 0x2a6e2bc8a9a955b 0x1924557c5150ce5 0x2ace27184cc9563))) (q (q (w 0x1be255ac28505a1 0x28424646f9893a 0x2ae62518484956f 0xfda3f1c7e3001d) (w 0x1a5255dc3f9065e 0x1cca35fc6bf0f6a 0x284e20280011426 0xe2210dc21b001d)) (q (w 0x2af61fb83f504c6 0x86255fc0850381 0x10f42d6496392c6 0xea43514ac18b5e) (w 0x2b16275869c9587 0x1682563ca950845 0x25c0e1497392e6 0x2b2e0f489b09593)))) (q (q (q (w 0x1f32566c4550909 0x2b464208acf80fe 0x292a569c1030365 0x1ee436b45e38bc6) (w 0x16e633185b88f73 0x6da56ac95b072d 0xf8a56bc345131e 0x61c1d0497992f2)) (q (w 0x153435f875a95b3 0x1d6e17c86328d7f 0x169256dc5f10c71 0xfd24d0c4fb1342) (w 0x1ee43ae4add83e6 0x5942a888cf0ebb 0x1ec43a3844c8f73 0x10323a3c4050e66))) (q (q (w 0x18e256fc53b0a6a 0x19d4570c2d30bd2 0x2aaa571c36707ce 0xcd41cf4aab8a66) (w 0x23ac2d24ae5865a 0x1542574c1b515cf 0x29d41684aeb8ada 0x122c01589d494eb)) (q (w 0x1ac031848895db 0x153c4aa85a095df 0x18fc3b8879e95e3 0x1c8c3a44af38ec2) (w 0x2bd6000844d0d62 0x2bde228861d0c0d 0x70257cc1e50385 0x71c1f14afb82e6))))) (q (q (q (q (w 0x26064c0875495fb 0x6cc57fc98f0689 0x14dc08287e49603 0x1d4c47185a09607) (w 0x2c164c381b691c7 0x2b9c0d94b0789f2 0x4444c481b295cf 0x7340b787fe9313)) (q (w 0x2c2e12d82489613 0x1f92586c3d507e9 0xf2c42a4b0f839a 0xefc56e4b118ada) (w 0x1cf639e84049627 0x2c5633885cb068d 0x1a3a58bc94f0d29 0x1dc43aa4b19925e))) (q (q (w 0x11e023826c8eab 0x702495c92b07f1 0x1cc43864b1b838e 0x2c7624784848e1b) (w 0xb42424b1f881e 0x9a41fc4b218912 0x2c82591c2f90c72 0xe7c4214b258946)) (q (w 0x2ca60e385ae964f 0x1ffa595c2f907e5 0x108a596c7cb0122 0x2c9a597c4851642) (w 0x6ca593c3a9075e 0x1ec43994b318222 0x24aa399c4050eea 0x21143e587e505fa)))) (q (q (q (w 0x71c0e981d1039a 0x261427c492b9032 0x2cba59ac76d1667 0x167c2a6848f0896) (w 0x1f043d587690ebe 0x1ffa3a7c74f0ea6 0x1ea408c8753961e 0x2cba3e0c819001e)) (q (w 0x103437c8b0f88a2 0x114c2bd855a966f 0x2cee0b285509673 0x2cb239dc73b0809) (w 0x3a596c1d303b6 0x1ea40e1816d0112 0x24cc3ff87cb02de 0x20640e381d303b6))) (q (q (w 0x2a1420247a989e6 0x2a161f288449033 0x74442282fd0f95 0x1dc43b04b3d83a6) (w 0x2cfe0c585648ec3 0x6b25a0c1110689 0x3d42784b4380ee 0x2d1646d83e289e3)) (q (w 0x16c25a3c3a907e5 0xe825a4c5af09d2 0x17a43194b4b877e 0xf9c33a82d3169b) (w 0x2d3e4228a4503b6 0x16925a8c5e90cdd 0x29343494b53891e 0x2d5e2f8863096ab)))))) (q (q (q (q (q (w 0x91a18ac2130629 0x84c1894247841e 0xa2610882888627 0x2792125c20f0495) (w 0x25c54649e58426 0x29ae10a8a6a951b 0x16e2536c21514d9 0x82413a45b9842a)) (q (w 0x17be2de85ee84eb 0x9da226c3fd0899 0x82c18442778412 0x18562df86148613) (w 0x8d2260c3ff0981 0xfec2094235840e 0x16de10685b68827 0x2ad24d7c5bd135d))) (q (q (w 0x269c4d64b59812a 0x26b651f8a76934f 0x25421b4c83906d1 0xff457a49518422) (w 0x29de0e488ce947f 0x2357c6af0001 0x1aac00046b18d62 0x635680008d57)) (q (w 0x862010c6c10041 0x1b8c10c46ad8dc2 0x1b8637282188d83 0x862371c6e70431) (w 0x1cd420242198dd2 0x101639c84048dcb 0x18a2373c7910c51 0x1e5431446e98f1e)))) (q (q (q (w 0x18a63c686288e6b 0x1b12366c7ab0d99 0x1dc436746c58f2e 0x1b4639886d08d9f) (w 0x1dd2010c7310041 0x1ec439f47318f62 0x18a63d886288e73 0x1b0239fc7b30eed)) (q (w 0x1ecc37246c18f66 0x1dc63d187788dcb 0x1b82355c7a30d55 0x1e4c00046e18f46) (w 0x1b8e3c986e28003 0x1b0a202c7930809 0x1d9c3a146c38ece 0x1d663b387588e87))) (q (q (w 0x1cea357c7670d5d 0x1c8c379473b8ece 0x1c0e39187028de7 0x1ac2389c7230e25) (w 0x83c00746b18e46 0x87e10f800e841f 0x3a10ac215001d 0x8440074205840a)) (q (w 0x84e109800e8423 0x3a10ec21d001d 0x1ff40074723904e 0x1dd641b800e8ecf) (w 0x3a3bbc83b001d 0x1c113400f8f92 0x2e0058226800f 0x16da006c00d044d))))) (q (q (q (q (w 0x2442113c5bb0802 0x139453c45b784c2 0x1e3620784848ef3 0x1a423c7c033041d) (w 0x1c1094791949a 0x159c2d747938016 0x17ac2f689628f2b 0x1e8e3ae81b48f2f)) (q (w 0x1eae339898d09f1 0x1ffa3d8c70d0689 0xedc35947b3836a 0x70402e81a68f93) (w 0xf441fb47fd82de 0xebc1b383e2904f 0x20ee358877c906f 0x12ac488c1f90b5d))) (q (q (w 0x236c33a4a4d8b22 0x18c416985e907ce 0x1c4f04a798c6e 0xbcc57ac00b001a) (w 0xfd41fb837f06f2 0x1b6428a8b3296b7 0x2d761e086a29667 0x210a5a3c34f168d)) (q (w 0x2d7e1f183af02fa 0x13e25b0c6110d1d 0x40c5b1c54f1396 0x10325b2c4bd0a2a) (w 0x4143d54b678b1a 0xdec1c08af48f57 0x2dae3ae854e96d3 0x210a5b6c61b0c6d)))) (q (q (q (w 0x1a825b7c3af02e2 0xc145804b7189ca 0x2cce0818b3296e7 0x83a5bac10509f1) (w 0xd743d54b778056 0x1ade35b86728f57 0x145408181c9160d 0x2dee5b38a8a96f3)) (q (w 0x10345bec4a31691 0x2e0608184f896ff 0x2e0e30a873b0f11 0x20ec1134b85852e) (w 0x2e1e2e6863e9077 0x27e44288b8989ee 0x21043d286651316 0xd9c32487ab0ce6))) (q (q (w 0x2e2c30b88549717 0x7ec422836714f2 0x16a442487e5097a 0x2dec28585230a6a) (w 0x214c2068b7f038e 0x2e2e22a856096ff 0x294a5c6c0890385 0x2c844f04b8f881e)) (q (w 0x19ca2acc55915de 0x2b4a5c8c3450c7a 0x13844794b938392 0x2dfc4258b7b172b) (w 0x24d25bfcb67081a 0x48c4f04b9783d2 0x118451f4b9994de 0x6140c089e09737)))))))) (q (q (q (q (q (q (q (w 0x2dfc2998b7a973b 0x56c2b04b7b881a 0x2e7e0ad8b3096ff 0x19625d0c61b0c65) (w 0x4e43374ba3866a 0x1e743af4ba58ce2 0x2ea6579854c974f 0x1a8a5d5c37315b9)) (q (w 0x181a5d1c69d1746 0x2c443514bad88d6 0x165c2064b118ace 0x2ec63518baf8b2a) (w 0x2e8c562c4e91589 0x2ed63d487e49767 0x21125dbc16d13c1 0x18523d4c7a916b6))) (q (q (w 0x2ee63478693052e 0x26d23c3c7870c29 0x17a45404bbb8cc6 0x1ffa5dec66f0d1e) (w 0xbf41fb492b9256 0x1f2c5e0c3d5177f 0x71c0ec81d7108a 0x2ed60ec8bb49787)) (q (w 0x18c25e2c2270c81 0x18ca5e3c439086a 0x18e221fc637087e 0xf3457a4bc985fa) (w 0x2f3630b8ba29797 0x190431f80d30981 0x186422986068983 0x7dc17e83f8979f)))) (q (q (q (w 0x4ac091875297a3 0x2f2c5ad47538f82 0x7cc1fc82f905e6 0x1f061a78667148a) (w 0x1a4c522c92f0b41 0xf8c4a085a097a7 0x1cec3c48bb897ab 0x168c0e387a88f13)) (q (w 0x206640c84c09773 0x1a8c1cd829b0511 0x2e642844bd78abe 0x2e665eb8585178e) (w 0x2e6426185551745 0x181c304845308b6 0x2e6630b86631496 0x16825ebc11513c1))) (q (q (w 0x5f41d04b35966a 0x2f6e194831297b3 0x2f7e1d38bdd8746 0x249a5f0c94d0365) (w 0xe8a5f1c43d0886 0x4644f04be582f2 0x38c2654be78246 0x114c59c8be98ac2)) (q (w 0x16ba229c40b0af6 0x68c0ac4b398df2 0x148c2d641a387ea 0x23645de4beb9672) (w 0x89c31f4bbd9346 0x2fbe5f1894697db 0x2fc62c385830819 0x1bbe37086ef04e9))))) (q (q (q (q (w 0x1f9404281d70f95 0x6fc49981c10ea6 0x24ce0e388490ffe 0x181a497c92f0d29) (w 0x14942064bf38c32 0x14dc20645258a5e 0xe0c1fc452f8a7e 0x13a423888c297eb)) (q (w 0x2fe630c863097ef 0x156a5fdc26315e9 0xe1457a4be997d2 0x2ffe1d783e297fb) (w 0xc4a600c3af07c9 0x300e1cf83a301c2 0x26860e681031341 0x301630f83d90d45))) (q (q (w 0xbfa603c04302ad 0x102c5bd4c098532 0x17543034c0b8812 0xf5c1ec8af4981b) (w 0x30461d78972981f 0x1ab2609c5671809 0x1be45fc4c15875a 0x305e4a085a497f3)) (q (w 0x10325e5c3d11795 0x159c5bf4c1988e2 0x1a3c2478a8096ff 0x15b43b487b50b3e) (w 0x306e03880bc9503 0x18c431c861b17f5 0x3076311869e97f7 0x2fca3c6c44b0f19)))) (q (q (q (w 0x307e228896b1496 0x308604881df0381 0x254c27b878d0a99 0x13845f4478d9316) (w 0x18c430c840c9847 0x75c3f2853f0a6e 0x2443a981c2984b 0x1ffc49987cb1612)) (q (w 0x1d4e0e381cd03ae 0x5cc499c0910381 0x7340eb87ff0f96 0x2dbc0e04b09838e) (w 0x1f2c3ff88450122 0x71c6128b3d07ea 0x1ed434a85a10752 0x18e43c686110ed2))) (q (q (w 0x13e259ec50b0c62 0x12643a7840d1606 0x142c25e8b3d087a 0x10dc597474f9092) (w 0x2e542064b03890a 0x1154581843d17ee 0x21043a7884b179e 0x197c535867d0d02)) (q (w 0x213442a865d0cc2 0x1d3e27987528d03 0x1d4e03c8a8d0f65 0x19f44938bf714c1) (w 0x1032340c6810cf2 0x100c2094b3d88a2 0x3343588a3f0e8a 0x15342a7801f00b2)))))) (q (q (q (q (q (w 0x1eca201c4f909ee 0x12dc2b2815b173a 0x2c84207807909ee 0xa223d9c4850912) (w 0x93c4b14b6f853a 0xb7c36086fc92c7 0x23404389e08d83 0x2a26544844c8dfb)) (q (w 0x18da5ceca4b0c0d 0x23ca612c61b05ea 0x2dd2272c4ef09ca 0x1643a34b758a26) (w 0x15342a7850f0a1a 0xe8202cc9530f1a 0x2bd40bf832d066a 0x2da417c80a30d0e))) (q (q (w 0x1a1a613c9e11792 0x1a3c1a78c298c8e 0x1cbc4d18c2b87ce 0x1532616c7730ed6) (w 0x1664a9805908ba 0x16439287b51855 0x309c4228c2d0b46 0x19448b828905a6)) (q (w 0x10242fb86110c36 0x183c24284891642 0x211c4278b2f0c0e 0x99c57a40599092) (w 0xa6c14483bb0c62 0x1a5430886090c6e 0x30ae1c18add0752 0x1e24169868b07c9)))) (q (q (q (w 0x1a2e30884650c6e 0x108c018802702a9 0xc3c0ad8752985b 0x186c59383a315ea) (w 0xebc42183a90c06 0xcdc18786fc964f 0x18dc13f8af505fe 0x30b42458b270c12)) (q (w 0x17dc2fc840d01ea 0x197c32e867f0cee 0x210c1d4845114d6 0x2fea19bc845075e) (w 0xcdc323868706fa 0x211434586bf0d1e 0x1f94287850d1856 0x1ed45ba85a10b46))) (q (q (w 0x1cbc36f89850ed6 0x1d8c3af89c912a6 0x16422584590a9a 0x21045358847109e) (w 0x197c42484bd0cc2 0xa2202cc8550cba 0x186c0328917184e 0x122459084090bee)) (q (w 0x2cbc303860f090a 0x1f945e58b5a866f 0x15343af898516ea 0x197459183370896) (w 0x2124330884114d6 0x70a19bc1c70cbe 0x1ffc22c890317ae 0x2cb40e987e50912))))) (q (q (q (q (w 0x71c19b884503b2 0xa241e28af4866f 0x17e422c891b0d3e 0x249c30386090cee) (w 0x29ac19b80590c2e 0x16632f8849097a 0x185c1d4869510a9 0xe0c3038add0c22)) (q (w 0x2dd42a687e50896 0x1dac4c589531346 0x12219bc5a30ed2 0xe0c0ac83f904ca) (w 0x1ffc3f280f51206 0xcdc0e381d103ae 0x2124330884114d6 0x2ff219bc7cb0cbe))) (q (q (w 0x1a3c323868706fa 0x186c30b862b10aa 0x1f9422586070c22 0x254c4d18b750a9a) (w 0x168c3b4876b1316 0x103419b884503b6 0x129c24c849f0f96 0x21045358059091e)) (q (w 0x197c42484bd0cc2 0x2fec32d868680b3 0x3941d0869b0786 0x2fa414481890aca) (w 0x102421c806513c2 0x2cbc24284891642 0x11543078607053a 0x196e5f88560866f)))) (q (q (q (w 0x168c3b9872f16be 0xd3c5b4884503b6 0x103442a84e50d0e 0x127c30b862b0f96) (w 0xcdc2478473094e 0x1154303860f053a 0x212c535865f0cba 0x166426868100b2)) (q (w 0x104a14ec1151519 0xcde27c84f7003e 0x103430ec61d1745 0x100e25e84028d03) (w 0x1db2345cb511501 0x168434dc76b177a 0x2c9e03284889503 0x15025afc4590c1e))) (q (q (w 0x2da630b8be3158a 0x2e22345c7a50d15 0x1924345898b13f2 0x1cfc5f64b89897a) (w 0x2e2434586e913f2 0x2e72374c4bd0c92 0x2e525cec44b0b86 0x105c2424b9589d2)) (q (w 0x2fa42a08bf71747 0x2fca5dec455172a 0x38c2ac4bcb88a2 0x156622a88f30ac2) (w 0x38c27b875311f9 0x23cc2b084b702b6 0x3b4073475388aa 0x239647285a091fb))))))) (q (q (q (q (q (q (w 0x2bd25ebc6e50e81 0x1f925f6c3d3079e 0x19d41ae8bf38f82 0x2fee333884110a6) (w 0x249c42a86490d35 0x1db446c8bfb0bd2 0x1f043394bfb90a6 0x192434987bb11b2)) (q (w 0x2c8c1d48bed10aa 0x2ed43f288450f52 0x2fec2d081c70e9e 0xa223a7c853109a) (w 0x1a7c48d84590782 0x185c3048607169e 0x2d3e323864910aa 0x19ca5b0cb6110a9))) (q (q (w 0x23645a78a1b17e6 0x1f2c3b9876d0e5e 0x1d3c24784a70b3e 0x16442986671082) (w 0x2ee23a7c5b9109a 0x1a3c3c483a908ca 0x213c3b487b50d26 0x11fc4da4b4f908e)) (q (w 0x12dc28484151773 0x11644258be70a9a 0x1844230860708aa 0x211c427868f0f12) (w 0x39a3c4c8530c92 0x2d7c4f080ed02ea 0x2112076c5a3091e 0x71c5da87a9077e)))) (q (q (q (w 0x105420f840d01da 0xc0418285091086 0x3ec31f8641096e 0x1f043388b150b8a) (w 0x198c42886671082 0x27e44bb85b91796 0x1dbc46c8649169e 0x254c3c487bd0f76)) (q (w 0x214c42a8649169e 0x2eea076c6630b72 0x19c23c4c41508fe 0x21445d485c50f82) (w 0x15343af88d90cc6 0xf2c14447a99096 0x1ea4323869f1236 0x2f9c3c48509096e))) (q (q (w 0x1824303844b08b2 0x142c07686171732 0x14743f285170a36 0x213402c88530e9e) (w 0x4440db40ed8b72 0x1e2625e878c8e9f 0x17a44938b610c61 0x1ed42cf866f091e)) (q (w 0x1cd23c6c7690f4a 0x181c3598a4b0b86 0x184414b832108aa 0x1ba434786931096) (w 0x1dac4d18817109e 0x2364339866f04b2 0x139453046e98eda 0x171431f47358b0a))))) (q (q (q (q (w 0x1cd442584bd0806 0x249c24c849f081a 0x19bc2f486e910aa 0x205c423876d11b2) (w 0x1e344fc89531316 0x27b44ba892a8dd3 0x211427d8b5b01f6 0x12143f28b2d081e)) (q (w 0x212c22a8b090912 0x123c3c487a9838e 0x262c37485a10b3e 0x2e742a646e98f1a) (w 0x254c4c584bd0806 0x127c3d487b28f1b 0x1e3442584550b0a 0x1dcc3b486df1316))) (q (q (w 0x1ea630b8817108e 0x249c31b8267181d 0x1a7c3d4859f091e 0x192442a861714c2) (w 0x212442986e90c8e 0x213402c80ed13d6 0x3b61ba83f480b3 0x2a721bac38315b9)) (q (w 0x116424446e988d6 0x1ece22888d08f53 0x2a823e0c499148d 0x101c5874817893e) (w 0x2f8c562840c909f 0x23543b948518c2e 0x101c205854091a3 0x123403581c09237)))) (q (q (q (w 0x18dc15383f69257 0x7841fb49e185e6 0x1d6e2fa875a93db 0x2d6a523c46b1559) (w 0x71c0ed884507aa 0x100a550cbc30fca 0x1da4556c98b12a6 0x1e8c2a74b0f8b42)) (q (w 0x191438083088f47 0x1734088864d0002 0x13e4308868f003e 0x27e43c689a309ee) (w 0x5943b4876b1316 0x1684587815f02c6 0x28fa000c4bd15e2 0x14442d2464d88ba))) (q (q (w 0x1e36210848c8e03 0x1da436f898b0ea5 0x123c42685a50ee6 0x1d4e02c85670ab2) (w 0x28fe3038b6f0c1d 0x1d4c4f5865d1496 0x5f40bd84c31092 0x126424f8561081a)) (q (w 0x159c2ac88f308aa 0x213402c856d1096 0x198c42444c390aa 0x2d3e0f881a8962b) (w 0x18245b0c4590511 0x304c5888b6f8c0e 0x2e665258b118c2e 0x130c426884b162a)))))) (q (q (q (q (q (w 0x1e943374b1580b2 0xea41ea8a84973b 0x2ed63aa879e950b 0x18cc39782d31509) (w 0x303c31f85f50f42 0x29842da86a30c8e 0x1642b38b110c2e 0x212c58a84bd109a)) (q (w 0x1642618b990986 0x1872542c84b109a 0x19744f5461d8816 0x2124542884d0ea6) (w 0x96c12347538cc6 0x2c4622a873693d7 0x1d4c52584c3150a 0x1d4e239840c8987))) (q (q (w 0x1562542c4190915 0x1642b6884b0ace 0xf4457a4559909a 0x2bd65ad83cd1646) (w 0x6fa2acc55910a9 0x1ffc0b98a33053a 0x71c0ed81d1108a 0x156214ecb090fca)) (q (w 0x130c14e87cb094e 0x16442a856d1096 0x12f427c429d909a 0x2c260b681bc8ab3) (w 0x30405f8265181d 0x2bbe577806f0356 0x2eda58ac4bd09ed 0x2bbc3ff8c211206)))) (q (q (q (w 0x2bd44228b2d03a6 0x129c5e187e5038e 0x130c02c8567053a 0x130c55087cb109a) (w 0x153202cc29d109a 0x6dc36b89c9097a 0xa7642487ff0206 0xa740e58bc91089)) (q (w 0x1e4048844b0ffe 0x1f94425848b090a 0x159c2bf8443086e 0x16bc5bd8adf154a) (w 0x302c37c85b1149a 0x25e2261c05903f2 0x11445bd484d8c92 0x1be4244848b086e))) (q (q (w 0x2c1a550c0591816 0x2a92577c103097a 0x1be45778849183e 0x1e428580591816) (w 0x2bd63f2884b1542 0x1214081840f13b5 0x2aac295844f1092 0x2dea4edc7ff0a16)) (q (w 0x1584169844f13d2 0x210c397817d07ce 0x213433983af0f5e 0x276c42983670c92) (w 0x78c0e385ab0a16 0x7d43f281fb108a 0x1e460586f90b5e 0x7d43ff8af51542))))) (q (q (q (q (w 0x16ac2d781c703c6 0x215402c8c0b0df2 0x276e09281be9087 0x210432484bd0f55) (w 0x2a86546816d13b6 0x21544258567053a 0x2b7c3f288530a16 0x15fc5558aa51092)) (q (w 0x1214225848b00f2 0x16445bd85b1086e 0x16460586f91086 0x72455087fe853b) (w 0x1f94424848b053a 0x2b7c552843710a6 0x1be42d8850b1556 0x130c3e588551816))) (q (q (w 0x15fc425859116f6 0x13f214ec0591086 0x12f43e5c54d1396 0x1054424810310ab) (w 0x1224245844b081e 0x1645bd8c0b0df2 0x13342844aa18fca 0x10544ea80050052)) (q (w 0x112c2078ab895eb 0x27244c2854d09fa 0x12f40db86d70db2 0x1be457a88490206) (w 0x1ffc42580591816 0x1ffc3f28aa100f2 0x71c2d381e303ea 0x15fc5bd884b053a)))) (q (q (q (w 0x16442185670b22 0x255c1cb429d8986 0x169e4b786808987 0x188431885f1166d) (w 0x1be429c8aab0a56 0x1a0602c829d1816 0x16414e8c0b0b4d 0x169e14e8be30d02)) (q (w 0x1be42d385930b55 0x16614e80591816 0x18c214ec10115ad 0x2c0a2d3c40d08ee) (w 0x1a06235847716ae 0x2aaa421c0e50995 0x1a0c318484b892e 0x2bd619983f49543))) (q (q (w 0x2c8e25e8b6b1661 0x1ede2d087b70ed5 0x70a596ca450d1d 0x5340d74b5b823a) (w 0x2e6604881c296f7 0x20025dbc46f00ed 0xf2c4344bc38382 0x15b46084be78ada)) (q (w 0x2fce142860c97db 0x16925fdc56d161d 0x2072468c36711a2 0x12f45784bfd82da) (w 0x303e1b388669817 0x842608c283074d 0x250c6004c1f80d2 0x9bc16649438ada))))))))) (q (q (q (q (q (q (q (q (w 0x2ff60b78bfc984f 0xe9a58bcb171801 0x144c42e4c2b850e 0x30be08a81270fce) (w 0x1ac2618c64910cd 0xf8a619c15d02c2 0x1a4a61ac361076a 0xed41f183238646)) (q (w 0xb5416b86ac986f 0xebc5218c009873 0x57c0b186ae9877 0x2d9e2c88b66987b) (w 0xd7c1f14c3f8b56 0xb5c10c4c418756 0x114446942d585aa 0xe8c19483a691a7))) (q (q (w 0x34005881c9887 0x15c42b78bd6988b 0x254c4c58403066e 0x192431f4403897a) (w 0x311e0be83a297af 0x15b4624cacd10bd 0x21a2625c43d086e 0x27aa625cc4b17c6)) (q (w 0x18c2162c02b058a 0x2cec42b49eb8bfe 0x19244938868989b 0x1d0439f82271752) (w 0x15343af8985066e 0x112c5de885f097a 0x198c242886710ba 0x109428588650cba)))) (q (q (q (w 0x166c21e84370886 0x310c62247419896 0xb0c174815b10ae 0x18c40da89050546) (w 0x16843b986df0c72 0x20043e6885f03a2 0x24ec04f809308aa 0x142c47a848500f2)) (q (w 0x10f421b84430812 0x1d0431388411896 0x73c1b389de8e83 0x20043e688590206) (w 0x210449d809305da 0x17fc2f388650c4e 0x18e431882d3058a 0x217447a8079090a))) (q (q (w 0x14ec29488670fce 0x10f43a088611556 0x101c2048443086e 0x23d623684868e83) (w 0x24ee324856d1501 0xdfc540c0071889 0x18dc1fc82a71753 0x216417e83f7079a)) (q (w 0x7440e987e70f9a 0x29825dec1c7039a 0x17c43418a4b175a 0x249c341c61710a2) (w 0x311633e8630975b 0x75c40080910f99 0x1e243b485a1039a 0x1f9c42e856d0916))))) (q (q (q (q (w 0x2aac297852510c2 0x2eb44348c450c32 0x2e2420145258a16 0x2162201c6490d16) (w 0x75c0ec87cd1792 0x100c42e88e10fce 0x236433785e9085a 0x1a6c347859f0f76)) (q (w 0x206c42d856d1276 0x100e324850b10c6 0x122a34dc7890f69 0x78c4008aef00f2) (w 0x16bc3f3885d038e 0x100c4308adf154a 0x185c206886909d2 0x1d0428586110c32))) (q (q (w 0x218455388009277 0x154c2b3856d02c6 0x1dec22586af0a9a 0x16d411380cf0c0e) (w 0x13e431f8643003e 0x206c42d84bd162a 0x7c5dd885c803f 0x1e944c5895313f2)) (q (w 0x17a428586490cde 0x24ec4da85c30c62 0x7e3a0852510ce 0x18744b78bbb16d1) (w 0x24ec00f886910a2 0x7e3a0852510ce 0xe5a067c2c50915 0x7c62442c582b6)))) (q (q (q (w 0x14961e586a2803f 0x180c1eb8a751501 0x21a456286a1180a 0x217c27584e90ada) (w 0x7445fd493b972a 0x2e2657787e696d3 0x2d425ddc08b059d 0xbbc1664c4b8c92)) (q (w 0x314614183a2989f 0x250c575885702b6 0xf941d486a510d2 0x1dcc3b4872f12a6) (w 0x18bc42c81db0b4a 0x250e24782d305da 0x19f42ed82610bf9 0xb3c16686030c66))) (q (q (w 0x28455b844b1286 0x128c4308bf70a16 0x217c27584a70f9a 0x7c24c840d172a) (w 0x2ab434545db8e82 0x219c2b6885d0c92 0x298432e88690cc6 0x19f6432881b10b6)) (q (w 0x142c2ed88410c4e 0x13ac251886117ee 0x12642068b9510be 0x1da2edc741003e) (w 0x215c0d481a7078e 0x11645698a7702b6 0x1e43ab848d0dbe 0x40c25e8aef09f2)))))) (q (q (q (q (q (w 0x14d442e87e70392 0x125c3e684ed0a46 0x142c2d484a50df2 0x176c400801f17ee) (w 0x1f345b48868892f 0x198c42e84a714c2 0x2fdc285881b10b6 0x200400f85c309d6)) (q (w 0x16a624b88610bb6 0x29de1418a4b0c1d 0x1e4240890510ae 0x2ab643286271082) (w 0x250c49d8a5f1899 0x254c556848d0896 0x16943b987690dbe 0x210425387cd03a2))) (q (q (w 0x142c2d488650c4e 0x200400f8bf7091e 0x13ac24b88610bb6 0x16a631782cc892f) (w 0x21a22edc16513a1 0x1d0448a493b90a2 0x245224bc497003e 0x7e00f8741172a)) (q (w 0x7e00f849710bd 0x157224bc2e50599 0x126420684e102f6 0x2642448bf70e82) (w 0x1da44c58b148abb 0xbb442c81db0b4a 0x2456247840f059a 0x16940e381d11785)))) (q (q (q (w 0x1a458a898b0ed2 0x142c20e885d122a 0x217c04c801f081e 0x1f342518861091e) (w 0x92c1684915894e 0x2ab6142894394ea 0x2640018489122a 0xca4350455d8aba)) (q (w 0x157622c855c922b 0x219c0e385371711 0x1e6c31f8649034e 0x217c58a84bd0ea2) (w 0x21a427484ed172a 0x16d430c8617081a 0x103c3a08b5f0c1a 0x174031807908b2))) (q (q (w 0x21743d480971002 0x189c00f8865083a 0x176285855d1082 0x21a44288bad0c39) (w 0x216c58785670ada 0x1725b4c50b1036 0x19f202ec459164e 0x2e5442f84eb0a16)) (q (w 0x128c24c8861081a 0x2104313805d17ee 0x167a02ec7410aba 0x128c430455d8ada) (w 0x142c2cfc48f0aba 0x20dc42c4b278ed2 0x71c41bc8670fce 0x16bc299853503f6))))) (q (q (q (q (w 0x30843e64b8989d2 0x11743a388010926 0x15340ad816502d2 0x21842b6855d0a9e) (w 0x216c2688b271712 0x1da439784bd10c6 0x1d444e487571316 0x7c207850b162a)) (q (w 0x2f0e5258bca975b 0x126430c85d50c61 0x12f44e64c4d9796 0x31345e149cd962a) (w 0x312c3184bc3803e 0x142c55584a310ce 0x18c42258c0c9897 0x15742b6848f0a9a))) (q (q (w 0x272425e8c4b10c2 0x262c3d287690ea2 0x142c5ca885f162a 0x2b14434801f081e) (w 0x30363a08bc3081a 0x181c23f8c451369 0x7c3a08c0d1496 0x311630182d0981b)) (q (w 0x21845de856d0001 0xcc4208c45164a 0x21942118627005a 0x7c285881b10b6) (w 0x2f0c2068b9510be 0x642e8c0d0e82 0x21843f381cd16d1 0xc2229bc5330a6e)))) (q (q (q (w 0xc643be8b890e06 0x18fc3398861044e 0x219c32484030c86 0x108440e80c70a6e) (w 0x1cbc02e80010b86 0x262c3d2879b0eae 0x1d4425e8c0d0c22 0x103c285885d162a)) (q (w 0x10345ca885f003e 0x1da42cf87411786 0x217c42e8b151316 0x1d045e1840d172a) (w 0x24ec00f840f0a16 0x600f84ff1786 0x215a02ec4ff003d 0x21441418869175a))) (q (q (w 0xb4019884105a2 0x7c43284230c4e 0x2f0c2068b9510be 0xc2602e885d0e82) (w 0x71c3f38ae310b1 0x21842d78adf03de 0x197433e8b2710ce 0x1d5c39784eb09d2)) (q (w 0x217458a898b0f4a 0x217c000880100ba 0x142c3a0840d172a 0xc242e1801f081e) (w 0x65e1885110d2 0x156a00fc03305a1 0x276202ec56101c6 0xbbc16743098206))))))) (q (q (q (q (q (q (w 0x100e2b6868e8633 0x70227fc3af1099 0x167e0b8853783c6 0x153233ec0a10915) (w 0x13da381c5a112aa 0x16ba3a0c5531396 0xdfc1fc493b894a 0xfd24e5c2f712ab)) (q (w 0x2c9e1e689d986f2 0x122a5b4c2f1104d 0x293456f4b89894e 0x2ef60ba81a8975b) (w 0x2f0e32e8663133d 0x219a606c3cd07e9 0x311628e851314ca 0x2a02625c093059d))) (q (q (w 0x2ef2626c3d1079a 0x197c2fe4bbd81de 0x314e2ec8439165e 0x4ca62ac5e50495) (w 0x92a283c0310a0e 0x21c40e4c5784c2 0x7ac1fc4c59811a 0x317611d82c898b7)) (q (w 0x317e1d180e1073d 0x1da630c29f0c6d 0xa960d381a9054a 0x318e3b4898b0ab1) (w 0x122a5d4c3791751 0x157a632c41f011a 0xc143204c678b0a 0x31ae24f848498d3)))) (q (q (q (w 0x31b606e80290425 0x31be11082e513c5 0x1fca521ca4307c9 0x25fc1f34c7186ae) (w 0x31d6095883298e7 0x306263bc0dd0425 0x30662b2856109c6 0x2f7a4e3c127138d)) (q (w 0x83c1684c798502 0xd5c6394c7b8422 0x24ae04b892a98e7 0x1fc263ec3050685) (w 0x49c0df4c7f83b2 0x1fbc09387e29903 0x122421a8c189907 0x11543074435891a))) (q (q (w 0x321e25b8644990b 0x190a644c9f70c85 0x292c3054c8b860a 0x323e196869e991b) (w 0x324639289770685 0x324e0c080df0389 0x325609481251271 0x325e2b084e30995)) (q (w 0x325c2b24b3f967e 0x28465088690992f 0x122a53ec41914f9 0x2dc46334c998872) (w 0x1ada2c0c4090b02 0x27c25b8c6490a3a 0x10e42114c67813a 0x327619483149937))))) (q (q (q (q (w 0x70264fc4370845 0x17dc3184ca182de 0x1824236860e9947 0x329e08884f8994b) (w 0x220c40281d10fa1 0x32ae0b881be9953 0x32a2656c61b0c11 0x32be0e380c51212)) (q (w 0x16c2658c11115ad 0x1a659c5ab0322 0x208265ac2e705c2 0x70a65bc00b000e) (w 0xb2265cc11b0136 0x2c0038211041e 0xb240318b769977 0x3465b4b77859a))) (q (q (w 0x32f6189839c996f 0x32ea65fcc5f16ed 0x32fc1d14cbb801a 0x155e2ab8ab2997f) (w 0x34003800b0ecd 0x1a7c27786589567 0x28443384cc18d46 0x2c00688249423)) (q (w 0x26c4124cc3800e 0x23943394cc5812a 0x331e072856491cb 0xb22664c32f073d) (w 0x2e32665c26304ba 0xf246014ccd83ca 0x2a0e5418658999f 0x31ba020c04102a1)))) (q (q (q (w 0x29cc1d14cd18c46 0xc9c6644cd384f2 0x2a0e54186569993 0x1fc266ac1e90385) (w 0x18e266bc8ab0a3a 0x185c3194cd98df2 0x26c12e824a99b7 0x320266ec2cd0592)) (q (w 0x11d40d74c8182da 0x3a66fc5910b5e 0x338604d808f012a 0x1f7a671c56d15e1) (w 0x1941d14ce58c92 0xe82673c1830382 0x32f2636c1c118da 0x1562674c39d01ba))) (q (q (w 0x339c63648e391c6 0x339e1418cc898db 0x6940d4847900ed 0x33b6141860e99d7) (w 0xef41dd8ccb1975 0x33c61c083f899df 0x16b24f7c98b13dd 0x33ce33985670a16)) (q (w 0x339e1dd8ce707e9 0x1032648cc9107c1 0xb3a255c4ab0962 0x2aca67ac029005e) (w 0x1ffa67bc2e905ca 0x33e640887ff8c4e 0x1d9a67dc27b1959 0x2aca67ec087011a)))))) (q (q (q (q (q (w 0x54267fc2f505f6 0xf2c6234d01808a 0x340e30b8a70988f 0x1a7a682c0790599) (w 0x185c683c651078a 0x336c67b87fe9a13 0x1ffe2fc865d1022 0x1492685c6f90b55)) (q (w 0x1ffc55945258c2e 0xa22684cd090fff 0x181c66d806d19ee 0x88c53586170c12) (w 0x1a7a684cd090bf2 0x1a1c1978d0d8c2e 0x2ebc5304d0f8ca2 0x2acc3288d0f0bee))) (q (q (w 0x1a0e3418d099a12 0x1a0c6848bf7124d 0x1ffc3288a608d07 0xb4c46a46838d06) (w 0x34260be855e8fff 0x1eaa687c56d1015 0x17cc20647ab8a2a 0x11542444d118c32)) (q (w 0x2ebc1ec86a49a27 0x21e428a87e89a2b 0x219c28a87e69a2f 0x4a412080349a33) (w 0x14543f94d1b8136 0x144c4594d1d8a22 0x1fba68fcd1d0fee 0x1f82690c89b0a3a)))) (q (q (q (w 0x12f42a94d238a3a 0x347c69088a09a4b 0x34a649e86909a4f 0x278a695c0650591) (w 0xa6c15382c90486 0xf345594d2d8442 0x34ac1674d2f87a2 0x17c23d80769a57)) (q (w 0x34c60d481af0d46 0x251e2038adf128d 0x34ce17c82f31565 0x12f42ac8bb50c89) (w 0x99c13082ce9a6b 0x1d2637987489a6f 0x24243e281db1019 0x34e666f8ade9213))) (q (q (w 0x34ee17c82f31501 0x34f617882f71501 0x1be269fc57f08d1 0x16c26a0c5af0a46) (w 0x3cc0ac4d43954a 0x351e297837d1a8b 0x352608a811b1039 0x17f4221844702b1)) (q (w 0x38e0718556888f 0x1bf2030c061176d 0x4b464a45578126 0x2ea61b98ba88dfb) (w 0x2c9a5dbc9091951 0x7f44e54b2783e6 0x31560198c549397 0x34825e1c6651785))))) (q (q (q (q (w 0x24467e4c959a3a 0x33f608e8d489953 0x2ef2617c125185d 0x343c94bbd8786) (w 0x328e24f8ca28f27 0x125a666c11b1999 0x144c4d0449784f6 0x1d1e1fe87469343)) (q (w 0x1e5a657c1b1195d 0x2463c47978b7a 0x27be4f78b1498f3 0x33aa68ec02f0385) (w 0x241e680ef02da 0x33ae22a843481df 0x177601985dd18ad 0x1aa654f86a9156d))) (q (q (w 0x3486121823713c5 0x140148c9d0699 0x35260b689da993b 0x1224207844b0e81) (w 0x353607d834c9a97 0x6fa6a7c0951941 0x2d843034d51823a 0x2c360f08b0c96c3)) (q (w 0x30326a9c3e90d3d 0x27453e4c0d83c2 0x1e563ca87889aab 0x355e092812918f5) (w 0xc541a64d598386 0x242e047890a862b 0x356e04f80990ecd 0x35626aec09f1469)))) (q (q (q (w 0x31ea6acc2c3050a 0x32d40058d5f801a 0xd3265ac2e105ce 0x1dda6b0c2410252) (w 0x358e003800b001a 0x359600184591475 0x359e45285591135 0x222a6b4c6491145)) (q (w 0x18bc3034d6b9a06 0x35be1418cbe9adb 0x26fa6b8c27b0591 0x16dc2454d738752) (w 0xeec65d4d75859e 0x12043034d77877a 0x36c1d04d798c6e 0x35f630b8b5c9af7))) (q (q (w 0x18fa53dc2f914f5 0x2a0c60e4d7f897a 0x19244af4c1d8c46 0x1c005800d0eee) (w 0x2c00682149b03 0xc2c3c94d83800e 0x3616006820e8617 0x1232371c6e30e41)) (q (w 0xfca390c09f14ba 0x217252ec38105ce 0x331c1d04d879a32 0x27c3c64cc78312) (w 0x3626019848a8f1b 0xb426c5c17d0ac1 0x19643504d8d8116 0x364628a85589b1f)))))))) (q (q (q (q (q (q (q (w 0x2a426c9ccc91805 0x10642434a91881e 0x24f649e8a00890f 0x2cba6cac2e718b9) (w 0x9940d14d9788aa 0x68e10083f90b5a 0x19026ccc2831b29 0xf141d04d299a52)) (q (w 0x280e50183e49b37 0x320e279812b1905 0x1c005800d0fc5 0x12dc64483989b3b) (w 0x32262b0855b02b6 0x367e00680070421 0x2c003821114ad 0x19446c18da1801a))) (q (q (w 0xfcc1798b2b1a1a 0x1e7436c4b2b87aa 0x185c6a986329b47 0x19ee595867f0cf6) (w 0x1dd233fc3c1073d 0xf0434f4b2b8c4e 0x36960038b2a9aa7 0x369e114826f0591)) (q (w 0x36a63f7829d10b9 0x36ae08881010fdd 0x1fd26d6c627113d 0x189c4544daf8c4e) (w 0x36ce31388bc9b63 0x2c00680071065 0x6a402f80769b6b 0x40c4374db7835e)))) (q (q (q (w 0x21726dcc7e91006 0x36ee6d587e70206 0x8c611881010fe9 0x36f60e481cd0fb1) (w 0x1dd26dfc00b001d 0x3706005800d000e 0x18e26e1c3cf07e9 0x4441a34dc5894e)) (q (w 0x7ae0f583f69b8f 0xf8a6e4c029037d 0x9d26e5c3570396 0x37361c9839500ae) (w 0x373e08c81230421 0x29226e8c56713a1 0x1fc4ef4dd392b2 0x12f46454dd585b2))) (q (q (w 0x19543e089269917 0x22642c486a09baf 0x2d40244dd99146 0x164456f4ddb8882) (w 0x1fd40e588109bbb 0x37860478c4e9bbf 0x24b26f1c2f107ed 0x2745424de583d2)) (q (w 0x130c2a84a858df2 0x21746dd8b728987 0x228469388d096e7 0xb3a468c7ef1136) (w 0x1fc0da42398472 0x21fa6f4c1651bcf 0xb4c0e381fb1802 0x10e421b86390b62))))) (q (q (q (q (w 0x1b544824deb9572 0x78c44c87251012 0x122403c857f1bd6 0x2ae421b85b1038e) (w 0x2ae420684371a16 0x1fc4044deb8df2 0x37be2b9873a9bdb 0x1f226f8c4551131)) (q (w 0x5bc49c47c9876a 0x7026faccb91be7 0x31b40df4df79be6 0x1cf26fcc17118db) (w 0x183a6fdc5750ae6 0x15d46f74dfd88b6 0x37fe18783a09bdf 0x746e682170469))) (q (q (w 0x25dc51e830518fa 0xd4c35942358e2a 0x5c4610435386b6 0x38060ba89389b9b) (w 0x31b2701c44b1675 0x692702c17103c6 0x5f45c54e0780de 0x38260b686ea9717)) (q (w 0x159c2b688f31131 0x383613783989c17 0xf261e483c51055 0x27c2634cd6918d1) (w 0x266c1f349f1811a 0x384604781c09c1f 0x172709c0990599 0x26449c4e1588aa)))) (q (q (q (w 0x27c12082ce9c2f 0x386e0b78abe9c33 0x387632089f70725 0x206270fc4551641) (w 0x146c2b6857513f2 0x213450387250a2e 0x784636481987c6 0x2e0a710c3bf02e2)) (q (w 0x134c22e842b052a 0x153c2d185a10d2a 0x1c543b0876f0f6a 0x30ec1cb84c30e3a) (w 0x74c1d7856d02ca 0x38960b086a69c47 0x2802713c4551649 0x22844cd8d6919e6))) (q (q (w 0x18ac6cb4cf38d12 0x115434386070bee 0x388c5e588990a5e 0x24844cd8a6b0cba) (w 0x372c3f7889d111a 0xebc1c987150e4a 0x1e1a714c85d10fe 0x2bf467947878dc2)) (q (w 0x38a257ec87f1336 0x33ce43f8921069e 0x71c34a8a2107c9 0x128c54585b10ace) (w 0x19a429e8a21875e 0xebc4048dcb0fde 0x197457e4e2990ba 0x2bf643f83af1c52)))))) (q (q (q (q (q (w 0x19dc34886110c65 0xf944cd864705a6 0x226c0e9892119e6 0x236439287b515fa) (w 0xc141c987190e2a 0x202443f83af10ba 0xb94415492184de 0x117439e4afd85d2)) (q (w 0x2486490886e99e7 0x115444c816515d5 0x2f1c2454e298896 0x11443064e2b936a) (w 0x1c4415460d8c32 0x288456f87ee9c5b 0xebc39287b51b96 0x1c543b08e291136))) (q (q (w 0x22640b283950e3a 0x292c652860f08aa 0x1df2510c305075e 0x31a400e82271866) (w 0x27e44878a3d072a 0x20a444689770e2a 0x38be18283af0d12 0x136c21884671705)) (q (w 0x19c45008691052a 0x1e943da89130ce6 0x266c6b48e2f0e4a 0x1a2444e888d1142) (w 0x38be42e887f075e 0x1abc37686f10469 0x321c2b2423580ae 0x59430788990b6a)))) (q (q (q (w 0x27e41ca8e2902b6 0x16c2376c71512a6 0x19747174c87894a 0x21fc42e8a210b86) (w 0x2eb46434a219012 0x2a2a714c7d5175b 0x281c718c50b0ace 0x38ce3448d69109a)) (q (w 0x248643789211441 0x74c0e78e291135 0x28860e587ef038e 0x26f229bc15b0a6d) (w 0xe5407d8e2982b6 0xc144bb8715147a 0x33d406d820e9c6b 0xb4c0e181c1059e))) (q (q (w 0x1c941f18913038e 0x38de05083af1c6a 0x38e60ad81dd126d 0x168c225848f153d) (w 0x1c743b0876f15d6 0x22642b68e39072a 0x181c31787209c77 0x28422a8d130d52)) (q (w 0x128c0f485b09c7b 0x112c65c86a89c7f 0x226c71d8aeb038e 0xe5438e87611c7e) (w 0x14bc71e88991c72 0x19a471b83570fde 0x292c0508d651796 0x38e642e8305075e))))) (q (q (q (q (w 0xe4c066801d0469 0x1c5451e8c7d072a 0xc141f1872512ee 0x33632e899a803b) (w 0x2174414888d003a 0x762e1887f075e 0x7045ac85e114a1 0x3340e380a11c6e)) (q (w 0xab442e8e39003a 0x38243f7401d90fe 0x2543ea893903aa 0x3360e3808f0136) (w 0x2c2211ac0691271 0x270c51e4e37822a 0x248400e886e9387 0xb3467a8234803b))) (q (q (w 0x37d43f7423581b6 0x70c0e080db03aa 0x1c92490c0cd038e 0x20aa6fac3e31c6a) (w 0xde465a4e3587a2 0x1e40f98add07ee 0x38e646789051b76 0x6d41cb8079184d)) (q (w 0xf441bf882a984f 0xb3a71dc3f707f2 0x7ec2344e3d80f2 0x38ea234c15b0afe) (w 0x20aa71dc1f3164e 0x1af46134e4184ba 0x33c471a4e438dbe 0x1932722c3f71576)))) (q (q (q (w 0x168c083810d00aa 0x1dbc467890515d6 0xe5438e86bb0ec2 0x1d1a326c56d02ca) (w 0x16c22e84bb0856 0x2bac2a785a10b46 0x25644e487690732 0xea471c86d70daa)) (q (w 0x20a444e856d0c9a 0x19360b2885d060a 0x1e471d8b271969 0x1aec46789051b76) (w 0x217418283950e3a 0x2dca65ac86f02ca 0xb841a7882b164e 0x7ec1fb83f505ce))) (q (q (w 0x193444d8cb50752 0x33aa326c86f02ca 0x369c4ce4cb580f2 0x1b644ac89490726) (w 0x8a451c4e398dae 0x1e416682cf04de 0x1fbc6dd8e391232 0x21741828e3b10ba)) (q (w 0x6cc71d8dba9473 0x11a41ca871d0d76 0xc141768a391136 0x193444c886f10ba) (w 0x349c1ae88e688d3 0x32d60ad8cb49473 0x38ec1a78b731b52 0x21bc42e830507e6))))))) (q (q (q (q (q (q (w 0x226423483a905da 0xb8441544698c9a 0x193671d8b2705ce 0x38d2234c4691011) (w 0x11a400e4b73879a 0x73432687ee88d3 0x38d64ad81b89b53 0x2c9c3f74e39872e)) (q (w 0xb843ea882b0392 0x28f271dc2e705d6 0x2dcc6dd8ccb0d6a 0x21bc42e83050c9a) (w 0xfe41a783f70752 0x11a40e388091c76 0xbb400e4469803a 0x38ee1bd8c0c8d6b))) (q (q (w 0x2841678a731c81 0x7841fb83f91576 0x7635a8469003a 0x20aa234c10d0d4d) (w 0x309a35ac3d707b2 0x336a613c6d50e2a 0x10fc5d74e418bea 0x39263118e478d46)) (q (w 0x692723c6171c8d 0x2b7c2d64e4b8542 0x315e0158c569c9b 0x30a727c26119b5) (w 0x9543384e51808a 0x340c4154e538f4a 0x25b272ac2e505d2 0x39544514e5783ea)))) (q (q (q (w 0x3924328882a9cb3 0x31f435a899b1bb2 0x9bc16482291c9e 0x1c54613839302ca) (w 0x217418288a312ee 0x1a642fc8632984f 0x1a665308e470d6a 0x1c941f186b59336)) (q (w 0x74451886f184e 0x185c4514c2790fe 0x7445186a3003a 0x2412613cc270752) (w 0x39646134d059a0a 0x21ba613c809003a 0x284a6ecc85d060a 0x154724c4d308ba))) (q (q (w 0x16842d18107021a 0x233c4828b3b0a9e 0x1c7435d87610ede 0x109444d8165072a) (w 0x16245d785931132 0x2024414889d111a 0x17dc66c4e4f8ace 0x393e727885c99b3)) (q (w 0x41c08680531c91 0x2cec2a785a10b46 0x1dbc0d981b50732 0x1cb436a871512a6) (w 0x2cea724c1650e4a 0x14c02a839912ae 0x6d4083810d0d4e 0x148272cc1650366))))) (q (q (q (q (w 0x1da42a785a10976 0x396436b86d51392 0xd5435682190eb2 0x20a444e888d06b2) (w 0x594212813710ba 0x12cc728452190fe 0x1ab416e87d503e2 0x22340da8e5900f2)) (q (w 0xb4c0b28829113a 0x1d2c16e84948eb3 0x117439d86e50432 0x153c2d085a309a6) (w 0x1b544e487691676 0x14841f387590dae 0x109444d81651c92 0x16245d785931132))) (q (q (w 0x223472783ad0756 0x21fc42e8829113a 0x258a24ac5671012 0xd042d083ad09a6) (w 0x31041f3845d0a9e 0x27244a487691b96 0x1b6436a8e4917c2 0x59446787b90dae)) (q (w 0x164c44c84251136 0x22744468589175e 0x36ec1ab85671052 0x376461384950fde) (w 0x74451885d10de 0x2024510880910fe 0x56c49b434190fe 0xf943928715072a)))) (q (q (q (w 0x37d224ac1dd05a6 0x376424a88a30d6a 0x21bc00e887f0682 0x37d41a0449590ba) (w 0x217424a87ef06ae 0x16b224ac86f10fe 0x37da290cb390a66 0x270a35ace371972)) (q (w 0x226c485853701f6 0x1ad43f7835703b2 0x24843ea808f060a 0x21744378495038e) (w 0x1ad224ac87f0682 0xd0429bc1dd0142 0x1b960ad8e0c8d6b 0x8a405089bd05a2))) (q (q (w 0xc1451e8c7d01f6 0xf9c39289770e2a 0x1d2e3f7835705a6 0x2b8a3acc64714c1) (w 0x1c943d285a5091e 0x31f438589770ede 0x349c05082cf0452 0x226c3f783571142)) (q (w 0x1ad43a581e30d32 0x74451887f0682 0x70234cc86f10ba 0x28411ac1c3046a) (w 0x1ad4437874b0d32 0x1a6642e834110fe 0x12ac05c84ed035d 0x76444d85ad0b5e)))))) (q (q (q (q (q (w 0x1f540e385370fde 0x13ac35046b59242 0x23c35a82348e97 0x1a640e389210faa) (w 0xd0443f84950752 0x1a660ad89c4892b 0x16b42d785350955 0x31f46d383928d6b)) (q (w 0x123c2fb89269217 0x1dbc2d085a31a4e 0x159c16983e70e5a 0x164c44d81d9175e) (w 0x10fa4b1c5370fde 0x258c5d7843f8c2e 0x217429b87ef06ae 0x228c43f8341092a))) (q (q (w 0x1c544e24341803a 0x1f5224ac3e50e4a 0x8043f7496385de 0x270e1a7835d07ea) (w 0x1a82613c2ed0681 0x9a466d4dd98666 0x27cc6ec882b1beb 0x228c1ea864d07e6)) (q (w 0x19366138341003a 0x255230fc61f1055 0xf541a049f383ce 0x2262706c01d1146) (w 0x1dcc36f88cf0b12 0x159c6dd8d270b42 0x187c6604e499136 0xfcc724837906fe)))) (q (q (q (w 0x228c4378da91c1a 0x19346138341003a 0xf544f6461f9136 0x74451861f1012) (w 0x19342c98c270682 0xd0433d801d1146 0x38ba00ec01d1146 0x189c51643418c4e)) (q (w 0x21241a0866b0c3f 0x21221a0c8091146 0x21ba30fc66b0c3e 0x1cca1a0c01d0682) (w 0x146c28b82270aea 0x19364268819140e 0x3084666816d1be5 0x7640ed87ef0faa))) (q (q (w 0x22346b4864c8e67 0x212431388a3113a 0x21bc45183af1136 0x116471b89388c9b) (w 0x129c4f880910912 0x7640ed87ef0faa 0x189c44f864d038e 0x266c326c89b1092)) (q (w 0x7443f83411142 0x309e2f48dc48683 0xd0600e861f0681 0x16bc28585670d6d) (w 0x35a471981c70b62 0x228c43f88a11336 0x189c44f865d0946 0x11dc20646b79092))))) (q (q (q (q (w 0xd026d4c63713d2 0x7443f83af0d6e 0xd0a1a0c86f1146 0x217418286b79382) (w 0x37ce1828ad69383 0x26ba50bc8d9142d 0x19c43bf8e0d8a36 0x89c46c87310ce6)) (q (w 0xc141c98e1d0e32 0x21744e0822b144a 0x2124313889b10de 0x24123bfc8a1003a) (w 0x15d45c149c18dbe 0x2804348851b0a2e 0x1bb43d287b50ce6 0x9bc1388a25060a))) (q (q (w 0x217444e888d0efe 0x189c451889b10de 0x1bb6450801d1092 0x20404181070d5d) (w 0x1ae44a482bf0692 0x89c38d87190ef6 0x35a41828e1d0726 0x21bc42e8829111a)) (q (w 0x228400e88490c4e 0x1dfe1138c688e37 0x1c64619879d0efa 0xcec19e83931c72) (w 0x223438d822f057a 0x2124313886f1052 0x228440486ed003a 0x15d4349471b90ba)))) (q (q (q (w 0x34a44fc86150f6a 0x89c6b48c69060a 0x9c41a9877d0f16 0x20a444e86ed0e36) (w 0x226c404886f10ba 0x7442486271146 0x1fc6f946ed9142 0x1fbc6dd87d506ba)) (q (w 0x21740e381f303ee 0x1bdc15f471b9142 0x19cc70686708def 0x89c63489f90f4a) (w 0x2274359877d0f0a 0xec41d986271052 0x309a694cd691146 0x1e943ea867105fa))) (q (q (w 0xd0c37b897700fe 0x35a41828d290456 0x20241a0885d10de 0x228400e88491136) (w 0xcf40db46f78dda 0x1e8437d86df057e 0x1f5403f81d118d2 0xfc43be82fd044e)) (q (w 0x227437b834f06a6 0x189c44d885d1052 0x1c6c1d983a91142 0xd0440488a30dda) (w 0x1bde437801d1092 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14564114486),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(14,963872587053916246),(15,896312544523829383),(16,130868802688602808906743815),(32,65289410570967669760229511),(35,4706014259679983407852216439144582),(44,1425454),(46,120960977551507),(48,111611974123661),(51,15167774859),(102,64683988425959420795035681),(103,936857586359476391),(113,14832787611),(118,1121502422705299616),(119,58337349292467648046719120),(209,8302007716804031750297),(245,869298093987979409),(258,80273610948643),(263,91819019944070),(264,94018043199622),(265,98416089710726),(266,124804368777350),(268,14905419600110310195234),(269,92918531571846),(270,95117554827398),(271,99515601338502),(275,23757373539),(280,69518842685763405895426071),(282,64684025391514513000480854),(284,792729753027199111),(291,819750800968704134),(292,1035923583082487942),(293,1035927981128999046),(314,1342097980676988938),(315,1342104577746755594),(324,837765199746654346),(334,16926990841650492131713038),(338,66498447071047290813808778),(354,1414215499172503594),(362,122105197422654854925770786),(388,26599578080260235488075790),(389,842273747646120104),(393,100067639189650),(394,56221839838157080735432850),(396,96218408689806),(401,14020088496554242416693),(411,103375185313602399407587400),(416,9298122889035471306838),(425,123617129618052973334986786),(436,614054529363309102598229131288),(442,136902151209113),(484,9335016375533689962582),(513,14020088509751603503195),(514,14794739153262386675778),(521,1468229558448218118),(538,120410080493710),(543,16980189360),(547,614088687900872197106937569428),(550,181424519471114),(553,123709756719309),(564,963137299869344482792256454666),(579,936859786657513607),(586,19647258443769187041280026),(587,11745468558),(589,14228791441),(597,123709286916241),(608,111838108835818465202454612),(609,27808651491857247890653210),(626,16443465941),(632,9003002018649834406041),(639,37783396371375504717447200),(640,14698602650),(643,896316391606640786),(656,136904298954912),(658,16980345019),(663,136903761952921),(667,963866538196279382),(683,80274080784430),(684,1540281106246066198),(686,12987070831177367224400),(699,247617025508246573941046968386),(704,1139531116543705242),(706,139103053766856),(719,123707608785038),(723,1044956623813607624),(724,1067468022397354126),(731,136355079839911),(732,1859799),(749,12765561280206345822239),(750,128106460790951),(753,15235342503),(759,1621353597059530792),(774,1679530),(778,200118431744044),(782,139104865714381),(783,136903560380502),(788,26106183726),(806,41875225656870626255582801014469173304),(813,120410080870554),(829,16980582593),(830,114362498277535),(831,1139516821147631786),(832,9187473963536380199117),(833,1139547606466412574),(837,124523971651324565479186520),(844,1414215499172503607),(845,14057355783472813899863),(851,14351864145614343323654),(852,8486466155289070788742),(853,14647012050793696149510),(854,14315123789751604543522),(855,14942159955973048975366),(856,15089733908562725388294),(857,15089887040847405711394),(858,1013430873176088721),(859,18136064262251954405982246),(860,3481903),(861,3514655),(862,3547451),(863,37782916774058281973399612),(864,247603725700719154157431570448),(865,3318025),(866,3481873),(870,3449113),(871,3514649),(872,3547417),(874,3383583),(878,9150593972441799458873),(879,3547423),(880,14647165183078376472610),(881,11695686131284848214050),(882,1414224301640867890),(883,26575945774),(884,121510599155912),(885,720663361889706131),(886,41875712459468377604943344552129298480),(887,247603725590029681966163705866),(889,3350827),(890,3383599),(891,41875712459468377604943344552129200170),(892,15101231313),(894,824246153117778006),(896,12987052816778589241376),(897,29319845736440270149992480),(898,37781330205429911982964758),(900,106115489964192),(902,3547447),(903,11548112178695171801122),(905,3350841),(906,3383611),(907,864778549428609088),(909,5030567478379814544272086066913311),(911,1711498158918041660),(912,111062486999175),(913,80273610948675),(919,3547457),(920,3187043),(921,7895922589220525842465),(922,139102919499976),(923,16980394186),(924,3187015),(925,14942313105852063088706),(926,15052993570294320398402),(927,3219811),(928,27506309415048039130251290),(929,3318087),(931,3689727158897085054986),(932,2711851),(933,1139531666568159420),(934,3187027),(935,10551929453568162258958),(937,130306356682952),(938,3514711),(940,16980344949),(941,129757875806377),(942,2842911),(944,3514715),(946,19647258394216945615552526),(947,711649014735487006),(951,3514721),(952,3252579),(954,1035908187906162790),(955,1116972981198831736),(956,136355885244595),(959,7505368091069154493271933027049527),(963,32946918275615548856664098),(964,15237947404190225203287),(966,127007150432391),(967,109412615340170),(968,1418702609883955260),(969,98968060395688),(970,124829892846880321117552727),(971,2454431560583041301546289728946210),(972,227056936566834),(973,3416435),(974,3449203),(977,27808651527870649867649038),(980,13959807115),(981,4464634531228745654297),(984,1950089428668399638),(985,13758505102),(987,37783396411922746716946464),(988,27808651491856696322809878),(992,1736913),(996,123617277192009961460531234),(997,27808651550416138681237526),(1009,684627416971264024),(1022,990879889623253131),(1023,1950155949793017888),(1035,14430060745),(1036,1393961290849588103069511313695559298450915360),(1038,819735405792378934),(1040,837749804301860922),(1042,864771402066083904),(1043,106114684657824),(1045,963869287847886934),(1047,981864992377716826),(1049,1008886590141939808),(1051,6490985149463174725240367836741664),(1053,30831261152755906758393862),(1055,1135006073687965820),(1057,117661972979891),(1061,136904298930385),(1062,37783396371375504784556064),(1063,126458200195277),(1064,16980320460),(1066,3394610784962370650134),(1121,119311240405196),(1122,13557637262),(1123,2629919),(1124,1445673074652561430),(1125,9150621011629736509529),(1126,1292568831210160160),(1127,10551947470165694996502),(1128,5030592243526353662436694458499104),(1129,13758750865),(1130,1950094376537817120),(1131,1292568830941724704),(1132,3449209),(1133,3088705),(1134,36574286156377732283760672),(1135,8264979067335235330075),(1136,119311441690777),(1137,29319845736440270485192726),(1138,36574286124867380446691360),(1139,36574286124865180886564896),(1140,8486484160886587252763),(1141,2892063),(1142,3088695),(1143,1896081971361808440),(1144,36574286084320138245832736),(1145,14765744338),(1146,1067467474655035534),(1147,102816082608270),(1148,87971601735822),(1149,2482463),(1150,64383048328715367900954771),(1151,86441553801713007995387935),(1152,846779546229530771),(1153,87971601784967),(1154,10551947470165694996494),(1155,86441775180659589822799886),(1156,1008893187613794337),(1157,6369444191570174142607773384761394),(1158,968374535870169230),(1159,11437526296992653131814),(1160,123709823778961),(1161,11806479192865622130736),(1162,1139544860908757171),(1163,127557577531568),(1164,10551974489564368805902),(1165,1117015867454570701),(1166,2629947),(1167,1445688469694595114),(1168,64683988425928083304095761),(1169,88520954478656),(1170,8154325639884241059904),(1171,16980443344),(1172,103912170848314),(1173,108862389870731),(1174,1013424278857842841),(1175,1589839395187032124),(1176,15101264032),(1177,87971601793169),(1178,968361891486441614),(1179,96218006151322),(1180,963850593868234838),(1181,123709823385745),(1182,1670904189352116284),(1183,55314591967526261657600136),(1184,2892097),(1185,8486322025257252274310),(1186,106115221495968),(1187,123708548317337),(1188,3449143),(1189,1896046233139855382),(1190,1292586425543950368),(1191,3121473),(1192,986382887871013007),(1193,3383643),(1194,869291496448458905),(1195,2842939),(1196,3416379),(1197,2580767),(1198,85221144477754),(1199,1134987379708313724),(1200,837756952268292154),(1201,963867638781100048),(1202,123709890978001),(1203,8302030243596516425758),(1204,139103322177696),(1205,127008023118026),(1206,139103321718937),(1207,139103322218696),(1208,1139531664957218976),(1209,29319845722916825407553568),(1210,720663361620754478),(1211,3383607),(1212,36574286084320138514333728),(1213,1950094376806252576),(1214,2629943),(1215,1445686270402805782),(1216,2810167),(1217,1292563883072208918),(1218,3449175),(1219,2810143),(1220,26599578080272879938953242),(1221,3383639),(1222,3088727),(1223,2547999),(1224,1292563332980850710),(1225,7896026205551691227270),(1226,8301904128513366237320),(1227,869298093920985248),(1228,1139516820342284448),(1229,9150548936445525671993),(1230,1396148323769171990),(1231,9150593984536427307062),(1232,3579060207452397232153),(1233,3416445),(1234,87971601793163),(1235,7121285487298574753916),(1236,96768768688287),(1237,14315123807345938333762),(1238,8486322025257252348046),(1239,1621353595046060072),(1240,842261101920067731),(1241,7121267458605139001480),(1242,1117022465396703432),(1243,102816149790886),(1244,788217356300238987),(1245,129755929600175),(1246,96217939001494),(1247,106115490054319),(1248,15975290227836303171598),(1249,557137702331060462073510567991),(1250,1414163272303042586),(1251,986406526632845459),(1252,3416411),(1253,106114214731921),(1254,3394610785512998879258),(1255,118211460276366),(1256,1558296054712688666),(1257,139101174341792),(1258,7674737343057508827270),(1259,8301989710652933456032),(1260,869298094323531929),(1261,824246703410593939),(1262,1035947767908458579),(1263,19647110820264355939139598),(1264,114362162716832),(1265,1117022465396441256),(1266,134702658117778),(1267,869295345141883022),(1268,14564270256),(1269,127558584238283),(1270,106115489988767),(1271,37783396384898949862441016),(1272,127007552839815),(1273,869291496448450713),(1274,11806208971939372072977),(1275,3039547),(1276,3383667),(1277,3039553),(1278,118208171557017),(1279,1116998273120780461),(1280,1711436585998450748),(1281,37783396389389903293972512),(1282,1715907196183052320),(1283,37783211921949166198521888),(1284,8080642262877332463759),(1285,3039543),(1286,65289669010057027776749704),(1287,102816753819802),(1288,37783396497499936803749944),(1289,2028448957264014187361744988487686),(1290,2028404384168011861222355525255174),(1291,1896143544348737592),(1292,1693419986251063352),(1293,13872496542762679066649),(1294,127556973363343),(1295,1135043456143368222),(1296,963817603619627039),(1297,127007955288150),(1298,1135024761694109782),(1299,176483629695074),(1300,455615435328185125307208048783),(1301,977373487780929670),(1302,8053899350),(1303,16710942806),(1304,828762947891413043),(1305,120409476554894),(1306,114359343890567),(1307,1666400589724663858),(1308,337597330710264958927795268359064186519577),(1309,1035945575596540038),(1310,1396148323836420118),(1311,1017924578943811722),(1312,1116976274834137143),(1313,19647258443765338347929626),(1314,1715924790516842528),(1315,121510196502728),(1316,1414162722278686746),(1317,1884387),(1318,15101173905),(1319,87971601760391),(1320,15167873163),(1321,14698463374),(1322,11806461178466844147744),(1323,16980394154),(1324,203426093613106),(1325,96216797241383),(1326,1121502422705234089),(1327,102816149790862),(1328,16980541660),(1329,7084261359569871495198),(1330,16710811702),(1331,1666385743700254775),(1332,94018982895755),(1333,2040035),(1334,1859767),(1335,7933045819780329840787),(1336,139104060407989),(1337,103915594293390),(1338,96218677321870),(1339,126457394716847),(1340,71334297747781722267123744),(1341,106115490046121),(1342,13490045063),(1343,129757875929289),(1344,819754099772031030),(1345,1117027413601517748),(1346,1013426477881090183),(1347,1693488158186602552),(1348,213860112490506),(1349,15101296856),(1350,87420973473838),(1351,96218408665137),(1352,1040455769877454919),(1353,1139544860908855483),(1354,7416487435123968778406),(1355,9150449786876590481433),(1356,91819892490375),(1357,123709890977992),(1358,121510599164104),(1359,114362766712991),(1360,1121531013229125840),(1361,134704738697416),(1362,123709622509772),(1363,123709823778975),(1364,15839535280),(1365,136904298930380),(1366,8486322025255373201542),(1367,13872496542762007986201),(1368,13872514559909296537625),(1369,810742502202261534),(1370,96218408665227),(1371,111063963394207),(1372,15101149382),(1373,106115020226720),(1374,74960522106096258303393944),(1375,720663361889640587),(1376,123709823721632),(1377,139104060407869),(1378,139104060383445),(1379,569517102945257209550647640198),(1380,87971601760395),(1381,1013412731167121555),(1382,14698545350),(1383,6715263390866586460175),(1384,6715398548333900587023),(1385,10551929440923711389721),(1386,1292566082363932698),(1387,16926990841650492131688462),(1388,986391685037965471),(1389,136904701509808),(1390,106115490054297),(1391,123709622419609),(1392,13959503921),(1393,931027631282565655659077173273),(1394,134702725243050),(1395,29319698112917294823981078),(1396,29319698112917294823981070),(1397,12765709902292852490266),(1398,7674737343058112921744),(1399,27506309415020548453507086),(1400,29319845736440270149648410),(1401,190773052850258),(1402,1103488024195801248),(1403,16980394189),(1404,716156463458951310),(1405,120407261962382),(1406,963869288183488598),(1407,1292563883072307222),(1408,16926990841650492131721238),(1409,1035947225669828810),(1410,1544752266454679566),(1411,26599578134303431016497166),(1412,720663361621221518),(1413,1035925232752582790),(1414,139101174431903),(1415,2069045967748743301938436611784736),(1416,16980394203),(1417,106115422945433),(1418,1540281106246066246),(1419,309517654212968340240143351840),(1420,1589839395724034140),(1421,87421510336545),(1422,13557612625),(1423,13556654151),(1424,13960298631),(1425,27808651550401292455370778),(1426,15101149319),(1427,12953493657),(1428,123709823778849),(1429,1035908187906162735),(1430,37783211994024354570240032),(1431,1035945575999684808),(1432,10551929453568162258970),(1433,10588976081698453446681),(1434,29319845722928921511723030),(1435,1035951623716372680),(1436,123709823811744),(1437,12765561280205473407007),(1438,14228742344),(1439,66196584740194434405253259),(1440,11437373169657520209951),(1441,544755279439118142566552436874),(1442,1697892797673570336),(1443,106114683740217),(1444,123709354016928),(1445,106115422896282),(1446,15839133801),(1447,8117414153834812571793),(1448,1693481561117065304),(1449,1585381974309797920),(1450,1418702609883824188),(1451,136905037242576),(1452,96218408804491),(1453,824246703410585742),(1454,1139540462862344379),(1455,15168307339),(1456,8707881118572953829547),(1457,27808651554922487624187926),(1458,36573400654127492019470361),(1459,15101305032),(1460,106114483224721),(1461,1292583676697788442),(1462,13960085677),(1463,1062973769357050028),(1464,37783396411922744837865497),(1465,963876435814318166),(1466,12618009843415447429145),(1467,792729753094414482),(1468,36573216146123571549315086),(1469,66498926812511040064135308),(1470,15101239456),(1471,120410079993883),(1472,12617969311018800898073),(1473,32946918311657541894422572),(1474,32946918311657541894422589),(1475,1666395640714379335),(1476,13288743054),(1477,14765744315),(1478,720663361621205127),(1479,14698004551),(1480,931024605758134528723592339478),(1481,10551929440373620023313),(1482,14698619093),(1483,1013428124329910414),(1484,87971601760401),(1485,4021727996733640753158),(1486,1855549574715605080),(1487,10552235715936553009183),(1488,15570698413),(1489,127007553306825),(1490,13872496542763148582935),(1491,3039579),(1492,869296444452053046),(1493,106115490046105),(1494,123705796796561),(1495,16980353224),(1496,139104060244156),(1497,1139547061006074073),(1498,3039575),(1499,1008911880251637793),(1500,9150648036529458970823),(1501,792729752825897095),(1502,990894734506721427),(1503,106115489857681),(1504,139101174235281),(1505,127008626122806),(1506,1666526483470663730),(1507,15839338695),(1508,127557309046929),(1509,1851597),(1510,139104865714388),(1511,15168397517),(1512,12953518225),(1513,37783211944482009621430304),(1514,29319845722916825407619104),(1515,1666400589724794962),(1516,120409141239986),(1517,103916064104594),(1518,6899902037117254189202),(1519,842273197286178962),(1520,29319845686869884500394006),(1521,16980320457),(1522,103366643761291),(1523,57128644878783260614418486),(1524,990912328907784394),(1525,123709823836320),(1526,309514329630174497402702397472),(1527,139103322054816),(1528,14832853192),(1529,129755929501835),(1530,1121502421899804825),(1531,14832836817),(1532,127558450053325),(1533,2535553769544281850010258850988064),(1534,819742553758810166),(1535,11806479192865622130720),(1536,11806479192865622065184),(1537,846779546498138282),(1538,16980345005),(1539,65288783422205408773849233),(1540,7084346957107501006992),(1541,29319845736440270485192730),(1542,106115221594271),(1543,9150404751430072582169),(1544,102816284008602),(1545,16979959901),(1546,960671696029296940649682370594),(1547,1445708812606111776),(1548,986403230916870298),(1549,6494033124651959435400),(1550,1139547057784520877),(1551,94018647244934),(1552,10671571089),(1553,8117553800061971488970),(1554,13960061073),(1556,1121523865061097589),(1557,102816283836555),(1558,569517707961641409315949715604),(1559,5866744739803985289270),(1560,1116992771535577142),(1561,123615100291544634567647238),(1562,11806479223652350337056),(1563,114859759342597481028821024),(1564,117269494144196338226946082),(1565,37781330205425513064038426),(1566,122407096840658888262115334),(1567,123709555343560),(1568,11806208973589042167833),(1569,102816485294234),(1570,819708464468508697),(1571,139102919286954),(1572,936857586358763574),(1573,96768768655505),(1574,869298644146520118),(1575,96218677125262),(1576,103366643802266),(1577,1049453075944235176),(1578,109413622153383),(1579,1049465169229701263),(1580,819735406262214710),(1581,869295894964723857),(1582,1040428282691272873),(1583,103366643761299),(1584,129756332269741),(1585,1589820702147141654),(1586,118211459817607),(1587,127007552954503),(1588,916151799293568578047799943223),(1589,13557637318),(1590,846779545021571226),(1591,1117022465396433069),(1592,8264825944946160115767),(1593,19647073926779507122053142),(1594,67707778714526292569571424),(1595,98416425255046),(1596,842273197621723275),(1597,788210208669253766),(1598,1396148323836420134),(1599,8043465016613079097377),(1600,118208238706835),(1601,7932816107608877383704),(1602,15168397482),(1603,123709554950289),(1604,66499000662499789755531306),(1605,13651113082135461191735),(1606,129757808771242),(1607,1139540460714762419),(1608,19647258430258388293517350),(1609,986404327542382734),(1610,1008923974476701785),(1611,986405979695562898),(1612,128107064926350),(1613,1049465171377447046),(1614,57128607994349596349423751),(1615,1035947225669755014),(1616,87971601694859),(1617,16712040649),(1618,15168282794),(1619,12617969311018801094687),(1620,80274080784414),(1621,102815075917974),(1622,15168020650),(1623,554660008826812758685718421535),(1624,26296202859679909463449614),(1625,123709555343515),(1626,14697062415),(1627,837768498281513018),(1628,788217906391621767),(1629,810744701695393960),(1630,56826413423925238221193362),(1631,846779546095444138),(1632,1139547061005811892),(1633,864790096045736000),(1634,7084337941660231131200),(1635,986399381686542483),(1636,102816753819818),(1637,101716571013289),(1638,87421443252359),(1639,9334894774494990540970),(1640,1139547060603052205),(1641,842269349196808334),(1642,1013397337601654926),(1643,9150566928848098377817),(1644,1121520016502104240),(1645,16980443312),(1646,69520060742900351029821599),(1647,1013422628717985940),(1648,788217355763310608),(1649,37782510941183411468107802),(1650,1134986279055695888),(1651,869297544567840928),(1652,56826413423925238221193367),(1653,14698102926),(1654,124258371461295),(1655,58337644507940566846529706),(1656,1121502421899878560),(1657,123314123327853821684154434),(1658,96768768532615),(1659,810745251451093022),(1660,126455515430942),(1661,15168037037),(1662,716156463526002742),(1663,810745250310135838),(1664,65289410570967669760229521),(1665,16980345013),(1666,708154901664426648692720926751),(1667,1139547610761617589),(1668,120960977617083),(1669,123709823844564),(1670,16980541628),(1671,8043492053604476100638),(1672,130307766149332),(1673,14698545294),(1674,1139544861982654637),(1675,9150422813659485626426),(1676,9150404799260976144438),(1677,7305734908138730094727),(1678,752189109372567687),(1679,1117015863091470423),(1680,9150648010689123573927),(1681,5829855740962542395422),(1682,1558295504688332826),(1683,1117015867252736089),(1684,343040185159604966074311156435720545361960),(1685,96768768655499),(1686,9150436341506637160621),(1687,869298643206914078),(1688,76472675504789026187149456),(1689,869293696008568862),(1690,3615971714397513334806),(1691,128104850071694),(1692,8302012217653269307540),(1693,869294795721678902),(1694,7121262966551994310710),(1695,123709756276890),(1696,1013430877001801888),(1697,1013428127618662560),(1698,7969822201690503454856),(1699,9187397382547881271432),(1700,100616052662419),(1701,515043205641529215043431448602),(1702,828762948696850455),(1703,96218006151307),(1704,824246703410593945),(1705,1139544861982597307),(1706,13490184327),(1707,6752296548333794738314),(1708,6752305564330484826271),(1709,788216806007496734),(1710,114360954577031),(1711,54408119017795615619891334),(1712,6789226075725204021383),(1713,1116991675178483832),(1714,126458199654539),(1715,103371422700298189270614038),(1716,1135024761962668118),(1717,990897483285495872),(1718,124258841346225),(1719,103366643810479),(1720,96768768712870),(1721,106115221545021),(1722,9150634513634136809614),(1723,7121294495597609738408),(1724,129757540122767),(1725,846779546229465235),(1726,139102986444987),(1727,1666395640378908759),(1728,9298276004824792498293),(1729,124806650757288),(1730,6641602578041531351174),(1731,9150548930945954291766),(1732,114360417632391),(1733,120960977551547),(1734,788223404419457159),(1735,9335169514965128675508),(1736,12618117932005862875158),(1737,846779546699481258),(1738,1040437628540108969),(1739,1035948325181456584),(1740,1040437629345456297),(1741,1139513522210095258),(1742,810742502202212376),(1743,810742502403670154),(1744,1139534962619678888),(1745,3039519),(1746,69519876230419217667670063),(1747,96768767647783),(1748,995414828889276592),(1749,963853886832238615),(1750,126458199195695),(1751,126454038126616),(1752,126458467663919),(1753,136354877866031),(1754,1008905284121591904),(1755,66498447197157976790171792),(1756,7896044219949998620695),(1757,963870386016215063),(1758,1008885483583037465),(1759,54408008319304680359378960),(1760,1035926881885814886),(1761,1139516820946329760),(1762,15570698385),(1763,11437373169657520111647),(1764,720663361889624199),(1765,11806208974138932191257),(1766,12550660241),(1767,968367938397724810),(1768,1558366973212680218),(1769,1878033483897847834),(1770,19647110815760756311769105),(1771,136355885416660),(1772,1139531664621772981),(1773,941344690694856838),(1774,123709890961561),(1775,8486213926217247629345),(1776,96218677239953),(1777,869298093786661009),(1778,1013424278857834649),(1779,10551749296938616569873),(1780,86441553675605619815735313),(1781,557137703032108839001349865531),(1782,7895918079570966880271),(1783,122408351372412926619615298),(1784,117661368008790),(1786,139100637495465),(1787,64683435023638862534590550),(1788,103366643679391),(1789,123315045737123898500644930),(1790,124259512172683),(1791,846779546430816403),(1792,7896048721899419648086),(1793,12766061180315008196639),(1794,123707676123295),(1795,6936696432327499325579),(1796,87971601784979),(1797,7896152288195422953558),(1799,6490985156112635803088851235635232),(1800,788217906391629969),(1801,96768768688267),(1802,14765744275),(1803,7895994673756424421462),(1804,100617126535303),(1805,87971601719435),(1807,14698545287),(1808,12953542815),(1809,2535548817784124609397872354738207),(1810,963137300016918435382201303046),(1811,15101288583),(1812,96217938968603),(1813,1117022465396703374),(1814,7896017203849323454550),(1816,15100256345),(1817,4564072036941836350514093894336544),(1818,1418650926796947470),(1819,720663361822548110),(1820,18136064199188363872485390),(1821,136902151151775),(1822,96768768655375),(1823,123709554942105),(1824,139103724503209),(1825,1072109273213833035960054702106),(1826,9187442425142298542166),(1827,16980082864),(1829,6936773003967330467988),(1830,1013430876128936089),(1833,15200662116067015270441),(1834,9335043410874678501462),(1835,16980385945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518805,get4 s2518805 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518805 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31a4083810d1075 0x1c1c35d879b0372 0x1bee414888d0e16 0x41c086835b1429) (w 0xe3437d834918fa 0xaec15c82730722 0x1bb41d983b10dee 0x21bc414889d111a)) (q (w 0x189c40488a310ba 0x9ce450801d1092 0x1adc4bb8e531a51 0x35a415a82b118fa) (w 0x1c6c1fc438d860a 0x9cc169838d069e 0xd04437885d1142 0x74424889b1012))) (q (q (w 0xe3617e8dc484e7 0x189c1c8c65d113d 0x7430f82728ddb 0xd6c115834284e7) (w 0x1bee0ae8e248def 0x142c5a8471b8d5a 0x159c3088a8b0c62 0x23643da8a010d22)) (q (w 0x128c1c987190e2a 0x27ac57685e6942b 0x37ac17e85f3082e 0x37742c88da90a8a) (w 0x7ec5a485b10b5e 0x128c313889f1146 0x11a24f5c61f1092 0xbcc5b64469820e)))) (q (q (q (w 0x21bc4f5827295db 0x28f2139c341003a 0x23b61ae8a1b11da 0x25c49c81150fde) (w 0x6fc0e080fb0052 0xecc1a98d2893d7 0x12dc3be8e0b1402 0x1bdc6348643044e)) (q (w 0x1c544a4879d0f6a 0x228c414889d0e32 0x2d4631383051ad2 0xde44bb8d270d15) (w 0x5cc4158c7d1132 0xfd417c82f3069e 0xe641d482b907ee 0x27ac0ad8b51138a))) (q (q (w 0x35a40f083051136 0x212442e88a31142 0xd04139886f003a 0x27ae1bd83f48d17) (w 0xbe41798b731056 0x2db62b6869296a3 0x1a2c0f08b511c89 0x16c2345c34104e6)) (q (w 0x164437c8b519556 0x16445554c278b1a 0x89a694c5af0b62 0x1bdc63486ad0e62) (w 0x20ac38689f9062e 0xbe417987bf0f6a 0x9c42b38da91402 0x24c450a8b490b5e))))) (q (q (q (q (w 0xc14414889d0946 0x189c0f78d691146 0x24c2138c8a110ba 0x1e9437bc6730a16) (w 0x270c0f78c7d12ee 0x26ba50acd690752 0x1e9433986710862 0x1e146b4877f13f2)) (q (w 0x285411586b30efa 0xecc1d889c30c4e 0x227445082710752 0x187c42e88a31052) (w 0x21bc1a082730d16 0x2122138c01d1092 0x1ada139c01d0c4e 0x21bc1828c910562))) (q (q (w 0xd0600e884910ba 0xad415c891f07c1 0x21744378341060a 0x21fc4cd801d1092) (w 0x375a139c2730722 0x1a7c2ca8baf0be6 0x227c1a0c6170d46 0x9c400e88490c4e)) (q (w 0x212437682730752 0xf541a04273803a 0x189c44f827304e2 0x9c433d801d1092) (w 0x204357401d84e6 0x185c31b40818106 0x9c60f6893a8107 0x2022139c4b51221)))) (q (q (q (w 0x13a46d443419b76 0x187e28585aa8723 0x89a345c4a30c71 0x37bc338877b0b8a) (w 0x2064394851b11b2 0x74c1f18a07109a 0x349c0ec884c8d6f 0x1dfe450889b0fde)) (q (w 0xebc35b85371011 0x223444e886f1136 0x1adc404877f0c9a 0x226c44e888d1ad2) (w 0x228443788a3075e 0x19c03484348c9b 0xb4c72140698c1e 0x5945008a030f7e))) (q (q (w 0x1ade0e983af0ada 0x35d404f8c9b1599 0x168c24786390cca 0x280c3de82d30ede) (w 0x21bc1d7889b1402 0x294a3bfc01d1142 0x10245ca80f5185a 0x183c5f4856112a2)) (q (w 0x1994525845519f6 0x1adc44c877f0ace 0x226c0e988a110de 0xac450146b7803a) (w 0x74c1d7856d1c46 0x89c28b84c08eff 0x1dbc398874d0b42 0x1ed43de8c3913f2)))))) (q (q (q (q (q (w 0x552260ca011406 0x10840908a530046 0x2e5407a817b1272 0x11545f4856100ba) (w 0x1dfc44c84c10ace 0x1adc4248627113e 0x20a444e888d03a6 0x21bc1d7889b003a)) (q (w 0x199444f44c19142 0x14dc42486b78c4e 0x1fbc6b484c11012 0x19341a7836706c2) (w 0x1306451801d1142 0x14de17d82f51055 0x1302326c0710181 0x130643f801d0cc2))) (q (q (w 0x20ac60e82e51a59 0x23423a6c36f06ee 0x29e42478481151e 0xd3c1a5874d1a4e) (w 0xd321a5c01d1142 0x130c07d83a9191e 0x20ac68185670f72 0x185c00e82e90582)) (q (w 0x1d36437816504de 0x20c6908481059d 0x115444c834b0e9a 0x185c52b86070896) (w 0x743328a6d19a2 0xcbc34f434b9012 0x1dfe1748df48e9b 0x7123a6c3330e99)))) (q (q (q (w 0x2bf41618d030322 0x7414286fd1ab2 0x278c0508d369033 0x185c52b881919b6) (w 0xd2c00e8a6d0cca 0x721a5c4c110fe 0x21241a588d18cc2 0x292c5b08a568697)) (q (w 0x130430b82ad044a 0xa6c60e49118696 0x295c303806d0512 0xd2c15689111496) (w 0x29fa260c4c10c2e 0x199426049118966 0x12cc31c44c1803a 0x1bb4260491f8be6))) (q (q (w 0x24445d8434b8696 0x74c39988088983 0xd2e43f889b0696 0x1fbc0fa8adf1261) (w 0x128c4278e3306ce 0x21fc43783af0696 0x7433288a11146 0x2d246d485b08ddb)) (q (w 0x7433086ec8e67 0x185c2518e2a8ddb 0x226436a890500f2 0xd9c72b87ee92a3) (w 0x185c55449c387ce 0x1c944e182d31407 0x1bb41a5866512a2 0x74437887f1142))))) (q (q (q (q (w 0x280c40c8a5692a3 0x2544404801d14da 0x280a40cc6ed0696 0xd2c40c857d1caa) (w 0x1adc00e457d8dda 0x15f6468857d1092 0x1ad2376caab0b59 0x24844b146b583fe)) (q (w 0x1fbc5fc8ade9033 0x244c33783670bd2 0x1efc3dd872f11b2 0x228c1d78d690d26) (w 0x159c43788a10a16 0x128c2d789311692 0x21fc2be834b038e 0x23443408aaa91a3))) (q (q (w 0xd2c49884a30b5e 0x1fba340c57d038e 0x2ce43ea853503aa 0x20240e382710b5a) (w 0x206411a48d19442 0x288440481c7019a 0x8d61b78d44819b 0xb643ea84b50e65)) (q (w 0x71c46880cd1092 0xd2c2be868105a6 0x164c46840cd90fe 0x15f41a5887f019a) (w 0x2dcc6f1882a819b 0x74066836d06e2 0xfe417b8b728697 0xd2e066834b07ea)))) (q (q (q (w 0x22aa2bec35907c5 0x19ca340c8c10ada 0x20663d283e30d1a 0x162468c2d914a9) (w 0xa045f2492194be 0x258e4c78dc692a3 0x37124c7c09f05a1 0x1b4c0b549c38bea)) (q (w 0x119434a416b8d56 0xb561a882d50e76 0x13f2355c09f059d 0x162369c3fb07fe) (w 0x8a41598a03859e 0x18e2159c2d300f2 0xa0c02c4a158bf2 0x2a3e5bb805894ab))) (q (q (w 0xf9a554c4650d1d 0x2f961aa8b6185ba 0x2cc25c1c5bf1705 0x2c8a57fc11115fe) (w 0x1b8c1dc4b238ada 0x1b8e04c8a748773 0x22fa5fcc9a316d9 0x1fc3b24c698c4e)) (q (w 0x32461418d8c991f 0x162647c2d9191d 0x14442d04d59937e 0x36362b688e29aeb) (w 0x129c2fc82fb0c71 0x375e17182cc9b53 0x1f9a6f1c0730819 0x1faa607ca41181e))))))) (q (q (q (q (q (q (w 0x1f8254bca41152e 0x37ae2798dbb020a 0x22aa656c27f1959 0xf9a6f9c4f9097a) (w 0x2c6cf4df5856e 0x2cf659e86069b3f 0x1d3a23ec48f08f9 0x185c35148fb91f6)) (q (w 0x1f741ac87cc9c17 0x38361f283e305b2 0x1a8c3bc86030ac5 0xf2c0be86a10742) (w 0x2b0a2b1cc470b12 0x15b43eb47798ace 0x343c40a4ac38fbe 0x343e13f8c02988f))) (q (q (w 0xe62591c1651645 0x388e1a48e1d8572 0x1c941cb82b107c9 0xac636b86d512b2) (w 0x27de4e289f71915 0x2f52712c48f14f1 0x22c25eac51106b2 0xaec61d4e2b8c4e)) (q (w 0x5941588905056e 0x96c3194e2f875e 0x2264088885e9c67 0x1a4c2328b849c87) (w 0x25f46e34b858d1e 0x193617a864c9c8b 0xf9a724c4290825 0x393e0e98e459c8a)))) (q (q (q (w 0x277c36c82b51295 0x9f41d1494b836e 0x39462888b0e84fb 0x2fa700c1791c01) (w 0x1c40d54e53891e 0x30962538c249cab 0x36fa72bc7c91bf5 0x1e4a6dfc007001a)) (q (w 0x140c64e59865a 0x129c3264e5b8006 0x39760b288568c9b 0x69a72ac3d91ca9) (w 0x53a2c1c58301ea 0xf5c0d44e5f81e6 0xddc6034e6181e6 0x270e17d89c2980f))) (q (q (w 0x398e17d85fb1b89 0x39960bc81751065 0xaaa733c06f017d 0x39a6038827f0c36) (w 0x19d2735c1170ecd 0x2aca736c3590a22 0x69a737c3c70786 0xf0c4154e7197ee)) (q (w 0x2a041ac8d629ce7 0x39de07a81589ceb 0x39e618284bd0c89 0x1ed45004e7b8b6a) (w 0x129c31b4e7d8e2a 0x25ee4bd87a09cff 0x1aba740c2a30179 0x21120b3c16702d2))))) (q (q (q (q (w 0x3a0e44388458c4e 0xdaa742c627110d 0xa646cf470f8e1e 0x3a261e98c1c9d0f) (w 0xdfc1bc8e871805 0xefc0f983f707ea 0xf4c1e78d829d17 0x3a3e0fe83f69d1b)) (q (w 0x3a4643d89051029 0xfda4ecc3cf13b1 0x3a5617e8e93877e 0xbe474bc1f307f1) (w 0x189c4084e9986fe 0x74c0e687ea9d37 0x74c0ec87e09d3b 0x2c003882e9d3f))) (q (q (w 0x185c3ad4ea1801a 0x3a9603f8aee9d47 0x3a9e455816510f1 0x1a8a754c51d10f1) (w 0xbc40f54eab8322 0x19fe6cf867e85e3 0x75c3ea4ead8616 0xf4c1784eaf8fde)) (q (w 0x15b4576883e85e3 0x1da42d285a1091e 0x1fc3e743d38daa 0x14744604aed836e) (w 0x3aa43f44eb18ff2 0x37a456987c29d53 0x1fc0db4de982ca 0x37a46dc8aec9d67)))) (q (q (q (w 0x144c4514aed89e6 0x379c4044de98ff2 0xf4c4674eb58faa 0xbdc0fb8cf087a7) (w 0x7440eb87e09d6f 0x1f140e687c29d73 0xdc44a24ebb9d72 0x3afe28987f49d7b)) (q (w 0x75c3f8856d0ff1 0x115451f4ec19586 0xab45368b5f1d87 0x189c33288109d8b) (w 0x3b162478ec49d8f 0x40c27c84b711e5 0x3b262d287691316 0x3b2e2b38ec51d8e))) (q (q (w 0x3b1a762cec51d91 0x13ea764cecb039a 0x16843b4898b171e 0x1b7c08181b700f2) (w 0x3b1c76485a10ee6 0x34bc5df87c4971f 0x2e3c0e38eb9039a 0xf347504b8f826e)) (q (w 0x7dc5df4eb987a2 0x189c33288a89d93 0x1f5a765cb8f0ada 0x103c24584a715da) (w 0x6dc27d807900fe 0x1dcc3b486df1316 0x22b475287de95db 0x2bb42d08ecb17a2)))))) (q (q (q (q (q (w 0x2e3c08181cd026e 0xf4c4564ecd8a26 0x16841b68ecb10f6 0x4dc5c78aed1d9a) (w 0xf4e0818513039a 0x2dba576c2251d11 0x2bb45258b6f8c2e 0x261c4674b8f8cca)) (q (w 0x19c6b24e898ab2 0x3b2e1568b8e80cf 0x2f621e9c66107a6 0x186c1858d9f0776) (w 0x29b422a86070c1e 0x224c5fd4bd987a6 0x2fee45488bf106a 0x2f64766c6270cca))) (q (q (w 0xfd25ecc513039a 0x367c1b68d030322 0x2bb4185839f0742 0xf4c5ec83c10cf6) (w 0xfcc0ce8ec48617 0x144c0e682f907f2 0x2fea1e9c30b06e2 0xf4c7664bd98c4e)) (q (w 0x3b2a1e9c513039a 0xfca1e9c3d30cf6 0xc2c1b882f9077e 0x1604421430b87a6) (w 0x5f42c48d090742 0xd2e0fb834a87a7 0x392a2c0ce911159 0x22b21f7c3d107de)))) (q (q (q (w 0x2da2421c87b02ca 0x5943e74b6983ee 0x6dc0d9807f0fae 0xc2c33386b69a13) (w 0x199c33088a08617 0x392e143860e8d6f 0x361600580071b09 0x36fa185c30b1d8d)) (q (w 0x36ba748c1d1164e 0x345954ec58616 0xf4417c80070016 0x7cc5938add07f2) (w 0x36ba762c6651d8a 0x3b1418583730cca 0x3b16108860e8617 0xbe46d2c00b1b49))) (q (q (w 0x30341fa83f907a2 0x199418581e11a92 0x3b2e0b789a49d8f 0x3b363f4851310dd) (w 0x2e32144ca690511 0x7841854a698252 0x3b461e887089d9f 0xdb41858d491b4a)) (q (w 0x3b1c3328ecf06e2 0x36966c88ea08617 0x376a763c0970389 0x2846ad4ddb8046) (w 0x320e08f8c829ab7 0x3326f5c3391bd5 0x77471b434b8696 0x2bb633d8aec9c6f))))) (q (q (q (q (w 0x327270dc1df1c35 0x3746bd4c9d8056 0x3be11280ee81bb 0x39a20d1c37f0345) (w 0x89460e4d7b85ea 0x1e1e2df8786983b 0x33625d6c1f11759 0x73c6474cd98812)) (q (w 0x37560e78dd4991f 0x2a121e9c3cb07a5 0x7840774a858812 0x35ee1e38d7a81df) (w 0x19fa734c213074d 0x75c3f4467f8f26 0xdb46e14ecf8f9e 0x3b4e14883929b87))) (q (q (w 0xc2c76ac6651c55 0x20ca76cc1fb1daf 0x2d242a24edb9c36 0x293a76fc5b11dbb) (w 0x2cc1fc4ee18252 0x4741b9899519aa 0x265466a80230092 0x335675e811d128e)) (q (w 0x2abc3d284a30f29 0x358c750882b0a2a 0xdb41798d9d1b02 0x3af41fa83f7069e) (w 0x1e5676c8ed719aa 0x2c10785e70ee9 0x3b7c5428443086e 0x352431389310946)))) (q (q (q (w 0xa7c66a8ebd1b06 0x1e546068ed907f2 0x27a476e4a859dae 0xfa449884a313d3) (w 0x1e5476c8ed719aa 0x128c2d74795950a 0x3b5c3ca8a858afe 0x7243f847959db2)) (q (w 0x36d266ac80b0fae 0x2b7c2d84ed7879a 0x14d629a8b389dbb 0x15fc6d24b398b5a) (w 0x128c3d285af1316 0x358c6ce8103155e 0x34cc6da882b1b02 0xfdc1a7836d05e6))) (q (q (w 0x3af43ca830b07ea 0x27a42d841039db2 0x27524f4c4b505fa 0x128c76f8437000e) (w 0x27a476883cd1262 0xc2c15681031daa 0x40e76c8ebd0f2a 0x3a823cacebd1dad)) (q (w 0x159c2bf86930d36 0x24c4251850b0b5e 0x2c9c5b9883f1b02 0xfe414f87950752) (w 0x3af4081837307ea 0x40e3308ed90616 0x274c1568ead171d 0x3b640818dc31d7a)))))))) (q (q (q (q (q (q (q (w 0x1b4c44641038cc2 0x1a4e11b89b68617 0x21ca34dc3110425 0x32ea3cac86f0a22) (w 0xbb41b689e30c36 0x40c53d8059137e 0x1a4c6bb436d8cca 0xdb41f6810300b2)) (q (w 0xb343018a3a8d27 0x18ac24f8046907f 0x2b1c6bc8603090a 0x8dc4f382c9193a) (w 0x7dc1e683d11976 0x1643328a4b07da 0xdb41f581030d26 0x326c31c404783e6))) (q (q (w 0xfae04c8d6486db 0xbb41f6cabb1975 0x162349cebd00b2 0x1a4c17983f71a5a) (w 0x228a023c103008e 0x265a081c8b50a22 0x199c023469387a2 0x32341618488808f)) (q (w 0x22f4313885290df 0x265e137839290a7 0x14446da49b78752 0x294a4eac82b1ac6) (w 0x159c47949e780f2 0x1e5443c49e9896e 0x29ee17383f88f2b 0x2012563c2371a55)))) (q (q (q (w 0x1f425c7ce9d1d3e 0x76c6704c8d83ae 0x7643f14cc5998a 0x21ac0ec87e899c3) (w 0x34b60ef89da9a57 0x71c08e8cc50385 0x36960f289b09b03 0x2db257cc08f15f1)) (q (w 0x381a522c56d148a 0xc441084dc383e2 0x39aa703c3a30742 0x159c59a4e6b823a) (w 0x2cd62b28561096e 0x1faa756c0870f51 0x354455f8ebd991a 0x39ac0df4ed5838e))) (q (q (w 0x33276bc7e30ece 0x3b8e2888ed98cce 0x3b9606d8e6b0fc5 0x15442a784d70e8d) (w 0x3b9e1428dfc89af 0xe9a774c1f10349 0x2d4a775c2830622 0x103c4a9848b0ed2)) (q (w 0x28ec22587410aa6 0x221c0e988108e83 0x3b5e0ec8ed69ddb 0x53a777c3cb1c0d) (w 0x1d9a515c1531456 0x3382778c82503a6 0x26f2670c8251b02 0x11405f4d81824a))))) (q (q (q (q (w 0x16942258b1e9de7 0x26143b4855309ee 0x1b5c36c86d51392 0x2544864ef5920a) (w 0x3bde2258d24921b 0x7746a84ef99476 0x82c10686449df7 0x199c5258066841b)) (q (w 0x3bfe25e87029dfb 0x227c2888eef17f5 0x3bf402c86670c4e 0x3bac1418e6897f7) (w 0x2fee77e8bfb1cd3 0x2d82777c1170699 0x16a43054b6186ca 0xa1422c80990912))) (q (q (w 0x2b1e1748ac68b53 0x30725ecc51117b1 0x3c065b78a570536 0x3c0e32483af1489) (w 0x2f6476c4f05917e 0x2fec02c8a4b1e02 0x3c0c4af4ed9808e 0x19ba783c8251042)) (q (w 0x262c46c8b150b92 0x15b42d087690eda 0x144443b887b0c92 0x27e450f863e9e13) (w 0x1684578876902ca 0x16942258b1c9e17 0x1b544e487690aa6 0x1d0403c89050dae)))) (q (q (q (w 0x17347858c4702ca 0x1d0258ec4bd081e 0x311c2c0816500f2 0x1b7c3b485a10ada) (w 0x2c7458a87571316 0x3c242888f071b02 0x33425e8efd1db2 0x221a2c0cbfb008e)) (q (w 0x3c2428885811e0a 0x16065fd8047019a 0xba411b8d79059d 0x185c681800d1e0b) (w 0x3c2c2b38efe9e17 0x295c303844b0422 0x14442c08cd10c2e 0x3bf45fd8047019a))) (q (q (w 0x16063338a4b1db2 0x20ba76cc3af140d 0x36c402c8a4b0b52 0xba411b82c89dfb) (w 0x3c3630d8c6e9dff 0x6b46258bcb00ed 0x1e4c1ed82e9046e 0x122625c009061a)) (q (w 0x13840a9815503e2 0x39c11b84c90812 0x159c0758c4b069a 0xd9c3f8811717a6) (w 0x19241d7884d069e 0x14444388881115a 0xea466040e7819a 0xc36180830d0726)))))) (q (q (q (q (q (w 0xd9c3f8836f1ddd 0x278c16982c107ce 0x1af41868f05001a 0x9bc2d087730e5e) (w 0x3c2c30b8a570ace 0x16477e8f0d01ce 0x220406685111b62 0x2fec2c08871008e)) (q (w 0x189c02c40e79496 0x39e33380e68993 0x160652b829b16dd 0x1b60368009167d) (w 0x39a45fdc45b167d 0x199c4228c4b9dd6 0x2116023888701ce 0x1b6703806d0745))) (q (q (w 0x18ca5fdc00917f5 0xd3412482611616 0x157c2b080df0c06 0x21345e9834f0ace) (w 0x2cac18883a70c92 0xea45fd8c6900b2 0x39c625805900da 0x36b2036c667108a)) (q (w 0x1b402c86670a22 0x39a41418dfc80db 0x1b60738a4b00da 0x1b45258b1101cd) (w 0x11540338a3e80db 0x116c59540679496 0x9262af8561098e 0x22fc188c3af0f6d)))) (q (q (q (w 0x9242b3862710ee 0x1b4741805900ce 0x1b4771804701ce 0x159c5964067808e) (w 0x115430385610c22 0x1212124ca4b0c92 0x138c26387c106da 0x183c2b0895f0586)) (q (w 0x11542d484350aca 0x39c0338a4b0492 0x19e03680471dc6 0x552036c32d1229) (w 0x19a124c4370876 0x19e0738a4b1622 0x1212073c2d90fb5 0x3c1c417436d8f82))) (q (q (w 0x211625e8ce28abf 0x5d4417895f1272 0x24565258a5102b6 0x199c48a85111c01) (w 0x2456033817d00ce 0x19c585c0631ac9 0x2f640664b118cce 0x2116422888a965b)) (q (w 0x13dc03c89c10ead 0x205425e8b1d0e82 0x5b44228f03117e 0x1d06066815b1e12) (w 0xb1c160883f1a41 0x19bc1468796908b 0x1af446c8c01072e 0x1a443df87bb0e5e))))) (q (q (q (q (w 0xd3442286090c22 0xd3c1b085750ae6 0x19241d7897917a6 0x20b445488ad10e2) (w 0x1643a08881111e 0x384525815b165a 0x2454588855f01b6 0x3b8c3338067008e)) (q (w 0x3b122afc915008e 0x5dc525874188aa 0x19c2af8a4b14a2 0x295c52882108abf) (w 0x157c0338a4b02ea 0x25e61a7834c922b 0x1ffc3b949c187ce 0x3a843a6834c8fff))) (q (q (w 0x254c4f185510582 0x159c2d087691e0a 0x38406d8f0b0a22 0x112c3338211019a) (w 0x3c04528860718de 0x56c023861714ae 0x24542af8a4b00ce 0x2456124842281c3)) (q (w 0x295c52881770421 0x19c525855f01c2 0x76c0ec87c280cf 0x3b5408e8abf01c3) (w 0x3b5c412455f838e 0x6c44ed81bf0abe 0x189c776455f838e 0x11c02c855f13b7)))) (q (q (q (w 0x3b945cc4abf80ce 0x20940ed81d9001e 0x5b40b781b1038e 0x2afe55f804700ce) (w 0x11c55f89db00b1 0x129c75649db80ce 0x20fc64d8634957f 0x24c253848b0cce)) (q (w 0x18d62cd8bb705de 0x11c03389db0abe 0x5bc0b68ce0907f 0x108e02284229623) (w 0x18d258ec093189d 0x19c023883f1622 0x18d6429806793b6 0x23046688d031ac5))) (q (q (w 0x2b1c47185670ada 0x228407d811d1a4e 0x1ddc31a890d1372 0x22ac023855f0b36) (w 0x360431a411d80ce 0x3b9a08ec11d0abf 0x19c3bb86351496 0x228208ec55f023a)) (q (w 0x16a43bb455f9df2 0x20fe03386351496 0x1d8448380790abd 0xda22afc1650d76) (w 0x2bc414a82530a26 0x300461b869507c6 0x5940e983af0ada 0x1d346a643699026))))))) (q (q (q (q (q (q (w 0x112c6b1830d0f72 0x3c142b3826f108a 0x185c7858a570c0e 0x1ef478683691182) (w 0x21e42af872d0e3a 0xce445084bd1cd2 0x222408e881303a6 0x18d441f8009008e)) (q (w 0x199c03388ab1496 0xc360f181c2823b 0x2b321b4c44f1555 0x292a227c4551832) (w 0x11545298a3f0842 0x28463d455f8006 0x240c58b3e8c6b 0x20fe4fc8a368f73))) (q (q (w 0x1a423d4c0970f51 0x115c3dc4845940a 0x214e2288aa48f73 0x25ac4da86191549) (w 0x214e545852910a6 0x28a1a0cdeb0681 0x241e5af860f0586 0x1422486c12b1719)) (q (w 0x7a42d649b98836 0x28160f785ac93b7 0x4ac563c09d0389 0x2cb62108a529623) (w 0xe2241dc4011075 0x2a5c42c4b3f9576 0x2e360b2854e952f 0x1f825e9c8cf0eba)))) (q (q (q (w 0x36f44064bd983aa 0x36d25fdcebb0fe6 0x74c4404c4b9d22 0xf344f54c4f9016) (w 0x31be63f888093d7 0x166620384090b31 0x3843f981d50fb1 0x31fe17c8cf081c3)) (q (w 0x2aca627cc4f1149 0x18e431b85f90c36 0x313476487cc99c3 0x11c423b89b499c7) (w 0x353617e8aba88e3 0x31fc76889eb1b69 0x360614d828893d7 0xe4a6dec1fb1a51))) (q (q (w 0xb9c6784deb8602 0x29ee1bf8a7a9bfb 0x16c2703c4b10b61 0x6ca0ffc4b103fe) (w 0xbbc48f4ead9306 0x3ac08c8150923f 0x3b5e1b086ac9dab 0x3af60708ebd1105)) (q (w 0xf9a703c2031c0d 0x9145dd4ee3981e 0x5d41088b769777 0x14b42d84ee582f2) (w 0xb4c1d48cbe9dd7 0x7b42d84eef87c6 0x3bbc1f34ef98962 0x22cc0e988129ddf))))) (q (q (q (q (w 0x21840e988009dfb 0x3c1630b8bb09e07 0xb2a73ece7d0729 0xd1c16980790452) (w 0x1b7c38683e7036e 0xd0440042cb8e5e 0xda458143419b76 0x1621b4c52b0946)) (q (w 0x261c27e4f0785da 0x20446588864930f 0x2a6c2d54f09913e 0xae015824a9e17) (w 0x3c3e1c0837b1975 0x315e1648c570599 0x2ffa6f6cded0fa9 0x4c2463c905118e))) (q (q (w 0x6ba788c0030012 0x10340a3847b08ee 0x34450941478a86 0x32450940d189aa) (w 0x188c63040c989ba 0x135660b89f488f7 0x16545d7849b1de5 0x150e0cd80be89bb)) (q (w 0x542509c0b9035d 0x30aa60bc5ad032e 0x21c7334c2b8306 0x16b477c8b6698c3) (w 0x1bc0b781a69ccf 0x3be636f81b69de7 0x6fa789c661008d 0x10dc56641e783ce)))) (q (q (q (w 0x78c6554f15887a 0x3c5e12088f69957 0x84a78cc5591101 0x1faa78dc98f0132) (w 0x19c4444f1d8392 0x19244c68aae9e3f 0x27242a64f219b22 0x49c4124f238ea2)) (q (w 0x261c0dc4f258256 0x3ca619786a09e4f 0x162795c6831025 0x1d742a94f2d85d2) (w 0x2dc1618c088ebb 0x2de22a8d130c1e 0x92c0128c550891 0x2c0038d5e9e5f))) (q (q (w 0xc6224bc4971abf 0x213a2abc0590aae 0x328c3e0840d16ae 0x3cc64ad8b3096af) (w 0x162799c37d0d0d 0x41442c4f3585a2 0xa441cb4f378fd6 0x303c54b4297852e)) (q (w 0x18762c7861c952f 0x303e2c981f90b59 0x3ce62c981e30b59 0x16ac34b8a7f12dd) (w 0x3cee0c786a28d2f 0x241279ec5f70c71 0x21da79fc1650eba 0x2ebc34e4f418c4e)))))) (q (q (q (q (q (w 0x20c2fb86770c5a 0xf646d04677924e 0x1a8234ec65d1496 0x127c3e08baf0c9e) (w 0x1a7633b869d1b43 0x193c343826319b5 0x19dc34e85f90f82 0x1a741eb8da08d3b)) (q (w 0x72c63946778cee 0xa0c777469d8202 0x2e0628a8b809b43 0x117c226874904e9) (w 0x2e342a9828f00b6 0x1af43b08399072a 0x59432287a10f3e 0x113613d8dd6851f))) (q (q (w 0x159222fc1cb15a5 0x33bc1fc474988aa 0x33be14182ed197e 0x2bf414183c3073d) (w 0x175c5d0882a9baf 0xa0c57e82c918ba 0x28846fc88088baf 0xf40614ba1838e)) (q (w 0x38046ff4df98116 0x71c74a4dff9272 0x1ccc1384e958696 0x72c44d8809096a) (w 0x3a5443f81c703b2 0x386c6d289388e67 0x28844044da5999a 0xd2c39987ef1b4a)))) (q (q (q (w 0x21fa399ce9510fe 0x14dc1e18e951742 0x37da1a5c34b0e66 0x74440481c71c6e) (w 0xd2c44d8eaf0faa 0x741df8cbc8e67 0x24e403180651df6 0x20247048b270e66)) (q (w 0x1f540ed887f03a2 0x71c1a5889b1d5e 0x26cc0ca8baa8e67 0x70c0b88023003a) (w 0x2024399811b03ce 0x76c75781d110fe 0xd2c3ea81c71136 0x3344ca801c8e67))) (q (q (w 0x70c0df802302e2 0x8e39981c70236 0x741df8b7b1625 0x37742d78475008e) (w 0x1ccc0e3853d15be 0x73c43f89310a7b 0x1f540e380231012 0x167a011c7330696)) (q (w 0x11a4cac1711b92 0x265400e804781da 0x21fc39981c91012 0x8c3f781c703aa) (w 0x3272076c34b0faa 0x70c0768b7306e2 0x20244ca801d0dfa 0x1fbc0ea81c910fe))))) (q (q (q (q (w 0x1f540e380030046 0x24e2011c7330696 0x71c0118d491d96 0x1fbc29e81a281db) (w 0x1f5407688090392 0x11c5b987330696 0x36465e4047838e 0x3a1c700839d07de)) (q (w 0x11c00e80231056 0x71c1fb83f504c6 0x6fc077813281db 0x1fbc0e48e011012) (w 0x71c1fa80ed06f2 0x74011834b0faa 0x11c00e83bf008e 0x251c5b38b38808f))) (q (q (w 0x4ce04b893881db 0x1fbc40489b10b3e 0x33443f81d5039e 0x1f543998023008e) (w 0x72011c1c70696 0x2c9c65e40479aa2 0x70408d81328347 0x77402389b1037e)) (q (w 0xdcc64e81c2808f 0x7449c86fd1756 0x5c40b7816d019a 0x72023c1dd008e) (w 0x24fa066c0cd1e26 0x2282099c03f0242 0xd3c1c2850b109a 0x228c011814f02a2)))) (q (q (q (w 0xb4c2fc826c8697 0xf8c1f2834f1336 0xbc0d986d50e4a 0xfc099834b01f6) (w 0xf0c0ca887f1056 0xea41df83c70796 0x38040ad88090046 0xdc62b685a08697)) (q (w 0x1cc169852f1c1d 0x228c0d78d310186 0x16841b8848f0ace 0x142c69c889b15ce) (w 0xd2c0be889902b2 0x3804014803f0442 0x6cc36a87690e4a 0x56c023880901f6))) (q (q (w 0x334589887f0046 0x9b4317844886e7 0xe76700803f0bf6 0x168c225848f090d) (w 0x1a8c451856d15d6 0xd2c0be8899073a 0x38040188029005e 0x1b543b486d71392)) (q (w 0x56c40480fb0366 0xe760a281970046 0x2bac2d1844b08f9 0x8c35188a30ada) (w 0x1b543b486d71392 0x11f423988f488fb 0x16b444d839d081a 0x3d40c98197028a))))))))) (q (q (q (q (q (q (q (q (w 0xd2c0be889906e6 0x6cc70080310052 0x11c40480cd01f6 0x1620a2c02302b6) (w 0x3ab415a83738472 0x98c1bf887f07ce 0x1b543928145069e 0x8c07d80290366)) (q (w 0x38040ad80471012 0x226a0a2c0cd10ba 0x8c285837101da 0x1f24679439d8ed2) (w 0x228428b851b0b46 0xdc42b68aeb07c6 0x55c44d834f070a 0x1c943b4839d182e))) (q (q (w 0x227436b86d51392 0x56c011888d1052 0xfc126817d1132 0x21fc0a280cd1c02) (w 0x21246e28eb488e7 0x1e413182690472 0x8c0ad8809036a 0xf9414a869488fb)) (q (w 0x1abc61b8219076e 0x1dac02a872f1346 0xdc42b68aeb0ee6 0xe744a985351136) (w 0x53c0ab81970a16 0x6d40d9810708fa 0x20a444e887f08e6 0x11c4048023111a)))) (q (q (q (w 0x93442e801102b6 0x22640a28e01007e 0x2c4a239c0cd02fa 0x1d2c2a0447d86fe) (w 0xdca243c437175e 0x20240da80791d6a 0x64c0a843738046 0xdcc5d680bd090e)) (q (w 0x8c0da8079006a 0x11c1a5815b1012 0x98c0668e01007e 0x363a29ec38504ba) (w 0x142c0a880f5032e 0xa4c1dc83250ce6 0x236439283e307ce 0x228429e86d90daa))) (q (q (w 0x20a444e834f070a 0x11c1a5838b0046 0x380401f824d0446 0x11cc451887f028a) (w 0x14ba192c0cd08fa 0x266c339453d8c42 0x236429ec53d1142 0x8c03c81b50db2)) (q (w 0x55c285815b1012 0x65c35186a10c8e 0xfc0a28325029e 0x11f423988a31c02) (w 0x167e06680470696 0x14f628587a50a79 0x96c01a8679090d 0x14f436a83730a6a))))) (q (q (q (q (w 0x191c351815702b6 0xc940a781970d42 0xd2c700803f028a 0x11f423988a3008e) (w 0x1d4a1b9c59f019a 0x167c1b980bf087a 0x3d40c981970d46 0x228c192814f02ae)) (q (w 0xfc0a2847d08e6 0x11c066834b1c02 0x64c740882a828b 0xccc1c3432581e6) (w 0x230c06243738d0a 0x64c41582a30c4a 0x266c477443d81e6 0x6cc29f86d91142))) (q (q (w 0x10f40a780fb028e 0x8c32384eb06e6 0x23520a3c50b02b6 0x14bc3b982d31336) (w 0x66c2cb85a1018a 0x51c350856717ee 0x226c700803d0046 0xd0a0a3c50b10fe)) (q (w 0x1ab41f3824f0c7a 0x53c23483b7069e 0x1a3c61b8695064a 0x268c03c80fb00aa) (w 0x6d40d985510e5e 0x25dc4a987730ed6 0xe741b88af10daa 0x142c0a388a30ada)))) (q (q (q (w 0x8c4468829113a 0x5f444c815b1012 0x51442e80470696 0x226c0668e01007a) (w 0x51e308887f175a 0x1e407d832502a1 0x56c01181b50366 0xb5c6fc8058887b)) (q (w 0x1f241aa83e705a6 0x123c215845d0e7a 0x1a541b885a309a6 0x11ce2b685510a9e) (w 0x30c0c9802902a1 0x126a243c03d018a 0xccc71644d381ea 0x1a842698159035e))) (q (q (w 0x121c24785a30ace 0x13ae01e802305a6 0x55c0ac80290649 0x228c27583e7069e) (w 0x268c392876908e6 0x10f436b86d51392 0x20a444e8611028e 0x56c4048023111a)) (q (w 0x11c1a5817d1132 0x380401e814510ba 0x21fc5d6889b019a 0xa47298be0828f) (w 0x1e4729432581f6 0x1b543b781b50b46 0xd3c1f387250e5a 0x228c2b6832502ae)))))) (q (q (q (q (q (w 0x8c0c981970d46 0xf40be889902b6 0x23241f343259c02 0x5640a8834f01f6) (w 0xf40ad8023064a 0x1dbc1b843259c02 0xf9c34f872d1146 0x21fc011834f06e6)) (q (w 0x66c351443d8a16 0x123c1ce80bf1146 0xa40d98ae70daa 0x56c404802301f6) (w 0x11c1a5817d1132 0x226c0668e01007a 0x11ce2858147175a 0xf9c23483550d59))) (q (q (w 0x6cc575872f00aa 0x254c3b983b5036a 0xe741b889730daa 0x1a8c14588a30ada) (w 0x53c07981971056 0xc94285843d08e6 0x8c4468829113a 0x5f444c815b1012)) (q (w 0x51442e80470696 0x226c0668e01007a 0xa2e0a3887f175a 0x64c192c49b0189) (w 0xb4c700803d01ea 0x95433a88a0887b 0xedc03986ad0a5e 0xf8c61b80bd08d2)))) (q (q (q (w 0x268c46c807900aa 0x6d40d98aeb0e5e 0x254c3b9876b0eda 0x15b41ce83710daa) (w 0xd3c1b9869f1146 0x22742858473029e 0x2024011888d1052 0x21740be889902b6)) (q (w 0x2eb444d8e01007a 0x51c145843d05a6 0x11c1a5814510fe 0x1a8c451439d819a) (w 0x2f45f0819b0ada 0x121c07d8029091e 0xb4c21e839d02a2 0x202401181470516))) (q (q (w 0xd2c0be889902b6 0x334700803d008e 0x20aa0a3cbad1136 0x5140a38b69164e) (w 0x51e46b81b4828b 0x5120cdc3c71ce5 0x2bc738428b83e2 0x1924554873c8697)) (q (w 0x16842d1851b0a2e 0x6a41dc86b30ace 0xf8c1d4831b0526 0x1b544d187250ed2) (w 0x6dc56b89df0dae 0xd3c1c280fb1142 0x20a444e815902a2 0xe2c42e8023111a))))) (q (q (q (q (w 0x7423e887f049a 0xc9218dc0791012 0x86c0ab806f04c6 0xc6c07580f5026a) (w 0x2eb444d80430516 0x11246f1432583e2 0x98c134849b018a 0xc94014802d02ae)) (q (w 0x226c0f8831b01ea 0xc6e1458043175a 0x1502192c5f50c71 0x9a4221814f01ea) (w 0x1cc25680c4870b 0x7c4269834a873b 0x3ec77c87ae8697 0x18e42f483850cea))) (q (q (w 0x14bc450899b0696 0x2eb40f88023073a 0xa2c00e847d0086 0x202418d850b00f2) (w 0xd2e07581a68637 0x30a18dc2fb0635 0x7c429b8385894e 0xc6e18d80430446)) (q (w 0xc6a1cec0310891 0xbbc73f431b808e 0x3ac13e8938887b 0xc6c0cd8071034a) (w 0x9f60f88145003a 0x2fdc2d087ff0185 0x37fa224c5670a16 0x20ac07981a500de)))) (q (q (q (w 0xc6c0cd81f1028a 0x20aa13ec27d003a 0x5140d28071141e 0x7418d819b03e2) (w 0x21fc4cd844888e7 0x351c2398d451626 0x69423c80711056 0x66c44d80230352)) (q (w 0x2eb40a2801d0636 0x51613e803d03e2 0x1c4224c49b017d 0x51407a80f31056) (w 0x9f401e81f10636 0x1bfc15a82de828b 0xd1c149824f0dc2 0x21fc4cd83e707c6))) (q (q (w 0x20ac1fb83171a8e 0x11e403880ad0156 0x252439281a9034a 0x4d436c86d501d6) (w 0x3ec01481b71c02 0x2940118829113a 0x369440481f110ba 0x1e400e831b0336)) (q (w 0x19241dc427d828a 0xf8c33a829304aa 0x1db439788d907ce 0x21fc2d088e50ee6) (w 0xde4285834f1142 0x5440a783171a8e 0x11e403880ab1056 0x22740d481a50ace))))))) (q (q (q (q (q (q (w 0x7c41c580231052 0xc6c0cd8bad1136 0x9f613e8145003a 0x23449c80651979) (w 0xa2c13e80eb01e6 0x7418d819b028a 0xef41708cbe828b 0xef4415427d84f2)) (q (w 0xdec1f9428b8776 0xb3401582c88527 0xb7e0f4896c8057 0x7fa072c0e50625) (w 0x7fe35a896f0a76 0x300a18dc245131d 0xa041cf43b98796 0x91448789390602))) (q (q (w 0x263c70b42818452 0x2b9434f43bd85a2 0xa0c52b4473878a 0x11f63a68cc088f3) (w 0x28b2243c4790039 0x266c50844ad8b86 0x18b465f83a90516 0x1844335801d0bd2)) (q (w 0x18bc2408a5e89d7 0x14d614186090c1e 0xea462f82810779 0x1c9c4bb89a30d22) (w 0x21fc4cd83e70e4a 0x217401182d305da 0xa0c30486110cd6 0x14d431c4281803a)))) (q (q (q (w 0x18241408c5d09d6 0x37fa140c01d0506 0x3b21dec19b12a2 0x35a414040ed83ea) (w 0xa0624388a3095a 0xb3431c84810c1d 0x100c44c448798ae 0x36244c744039136)) (q (w 0x182431783bd013e 0xef614182e915fa 0xef4243c283090d 0x375a140c281003a) (w 0x21fc4cd83e7144e 0x16d401182d305da 0x66c65f43bd803a 0x22841118d69077a))) (q (q (w 0xa0c52585d70cba 0x11ca1dec01d0502 0x175c14183bd0c2e 0xa0600e82811496) (w 0x185c00e84730771 0x126c17f843e8773 0x17a446e43bd9762 0x13ae31b863105a6)) (q (w 0x1944450899b077a 0x191c43f80231056 0x185c34f86a309de 0x185c32e8cc0877b) (w 0x14d61e58a4b0446 0x7441583c50779 0xee413f82810a6a 0x6446cd43b9803a))))) (q (q (q (q (w 0x11f41fa8cc1065a 0x19ec1e08b5d1aa6 0xee600e86170772 0x18c21dec35d11c9) (w 0x3ad223eca4b0ba6 0x19043d086df181a 0xc0417e88a11ad2 0xe7c1f9865d02b6)) (q (w 0x8c3008d930746 0x292c2da82811092 0x1fba29ac01d0772 0x8c44d8b271472) (w 0x123c6b484a30cd6 0x217429a847d145a 0x11f61dc8a4b0b86 0x9fc300875b1055))) (q (q (w 0x74525847d1806 0x211223ec01d077e 0x228c01183591ad2 0x292c3088a230a6b) (w 0x325229bc3a910fe 0x12dc25187c109e2 0x1c942b389f90c7e 0x13ac1f18a070a16)) (q (w 0xd646b48657109a 0xea429b84ad0cd6 0x228c52585b50046 0x13c0b544f190fe) (w 0x18fc05385a30a92 0x1dbc08681071d6a 0x375436a89f90d8a 0x37b4392872b0e5a)))) (q (q (q (w 0x11c16c88d11012 0x239c64a81450faa 0x8c44688291136 0xa04424801d0716) (w 0x21fc42e83590b6a 0x128c1dc8d6908fa 0x1804601404f891e 0xd646b4804f09d6)) (q (w 0x11f4278887f0046 0x12b400e885d0772 0x285c39440a79496 0x35a402788d10c72) (w 0xbfc53588a11336 0x212442e80230faa 0x11f443f83b90502 0x29e05382250446))) (q (q (w 0x268c5668ab90805 0x17a42ea86710f4e 0x142c5458c9482d7 0x236434786730ace) (w 0xf9c39387291346 0x5140b5863905a6 0x13c27586110bfe 0x8c450899b1ad2)) (q (w 0x21fc1dc88a31496 0x292c32e80a708fa 0x15b46c58898809f 0x2fc45c540a78ace) (w 0x1844512868e82d7 0x228c14088490c4e 0x8c2d1876b1346 0xee6251889b091e)))))) (q (q (q (q (q (w 0x20ac2fa823f0bcd 0x8fe07880f91272 0x21fc201c1f30fdd 0x22846b488d11436) (w 0x56c11f81a50cba 0x11fc13f855100c2 0x181c304844b08b2 0x1cbc4a988d90772)) (q (w 0x168c3b987690eda 0x8c0b588990ada 0x1f04247804f10ba 0x128c44d84a70faa) (w 0x3c144518627113e 0xa04424801d093e 0x179c1dc8e3280c3 0x66c45185f50ada))) (q (q (w 0x115423f88990796 0x128c44d804f003a 0xa044248627113e 0x29c451406180c2) (w 0x18430386170772 0x13c00e84a31136 0x33e06785e680c3 0x180c0bf89070911)) (q (w 0x24e41878c5f0742 0xa2c5af80cf0842 0x13c1c682f91056 0x7431c86310546) (w 0x29c2b68df0847f 0x159c2858a8b1136 0x268c46c868f0ce6 0x266c1f387270e52)))) (q (q (q (w 0x8c00e88a11ad2 0x1974151c87f1146 0x189c44f8927047e 0x18c431c861105a6) (w 0x8fe03082811092 0x191c6b483c90d3d 0xd021dcc02309d6 0xd1c0a2889b1c0a)) (q (w 0x1a3c15a87d50ada 0x268c151889911a2 0x1e9c0b5872f0e1a 0x14d433883a90f5e) (w 0x184430b88a31ad2 0x7443f899b0772 0xa04424885d0046 0x17cc2fa85e900c2))) (q (q (w 0x51611f85f11142 0x226c10181ef1d69 0x180c50780a702b6 0x1a3c30d8d931056) (w 0x1ebc3d386df1346 0x8c4518d690ce2 0x22842f482811092 0x18dc30883f70be2)) (q (w 0xa2c1f9834f00c2 0x185c00e823f0bea 0x354a053c0610c6e 0xc3c48042a38ca6) (w 0x36ea1e4cc671272 0x11f601181b703e6 0x2364338835d0805 0x283c1fa847d0db2))))) (q (q (q (q (w 0x100e6b4801d10ba 0x15443378e311135 0x1b644e488d915d6 0x100c0ad8eb50dae) (w 0x22641e488091bda 0x181c225845508b2 0xa2c2f488490046 0x17c44508d691146)) (q (w 0x17d4179882b0546 0x514053862d05fa 0xa040278061047e 0x18b459e4145803a) (w 0x8fc2f9804f014e 0x34441dc404f828a 0x514027887f1336 0x742fa85f11142))) (q (q (w 0x122a00ec23f00c2 0x746d6404f8122 0x1d3200ec2811092 0xf0c65d40618c2e) (w 0x19b464540a7878e 0x1c340888ca7147a 0x1d7c3ce89850ec6 0x17fc5974145897a)) (q (w 0x8fe2dc8a6b136a 0xa06286850f0e79 0xa2e39287a515c5 0xfdc1fa82631d0d) (w 0x127c161848a8547 0x21021dcc415087e 0x318c2d243c98c4e 0x78c43044038a26)))) (q (q (q (w 0x1f9c00e81c70806 0x3574529885f091e 0x3ec095811b0062 0x11f605089bd0382) (w 0x21a4256cbaf1a05 0x128c07084971876 0x215c2ab82e914fa 0x56c00282ad0506)) (q (w 0xb4c23e8d5d0236 0xbc4c7826f19ea 0x33d417688590142 0x2fb4705886889e3) (w 0x218442c87e7188a 0x6440f0818f03ba 0x71c23e885f03c6 0xb3c16984f10386))) (q (q (w 0x5cc05088f710ae 0x3c14434453588fa 0x1da44a98aeb14fa 0x21843f38c450b4a) (w 0x217c0f1818f03ba 0x19f4529844b091e 0x56c29a8033091a 0x13c40e181c708fa)) (q (w 0x1794168447d8142 0x1822278c0a11286 0x178433e85358c5e 0x26a44a182d109e2) (w 0x2ff2278c47d0142 0x100c3f3453788fa 0x33ac0e380fb10be 0x49c00e81e310c2)))))))) (q (q (q (q (q (q (q (w 0x14dc4de81c119fa 0xa1440e80a1091e 0x326a29bc47d09e2 0xdc443489270bb2) (w 0x7427d898b0ed2 0x207407d8127185e 0x7040e3885f081e 0x2074430816d137a)) (q (w 0x344c245847d050a 0x14de27880a10a6e 0x207429b81e311f1 0x28423e84f1050a) (w 0x13c6681886888fb 0x16ba11cc2e90471 0x102448b43918722 0x16bc23a81a68a6f))) (q (q (w 0x42d6453b854a 0x14fe5fe81be8a7b 0x26ea2a4ccfd037d 0xb7476b45578c2e) (w 0x167e1f283e305b6 0x124e24884931355 0x122424584370dd1 0x17861d48e388baf)) (q (w 0x130a2f2c4bd1665 0x12f479144c3875e 0x390c40545f1962a 0x21aa300cb1509f6) (w 0x182a310c87906b2 0x3a74441460b8baa 0x195e60880588ca3 0x19e6615828717b9)))) (q (q (q (w 0x28f235ac2e918b9 0x1bf627d86e19302 0x100a37fc8510ced 0x21c443987e9020a) (w 0x1cce30c8b568e57 0x1f023a5c3ab0431 0x1a239ac49f0e6a 0x7c4680406988aa)) (q (w 0x20c13389268ea7 0x1f5622a88c48ed7 0x7845868a0f0545 0x1fbe0b883cb0746) (w 0x1ffe1ab810113bd 0xa0c166825b11ed 0x20a6535860884b7 0xa72415c9a715b9))) (q (q (w 0x2a72424c3570396 0x11160a78153088a 0x2c60aa80b102a5 0x150a42ec2d31c81) (w 0x2ec50945438322 0x22660e78eb28177 0x226e08889870e9d 0x1fd2451c2e50f25)) (q (w 0x230e40888b1039a 0x2034464c1cb0ca1 0x2db2468cb8f0fe6 0x1bb246ac3e5129e) (w 0x1bb65b38a4d03f2 0x203246bcf1910fd 0x2f45db48dd988e 0x323c3ed48ef838e))))) (q (q (q (q (w 0x182247ac8871022 0x7f43fa49018506 0x24e61218ab4920f 0x24fe25e856d17a5) (w 0x253e0e38d4d17f5 0x70a4b6c2eb07f1 0x24de050893701b6 0x12641b685df047d)) (q (w 0x101c2058bcb08a2 0x355c49c83ea847f 0x2f4a2efc0a1025a 0x2f8c4b74939897a) (w 0x25ce25189690b5e 0x26065c6863d16d9 0x25644e489a3072a 0x15b448281650dae))) (q (q (w 0x266e049848a932b 0x269e24f84170cf9 0xd324d8c225199d 0xdde090823d06ee) (w 0x39aa4d9c08d14f9 0x4dc46449bb8242 0x28460b68d2c9193 0x3bca509c593154d)) (q (w 0x7747044a1783be 0x20ae1df882a9443 0x300a3ffc1cb0ffd 0x128c4294a238cc2) (w 0x11c6203847090a7 0x342104c2090ddd 0x77c73340d187fe 0x180627986008ddf)))) (q (q (q (w 0x137233cc0090cf1 0x170426b41f183e2 0xb561ef82d489af 0x137625280910911) (w 0x6d2033c66b00cd 0x233603f82d9119a 0x28961bf8379000d 0x2002513c51111c9)) (q (w 0xb4c71e4a3994c6 0x2a763238a9294c7 0x2aa659381f30545 0xfda55ac1fb0b59) (w 0x158257ec2e114e6 0x2c4e2a3856712ba 0x144c6f4856d0fe1 0x2cce27985a50b46))) (q (q (w 0x217a59ecd2b10e5 0x21a25abc7f10202 0x22d446087f91436 0x1fa41b3887896bb) (w 0x2dce0f9869296bf 0x6325bdc27b0055 0x3bf44444b8b80c6 0x2eae51c88129743)) (q (w 0x2ffa310c62110ad 0x238476a4bb186b2 0x300e12582ce97bb 0x228a606c28b0ff1) (w 0x3c6c16848a385d2 0x29a60ef8a689857 0x2c5a617cb2717f5 0x10e44da4b17875e)))))) (q (q (q (q (q (w 0x2f2c24586ff18bb 0x185c3b58c090586 0x318e52b89270106 0x1e02647c45d0e8d) (w 0x33b4264473f8e7e 0x3284412478188a2 0x5cc3a447178e2e 0x326e0188a52992b)) (q (w 0x2846498825137a 0x115c21a4c93992a 0x324e05081731926 0xc142a989570731) (w 0x9bc4358c95897a 0x4ac16888f710fe 0x24ac2258825005e 0x24dc6498881156e))) (q (q (w 0x177c42c81c102b6 0x2092495c0a10386 0x24dc495803102de 0x24ae05081c30382) (w 0x1e3e47b817f0f1d 0x204223fc47f1ad9 0x169a64ec8650222 0x2eda2d3c4e917ee)) (q (w 0x285265ec1c714f6 0x7940a84a1585d2 0xa5435641e5807a 0xf8c1298695186e) (w 0xa341044c3787ca 0x32fe1ca839300ae 0x333e3f083671025 0x15da65eccbd17f5)))) (q (q (q (w 0x12c4376457788ce 0x2b0455144b19a52 0x350a376c593181e 0x3c2a679ca4d094a) (w 0xbb4345436986d2 0x344625e87aa9a03 0x13f2694c2ed0991 0x4e625e8b150272)) (q (w 0x1a7a695c37907e1 0xcc40a84d2d8cb2 0x2dac0d94d3182ae 0x34e628a828a96d7) (w 0x2712192c2f90649 0x1b5c4ac8a3d168e 0x2af25a3c6d91292 0x22026a6cf1307aa))) (q (q (w 0x1f326abc7f106ae 0x133a6aec859039e 0x397442f4d6981be 0x362e1748e409b13) (w 0x363e40985150fc1 0x1b1a6cdc201128d 0xe407484130e72 0x4f409f84d9063a)) (q (w 0x2de436c80d30d9a 0x4fa01cc515036e 0xe436c80170d9a 0x1454080829d036e) (w 0xccc794401786ba 0x22cc0ed87dc8073 0x14e432e8b3681a7 0x2b7c3e1431d8a66))))) (q (q (q (q (w 0x1f143e88bb70396 0x136620587328827 0x14ce20687c11e79 0x14e64308aff1019) (w 0x1b365ca8f150819 0xe5a399c42f0191 0x2d9c553473996aa 0x32e408a8c1e954f)) (q (w 0x2be657c8e111bc2 0x2cde041876b05fd 0x189c5aac09f00b1 0x5b44124c1f910e) (w 0xdd43f34da5837e 0x357440043759e26 0x1f440768f1c9abb 0x73c07687c29b77))) (q (q (w 0x2e326ddcdbb0396 0x22026eac4bd028a 0x1e40ad8dd799d6 0x4443a781b3119e) (w 0x378e3248c8a9bbb 0xb3a6eecddd10d5 0x46c0de4d219a42 0x372457d4de98112)) (q (w 0x56c6754afb82e6 0x20940468b889b93 0xc6402c4b899e26 0x108401988870c4e) (w 0x3c4c412808d1712 0x71c77088d09713 0x5942a94ded9e26 0x112c6fbc4bd1be3)))) (q (q (q (w 0x38060948ac69bff 0x3c4c0ad8165100a 0x123c3328c629c17 0x1da41b885a51116) (w 0x220c2898d2512a6 0x71c0ee81e30fd6 0x263c302844b1dc2 0x11544408e0b0482)) (q (w 0x318e789882510d6 0xddc1a6836f1d0d 0xe643f583010242 0x3c4c36f86bd1726) (w 0x1d8c692437784de 0x382c631880506ee 0x1f4422584551102 0x263c04f82cf10d6))) (q (q (w 0x2e4e78988250482 0x318e3328a4b08fd 0x35ae2b3856d1ad5 0x3a1c59288830bb6) (w 0xb3c43582e91e26 0x2094120898f013e 0x27322edcb931e26 0x220c74385131ad6)) (q (w 0x7740f182e90fd6 0x263c7708ab7081e 0x209404f8241059e 0x176a4e6cf131102) (w 0x273440283770ec6 0x263c43587d11102 0x209404f8241059e 0x294a1bbcb931e26))))))) (q (q (q (w 0xb3c1bb8d1318c6 0x3c4c412809f0482 0x56c7058dd686ef 0x209404f83771e26) (w 0x3a0a1bbcf1310d6 0xddc2edc6651e26 0x273604f8f1686ef 0x2e241bb88250bb6)) (q (w 0x325a1bbcf1310fe 0x5422edc45502fa 0x142ed487f89c2 0x2c9670c80588bb7) (w 0x16ec4538d7f1139 0x144427b489d8b82 0x2e4e07687f49713 0x22f44ee8b7996f2))) (q (q (w 0x36b431388110fb6 0x128c2458079013a 0x16433285db0cc2 0x149445f4c63939a) (w 0x144458785670ada 0x224c41a88bd1162 0x198431385259152 0x273402c86650bb6)) (w 0xc00283771212 0x1643328dad18c6 0x909939a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14564114486),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,20106642457449452346293632246904659982),(14,14362787926),(15,896312544523829383),(16,130868802688602808906743815),(17,14362001441),(21,8486322025807343861928),(28,139102986379445),(32,65289410570967669760229511),(35,117658415734870),(39,114362498146449),(44,1425454),(46,120960977551507),(48,16980058293),(51,1035928528602734689),(52,15168397451),(54,139102986346675),(64,122406174417886809864421391),(65,16980246704),(83,851283145722814632),(88,65288783350142316842197135),(91,68312389418985120643481761),(93,8117508748120295637137),(100,16617236399593237087901235419493253126),(102,14362820694),(103,70126220951338424229871793),(104,2028471242300489109506482273075206),(105,9150593946049359388705),(110,103366643605651),(112,1008889889078911009),(113,14832787611),(114,116010692018355),(115,8486150848332190588975),(118,1843353),(119,869294244556333200),(129,9298167937122211668057),(142,74961887300266249642098785),(153,6752269527285920596103),(156,12617982821816877916185),(162,104878779373510317423648799),(163,19647110820264355939172366),(179,122407096840672632358789126),(181,14698479803),(205,963874236656844886),(209,477901681577580705850651254930),(242,65287861012938631364616327),(243,869282149592932502),(245,869298093987979409),(248,9335047880937053470860),(255,139103321661585),(258,80273610948643),(260,30225064158939170161885194),(262,24830951459),(263,91819019944070),(264,94018043199622),(265,98416089710726),(266,124804368777350),(268,14905419600110310195234),(269,92918531571846),(270,95117554827398),(271,99515601338502),(275,23757373539),(280,69518842685763405895426071),(282,7969817698090876084360),(284,96218609991815),(287,205),(291,819750800968704134),(292,7416487435122425118868),(293,1035927981128999046),(301,102816082632846),(312,123709823377553),(313,15101296785),(314,1342097980676988938),(315,1342104577746755594),(318,106115422871725),(320,123314123386405015691821122),(324,6862972516324592582815),(325,124527033810825405953998873),(327,29622040257307438311915551),(329,1121502422705283248),(331,1414190210337841178),(334,16926990841650492131713038),(337,869298094256513184),(338,66498447071047290813808778),(344,86742825904327641916506138),(345,3288653839),(354,1414215499172503594),(357,8782716688776668839248514517295126),(362,284361177655804617240852458975203837999482091549876258),(367,139103321710745),(376,1139516820207952017),(388,26599578080260235488075790),(389,188030850195478),(390,123705729663118),(392,309521583406471141105561198624),(393,100067639189650),(394,56221839838157080735432850),(396,96218408689806),(397,127005338452103),(398,136904298930390),(401,14020088496554242416693),(402,127007553233065),(411,103375185313602399407587400),(416,963870386419859479),(421,8117288053045246189708),(425,123617129618052973334986786),(436,9187514500331408589000),(438,14228734150),(440,12987070831177367224352),(441,9039881982802352586920),(442,1121502422704242712),(443,963870935370252352),(450,792721505079378056),(454,15570837649),(456,1013429227130060960),(462,70125667467947568205463687),(476,1139528916715036843),(478,299616551934913580619228512281),(484,100067235913782),(489,139102919508155),(501,126458199924875),(502,7121235942205115662496),(503,7121276475701340618900),(513,29319808824933322819051542),(514,14794739153262386675778),(521,65591752850453705762545680),(529,69521130730605173451858054),(538,120410080493710),(542,15839125649),(543,16980189360),(546,66800678634040638034854036),(547,614088687900872197106937569428),(548,7822140142917352784008),(550,96218878451854),(551,120409946636442),(553,123709756719309),(559,10551929459065653248025),(564,117570471175457090184601610),(568,136354878693581),(569,1139540460647653546),(572,139103389049007),(573,139102181105837),(574,100067303481398),(575,124258841321649),(579,8486520190238731927727),(585,117269494288329120636485649),(586,19647258443769187041280026),(587,98967791927438),(589,14228791441),(597,123709286916241),(598,16980181173),(600,136904298463377),(608,1139540463600500881),(609,309512818472836928721450778650),(612,1425511),(617,114909233979537),(618,240186966941167111731060932625),(619,856689871660317657048476237834),(620,16711860429),(622,123708615418001),(626,16443465941),(629,71334297747797115429912608),(632,990891985727356982),(639,37783396371375504717447200),(640,14698602650),(643,896316391606640786),(656,136904298954912),(658,614087780985299690079340126240),(663,136903761952921),(665,136903426408624),(666,124258841141418),(667,127556839334064),(668,4543710409148386094868209466605594),(669,68010194641375935987843210),(670,1013430874652540982),(671,6715335506191897903158),(673,8154397714523997978760),(676,5903674260600472551478),(683,139101778436271),(684,1540281106246066198),(686,12987070831177367224400),(687,986390584653627527),(689,139104865706171),(699,269901155251897012058617086018),(702,11806461178467179749408),(704,1139534963223773358),(705,8080633258976679764108),(706,139103053766856),(716,1135030266232520905),(719,7870367244415686452791706793541649),(723,127558181658824),(724,15168037003),(731,136355079839911),(732,1859799),(747,121510599196814),(749,120410886070407),(750,128106460790951),(751,100617059295383),(752,57123921881760154756759566),(753,15235342503),(754,10588976083897812246553),(759,1621353597059530792),(760,3394610785512998912070),(768,103371201177208931308200006),(773,8707912668511236317354),(774,1679530),(778,200118431744044),(782,139104865755341),(783,123709823778905),(784,9150449853955188408377),(788,26106183726),(794,788217355763269766),(806,95118494408846),(808,8265006119717513207839),(811,102816283836462),(813,120410080870554),(827,16980582616),(828,842273196547981451),(829,16980582593),(830,114362498277535),(831,9334921798841533825192),(832,9298276025712023183453),(833,1139547606466412574),(837,15571099824),(841,106114617548960),(843,9335156010214433161424),(844,1414215499172503607),(845,842273747645841542),(846,2398324453952576544793),(851,14351864145614343323654),(852,8486466155289070788742),(853,96768768655495),(854,14315123789751604543522),(855,14942159955973048975366),(856,15089733908562725388294),(857,15089887040847405711394),(858,127005338452137),(859,12281905238),(860,3481903),(861,3514655),(862,3547451),(863,37782916774058281973399612),(864,247603725700719154157431570448),(865,3318025),(866,3481873),(870,14698619084),(871,3514649),(872,3547417),(873,188022327369750),(874,3383583),(878,9150593972441799458873),(879,3547423),(880,1544767111539646486),(881,96218677321867),(882,1414224301640867890),(883,26575945774),(884,121510599155912),(885,720663361889706131),(886,9335156006914488533137),(887,123709554942097),(889,3350827),(890,3383599),(891,13872964941314792521784),(892,15101231313),(893,117570471193471488694116358),(894,26599578080275080573018134),(895,16980582604),(896,12987052816778589241376),(897,29319845736440270149992480),(898,37781330205429911982964758),(900,106115489964192),(902,3547447),(903,2434136759790973803798492227059736),(905,3350841),(906,3383611),(907,7084270387665820500032),(909,16616688732437931716369072554770653190),(911,1711498158918041660),(912,111062486999175),(913,80273610948675),(917,4543799549295761414899856572866592),(919,3547457),(920,3187043),(921,136128400686889749762659555718424179056646),(922,16980336849),(923,16980394186),(924,37783211921946417352228890),(925,14942313105852063088706),(926,15052993570294320398402),(927,2957667),(928,1017933922107998342),(929,3318087),(931,3689727158897085054986),(932,14698561690),(933,1000285777286429109445917474850),(934,139104060121269),(935,10551929453568162258958),(937,7969898747490334834833),(938,3514711),(940,16980344949),(941,129757875806377),(942,1292583126337929242),(944,3514715),(946,19647258394216945615552526),(947,711649014735487006),(949,16980246697),(951,3514721),(952,3252579),(954,1035908187906162790),(955,1116972981198831736),(956,139104059367485),(959,139100637487273),(960,124258572787815),(963,4021732510230617849890),(964,15237947404190225203287),(966,127007150432391),(967,60150959396328725181218954),(968,1418702609883955260),(969,98968060395688),(970,9150593984536695742522),(971,2454431560583041301546289728946210),(972,227056936566834),(973,3416435),(974,3449203),(977,27808651527870649867649038),(980,13959946379),(981,4464634531228745654297),(984,1950089428668399638),(985,13758505102),(987,37783396411922746716946464),(988,120410886070411),(992,1736913),(996,123617277192009961460531234),(997,27808651550416138681237526),(1002,14698487950),(1009,684627416971264024),(1015,139101174456479),(1022,990879889623253131),(1023,2398324453952106733582),(1035,14430060745),(1036,8357145076113027251948350610014240),(1038,819735405792378934),(1040,837749804301860922),(1042,864771402066083904),(1043,106114684657824),(1044,16712040618),(1045,869297543963680892),(1047,981864992377716826),(1049,1008886590141939808),(1051,6490985149463174725240367836741664),(1053,3763581666092763922438),(1055,1860055373701595186),(1057,9298140900131283918875),(1058,37783211994006760236449824),(1060,2398324455051618361358),(1061,136904298930385),(1062,37783396371375504784556064),(1063,126458200195277),(1064,16980320460),(1065,136354543141079),(1066,3394610784962370650134),(1070,139103724445745),(1079,8707899145067970306223),(1087,64383085141138172070232200),(1100,10551830369978246414353),(1101,26297162157928485549760526),(1102,203424282624101),(1105,98968060436655),(1121,8486511167094544711713),(1122,13557637262),(1123,309512515282083774287235506190),(1124,1008911871862104089),(1125,9150621011629736509529),(1126,19647258389713345988214801),(1127,10551947470165694996502),(1128,1008911880251703329),(1129,13758750865),(1130,309520072249192106574746091552),(1131,103371201321342811081539606),(1132,3449209),(1133,3088705),(1134,9298167939323516395550),(1135,8264979067335235330075),(1136,119311441690777),(1137,29319845736440270485192726),(1138,36574286124867380446691360),(1139,36574286124865180886564896),(1140,8486484160886587252763),(1141,2892063),(1142,36574286124849236289986582),(1143,554655172533157426116802183201),(1144,36574286084320138245832736),(1145,14765744338),(1146,569510452340436130371662635030),(1147,102816082608270),(1148,87971601735822),(1149,11179118752074287013902),(1150,64383048328715367900954771),(1151,86441553801713007995387935),(1152,129757540212911),(1153,87971601784967),(1154,10551947470165694996494),(1155,8486371557154893905944),(1156,64684837102309596065824903),(1157,6369444191570174142607773384761394),(1158,968361891486376071),(1159,11437526296992653131814),(1160,129757875871889),(1161,11806479192865622130736),(1162,569517102945257196904988704902),(1163,127557577531568),(1164,10551974489564368805902),(1165,1117015867454570701),(1166,2629947),(1167,127007083323537),(1168,102816149520430),(1169,88520954478656),(1170,8154325639884241059904),(1171,16980443344),(1172,103912170848314),(1173,864787346461286464),(1174,1013424278857842841),(1175,1589839395187032124),(1176,15101264032),(1177,87971601793169),(1178,968361891486441614),(1179,96218006151315),(1180,27808651550403491478626326),(1181,123709823385745),(1182,1670904189352116284),(1183,309514329630169990502728065046),(1184,2892097),(1185,8486322025257252274310),(1186,106115221495968),(1187,123708548317337),(1188,3449143),(1189,160949132097927575430135726094),(1190,1292586425543950368),(1191,8265010639266368389153),(1192,103366643802251),(1193,3383643),(1194,869291496448458905),(1195,2842939),(1196,3416379),(1197,2580767),(1198,85221144477754),(1199,1134987379708313724),(1200,837756952268292154),(1201,10588822942266880737311),(1202,123709890978001),(1203,8302030243596516425758),(1204,139103322177696),(1205,127008023118026),(1206,869295894897623185),(1207,139103322218696),(1208,1139531664957218976),(1209,16980385952),(1210,720663361620754478),(1211,3383607),(1212,824256599484973113),(1213,1670871199909281824),(1214,2629943),(1215,1445686270402805782),(1216,63145347823020697107979014712485896223),(1217,1292563883072208918),(1218,3449175),(1219,1292580927314640918),(1220,26599578080272879938953242),(1221,3383639),(1222,3088727),(1223,96218677297287),(1224,1292563332980850710),(1225,7896026205551691227270),(1226,309514329630048393312789061646),(1227,1414224295265525810),(1228,1139516820342284448),(1229,114362498277521),(1230,1396148323769171990),(1231,9150593984536427307062),(1232,3579060207452397232153),(1233,3416445),(1234,87971601793163),(1235,127007083323551),(1236,96768768688287),(1237,14315123807345938333762),(1238,8486322025257252348046),(1239,1621353595046060072),(1240,1139513522277163178),(1241,13490069639),(1242,1117022465396703432),(1243,1414234198319259698),(1244,7969961829224621981831),(1245,824242854582894622),(1246,96217939001494),(1247,106115490054319),(1248,792336940066679315466660741152),(1249,15503532177),(1250,1414163272303042586),(1251,986406526632845459),(1252,3416411),(1253,106114214731921),(1254,102816619552903),(1255,118211460276366),(1256,1558296054712688666),(1257,139101174341792),(1258,74961665921321318558793817),(1259,8301989710652933456032),(1260,1139516820744831129),(1261,1013430876934234265),(1262,1035947767908458579),(1263,19647110820264355939139598),(1264,114362162716832),(1265,1117022465396441256),(1266,134702658117778),(1267,14698463247),(1268,14697603155),(1269,1121519465470885984),(1270,106115489988767),(1271,37783396384898949862441016),(1272,127007552839815),(1273,869291496448450713),(1274,11806208971939372072977),(1275,35062206468091818094813210),(1276,3383667),(1277,3039553),(1278,118208171557017),(1279,1116998273120780461),(1280,1711436585998450748),(1281,96768164479022),(1282,1013430876934512799),(1283,37783211921949166198521888),(1284,8080642262877332463759),(1285,3039543),(1286,65289669010057027776749704),(1287,102816753819802),(1288,100615985455249),(1289,139103322112159),(1290,136903157735593),(1291,990879339129217163),(1292,1693419986251063352),(1293,13872496542762679066649),(1294,127556973363343),(1295,1135043456143368222),(1296,10671562899),(1297,1121499673859096746),(1298,869296444452053127),(1299,36574286124867380379582496),(1300,455615435328185125307208048783),(1301,455612715245090992391564951686),(1302,8053899350),(1303,16710942806),(1304,828762947891413043),(1305,120409476554894),(1306,114359343890567),(1307,1666400589724663858),(1308,7084369466306188484638),(1309,1035945575596540038),(1310,1396148323836420118),(1311,1017924578943811722),(1312,1116976274834137143),(1313,19647258443765338347929626),(1314,37783211944481459865616416),(1315,121510196502728),(1316,1414162722278686746),(1317,1884387),(1318,15101173905),(1319,87971601760391),(1320,15167873163),(1321,14698463374),(1322,12550758446),(1323,16980394154),(1324,203426093613106),(1325,96216797241383),(1326,1121502422705234089),(1327,102816149790862),(1328,16980541660),(1329,96218407903247),(1330,16710811702),(1331,1666385743700254775),(1332,100615985438855),(1333,2040035),(1334,1859767),(1335,7933045819780329840787),(1336,139104060407989),(1337,103915594293390),(1338,96218677321870),(1339,126457394716847),(1340,71334297747781722267123744),(1341,869290946692645017),(1342,13490045063),(1343,129757875929289),(1344,819754099772031030),(1345,1117027413601517748),(1346,15101288608),(1347,1693488158186602552),(1348,213860112490506),(1349,15101296856),(1350,87420973473838),(1351,792727003308638254),(1352,1040455769877454919),(1353,1139544860908855483),(1354,7416487435123968778406),(1355,1116998272919207993),(1356,91819892490375),(1357,123709890977992),(1358,1139531664957333621),(1359,114362766712991),(1360,1121531013229125840),(1361,134704738697416),(1362,123709622509772),(1363,123709018407071),(1364,106115489947801),(1365,136904298930380),(1366,8486322025255373201542),(1367,13872496542762007986201),(1368,13872514559909296537625),(1369,810742502202261534),(1370,123709823844545),(1371,111063963394207),(1372,15101149382),(1373,106115020226720),(1374,74960522106096258303393944),(1375,1187979),(1376,123709823721632),(1377,9298140877039728304144),(1378,139104060383445),(1379,87421510402183),(1380,87971601760395),(1381,1013412731167121555),(1382,14698545350),(1383,6715263390866586460175),(1384,6715398548333900587023),(1385,10551929440923711389721),(1386,1292566082363932698),(1387,16926990841650492131688462),(1388,986391685037965471),(1389,136904701509808),(1390,106115490054297),(1391,123709622419609),(1392,13959503921),(1393,931027631282565655659077173273),(1394,134702725243050),(1395,29319698112917294823981078),(1396,29319698112917294823981070),(1397,12765709902292852490266),(1398,16980123821),(1399,27506309415020548453507086),(1400,29319845736440270149648410),(1401,190773052850258),(1402,1103488024195801248),(1403,16980394189),(1404,788217906391621777),(1405,120407261962375),(1406,869290946961080462),(1407,26296202859679909463449626),(1408,16926990841650492131721238),(1409,1035947225669828810),(1410,1544752266454679566),(1411,26599578134303431016497166),(1412,720663361621221518),(1413,126458199761035),(1414,139101174431903),(1415,2069045967748743301938436611784736),(1416,118208171556999),(1417,986399378061893690),(1418,1540281106246066246),(1419,37782916774043986778521632),(1420,1589839395724034140),(1421,87421510336545),(1422,11745443985),(1423,13556654151),(1424,13960298631),(1425,309514329630169990504271577119),(1426,100617126207534),(1427,12953493657),(1428,123709823778849),(1429,1035908187906162735),(1430,127008291012743),(1431,1035945575999684808),(1432,10551929453568162258970),(1433,871585958027008451779867836448),(1434,542278793642921171429886263318),(1435,9334989355584320798864),(1436,123709823385753),(1437,12765561280205473407007),(1438,8265006138415116664865),(1439,614076596982460081380659560600),(1440,11437373169657520209951),(1441,544755279439118142566552436874),(1442,1697892797673570336),(1443,86747548793228068873519126),(1444,123709354016928),(1445,106115422896282),(1446,15839133801),(1447,8117414153834812571793),(1448,1121520016233693344),(1449,1585381974309797920),(1450,9597673518),(1451,8043600154838469697559),(1452,96218408804491),(1453,824246703410585742),(1454,931007081019835655304376189044),(1455,9150422813657874776121),(1456,11806461178465904492561),(1457,27808651554922487624187926),(1458,36573400654127492019470361),(1459,15101305032),(1460,12953428113),(1461,27808651527870649867649046),(1462,14020088509750865256508),(1463,1139534963022348460),(1464,37783396411922744837865497),(1465,106114617548953),(1466,12618009843415447429145),(1467,792729753094414482),(1468,4665511318431332189623391323561998),(1469,8486322025807343886504),(1470,15101239456),(1471,120410079993883),(1472,12618117929806504124441),(1473,4021768552223655608364),(1474,7707625169459994638185018889404482),(1475,1666395640714379335),(1476,12618117935304398225478),(1477,8043618172539877081231),(1478,12765561280206010277919),(1479,864778000075071521),(1480,931024605758134528723592339478),(1481,126458937524248),(1482,14698619093),(1483,1013428124329910414),(1484,87971601760401),(1485,4021727996733640753158),(1486,1855549574715605080),(1487,10552235715936553009183),(1488,9150593972440189042721),(1489,127007553306825),(1490,13872496542763148582935),(1491,3039579),(1492,869296444452053046),(1493,9150449851754554531870),(1494,15100747921),(1495,16980353224),(1496,96718677800160054364004384),(1497,1139547061006074073),(1498,3039575),(1499,1008911880251637793),(1500,9150648036529458970823),(1501,1040428282691068039),(1502,990894734506721427),(1503,106115489857681),(1504,139101174235281),(1505,127008626122806),(1506,1666526483470663730),(1507,15839338695),(1508,127557309046929),(1509,1851597),(1510,139104865714388),(1511,15168397517),(1512,12953518225),(1513,27808651527885493341773846),(1514,299610809352780439751368302624),(1515,1666400589724794962),(1516,5829855710171921367057),(1517,103916064104594),(1518,7933018773990289858696),(1519,842273197286178962),(1520,29319845686869884500394006),(1521,16980320457),(1522,11806208971389213605905),(1523,57128644878783260614418486),(1524,990912328907784394),(1525,123709823836320),(1526,309514329630174497402702397472),(1527,139103322054816),(1528,14832853192),(1529,129755929501835),(1530,1121502421899804825),(1531,14832836817),(1532,15385147571205372076092),(1533,1008893188151312417),(1534,819742553758810166),(1535,11806479192865622130720),(1536,11806479192865622065184),(1537,69519950035413760782483590),(1538,16980345005),(1539,65288746528717261354746001),(1540,7084346957107501006992),(1541,29319845736440270485192730),(1542,8356976741354039034996821630394400),(1543,139103322177681),(1544,102816284008602),(1545,16979959901),(1546,960671696029296940649682370594),(1547,68010047067423896402837640),(1548,986403230916870298),(1549,6494033124651959435400),(1550,139104865452205),(1551,1035933477009154112),(1552,10671571089),(1553,8117553800061971488970),(1554,1417361),(1555,136904298963104),(1556,1121523865061097589),(1557,806240551976616082),(1558,569517707961641409315949715604),(1559,8265010639266368323617),(1560,1116992771535577142),(1561,123615100291544634567647238),(1562,11806479223652350337056),(1563,64475265903537215234865257122017591328),(1564,117269494144196338226946082),(1565,37781330205425513064038426),(1566,122407096840658888262115334),(1567,123709555343560),(1568,11806208973589042167833),(1569,102816485294234),(1570,819708464468508697),(1571,9298140884736309698590),(1572,936857586358763574),(1573,4543737650481146651058823999266847),(1574,869298644146520118),(1575,8265123235304366096417),(1576,103366643802266),(1577,1049453075944235176),(1578,109413622153383),(1579,8597218666330316988586),(1580,819735406262214710),(1581,869295894964723857),(1582,9150648038180538417351),(1583,103366643761299),(1584,936836693155209352),(1586,118211459817607),(1587,127007552954503),(1588,138553901154351),(1589,13557637318),(1590,846779545021571226),(1591,8043645190835213647905),(1592,8264825944946160115767),(1593,19647073926779507122053142),(1594,67707778714526292569571424),(1595,98416425255046),(1596,842273197621723275),(1597,788210208669253766),(1598,1396148323836420134),(1599,136902151053472),(1600,118208238706835),(1601,968361341193633816),(1602,15168397482),(1603,123709554950289),(1604,66499000662499789755531306),(1605,13651113082135461191735),(1606,7084198295981418356761),(1607,3689727161645864124426),(1608,842269348726972551),(1609,986393883255758912),(1610,27506272463000450896314394),(1611,986405979695562898),(1612,128107064926350),(1613,120406657843335),(1614,8486322015906839584791),(1615,1035947225669755014),(1616,87971601694859),(1617,16712040649),(1618,15168282794),(1619,12617969311018801094687),(1620,80274080784414),(1621,123707608785046),(1622,15168135341),(1623,554660008826812758685718421535),(1624,26296202859679909463449614),(1625,123709555343515),(1626,14697062415),(1627,837768498281513018),(1628,788217906391621767),(1629,810744701695393960),(1630,8264929567876005888033),(1631,6368924221690545833409223779008552),(1632,1139547061005811892),(1633,864790096045736000),(1634,58034896418080613427060769),(1635,986399381686542483),(1636,102816753819818),(1637,101716571013289),(1638,87421443252359),(1639,9150296712868308394014),(1640,1139547060603052205),(1641,842269349196808334),(1642,8043492068451037167649),(1643,9150566928848098377817),(1644,136904298799280),(1645,16980443312),(1646,69520060742900351029821599),(1647,1013422628717985940),(1648,9187415396397708722206),(1649,869294794915364880),(1650,1134986279055695888),(1651,869297544567840928),(1652,56826413423925238221193367),(1653,14698102926),(1654,124258371461295),(1655,106115422871712),(1656,1121502421899878560),(1657,123709487841425),(1658,96768768532615),(1659,810745251451093022),(1660,126455515430942),(1661,15168037037),(1662,716156463526002742),(1663,810745250310135838),(1664,127558449897647),(1665,16980345013),(1666,708154901664426648692720926751),(1667,1139547610761617589),(1668,708167595791243854139286085654),(1669,123709823844564),(1670,16980541628),(1671,846779546498138285),(1672,4464634533428104454169),(1673,14698545294),(1674,1139544861982654637),(1675,9150422813659485626426),(1676,9150404799260976144438),(1677,7305734908138730094727),(1678,752189109372567687),(1679,1117015863091470423),(1680,9150648010689123573902),(1681,5829855740962542395422),(1682,1558295504688332826),(1683,1117015867252736089),(1684,12953460839),(1685,7121289988699447361689),(1686,9335169523761221697716),(1687,869298643206914078),(1688,7969808679346279465096),(1689,869293696008568862),(1690,3615971714397513334806),(1691,128104850071694),(1692,124527033810824856198184985),(1693,869294795721678902),(1694,7121262966551994310710),(1695,123709756276890),(1696,1013430877001801888),(1697,1013428127618662560),(1698,7969822201690503454856),(1699,9187397382547881271432),(1700,100616052662419),(1701,515043205641529215043431448602),(1702,9335169500119573987480),(1703,96218006151307),(1704,824246703410593945),(1705,1139544861982597307),(1706,13490184327),(1707,8043645190834743615543),(1708,106115490054190),(1709,96217066496030),(1710,7084369466307731963937),(1711,810744151738220686),(1712,6789226075725204021383),(1713,1116991675178483832),(1714,126458199654539),(1715,103371422700298189270614038),(1716,119861130453143),(1718,124258841346225),(1719,103366643810479),(1720,96768768712870),(1721,106115221545021),(1722,12987052816778924843040),(1723,7121294495597609738408),(1724,129757540122767),(1725,12550774929),(1726,139102986444987),(1728,6973707025061889966239),(1729,124806650757288),(1730,98967590600871),(1731,9150548930945954291766),(1732,8043618185727237677083),(1733,139103724495017),(1734,37782510941183411803652118),(1735,9150296712869919252510),(1736,12618117932005862875158),(1737,846779546699481258),(1738,1040437628540108969),(1739,1035948325181456584),(1740,1040437629345456297),(1741,123708548587673),(1742,810742502202212376),(1743,98967590625448),(1744,11806758476516061282336),(1745,3039519),(1746,58034343015760600828526656),(1747,96768767647783),(1748,16711491729),(1749,963853886832238615),(1750,126458199195695),(1751,126454038126616),(1752,126458467663919),(1753,136354877866031),(1754,1008905284121591904),(1755,66498447197157976790171792),(1756,7896044219949998620695),(1757,1013415478938574879),(1758,136904298856641),(1759,810742502202146832),(1760,1035926881885814886),(1761,6936669410179979288715),(1762,15570698385),(1763,11437373169657520111647),(1764,14698004507),(1765,11806208974138932191257),(1766,12550660241),(1767,968367938397724810),(1768,1558366973212680218),(1769,1878033483897847834),(1770,36573400654127493898756127),(1772,1139531664621772981),(1773,114910240563337),(1774,708159737773159663218282725407),(1775,8486213926217247629345),(1776,96218677239953),(1777,111830250545357214578073655),(1778,1013424278857834649),(1779,10551749296938616569873),(1780,5903674260600472608903),(1781,1414228693312036906),(1782,1008906932046585889),(1783,122408351372412926619615298),(1784,12765556771658043711519),(1785,103372308143962049745707030),(1786,11806208971939372072975),(1787,12765556774406822780959),(1788,62870636662092568835793031),(1789,123315045737123898500644930),(1790,1121502421832769696),(1791,12766061179764983947295),(1792,100615985512583),(1793,12766061180315008196639),(1794,123707676123295),(1795,1013428676904624273),(1796,87971601784979),(1798,792356585258722879859044245536),(1800,788217906391629969),(1801,96768768688267),(1802,14765744275),(1804,100617126535303),(1805,10671497355),(1806,11584821018158558404634),(1807,14698545287),(1808,12953542815),(1809,777520038599202472565867233302),(1810,71331087865690260811218976),(1811,15101288583),(1812,96217938968603),(1813,126458870366255),(1815,37782289463144991374442527),(1818,1418650926796947470),(1821,136902151151775),(1823,123709554942105),(1824,139103724503209),(1826,215421213946507966182341214239),(1827,16980082864),(1828,1468229559589068806),(1829,124258371461259),(1830,1013430876128936089),(1831,240186664156269352916145717279),(1832,2454424131129712075313416147058720),(1834,9335043388333549109393),(1835,20771215915288153484462613428554760226),(1836,134702188298408),(1837,981886983952621703),(1839,6789217058628868161672),(1840,9335043392731595620505),(1841,13490266257),(1842,1008909131271159904),(1844,6899906538516784431238),(1846,113643491624268673533354039),(1847,851283145185804318),(1850,74960116241692341310070841),(1851,7969952807728964640904),(1852,13651032017342168522807),(1853,13651612981694099316791),(1854,37783396389387154447810586),(1855,15839133841),(1858,126456722620463),(1859,98967926169768),(1860,27506309415035391927640086),(1861,106115422929049),(1862,1139535513248047272),(1863,869298093987930257),(1864,477896845173195353846318374943),(1865,106115422879904),(1867,106115221553305),(1868,12953395353),(1869,126454440779806),(1871,711652310518341665),(1872,981883686357368922),(1873,139103724642473),(1874,225331686727915887475699163153),(1875,9150566947541339070491),(1876,9150422813660022513722),(1877,1139540460714598555),(1880,9298275989428407902297),(1883,136902151053457),(1884,981890834323800154),(1885,711652313672720417),(1886,1008911879848984609),(1887,8486186877131357364311),(1888,76170370100764090078830625),(1889,1017933924792647818),(1890,1017924576259162246),(1891,87421510402187),(1892,12953550993),(1893,10738720907),(1894,7896044216647773003834),(1895,6862873421734660751393),(1896,12953428128),(1897,11585046203638290464813),(1900,37783211921949166131413024),(1901,8264857497636711743584),(1902,1013424279059169433),(1903,74961702814824861019668632),(1904,100616052662407),(1905,96723215973969593341706272),(1906,842269899086848134),(1907,124259512213643),(1908,6936669410179979288716),(1909,1013428127618302105),(1910,8486367051903113371681),(1911,96720965439677298989531168),(1912,58034269170230913495998497),(1914,16118735366069781337302544433209884686),(1915,1558357077608030234),(1916,1950076232918024206),(1919,100617059385513),(1920,1139547060334706862),(1921,8264961087019841667105),(1922,16980181180),(1923,12953460782),(1924,4665484102188652763256395961466894),(1926,136354878316717),(1927,9187347845152077373612),(1928,963857191877664907),(1929,1581239),(1935,74961887183172657987985472),(1936,37783396384898398025883670),(1938,7932964730244871307328),(1939,26297162157915291007500302),(1941,1139505274328907806),(1942,11879653422),(1943,574473699432974587808892387495),(1944,11621840609843316252698),(1945,9187577554574280925337),(1946,93469629595694),(1947,7084369463005371957271),(1948,139103322177695),(1949,1139540462862082203),(1950,136903157948592),(1951,27506087995559712257204238),(1952,126456319918127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518805 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f4130826b0069 0x242404e81291aaa 0x3802130c6650cc2 0x1fc5bc426b82e2) (w 0x1f6c45e89dd0a4a 0x23ba484c6271022 0x36b2477c1c716fa 0x9ac47789099212)) (q (w 0x9c2fe840d04ce 0x1dc1308419005a 0x27345e58cad00b2 0x176c0018f130cc2) (w 0x2eda016c6651496 0x98678981c71dc2 0x99e613884b0b59 0x14963138525113d))) (q (q (w 0x128c13086650bb6 0x2f64209484b8cc2 0x98449880ed1b76 0x19841358909038e) (w 0x212c590863108da 0x141bb8f1300b2 0xb433285db0006 0x9ae253802d939a)) (q (w 0x104e3fb81cb1025 0x2e04207804f1d35 0xa2a236c4bd162a 0x36c46d6846d1316) (w 0x176c0168ded1a4e 0xc00283771b5e 0x29f40fc8ede8517 0x36ca236c02d011a)))) (q (q (q (w 0x164135846d0516 0x22c4776852484d7 0xb46668f130c4e 0x3b413580590bb6) (w 0x3242135c66504d6 0x1984016826b0482 0x20544218ad2805b 0xa451a426b8ff2)) (q (w 0x204471788a88517 0x397a292cc6908db 0x13a405d436f86de 0x2fc24d80f502a2) (w 0x13a660d8071053e 0xd407a84190a81 0x1c11e8133180e 0xf4333836f09d2))) (q (q (w 0x19840e38261011a 0x11dc0d540358242 0x21fa099c0750556 0xd46f641ab89ce) (w 0x8f622c8bf2806b 0x98606f80db0e91 0xaae20780791135 0x9412f80670495)) (q (w 0x262c39788188497 0x13d441f436f8eae 0x1dda20cc7050e4a 0x6f223bc12b024e) (w 0x1dda273c16f010a 0x79a274c16f02da 0x75c0074541823e 0x176e093812b1906))))) (q (q (q (q (w 0x328240cc1df09cd 0x3afc458483f83c2 0x21fe0f18d489097 0x70a477c1e91aa1) (w 0x3202484c12b03c2 0xbb452f49cd83c2 0x6cc03e86fa946b 0x340c340407d836e)) (q (w 0x7e46794a5f8ace 0x2de62ff85e69643 0x3b2238dcc410e35 0x2744844b7d877e) (w 0x251c54d8b3897b3 0x301e0348ec297e7 0x7641b3851d09a9 0xe461c8893089ab))) (q (q (w 0x1a8a60dc1a102b1 0x185c0418b37053e 0x2cdc23d8c1c9883 0x2cde1ae834688f7) (w 0x9d430a86f30f15 0x18561418ae484eb 0x16c2379c18f1d55 0xd64727478b8bae)) (q (w 0x32460f98a7a98c7 0x90e120824300cd 0x177616785dd0915 0x115420f809f0919) (w 0x2adc2f1860e9943 0x17762ee86388bc7 0x25a2679c41718d5 0x19746a8c61d10a2)))) (q (q (q (w 0x16c23082749ad7 0x254c58b85510522 0x3b7213acc010e4a 0xb0c64c4d7f8402) (w 0x32660418a57124e 0x26d26d6c62d18ad 0x292c30b8c990cc2 0x1a5c27786549933)) (q (w 0x214a32ac4a31516 0x1be4228896b08e2 0x11c62918aa50a56 0x1fac3df872f1dc5) (w 0x184416982ed0d1e 0x71c48084870c92 0x2a2c49885b90ace 0x11c4333862700b2))) (q (q (w 0x148e3fc87f70fea 0x7ec3f58a971db1 0x2a2c4988567038e 0x148c3f487f908e2) (w 0x199c3fb87f90c92 0x342a291c6630cbe 0x25ae23885230b26 0x148c4b5858b1515)) (q (w 0x2b142a2447188e2 0x242a291c61717c6 0x1516182870d0d7a 0x27c43f1816d1841) (w 0x189c3fa84a7157e 0xbbc67a458b8fca 0x23c0e180db0fc6 0x162e2c58d4f1c22)))))) (q (q (q (q (q (w 0x5be0b7816d0421 0x26aa261c56d0985 0x3a7a3f2c5690ad6 0x71c07087f30b16) (w 0x243464087e28b17 0xf2c636490b9c36 0x1054027496b82e2 0xe4a20ac49b081a)) (q (w 0xabe1828c7d055e 0x162c3f581c7177d 0xbdc1348dc498db 0xf341e88d9d05ef) (w 0x162c3f58c6d17a2 0x28cc04b87e298db 0x31b45fd8afb138e 0x271e0e3858b0fd6))) (q (q (w 0x2a4c1e0819118a1 0x1854173867f19ce 0x364a549c2e70cfe 0x2a4c1f98f130506) (w 0x9e44d84a938782 0x26c213ccf131526 0x22ca13fcf1304fe 0x26c640987dd03a2)) (q (w 0x2a4e789867b0cd1 0x2192636c0611579 0x3c4c3344ce78c4e 0x9a4030867e9a17) (w 0xf0417e838d07e6 0x1fc00b83089b27 0x2a762b38a9c802f 0x2cd26d7cce700b1)))) (q (q (q (w 0x159c6be4db188aa 0x6dc36a87690b42 0x75c3f7880115a2 0x7468c82790f9a) (w 0x364c33d8f130fce 0x71c4b94d9384fe 0x2bbc2078c489b67 0x7bc4008ad10612)) (q (w 0x346413c89730946 0x21846d987e7003a 0xc2633d8f131b26 0xc241018001190d) (w 0x80e7898d9310c2 0x3c4c10187ef0681 0x344454e88e28407 0x1f84795880d1016))) (q (q (w 0x191c30b8d528613 0x5c3eb4a9d9a22 0x3a944554017953a 0x2c1200bc0170fba) (w 0x1fc43e1855900fe 0x1642b18309002e 0x3c4c13f8279003a 0x71c1018a930b86)) (q (w 0x1fbc33d8d2703ee 0x56c60587f0802f 0x159c19683a115b2 0x3a8c33f8d7d1a1a) (w 0x5c1a081050fe6 0x9fc1e0801d1a4e 0x80c5498f130cf6 0x19546864017838e))))) (q (q (q (q (w 0x5c33d83c10a46 0x4146b340179526 0x3c4c63641f78fe6 0xf0400b83f50cf6) (w 0x5e344827f1056 0x55412480270091 0x40423840278a12 0x92625183908407)) (q (w 0x6ca13cc4a30911 0x80459c427f968e 0x80e1018daa8613 0x142c29585590039) (w 0x115416188c4865b 0x260c0db43c1990a 0x16e431789008a57 0x122c002828316ee))) (q (q (w 0x14d22b1c41f013e 0x294c0c689a90b72 0x27c24580050006 0x130c4604655883e) (w 0x64444486a31166 0x293c484818f03c6 0x634137860308ee 0x21e452986551156)) (q (w 0x112c002800302b6 0x158c20f809f091a 0xc6c0bc87768987 0x128c52f88b28ac7) (w 0x112c4e48551092e 0x2cc4246848b0dae 0x263c4338a750066 0x2c2c3bb802d013e)))) (q (q (q (w 0x22ac2b1815b09e6 0x19560358a76892f 0x130c4508a53092d 0x1ddc4c78033013e) (w 0x204a24bc5630caa 0x6dc40944c382e2 0xb222b1c0790142 0x1e04470465585d2)) (q (w 0x40445087f702aa 0x1fda0aac0d90222 0x158c0e381c9029e 0x5541a4870b0d76) (w 0xe9c1808c7701b2 0x1f7405088131996 0x22f412f82290126 0x1ddc0ba823b1496))) (q (q (w 0x219c3718a75013e 0x358a06cc655046e 0x5d462f8c43078e 0x27c10e415581b2) (w 0x358c14f8a731c26 0x55406c8c430746 0xa7c1e18d62846f 0x97e0aa8b7701b2)) (q (w 0x1f7214fc155092d 0x104c0e4888905d6 0xbc012814f0fee 0xa7c0e389510eee) (w 0x3646b183270656 0xe7c61581b116ee 0x960aa823704be 0x22243ee81cf053d))))))) (q (q (q (q (q (q (w 0x2ddc012827d05c6 0x8dc2618155046e 0xbe50a8058804b 0x3660e386930ca1) (w 0x556082858b1e6d 0x2aca11bc58b0fd5 0x73c443425f9d22 0xa543c3427d8fb6)) (q (w 0x6bc23a8db6852b 0x1f0a14fc331065e 0x1f82171c7c50396 0xb8e17181d5039e) (w 0x3682198c0f51b6d 0xe5224bc6d50e4a 0x32fa261c165075e 0x94e129830506a2))) (q (q (w 0x204a2b1c2e51ae1 0x76464646519a46 0x71c0b681be8cab 0xc04a8aac8cff) (w 0x229428888aa8dc7 0x1e1e3c883928f03 0x6b23c8c34f1ae5 0x26440dc40f981f2)) (q (w 0x2a043128d148f8b 0x1fbe4868eda8c4b 0x2b4a29fccfd0a7d 0x38c28445e58bca) (w 0x163e2c7891a81c7 0x2a5a2adcc230ab5 0x1a42450c1ef03d2 0x15de3248a010aee)))) (q (q (q (w 0x7aa484caa10d49 0x200442c8eb7189a 0x2ea248dc1cd03b2 0xf541fa895196d2) (w 0x21645e087cc9307 0x26460e381d903ae 0x1f9c4c8859310c1 0xfd41e78d3c9323)) (q (w 0xbc61788ba918b6 0x216458689d31751 0x71c0e881db1002 0x26a62c988611322) (w 0x139c3a980eb1039 0x2a7670d8cfc94ef 0x1d4a53bcbaf14ee 0x29dc6f4811b032e))) (q (q (w 0x2242a14197975e 0x1bc67e45439bd2 0x15223a9c1bd017e 0x150c5fe8753010a) (w 0x2ebc022819717ee 0x3c0c4c18858832f 0x26a43e681970a87 0x65e0e389910b26)) (q (w 0x150e0ff81c70a85 0x2245fe834b1039 0x2be0e080af010a 0x2bc1a5cccd17f9) (w 0x1a841318372815f 0x66467e81e5029e 0x1d4c0378bfd0326 0x2bc17880c3017e))))) (q (q (q (q (w 0x214044853e815f 0x398454040af815e 0xf40218bfd1caa 0x65c0e38543015e) (w 0x7ac6ec8d3c815f 0x303a0f2c3d5161a 0x21640ec88610002 0x2bc3f3819703ca)) (q (w 0xf5437686a083cb 0x72c4308859149a 0x1f9c0f28801039a 0x2be0cb81c7015e) (w 0xfd456f814d19bd 0xf543f388610b5a 0x20046ae81c903a2 0x2bc3e68197038e))) (q (q (w 0xccc0a68d4c83cb 0x2ad43508cdf0d0a 0x1964312414d87aa 0xf543f38375164e) (w 0x7ae205840704c6 0x7ac0eb814d10c1 0x2bc3e68197038e 0x7941ea89ed161a)) (q (w 0x2ad455186a0829b 0x2ea20f5c3d51582 0x21840eb87e712e2 0x71c586814d03d6) (w 0x79405787cd032e 0x21840008f38829b 0x7940a6885903b6 0x276a057c0af0f9a)))) (q (q (q (w 0x16ca0a6c8610002 0x34f20cbcadf1836 0x33f47818859164e 0x21620f2c1c7029e) (w 0x64c69e87531e06 0x1bc0cb81e501e6 0x71c05f80c300e6 0x21646f48f02832f)) (q (w 0x64c07583f1103a 0x67e03781c7033e 0x33f478183f910b1 0x1bc0e3819f029e) (w 0x39dc25540b98172 0x71c23a80b915be 0x67e1e68d3c8173 0x21647818a1719f9))) (q (q (w 0x53c5fb80bb033e 0x2c6a05dc1c702b2 0x34f442c8f030696 0x2f45d680bb01e6) (w 0x2e60e381970172 0x21604280891039 0x36c044c0291039 0x40ac40bb80c6)) (q (w 0x3ac62c4197838e 0x2a0205cc0b9032e 0x20720cbc263065e 0x54407581931bd2) (w 0x1bc00081c719fa 0x64c5d68f028327 0x2e40388ba910b2 0x5e404480bc8327)))))) (q (q (q (q (q (w 0xcbc54083db04c6 0x27fc0d381af01b6 0x2bc0e384b10b1a 0x22454e8f028113) (w 0x2e40a1819307ba 0x2f405d81a48113 0xde41bf8d3d189a 0x312057c143038e)) (q (w 0x12ac77489ff032e 0x207478180db0962 0x2240a181c719fa 0x2e40c980af10b2) (w 0x2242248029010e 0x2e40e380af10b2 0x70c78140898326 0x3d40c980bf0956))) (q (q (w 0x40e3808902a2 0xe1c13180c4815f 0x21478184b10956 0x64c05c83dd015e) (w 0x54407580f51a62 0x21600081c70112 0x21442c89510171 0x20740328132810b)) (q (w 0x69407a80eb081a 0xa9c31b4065838e 0x244781406580ca 0x3cc77483cd10b2) (w 0xfc2032c0651502 0x3c0c42c8c4d12a2 0x1140e3806517fa 0x2cc05a8043007a)))) (q (q (q (w 0x1965d680850156 0x21647818bfd0381 0x10c01e81c7189a 0x2265d68065010a) (w 0x6f40a08dc319f9 0x21401e81c717fa 0xfd2032c08900ca 0x19478188590292)) (q (w 0x21404481c7175a 0x44a881528157 0x2eb40328f0310b2 0xfc2055c1c70156) (w 0x71c079814b1a7a 0x19478188590156 0x1960428bad0112 0x1ff41328cfd029d))) (q (q (w 0x14f4430408593e6 0x3134042880103a2 0x1943e681c707ea 0x7447268860810b) (w 0xa8403a89ed1002 0x2145d483d1035e 0x1d603287cd038e 0x21646ae81db0299)) (q (w 0x1d603287cd00ea 0x21845b3849d1bc9 0x1f3442c8d5d03b6 0x27ca042c07500ca) (w 0x2c9c7688a811a76 0x24c443081d11002 0x1943e68bf7038e 0x35fa044c08500ea))))) (q (q (q (q (w 0x269440e40ab8b22 0x71c057c90317fa 0x21840e888011442 0x1f3403a80890156) (w 0x2ca203ac08500ca 0x21603a80f50df2 0x1be4042892d16cd 0x21603a80f5038e)) (q (w 0x21840e880af1001 0x1f3403a80eb010a 0x24c2032c1c700ca 0x313203ac001038e) (w 0x246c55e83f905ee 0x75c42c87cd1a7a 0x71c03a886103b2 0x1bba042c0650fce))) (q (q (w 0x20043e688610002 0x1f9c0e581d503b2 0x75c671408980ca 0x22442c807510c2) (w 0x21411180650fce 0x1d61778f3c80cb 0x2ad2042c065106d 0x350a044c1fb1a82)) (q (w 0x2ae5b38591093a 0x2be0fd80898112 0x198c4328c510791 0x741a08f208167) (w 0x2ce42f87e70166 0x1e44a98e031189 0x215c04288c70e4a 0x78c0ce88010166)))) (q (q (q (w 0x1274659885f0b62 0x164c5b3857f10d2 0x443380650ace 0xd02042ca9710b2) (w 0x454540b38cc6 0x12740fd85b0816b 0x405a8b67010a 0x2d62c98a8a810b)) (q (w 0x2e61698611162d 0x314466c8ca310ae 0x6743138841010a 0x2a2c2b38b670322) (w 0x7d442c80b510d2 0x2194000806503f6 0x21205dc0011262 0x449881f50cba))) (q (q (w 0x99c6de40bb8176 0x3b404240bd83f6 0x21cc3108a26810b 0xf6460e413390f2) (w 0x34e06988888283 0x24220a1cca3175d 0x188c352864f0f82 0x188c0a183d90cee)) (q (w 0x33ec02c41438282 0xd645a286708293 0x5361768e468297 0x2eda0a9c6130d29) (w 0x1d340064193985e 0x18c465182f5088e 0x398c30b89111cfe 0x2edc24d8baf038e)))))))) (q (q (q (q (q (q (q (w 0x65e46880eb0b2a 0x67e17a80710189 0x11141bc837f0019 0x3ac0d280db034f) (w 0x5045e08bfb00ee 0x165c0cb867b07aa 0x2a06dc009038e 0xfe40cbc37906fe)) (q (w 0x79617e8e46837b 0x7ae41981d1001d 0x289400382f907e1 0x1dc0d280f303d6) (w 0x36c0e3818d03ca 0x20ac1ea85970b12 0x63633d81410d12 0x71c0c6819707e9))) (q (q (w 0x63633d814107aa 0x71c1ea8bbf17f5 0x3bc20c6c18d03cb 0x32bc061806f011a) (w 0x234402280db038e 0x1840ac41f5976e 0xbec66180f317c6 0x1140cf81d303ea)) (q (w 0x5660e38bb711a2 0x1bc0a881231065 0x39945c541f58342 0x3cc69881a50246) (w 0x7c417d8db507ae 0x67c2c481f5195e 0x5640e388d1008a 0x36c2068bb70936)))) (q (q (q (w 0x7c60c685950b2e 0x1d3409a862d0739 0x36d411a8d311a8a 0x1140cf80db05f6) (w 0xa4419419f838e 0x30c0d0806f02a2 0x71c0f8819f195e 0x126c0ac88d1008a)) (q (w 0x165c06d840d176e 0x10345f1818d0b2a 0x10320acc5970b2a 0x6362ca859717c6) (w 0x35120cfcca90185 0x6340cf8cff00c2 0x2edc468849b008a 0x56420680db038e))) (q (q (w 0x34ca030c5950b2e 0x28943b3418d964e 0x5040c681bd07e2 0x18433d83d503ca) (w 0x18606d81c702b2 0x343206dc1b10b26 0x98c4e98d9d0666 0x8dc1ea8b0d07ee)) (q (w 0x2c320acc1c70fc2 0x71c030867b18da 0x6362c98f1307aa 0x221a0cfcecf10e5) (w 0x4ec69a85cf0cba 0xd241ab8d57152e 0x4ee1828339147a 0x6f646b81d91acd))))) (q (q (q (q (w 0x13f42e6865d1161 0x349c45284bd1cf2 0x1d543cd81bd0a26 0x55409d870b0e0e) (w 0x308209dc0230672 0x349a0aac54f02b6 0x56409d80650cc2 0x164c0c6858901b6)) (q (w 0x7c648f805883cb 0x220c25e815501c1 0x1d444e488d1114a 0x31bc25e815483eb) (w 0x1d444e481f50caa 0x8c0ac81e5037a 0x23442b3858901b6 0x20920aac593031a))) (q (q (w 0x195401a867f09ce 0x6f646881c703b2 0x6f44418b9901c1 0x4ec032815501f6) (w 0x16240ac81c7167a 0x164c0c688d101b6 0x71c0c688d112d6 0x243441240db8b26)) (q (w 0x220c32a8c811c36 0x164c0e388d1046e 0x49c63a413b81b6 0x4ec20a80e082ab) (w 0x165c06d818d11a2 0x321a06dc5930b2a 0x12f45b1413b8a5a 0x5dc0bd881c82b3)))) (q (q (q (w 0x6f669b8d5e831b 0x25404d8cc51065 0x7d632487aa83cb 0x8d663e8a0b1cf1) (w 0x31e2133c93d1bc5 0x76c41242f18306 0x53a17ac00f1066 0x914168403f807e)) (q (w 0x16840fb42f78136 0x2dd20fbc7550ede 0x159c47142fb897a 0xcce34088b2865f) (w 0x83c0bf8c431b09 0xbc411d82450506 0x28447b420f8cca 0x7d2107c059041e))) (q (q (w 0xc9c1f94245897a 0x6040c2882085e3 0xd2e6ed8c16864f 0x31f21b9c90100b1) (w 0x189c546437592ee 0x37043318c96873b 0x87410f821b073a 0x155406f8029012e)) (q (w 0xf6e77888328793 0x105606f8d5b19f1 0x363a223c65d1025 0x133a224c9bb0cc2) (w 0x35944dd44758f72 0x23743e54415882a 0x112c53084a31016 0x17242458a53148e)))))) (q (q (q (q (q (w 0x19d453e848d0c8e 0x333c4c587a5155e 0xc401484f91026 0x4c43f084490cc2) (w 0x12dc07d84151e22 0x2044789880501be 0x263433a44159012 0x199420a444989f2)) (q (w 0x198c59544158cce 0x12ae0b2875c893b 0x12c631384590ee9 0x2342255c4ab119d) (w 0xa452944e78b62 0x14f628280df0262 0x14f409082150e81 0x141406f84cf01be))) (q (q (w 0x37c28284ce8a7b 0x294c0318c968a7f 0x141429e853f08ae 0x32d40db453d81be) (w 0x2eda29fc0fb0366 0x3c4c29f81c70b5a 0x5ec03785828a7f 0x37240d9406f838e)) (q (w 0x1b7c29f808700de 0x138427184fd0eae 0x3ec23a80cd0996 0x4c42078415096e) (w 0x14f428180df0062 0x14f428180df099e 0x21e28184ce80df 0x85464280df0a7a)))) (q (q (q (w 0x14f4018806f0422 0xa464d406f81be 0x1be03780df026a 0x168a081c1031181) (w 0x133a098c7d91586 0x1be28280df00de 0x1fa209ac1eb0ecd 0x1fc20f5c803039a)) (q (w 0x215a20ac80b039a 0xa2a23ac85f0956 0x2ccc45244cb8f82 0x140e2ef805889c3) (w 0x1dd2282c4551ad1 0x198c29ec6350992 0x1164282812b0a7f 0x10d4282c06f01be))) (q (q (w 0x141403785610792 0x6ec282848c8793 0x301a0ddc3c900de 0x6ec0188635042a) (w 0x37c1e48187030a 0x7746a7418780de 0x61c06f80868377 0x123404b849c810f)) (q (w 0x2adc02c84cf0256 0x37c2828187010e 0x2aa40d1406f80de 0x25c41f4087877e) (w 0xfdc179819681bf 0x2a0c3c1f315ba 0x61c1e88197128a 0xc09781f3164e))))) (q (q (q (q (w 0x9941fc412f9e26 0x68e1bf8944830f 0x18ca1e4cb731975 0x1d6c2e98d8305e6) (w 0x12760828b36886b 0x133e52e89b714e9 0x118c09e8733027d 0x20241a084028a0b)) (q (w 0x332434345438fc2 0x444185454995ca 0x10045eb4555911a 0x198c00b458387fe) (w 0x1a346e587ec8b13 0x1e6c448863f01da 0x1d5c3a8856d0e5e 0xfec08886d30f96))) (q (q (w 0x16361ff840107fa 0x1fb405081dd0385 0x3ec0888105100e 0x19143cf87550da6) (w 0x16561ff8401060a 0x372c22f838f1681 0xe3c1f1459786ae 0x3b444881d31662)) (q (w 0x21f42cb87ed1682 0x334c1e18d84871f 0x96e62888f704b6 0x165e02c83571be9) (w 0xbb46488b270791 0x29e0538d6e8793 0x160a2e4c2ef0721 0xea472345df93f2)))) (q (q (q (w 0xd641f3857d05a6 0x2ebc3ac814a8c47 0x391c21f85e90752 0x299a21fc6170c66) (w 0x2252312c3ff0802 0xe3c1ac862d8cba 0x1d5c39786df0e1a 0x198c44681110da6)) (q (w 0x1ad4053438f90fa 0x29e1c7886d0506 0x1552319c6631119 0x19143cf87550cc6) (w 0x15561ff8401060a 0x21b46cc8d771add 0x1d5a053c0a70aaa 0x4441ac830b0596))) (q (q (w 0x198c32e888d112a 0xbbc3e981cf0506 0xb2e05382ed10fa 0xbb4165838f10d9) (w 0xff46f840a7814e 0x105c1b642cb87fe 0x1d242b084e317e2 0x3c9a1c7c45506db)) (q (w 0x1c8c088842113ce 0x62c3318189111a 0xffc1fd838f02b6 0x1f4a1c7c55510da) (w 0x1e403f848b094e 0x224418487ec8c9f 0x22640e881c910fa 0x225c2c6887c8cab))))))) (q (q (q (q (q (q (w 0x342fa876b1792 0x35ec4f88723177a 0x19543e98abf094e 0x211c32781b7038e) (w 0x159c2aa886d014e 0x1d5c36f83fb0f96 0xff427981110616 0x193e1c7888f07fe)) (q (w 0x1c8c5de89c30019 0x19543e98abf1af6 0x2d3a32ac567038e 0x165c1f287ed0752) (w 0x10345a580f110fa 0x2afc3d983010e46 0xaf415b87d30692 0x195444d807900fe))) (q (q (w 0x56c3278421082e 0x1b7c38689c90aa6 0x1d5c3a885670e5e 0x13cc088830b0f96) (w 0x211c1ff83fd07f6 0x223c2aa886d014e 0x18b2053c633071e 0x1fb407688910a22)) (q (w 0xfec27b86d3020a 0x18943cf875507fe 0x163c5d940f18c66 0x160c44b861710a2) (w 0x142c27b87510f36 0x223444a83ff07f6 0x17c41e9888e8617 0x198c44683fd07f6)))) (q (q (q (w 0xe3e2b380f110da 0x1fb444881e91ad5 0x2a1a1e9c5150a22 0xe3c4c58a610f4a) (w 0x21f41ac83d309ee 0x22541ff83fb002e 0x201c331888d0cba 0x3c6078886d014e)) (q (w 0x159c5f9854d111d 0x144444889db03d2 0x1fb43aa876109ee 0x225c2c181f50f3e) (w 0x2254446830b01e2 0xff41fd865d0cc6 0x29e053880707fe 0xb4c17683e710f9))) (q (q (w 0x19d424785e90c72 0x1cbc3b487a50b4a 0x144427b87571316 0x2822078c3ff07f6) (w 0xe6444687ed02b6 0x201c13781110202 0x387c3918a9f0c1e 0xc2e77384551a26)) (q (w 0xb2c2a98e29100d 0x3ec185888f0597 0x1c3435e8761147a 0xc1431287a10f3e) (w 0x29c52583ff07fa 0x19f462a88f68617 0x177c44a438f8142 0x2234777865f0e4a))))) (q (q (q (q (w 0x201a0e7c58d039e 0x11e444b81cf071e 0x1f4c176887d05d2 0x24046d6863905de) (w 0x21b414180a71496 0x223a0e7c3390616 0x21b467681cf08aa 0x73e0538a4b0616)) (q (w 0x292c480862f090d 0xf4e372860e8617 0xb2a23cc4551832 0x223a165c3ff07fa) (w 0x3ec24f82cb08f2 0x1c3435e8761147a 0xc1431287a10f3e 0x292c0e7830b10da))) (q (q (w 0x211a0e7c0a70672 0x224c0e782cb8c4e 0x189c44941cf814e 0x18e2243c0a707fb) (w 0x29c19c8c570616 0x18bc414430b8506 0x201c2c6895c8aab 0xe3c44680071822)) (q (w 0x1a1c32f85491cb2 0x14bc43e838b0672 0xe3e44b82830c1a 0xa0c6d68a4b1201) (w 0x152437f838e8a93 0xd5c44a87ed0aaa 0xbb4174887d06b2 0xa0c306830b05ca)))) (q (q (q (w 0x29c19c8487108e 0x2232141c1cf069e 0x2cba185c65f0b2a 0xac30185f70cbe) (w 0x285417686370c72 0x21f41768e96871f 0x73c1a7889506b2 0xa0e141886d0616)) (q (w 0x197c40389a11119 0x123c251889103c2 0xbb41fc87ed07f6 0xd5c44a887d071e) (w 0xce414187ed06ba 0xb2c0e7834f014e 0x2e22053c0a71126 0x1fb20e7c3ff07f6))) (q (q (w 0xba4167428386ce 0x29c333885a8597 0x1f4c70d87228617 0x71c0ed80351a92) (w 0x216c4488f1310fa 0x3b84391438f814e 0x29c42d8d491d96 0x3c4c571887c890f)) (q (w 0x22522a4c0a710b6 0x169424785490cc2 0x262c39787690f4a 0x1fb428984f70eae) (w 0xfec1c7848703ba 0x2234053885b07fe 0x22521c7c8910616 0x199c330888d039e)))))) (q (q (q (q (q (w 0x73e44880a710b6 0x2254121897901e1 0xc043338661111a 0x73c3a8879b0c8a) (w 0x201c0e983ff0802 0x2244789887d071e 0x216c4498627108e 0x48414141cf814e)) (q (w 0x223444a806701e2 0x201c0e986670cc2 0x216c789887d071e 0x189c4238891014e) (w 0x216a078c1cf1126 0x3c40e7c0a70cca 0xf9c53181b681e3 0xff2141c72f0dbe))) (q (q (w 0x216a1c7c847039e 0x128c1c780a71932 0x3b43f6438f81e2 0x1e7c3aa84f70a2a) (w 0x22341c788970b06 0x3c41ff83fb0616 0x216c33081cf112a 0x8ec16540a7814e)) (q (w 0x4ac093895e81e3 0x336c69b89e2839f 0xb2e26288fc8477 0x367a185c4a718c9) (w 0x8845bd429b8536 0xe3e56a81b28443 0x1fac3e881c91009 0x2c641b843fb85c6)))) (q (q (q (w 0x5cc69f43fd8ada 0x10060ea89f487ff 0x9a243c1df1611 0x212c44f4027896e) (w 0x152628985a4898b 0x2cc403c815b04b5 0x3c4c74545558e9e 0xf1e1e38d0e8b07)) (q (w 0x2b322c6c7850bdd 0x1c12155cceb0556 0x163e1ab81010396 0x162200c3570801) (w 0x155402c459584b6 0x177e05386ae8b2f 0x10122f8c0a70d61 0x29c39d4405814e))) (q (q (w 0x18b605389aa8c4b 0x1a9a319c0a70e79 0x29c61e464f814e 0x19660538b0e8cab) (w 0x1e5a33bc0a71865 0x29c5c14685814e 0x1a9e0538dee8d4b 0x202357c0a71bf5)) (q (w 0x29c2344081814e 0x1ac605386fa88d3 0x2e1216ac0a705a9 0x29c0b346d3814e) (w 0x32605380c882cf 0x124a140c0a70501 0x29c38d4493814e 0x1f6053807c8dcb))))) (q (q (q (q (w 0x1f92376c0a71cad 0x29c2bb46ef814e 0x1bee0538e508aef 0x332053c0a70a09) (w 0x66c06645058716 0x4be004812e8337 0xa7a18ec65f0639 0x309c290429f844a)) (q (w 0xf1e11283c68a43 0x96a38dc65f1a59 0x13cc0fb425b8f1e 0x1c8e6dd8bb683ef) (w 0x1cce08889871661 0x1a63318a4b00d1 0xaac3a7848f1299 0x240348c968557))) (q (q (w 0x3b12034c17b08ae 0x1a410a80691c2a 0x193c316405d80ba 0xd1450c830708af) (w 0x16b44b285b0860f 0x1cee1ac8b908c5b 0x28c239ec08b0631 0x1c941f18395069e)) (q (w 0x6d436b86d512b2 0xc541318d5e8e83 0x180c4da4753859e 0xb44251827914fa) (w 0x90404f86610cca 0x26d4221863085a3 0x156e2d5855b0c06 0xe561c980570729)))) (q (q (q (w 0x8223acc6630199 0xa5c34a475b80a6 0x15ac064475d8766 0x16842d2842f0026) (w 0x1b3c3b7813f027a 0xd1458080510e16 0x32608081cd053a 0x16940098163014d)) (q (w 0x4fc0d989190b42 0x73436786bb0ede 0x18f457840138202 0x193c20281630ad6) (w 0x137c07486c70d92 0x4f421980150196 0x5618f81cd027e 0x642b5842d060d))) (q (q (w 0x24642d085a502c6 0x1b4436a87730366 0x19d41a380150d96 0x4c3d6870b1436) (w 0x14740e681010192 0x1f6c0eb87f48027 0xa7c33d8388802b 0xfdc06d82631e26)) (q (w 0x3aec0e383d5161a 0xe22053c59b1d7a 0xfe455d863904d2 0x32e22a805c8193) (w 0xbb406440e99c3e 0x3b2c68e86348193 0x4f60e380a1126e 0x23c16782eb1255))))))))) (q (q (q (q (q (q (q (q (w 0xbb4167413f838e 0x4f409f8ebd0142 0x4f609b859b03b2 0x129c55d8ce10191) (w 0x23445fd8f1305d6 0x4dc2cd81c7027a 0x253c559413d839a 0xbf473f89c30c36)) (q (w 0x4dc4688bfb1186 0x30209fc0590c4e 0x24461084a70332 0x71c0ccc2fd1d92) (w 0x73409e813f04d3 0x23e4412429d8b36 0x2442538abf18ce 0x7640e3829d110e))) (q (q (w 0x4f409f80590c4e 0x3b0214ec59b039a 0x144c0ac8c67014e 0x56c0b6801d001e) (w 0x7043eb80fb0bb6 0x3c4c0eb8a330386 0x4dc2cd8ebd1d96 0x3394688429f838e)) (q (w 0x390413087dd0fae 0x36fc0df82f919e2 0x2734077816d003a 0x3b4414f809d001e) (w 0x5478980651d96 0x189c09f829d1d7a 0x75c0e6813d00b2 0x562cd81c7026e)))) (q (q (q (w 0x1fc41d48267033d 0x3a4c3fb8ec10ff2 0x33c4720826107ee 0x7400681bf05f2) (w 0x2734077816d1da2 0x542cd87e30fea 0x71c7658f1300ca 0x99c3bb41378c4e)) (q (w 0x4f61fb8bf50752 0x27546f18bb50ab1 0x4f417c865d1ac6 0x2dbc417895f0ada) (w 0x21c07d8821180e 0x2c9c768859b03ce 0x3c4c10a8663008e 0x189c7658a210eea))) (q (q (w 0x378c6b1408780b2 0x1d7c17c879d0cba 0x12f42b6854f027a 0x25845b7882f12be) (w 0x21c0ad817102e6 0x3b443318b27008e 0x4dc5108775042a 0x71c7658f1300ca)) (q (w 0x347a023c0590c4e 0x56c76081590cba 0x1fc407d80a7003a 0xa2c09587f50382) (w 0x240c04e8afb149e 0x71c02c8627008e 0x11e78980150b36 0x70c31a82ed19e9))))) (q (q (q (q (w 0x3b2c02380a1126e 0x68c12f4047838e 0x2fec0e38ed1164e 0x11e02380878b36) (w 0x18d2053c92b00b1 0x4de7658903126e 0x240c00781150cfd 0x8dc5db81c71d96)) (q (w 0x4f62cd8047002a 0x369209fc67f1049 0x240c09f419f9972 0x4fe5db81c71592) (w 0x4fc08d81150e2d 0x8dc5db813d03b6 0x542cd81c7008e 0x4fe08a8486827b))) (q (q (w 0x275473a89ef12bd 0x85432e8d6316de 0x209410f882f0436 0x8c3268dcd027e) (w 0x13c689840f083a 0x2afc2538af918ce 0x4f40e3809116b6 0x75e2cd8015046e)) (q (w 0x76e43581d31005 0x79e40a81d31115 0x166c5db80430709 0x10e17481c7171e) (w 0x10c2cd8093176d 0x97e71a83988087 0xa761cb895713a1 0xa7e2b386a311b9)))) (q (q (q (w 0x2c02183c5c70c81 0xe6218fc35d0202 0xc7a1c2c90f14b6 0x24742be431f860a) (w 0x369c1cc4389938a 0x1076385871d121e 0xb241a782290685 0xe641d4826f07e6)) (q (w 0xc14385871d138a 0x3aa41de87e88593 0x340c43d43bd90f2 0x21aa219c5670ada) (w 0x34c226fc88102ca 0x32ea2e3c123007a 0x5dc3a445db87a2 0x25b402c46c7898e))) (q (q (w 0xc142b68e7c8d93 0xf543f487f902ca 0x2fea365c3a9077e 0x1943f086cb1d92) (w 0x1fc432f87f71e26 0x1b3e00a859b138e 0x540e3890b008d 0x11c43f946cf8d9e)) (q (w 0x1c5e64087ee8da3 0x37c0aa8a4f1065 0x2bc36781c71902 0x5561df8d6e81bf) (w 0x89c218873f0bdd 0x190433886730b8a 0x1c1c4bb879b0f4a 0x22d43248305147a)))))) (q (q (q (q (q (w 0x3adc4598d4d06ba 0x21cc3688223049a 0x2f420aac2eb02aa 0x55478989eb167e) (w 0x2fec40682eb0202 0x3c4c03281c7015e 0x55606f86cf0da2 0x17be31386631161)) (q (w 0x2c840aa80590d9e 0x5540578bfa82ab 0x24a474740df81be 0x5561ee88710ada) (w 0x2da417e8cbb0991 0x2c9c5b489cb1b82 0x37a367c0df0cc6 0xfc00346d1964e))) (q (q (w 0x28aa01fc123144a 0x4d239fc1c7197a 0x1b3c06f8119025e 0x312c6974119815e) (w 0x37a097c3d106fe 0x46405786cf0e7e 0x4d45b9800c8e7f 0x4bc0d481af00be)) (q (w 0x37c0e3873f06fe 0x17e36880af0d9e 0x71c02f8b73007d 0x17ba02fc6d101be) (w 0xdfc0c341a9827a 0x17c0d48058830f 0x4d202fc0af0d9e 0x1020bdc17b02ee)))) (q (q (q (w 0x65a020c5310246 0x131c1fb813507de 0x544097843b0a12 0x10408c817b088a) (w 0x71c5f885870a62 0x1b4405786cf01be 0xaa40d3417b80be 0x14240d2871b099a)) (q (w 0x166421d83d501c6 0x65e20384090a62 0x71c0cb81870091 0x1b4405786cf01be) (w 0x12608c817b00be 0x1240a7812f07ed 0x2bc36786d10232 0x36d202fc1c701be))) (q (q (w 0x17c043c2f3010e 0x464024814f06fe 0x1b3c36880df038e 0x160c72d4049815e) (w 0xf440bd82a1034a 0x1240e386d1007e 0xfc1e883f701be 0x37c0e386d10092)) (q (w 0x12617c8086807f 0x2e003800b0269 0x3ac0e3804912aa 0x2bc36780df007e) (w 0x1240e388270da2 0xfe05786cf0da2 0x22d43ef81d11029 0x2b740ca8a2a80bf))))) (q (q (q (q (w 0x18c510821a810f 0x28a208cc541126a 0x24d408c8087032a 0x150408f83f507f2) (w 0x4661ce8774810f 0x1c241f482a713c5 0x18c3318119001a 0xe0c1bf8541126a)) (q (w 0x71c01f86d1010e 0x2e9c51b406381be 0x360415140878a9e 0x18c08f8a4e8233) (w 0xfe0e380df007e 0x18e09581c7149d 0x1034003841b1419 0xe1a038c07300e2))) (q (q (w 0x31432f82630cce 0x71c01e85c702ae 0x2eda062c123007e 0xfc0e380c50b62) (w 0xfc0e384e700c6 0x71c27340c580c6 0x10206fc063007e 0x1062d98b670342)) (q (w 0x55c0a880f500e1 0x1045db803d0b8e 0x71c06280df0246 0x22c2020c063007e) (w 0x76c43940719dda 0x37e3138070818b 0x2fc04580590cc6 0x23845db803d00e6)))) (q (q (q (w 0x18c01f81c70a5a 0x2c841fd40418082 0xfc02088d100e7 0x2d9c2d6404180c6) (w 0x71c1fd8bb70a5a 0x1042208063007e 0x4ae59088d08117 0x18c01f808b007a)) (q (w 0x18c01f80728117 0x2d9c26689b880e7 0x1407a85ad0afe 0x1cc296812302a2) (w 0x542039c08b038e 0x22c0e3812309a6 0x18c0398bb711a2 0x126a045c041007e))) (q (q (w 0x23445db808b0a4e 0xfc031804100e6 0x18e0f388b48083 0x8da039c1c70e2d) (w 0x1cc01f811f002a 0x198c243853c80e7 0x10404880731032 0x304132804a80e7)) (q (w 0x71c640404b817e 0x2b2401f804105ea 0xfc75e811f038e 0x71c6a1407380e6) (w 0x71c2c885ae8117 0xd2c5cb408b8116 0x11c4641852d13fa 0x2094007821b03aa))))))) (q (q (q (q (q (q (w 0x71c6408041007e 0x1cc04581c71d96 0x2fe0e3813a8117 0x162060c1c70b61) (w 0x11bc025411f9bc2 0x1040e38529154a 0x71c04884dd0b62 0x22c03984a5017e)) (q (w 0xfc2538bb68097 0x3b41fd40738096 0xfc03984a50117 0x3bac5db40738096) (w 0x2fe01f81c707f6 0x162060c0730181 0x199c36e4123963a 0x18e469b85fc825f))) (q (q (w 0x189c02c82ef0126 0x3040388073017e 0xf6a09ac03f0096 0x101c0228c6117ba) (w 0xfc0e380c1026a 0x12c03980bf0082 0xfc26480708083 0x234c02580410a5a)) (q (w 0x2fc2988527081a 0x4ac025804100e6 0x1cc025803f017e 0x1062098888807f) (w 0xfe331865f007d 0x692022c2ef00b1 0x14fa025c0f30786 0x77c6408e1b121a)))) (q (q (q (w 0xecc0a9840480e7 0x2fe1b5870f0e22 0x143c05f83210645 0x35d42d082510a1a) (w 0x25243b48a3d0692 0x1b5c36c86d51346 0x103c37e40bf860a 0x306247859d0916)) (q (w 0x1694213801b01a1 0x14408886fd194e 0x1dbc3aa8aff1962 0x6e1828b410e16) (w 0xa0427d84270b49 0xd22028c5750d5e 0x1b544bb874f0032 0x1e0c4d740198222))) (q (q (w 0x16424b855481a3 0x23fc6d18de28257 0x1ccc2e6828e826b 0x11d440f80128277) (w 0x11242a581650b7a 0x53e25e88e30bca 0x7dc2a484630035 0x21c451e870b0ede)) (q (w 0x53c41688a710be 0x53e37085588037 0x2bb472383cf1501 0x156455888ac82a3) (w 0x21c20a9c7570f5e 0x368440141579e42 0x55e0ab826a82f7 0x192432c8b871629))))) (q (q (q (q (w 0x27e44c5856d097a 0x13e20c3c3710ed2 0x23644a489850e76 0x65e6d08058832b) (w 0x6864388d8d10f5 0x215a0d2c2e50441 0x21ca0d3c8011d12 0xb8411041a98342)) (q (w 0x33b402c41af9e26 0x77e46f88a483b7 0x28f40f3c3df04a5 0x86e0ad8ae883ef) (w 0x19640c3856709e1 0x886288885f1036 0x8de4c281951be5 0x219a128c98511ae))) (q (q (w 0x188c45642218442 0x22ac44087291762 0x14140888e8904a2 0x1af40fb8c0084a7) (w 0x2aca0fbc72f0e1a 0x4444ce42639a06 0x29141d7882284cb 0xa062888649030e)) (q (w 0x14440818b231025 0x44474442a1933e 0xebc1c480ba8547 0xb9632489f68553) (w 0x2a0bdcbb102f5 0x14440c3400b801a 0xbce4978d74801b 0xbfa190c9630e9d)))) (q (q (q (w 0x34342608a830446 0xbfe30b8c1d1c8e 0xf641f2885d1ac5 0xc8e17f83a907ae) (w 0xd2e6028a711b05 0x219c46083af1389 0x3b43f8437f9112 0xe7644081cb070f)) (q (w 0x21321e8c3af0711 0x22ac3f88cd706ce 0x6c41ce8c4e87b3 0x18fc169897a873b) (w 0xd2c32383a91c82 0x19642b38a610d46 0x207c43588730f2a 0x12f42da86170b86))) (q (q (w 0x1de415843df819a 0xac60b289050f46 0xaec52183a905fd 0x16430b82b1056e) (w 0x59477a42b182ca 0x3b468b43e5897a 0x44439482370f2a 0x21ac43c88570c46)) (q (w 0x304c54043e9819a 0x21844cf82210cb2 0x89c147820b060a 0xab46c586e70ee2) (w 0x94a105c4bd0b86 0x216444188890a22 0x12f4331820b0562 0x21444b78a8a8417)))))) (q (q (q (q (q (w 0x82c251861d14fe 0x185c33180cd07d2 0xd6429c420b8cca 0x8864cf8511060a) (w 0x1d2a147cd4b0915 0x177c2cf8b61075a 0x1dcc03d872f0c9e 0x123c25387010f9a)) (q (w 0x43c1f28079051e 0x2184431881b0212 0x6c411082a31d12 0x1962110c4bd02ca) (w 0x207c43987950ada 0x36e479042b1819a 0xac407687e916be 0x170c0d88663019a))) (q (q (w 0x82c435887b10f2 0xfbe07687f88563 0x1d62202c0ed0fd5 0xdfc38e86bb11fe) (w 0x2bfa203c16510ce 0xaa4434830506b2 0x222a154c1650442 0x3341548859026a)) (q (w 0xac42038663026b 0x19ba105c20b0cca 0xb4c2f48c0111b6 0xaa632486370c62) (w 0x23646008ae10cdd 0x1a443df87bb0e5e 0x19241d782a90c22 0x1e0428a83868553)))) (q (q (q (w 0x21c43318253019a 0x82c332885f1156 0x185c1a58f008417 0xac607687e884a7) (w 0x270c0308d031b69 0x1c8c0e3814112e6 0xd2e10581d30362 0x18c0ef83af05c9)) (q (w 0x8c0d880c51742 0x3752172c1d3007e 0x16bc02087e90ace 0x72c1a582e5175a) (w 0xe7401f8023038e 0x1940d88723094e 0x3c9a020c20b0cca 0x12242428079081e))) (q (q (w 0x22240a28d250896 0x12f402084df10d6 0x6c439184a7073a 0x8c33280650222) (w 0x1e52020c20b007e 0x14443ac41458cc6 0xb962ef86f08417 0x86a1a5c5f10d5d)) (q (w 0x86e2af8079091e 0x56c39a8f3106fd 0x3345f8865b01d2 0x199443c88670cc6) (w 0xe1e020845519e6 0x65459a86d9173d 0x215c33180cd0222 0x3a2203c455028a))))) (q (q (q (q (w 0x2bfa209c7350b0a 0x196c182835902b6 0x21a220dc3af10d2 0x106c28887b717aa) (w 0x1742b385850837 0x33cc33180cd0f1a 0x86c2b0443b88aa 0x14442b380e900ba)) (q (w 0x198c20980cd0836 0x33cc33284070876 0x86e1c3804108aa 0x33445a81110e09) (w 0x218436e86630826 0x1154679821b10e6 0x65210dc6650082 0x2c7c4c443878222))) (q (q (w 0x44459a815b15ce 0x216433180cd0a22 0x86c44188890cca 0x2e8a10dc04108aa) (w 0x3a2203ca9b12ca 0x106e22a84070946 0x36d210dc0410436 0x10ee6818c051b16)) (q (w 0x129c6798bf101d1 0x1284242444188aa 0xf40d54445882e 0x23cc02e8be900de) (w 0x10422a844517e2 0x2edc468803f038e 0x172037c1b10436 0x24ec39141ab97e2)))) (q (q (q (w 0x1bc2bf81c70362 0x342020c0410436 0x1c04337842d0d4e 0x1be28887730f5e) (w 0x1e46ba80c10e01 0x4441c38cb10eda 0x144427f8869060a 0x3b449d83fa81a3)) (q (w 0xe41a6421b838e 0x12f42198702870f 0x8e406687951abe 0x33ec0338667013e) (w 0x1154438844b1e02 0x21cc43c8a4b0e6e 0x3cc013854c885b 0x357c6e784330e9a))) (q (q (w 0xba417782c30fd2 0x1c944a9843f0026 0x215c31083e90c46 0x207c43c8873085a) (w 0x33ec52b887110ea 0x21442258f01047a 0x1cdc22a8bcb0c2e 0x2702013c0411496)) (q (w 0x348418082d30582 0x1af403c80fb0732 0x1d8c79f84ab0e5e 0x9bc0b28df7097a) (w 0x29f42568d5e8583 0x2294033809f0472 0x199c06682c11156 0x185c7808cfb14ae)))))))) (q (q (q (q (q (q (w 0x292c39b84550896 0x12040de8cda8583 0x102454089b505d2 0x33ec30b8bcd1a06) (w 0x2eba0deca4b0e6e 0x292c52b81bd0772 0x6f411080cc837b 0x1154780886710be)) (q (w 0x6f61608a4b0e6e 0x2f3428484091771 0x154c07d8567096e 0x1aec3b081b31676) (w 0x32541cc80cd0e3a 0x112c52b826f02ca 0x1cdc5e5861710a2 0x3052110c3051496))) (q (q (w 0xc5c11682330d62 0x357c48783990726 0xba416189770e2a 0x22a4311843f0e4a) (w 0x88441688a71156 0x115401381bd060a 0x295c67d873704de 0x9e0208a4b1e02)) (q (w 0x51c35d82d30839 0x8b43ad41bd920a 0x25dc38a890f0732 0x1d4c03683868583) (w 0x3a2457880fb0ace 0x27c0668511097a 0x19c1218667000a 0xd640de406d82ca)))) (q (q (q (w 0x1c541c241bd82ca 0x2cc4066438592ee 0x18ec14a8690870f 0x199c0664295997e) (w 0xb34137829d0773 0xfa61d78c0105a6 0x254c4d189810985 0xebc39287270e2a)) (q (w 0x10ac22e84d6883b 0xdc42d18b6d00aa 0x1d843b787b51676 0xfa41bf871d0e2a) (w 0x5944ca8079083a 0x23041d788ab0d02 0x1af46f5405590f2 0x1a5416387bf069a))) (q (q (w 0x98433385671476 0xb4c70c821100ba 0xebc5ff8c01069e 0xfa6137845500d2) (w 0x268c1cb8b7f0d29 0x10b639287270e2a 0x1584650815b070d 0x1ed434a856700ba)) (q (w 0x79c38e87150d76 0x2ffc60083e910ce 0x183c308826f085a 0x16402a84550c0e) (w 0x21e44608627075e 0x10452588b9117a 0x3343ca818680ab 0x2d3433841e7903e))))) (q (q (q (q (w 0x18442d1876d11b2 0x146c28b868f0da6 0x1b021c3c56d11ca 0x19c42f686850922) (w 0x1eec3b788d90b46 0x189c16983870f7a 0xe1e2b688e50a2e 0x268c3b786d30b45)) (q (w 0xe1c1f387270e5a 0xed41db85170a36 0x199c3108a0711ca 0x207c43a856d03ce) (w 0x38621c3c8770c92 0x11be0338e1f0c5e 0x1a43638ca11041 0xdbc4f484f888e3))) (q (q (w 0x3343ca81110266 0x11bc238862110ae 0xe1c43884550c0e 0x21dc324862700b2) (w 0x1540208a4b10f6 0xea45a14133804e 0x290c07985670932 0x357c578828f0ff2)) (q (w 0xba425e85e504de 0x263c39e856305a6 0x386404f80cd0206 0x199c12180031cb6) (w 0x210c45681b100ce 0x6f4159890e813f 0x9bc52487191292 0x1d6a0dec3050c1e)))) (q (q (q (w 0x24144878a49049e 0xc1436f870d0d7a 0x93e1c483ad0756 0x1d8c59d844b0379) (w 0x1c920dec059049e 0xd640a383e70582 0x24c1858c028567 0x86412682dd0fbe)) (q (w 0x1a1433a851b0c4a 0x6f43d7856b0ad2 0xeb415982d3049e 0xc141ac83890756) (w 0x16404f813510d2 0x210c45d883d0c4e 0x10452588ad117e 0x27e099802700aa))) (q (q (w 0x1cf407983291685 0x8fc2b18315069a 0x189c09080590486 0x22a41ec834f0ace) (w 0x144414084ff0f6e 0x1472d8667019a 0x4861d780670006 0xa3461a83650411)) (q (w 0x1074503886300a6 0x265446a83d10e72 0xebc32481650ada 0x1c942e58374826b) (w 0x217c1ac8bb10296 0x52e1d786491152 0x4840a58e2f0269 0x15402081b1013e)))))) (q (q (q (q (w 0x84204fc133004e 0x3440668ca10d8e 0x332068c06906b2 0x159c32d82f3102e) (w 0x1af41cb815b0ac2 0x30c41d786910f7e 0x11bc13780d110d2 0x1154303860f0c22)) (q (w 0x154099809f180e 0x15601380411496 0x9d436f82d31a09 0x280439c87bf04de) (w 0x27e02c83af0c92 0x9bc4a98dff0c1d 0x3466008c3b0e4a 0x123403c82c70e81))) (q (q (w 0xa5431f41218c1e 0x254c35e879d0f6a 0x482099c7630ebe 0x24540998df70896) (w 0x3864419811701d6 0xfac25e80d105a6 0xd943f9812f019a 0x292c1a7836106ce)) (q (w 0xebc32488af1062 0xf44430809f0ae2 0x189c45281df00b2 0x22cc45a80411162) (w 0x3ae013805510e6 0x19c414b85eb0d49 0x1c544d188d90d22 0x2ffc39287270e52)))) (q (q (q (w 0x27c2b8856f01d6 0x22cc32488a503be 0x21cc01388b5075e 0x10402a88b10c4e) (w 0x2ffc1f486dc81d7 0x183c308826f085a 0x16407584550c0e 0x22c445a8627075e)) (q (w 0x104525805510e6 0x214405a4027804e 0x3ae01380558c3a 0x1ec0da41179182) (w 0x3fc07e86e50bbe 0x86435686c100fa 0x15fc2ad8c8480fb 0x292c33380cd04d6))) (q (q (w 0x28f207ec0ed0946 0x3f443440ff8406 0x6c436a897701fe 0xaa07ec0ed10f6) (w 0x205c2fd86030cce 0xb4c61f868b0c6e 0x30341f380cd0a16 0xd9c07e87251a72)) (w 0x16425180ed0ff2 0x10407588bf0c4e 0x15c027022e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14564114486),(3,98967590600839),(5,67706487500997274710966305),(6,37783396411922196893810720),(7,657604719695413264),(9,2454419179369517882660587839938585),(10,6509830169),(11,139102583791803),(12,124824800856404757194203143),(13,167636614816232281719457458327044599059565284750991382),(14,14362787926),(15,896312544523829383),(16,130868802688602808906743815),(17,14362001441),(18,1116995523670524024),(19,74961665822245418109763615),(21,74960485203569018073776159),(22,117660295028871),(23,136903157686318),(26,123157584338977),(28,139102986379445),(31,1761313),(32,1117019714067316767),(33,7084337947158594199585),(34,11879456814),(35,106112536551457),(36,67706967152376935980597281),(37,6899897523071192604812),(39,114362498146449),(40,67797768039999964398932169738355474454),(42,16980574433),(44,1425454),(46,120960977551494),(47,9298167906337228292129),(48,1139533865859399713),(49,9298167925029865488417),(50,12214255649),(51,1035928528602734689),(52,1794187),(54,2821357358299954107078418991505441758275436575),(55,588028701681274598532916350747432628584480),(56,8486511185786645037089),(57,14429708433),(58,1121510669914857617),(62,239478553717188167154196490481079574443853340307873817),(64,14942074387581001416719),(65,16980246704),(66,136354542829622),(67,37783396389404198421544986),(68,123709488111776),(69,1013415479879008289),(79,20771641833509825055491953580621160474),(83,864779100056191022),(85,123709890945184),(87,15101255873),(88,65288783350142316842197135),(89,1040431580085157911),(90,16980386008),(91,68312389418985120643481761),(92,71635385522569407101362208),(93,15100985398),(94,16711950529),(95,26217079552327044783246324607328581343403036573718),(96,2880342352196893968306803055190038),(98,8265006138415519318049),(100,74961075530936467391250584),(101,14765744262),(102,14362820694),(103,70126220951338424229871793),(104,37553226407455713553193839426204327962),(105,9150593972439249518625),(108,67706303038051334840655903),(109,139103053217825),(110,103366643605651),(111,8486511185786644586529),(112,1008889889078911009),(113,8154433776309922652310),(114,116010692018355),(115,8486150848332190588975),(116,14765744336),(118,1843353),(119,869294244556333200),(120,127005338443918),(124,8117526762519073603724),(127,93700052739546513049837599),(129,9298276029016866521177),(140,58337533795944879548006559),(142,74961887300266249642098785),(143,93469159858222),(145,11409694766),(149,463015871227637802397853810719),(152,871585958248666644077842006032),(155,96218006151321),(156,12617982821816877916185),(157,140211456904651375882787954684854171590682),(158,9664471073),(159,716156463257624718),(160,16980574381),(161,2072749),(162,9150625515231645474874),(163,19647110820264355939172366),(164,15168020526),(166,139101174464687),(167,27506309415035393538449430),(168,9334921796092486287414),(169,8762624936448243132231489169858582),(170,4422043194672772864331278319329338),(171,26127151957942036232364127041536304502712840691734),(172,3394610785512998518806),(179,14942272559708702466054),(181,14698479803),(183,94018915754118),(189,53172669644304109768924427813529059358),(195,309521583406466637507410018336),(198,986388384355237942),(201,1008905832937685025),(202,127243907022870158676254742),(203,11806758416042317692960),(204,106113610801297),(205,117660429123670),(207,475421871493868425638172508224),(208,5111707018195979049429719476076566),(209,106114214789273),(210,126456052441261),(211,3772978844209438155838119148257302),(212,5111721883151140551355171963404310),(213,120410080870534),(215,126456790638765),(221,96217938993291),(231,9298127374490807648380),(235,1040437077709955105),(237,124258371461166),(239,8265123232001669980187),(242,67706930236360894014677025),(243,41210611658978166511178828281148817440),(245,6862900447730471485473),(248,127007083077678),(250,4612231001816558919705),(251,8782592873616538471475813869158422),(255,139103321661585),(258,80273610948643),(260,30225064158939170161885194),(261,1040433776624935001),(262,24830951459),(263,1040434329803808814),(264,94018043199622),(265,98416089710726),(266,124804368777350),(268,14905419600110310195234),(269,1013430875323613217),(270,95117554827398),(271,99515601338502),(272,5132063717503455392371607414767647),(275,23757373539),(280,69518842685763405895426071),(282,29622040279825436851494950),(283,1042420474522283079211585822742),(284,96218609991815),(285,76473708738661822946992270),(286,15839125643),(287,205),(289,824254950284402785),(290,4612231004015917719577),(291,819750800968704134),(292,15100936352),(293,1035919732711039073),(296,8539508527291192037298493272285206),(297,9335169514963383730344),(301,7342646410684658729098),(303,17833500702891379806879758),(304,14698078355),(305,9335043387784330199070),(306,11437373171306787553311),(307,309521583221999196218746953783),(308,106113543577633),(312,123709823377553),(313,15101296785),(315,1342104577746755594),(316,15101149326),(318,8486367044206531452959),(319,477898050077183346066248122390),(320,475406758481997947758157717536),(321,1072108970650359255324858507286),(324,6862972516324592582815),(325,13959880839),(327,62869381905153601038860314),(329,1121502422705283248),(331,1414190210337841178),(333,103915929821352),(334,27808651550404043046469658),(335,71334888480496226650529822),(336,2810231492345568855080012517573012978976383008),(337,27506309415035393471152159),(338,66498447071047290813808778),(340,62868754850963082258636832),(341,36390740115879210503304710186944684046),(343,777520038636113978410867761199),(344,123707540848664),(354,1414215499172503594),(356,129362183934707519224995866),(357,64987621918987124745617555),(360,123707340480647),(362,34712057819312087065533747433459632737751801389090),(367,139103321710745),(369,711652313672458273),(370,1346594981489491974),(376,869298094323687600),(378,67706930105748257946779681),(379,1040427732599824519),(381,12618009845614806229017),(383,9335169521011100450990),(387,13651113089833116254247),(388,123709823656089),(389,14429593735),(390,123705729663118),(392,309521583406471141105561198624),(393,100067639189650),(396,96218408689806),(397,127005338452103),(398,16711950553),(399,36572183006858804033962009),(400,26296202859673312393682958),(401,6490997545790337014738076033359904),(402,127007553233065),(403,8080511661237051899962),(406,103372345069028727178616854),(407,66796730611934511996600342),(408,544758000112580153331349135504),(409,9298276029017134923869),(411,103375185313602399407587400),(416,963870386419859479),(421,2535548817784198423378719775211526),(425,123617129618052973334986786),(436,9187514500331408589000),(438,127008291504282),(440,12987070831177367224352),(441,129757540212782),(443,963870935370252352),(447,777502516148304386026660913178),(450,8377068488243220769338017951662106),(451,2765605501617643098109838943048614071484497952),(452,36572404390320531703070746),(454,15570837649),(455,18136064199188913963876374),(456,123709018210464),(458,1414163272303001611),(462,981890277923102751),(476,12483747926),(478,5030498141343689653481935330533408),(480,1017933925799305391),(483,12550848685),(484,12953444505),(488,37783396267789414484410394),(489,11585573202866460909618),(493,67706930159792552986853409),(495,344406966077657768346108520992607985680416),(498,240187873930778808722357739534),(501,126458199924875),(502,7121235942205115662496),(503,138553565610008),(509,864778000075456545),(510,37783211994024354503131168),(511,123709756276895),(512,11806208971389616201745),(513,29319808824933322819051542),(514,123707943551000),(515,1040455223813562570),(521,16980336840),(522,8043492068447883051041),(524,436943330768311068062866956005191537016864),(525,15503991003),(526,794795287732159825144460042271),(529,69521130730605173451858054),(534,794823701362885652542287994922),(537,6863004000285063077946),(538,1062976520887738548),(541,9335092955971023396960),(542,15839125649),(543,9334845201356266332192),(544,15503941777),(546,127007150645393),(547,127004197191710),(548,36573843362474465589395478),(550,96218878451854),(551,120409946636442),(553,123709756719309),(555,247613398103517339262421909510),(559,10551929459065653248025),(564,14351814606019314769930),(566,4665493998454194643506903682244640),(567,71637341300829620448206945),(569,1139540460647653546),(571,9150553421901131235448),(572,94909015754472937713262642),(573,9335169508366716616848),(574,100067303481398),(575,124258841321649),(585,14315123814493300858897),(586,19647258443769187041280026),(589,14228791441),(590,11437526309087280939033),(598,16980181173),(600,1035939524524425263),(609,94905288935630121780789279),(610,8486511197880870289497),(612,1425511),(613,14228316295),(615,777501607424721258607714721842),(618,36573585072016539659739153),(620,16711860429),(623,8043645209524696244251),(624,7140032169973077184319979982028832),(626,16443465941),(628,1116980129165262968),(629,71334297747797115429912608),(639,37783396371375504717447200),(640,14698602650),(641,100615985487918),(643,896316391606640786),(656,16711950496),(657,1139547059730956440),(658,5111736738430579021288643240517664),(661,16926990787607296603242510),(663,136903761952921),(665,136903426408624),(666,124258841141418),(667,127556839334064),(669,68010194641375935987843210),(673,4340886313113935471020232163983390),(674,130872714015360478022664247),(676,12986944724889504055321),(683,139101778436271),(684,1540281106246066198),(686,12987070831177367224400),(687,986390584653627527),(699,7707625170971151930721002603479100),(702,11806461178467179749408),(704,1139534963223773358),(706,139103053766856),(708,139103724642491),(709,1008889883777048600),(710,1837526379173314600),(711,4611978784842451247129),(714,102814673125422),(715,86445095576572960602062879),(716,1135030266232520905),(723,127558181658824),(724,15168037003),(731,136355079839911),(732,1859799),(740,1013424277113012369),(747,121510599196814),(749,7121294491749319041192),(750,936848789863784590),(751,1823976541990764550),(752,57123921881760154756759566),(753,909823343406145695),(754,36573363742594709521121305),(768,103371201177208931308200006),(773,8707912668511236317354),(774,1679530),(778,134702725243055),(782,139104865755341),(783,123709823778905),(784,9150449853955188408377),(785,11807055684404653776928),(786,1824012830304206920),(788,26106183726),(790,123709756735648),(793,1837523629186318408),(794,788217355763269766),(806,95118494408846),(807,1751918947952836614),(808,9150296712870456139806),(810,14942272545964605792262),(811,102816283836462),(812,252569087859954016349906550816),(813,120410080870554),(827,15089702383366206349318),(828,842273196547981451),(829,16980582593),(830,114362498277535),(831,87421241942049),(832,9298276025712023183453),(833,1139547606466412574),(834,299613227610234533879222730786),(837,15571099824),(841,106114617548960),(843,9335156010214433161424),(844,1414215499172503607),(845,842273747645841542),(846,2398324453952576544793),(850,490938543972614188),(852,8486466155289070788742),(853,96768768655495),(854,14315123789751604543522),(857,15089887040847405711394),(858,127005338452137),(859,12281905238),(860,3481903),(861,3514655),(862,3547451),(863,37782916774058281973399612),(865,3318025),(866,3481873),(867,14698602643),(868,869295893890867246),(869,3914973040783267959886673042726936),(870,14698619084),(873,940872213068847001731569688648),(874,3383583),(878,9150593972441799458873),(879,3547423),(880,1544767111539646486),(881,1035927981598695563),(884,121510599155912),(885,720663361889706131),(886,2535548817784198423395765091368994),(887,14315123814493904920648),(889,139104059924635),(890,3383599),(891,13872964941314792521784),(892,15101231313),(893,299612320694544931068531982368),(895,16980582604),(896,12987052816778589241376),(897,29319845736440270149992480),(898,37781330205429911982964758),(902,3547447),(905,3350841),(906,3383611),(911,1711498158918041660),(912,111062486999175),(913,864777999537676319),(917,4543799549295761414899856572866592),(919,3547457),(920,3187043),(921,26297162157928485549760538),(922,16980336849),(923,16980394186),(926,96218408689799),(929,3318087),(931,3689727158897085054986),(932,14698561690),(935,10551929453568162258958),(937,3772981326741708165829318463864974),(938,3514711),(940,15503671382),(942,114859537981668596111482906),(944,3514715),(946,19647258394216945615552526),(947,711649014735487006),(949,16980246697),(951,3514721),(954,1035908187906162790),(955,1116972981198831736),(959,139100637487273),(960,9150593986729276547159),(963,37783211994004011390222378),(964,15237947404190225203287),(965,1013431426153185422),(966,127007150432391),(968,106114616631353),(969,98968060395688),(970,9150593984536695742522),(972,227056936566834),(973,3416435),(974,3449203),(980,13959946379),(981,4464634531228745654297),(984,1950089428668399638),(985,13758505102),(987,37783396411922746716946464),(992,1736913),(994,16624574865262352122691598),(996,123617277192009961460531234),(997,27808651550416138681237526),(1002,14698487950),(1023,2398324453952106733582),(1035,14430060745),(1042,864771402066083904),(1044,16712040618),(1047,981864992377716826),(1049,1008886590141939808),(1053,3763581666092763922438),(1057,9298140900131283918875),(1058,37783211994006760236449824),(1060,2398324455051618361358),(1061,8486511163792654278743),(1063,126458200195277),(1064,16980320460),(1065,136354543141079),(1066,3394610784962370650134),(1079,8707899145067970306223),(1087,123707340349587),(1101,26297162157928485549760526),(1102,203424282624101),(1104,9150598470542459920441),(1105,98968060436655),(1124,1008911871862104089),(1125,9150621011629736509529),(1126,19647258389713345988214801),(1128,1008911880251703329),(1132,3449209),(1134,9298167939323516395550),(1137,29319845736440270485192726),(1138,36574286124867380446691360),(1139,36574286124865180886564896),(1140,8486484160886587252763),(1141,2892063),(1142,36574286124849236289986582),(1143,1013410532143874201),(1144,36574286084320138245832736),(1146,569510452340436130371662635030),(1149,11179118752074287013902),(1151,86441553801713007995387935),(1153,87971601784967),(1155,8486371557154893905944),(1159,11437526296992653131814),(1160,129757875871889),(1161,11806479192865622130736),(1163,127557577531568),(1168,102816149520430),(1169,88520954478656),(1170,8154325639884241059904),(1171,16980443344),(1176,15101264032),(1177,87971601793169),(1179,96218006151315),(1180,27808651550403491478626326),(1181,123709823385745),(1183,309514329630169990502728065046),(1184,2892097),(1185,8486322025257252274310),(1187,123708548317337),(1188,3449143),(1189,160949132097927575430135726094),(1193,3383643),(1196,3416379),(1197,2580767),(1198,85221144477754),(1199,1134987379708313724),(1200,837756952268292154),(1203,8302030243596516425758),(1204,139103322177696),(1205,139100771582111),(1207,139103322218696),(1209,16980385952),(1210,720663361620754478),(1211,3383607),(1214,2629943),(1215,1445686270402805782),(1218,3449175),(1221,3383639),(1225,7896026205551691227270),(1226,309514329630048393312789061646),(1227,1414224295265525810),(1228,1139516820342284448),(1229,114362498277521),(1231,9150593984536427307062),(1233,3416445),(1235,127007083323551),(1238,8486322025257252348046),(1240,9150593953747551846433),(1241,13490069639),(1242,1117022465396703432),(1246,96217939001494),(1247,106115490054319),(1249,15503532177),(1250,1414163272303042586),(1252,3416411),(1254,118210453299347),(1255,118211460276366),(1256,1558296054712688666),(1257,139101174341792),(1258,74961665921321318558793817),(1259,8301989710652933456032),(1260,1139516820744831129),(1262,1035947767908458579),(1263,19647110820264355939139598),(1264,114362162716832),(1266,134702658117778),(1268,14697603155),(1272,127007552839815),(1274,11806208971939372072977),(1276,3383667),(1277,3039553),(1278,118208171557017),(1281,96768164479022),(1282,1013430876934512799),(1283,37783211921949166198521888),(1287,102816753819802),(1288,100615985455249),(1289,139103322112159),(1290,136903157735593),(1294,127556973363343),(1295,1135043456143368222),(1296,10671562899),(1297,1121499673859096746),(1299,36574286124867380379582496),(1302,8053899350),(1303,16710942806),(1306,106115422871694),(1307,1666400589724663858),(1308,7084369466306188484638),(1309,1035945575596540038),(1310,1396148323836420118),(1311,1017924578943811722),(1312,1116976274834137143),(1317,1884387),(1319,87971601760391),(1320,15167873163),(1321,14698463374),(1322,12550758446),(1323,16980394154),(1324,203426093613106),(1327,9150566944792560541789),(1328,16980541660),(1330,16710811702),(1332,100615985438855),(1333,2040035),(1334,1859767),(1335,7933045819780329840787),(1337,103915594293390),(1338,96218677321870),(1340,71334297747781722267123744),(1341,869290946692645017),(1342,13490045063),(1343,129757875929289),(1344,819754099772031030),(1346,15101288608),(1348,213860112490506),(1349,15101296856),(1351,792727003308638254),(1352,1040455769877454919),(1353,139103657705665),(1354,7416487435123968778406),(1355,1116998272919207993),(1356,91819892490375),(1357,123709890977992),(1363,123709018407071),(1365,136904298930380),(1367,13872496542762007986201),(1368,13872514559909296537625),(1369,810742502202261534),(1370,123709823844545),(1371,111063963394207),(1372,15101149382),(1373,106115020226720),(1375,1187979),(1377,9298140877039728304144),(1378,139104060383445),(1379,87421510402183),(1381,1013412731167121555),(1382,14698545350),(1383,6715263390866586460175),(1387,16926990841650492131688462),(1389,136904701509808),(1390,106115490054297),(1391,123709622419609),(1394,134702725243050),(1396,29319698112917294823981070),(1397,12765709902292852490266),(1400,29319845736440270149648410),(1401,190773052850258),(1402,1103488024195801248),(1403,16980394189),(1406,869290946961080462),(1409,1035947225669828810),(1411,26599578134303431016497166),(1416,118208171556999),(1417,986399378061893690),(1419,37782916774043986778521632),(1426,100617126207534),(1427,12953493657),(1430,127008291012743),(1431,1035945575999684808),(1432,10551929453568162258970),(1433,871585958027008451779867836448),(1434,542278793642921171429886263318),(1437,12765561280205473407007),(1444,123709354016928),(1445,106115422896282),(1448,1121520016233693344),(1449,1585381974309797920),(1450,9597673518),(1451,8043600154838469697559),(1452,96218408804491),(1454,931007081019835655304376189044),(1455,9150422813657874776121),(1458,36573400654127492019470361),(1459,15101305032),(1461,27808651527870649867649046),(1462,14020088509750865256508),(1463,1139534963022348460),(1464,37783396411922744837865497),(1468,8744801653059095150758),(1470,12953542801),(1472,12618117929806504124441),(1478,12765561280206010277919),(1481,126458937524248),(1482,14698619093),(1485,4021727996733640753158),(1486,1855549574715605080),(1488,9150593972440189042721),(1490,13872496542763148582935),(1493,9150449851754554531870),(1494,15100747921),(1495,16980353224),(1496,96718677800160054364004384),(1499,1008911880251637793),(1501,1040428282691068039),(1503,106115489857681),(1505,127008626122806),(1506,1666526483470663730),(1507,15839338695),(1509,1851597),(1511,15168397517),(1513,27808651527885493341773846),(1516,118210453299335),(1517,103916064104594),(1519,842273197286178962),(1520,29319845686869884500394006),(1522,11806208971389213605905),(1523,57128644878783260614418486),(1525,123709823836320),(1526,309514329630174497402702397472),(1527,139103322054816),(1528,14832853192),(1532,15385147571205372076092),(1533,1008893188151312417),(1535,11806479192865622130720),(1536,11806479192865622065184),(1539,124259512303790),(1540,7084346957107501006992),(1551,1035933477009154112),(1552,10671571089),(1554,1417361),(1555,136904298963104),(1556,1121523865061097589),(1558,569517707961641409315949715604),(1560,1116992771535577142),(1563,64475265903537215234865257122017591328),(1564,117269494144196338226946082),(1565,37781330205425513064038426),(1567,123709555343560),(1568,9335043407577150242960),(1569,102816485294234),(1570,819708464468508697),(1571,9298140884736309698590),(1577,1049453075944235176),(1579,8597218666330316988586),(1582,9150648038180538417351),(1585,299610809168213914324107051039),(1586,118211459817607),(1587,127007552954503),(1588,138553901154351),(1589,13557637318),(1592,8264825944946160115767),(1593,19647073926779507122053142),(1595,98416425255046),(1597,788210208669253766),(1598,1396148323836420134),(1599,136902151053472),(1600,118208238706835),(1602,15168397482),(1604,66499000662499789755531306),(1605,13651113082135461191735),(1607,3689727161645864124426),(1609,986393883255758912),(1611,986405979695562898),(1612,1139537163522072751),(1614,8486322015906839584791),(1615,1035947225669755014),(1616,120410953080967),(1617,16712040649),(1618,15168282794),(1619,12617969311018801094687),(1621,123707608785046),(1622,15168135341),(1624,26296202859679909463449614),(1625,123709555343515),(1627,837768498281513018),(1628,788217906391621767),(1629,810744701695393960),(1630,8264929567876005888033),(1631,6368924221690545833409223779008552),(1632,1139547061005811892),(1633,864790096045736000),(1635,986399381686542483),(1639,9150296712868308394014),(1640,1139547060603052205),(1642,8043492068451037167649),(1644,136904298799280),(1645,16980443312),(1646,69520060742900351029821599),(1648,9187415396397708722206),(1650,1134986279055695888),(1651,126456051449903),(1652,56826413423925238221193367),(1653,14698102926),(1655,106115422871712),(1657,15503802569),(1658,96768768532615),(1659,810745251451093022),(1664,127558449897647),(1665,16980345013),(1667,1139547610761617589),(1668,708167595791243854139286085654),(1669,136354878636225),(1670,16980541628),(1672,4464634533428104454169),(1673,14698545294),(1677,7305734908138730094727),(1679,1117015863091470423),(1682,1558295504688332826),(1683,1117015867252736089),(1684,12953460839),(1685,7121289988699447361689),(1687,869298643206914078),(1691,128104850071694),(1692,124527033810824856198184985),(1697,1013428127618662560),(1699,9187397382547881271432),(1700,100616052662419),(1703,96218006151307),(1704,139104865755296),(1706,13490184327),(1707,8043645190834743615543),(1708,106115490054190),(1711,810744151738220686),(1712,6789226075725204021383),(1713,1116991675178483832),(1714,126458199654539),(1715,103371422700298189270614038),(1718,124258841346225),(1722,12987052816778924843040),(1724,129757540122767),(1727,1013424279059439769),(1729,124806650757288),(1731,9150548930945954291766),(1732,8043618185727237677083),(1733,139103724495017),(1735,9150296712869919252510),(1736,12618117932005862875158),(1738,1040437628540108969),(1739,1035948325181456584),(1741,123708548587673),(1742,810742502202212376),(1745,3039519),(1748,16711491729),(1750,8744806156107557232810),(1751,126456052432950),(1752,66194370657973198062354454),(1754,1008905284121591904),(1756,7896044219949998620695),(1760,1035926881885814886),(1762,15570698385),(1763,11437373169657520111647),(1764,14698004507),(1768,1558366973212680218),(1769,1878033483897847834),(1774,708159737773159663218282725407),(1775,8486213926217247629345),(1777,111830250545357214578073655),(1779,10551749296938616569873),(1788,62870636662092568835793031),(1790,1121502421832769696),(1794,123707676123295),(1795,1013428676904624273),(1796,87971601784979),(1798,792356585258722879859044245536),(1800,788217906391629969),(1802,14765744275),(1806,11584821018158558404634),(1807,14698545287),(1808,12953542815),(1809,777520038599202472565867233302),(1810,71331087865690260811218976),(1811,15101288583),(1813,126458870366255),(1821,136902151151775),(1823,123709554942105),(1824,139103724503209),(1826,215421213946507966182341214239),(1827,16980082864),(1828,1468229559589068806),(1829,124258371461259),(1842,1008909131271159904),(1844,6899906538516784431238),(1846,113643491624268673533354039),(1847,851283145185804318),(1852,13651032017342168522807),(1853,13651612981694099316791),(1854,37783396389387154447810586),(1855,15839133841),(1858,126456722620463),(1859,98967926169768),(1862,1139535513248047272),(1865,106115422879904),(1868,12953395353),(1869,126454440779806),(1872,981883686357368922),(1873,139103724642473),(1875,9150566947541339070491),(1876,9150422813660022513722),(1880,9298275989428407902297),(1884,981890834323800154),(1886,1008911879848984609),(1891,87421510402187),(1893,10738720907),(1894,7896044216647773003834),(1896,12953428128),(1897,11585046203638290464813),(1903,74961702814824861019668632),(1904,100616052662407),(1905,96723215973969593341706272),(1906,842269899086848134),(1910,8486367051903113371681),(1915,1558357077608030234),(1916,1950076232918024206),(1919,100617059385513),(1920,1139547060334706862),(1922,16980181180),(1923,12953460782),(1924,4665484102188652763256395961466894),(1926,136354878316717),(1927,9187347845152077373612),(1929,1581239),(1935,74961887183172657987985472),(1936,37783396384898398025883670),(1938,7932964730244871307328),(1941,1139505274328907806),(1942,11879653422),(1943,574473699432974587808892387495),(1945,9187577554574280925337),(1946,93469629595694),(1947,7084369463005371957271),(1948,139103322177695),(1949,1139540462862082203),(1952,126456319918127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518805 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3460b280d10d6d 0x154a065c57f0195 0x1a44104863d00b6 0x27244d18cbf072e) (w 0x1b5c03e40eb92b2 0x1f7416d80eb0e4e 0x92431b81f90c22 0x22ac0b280d105a6)) (q (w 0x22e41af83630196 0xb4425183af1072 0x1643fb858f10ce 0x59422f86b680fb) (w 0x1c9436a80cb1156 0x219c168807d17fe 0xac52587f70b1e 0x189c02c802710f2))) (q (q (w 0x9c0768041117a 0x159c42980cc80fb 0x268c46c868f155e 0x55a068c7270e52) (w 0x214c07480cd1b72 0x1b7c4d1868f0ace 0x17a433887af0f4e 0x3441f382d30d16)) (q (w 0x2d7c3f484eb0c22 0x34625186490d12 0x245c2db8a9518a5 0x183c16185791536) (w 0x115468980e9159a 0x3b406840eb8946 0xac03e80270362 0x5942b3809e81a3)))) (q (q (q (w 0x3ac28587f11516 0x189c02c84a30552 0x292c1a783670fea 0xa5c0b28576813f) (w 0x236433884310d4a 0x16fc23387151346 0x1c94393872909b6 0x13fc5ff8a07108a)) (q (w 0xebc324859b013e 0x3ae30f82a8813f 0x1f406880ed013d 0x9e01580270082) (w 0x216403680b51105 0x115442888810442 0x1cdc57b8f011e1a 0x222443580411496))) (q (q (w 0x1a12015c0271116 0x226c066406d8ae6 0x31ac40b8859081e 0x1e460f865b1e3e) (w 0x1d246758455096e 0x9c020815b09be 0x4340298b9a80fb 0x6d41cc8aeb0d1e)) (q (w 0x1af43b087b50366 0x1e843cf89f90dbe 0xd6c10440538ada 0x2bac338805b80b6) (w 0x25644e488d90732 0x250a04fc6d70db2 0x1af420f839904de 0x1a3c28587bf0a12))))) (q (q (q (q (w 0x1b4a05ac56d07fa 0x3462d185a10856 0x31f41cc805b15d5 0x1da438686bd12a6) (w 0x39f41d983b10ee6 0x1a9202dc56d060a 0x168c2d084650856 0x3ec03c80b500b6)) (q (w 0x171404f81b3036a 0x12ec02986410b9e 0xec41d984b7097e 0x21641828e7d010e) (w 0x15b414080cd0cce 0x192443588851046 0x14e443862700b2 0x159c38a87b50d1d))) (q (q (w 0x21641828c890732 0x181c137861108de 0x14c44084550c1e 0x19244358a4b00fa) (w 0x189c02c88890056 0x14e0208027110e 0x137c02dce270195 0x21e25e83b880fb)) (q (w 0x2224324879b0c7e 0x21c5798552813f 0x6d403c82790896 0xac324809f0dae) (w 0x14c441807d1112 0x1184352409f804e 0x14643478b3b0eba 0x30fc3f58567084a)))) (q (q (q (w 0x19bc28580ed1516 0x25644e489a311b2 0x128c32486d70db2 0x23645d287ea816b) (w 0x21c2a9875f01da 0x6d403c82790896 0x27c2e280b50366 0x2224015864910d6)) (q (w 0x14c441807d110e 0x1012015c0270082 0x21ac0158859063e 0x14c441807d1112) (w 0x16c440402b804e 0x9c02988830056 0xae5c988b0804f 0x14e24d89cf0819))) (q (q (w 0x16e30b8c5d124d 0x159c03ec48f01d1 0x11b2043cd750e02 0x56c59a409f8c4e) (w 0x108c4cd40b58366 0x129c04980c31bf2 0x2edc313805905de 0x1040d8807111a2)) (q (w 0x1c6013803f038e 0x6c413e8bad1bbd 0xfec25285c881fb 0x2eb43914117838e) (w 0x16408b81218362 0x6c403880fd0c4e 0x942038c0270082 0x92c44140fd8222)))))) (q (q (q (q (q (w 0xbbc18c83910186 0x1c8c25380590126 0x1c444488870c4e 0x6c40208027038e) (w 0x1c633b8632804f 0x295c5b782991c8d 0x276465d40c38b02 0x7f453d899905d6)) (q (w 0x2d647580b4822f 0x1d1421284b7066d 0x56c33b865b0e92 0x262c0db81b5021e) (w 0x21c3b987690dbe 0x206c06685c308aa 0x166c789899f10ce 0x33ac210818c825f))) (q (q (w 0x3c4c097807914a6 0x2c1c4f485a0825f 0x56c25b87488267 0xae42da83990c8a) (w 0x124a09ac059180e 0x1f720a5c5a30c52 0x2fc460814b022e 0xab43c6805d0ace)) (q (w 0x347c2868513026a 0x115404388b90266 0x25243b48265040e 0x1b6436a89590f36) (w 0x170c1ee874f0dae 0xc1406681110b36 0x159c5f040bf825e 0x1084247815b00ba)))) (q (q (q (w 0x11545298d1319d6 0x4bc08880bf00f2 0x21443040bf819a 0x5dc2b240859e26) (w 0x45e0888b07096e 0x12dc2da83d30ac9 0x4be22a86430c82 0x22cc419866d022d)) (q (w 0x101c1828cb100d2 0x4d43c6805d025e 0x25643cd894904ca 0xc143a786d70db2) (w 0x10840d5411788aa 0x45c03c8a530faa 0x33405f808508aa 0x21c28880b4817f))) (q (q (w 0x1b3455a40b588aa 0x2d44398453080e 0x3c4c42b811108aa 0x198c05f8879019a) (w 0x118c0388398816b 0x35d415c822f084e 0x1da413284fb0b4a 0x12e44ac8949130a)) (q (w 0x2c1c36b86d90daa 0x144418281110e9e 0x18f446c8aae80e3 0x1d3c5838ad70db2) (w 0x1a4205fc35d0222 0x25644d183b31da6 0x6dc56b86d706a6 0x1df43cd8bc4822f))))) (q (q (q (q (w 0xc140db81170dae 0x22b432488aa822f 0xf5419841338c82 0x1f0424c84a713a6) (w 0x15b4147886903e6 0xd0457880790ace 0x36240d384bd07ca 0x3c4c42b899f10be)) (q (w 0x4d6066859b0362 0xf243f8835d0035 0x9fc75381650a22 0x4442cd8f1305da) (w 0x122c20786008037 0x1f5c38584a70eaa 0x1e415e807f0692 0x20b445388ab00e2))) (q (q (w 0xc1408881b10546 0x3a8c52f8d8280e3 0xa845e981431e02 0x1c43c08511097a) (w 0x6c4789801b00b2 0x2d409a81110b36 0x340c65b401b819a 0x1da42d2848f064a)) (q (w 0x238c0a1898b0ace 0x21c40a281a10ab2 0x33409a81110036 0x23b200dc59b016a) (w 0x1fc445680718c92 0x198c00d41359156 0x4e1ae80128037 0x1f9a0a5c2bb0731)))) (q (q (q (w 0x3342b3820116ca 0x36243318a8b1262 0x4433886110be 0x1e2c49d41579e26) (w 0x1e403f81fb0fae 0x229432484a3022e 0x20b445388ab115a 0x322c34688b4822f)) (q (w 0x25643cd8a8b138a 0x2f4c28586d70ace 0x59425e82a311fe 0x342208bc111022e) (w 0x191c17e86411b46 0x16d4746869f1c8e 0x45c30b8ea31e02 0xc1402c85c30222))) (q (q (w 0x1d6405a801b02ae 0x21ec0fa82b0822f 0x340a0bbc871097a 0x185c65b8a7f12de) (w 0xc9406681770286 0x21e443984a30cc6 0x6c05a8157022e 0x28f43868152822f)) (q (w 0x3b43f8851506ba 0x7ec0a9c9730222 0x9fc75381df02ca 0x6c04287590222) (w 0x21608b82ed016a 0x21443981fb0491 0x197408b801b05da 0x1dcc5ab8ef88037))))))) (q (q (q (q (q (q (w 0x21657485a502ca 0x218442f893f10d1 0x114c366862c816b 0x2a08bc03f038e) (w 0xb9c17582e10326 0x32ea0abc1c707f2 0x2c9c53d800b05d6 0x3352005c1c70d26)) (q (w 0x724158417781da 0x175456641a78f9e 0x1f120d5c4a7071a 0x32240ad807f0572) (w 0x2fc432d87d90c92 0x6ac09e89b100be 0x301c67984130cba 0x8c08881b108aa))) (q (q (w 0x3c4c0328305007e 0x6e202fc01b00b2 0x1c1c35d89590296 0x17841f8414b8e16) (w 0x9941a782b9057a 0x10520d5c14b147a 0x77c7508eb91a56 0x6f60e381b102ca)) (q (w 0x8c08881c70355 0x3c4c0328305007e 0x39fc30d81bd0357 0x6c02c89c305fa) (w 0x2c9c02441bd80be 0x2fec09e81df0356 0x17c02c801b0362 0x36542ed405f837a)))) (q (q (q (w 0x1c1c4ac839304de 0x2aec1a783a9147a 0x17c176815707ee 0x4440e381b1060a) (w 0xfc0118f1300ca 0x19743ca405f8036 0x1e243248b9c8357 0x17a4438887910f6)) (q (w 0x110456d808302aa 0xbf40d584a7071a 0x21cc0f581d10f9e 0xfc01181b100be) (w 0x5940ac405f8036 0x142c17e856702ee 0x128c49882490b5e 0x8c08881c70362))) (q (q (w 0x5567898065007e 0x99415c82bd04bd 0x5de18281110296 0x17c00d811702a9) (w 0x6f617e82488357 0x6ac0d3c1c7034e 0x250a00dc01b00be 0x367200fc48d003e)) (q (w 0xe0c1c0837b01b2 0x17e0d8815707ba 0x177206cc3c916ad 0x3620abc4a70126) (w 0x3c4c08880cd0a02 0x138c29940d982b6 0x11543a486690ac2 0xbb47898bcf0a02))))) (q (q (q (q (w 0x6c525815b0357 0x7461ea814c8393 0x1e43b986bd099d 0x285424780850b4a) (w 0x26fc0668eb90a26 0x74409a8f0f0cbe 0xbb478983c90fe2 0x6c06c8305035e)) (q (w 0x1402042c1c902ca 0xbb41fc89bf031e 0xf243658b5681b3 0x7260808f130d02) (w 0x197c0e486170475 0x3642ee848f0b46 0x252463e834f137e 0x9bc11483990e32))) (q (q (w 0x6d403c82cd059e 0x44435d876f019a 0x3c4c182827f0592 0x216042801b05da) (w 0x36c206cc15b0a01 0x6c406c80cd0682 0xf243f38c4502b6 0x3660428f131b12)) (q (w 0x3c4c2808ca10319 0x7262798a64831b 0x7f63db879111c9 0x7f462283c90fcd) (w 0x219c434856d1862 0x34da0e4cf130392 0x185c0a88cdb1af2 0x217c0e482ed1e26)))) (q (q (q (w 0x3c4c5258085031a 0xf241a041518036 0xe3a0c6c1b11e26 0x3c3c13789bf0752) (w 0x63405a8669190a 0x292c0a880cd1526 0x6c04281af05da 0x23a2042c0d91e26)) (q (w 0x36602c8627180e 0x3b446e041519496 0x1fd40f98b270346 0x21402c81010c4e) (w 0x256470e418d8036 0x6cc0a586d70692 0x1641828151031a 0xaaa0a5c01b010a))) (q (q (w 0x36ba0a8c4b70ace 0x6c78980850296 0x36452581aa810b 0x6c525815b03be) (w 0xf243f9414b810a 0x2184176827f0202 0x13240a580851e26 0x21600d80851162)) (q (w 0x3c4c1768157008d 0x11e00d8a4b01b2 0xfc00d805f0cd1 0x17e04281cd1e26) (w 0x11c02f817700b1 0x3c4c032803f0046 0x55c65e4047810a 0xbb40d78abb1976)))))) (q (q (q (q (q (w 0x132478981c70362 0x6c04280471162 0x4041e487e8808f 0x21dc313805910ae) (w 0x11c02fcf130036 0x26fc7878878810b 0x1a5434783a90c92 0x184443d8b1301b3)) (q (w 0x115430387370e42 0x184406c414b85da 0x15b42d1848f0c6e 0x52c43881d110f6) (w 0x1b5c36a89a30ed2 0x6941768a4b10e6 0x11c43b862700b2 0x21e206ccf130036))) (q (q (w 0x1c341a3835d0cbe 0x15b406685a30ee6 0xf2443d87e90e56 0x123c114887103a2) (w 0x1e42ee82cf19d6 0x3640d981b702b6 0x189c02c82ed010a 0x3c4c42b801b10ee)) (q (w 0x1322042c04710e6 0x6c404281eb0016 0x11c439801b10ee 0x28a023c0af0017) (w 0x1b3470384391a02 0x2b34074857b1536 0x128c0348e271a26 0x3660d8800b010b)))) (q (q (q (w 0x25cc43c82451085 0x215c00581fb017a 0x2a2a0a5c8711e26 0x21e42b38985065a) (w 0x6cc2f28b6b0db2 0x11c06684bd0296 0x3c4c5e58d7f0fd2 0x6c525800b0946)) (q (w 0x17e06c887100be 0x3c4c0d880af0681 0x52e00584a31afe 0x22ac0fd81530199) (w 0x5946c480bd008e 0x3562023c00b1e26 0xd241d4834f0572 0xc144e280ff0732))) (q (q (w 0x3346e88a8a81ff 0x3fc42f80af0002 0x1b644ac89c91292 0x35fc0a581b30dae) (w 0x11c789800b0946 0x292c5e580d900be 0x324264401b8036 0x128c78981fb017a)) (q (w 0x45c0aa81a6808f 0x39e2005c01b0016 0x357a00dc1131076 0x11343648abb04ba) (w 0xab404982eb059e 0x141c08d863480bf 0x1644ba8937156e 0x60413081be8127))))) (q (q (q (q (w 0x2742838a528193 0x32410a8903149e 0x115404982ad180e 0x24e03485471e26) (w 0x240c7658a211065 0x24dc37186348193 0x185c5e38acc81b3 0x19a207fc7350826)) (q (w 0x1c8478787670d8e 0x301c0d782ed07f2 0x1a40058f131496 0x27e4097411388aa) (w 0x21c3b987690d7a 0x19740668813143e 0x200c18281130cc6 0x3fc005880d0016))) (q (q (w 0x1dfc65d40878126 0x3c0417683f91576 0xa7c37d41138cf6 0x3a8c3318e8d019a) (w 0x1fec0898a4b0b86 0x204c30b880b101a 0x45e0a1800b0cf6 0x204c53d8b710fc1)) (q (w 0xd3c7878ab30752 0xbb41fc8abb07ee 0x20443138059035e 0x198c00680cc825f) (w 0x111c005880b0ff6 0x23740058815025e 0x2c4068087022e 0xf3c24f8f04822f)))) (q (q (q (w 0x292c2e98435124e 0x4be0a186170226 0x3641768cf50385 0x1dd20a5cf130142) (w 0x54e5ec8ecb139a 0x13144818a210ee9 0x3b2c0a980cd0cb2 0x22a4458856d106a)) (q (w 0x52c02c8627117e 0x2bf407883ec82a7 0xa92078c0a105da 0x24cc0df80d5047e) (w 0x159c765895f02da 0x22b441e81030cb2 0x55633185c30cba 0x1ddc41782050019))) (q (q (w 0xa94197813482ef 0x3ec06a823f0342 0x288449981bf1a4e 0x334765817702da) (w 0x198c066808702aa 0x3243f940d5822e 0x22d445984bd03ea 0x197406a80c9914a)) (q (w 0x4bc0a98663019a 0x388a06ac117010e 0x138209ac70d0d7a 0x4d43b187731a4a) (w 0x56c225872b060a 0x3ec0e0848d091e 0x274018828b019a 0x3545ec8903149e)))))))) (q (q (q (q (q (q (q (w 0x21c0a980f100b2 0x2002043c12f022e 0x3c4c043800b0126 0x52c7898dae81ab) (w 0x21c789800b1002 0x15b45e18658822f 0x218440d812f10d2 0x3342e180d510be)) (q (w 0x45c78980870cc6 0x3560a18112810f 0x44e08c82250511 0x3a346c18af51a19) (w 0x3560a18ea301aa 0x240c2845b192d 0x34628b80d08013 0x45e1828e790265))) (q (q (w 0x3c4c1768cdd07f1 0x2aec14d83f68233 0x232a097c2ed0232 0x89c32241338cc6) (w 0x189c0e88058826b 0x16d43cc414b9022 0x168406186470ed2 0x14440a68d0d0ace)) (q (w 0x2acc06683cf1a06 0x52c7518663060a 0x2c40181431e56 0x159c03e88dc8297) (w 0x19441ae81fd11ce 0x1f8440a8813143e 0x202c2898db080fb 0x197c2a180cd0682)))) (q (q (q (w 0xf340c78ce1091e 0x1f8403e8f0f137e 0x52c789808703e6 0x189c02c81af05da) (w 0x1c203ec00b1022 0x1f8440a88130166 0x21c78981f30cba 0x2c03e814b1006)) (q (w 0x32840c0821080e3 0x1a42808c07190a 0x19d42e58c7c80fb 0x1fe445f88c106ba) (w 0x1db446c87730e1a 0x1fe417d88ac8297 0x21c0f08070829b 0x54e0f0808680e3))) (q (q (w 0x19c2099c1331a4d 0xc143248c7d060e 0x1c40f0880c82ab 0x20a038c00b010e) (w 0x2c40884a31a52 0x214425489b48107 0x20c0f7896917de 0x2b7c02340838c2e)) (q (w 0x128c0448931109e 0x204403881fb008f 0x3bc3ba40878016 0xbe4023809d1b82) (w 0x27843d485af0bae 0x6f425189310492 0x13b429d40ef83de 0x2d9c04d8a0502de))))) (q (q (q (q (w 0x12bc37c825d059e 0x4bc371839107f2 0x6f478982ed0232 0x21a08cc4c903de) (w 0x2faa043c07101de 0x13645a840ab8156 0xab4123412f8946 0x606142805882ef)) (q (w 0x1620c2c27b00b1 0x26c02c418d8482 0x28e15680a28137 0x16204ac09500b1) (w 0x26402c408f811e 0x28605080588133 0x1620d0c2c300b1 0x2adc02c41a3935a))) (q (q (w 0x6ae5398058834f 0x1620d8cb5900b1 0xab451f41c994ea 0x74663d8058839b) (w 0x1620f0ccb900b1 0x33dc02c41eb99a2 0x7f668d805883e7 0x162101c9bd00b1)) (q (w 0x1c8402c42059ac2 0x82633e8058840f 0x16210ac6a900b1 0xab4780422190de) (w 0x9061568c068477 0x157a122ceff00b1 0xab40614247855a 0x92e1f580588187)))) (q (q (q (w 0x162127ce6900b1 0x2eec02c425d9dca 0x9ae1568c0884bf 0x16213acc5700b1) (w 0x357c02c42799c22 0x9f6677805884f7 0x16213fc47d00b1 0x155c02c42858b52)) (q (w 0x8e611c80588513 0x162146c6b500b1 0x269c02c42958636 0xa666498058852f) (w 0x16214dc8a300b1 0xab4620425b84b6 0xa8630a8058853f 0x11ea11ec23d00b1))) (q (q (w 0x353c02c42a3855a 0xaae51a8058854b 0x162158c6ab00b1 0x36b402c42b39932) (w 0xb062f180588577 0x162012c02500b1 0xf0402c42c38a8a 0x90e1218058858f)) (q (w 0x1620ddc1bb00b1 0x1b8c02c407580ea 0xb3617b80588593 0x162167c63500b1) (w 0xa0c02c41e583ca 0x5ee0bd80588507 0x1620cfc19f00b1 0x1cf402c42db8ea6)))))) (q (q (q (q (q (w 0xb46168805885bb 0x1620d7c1af00b1 0x69402c40438086 0x4de09b8058834b) (w 0xc8a170cd8b00b1 0x3c402c42e7855a 0x44e156811281e3 0x162129c2ad04a5)) (q (w 0xab417f415782ae 0xba64cd8058855b 0x16206cc0d900b1 0x17c02c401f803e) (w 0xbae21e805880bf 0x162176c38500b1 0x37f402c42ef8876 0x8e01f802280b3))) (q (q (w 0x71c313805f0279 0x2c40680711022 0x1c401f8d0a80bf 0x25e04b8d6485e7) (w 0x6bc02c8e3b04f5 0x71c04940598142 0x71c02c409380e2 0x166179805f00e2)) (q (w 0x17e02f826900e1 0x17c313813d1161 0x19ca02cc05900e2 0x34ba02fc2c30f5e) (w 0x71c09e8bbf1386 0x2c02c880d00e2 0x4f2049c093035f 0x8c06481c70332)))) (q (q (q (w 0x16403881c701aa 0x16432e81af0126 0x2004032815280b3 0x16602c8f130016) (w 0x2ad2038c6630039 0x101c07486f9172a 0x3432049c05908aa 0xf3c42889670d2e)) (q (w 0x3a8c559861d1a06 0x2c34481430106 0x71c023408380b2 0x16400580871022) (w 0x2d9c4a387e0808f 0x202c00e85af1a22 0x3c4c04986630946 0x11c0fd80590016))) (q (q (w 0x204c02c8083143e 0x3bc02c40478016 0x18643054083808e 0x2b7c2d386e913ae) (w 0x2d242d78931128e 0x105c5bc40878946 0x3b7c2f98cf314fe 0xc940898177010e)) (q (w 0x198c25180f118ce 0x21e02c81ef1e26 0x16405e80470106 0x2c08c8800808f) (w 0x3c4c023886500b2 0x2c043880080b3 0x19740238f1300b2 0x59c10c400b80b2))))) (q (q (q (q (w 0xc5c119822d075a 0x7cc63e83930732 0x1c9421f89770e2a 0xbac4058bb70c46) (w 0x201440787fb01fe 0x182413783050c2e 0x204c4018a4b0476 0x2c0138bab1022)) (q (w 0x1e1a023c6170672 0x183c303826f0c22 0x99c011405988aa 0xebc40588dd140e) (w 0x287c02c8083902a 0x20541d783051496 0x2eac02388051006 0x2c01388130672))) (q (q (w 0x21e01982b0808f 0x3cea049c1dd026d 0x1c743b085510ace 0xc14101815b0732) (w 0x21ac79280a71102 0x32607f86170016 0x3aa474384330b41 0x1dbc21f80931e5a)) (q (w 0x3fc43886230e5a 0x3be0ad820281ab 0x9bc06480d510e5 0xb2439b844b14ae) (w 0x292c11d8669007e 0x3ba06ac339008e 0xc1451e82ed01f6 0x188c392897701aa)))) (q (q (q (w 0x324050803f06b2 0x112c52b826f0cd2 0x8ec19c82c90e6e 0x80a064c0471496) (w 0x32423b81c30de6 0x19a416486170142 0xce40238a4b0476 0x3560f080d88193)) (q (w 0x1c02077c1e503a1 0x3ba078c5111c4a 0x7642c581e11c12 0x16c24540ef838e) (w 0x2392089c4a70122 0x7743f58a970a3a 0x22042b683390c92 0x11c31380a70532))) (q (q (w 0x3244458883110e 0x124434241198016 0x1f7c32585a50cea 0x24c0398b5d1d62) (w 0xeb41d587690f4a 0x80c0ad838905da 0x2841ac8339039e 0x1ce43d8305107a)) (q (w 0x4142a480c11ae9 0x40c04987f90296 0xd6419c8073003a 0x1ce45f887b0142) (w 0x306050817319d5 0xb2408c80c900e5 0x21a039c339008e 0x344c529832708fe))))))) (q (q (q (q (q (q (w 0x292c1c3887119d6 0x11c08c80a10016 0x2db4454408780e6 0xc14324815500b2) (w 0x27e44d188d91496 0x1c94393872912ee 0x21c02ccbb1075e 0x1ce08c835900e6)) (q (w 0x1cc63480591e81 0x16608c83590192 0x33ac00f826f0589 0x23640aa407388aa) (w 0x1c94394897713f2 0x22c445a80879762 0x4641ac805910e6 0x71c05340598192))) (q (q (w 0x11c00588870c4e 0xb2407740a780b2 0x22a42b682668233 0x189c25380911a26) (w 0x31a47a083af027a 0x29c08c80230192 0x2c19c804700b2 0x7847048832814f)) (q (w 0xcc0274137838e 0x9e4501816f094e 0x38408f8045011e 0x71c19c82c9026e) (w 0x29c45886271106 0xce023800b00b2 0x1c54101815b06fd 0x23041d783e30e4a)))) (q (q (q (w 0x16616484771112 0x164047c0931481 0x21e44598119003a 0x222419c80470192) (w 0x347a02cc00b0066 0x1cc45583710126 0x1cb438a876f0142 0xebc45983e30e4a)) (q (w 0x46402c808f1182 0x21e445980470672 0x2c01988890192 0xce01988bd0c4e) (w 0xcc02a80871029 0x2eac40288111006 0x11e19c800b004e 0x924076804505c5))) (q (q (w 0xcc02381c7100a 0x2044313800b004e 0x148a023c00b004e 0x3ce40f180ab01da) (w 0x2b1430181a680ab 0xc3437c80310346 0x3640508f391426 0x11c019833903c6)) (q (w 0x9c4251829e80b3 0xcc00580590b26 0x4544124059808e 0x72039c1e1033e) (w 0x78c05580ed1e6e 0x23e3c585ae810f 0x29e25180a103c6 0x32625180a1011d))))) (q (q (q (q (w 0x36601980a7008d 0x142c2b3871f14f1 0x128c0f189310b5e 0xebc5d887271346) (w 0x21dc44388bf06b2 0x2c02c80d90c4e 0x32202cc0470066 0x2c74240c9838e)) (q (w 0x36208ac0d901c3 0x7543ed40d98c4e 0x128c04780910056 0x11c2cd811501b2) (w 0x11e0198059038e 0x9c40980a70065 0x22f431380470016 0x2c6ee4033808e))) (q (q (w 0x1902023c00b100a 0x80a02cc5c10b76 0x1c9407d87150d32 0x29e1d78bff0e0a) (w 0x3660e38c270435 0x54208ac1e30a41 0x33ac3a4856100f2 0x2cc40ad811988aa)) (q (w 0x54657b86fe8297 0x54e1ab81010505 0x7a0aac163191d 0x7e22c80990302) (w 0x126422882210c6d 0x197c01940998c32 0x168c1038b1282cf 0x14da0bbc48f0c5e)))) (q (q (q (w 0x344c6cb8c530342 0x1da40bb802f159a 0x52c64286070daa 0xce400e803308aa) (w 0x103c225848c82ef 0x6dc27e854d00f2 0x1da436f898b12a6 0x124c3e741998ee6)) (q (w 0x30b420882e90c9e 0x3d4597844b10aa 0x21dc43a881f081a 0xcd40d6419f891e) (w 0x1d42cc8f3300ee 0xdf40cf80f30bee 0x168c247802f196e 0x56c0b1815f0332))) (q (q (w 0x142c766850d16d6 0x21c40d4856d097a 0x21ec439814902ee 0xcc04c8a4b02a2) (w 0x44443b86270496 0x200c0b38339003a 0x1a9438a8ed280eb 0x1b5c0ad8dd281e7)) (q (w 0x205445a814b0232 0xd3c5ff80468233 0x1c5434386bb0e4a 0x365c23c862b0e3a) (w 0xce400e840909ca 0x181c01980990d9a 0xb1c299404788aa 0x9bc08c8047081a)))))) (q (q (q (q (q (w 0xc145258151190a 0x74019809900ea 0x4ea023c33902ce 0x22fc4568843097a) (w 0x220208cc305102a 0x122a09dc883127e 0x123c41486370342 0x52634a85a30c22)) (q (w 0x1c64119894904c9 0xc141c783930cee 0xaec614414b8222 0x9bc14886090d22) (w 0x52402886b30296 0x1d5c3b987bf185a 0x1fc40fb80f50a5e 0x20b445388a51152))) (q (q (w 0xebc20480991496 0xd441aa834f0b1e 0xce400e81110e0a 0x23fc4ad84c280a3) (w 0xc14088813b00a2 0x1afa028c339003a 0x183c304844b0c22 0x1174287874681eb)) (q (w 0x1dbc2a683710b46 0xa7438e81690ec2 0x12f407a826f0726 0x2034623880b075e) (w 0x1344028880f100a 0x741828a4b02a2 0x44409d40518672 0x229c1a5413b900a)))) (q (q (q (w 0x5740ef8019105a 0x1c9446e816102ca 0xebc6008b17092a 0x328c16986110276) (w 0x1442068533084a 0x54400580470232 0x26403a83051496 0xce40b3801d0066)) (q (w 0x14bc1a088e28033 0x221a023c01d0a16 0x6431382410a4a 0x292c0a8800b00ea) (w 0x18bc10340198066 0x344c10a80518c0e 0x1d6050845500fa 0x1fa476681050351))) (q (q (w 0x24c4398339003a 0x292c0a8801900ea 0x1ec203ec0330cbe 0x1fe43ab8357020a) (w 0x22d4049813b829a 0x526182800b1116 0x220405380931aad 0x7403e81490016)) (q (w 0x6403a83390cbe 0x52e0198a4b02a2 0x1fac79b851311c5 0x1174544415d8126) (w 0x168c02c820d186e 0x1e7439287b50a9a 0x1c540b487610ede 0xe4c14e871d0e32))))) (q (q (q (q (w 0x5741d780f504de 0x31c202cc4bd0ada 0x16444180a70126 0x1f418281490296) (w 0xce4005865f003a 0x292c0a8801900ea 0x265c41440598066 0x1afc3b186110d7a)) (q (w 0x27740e6844b0a9a 0x19ac32f8a2d012e 0x221c1d788a91496 0xc142b688770016) (w 0x21dc45888bf1152 0x6402c86270482 0x660198a4b02a2 0x71c5db80d51d79))) (q (q (w 0x1f6022815680b3 0x2c06f405980b2 0x1dd401e8d4681ab 0x213c326813f1b82) (w 0x36a404888870b16 0x4f43138015094e 0x16406a8097038e 0xfc00583390066)) (q (w 0x6402c8e2b0032 0x336200ac00b0672 0x2d440178369016e 0x13f200cc4a30132) (w 0x31cc0a985d10eae 0x33642fb82d31e5e 0x12f40768b670fd2 0x21ac40188710222)))) (q (q (q (w 0x74017800b10ee 0x24e2017c3390cbe 0xf640288810222 0x2d9c65180b919b1) (w 0x74017803d0232 0x71c37f83390cbe 0x2a2c2b384a316a2 0x292c00c80991556)) (q (w 0x4540058033002a 0x221a00cc0150066 0x3d046348627013e 0x90401981510016) (w 0x4ba00cc0191496 0x62017c1c7007e 0xcc00a802f022a 0x661d48d0c802b))) (q (q (w 0xce1ab81050e09 0x1ca01ec0fb037d 0x1ce0dd805983ba 0x364204fc1e307fd) (w 0x287c04140b78dc2 0xb040d840839026 0x3c2035c06b0302 0x188c00e80b99282)) (q (w 0x205406ac6170cc6 0x204c51c820b09fe 0x10440288030672 0x188a06fc00b002a) (w 0x13fc40a86170172 0x204c51c80710a22 0x1c640688050672 0x1860a1806104c5))))))))) (q (q (q (q (q (q (q (q (w 0x205450f83af00bd 0x10c288804500c2 0x20340388023176e 0x201419c88131472) (w 0x164c17082628087 0x119c079405f8286 0x281c39284db0a3e 0x2ec41d784ff108a)) (q (w 0x1f8402f8815143e 0x17e182881301da 0xb8c25a81f11dbd 0x17c076803f038e) (w 0x28e440188050086 0x5402083391026 0xce406a40438016 0x27f40f0896080bf))) (q (q (w 0x3a4438407183ba 0x239c2b3856d091e 0x1c475483bd0173 0xce4310887910e6) (w 0x2e451340718016 0x21cc038801d0f2a 0x2c19c862110f2 0x188402f887b0c92)) (q (w 0xce4439887910d6 0x289a038c00b002a 0xf5c2b38d0d0c8e 0x198c661801d1a06) (w 0x35619c814305c2 0x2451e80591e6d 0x15b43d788810e1a 0x19242888a270ce6)))) (q (q (q (w 0x354331888b003a 0x1cc54b40098672 0x220c44483390012 0x10c038800b002a) (w 0xbbc14b8bae8013 0x257a02cc35900be 0x7740dd81e11c12 0x17c060813a80bf)) (q (w 0xd64182851109fe 0x2ec420c84fe80bf 0x198c00e805f116a 0xd64182833900b2) (w 0x240218071002a 0x358c14b84ac80b3 0x230202fc14305c2 0x1bac3bb4073814e))) (q (q (w 0x7740dd81e109d2 0x16402f80731482 0x10c00a80710012 0x1660eb88828013) (w 0x47c13c825f02dd 0x3bc09b8ebd008a 0x240e382a500b2 0x2602180150016)) (q (w 0x743248d1110e1 0x2ac43d87e9013e 0xce40f1805501da 0x17e43c80090086) (w 0x222c3f58f211101 0x1c654b8889010e 0xfbc4568105016d 0x1c140ad803c80e7))))) (q (q (q (q (w 0xf60f1807307a2 0xf446080330fed 0x2a5c04f801d00e2 0x78c02a80ed0156) (w 0x53c492403d8672 0x3cdc66185151a06 0x50c34483390fd6 0x2c01e805e80ab)) (q (w 0x2406480090086 0x8a454840098086 0x243c27b8e7b1cda 0x25dc4c589f911b2) (w 0x8d201ec7250e52 0x30e43988227056a 0xf42be83e70756 0xd6418285c3097a))) (q (q (w 0x10e22a8c96807b 0xabc489405f82e6 0xebc397870d0d7a 0x21e2da824080e3) (w 0x50c3b58d031985 0x1e7c2b3876f16a6 0x3fc4408e790cb2 0x21ac2e180c30b6a)) (q (w 0x54105800b1046 0x11540b9836c813f 0x222c1408881014f 0x220c331801d013e) (w 0x222443580090672 0x2c00a8041100a 0x1dac54b8054813f 0x166c444833905be)))) (q (q (q (w 0x344420240558946 0x222c324841b1102 0x198c00e80550157 0x21ac4448805013e) (w 0x2c00a80410672 0x3fc1ef887080ab 0x27e00580c30cc6 0x21ec32480b911c9)) (q (w 0x18844398145013e 0xe4a04fc00b10f2 0x190415c86470032 0x25dc38a89f9121e) (w 0x6618286230e4a 0x39e43d0872f05cd 0x198c07f801d1156 0x15406185b50032))) (q (q (w 0x540058009013e 0x37c40640b78672 0x2e600580150082 0x22b2027c4a7009d) (w 0x22ec081803d014e 0xce400e88b5107a 0x13d43d08a36807b 0xf427f870500e2)) (q (w 0xce41ac8663003a 0x2405c8305002a 0x30604e8246807b 0x1e8438a83950035) (w 0x1c1403887250216 0x6e1d7830517fe 0x1acc61c8613162d 0x1dec3be87310c4a)))))) (q (q (q (q (q (w 0x300416a85a28193 0x27e4397876f0f6a 0x89c08b87a10f3e 0x6c1aa83510192) (w 0xccc32c850d0a1e 0x198c00e80a71156 0x20e445c88b31182 0x27c05b80b9007a)) (q (w 0x15400a85c30672 0x7b4151401b8012 0x38fa01ec4a312e6 0x13ac3f4861915be) (w 0xf443d864903ea 0x106c00e8871097a 0xce440186630946 0x2400580150082))) (q (q (w 0x27e02a83590036 0x6606185b50031 0x281a053c35900e5 0x19241d780eb0ace) (w 0x128c20d801d014e 0xd6404f80190cc6 0x15400480150672 0x3b43fb40198036)) (q (w 0xf400e88c10066 0x6443c88130cc6 0x10419c80550036 0x66004800b002a) (w 0x2c06281d710e5 0xce02c88048037 0x1565db89c300c1 0xad41f083a90559)))) (q (q (q (w 0x1b7407f88a5046a 0x229473d87a10e5e 0xcc02a81d701fe 0x8c00480c30b6a) (w 0x2c02080190036 0x20a02ac339002a 0x229202ccbb70882 0x1e846f18641010e)) (q (w 0x75c45a864900e2 0xc14011835900b2 0x2400d80550066 0x2c00a80410032) (w 0x204c0eb88b28037 0x2c00a80410036 0x1e243d2401b8032 0x192402ac6730067))) (q (q (w 0x21c443d850b0ace 0x106c01e89310b5e 0x21e431088030946 0x2c00a80410672) (w 0x6401181c70012 0x1cc01140418036 0x1ebc37b405986b2 0x106c02c864900e2)) (q (w 0x354401180ab06b2 0x2a5c4894059838e 0x159c3c4872501da 0x16bc45582d30a16) (w 0x128c20d82491262 0x354402c88891182 0x71c011801b0082 0x2c00a83390032))))) (q (q (q (q (w 0x25bc2d540098012 0x2432e80148033 0x2c0138a1e8013 0x6e2568cc2802b) (w 0x10625a80450721 0xb6a02cc7c90b19 0x27940c682050072 0x6440b686a1059e)) (q (w 0x80c05081c3031e 0x186004827e8073 0x1c605085030385 0x2c400865f004d) (w 0x14451d40738012 0x14652584551a26 0x193c4a987b5186d 0x43c03d8b8d083a))) (q (q (w 0x265425e856d0212 0x334028885f016a 0x1f34431881b00e6 0x1bfc43483af00fa) (w 0x215c40080270132 0x24430800b10b2 0x365c315868680a3 0x2ffc20484e5069e)) (q (w 0x684308842d0a66 0x1154642860704de 0x1e44ca885f0cbe 0x1bfc43483af00a2) (w 0x215c40080270132 0x292c430800b10b2 0x2405d80090002 0x14632e800904fe)))) (q (q (q (w 0x14401380611001 0x12b2028c0090016 0x2c940f98b5514fa 0x202a030c81300ce) (w 0x20540c38c3b1b92 0x1444169826f00c2 0x3345928b551e6a 0x14433380670486)) (q (w 0x1fec40188051026 0xaca030c00b004e 0x3b466740738946 0xebc0758567140e) (w 0x128c0398815002a 0x20144018061101a 0x14400580271026 0x543308050802b))) (q (q (w 0x185c11e8038802b 0x7ac00a80510a06 0x1860b682ce8073 0x21cc43881e710f5) (w 0x1ac030407390f2 0x14400a85030406 0x11fc25e828e80c3 0x13461d81fd115a)) (q (w 0xb4c049826f1a4e 0xb7411c83771e6a 0x140c68b251aaa 0x284066807300c2) (w 0x292c01c807502b6 0x54281820300d6 0xe6028866700a2 0x8243338c9f1965))))))) (q (q (q (q (q (q (w 0x80c01c84a305a2 0x198400a80510a06 0x56028866500a2 0x203201cc4a3011d) (w 0xb8a01ac03500ce 0x104498884f15be 0x204c40280350946 0x19401f81c700e2)) (q (w 0x2c0138009002a 0x2400a80650cca 0x2400a80650cc2 0x2c0138e9b002b) (w 0x540048ce6806b 0x1460708014809b 0x38fc50383670fe9 0xaa4075850b0ace))) (q (q (w 0xf445f83af0c92 0x22f403388b10946 0x54005862710ee 0x1460288035009a) (w 0x2a9a030cf410029 0x1fd2035cd550946 0x129c3ed84d503ba 0x199c1bb8a4f091e)) (q (w 0x22c445e80050006 0x4a403580150c4e 0x1c601a8051009a 0x22fc53480e717d9) (w 0x122c70f805b1152 0x22f4458851100e2 0x27400a80610c4e 0xc3338377019a)))) (q (q (q (w 0x144026806b000a 0x28443bb404d806a 0x1462cd806701a6 0x3b8441981250cfd) (w 0x3524258405b838e 0x16c25189311606 0xd404b8ee100a2 0xfc0e380150016)) (q (w 0xd6004804d00ca 0xd400486651001 0xc42013c00b004e 0x3fc02e88690ace) (w 0x216400a80c108aa 0x82c01388570016 0x1360048867006a 0xea431f89fb1c19))) (q (q (w 0xab42da86471386 0x159c0618a6104a6 0x61c32c84bd10d2 0x198c066804d10be) (w 0x2c42c85c3002a 0x219c01a820b1036 0x13600488610012 0x134028c6650069)) (q (w 0x21a46c384fe809b 0x24c401e8e3f1142 0x216401380150002 0x13433188570016) (w 0x2e0288009006a 0x24005805110cd 0x2c33280648017 0x339a005c0350012))))) (q (q (q (q (w 0x2c00480150cba 0x1f5422280a28013 0x1a422a805d0b0a 0x9e26c86fe802b) (w 0x2600586610011 0x1faa005c0671065 0x2201ac8811b22 0x292c0ed403d8716)) (q (w 0x22026c00908aa 0xeec0044051861e 0x1761e2800880b7 0x22030c3c30011) (w 0x2954004406b850e 0x1ce0c5800880e3 0x2203ac1890011 0x60c004407b82fa))) (q (q (w 0x20e0bc800880fb 0x22043c1710011 0xefc004408f82fe 0x2660ba80088127) (w 0x2204fc39f0011 0xe9400440a38746 0x2ae1d08008814f 0x2205ac3cb0011)) (q (w 0xf413b40b7874e 0x3061cd80088173 0x2201ec03d12b9 0x2b9400440c39596) (w 0x3265f38008818b 0x22066cce90011 0x283c00440d39a0e 0x37606e800881ab)))) (q (q (q (w 0x2206fccc70011 0x39bc00440e19cca 0x3a6127800881cf 0x22075c25d0011) (w 0x388400440ef9c0a 0x416725800881e7 0x22084c6570011 0x2d2c004410b88e6)) (q (w 0x45e0b58008821f 0x2208cc27d0011 0xa24004411f86e6 0x4be0cb80088253) (w 0x2209bc6790011 0x2484004413b9446 0x5165ef8008827f 0x220a4ccad0011))) (q (q (w 0x2df4004414b84b6 0x54e1508008829f 0x220abc2ab0011 0x5c004402d805a) (w 0x5766218008802f 0x22012c0250011 0x83c004416192d6 0x59e655800882cb)) (q (w 0x220b4ce930011 0x1a6c004416b8b12 0x5be2ca800882db 0x220b8c5970011) (w 0x12c0044173878e 0x2609580088097 0xb2095c1c904f5 0xd640a341758cce)))))) (q (q (q (q (q (w 0x7cc6618a8100f2 0x3cb478382d30256 0x2e005877682ef 0x6dc0ad807902dd) (w 0x12043b541798366 0x4a40858d830256 0x42e0388a570c2e 0x4a67838a1d02ad)) (q (w 0x1a3c338857500d9 0xedc1da89a311b2 0x4bc42287270e52 0x22b4440864906b2) (w 0x1b642f882d1152 0x56c284848302dd 0x112c2a68551096e 0x120c0728a6e8257))) (q (q (w 0x5bc084815d028a 0x18bc24540e580e2 0x257c5478079083e 0x3940ad8099036a) (w 0x1b540bc81010ff2 0x4bc0048725003a 0x1c4306888b06b2 0x5e407d812a81cb)) (q (w 0x1ed400e86df12a6 0x1a3c28585110f7e 0x4ae324856d07fa 0x1b409580e510d1) (w 0x183c30882bb0252 0x42c00f8a4b0c12 0x1340388025034a 0x2014397817a803f)))) (q (q (q (w 0x1a3c09487bf1756 0x287c30786110576 0x1c40128a4b0c12 0x69408588151002) (w 0x694085801f188e 0xea409d401f809a 0x1a1c32380c50d22 0x241a78d570a5e)) (q (w 0x20a430888ad1102 0x5c436b89a300e2 0x22fc208864e8013 0x58c287856d0dde) (w 0x83427e854d02be 0x2425e8d250ab2 0x27243cd8985113a 0x4440b886d70db2))) (q (q (w 0x29ac307844b0cbe 0x54c799400980e2 0x144c09d87e700db 0x15b407a87030752) (w 0x217c0008869097a 0x183c225865f003a 0x1f82062c07114d6 0xea4289813b00da)) (q (w 0x12f402380f50e06 0x244058c47102a 0xaec2258129018a 0x197c414860f003a) (w 0x1c4306801f14d6 0x2602681a50216 0x19c42b8856f0d09 0xed44d188d90d1e))))) (q (q (q (q (w 0x21143938729076e 0x4a436e8883025e 0x192430786110576 0x20c44588a4b0c12) (w 0x22940d2810b116a 0x115a00fc071004a 0x15c42b784290822 0x359c27e815f02c6)) (q (w 0x27244c28d250a9a 0x5c425e86d70db2 0x183c00e844b0222 0x22d400f8a6b0cbe) (w 0x22c44578831114a 0x1c40048861101a 0x2602681a50216 0x71c08c8123176d))) (q (q (w 0x92004c0710012 0x7e038817500ce 0x5d414280e101d1 0x2400f8a4b0012) (w 0x20c04c821e803f 0x24330801e808f 0x26c04a816c8013 0x5ba00fc16f0212)) (q (w 0x14d2026c0090142 0x82409f80711496 0x13403e80a10296 0x9d434540098012) (w 0x1c4084815d0536 0x2f6c1788312809b 0x256026800880db 0x19a46a1819110a5)))) (q (q (q (w 0x292c0048ca50946 0x22a04ac071012a 0x132020c1c70082 0x254251831d1966) (w 0x17946ce404d8012 0x18401e80e70336 0x10433380ed02b6 0x3a404f82a7048a)) (q (w 0x47c142802502da 0xb447898a4b0cc2 0xf6038804d0012 0x1ce03a80730ee9) (w 0x23c03e82d1059d 0xf400f804c8117 0xf402680090116 0x7e2ec848a8013))) (q (q (w 0x4240ae81730f25 0xf60388009051a 0x5da026c3590641 0x26404180eb043e) (w 0x2414a815b02e6 0x96038803d004a 0x2a3a020c041176d 0x46402080450132)) (q (w 0x1c401e8025038e 0x2432e80090cca 0x80c0d580cc804b 0xb3410e403d8142) (w 0x23c03e8009030a 0x8940c2803d004a 0x1994004802502ca 0x144407e40098012)))))))) (q (q (q (q (q (w 0x9600e888910b2 0xf618183510685 0x10630b80b51981 0x116088865f0039) (w 0x10652581510081 0x2403f814f0fb5 0x2b5c180810e80e3 0x22c203ece990462)) (q (w 0xea410086d717f2 0xfcc1fc81b70fea 0x1f41a7833d06ba 0xbe445f86491152) (w 0x1fd4080852a80fb 0x24c1f940839d32 0xbe403e8083069e 0x140445e8dc100e2))) (q (q (w 0x292c0a480090c4e 0x19a4020800919ce 0x162038c0091d36 0x195445440598862) (w 0x12dc11387490ef6 0xcfc4fc8a370c82 0xf9c4ef81470e4a 0x189c41a822f056a)) (q (w 0x19ca03ec3590c92 0x1e942be867100b2 0x281a02cc3590e4a 0x11a42b686ad076e) (w 0xf40b181010056 0x140445481b5036e 0xd6403e804d003a 0x192402c89770daa)))) (q (q (q (w 0x189c41a88b7117e 0xb2c3ba403d8012 0x2afc185805380a6 0xc0400e80fb0fea) (w 0x371c1a3869d0fb6 0xaf415b807f121e 0x1644bb803d00f2 0x37043248359049a)) (q (w 0x22dc45e88bf110e 0x243138bcb106a 0x1c452581490082 0x2467380091d36) (w 0x20e313800880e3 0x123c25184a70261 0x1fc6d487da8117 0x123c01b80a8811f))) (q (q (w 0xde17c863904da 0x14bc1138a590d0d 0x21243e487f50efa 0xd3c01b888711ea) (w 0x93445b8835068a 0x1b5c3cd87db0bf2 0x1b6c36286d91292 0x256004808f036e)) (q (w 0x277c4438381006d 0x1b6c36280950676 0x8a415a8045036e 0x23c6d487db0bf2) (w 0x9bc05340378012 0x23d416c83a9057e 0xd24180810f110e 0x1b6436d89490d72))))) (q (q (q (q (w 0x1f6c01b8045036e 0x22fc6e0808f1b52 0x52402080090106 0x3a6c52580711796) (w 0xde0048ce70012 0x221c77681cb0055 0x10463f86688083 0x292c0a480831b82)) (q (w 0x3a6c01b803f038e 0x9bc0ae40378012 0x22c400987f4808b 0x140445480af15ba) (w 0x22dc41a88bd0cd2 0xdac72481388027 0x1dec3be87430e26 0x22a44ee8559026a))) (q (q (w 0x26141a4822b0086 0x1b5c36c879b1292 0x28b4784874f0222 0x1fc009866b0cbe) (w 0x4431388110fb6 0x144036821305fa 0x2ac06a806b0602 0x241ee805b0146)) (q (w 0x3922008c037062e 0x1f242ac889b0e8a 0x23d445489dd130a 0x1d3c088844f0db2) (w 0x3dc32f8a2d185a 0x88c13585330812 0x221c40888b7106a 0x2f2c297837d0cd6)))) (q (w 0x122a009ca4b0012 0x197c4d9808d185a 0xdf4028832b0426 0x14bc00980ab094e) (w 0x8ac15e87ff0fea 0x22fc4438811045e 0x1ac52580091796 0x27))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14564114486),(3,98967590600839),(4,46),(5,74961887327287846869483654),(6,37783396411922196893810720),(7,657604719695413264),(8,69520355890795633367769120),(9,188591534439060446224323159225177973653253948346523680),(10,9335092953218083242031),(11,16980295873),(12,1139534415280079048),(13,9334953326787167584320),(14,14362787926),(15,128108608487566),(16,130868802688602808906743815),(17,704545),(18,8539508527291192037350170989953055),(19,16980582614),(21,126450683084824),(22,14362796167),(23,16711950369),(25,13909781830883137486935),(26,846816880412603443295143067670),(27,1035927981934231706),(28,15100805262),(30,343042844852964657471535870819360743612430),(31,1761313),(32,8486367051903112847391),(34,12147965995),(35,12147974278),(36,67706967152376935980597281),(37,815239503820300428),(38,299607786041963093164753674254),(39,13288857745),(40,12148170899),(41,2564878374565498211111769907073201910011969638),(42,515019630628820543190589956152),(44,560806112327599522060419846306265794101280),(45,12953559221),(46,16980091061),(47,120410885841042),(48,1548469),(49,9298167925029865488417),(50,12214255649),(51,1035928528602734689),(52,1794187),(55,588028701681274598532916350747432628584480),(57,1035948321221427302),(58,14698111123),(61,1794203),(62,313085367741783047609897824419526400532494),(64,14942074387581001416719),(66,123709756547230),(67,1302683),(68,123709488111776),(69,12987642854858415144976),(71,75264118534448987792203791),(73,1581245),(75,126458199793803),(76,1269907),(83,103366039781530),(88,65288783350142316842197135),(89,1040431580085157911),(90,2072765),(91,11946770586),(92,163830185680906),(93,15100985398),(94,16711950529),(95,299608089085074732766665580558),(96,12684976283),(97,123705729687699),(100,6973688968326947758134),(101,15101288582),(103,70126220951338424229871793),(104,63145469517485573458403514448926679072),(105,139104932954293),(106,12416622746),(108,1121520015159574561),(109,139103053217825),(110,12617703571),(111,120410080772243),(113,8154433776309922652310),(118,1843353),(119,15101034655),(120,871581118744813939484975890464),(121,1581215),(124,8117526762519073603724),(127,2072795),(129,9298276029016866521177),(130,15168258187),(137,1139547060602921105),(138,16711950495),(139,1794248),(142,74961887300266249642098785),(144,1013415479542554655),(153,1117015863091576921),(155,100066229698699),(158,9664471073),(160,16980574381),(161,2072749),(162,100066967896210),(163,19647110820264355939172366),(164,1851565),(166,846827157241300861125963472951),(167,1581201),(170,247615514018890124983089225755),(172,3394610785512998518806),(174,12148097178),(176,16979853471),(179,15100797078),(180,12953452704),(181,16980435137),(182,100617327558790),(185,1491117),(201,1008905832937685025),(202,127243907022870158676254742),(204,874013476387028890214644047894),(222,123708011446417),(250,4612231001816558919705),(255,139103321661585),(262,24830951459),(264,94018043199622),(275,23757373539),(283,1042420474522283079211585822742),(287,205),(292,15100936352),(296,8539508527291192037298493272285206),(304,14698078355),(309,7084346955458032042031),(313,15101296785),(325,13959880839),(329,1121502422705283248),(337,9335169508366716370991),(342,9335169521011100450863),(370,1346594981489491974),(371,6490997545790337014708385528274976),(378,67706930105748257946779681),(388,123709823656089),(389,14429593735),(409,9298276029017134923869),(440,12987070831177367224352),(454,15570837649),(462,981890277923102751),(493,67706930159792552986853409),(509,864778000075456545),(512,11806208971389616201745),(513,29319808824933322819051542),(525,15503991003),(544,15503941777),(547,127004197191710),(548,36573843362474465589395478),(590,11437526309087280939033),(600,1035939524524425263),(613,14228316295),(629,71334297747797115429912608),(656,16711950496),(663,136903761952921),(684,1540281106246066198),(686,12987070831177367224400),(732,1859799),(751,1823976541990764550),(785,11807055684404653776928),(812,252569087859954016349906550816),(833,1139547606466412574),(843,9335156010214433161424),(846,2398324453952576544793),(865,3318025),(874,3383583),(878,9150593972441799458873),(879,3547423),(886,2535548817784198423395765091368994),(890,3383599),(895,16980582604),(902,3547447),(913,864777999537676319),(919,3547457),(921,26297162157928485549760538),(923,16980394186),(935,10551929453568162258958),(946,19647258394216945615552526),(951,3514721),(954,1035908187906162790),(960,9150593986729276547159),(973,3416435),(981,4464634531228745654297),(985,13758505102),(992,1736913),(997,27808651550416138681237526),(1023,2398324453952106733582),(1061,8486511163792654278743),(1064,16980320460),(1066,3394610784962370650134),(1087,123707340349587),(1101,26297162157928485549760526),(1102,203424282624101),(1124,1008911871862104089),(1125,9150621011629736509529),(1126,19647258389713345988214801),(1128,1008911880251703329),(1132,3449209),(1134,9298167939323516395550),(1137,29319845736440270485192726),(1138,36574286124867380446691360),(1143,1013410532143874201),(1144,36574286084320138245832736),(1149,11179118752074287013902),(1155,8486371557154893905944),(1159,11437526296992653131814),(1160,129757875871889),(1169,88520954478656),(1176,15101264032),(1177,87971601793169),(1188,3449143),(1189,160949132097927575430135726094),(1193,3383643),(1211,3383607),(1214,2629943),(1215,1445686270402805782),(1218,3449175),(1221,3383639),(1225,7896026205551691227270),(1231,9150593984536427307062),(1233,3416445),(1249,15503532177),(1252,3416411),(1256,1558296054712688666),(1258,74961665921321318558793817),(1262,1035947767908458579),(1272,127007552839815),(1274,11806208971939372072977),(1295,1135043456143368222),(1296,10671562899),(1302,8053899350),(1303,16710942806),(1312,1116976274834137143),(1317,1884387),(1320,15167873163),(1321,14698463374),(1323,16980394154),(1334,1859767),(1340,71334297747781722267123744),(1343,129757875929289),(1344,819754099772031030),(1346,15101288608),(1355,1116998272919207993),(1356,91819892490375),(1368,13872514559909296537625),(1372,15101149382),(1375,1187979),(1377,9298140877039728304144),(1379,87421510402183),(1383,6715263390866586460175),(1397,12765709902292852490266),(1411,26599578134303431016497166),(1416,118208171556999),(1427,12953493657),(1430,127008291012743),(1432,10551929453568162258970),(1433,871585958027008451779867836448),(1459,15101305032),(1461,27808651527870649867649046),(1472,12618117929806504124441),(1488,9150593972440189042721),(1493,9150449851754554531870),(1494,15100747921),(1499,1008911880251637793),(1503,106115489857681),(1507,15839338695),(1509,1851597),(1522,11806208971389213605905),(1552,10671571089),(1554,1417361),(1577,1049453075944235176),(1585,299610809168213914324107051039),(1586,118211459817607),(1589,13557637318),(1595,98416425255046),(1599,136902151053472),(1600,118208238706835),(1614,8486322015906839584791),(1619,12617969311018801094687),(1639,9150296712868308394014),(1642,8043492068451037167649),(1650,1134986279055695888),(1651,126456051449903),(1653,14698102926),(1657,15503802569),(1670,16980541628),(1672,4464634533428104454169),(1673,14698545294),(1683,1117015867252736089),(1692,124527033810824856198184985),(1706,13490184327),(1713,1116991675178483832),(1715,103371422700298189270614038),(1718,124258841346225),(1727,1013424279059439769),(1735,9150296712869919252510),(1741,123708548587673),(1748,16711491729),(1754,1008905284121591904),(1760,1035926881885814886),(1762,15570698385),(1763,11437373169657520111647),(1779,10551749296938616569873),(1796,87971601784979),(1798,792356585258722879859044245536),(1802,14765744275),(1807,14698545287),(1824,139103724503209),(1826,215421213946507966182341214239),(1827,16980082864),(1855,15839133841),(1868,12953395353),(1869,126454440779806),(1886,1008911879848984609),(1891,87421510402187),(1893,10738720907),(1903,74961702814824861019668632),(1905,96723215973969593341706272),(1915,1558357077608030234),(1922,16980181180),(1929,1581239),(1936,37783396384898398025883670),(1941,1139505274328907806),(1947,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2518805 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2152021c8fb057d 0x22c4207844b0ada 0x129c5d6848b0912 0x1fc67587db1152) (w 0x28bc088804300f2 0x22fc004869d0fea 0x4e009815c8087 0xea451781110ec9)) (q (w 0x2402182bd0026 0x444438811006e 0x88c62984848027 0x10c301815c8087) (w 0xb4c2538dc51cfe 0x4c00482d90fb6 0x1140088887006e 0x185c0694013806e))) (q (q (w 0xafa009c0370026 0xf9c39286f500fa 0x3194029404386b2 0xc0407d801d157e) (w 0x371c3ed808b0fea 0x33ac34e890f068e 0x204403c82bd00fe 0x1dbc39289770012)) (q (w 0x1161ac83e70e5a 0x43402b82e50171 0x51c0218217020e 0x1b54022803d036e) (w 0x241f387251796 0xd6440888351496 0x444438013117a 0xadc01e4043917e)))) (q (q (q (w 0x2044004804305ae 0x4c45e8011110e 0x191c25984ea807b 0x391c6868f0504d6) (w 0xf402e8a570c2e 0x221c00988bd06b2 0xdc1118a4b0012 0x4600486270022)) (q (w 0x339a009c05b0525 0xfd2008c0090022 0x10201ec05b01aa 0x3a6c00480438c4e) (w 0x440e3803d0012 0x35b470f4011806e 0x22c201bc07308aa 0x22a44e8856d017a))) (q (q (w 0x1b5c00989c9006e 0x292c2798b310cd2 0x3441b8401382b6 0x1da436b89a30ada) (w 0x7ec45840378daa 0x22a445f88b7006e 0x40448387da806f 0x2401b81b31bce)) (q (w 0x15b446588e4806f 0xfd4458834f06f2 0x1ec45480370112 0x74516865f0c92) (w 0x56c40888bf0026 0x24313805b0022 0xfca009c00919ce 0xbe463f8381031e))))) (q (q (q (q (w 0xfdc03d8036807b 0xf445e82f902b6 0x22f432480931022 0x21946e088bf007a) (w 0x292c00981490022 0x2742009c0090c4e 0x22a41b8850f0dda 0x2f94466807b0056)) (q (w 0x20d40ad80090802 0x272444388bf116e 0x1b543b487250dae 0x1ffc15a8346806f) (w 0x35c058403d86ae 0x11604687751326 0x344c2448ef71151 0x1fd4297837d008a))) (q (q (w 0xdc3ed84a7007a 0x221c528801d193a 0x1b5c4e48a4b1796 0x56c0da86d91292) (w 0xf600980090022 0x1924026822b00b1 0x2400e803d117a 0x221c45f88b7106a)) (q (w 0x56c0da86d50026 0x9541f3403d8022 0x19241ac867100b2 0x1c9401e865f117a) (w 0x6d436c86d511b2 0x221c45f88b7106a 0xf6008815b0026 0x11a022c9dd0e65)))) (q (q (q (w 0x103c022801d0616 0x1f6c2538d130916 0x2401e807900fe 0x16201ec01102b6) (w 0xdc3ed40458c92 0x22f432f8da9003a 0x20d40da86d5008a 0x56c44388bf116e)) (q (w 0x4040154037849a 0x22a422581b315d6 0x344c24486d512a6 0x1f6c45e84a7008a) (w 0xdc03c807f011e 0x221c01e8dc1049a 0x4c41a88b7117e 0x56c0048a4b0292))) (q (q (w 0x3a6c00486270022 0x4e0048ce70012 0x38c06e828b0961 0x10343e08669178e) (w 0x11ac27786ff10a2 0x1cdc06086a30d3e 0x292c0048a570c2e 0x363a009c0130022)) (q (w 0x128c1518a79175a 0x198c40480f1101a 0x185c0b588050012 0x2eac311872d0ede) (w 0x20140a186831e56 0x5201bc01302d6 0x19740094015965a 0x1163318012807b)))))) (q (q (q (q (q (w 0x11e25181ff0545 0x145428887eb1106 0x6a026c8890012 0x1fc3e889c31222) (w 0x220425e804d160e 0x240a1861701fe 0x44401e801302d6 0x6e01b8045003a)) (q (w 0x1b54392862305cd 0x3b8a026c16b0e9e 0xaf415b834712fa 0x194c68640539482) (w 0x24446b1840d00ba 0x185c3ee87b31386 0xd644bf862280af 0x1e403f82bd00ae))) (q (q (w 0x44400d8143009a 0xdc01e8045003a 0x2a0200dc0130012 0xde7208e4700ba) (w 0x267c68684a30d2d 0x21643b28b070752 0x136331801d02d6 0x19642b380c90d45)) (q (w 0x7440d8861133e 0x134059804700af 0x217c01b84bd05a6 0x2430b80ff0282) (w 0xf4400816b0b86 0x40098663003a 0x6402b40378036 0x217c30b84a71222)))) (q (q (q (w 0xdc03c8acf002a 0x4400803d0cc6 0x4c2e180090036 0x6628a80be802b) (w 0x6e1848d9b16cd 0x2dac2a681550b45 0x230201bc56d0a1a 0xf64458103032a)) (q (w 0x11e22a8cf3022d 0xdc44186dd1295 0x1e0425e889b0852 0x1b543b489c9007a) (w 0x94436b879b113a 0x743a786d90222 0x22244918034807b 0x252c0768a40806b))) (q (q (w 0xf42cd8931006a 0x197402382510a16 0x4443a786d9130a 0x540048045003a) (w 0x11c00940358026 0x22d463188c0807b 0x34444404d9116 0x15e41188811106)) (q (w 0x1664528c631155 0x122c225840f0f95 0x1e40cc808b0912 0xd64722405b80fe) (w 0x16425e805b0666 0x136088804d00ae 0x14a02cc1f90fa1 0x13401c805901da))))) (q (q (q (q (w 0x74088865d007a 0x1fc15e82b7008a 0x54004803500f2 0x40c2ac40358026) (w 0x12f401b4039915a 0x1b5c4e4850f0f02 0x19ba01bc6d50ed2 0x1924339806f04b2)) (q (w 0xdc2ac85a11156 0x1b644c288d90dbe 0x275201bc6d50ed2 0x4cc74c8b2702e6) (w 0x227401c80371ace 0x19742e18009007a 0x1b5c3cd80150222 0x743a786d9130a))) (q (q (w 0xde01a80130cc6 0x6645580190fe1 0x156428581fb1261 0x128c0428d7f0032) (w 0x1d3c36c8985006e 0x74088823f0cba 0x6601a80130cc6 0x10842538075001d)) (q (w 0x1a45298d1319d6 0xde0a787de801f 0x7e253801f0719 0x1f1c01b800d0fb1) (w 0x1f0a01bc7dd0fae 0xdc3d584a31afe 0x1f5c3ee8ce5097a 0x1e403f800f003e)))) (q (q (q (w 0x198c11f801d0032 0x4c00480350cba 0x34223400f802a 0x5440a87fb101a) (w 0x202c02288090026 0x1f8200cc00f007a 0x287c4098d1101da 0x11440480190cba)) (q (w 0x4c00a803d1016 0x1974433400f801e 0x2184023885f001a 0x198c00e88691036) (w 0x4c00a800f0176 0x32007c665001b 0x116408240138cc2 0x66333800c802b))) (q (q (w 0x2e0200fc0571115 0x27740158d391316 0x19c45884a30196 0x3c45e8887113e) (w 0x2431380131e26 0x360068019005a 0x34004800f1d35 0x5a40c98048801b)) (q (w 0x2eda007c1c7029e 0xab2009c00d0882 0x10bc2ae4019816a 0x95c36e803b0a22) (w 0x177c11780211b8e 0x18fc113877b0d86 0x1c343cd8769041a 0x13f43ab87511316))))))) (q (q (q (q (q (q (w 0x863248111097a 0x29c05686030c6d 0x36d4030804b00a2 0x122c04c8c251386) (w 0x1532015c4a7090a 0x74c2b680250ebe 0x71c242844b0056 0xe7425e84a7007e)) (q (w 0x58c01040258046 0x89c3bd80810372 0x1b7c3cd820d0c7e 0x103c27e87570ea2) (w 0x640318649004a 0x44455f83db018e 0x2324052800900ca 0x2e8425389f10b86))) (q (q (w 0x12f439188d10cba 0x340118013073a 0x3400480430cca 0x433280408043) (w 0x1d7c4c28ca70c4e 0x2ae425e844b0a9a 0x159c2bf8437073a 0x3642d78edf0a16)) (q (w 0x129c01081211262 0xfc0e380090e46 0x33a000c00d0046 0x3c4c6798a7f0bfe) (w 0x2d9c22184370492 0x71c49884a30b5e 0x840ad80108043 0x15fc0768cd502b2)))) (q (q (q (w 0x16bc088850b0ace 0x1942518931037a 0x71c0008f13001e 0x152000c00d0046) (w 0x202c00c8a1f11ba 0x14442538bab0026 0x2edc004865d1026 0x4406800d0046)) (q (w 0x40048e9b0cca 0x1f846678ab0801f 0x36c40a80331026 0x363c25a82730ace) (w 0x1484076880b07f6 0x71c402800f150a 0x3e000800d0046 0x203409e8093177d))) (q (q (w 0x40178011838e 0x42009c00f001a 0x34000800f0036 0x202c20d88108037) (w 0x6c3f08d110c4e 0x440098813143e 0x3c789801700ca 0x3401f80230002)) (q (w 0x8440a240018012 0x2e332800a801b 0x3600081370019 0x385406f819d037d) (w 0xa8a007c26108aa 0x44c0e287370902 0x4633181270b72 0x25a009c0b51e09))))) (q (q (q (q (w 0x4b4092800b0cca 0x8da00bc0010cc2 0x6e07d811b1a4e 0x15b447281dd0265) (w 0x22f445f83590c92 0x22a443288871162 0x3c64080110cc6 0x189c000800d0cbe)) (q (w 0x6400440118012 0x53443440198cba 0x23c439286491316 0xccc56182d913ea) (w 0x1f7424e87c28043 0x3b8c4fa82b50f9a 0x16843b9872f0e1a 0x28846938a970042))) (q (q (w 0x8600e801f1842 0x12f40fa8a210fe5 0x218445288b3116a 0x432e80190042) (w 0x19a200cc01d0012 0x28844254021804e 0x8445f856d0cb2 0x6445488351162)) (q (w 0x189c000800d001e 0x46008801d0012 0x3c332811d1161 0x5c3308ec70016) (w 0x4400486270002 0x1db400d885e8017 0x46c07d8b3311c6 0x12f4224400f803a)))) (q (q (q (w 0x159c00788a51166 0x17d4003806101f2 0x4cc54b801f0bd2 0x3ec54c865d0bce) (w 0x123c588802d003a 0xc03b811b0516 0x2b1c018804f0816 0x22c420187f48007)) (q (w 0x4c30280031152 0x123c0a2805f02e6 0xc4145801d091a 0xb407d84cb0236) (w 0x355404e8ac71622 0x189c000800b000a 0xe00080870012 0x24475e8a2105e9))) (q (q (w 0x3b2c0df81c10052 0x40018087038e 0x2001c00101e6 0x84405b400581e6) (w 0x7b4499400782da 0x220479088888017 0x2a5c3f5888b1e6e 0x24c42858250801f)) (q (w 0x740078e0d0e52 0x2ec64083a901f6 0x5840b381150196 0x2400681e301de) (w 0x2600080030016 0x1a005ca6d0029 0x4004800b10fe 0x128c14540078006)))))) (q (q (w 0xc0008007158e 0x6fc08d800c800f 0x1c06188ef03d2 0xa003c0030002) (w 0x18c2004c001022a 0x10dc2218c6b0c06 0x2425189311dbe 0x31dc05b82111c12)) (q (w 0xa401f80031d96 0x1c0e381bf0382 0x40438001000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h78 h95 h97 h103 h111 h114 h117 h120 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2518805 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3964,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z822,(R u34 (R u1 Z1669 1) 34),(R u117 Z2733 117)⟩,⟨⟨Z314,Z4069,Z314,Z314⟩,Z1063,(R u103 Z1988 103),(R u123 Z3107 123)⟩,⟨Z518,Z1235,(R u123 Z2210 123),Z3559⟩,⟨Z657,Z1438,Z2361,Z3794⟩⟩,⟨⟨⟨Z113,Z3986,Z113,Z113⟩,(R u82 Z906 82),(R u103 Z1791 103),(R u120 Z2793 120)⟩,⟨⟨(R u103 Z346 103),Z4122,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u82 Z1114 82),(R u103 Z2044 103),(R (R Z3226 u125 125) u128 128)⟩,⟨Z546,(R u18 Z1299 18),Z2247,Z3602⟩,⟨(R u78 Z715 78),(R (R Z1496 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3841⟩⟩,⟨⟨⟨Z176,Z4017,Z176,Z176⟩,Z960,(R u98 Z1838 98),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z403,Z4167,Z403,Z403⟩,Z1156,Z2086,Z3349⟩,⟨Z593,(R Z1362 u31 31),Z2270,Z3644⟩,⟨(R (R Z774 u95 95) u111 111),Z1530,(R u34 (R u18 Z2561 18) 34),Z3881⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4041,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1000 82),(R u34 Z1911 34),(R u127 (R u123 Z3051 123) 127)⟩,⟨(R u65 Z449 65),Z1210,(R u98 Z2145 98),Z3488⟩,⟨Z632,Z1407,(R (R Z2326 u111 111) u125 125),Z3739⟩,⟨(R u78 Z806 78),(R (R Z1628 u31 31) u64 64),(R u123 Z2635 123),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3970,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),(R (R (R u117 Z2748 117) u119 119) u125 125)⟩,⟨⟨Z331,Z4077,Z331,Z331⟩,Z1070,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3177⟩,⟨Z525,Z1256,(R Z2218 u111 111),Z3575⟩,⟨Z663,Z1444,(R u78 Z2365 78),Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3995,(R u65 Z125 65),(R u65 Z125 65)⟩,Z917,(R u34 Z1801 34),(R (R u55 (R (R Z2829 u39 39) u53 53) 55) u56 56)⟩,⟨⟨Z378,Z4127,Z378,Z378⟩,(R u82 Z1121 82),(R u120 Z2051 120),Z3318⟩,⟨Z555,(R u82 Z1319 82),Z2254,Z3616⟩,⟨(R u78 Z720 78),Z1500,Z2479,Z3860⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4023,(R Z190 u66 66),(R Z190 u66 66)⟩,Z966,Z1850,(R u57 Z2966 57)⟩,⟨(R u1 Z411 1),(R (R Z1177 u95 95) u119 119),(R (R Z2111 u97 97) u121 121),Z3417⟩,⟨Z599,(R (R Z1367 u31 31) u59 59),Z2283,Z3670⟩,⟨Z782,Z1535,(R u55 Z2600 55),Z3899⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4049,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1011 82),(R u98 Z1932 98),(R u123 (R Z3068 u121 121) 123)⟩,⟨(R (R Z484 u2 2) u14 14),(R u120 Z1215 120),(R u98 Z2154 98),Z3495⟩,⟨Z638,Z1418,Z2330,Z3758⟩,⟨Z810,Z1643,Z2647,Z3924⟩⟩⟩,⟨⟨⟨⟨Z88,Z3975,Z88,Z88⟩,(R u82 (R u65 Z862 65) 82),Z1766,Z2753⟩,⟨⟨(R u103 Z335 103),Z4085,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u18 Z1083 18),Z2026,(R (R Z3199 u61 61) u64 64)⟩,⟨Z531,Z1273,Z2229,Z3585⟩,⟨(R u78 Z701 78),Z1455,(R u78 Z2370 78),Z3821⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3999,(R u65 Z129 65),(R u65 Z129 65)⟩,Z935,(R u34 Z1813 34),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨Z384,Z4135,Z384,Z384⟩,(R u55 Z1133 55),Z2055,Z3327⟩,⟨Z560,(R u82 Z1328 82),Z2258,Z3620⟩,⟨Z724,Z1507,(R (R Z2486 u111 111) u128 128),Z3866⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4028,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z972 18),(R u117 (R u103 Z1881 103) 117),Z3004⟩,⟨(R u1 Z424 1),(R (R Z1181 u95 95) u119 119),Z2117,Z3439⟩,⟨Z613,Z1395,(R (R Z2300 u47 47) u61 61),Z3718⟩,⟨Z786,(R u78 Z1540 78),(R u55 Z2613 55),Z3903⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4055,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1025,(R u98 Z1942 98),(R (R Z3093 u59 59) u64 64)⟩,⟨(R u78 Z492 78),Z1222,Z2166,Z3524⟩,⟨(R u78 Z647 78),Z1425,Z2337,Z3763⟩,⟨(R u78 Z814 78),(R Z1653 u95 95),(R u120 Z2678 120),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3982,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R Z900 u2 2) 18),(R u103 Z1779 103),(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨(R u103 Z342 103),Z4114,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u82 Z1103 82),(R u120 (R u103 Z2040 103) 120),Z3221⟩,⟨Z542,(R u18 Z1290 18),Z2239,Z3593⟩,⟨(R u78 Z705 78),(R (R Z1473 u31 31) u61 61),Z2376,Z3833⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,Z949,(R u98 Z1828 98),(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩,⟨⟨Z395,Z4149,Z395,Z395⟩,(R u55 Z1142 55),(R u57 Z2067 57),Z3335⟩,⟨Z575,Z1341,Z2266,Z3637⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1525 u14 14),(R (R (R Z2538 u97 97) u114 114) u121 121),Z3875⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4035,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z985 18),(R u117 (R u103 Z1894 103) 117),(R (R Z3015 u114 114) u121 121)⟩,⟨(R u65 Z440 65),Z1190,(R u34 Z2126 34),Z3463⟩,⟨Z617,Z1401,Z2320,Z3730⟩,⟨Z796,(R u78 Z1546 78),(R u123 Z2628 123),Z3909⟩⟩,⟨⟨⟨Z300,Z4063,Z300,Z300⟩,Z1051,(R u98 Z1949 98),(R u123 Z3100 123)⟩,⟨(R u78 Z504 78),(R u120 Z1226 120),(R (R Z2193 u47 47) u59 59),Z3540⟩,⟨(R u78 Z652 78),Z1432,Z2356,Z3769⟩,⟨(R u78 Z818 78),(R (R Z1657 u95 95) u128 128),(R u120 Z2691 120),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3965,(R u65 Z24 65),(R u65 Z24 65)⟩,Z823,(R u34 Z1719 34),(R u117 Z2736 117)⟩,⟨⟨Z317,Z4070,Z317,Z317⟩,(R u117 Z1064 117),(R u103 Z1997 103),Z3111⟩,⟨Z519,(R u57 Z1239 57),Z2211,Z3561⟩,⟨Z658,Z1439,(R u78 Z2362 78),Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3987,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z907 82),(R Z1796 u97 97),(R u120 Z2794 120)⟩,⟨⟨Z347,Z4123,Z347,Z347⟩,(R u82 Z1115 82),(R u120 (R u103 Z2045 103) 120),(R (R Z3227 u125 125) u128 128)⟩,⟨Z547,(R u18 Z1303 18),Z2250,Z3613⟩,⟨(R u78 Z716 78),(R (R Z1497 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3854⟩⟩,⟨⟨⟨Z184,Z4018,Z184,Z184⟩,Z961,(R u98 Z1839 98),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨Z404,Z1158,Z2091,Z3357⟩,⟨Z594,(R (R Z1363 u31 31) u59 59),Z2271,Z3649⟩,⟨(R (R Z775 u95 95) u111 111),(R u78 Z1532 78),Z2594,Z3895⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4042,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1007 82),(R u34 Z1916 34),(R u127 (R u123 Z3061 123) 127)⟩,⟨(R u65 Z450 65),Z1211,(R u98 Z2148 98),Z3489⟩,⟨Z633,Z1411,(R Z2327 u125 125),Z3741⟩,⟨(R u78 Z807 78),(R (R Z1629 u31 31) u64 64),Z2636,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3971,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),(R (R u117 Z2749 117) u119 119)⟩,⟨⟨Z332,Z4078,Z332,Z332⟩,Z1076,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3195⟩,⟨Z528,Z1262,Z2223,Z3578⟩,⟨Z664,Z1447,Z2367,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3996,(R u65 Z126 65),(R u65 Z126 65)⟩,Z922,(R u34 Z1810 34),(R u120 Z2897 120)⟩,⟨⟨Z380,Z4131,Z380,Z380⟩,Z1126,Z2052,Z3321⟩,⟨Z556,(R u82 Z1322 82),Z2255,Z3617⟩,⟨(R u78 Z721 78),Z1501,(R (R Z2482 u111 111) u128 128),Z3861⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4024,(R Z191 u66 66),(R Z191 u66 66)⟩,Z967,Z1852,(R u57 Z2968 57)⟩,⟨(R u1 Z414 1),(R Z1178 u119 119),(R (R Z2114 u97 97) u121 121),Z3432⟩,⟨Z605,(R u123 Z1376 123),Z2285,Z3690⟩,⟨Z783,(R u78 Z1536 78),(R u55 Z2601 55),Z3900⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4050,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1012 82),(R u98 Z1936 98),Z3071⟩,⟨(R u78 Z486 78),Z1216,(R u98 Z2157 98),Z3496⟩,⟨(R Z643 u14 14),Z1420,Z2331,Z3759⟩,⟨Z811,Z1644,Z2655,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3979,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z864 65) 82),(R Z1769 u39 39),Z2773⟩,⟨⟨(R u103 Z336 103),Z4091,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u18 Z1087 18),Z2029,(R (R Z3200 u61 61) u64 64)⟩,⟨Z532,(R Z1285 u121 121),Z2230,Z3587⟩,⟨(R u78 Z702 78),(R (R Z1469 u31 31) u61 61),(R u78 Z2371 78),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,Z937,(R u34 Z1815 34),(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩,⟨⟨Z385,Z4139,Z385,Z385⟩,Z1135,(R u120 Z2056 120),Z3328⟩,⟨Z562,(R u82 Z1329 82),Z2261,Z3632⟩,⟨(R (R Z747 u31 31) u47 47),Z1509,(R Z2487 u128 128),Z3868⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4032,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z981 18),(R u117 Z1886 117),Z3010⟩,⟨(R u1 Z426 1),Z1182,(R u34 Z2119 34),Z3445⟩,⟨Z614,Z1398,(R (R Z2302 u47 47) u61 61),Z3719⟩,⟨Z787,Z1541,(R u123 Z2622 123),Z3904⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4056,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1037,(R u98 Z1943 98),(R (R Z3094 u59 59) u64 64)⟩,⟨(R u78 Z497 78),(R u120 Z1223 120),Z2170,Z3525⟩,⟨(R u78 Z648 78),Z1426,Z2341,Z3764⟩,⟨(R u78 Z815 78),(R (R Z1654 u95 95) u128 128),(R u120 Z2679 120),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3983,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z901 82),Z1781,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨Z343,Z4115,Z343,Z343⟩,(R u82 Z1107 82),(R u103 Z2041 103),Z3223⟩,⟨Z543,(R u18 Z1293 18),Z2240,Z3594⟩,⟨(R u78 Z706 78),Z1481,Z2435,Z3835⟩⟩,⟨⟨⟨(R Z167 u2 2),Z4014,(R Z167 u2 2),(R Z167 u2 2)⟩,Z950,(R u98 Z1829 98),(R u57 Z2921 57)⟩,⟨⟨Z399,Z4151,Z399,Z399⟩,(R u55 Z1145 55),(R u57 Z2070 57),Z3337⟩,⟨Z584,Z1343,Z2267,Z3639⟩,⟨Z761,Z1527,(R u34 (R u18 Z2551 18) 34),Z3876⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4036,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z997 82),(R u117 Z1898 117),(R (R Z3016 u114 114) u121 121)⟩,⟨(R u65 Z443 65),Z1196,(R u34 Z2128 34),Z3464⟩,⟨Z618,Z1403,(R (R Z2323 u111 111) u125 125),Z3733⟩,⟨Z797,Z1548,(R u123 Z2629 123),Z3912⟩⟩,⟨⟨⟨Z302,Z4064,Z302,Z302⟩,(R u117 Z1053 117),(R u98 Z1950 98),(R u123 Z3101 123)⟩,⟨Z512,(R u120 Z1227 120),(R (R Z2195 u47 47) u59 59),Z3543⟩,⟨(R u78 Z653 78),Z1433,Z2357,Z3773⟩,⟨(R u78 Z819 78),(R u34 (R u1 Z1663 1) 34),(R u120 Z2692 120),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,Z830,(R u34 (R Z1729 u2 2) 34),(R u117 Z2745 117)⟩,⟨⟨Z328,Z4071,Z328,Z328⟩,(R u117 Z1065 117),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3113⟩,⟨Z522,(R u57 Z1248 57),(R u123 Z2212 123),Z3572⟩,⟨Z659,Z1440,Z2363,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3988,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z910 82),Z1799,Z2799⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,(R u82 Z1119 82),(R u103 Z2046 103),(R Z3229 u128 128)⟩,⟨Z550,(R u18 Z1306 18),Z2252,Z3614⟩,⟨(R u78 Z718 78),(R Z1498 u125 125),(R (R Z2460 u47 47) u64 64),Z3858⟩⟩,⟨⟨⟨Z185,Z4019,Z185,Z185⟩,Z962,(R u98 Z1840 98),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨Z405,Z1161,Z2094,Z3395⟩,⟨Z595,(R (R Z1364 u31 31) u59 59),Z2273,Z3651⟩,⟨(R (R Z776 u95 95) u111 111),Z1533,(R u55 Z2595 55),Z3897⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1008 82),(R u34 Z1917 34),(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u65 Z452 65),(R u120 Z1212 120),(R u98 Z2151 98),Z3491⟩,⟨Z634,Z1412,(R (R Z2328 u111 111) u125 125),Z3745⟩,⟨Z808,(R (R Z1630 u31 31) u64 64),(R u123 Z2640 123),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z840 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩,⟨⟨(R u103 Z333 103),Z4081,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u18 Z1077 18),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3196⟩,⟨Z529,Z1264,Z2224,Z3579⟩,⟨Z670,Z1452,(R u78 Z2368 78),Z3818⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3997,(R u65 Z127 65),(R u65 Z127 65)⟩,Z926,(R u34 Z1811 34),(R u120 Z2898 120)⟩,⟨⟨Z382,Z4132,Z382,Z382⟩,Z1129,(R u120 Z2053 120),Z3323⟩,⟨Z557,(R u82 Z1323 82),Z2256,Z3618⟩,⟨(R u78 Z722 78),Z1502,(R (R Z2484 u111 111) u128 128),Z3863⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4025,(R Z193 u66 66),(R Z193 u66 66)⟩,Z970,(R (R Z1875 u39 39) u53 53),(R u57 Z2972 57)⟩,⟨(R u1 Z417 1),(R (R Z1179 u95 95) u119 119),(R (R Z2115 u97 97) u121 121),Z3434⟩,⟨Z607,(R Z1388 u95 95),(R (R Z2297 u47 47) u61 61),Z3697⟩,⟨Z784,(R u78 Z1538 78),(R u55 Z2606 55),Z3901⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4051,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1021,(R u98 Z1937 98),Z3087⟩,⟨Z489,(R u120 Z1217 120),(R u98 Z2158 98),Z3505⟩,⟨(R u78 Z645 78),Z1421,Z2332,Z3760⟩,⟨Z812,Z1646,Z2656,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3980,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z866 65) 82),(R u103 Z1777 103),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z340,Z4099,Z340,Z340⟩,(R u18 Z1089 18),(R (R Z2034 u39 39) u56 56),(R (R Z3201 u61 61) u64 64)⟩,⟨Z539,(R Z1286 u121 121),Z2233,Z3589⟩,⟨(R u78 Z703 78),(R (R Z1470 u31 31) u61 61),(R u78 Z2374 78),Z3825⟩⟩,⟨⟨⟨Z139,Z4005,Z139,Z139⟩,Z940,(R u98 Z1826 98),(R u120 (R Z2908 u119 119) 120)⟩,⟨⟨Z386,Z4140,Z386,Z386⟩,(R u55 Z1136 55),(R u120 Z2057 120),Z3331⟩,⟨Z564,(R u82 Z1332 82),Z2262,Z3633⟩,⟨(R (R Z748 u31 31) u47 47),Z1513,Z2488,Z3873⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4033,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z983 18),(R u117 (R u103 Z1892 103) 117),(R (R Z3012 u114 114) u121 121)⟩,⟨(R u65 Z434 65),Z1184,(R u34 Z2122 34),Z3460⟩,⟨Z615,Z1399,Z2307,Z3722⟩,⟨Z794,(R u78 Z1542 78),Z2623,Z3907⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4057,(R u78 Z293 78),(R u78 Z293 78)⟩,(R Z1046 u53 53),(R u98 Z1944 98),(R (R Z3096 u59 59) u64 64)⟩,⟨(R u78 Z498 78),(R u120 Z1224 120),Z2174,Z3536⟩,⟨(R u78 Z650 78),Z1427,Z2343,Z3765⟩,⟨(R u78 Z816 78),(R (R Z1655 u95 95) u128 128),(R u120 Z2680 120),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3984,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z902 82),(R u103 Z1789 103),(R u117 Z2787 117)⟩,⟨⟨(R u103 Z344 103),Z4116,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u82 Z1109 82),(R u103 Z2042 103),(R (R Z3224 u125 125) u128 128)⟩,⟨Z544,(R u18 Z1296 18),Z2242,Z3595⟩,⟨(R u78 Z713 78),(R Z1494 u95 95),Z2446,Z3837⟩⟩,⟨⟨⟨Z172,Z4015,Z172,Z172⟩,Z951,(R u98 Z1836 98),(R u57 Z2922 57)⟩,⟨⟨Z400,Z4156,Z400,Z400⟩,(R u55 Z1148 55),(R u57 Z2076 57),Z3339⟩,⟨Z588,Z1349,Z2268,Z3641⟩,⟨(R Z772 u111 111),Z1528,(R u34 (R u18 Z2557 18) 34),Z3878⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4039,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z998 82),(R u34 Z1906 34),(R u127 (R u123 Z3049 123) 127)⟩,⟨(R u65 Z446 65),Z1199,(R u34 Z2135 34),Z3465⟩,⟨Z630,Z1404,(R Z2324 u111 111),Z3735⟩,⟨(R u78 Z804 78),Z1606,Z2630,Z3916⟩⟩,⟨⟨⟨Z305,Z4065,Z305,Z305⟩,Z1057,Z1955,(R u123 Z3105 123)⟩,⟨Z513,(R u120 Z1228 120),(R (R Z2196 u47 47) u59 59),Z3546⟩,⟨(R u78 Z654 78),Z1436,Z2358,Z3774⟩,⟨Z820,(R u34 (R u1 Z1666 1) 34),(R Z2697 u114 114),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),(R (R (R u117 Z2747 117) u119 119) u125 125)⟩,⟨⟨(R u103 Z330 103),Z4073,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u117 Z1069 117),(R (R u103 Z2007 103) u119 119),(R Z3123 u128 128)⟩,⟨Z524,(R u57 Z1251 57),(R u123 Z2216 123),Z3574⟩,⟨Z660,Z1442,(R u78 Z2364 78),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1800 34),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z377,Z4125,Z377,Z377⟩,(R u82 Z1120 82),(R u120 (R u103 Z2047 103) 120),Z3317⟩,⟨Z551,(R u82 Z1316 82),Z2253,Z3615⟩,⟨(R u78 Z719 78),(R (R Z1499 u95 95) u125 125),Z2474,Z3859⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4020,(R Z189 u66 66),(R Z189 u66 66)⟩,Z964,(R u98 Z1841 98),Z2965⟩,⟨Z406,Z1167,Z2103,Z3412⟩,⟨Z598,(R (R Z1366 u31 31) u59 59),Z2276,Z3661⟩,⟨Z777,(R u78 Z1534 78),Z2598,Z3898⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4048,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1009 82),(R u34 Z1922 34),(R u127 (R u123 Z3063 123) 127)⟩,⟨Z455,Z1213,(R u98 Z2152 98),Z3493⟩,⟨Z637,Z1413,Z2329,Z3756⟩,⟨Z809,(R (R Z1631 u31 31) u64 64),(R Z2643 u119 119),Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3973,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R u65 Z859 65) 82),Z1746,(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨⟨Z334,Z4083,Z334,Z334⟩,(R u18 Z1081 18),Z2011,(R (R Z3198 u61 61) u64 64)⟩,⟨Z530,Z1267,Z2228,Z3582⟩,⟨(R u78 Z700 78),Z1453,Z2369,Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,Z934,(R u34 Z1812 34),(R u120 Z2901 120)⟩,⟨⟨Z383,Z4133,Z383,Z383⟩,Z1130,(R u120 Z2054 120),Z3325⟩,⟨Z559,(R u82 Z1325 82),Z2257,Z3619⟩,⟨(R u78 Z723 78),Z1504,(R (R Z2485 u111 111) u128 128),Z3864⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4026,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z971 18),(R u103 Z1880 103),Z3003⟩,⟨(R u1 Z420 1),(R (R Z1180 u95 95) u119 119),(R (R Z2116 u97 97) u121 121),Z3437⟩,⟨Z612,Z1394,(R (R Z2299 u47 47) u61 61),Z3716⟩,⟨Z785,Z1539,(R u55 Z2607 55),Z3902⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4054,(R u78 Z275 78),(R u78 Z275 78)⟩,Z1023,(R u98 Z1938 98),(R (R Z3092 u59 59) u64 64)⟩,⟨(R u78 Z491 78),(R u120 Z1218 120),(R u98 Z2160 98),Z3521⟩,⟨(R u78 Z646 78),Z1423,Z2335,Z3762⟩,⟨Z813,Z1649,(R Z2670 u56 56),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3981,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z890 18),(R u103 Z1778 103),(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨(R u103 Z341 103),Z4101,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u18 Z1094 18),(R u103 Z2039 103),Z3220⟩,⟨Z541,Z1288,Z2235,Z3591⟩,⟨(R u78 Z704 78),(R (R Z1471 u31 31) u61 61),(R u78 Z2375 78),Z3830⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,Z948,(R u98 Z1827 98),(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩,⟨⟨Z387,Z4141,Z387,Z387⟩,(R u55 Z1139 55),Z2064,Z3333⟩,⟨Z565,Z1337,Z2265,Z3635⟩,⟨(R (R Z749 u31 31) u47 47),Z1515,(R Z2511 u53 53),Z3874⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4034,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z984 18),(R u103 Z1893 103),(R (R Z3013 u114 114) u121 121)⟩,⟨(R u65 Z437 65),Z1187,(R u34 Z2125 34),Z3462⟩,⟨Z616,Z1400,Z2309,Z3724⟩,⟨Z795,(R u78 Z1545 78),Z2624,Z3908⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4059,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1048 u53 53),(R u98 Z1948 98),(R u123 Z3099 123)⟩,⟨Z501,Z1225,(R (R Z2191 u47 47) u59 59),Z3539⟩,⟨(R u78 Z651 78),Z1428,(R Z2351 u14 14),Z3767⟩,⟨(R u78 Z817 78),(R (R Z1656 u95 95) u128 128),(R u120 Z2690 120),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3985,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z903 82),(R u103 Z1790 103),(R u117 Z2788 117)⟩,⟨⟨(R u103 Z345 103),Z4118,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u82 Z1113 82),(R u120 (R u103 Z2043 103) 120),(R (R Z3225 u125 125) u128 128)⟩,⟨Z545,(R u18 Z1297 18),Z2243,Z3596⟩,⟨(R u78 Z714 78),(R (R Z1495 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3840⟩⟩,⟨⟨⟨Z175,Z4016,Z175,Z175⟩,Z953,(R u98 Z1837 98),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z401,Z4157,Z401,Z401⟩,(R Z1150 u31 31),(R u57 Z2083 57),Z3341⟩,⟨Z590,Z1355,Z2269,Z3642⟩,⟨(R (R Z773 u95 95) u111 111),(R u78 Z1529 78),(R u34 (R u18 Z2560 18) 34),Z3879⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4040,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z999 82),(R u34 Z1910 34),(R u127 (R u123 Z3050 123) 127)⟩,⟨(R u65 Z447 65),(R Z1205 u56 56),(R u34 Z2137 34),Z3467⟩,⟨Z631,Z1406,(R (R Z2325 u111 111) u125 125),Z3737⟩,⟨(R u78 Z805 78),Z1617,(R u123 Z2634 123),Z3917⟩⟩,⟨⟨⟨Z308,Z4068,Z308,Z308⟩,(R u117 Z1058 117),(R u103 Z1985 103),(R u123 Z3106 123)⟩,⟨Z517,Z1229,(R u123 Z2204 123),Z3547⟩,⟨Z656,Z1437,(R u78 Z2359 78),Z3793⟩,⟨Z821,(R u34 (R u1 Z1668 1) 34),(R u117 Z2732 117),Z3963⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
