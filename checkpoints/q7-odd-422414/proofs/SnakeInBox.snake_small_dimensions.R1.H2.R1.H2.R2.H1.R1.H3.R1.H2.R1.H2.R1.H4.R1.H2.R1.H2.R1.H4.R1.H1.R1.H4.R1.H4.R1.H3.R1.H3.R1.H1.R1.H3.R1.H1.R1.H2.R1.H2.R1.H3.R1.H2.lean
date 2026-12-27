import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 90119) (lf 26941189349391) (lf 1728595) (lf 3162371)) (node (lf 1269911) (lf 12685058197) (lf 990912328639266970) (lf 128652524994576)) (node (lf 121506840682651) (lf 499771) (lf 132506789404841) (lf 128654538260526)) (node (lf 56628540153895) (lf 120410416455883) (lf 2007157) (lf 136355548954736))) (node (node (lf 2885804043) (lf 96768768655502) (lf 6241820755) (lf 3326247)) (node (lf 30238650327047) (lf 101717107957927) (lf 121510263619740) (lf 133051108442136)) (node (lf 3468267126628559273998) (lf 4228309039) (lf 129758144512170) (lf 113262180548666)) (node (lf 7046897705) (lf 15906480331) (lf 66528440393785) (lf 7046897705))) (node (node (lf 43433863553039) (lf 132503030849705) (lf 118761350283414) (lf 3342667)) (node (lf 119307817394327) (lf 8120639513) (lf 133606435250403) (lf 136349911810076)) (node (lf 2214846481) (lf 1745097) (lf 7584210991) (lf 119860592590926)) (node (lf 58827831894059) (lf 4058707078566841499662) (lf 136904835801273) (lf 58827831894059))) (node (node (lf 1187857) (lf 16308936883) (lf 136903761928345) (lf 3309935)) (node (lf 50029859659787) (lf 4501284810151336230938) (lf 4353927053985891008550) (lf 12482723875)) (node (lf 88521290481808) (lf 5973286921) (lf 132506789224625) (lf 15436914790)) (node (lf 4094042157) (lf 7583965261) (lf 67077994807356) (lf 4094042157)))) (node (node (node (lf 2617368583) (lf 61026184060943) (lf 14698586323) (lf 3293443)) (node (lf 1728667) (lf 1499191) (lf 6241869901) (lf 85772107743256)) (node (lf 121508719730837) (lf 499741) (lf 9150634525732254580904) (lf 102266795671606)) (node (lf 100617059377319) (lf 119860593524939) (lf 136905641320661) (lf 100617059377319))) (node (node (lf 42333143965709) (lf 3288719401) (lf 14564368595) (lf 3211569)) (node (lf 1253527) (lf 101167352135830) (lf 6376087631) (lf 95667980976156)) (node (lf 720663361889681550) (lf 4094107697) (lf 1941613) (lf 126456320278586)) (node (lf 15637749927) (lf 14027432077) (lf 66527500640313) (lf 15637749927))) (node (node (lf 43432789794823) (lf 1080961228892078224) (lf 1777753) (lf 3342675)) (node (lf 119309428072601) (lf 101717107875993) (lf 827491) (lf 102265185058846)) (node (lf 2214830105) (lf 1630279) (lf 7449927759) (lf 128656685744206)) (node (lf 90068884532266470469812234) (lf 114912858300559) (lf 1007707) (lf 90068884532266470469812234))) (node (node (lf 97316511015049) (lf 16308986035) (lf 51133398212635) (lf 3219847)) (node (lf 102815008792731) (lf 103916399648923) (lf 127008828350631) (lf 15704342563)) (node (lf 417827) (lf 13490512009) (lf 63228563054643) (lf 16241279077)) (node (lf 11879686315) (lf 7583965201) (lf 1007727) (lf 11879686315)))) (node (node (node (lf 2582715319200744800263) (lf 4058562945784431853582) (lf 14698586323) (lf 3293463)) (node (lf 14295441557) (lf 65424767508503) (lf 761941) (lf 102264782405656)) (node (lf 8117414157133615939732) (lf 103916332482716) (lf 4501501009324950700074) (lf 12214640694)) (node (lf 100067236446375) (lf 1679437) (lf 1117027413064843444) (lf 100067236446375))) (node (node (lf 94568470151309) (lf 7583703085) (lf 16443449557) (lf 3211577)) (node (lf 12282224791) (lf 1515577) (lf 51683221241936) (lf 113260167282716)) (node (lf 87971601760398) (lf 34088887386144) (lf 132507057873069) (lf 136351925076026)) (node (lf 12416524425) (lf 8707854109071898132620) (lf 545000433077911608) (lf 12416524425))) (node (node (lf 113810124972175) (lf 63225878470707) (lf 5973286937) (lf 3309923)) (node (lf 7969822190145161576596) (lf 136901614182553) (lf 1876195) (lf 10604027934)) (node (lf 2214797329) (lf 15503794375) (lf 1974385) (lf 14630559834)) (node (lf 129205167055019) (lf 114363102445710) (lf 8255332411) (lf 129205167055019))) (node (node (lf 7674566190327676371080) (lf 3825639445) (lf 4501428942383386017818) (lf 95667175669776)) (node (lf 120409073885339) (lf 103366643826858) (lf 127008761233574) (lf 100067235512366)) (node (lf 1482921) (lf 15638143177) (lf 4501537041969656250418) (lf 128658296356966)) (node (lf 12685025453) (lf 132505178595529) (lf 974943) (lf 12685025453)))) (node (node (node (lf 109962438246537) (lf 97318524477583) (lf 1990867) (lf 3227941)) (node (lf 954862087519273109) (lf 4353710855362368127014) (lf 121510733389981) (lf 15369175064)) (node (lf 1302559) (lf 516143) (lf 130307900334251) (lf 131953610063926)) (node (lf 3825541159) (lf 7315529805) (lf 7986896999) (lf 3825541159))) (node (node (lf 17043571204107) (lf 91882494582086001678942224) (lf 14564352199) (lf 3227973)) (node (lf 3246879176145877778452) (lf 8120639543) (lf 1859683) (lf 126454307012636)) (node (lf 2214846493) (lf 680003) (lf 1080994217999302828) (lf 15704342595)) (node (lf 1400875) (lf 44535523139599) (lf 136905641107641) (lf 1400875))) (node (node (lf 113260302041231) (lf 12282405043) (lf 14564368537) (lf 3244397)) (node (lf 32437673631771) (lf 1531963) (lf 1892455) (lf 131951999451166)) (node (lf 88521357631641) (lf 5973286983) (lf 16175177961) (lf 131956025983066)) (node (lf 128655344124075) (lf 5436465225) (lf 8255348797) (lf 128655344124075))) (node (node (lf 1237141) (lf 16443154611) (lf 120960977617098) (lf 113259361976336)) (node (lf 14698373275) (lf 1548349) (lf 108807456308923179341512744) (lf 119858445107246)) (node (lf 1876149) (lf 50033081294923) (lf 134156727894226) (lf 131957099724906)) (node (lf 15906218125) (lf 132505178546321) (lf 778303) (lf 15906218125))))) (node (node (node (node (lf 1161964990027087878) (lf 61026184060971) (lf 63228026200147) (lf 3187075)) (node (lf 1466519) (lf 16443220149) (lf 120410617757850) (lf 131951059927056)) (node (lf 121508719730843) (lf 4094124061) (lf 136904835915977) (lf 131953073193006)) (node (lf 30239724199943) (lf 129206509478091) (lf 8121131123) (lf 136355683172466))) (node (node (lf 5033287691) (lf 96218677297294) (lf 7852466261) (lf 3244331)) (node (lf 1252030384833748998) (lf 101717107859607) (lf 778331) (lf 136349643374616)) (node (lf 88521357615255) (lf 4228309023) (lf 1062978719843958954) (lf 119859250413626)) (node (lf 11879653543) (lf 13758980237) (lf 66528440164409) (lf 11879653543))) (node (node (lf 25840603750411) (lf 132503030849681) (lf 14497235094) (lf 3244369)) (node (lf 119307817394325) (lf 94300641405253634983526424) (lf 128658297356515) (lf 10603487262)) (node (lf 2214846481) (lf 1745101) (lf 7449960551) (lf 13825253454)) (node (lf 58827026554891) (lf 4058707078566841466894) (lf 1121530463204868280) (lf 58827026554891))) (node (node (lf 44532435656719) (lf 12550856883) (lf 1117012018828214424) (lf 3309941)) (node (lf 50031738740763) (lf 4501284810151336165402) (lf 128108608643271) (lf 13825064995)) (node (lf 88521156264080) (lf 14027399367) (lf 1085497268139327664) (lf 15705350250)) (node (lf 3288702989) (lf 5436448785) (lf 67077994676284) (lf 3288702989)))) (node (node (node (lf 4764852231) (lf 25841409253391) (lf 16309199059) (lf 3326211)) (node (lf 1728691) (lf 31339772796951) (lf 761947) (lf 86871619387416)) (node (lf 121508719730829) (lf 103916399665309) (lf 9150666052578913616040) (lf 12214362166)) (node (lf 127005338443943) (lf 128656686547147) (lf 136905641320629) (lf 127005338443943))) (node (node (lf 95118293082253) (lf 3288719377) (lf 14832804051) (lf 3162419)) (node (lf 100615985504407) (lf 828762948696850582) (lf 6376087583) (lf 100066027552796)) (node (lf 720663361889681550) (lf 4094107681) (lf 7584194667) (lf 128655343566906)) (node (lf 12416589993) (lf 15906611405) (lf 545000433883349080) (lf 12416589993))) (node (node (lf 43433863667727) (lf 1466419) (lf 8120901717) (lf 3211609)) (node (lf 119309428007049) (lf 136901614297257) (lf 860261) (lf 10603749406)) (node (lf 2214830097) (lf 56630151012359) (lf 7449927727) (lf 131955220676686)) (node (lf 102816082665643) (lf 113813078204559) (lf 1007675) (lf 102816082665643))) (node (node (lf 114908697059465) (lf 1482805) (lf 4501428942933745877066) (lf 83572547584016)) (node (lf 120407194837147) (lf 103916399583387) (lf 127558852821190) (lf 16107044899)) (node (lf 811043) (lf 14564335817) (lf 4501537042520553046098) (lf 16242221170)) (node (lf 12684992683) (lf 101553901283135817486237712) (lf 1007711) (lf 12684992683)))) (node (node (node (lf 92919001391241) (lf 4058562945784431820814) (lf 16309199059) (lf 3293467)) (node (lf 12147990677) (lf 30239992635415) (lf 761933) (lf 10201096216)) (node (lf 8117414157133615939724) (lf 103915929829532) (lf 4501501009324950503466) (lf 15369420854)) (node (lf 126455515512999) (lf 5436448843) (lf 8121147507) (lf 126455515512999))) (node (node (lf 112161729937549) (lf 3288670225) (lf 14564368533) (lf 3350935)) (node (lf 1302679) (lf 3825655861) (lf 51683221241888) (lf 119857237147676)) (node (lf 87421510402190) (lf 34088618950688) (lf 130307900154029) (lf 13825065027)) (node (lf 15637881001) (lf 1695823) (lf 16712114393) (lf 15637881001))) (node (node (lf 113811198713999) (lf 11289920813158069854242) (lf 8120901657) (lf 3342691)) (node (lf 7969822186296669536392) (lf 1116994424628740248) (lf 1908965) (lf 15369224222)) (node (lf 2214797329) (lf 15503843527) (lf 62129856946225) (lf 15369715802)) (node (lf 102266259734699) (lf 113813011087502) (lf 8255266907) (lf 102266259734699))) (node (node (lf 7674638247921714299016) (lf 7852236853) (lf 121510733439179) (lf 100065222246416)) (node (lf 12550660251) (lf 103366643826842) (lf 1908841) (lf 102266258800686)) (node (lf 1876137) (lf 14564270217) (lf 134706483716307) (lf 131956831289446)) (node (lf 15906250925) (lf 114912858284177) (lf 974911) (lf 15906250925)))) (node (node (node (lf 109962438312073) (lf 96218744414351) (lf 16309248211) (lf 3309861)) (node (lf 1237015) (lf 4353710855362368126998) (lf 121510666338508) (lf 126454038577176)) (node (lf 17044242358287) (lf 516127) (lf 130307900137643) (lf 133053121708086)) (node (lf 7046766631) (lf 5436448781) (lf 7986896951) (lf 7046766631))) (node (node (lf 43431850270727) (lf 97318524526737) (lf 14564253847) (lf 3260741)) (node (lf 3246879176145877778440) (lf 66524279136281) (lf 63229100089443) (lf 128653330300956)) (node (lf 2214846493) (lf 811075) (lf 7584211051) (lf 16107044931)) (node (lf 32438747504683) (lf 61028331806735) (lf 16712016089) (lf 32438747504683))) (node (node (lf 113261375783055) (lf 133602945179827) (lf 16711885001) (lf 3309933)) (node (lf 50029859676187) (lf 33539064422427) (lf 65427854647335) (lf 133051511095326)) (node (lf 88521357631633) (lf 5973352521) (lf 16175177905) (lf 133055537627226)) (node (lf 3288703019) (lf 7583965263) (lf 8255152189) (lf 3288703019))) (node (node (lf 1269909) (lf 12685090997) (lf 990912328639266970) (lf 119856431841296)) (node (lf 1286173) (lf 4094124085) (lf 108807751488355205353373736) (lf 11677769774)) (node (lf 125356406571176) (lf 58829979639883) (lf 134156727894194) (lf 133056611369066)) (node (lf 8707709976289488486540) (lf 1080978823360118984) (lf 549504033107984446) (lf 8707709976289488486540))))) (node (node (node (node (lf 1006706695) (lf 26941189316623) (lf 1522266157712302146) (lf 3227907)) (node (lf 1728663) (lf 16443154581) (lf 1810525) (lf 133050571571216)) (node (lf 103914654638229) (lf 499765) (lf 136904835915945) (lf 133052584837166)) (node (lf 56628540203047) (lf 129207314784459) (lf 7852679221) (lf 56628540203047))) (node (node (lf 2885902347) (lf 1450033) (lf 5973385237) (lf 3309867)) (node (lf 10671562903) (lf 828762948696850582) (lf 778319) (lf 86871887822876)) (node (lf 88521357615247) (lf 4228243487) (lf 129758144315562) (lf 12483076154)) (node (lf 12416524455) (lf 14832771277) (lf 66528306077785) (lf 12416524455))) (node (node (lf 43432789794827) (lf 132503030833297) (lf 14497136790) (lf 3277139)) (node (lf 119307280490633) (lf 101717107974297) (lf 133056343867619) (lf 95668115193886)) (node (lf 270367) (lf 1876173) (lf 7449960527) (lf 15369617486)) (node (lf 90067113590792198824411146) (lf 4058707078016750108686) (lf 1007731) (lf 90067113590792198824411146))) (node (node (lf 79724190736521) (lf 133603213631667) (lf 1794139) (lf 3252619)) (node (lf 10404369013426366930954) (lf 4501284809600976371738) (lf 128108608643239) (lf 14630469667)) (node (lf 319523) (lf 14564270279) (lf 1990771) (lf 16107044965)) (node (lf 7315267629) (lf 7583965257) (lf 67077457805372) (lf 7315267629)))) (node (node (node (lf 2617434119) (lf 61026049777679) (lf 1745107) (lf 3350935)) (node (lf 945853788618670228) (lf 31339772698647) (lf 6241869853) (lf 95667712540696)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 1925227) (lf 113261912113206)) (node (lf 127005875314855) (lf 128657491853515) (lf 134706483601589) (lf 127005875314855))) (node (node (lf 112710479126669) (lf 7583703087) (lf 16443416787) (lf 3309875)) (node (lf 10671562903) (lf 101167352037526) (lf 6375989279) (lf 102265050841116)) (node (lf 87971601793174) (lf 34088887451696) (lf 110016382146554406048989228) (lf 131953878499386)) (node (lf 11879653513) (lf 14832738445) (lf 545000433883349048) (lf 11879653513))) (node (node (lf 81605370723237347941498886) (lf 32439284441139) (lf 5973385241) (lf 3318163)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 893029) (lf 113260301500446)) (node (lf 2214830097) (lf 13893181639) (lf 7449731119) (lf 133054732320846)) (node (lf 129204361732267) (lf 114363102478534) (lf 8255332459) (lf 129204361732267))) (node (node (lf 114910844559501) (lf 3825639475) (lf 4501428942933745877018) (lf 85771570872336)) (node (lf 12550643867) (lf 102816351084699) (lf 127558852821158) (lf 16241279011)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 4501537042520553046066) (lf 16643981413)) (node (lf 11611234445) (lf 132505178595533) (lf 1007679) (lf 11611234445)))) (node (node (node (lf 110511187435657) (lf 4058562945234340462606) (lf 16309248211) (lf 3178789)) (node (lf 99516339658901) (lf 65424633258023) (lf 761885) (lf 113259898847256)) (node (lf 8117414155484147122316) (lf 516155) (lf 4501501008774590709802) (lf 126456051843126)) (node (lf 126456052383911) (lf 6241755211) (lf 8121147495) (lf 126456052383911))) (node (node (lf 112161730035853) (lf 7583703081) (lf 16443482325) (lf 3178821)) (node (lf 1499287) (lf 3825655849) (lf 51683221176352) (lf 10469810204)) (node (lf 1318945) (lf 581699) (lf 132507057627309) (lf 14630469699)) (node (lf 15637749897) (lf 44535523139655) (lf 16712114361) (lf 15637749897))) (node (node (lf 113811198828687) (lf 11289920815357093109794) (lf 12691900403601361141784) (lf 3211625)) (node (lf 7969822190145161560200) (lf 1116994424628641944) (lf 1941733) (lf 126454441230366)) (node (lf 270361) (lf 126457663258823) (lf 62129856716849) (lf 126458467762266)) (node (lf 128654538801323) (lf 1712209) (lf 8255266875) (lf 128654538801323))) (node (node (lf 7674638256168252850316) (lf 12416622771) (lf 121510733373595) (lf 102264245534736)) (node (lf 14698143899) (lf 103366643761306) (lf 66528037642343) (lf 11677491246)) (node (lf 1482925) (lf 8560262142083443769480) (lf 134706483585203) (lf 133056342933606)) (node (lf 12684992653) (lf 132505178595473) (lf 909407) (lf 12684992653)))) (node (node (node (lf 2885787659) (lf 96768768688294) (lf 1744981) (lf 3326245)) (node (lf 17044108140551) (lf 4353710855362368028694) (lf 121510666338460) (lf 128653061865496)) (node (lf 3468267126628559306774) (lf 4228341815) (lf 129207851638955) (lf 136351656640566)) (node (lf 3825606697) (lf 14027432139) (lf 7986798647) (lf 3825606697))) (node (node (lf 25840603766799) (lf 132503030849709) (lf 14161600663) (lf 3293509)) (node (lf 101715094462613) (lf 3825639449) (lf 106994141352965631956762658) (lf 131951865233436)) (node (lf 2214846489) (lf 11953940565911115726914) (lf 7584211047) (lf 16241279043)) (node (lf 58827831877675) (lf 4058707078566841499718) (lf 16712016057) (lf 58827831877675))) (node (node (lf 927837191354318991) (lf 12550840499) (lf 14564270233) (lf 3211631)) (node (lf 50031738724379) (lf 67624059232299) (lf 4353927054535982596166) (lf 136350046027806)) (node (lf 88521357598865) (lf 7047094345) (lf 16175145169) (lf 136354072559706)) (node (lf 4094009387) (lf 5436465169) (lf 7852630109) (lf 4094009387))) (node (node (lf 1466517) (lf 12416622741) (lf 120960977617050) (lf 15369109520)) (node (lf 3394471143134332141588) (lf 4094124077) (lf 136905372803303) (lf 15369355310)) (node (lf 1368103) (lf 50033081278475) (lf 134156727763122) (lf 136355146301546)) (node (lf 1433647) (lf 941365585509941392) (lf 2040049) (lf 1433647))))) (node (node (node (node (lf 1543626759) (lf 61026184060967) (lf 1522279351851835458) (lf 3260675)) (node (lf 1466523) (lf 9002857885867424759956) (lf 6241869909) (lf 136349106503696)) (node (lf 121508719763613) (lf 499757) (lf 8855486620552901755048) (lf 136351119769646)) (node (lf 88859811120682653817520134) (lf 129207314800843) (lf 112434528969722038816768052) (lf 88859811120682653817520134))) (node (node (lf 5033385995) (lf 3288719405) (lf 6241820693) (lf 3326251)) (node (lf 12282175639) (lf 101167352135846) (lf 778271) (lf 10469269532)) (node (lf 88521357582479) (lf 4228358201) (lf 129207784521898) (lf 15369453626)) (node (lf 11342766217) (lf 15906513101) (lf 66528305946681) (lf 11342766217))) (node (node (lf 25840603750407) (lf 132503030800529) (lf 14094483606) (lf 3293523)) (node (lf 119309428007061) (lf 136901614297269) (lf 133056612303075) (lf 100066161770526)) (node (lf 2214830105) (lf 125358554317000) (lf 7449960495) (lf 126457662455886)) (node (lf 90068884478223274941366282) (lf 114912858300615) (lf 1007723) (lf 90068884478223274941366282))) (node (node (lf 88520417992841) (lf 16308953267) (lf 51133398278171) (lf 3187075)) (node (lf 10671595675) (lf 103916399648939) (lf 128108608413863) (lf 15435874339)) (node (lf 352291) (lf 15638012103) (lf 65428794531891) (lf 16108003440)) (node (lf 7315365933) (lf 5436416017) (lf 1007735) (lf 7315365933)))) (node (node (node (lf 4764917767) (lf 4058562945784431853606) (lf 133605361361107) (lf 3244303)) (node (lf 10537345173) (lf 65424767508519) (lf 6241869853) (lf 100065759117336)) (node (lf 8117288054694580748428) (lf 103916332548268) (lf 4501501009324950700106) (lf 119858981978166)) (node (lf 127005875364007) (lf 128657491869899) (lf 1103514964915290292) (lf 127005875364007))) (node (node (lf 112711552868493) (lf 62125695688721) (lf 14832836821) (lf 3326259)) (node (lf 12282175639) (lf 100617260679318) (lf 6241787937) (lf 10469531676)) (node (lf 87971601793166) (lf 34088887451680) (lf 132507057873101) (lf 133053390143546)) (node (lf 15637815465) (lf 15906480269) (lf 545000433883217976) (lf 15637815465))) (node (node (lf 96217938927759) (lf 63225610018867) (lf 8120901705) (lf 3162467)) (node (lf 7969714099905612644488) (lf 136901614280857) (lf 958565) (lf 119857371365406)) (node (lf 270365) (lf 127007486189767) (lf 110620845065368920025317422) (lf 136353267253326)) (node (lf 129205167038635) (lf 114363102478478) (lf 8255332443) (lf 129205167038635))) (node (node (lf 114910844690577) (lf 4094107701) (lf 4501428942933745811482) (lf 86871082516496)) (node (lf 14698127515) (lf 846779546229620890) (lf 127558852591782) (lf 16643981347)) (node (lf 1417385) (lf 14027399305) (lf 4501537042520552914994) (lf 16644874360)) (node (lf 15906218155) (lf 114912858316945) (lf 974959) (lf 15906218155)))) (node (node (node (lf 109961364504713) (lf 97318524510375) (lf 1794259) (lf 3195173)) (node (lf 117108525703317) (lf 2287648496959042666518) (lf 121510733455517) (lf 119856968712216)) (node (lf 8117414157133615890572) (lf 516151) (lf 130307900334283) (lf 128655075131446)) (node (lf 3288670247) (lf 6241787981) (lf 8121147447) (lf 3288670247))) (node (node (lf 1171471) (lf 7583703057) (lf 16443416725) (lf 3195205)) (node (lf 12282224791) (lf 3825655833) (lf 51682952740896) (lf 15369207836)) (node (lf 18144022470681) (lf 614467) (lf 1067481769849749676) (lf 15435874371)) (node (lf 8560118009301034123400) (lf 61028331806795) (lf 136905641238713) (lf 8560118009301034123400))) (node (node (lf 95668115996815) (lf 102816619602099) (lf 16711885013) (lf 3309929)) (node (lf 1269787) (lf 1116994424494424216) (lf 2007269) (lf 128653464518686)) (node (lf 270353) (lf 1646665) (lf 62129722499121) (lf 128657491050586)) (node (lf 128655344107691) (lf 5436465229) (lf 8255135803) (lf 128655344107691))) (node (node (lf 7674638256168252833928) (lf 12685058227) (lf 120410684874907) (lf 9664225296)) (node (lf 120409073901723) (lf 102816283967642) (lf 66527500754985) (lf 113261375242286)) (node (lf 1876141) (lf 1663051) (lf 133605898215603) (lf 136354877866086)) (node (lf 15906349229) (lf 132505178579089) (lf 909375) (lf 15906349229)))) (node (node (node (lf 1812062219) (lf 96768768688270) (lf 5973385299) (lf 3162407)) (node (lf 30238650343447) (lf 4353710854812276670486) (lf 121510666272924) (lf 131951596797976)) (node (lf 3468267126628559306766) (lf 4228341791) (lf 129758144512202) (lf 12482797626)) (node (lf 7046832169) (lf 14832738507) (lf 2039929) (lf 7046832169))) (node (node (lf 43432789811215) (lf 97318524493969) (lf 14497235142) (lf 3342661)) (node (lf 88520954929289) (lf 8120639541) (lf 106994141370980030466244642) (lf 133051376877596)) (node (lf 2214846489) (lf 1679561) (lf 7584211023) (lf 16643981379)) (node (lf 32438747488267) (lf 3468348217263261270030) (lf 16711884985) (lf 32438747488267))) (node (node (lf 113261375897743) (lf 133603213615283) (lf 16711884953) (lf 3285391)) (node (lf 32437673615371) (lf 4501284810151336230954) (lf 4353927054535982596134) (lf 12214255651)) (node (lf 88521223381137) (lf 5436416009) (lf 16175145137) (lf 15435874405)) (node (lf 3020251149) (lf 62127843434513) (lf 67077994807388) (lf 3020251149))) (node (node (lf 1728661) (lf 16443187381) (lf 120960977551514) (lf 126453501706256)) (node (lf 3394471143134332141580) (lf 4094124061) (lf 132506789404873) (lf 126455514972206)) (node (lf 30239724216359) (lf 99740291179273090748661770) (lf 133605831098546) (lf 133057014022256)) (node (lf 26941189349415) (lf 1080978823225868432) (lf 2031856) (lf 26941189349415))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19c23c2c415087d 0xef23c3c237045a 0xf6c29f8789894a 0x14f429f87468f17) (w 0x1e3e1b583468f1b 0x1bfa3c8c59509b9 0x1c0a3c9c7730a82 0x1e4e3c9853d0a96)) (q (w 0x1a6a3cac22b0665 0x38c08e479788a6 0x114c34f47998636 0x204179479b8f02) (w 0x1e7e1f783ce8f3b 0x1e5c3bb47a180a6 0xadc11b83328f2f 0x1e9615c85ac8f47))) (q (q (w 0xd1a3d3c4c109d5 0x16542d547a988ba 0xc5c37847ab89ea 0xb0419947ad8632) (w 0x51425384b68f5f 0x1ece18d81208f63 0xa623dac1a50551 0x11e23dbc3170572)) (q (w 0xac415447b9870e 0x1ef60d4850a8f77 0x1e3a3dfc41508f1 0x1f0e1e887c1873a) (w 0xd1a3e2c157096d 0xaa23e3c3ef07e6 0xaba3e4c0a704ce 0x1f2e133857f09d2)))) (q (q (q (w 0xaa23e6c1d10445 0x99417847cf84ca 0x1f4e11683328fa3 0x1f563ac848d0d79) (w 0x4ba3ebc2ff0d79 0xaa23ecc1310102 0x13cc2d547db8136 0xfa40a984b68fbb)) (q (w 0x174c2ea87228fbf 0xc5418b87088fc3 0x14ec2a187728fc7 0x1f9e071811e8fcb) (w 0x15436447e9828a 0xc6418d83150de6 0x1f0e3e183d28fd7 0x1fb62ca85970e29))) (q (q (w 0x1fb438e859d0eed 0x13bc0d982a68fdb 0x129c36747ef831a 0xc5437947f18946) (w 0xd4c3aa47f38632 0x1854333862a8feb 0x4ca315c16d04a6 0x139c28447f7816e)) (q (w 0xc0419647f986ce 0x1ff613f85908ff7 0x11123ffc22d041d 0x16c2400c36306d6) (w 0xfb41a3480389ea 0x482402c36306aa 0xc8c09f8807813e 0x202e180832e9013))))) (q (q (q (q (w 0xe1c35d480d828a 0x13b2407c6b30d62 0x2b40964811831e 0x4ba40ac6c51027) (w 0x154386481780aa 0xc5419848198de2 0x207618e86c89037 0x1c8a40fc5c90e45)) (q (w 0x18fa410c0ed01de 0x208e30e833d0c1a 0x1ea2412c3530799 0x1543a047a988b2) (w 0x128c3a948278df2 0x20ae12582e09053 0x20b63a785970e19 0x185a417c18f055d))) (q (q (w 0x20c60b686310cd2 0x178a419c055043d 0x18d419e48358b8a 0x1b1c2cb86dc906f) (w 0x1b6429f86cc9073 0x5b4306861c9077 0xcf4138863f0c1b 0xbd404382f084e3)) (q (w 0x1b1a41ec1cb0c3b 0x3cc409483f862e 0x210e26b857a9083 0x105c221484589a2) (w 0x21260e8821c908f 0x212e18c83171031 0x4ca426c1d10a49 0x2cc096484f80aa)))) (q (q (q (w 0x214e260852090a3 0x15fa42ac0f50259 0xd341e848578982 0x1cac2eb875690b3) (w 0x14ec36b47e18fc2 0x63c277485b8db2 0x217e0c7822290bb 0x218636a85490d99)) (q (w 0x218e36685450dad 0x1cba432c5c50bf5 0x1aa2433c6bf05fe 0xc6436248698612) (w 0x20c4161486b8636 0x129c36a48318eda 0x1b6c25d86d690db 0x1b4a438c4a710df))) (q (q (w 0x135c2bc4873894e 0xc94109487589a2 0x734299852290ef 0x14d42b145238706) (w 0x1034221487987da 0x1de243ec45910f7 0xaa243fc5430a7a 0x220e053888184c6)) (q (w 0xf4c1b5839d07fd 0x151c381488587a2 0x14ec38048878ef2 0xdd2443c8870a82) (w 0x14921bac3f109fe 0x16ba444c1eb03ee 0xc24197488b8b06 0xb540b882d2911b)))))) (q (q (q (q (q (w 0xb562fc879485a7 0x4b2447c25105c1 0x224e056889182b2 0x209c02882d50cf5) (w 0xb5625284a30e82 0x209e24a83091069 0x225638781850ea9 0x16ba44bc4010ad5)) (q (w 0x9442b6489988a6 0x39c096456d8bd6 0x227626a85369137 0xbca44fc30305c5) (w 0x852450c27504f6 0x199c30048a38382 0x5b40018615114b 0x22a62c186dc914f))) (q (q (w 0x842455c2f905e5 0x22b62fc85f50456 0xa457c3031069 0x2262300c6030c02) (w 0x14ac2f246038576 0x22c62c185e29133 0xa72459c5830add 0x6e417148b5856e)) (q (w 0x75a45cc21f116f 0x10ac25048bb83d2 0x22fe1128330917b 0xcba460c24b0535) (w 0x5f414e48c385f2 0x231e1128332918b 0x232615b82b90d45 0x232e39881c10e0d)))) (q (q (q (w 0x1c32466c2b90de1 0x12943a048cf894a 0x61414e48d18946 0x235615d85ae91a7) (w 0xb9246bc3f1068d 0x23662fc85eb04a2 0x177a46dc1850429 0x26c09948dd890a)) (q (w 0x131626884c491bf 0x84a470c38707a5 0xae419948e3830a 0x129425386cc91cb) (w 0x23a63f8838711cf 0x87a475c2ff065d 0x94414c48ed83a2 0x23c6253868a91df))) (q (q (w 0x1b1a479c0370421 0x9442b848f5894e 0x23e607a848291ef 0x3e447dc4170905) (w 0x23fe042812c91fb 0x1102480c09f0535 0x1b12481c7a90152 0x3e423e4905894e)) (q (w 0x242625386d6920f 0x242e0f581f1043d 0x1382486c1a3043d 0x225c23e490f8bea) (w 0x24462518722912f 0x1d52489c0f501e6 0x128c3ab49158946 0x246607a875c922f))))) (q (q (q (q (w 0x16c248dc3870905 0xd9c0db45b189e6 0x8ac341491d86d2 0x7f4116891f8e06) (w 0x247e3c3891e9243 0x11fa491c5810b59 0x249e23c89258112 0x23413e84330131)) (q (w 0x110c1b283549253 0xd34222492b888e 0x24be0448446925b 0x120a498c27f05ad) (w 0x1ed40c94933882a 0x24d61a983d28f6b 0xd1a49bc34d068d 0x20042218939885e))) (q (q (w 0x1541e7493b874a 0x24fe1a683cc927b 0x11f44a0c0810885 0x2cc07a81329287) (w 0x251e040847c928b 0x25262fc85eb113d 0x15aa4a5c0890885 0x92c157494d8b06)) (q (w 0x25460b782d6929f 0x177a4a9c39f08f9 0x7044a449558a52 0x255e044812c9293) (w 0x120a4acc5eb0bc9 0x644276495b810a 0x257e02a83d292bb 0xaba4b0c1a50325)))) (q (q (q (w 0x4b404387b58f6a 0x16042d749638162 0x18d24b3c57d12cb 0x18d619e8003114a) (w 0x1642126c24d114d 0x99415748a58506 0x8be117821292d3 0x5b24b5c26505ed)) (q (w 0x16042f148239046 0x25be24785e492db 0x1bda261c4d10985 0xd0c24f4971894a) (w 0xfa425b449d893a 0x25ce20a8442893f 0x11f44bac4350af1 0xbfc40d4977881e))) (q (q (w 0x25ee1c383cc92f3 0x16424bec03d0ce5 0x25fe2be84430862 0x260649980d70239) (w 0x180a4a9c9530905 0x9942bf46038b2e 0x261627484c49307 0xb824c3c2590551)) (q (w 0x17ea4c4c31f0602 0x128c2fd498b8b26 0xde41be8634931b 0xdf61c5847886f3) (w 0x17ea29bc3ab0a6d 0x147417b498f8f5a 0x14ec295850e9323 0xda400d49938b8e))))))) (q (q (q (q (q (q (w 0x4724cbc1b1132b 0x38c2374999863e 0xdec06d846e9337 0xcac2d7499d8ba6) (w 0xdec28a432b8966 0x9e414182f0933f 0x268e01f811e9343 0x269618f80d90239)) (q (w 0x1da4d3c15b0fb1 0xd4c22349a98036 0x1724245846e9357 0x24364868222935b) (w 0x4c24d7c5950bf5 0x9942bd49b182ba 0x26d6075812e9367 0x4a24dbc4150df1))) (q (q (w 0xf741e0412982ba 0x4824ddc03f1373 0xfc3d949bd807e 0x63428084ec937f) (w 0x270e1ec84b69383 0x12ca4e2c4530965 0xf7425b49c78916 0x272e24284b29393)) (q (w 0x1aa24e6c13f0d19 0x178424782f9022a 0x122c2ef49cf8bbe 0x274e24a84b293a3) (w 0x27424eac3230bf5 0xcf24ebc5c90b02 0x172c2fd463f8c7e 0x276e05a844293b3)))) (q (q (q (w 0x2bc34649dd8862 0x2774133857c93bf 0x2786041844293bb 0x162422b89e38afa) (w 0x160429489d093cb 0xc8c48049e78b92 0xc040aa832e9203 0x9a4379831d13d3)) (q (w 0x1bc422c868d0576 0x4824f5c9e70afa 0xf5425a49ed806e 0x15f44f589e093df) (w 0x27744f2870713ce 0x50c25949dd8df2 0x27c62e485fa93d7 0x15f24f9c7f30bf5))) (q (q (w 0x120c23c8435010e 0x279c2bc49dd93ba 0x273a4f3c6f90a2e 0x21c23e49cf8b92) (w 0x15fc21a89e713eb 0x27764ee85170af2 0x279e18180dd05c1 0x26224fbc1550965)) (q (w 0xd243c8498981c6 0x27ee0a784b293f3 0xcba4fec9d90de5 0x275436249ff828a) (w 0x280617886f293ab 0x10fa501c08712ed 0x16042ef4a0586aa 0x16743c9898e940f))))) (q (q (q (q (w 0x1b124c7c6ff0de2 0x263a504c67100a2 0x282e25185c904ce 0x14a45058a070af9) (w 0xd1c24585c90a5e 0x74a505c6fd13ba 0x5c40c94a0d84d2 0x11e437c4a0f854e)) (q (w 0xd1c1d583a11416 0x12c2505c6fd13ba 0x28342934a1187b6 0x14cc50584c10afe) (w 0x1bf44ee83470742 0x282e18082de93bb 0x149c37981b9062a 0x2774125857704ca))) (q (q (w 0x284e071846c941b 0x179417c83011401 0x28344eb857b0a32 0x14a42e4848b131e) (w 0xd54222498f8946 0x2806205834693af 0x277437e898f0a5e 0x283613287f2931f)) (q (w 0x280250ac4a308d5 0x263c4ee86fd0742 0x17ea4c7c9dd136e 0x2141544a178956) (w 0x286e0c684ec9433 0x18e419e4a1d8a0a 0x13ac3de84f08c73 0x15ec2c089ce8f7b)))) (q (q (q (w 0xebc044808b00fe 0x14a437e83470756 0x104c4c784c113ba 0x263e4ee89b713ba) (w 0x17244dbc48b1429 0x27762d98442939f 0x99c05a8a158afa 0x128c3c989f0943f)) (q (w 0x287c37887ad0b3a 0x27343624a218dfe 0x27c24e6c0b30152 0x27c3464a238946) (w 0x117c37887ad1302 0x24142218a1f0276 0x1aa407a80810d8a 0x254c1c284790932))) (q (q (w 0x1bf41a38a210df2 0x16e62dc82a89303 0x47250fc0e305c9 0x1e4c2fd4a21813e) (w 0x289e0d48506944b 0x2324eac59513a9 0x2cc2be897f050a 0xc74379826901e6)) (q (w 0x16544ea85fb0dfa 0x2bc23142858e0e 0x27e418ec43f088e 0x128c2e482850de2) (w 0x147c25c870709ea 0x263c37e83470706 0x15f40ba8590850b 0x254c07c808703a6)))))) (q (q (q (q (q (w 0xe0c29282850df2 0xa1637e8347131e 0x11e231ec63d0679 0x121424586f9070a) (w 0x25c450284491422 0xd1c37f82850dee 0x26043c987030dfa 0x26062e48a16850b)) (q (w 0x15e42bf82790b21 0x1ff4507859093ab 0x15f24fcc2650afa 0x66c27d4a0f8b16) (w 0xa120cdc4dd09c2 0x55c50444fb8bfa 0x2a43464a09828a 0x11242298443142f))) (q (q (w 0xf3c50484b31453 0x1bf41a3838307da 0x128c27d8707050a 0x39c3544a2b8916) (w 0x5140a788150d8a 0x15244c64815826a 0x1eb44fc87f2931b 0x172451586f7131a)) (q (w 0x13ec37f87070b2a 0x122c25a44fb8dfa 0x27e622484b2931b 0x2040e9817512fd) (w 0x254c2fe80f9010e 0xe14142898f0a4a 0x13ec37c86fd068e 0x13ee50687ac850b)))) (q (q (q (w 0x11e24bfc9e50509 0xbb44fe49e5885e 0x266a4fec5250906 0x374237499b8bae) (w 0x20c0964a0d8bae 0x28b60a284b29457 0x1494517c1b905bd 0x28ce0a789c69463)) (q (w 0x28d63468155138d 0x1eb251bc3890a3d 0x28d251cc86b016e 0x1bf44f184490f52) (w 0x277a4f1c2850686 0x28a42d788cd0582 0x278c2c084310886 0x25fc3838595050a))) (q (q (w 0x9a437948cd8dfe 0x16542a485fb0b96 0xbb451886f293bf 0x27f424188690bd2) (w 0x1ee41c384970a4a 0x92c27d89df0dee 0x1654142898f0afa 0x1be437f897f0e0e)) (q (w 0x1ee450244fb919a 0x1be427d8431086a 0x23e2142c285119a 0x241425186f9070e) (w 0x74a142c28512e2 0x15fa27dc2e703d6 0x21a61a183891406 0x21a4466c353087d))))) (q (q (q (q (w 0x130428f85790862 0x1e2a434c285131e 0x1bf43de88f98692 0x27824b8c6f70e06) (w 0x15fc2bc89710b66 0x25c42fe89d492e3 0x1bf443483470706 0xa14260851f06ee)) (q (w 0xb041974285931e 0x25c61a483c290d3 0x6a4bfc2b70665 0x135c2c749df834e) (w 0x1fe626987f88b1f 0x16423fec4d70ff9 0x134c283459189ae 0x142e269850a8a0f))) (q (q (w 0x142229cc4d50a71 0x10d4452450989a6 0x71e0b381c6914b 0xdfa265c4cb09f1) (w 0x59c0e4437f866e 0x133e26785868393 0x94a12ac16904a9 0x1334296425382d2)) (q (w 0x101619c8404899b 0x712203c339080d 0x5940c341c582ce 0x12f60b584bc830f) (w 0x202225fc16b097d 0x2a443e44f9894e 0xdd61a783748a5b 0x26b22c3c4ab0f31)))) (q (q (q (w 0xc543fd47998946 0x202640987f08ff7 0x18aa3f4c4a70fd1 0x1bbc418462b82d2) (w 0x21f62ce890e9063 0x1fc2406c31b1019 0x166c2b642d585aa 0x243e191829a8adb)) (q (w 0x12da1bcc33706f1 0x12b44d149ad894a 0x278e25189c69347 0x13724fec4a70239) (w 0x128c23644dd8a7a 0x27a618a89e89407 0xa304c6090005 0x1814001460b8c16))) (q (q (w 0xe30380028c0b 0x5b2303c61502d9 0x18640b646158c2e 0x5b630d816c8c2f) (w 0xcf230cc6370679 0x19742a7433d8c76 0x153e330854e8c37 0x187a31bc6670c9d)) (q (w 0x19a430a461f8cce 0x186633486188c2b 0x185a302c6650c09 0x199431c46178cca) (w 0xe32f80028c73 0x184219ec65f0679 0x193430946118c9a 0x18ee32686468c27)))))))) (q (q (q (q (q (q (q (w 0x18f2304c64d0c11 0x18cc310463d8c9a 0x189e31986268c43 0x182a317c6330c5d) (w 0xcec25e460b8c66 0x12fe19d84be897b 0x12fa25ec4c90979 0x134426344bf8992)) (q (w 0x13260d487f8898f 0x1eda319c4d71149 0xc7c3f446478b2e 0x193e255899a8c9b) (w 0xaba32ec1431345 0x1064142465f92c2 0x19962a185fa8cc3 0x11aa333c5d30bf5))) (q (q (w 0x2143da466986f6 0xbcc0f581d48f6f 0x1fe604487e985ee 0x206a452c59d0bf5) (w 0x1824316499b8602 0x28d62e385fa9463 0x15fa4bac42b12e9 0x199a51dc57b085a)) (q (w 0x15142fd46678a8a 0x28fe1c683cc947b 0x1832520c4b91325 0xc0c4b74a43860e) (w 0x2676247899c92df 0x1bda522c2690af9 0x291e1bb837b104a 0x47a524c4010af9)))) (q (q (q (w 0x2c41544a4b806e 0x10642234a4d84ce 0x29461a980b3149f 0x152401d834b0785) (w 0xd2e06e846c8077 0x178a529c5cf0bf5 0x173c2478a558612 0x2c40964a578b06)) (q (w 0x47604d811c94b3 0x149c52dc1ef0a71 0x17ea52fc51f14bb 0x26c2224a618a7e) (w 0x1f6e12587da94c7 0x200a532c5931115 0x18f432d48038582 0x11fa32dc1e7099a))) (q (q (w 0x160c3d54a67870e 0x262e2e2898a94d3 0x2982535c53b0bf5 0x17ea536c7070b26) (w 0xdec1de4a6f8ba2 0x123c45743bd8a8a 0x29c604d8130915f 0x17ea26ec4bb09b9)) (q (w 0xe1c52f4a738b32 0x29d6200844294bf 0x5ea3dbc08b0f6d 0x10043344a778dfa) (w 0x132a53dc70114f3 0x2b422141a18342 0x29fe25c857094fb 0x1a32540c40108d5))))) (q (q (q (q (w 0x100421f4a83902a 0x2a163c5846b0692 0x1114543c085087d 0x20d40f384cc9513) (w 0xf5c32d41e78bbe 0x160c25a85df106a 0x113c37a86fb102a 0x1c1c229868d0896)) (q (w 0xd4427f84ea899b 0x164c51e84cc9517 0x20d2266c70714da 0x13342c985830656) (w 0x19640f3432b8e0e 0x55454141e78c72 0x13aa32cc4b3099b 0x122c1954a6d898e))) (q (q (w 0x2a0e1a884ea8657 0x1c0c1ed88150969 0x205638384530d1a 0x263c546c4c11515) (w 0x101c31d8650931f 0x2a34330463b897a 0x11ae203846a951f 0x11ac25f83b50f21)) (q (w 0xcf431e86450ca2 0x177c25a85a507ae 0x14a44c786ff0a92 0x1c0438286f50df6) (w 0x1696227844b147a 0x13cc2d488c70ac5 0x1c122d4c3b50f22 0x194651e87010cc2)))) (q (q (q (w 0xcf432285a908d5 0x152425a83d507ae 0x2a3451b86ff0972 0x1c042d28651067e) (w 0xecc37a86fb147a 0x112c227870508ca 0x110c5478a7a88d7 0x165c37f86f1015e)) (q (w 0x2054266846b0b2a 0x1c1c22484530d1a 0xcae32c832b0e0a 0x147a235c4c113a9) (w 0x122c19545a58982 0x16ac0d085ae8657 0x16a630c86550343 0x11f2328c0ef08f9))) (q (q (w 0x10142b5465591fe 0x19862c185a8880b 0x1e4620a8a8d0509 0x11f41c287a91281) (w 0x147a40ac6fd08f2 0x158a463c52f070a 0x19740f4867107ee 0x3ac07886c503a6)) (q (w 0xe14292847f01ae 0x194420483470a5e 0x19841ab85ab09e6 0x125424985830d52) (w 0x121437a86fb0dfa 0x151438087910e0a 0x152437f853f0e06 0xcac38384910df2)))))) (q (q (q (q (q (w 0x32c03846618bf6 0x118c15583a30192 0x13a433887c106fa 0x197421884c106ca) (w 0x17c2be857f088e 0x3d404380b50d8a 0x11e423e80d71282 0x1bfc3788705082a)) (q (w 0x19842ca85970b26 0x121438383b30dfa 0x2052038c32b0df2 0x17ec2a28701082e) (w 0x114c34684850df2 0x19861a484448557 0x1c1c038832b0555 0x1bee20a89428557))) (q (q (w 0x1bec38285930555 0x1c1c24280710892 0x178a038c32b0df2 0x1c432c42ab8602) (w 0x1be420b8a2880e3 0x1c638380710656 0xcae03885c50e09 0x15fa32cc013036d)) (q (w 0x27d42bf479184d2 0x13c41b384ec902b 0x250e1ed84b691ff 0x16424c7c5c70e01) (w 0x172437c4a298506 0x16941cf8a36947b 0x105c4834a7b8982 0x1c142e886f3151f)))) (q (q (q (w 0x2042234a9180e2 0x1754380828506ca 0xd9408e84469527 0x4ec06b86fb050a) (w 0x3dc36280f10d52 0x1bcc4c7841508fa 0x105437d847d1526 0xbda08ec0711522)) (q (w 0x24cc28e898f84d2 0xd044ea84a101e2 0x171c3808285067e 0x1bcc19584150dfa) (w 0x28f4038811d0b96 0x23c046407180e2 0xcae04382a8823b 0x169c2f14a3d8102))) (q (q (w 0x1fe604587f88b4f 0x149c28f81cf0a71 0x2a4e1b18a889523 0x10fa54ac3511511) (w 0x9941534a978832 0x2a6e1bd83c09533 0x1aa454ec4950969 0x2a862fe8070953f)) (q (w 0xd1a551c2b1065d 0x204a552c499092e 0x1b140a786a901d6 0xeac52d4aa7826a) (w 0x71a52dc51f0a4e 0x11f230bc6170c46 0x125435480eb082e 0x2a8438183db096a))))) (q (q (q (q (w 0x273409646238d8a 0x1b1431180f5026a 0x2aa61ed84b48c47 0x188c2428aa10e06) (w 0x554553868c8c47 0x143a311c6f90c46 0x56c32a45dd8bba 0x112425b465581d6)) (q (w 0x111401b8970954f 0x10a43e049718266 0x2ab6297851e9557 0x2abe22d8457068d) (w 0x13aa558c4490f61 0x140c5414ab38a06 0x10bc1d2878e9507 0x12140a284b48f1f))) (q (q (w 0x2a86550870307b6 0x2a7c328c4170ca1 0x17f438183db028a 0x17742024a9f80e2) (w 0x1be20cdc19b076a 0x188c5508623153e 0x101601a8072876b 0x12d22eec263055d)) (q (w 0x17f438183db099a 0x1c61da848b00e2 0x15ea1dac40306f1 0x106c2bf44038b72) (w 0x11e2311c2670b73 0x27f2381c3ab0742 0xe941a34a9f8136 0x2ad613282f29543)))) (q (q (q (w 0x1c0255bc0810551 0x97c2be4a35946a 0x22c2bd4ab98b16 0x2a0a55ec5791577) (w 0x296c4934abf8982 0x2b0e1a984ea9583 0x19c402889cd0261 0x4d409f81530d8a)) (q (w 0x3ac028812e939b 0x54c36286a90ce2 0x2b1609a813f0292 0x12ca563c4290f71) (w 0x278a4e6c68d139a 0x1952564c449099a 0x1b143388461154a 0x5140ab868d0d52))) (q (q (w 0x12cc37e8ac5029e 0x1bdc2248ac90df2 0x2cc43d465580e2 0x2b260f781d2958b) (w 0x8e611c86150c51 0x18a621a842d0f71 0x2a22565c5cd0cc9 0x1e4c5394acd86a6)) (q (w 0x1c437b8acd0dfe 0x1c142e285fd0caa 0x1b144d386708cab 0x53c0a281570d52) (w 0xe1c56046719412 0x282614182f2934f 0x2732539caa508fd 0x1bf441283830f52))))))) (q (q (q (q (q (q (w 0x273622480710dee 0x2b1a567c34d1511 0x27345664ac7885e 0x11124e6c0710dee) (w 0x12c42248453142e 0x1bdc1a989cd07aa 0x285e32a870700e2 0x19543838593144a)) (q (w 0x2b4638286f90b9e 0x273626689ef1399 0xd1a4f7c3831559 0x2b3c34689ef0a5a) (w 0x1314259844908a6 0x1bf456884cd139a 0x195438380710dee 0x7bc47e81d2899b))) (q (q (w 0x13141c3851f0a4e 0x1c437b84cd142e 0xe1c49287b8899b 0xd0c540831c8d1b) (w 0x291c1b8838d0322 0x26aa492cacd104a 0xd1c0c88409016a 0x2b3441283710702)) (q (w 0x2324e6c1a90dfa 0x160c41a40918122 0x285e1e38478906b 0x6a438085cd1249) (w 0x1be41a984f11586 0x15741b687bc924b 0xdb44e6892486db 0x1bf41a98ac309e2)))) (q (q (q (w 0x1bdc33884b286db 0xdb437b492580e2 0x1334263865500e2 0x199437f436d8e0a) (w 0x133438085cd06da 0x1c1432a87070b26 0x13dc0c084de86db 0x1336136862a8303)) (q (w 0x133a142c34d0509 0x24e2267c63d0cc6 0x27d42be44df873e 0x18ae2248acc89ef) (w 0x133a32ac0710dee 0x276a139c2730846 0x16242bc44238832 0x9cc2ef44cf8816))) (q (q (w 0x108c37842738bca 0x198e37f84490b3a 0x2892142c285087d 0x3e424149cd8cc6) (w 0x1be41c389db8836 0x27342e585c90de6 0x1bdc1b689250caa 0x1e4c3318a3500e2)) (q (w 0x1956492836d0caa 0xa12331c3830f3d 0xe0c1e642858832 0x235e1f688d68f3f) (w 0x110a492c3f1127d 0x171c33249cd8832 0x17f438346658e02 0xe3441246558caa))))) (q (q (q (q (w 0x1bdc33889f88e03 0xd3451f467180e2 0x1654142866493eb 0x1c437b8acd0dfe) (w 0xa162c0857c80e3 0x19541b6867100e1 0xdb6125857080e3 0x1a3232ac4fd1585)) (q (w 0x12143284665890a 0x122c37c84950d52 0x160c2d5407180e2 0x1aa620d847c8ce3) (w 0x21446646f781de 0x22404089aa8dff 0x13ac1b887bc944b 0x291e1a78ab2946b))) (q (q (w 0x4aa556c1a30321 0xd3454b4ab381ce 0x2b4613482f2952f 0x178a569c34f0989) (w 0xfa42584ad5892a 0x2b66028813095af 0x14e23dec4c10f79 0x1a3a56dc59102ea)) (q (w 0x5140aa86c7014a 0xbe417a870895bb 0x2b862e9871695bf 0x2b8e38b85450e19) (w 0x29f2572c3530fd9 0x2b9e224846d0802 0x78c1cd842504e1 0x3f607f80fd033a)))) (q (q (q (w 0x226a0f1c0dd15cd 0x51435586c715ba 0x2b7a138c135029e 0x204a1cdc3311336) (w 0x2b760ac842581ce 0xe6c56fc1b90421 0x2b9e4e986aa8737 0x7444c74ae982b6)) (q (w 0x14fc2a0881895d7 0x9c42fa84b695db 0x2064027867307ba 0x122c0f34aef8de2) (w 0x1c6c38783910b06 0x103420c8417068e 0x112c222844306a2 0x2cc5778449089e))) (q (q (w 0x20642a285490e2a 0x17a4388870b0e26 0x2bb438c85fd0e3a 0x105c4e3870e83cf) (w 0x2cc56689ab0892 0x15342a5870d0e2a 0x79e2fa827103ce 0x278c38780f50735)) (q (w 0x8ac0f380371096 0x7f4030805b0766 0x4b407386aa95db 0x120a577c135029a) (w 0x2bc620b84470796 0x2bb60598aef15d9 0x2b9a579c2c10e39 0x9c4574812d01ce)))))) (q (q (q (q (q (w 0x2bb43398051119e 0x233c4a14ae78166 0x212c2fd48cf8e1a 0xecc56687150b32) (w 0x128c0fe81e700b6 0x1c6c20b870f0b9e 0x2cc22484430832 0x8b41cd4ae995ce)) (q (w 0x114c38e85fd0e32 0x2ba418c815d0d1e 0x110c044812d026a 0x79c01b8ae70892) (w 0x123425a41e78166 0x129455384428737 0x2b9e0e882f6954f 0x2a9c20b898d0e1d))) (q (q (w 0x206425283dd15de 0x1bc4059804f0ce6 0x114c4f141e783ce 0x2bb6224844295d3) (w 0x1c3c251848f13f6 0x56c35580f50112 0x19cc0f380810262 0x128c07a870e95df)) (q (w 0x175c0f184b295eb 0x58c3878709091e 0x39c07a80f30d56 0x1f6457a8aef00c2) (w 0x8dc19841e383ce 0x39c0a586aa95eb 0x1c220a5caef03c6 0x2cc09941e38b96)))) (q (q (q (w 0x2bde0f3814b15df 0x87a44cc5c71131 0x8b41984af9917e 0xafc182832e95f7) (w 0x89c114860695fb 0x14b449b844495ff 0x1124229868f0152 0x24de259871d0e26)) (q (w 0x5b2580c0e10c11 0x29ba581c2270452 0xe0c3d04a6f8b32 0xbd413b82f6960b) (w 0x2c26389817a960f 0x1b1a585c3dd0ce5 0x1124516caf7145a 0x17f438c4b0d8bea))) (q (q (w 0x16a2588c53f161f 0x15242f784930922 0x1124388870b0a7e 0x1c742c18b0d06ae) (w 0x1c5c3d3871b1622 0xd942a487150a8a 0x1bdc536435786e2 0xe1c38b85430e2a)) (q (w 0x125438786ab079a 0xdac1b283710916 0x29b624283570e1a 0x19ca586c143093d) (w 0x1504378805315ae 0x8645564ad78bea 0x158c28b83cc955b 0x2c4c56b87189627))))) (q (q (q (q (w 0x13bc275870d155a 0xdac22483d10e2a 0xdc453683570e1a 0x27ac3394ad786ca) (w 0x1f0c40c80530d8e 0x1c5c2a386f113d7 0x17d4224871315ae 0xd5c38683650682)) (q (w 0x1c4c4f54ad794da 0xd941a085f50892 0x1bc453683570e1a 0x13da1abcad70a96) (w 0x28fc21784310852 0x158c1d0834709ef 0x13ac27784c7155a 0x14ec38c83570e26))) (q (q (w 0xf441e685430e2a 0x27ae38b85450e1a 0x118c05484191355 0x13de1a184f6947f) (w 0x19c438d4a3f947e 0xd5c2f78449147e 0x1c7427985450e1a 0x14ec38c89eb09fa)) (q (w 0x19c638b85430e2a 0x15e24f5c5490e19 0xd1c536c4310852 0x127a56bc4c1118e) (w 0x24da589c5f50892 0x2c4c38c85fd0916 0x19c44bd870f0bea 0x2c4e57b86c70286)))) (q (q (q (w 0x17f42458271126d 0x14c37885410e32 0xf443878b130ce6 0x24de33885f512f6) (w 0x271e13885f5138d 0x1aac589c30115a9 0x87c0e880ef0e12 0x35c2c18a4b0bd2)) (q (w 0x1c3c56b847d0e36 0x11243898243138e 0x19c41ab85f50bee 0x10a42178af70d8e) (w 0x153437885490e2a 0x1c6413885fd0e3a 0xd0c49b870d0a7e 0x2b5e4e3870e9497))) (q (q (w 0x19cc32e80d708fa 0x10a449b870d1496 0x17dc2248343085e 0x1c3a49bcaf70d8e) (w 0x2a422389c7082e 0x1c642fe844908c6 0xd1c3cf870d0a7e 0x19c43898357126e)) (q (w 0x17dc071865c8ce3 0x1b1a49bc70f0d8e 0xf542248af70f62 0x90c10f46718ce2) (w 0x2c560e882f49497 0x29b258bc22b1335 0x6541114b198982 0x15944c24b1b921a))))))))) (q (q (q (q (q (q (q (q (w 0x11242458a2c963b 0x12145164b1f8bea 0xe1c2fa8449124e 0x88a516cb1f0e1e) (w 0x1c5245dc2211176 0x28b438b854306a6 0x2c443864a2d8ce2 0x90c1104b11945a)) (q (w 0x19cc1ee87c4963f 0xc4414347c58486 0xb4c07780f9010e 0x13b43d4818b1612) (w 0x1c3c23c847d0a2e 0x1f142b18531138e 0x151438b85f50892 0x14fc38c85490e2a))) (q (q (w 0x28b4386854d0de2 0x10c4219842f1622 0x1c4c1ab83470852 0xa1c1ea8ab0850f) (w 0xc460c584ec850f 0xa1c1abcaf70d8d 0xb0409f880a850f 0x1ea43478af70d8e)) (q (w 0x139c10e81d10e12 0x112438982870f8a 0x1c5c33885f50bee 0x1c642a487150a8a) (w 0x1c342a686f10a7e 0xa1e588871d145a 0x158c27188c715ad 0x1c6429785490e2a)))) (q (q (q (w 0x1f142a287170a7e 0x1c642a686f10bea 0x11e449b47c58a7e 0x2134339870915ee) (w 0x1f143c7839d07ee 0x1c4c143852f0872 0x151438b86710892 0x1534378853f0e32)) (q (w 0xf42143ca2d0e1a 0xe741c6467180aa 0x14841d08388871b 0x6a40ca47c58a4e) (w 0x16942608a5c9017 0x97c2c5857a926f 0x28b62f985ae938f 0x2c2a52ec18b0439))) (q (q (w 0x20663788819009e 0x43c08881f50065 0x2b5e1bd846e9563 0x2412585c0810905) (w 0x21f40be81851176 0x20422383490796 0x12ec3f8847711ce 0x21f616c88e91212)) (q (w 0x11d443e89070d91 0x21f625387f108ee 0x1b6c2bc85810c05 0x23a426c84c310fa) (w 0x23c455786dd08ee 0x1fc447383810f52 0x1b5223bc4a710e6 0x129c4738477144a))))) (q (q (q (q (w 0x180e51288e688ef 0x21f6223893b142d 0x1fc41a384091616 0x251a50bc87311ce) (w 0x285c1e3843f0f1e 0xd1c20488e710fa 0xfbc1f987f110e6 0x20423d487d91ce)) (q (w 0x110c58587f0928f 0x13d42f884dc942f 0x279450b44dd8dba 0x13d643987f1068e) (w 0x1b224f2c4790fe1 0x35c3f880f91292 0x3e444f86c89293 0x252448485250372))) (q (q (w 0xeac352848301ae 0x1e8448289e5154a 0x21cc2f585f909ea 0x239c49f88e70fe2) (w 0x70428844f590fa 0x227e45b85248a23 0x13d63f8841709e9 0x1b6c413c8a9104d)) (q (w 0x15fc35288b7955e 0x20404380ef0886 0x23a41a984c3082e 0x21f4439838107a2) (w 0x24fe47387f109ea 0x2a9435285fd104d 0xd1c4bb86db08fa 0xd4c47484c30702)))) (q (q (q (w 0x105c1e8834d127e 0x1fc447384f510fa 0x10bc23e482790e6 0x25261c0893f868e) (w 0x6442be81710b21 0x285e27584ef098e 0xdc450b88d310d9 0x17c42fc89490682)) (q (w 0x26c029890511d2 0x1b7415d80830102 0x240c478843f155e 0x2d447a88730702) (w 0x105c41383cb088e 0x209e47387f109ea 0x111c23b80b511e9 0x137436d4477887e))) (q (q (w 0x21c221857f155e 0x264a26ec4170102 0xd1c26e897710e2 0xd4c1a6886d0986) (w 0xe041bb88730692 0x209c36c88e70fe2 0x137627a88e91212 0x1b74534857f0db5)) (q (w 0x111c2248aaf0106 0x13642618417087e 0x239c3f8838110e6 0x209c36c84f511d2) (w 0xdc450b48d389ba 0x28d426384f7147e 0x111c55780b50106 0xf440298417159a)))))) (q (q (q (q (q (w 0x13de3f888e710e6 0x137427b88d310d9 0x13d44748381104e 0x13763f888e710fa) (w 0xc0427ac2f30d91 0x17e423b832f05f2 0x10fc3d488f102a6 0xf3426e866f10e6)) (q (w 0x2d447a82bb0106 0x1b743d488f1088e 0x239c439843f155e 0x209e4a387f089ef) (w 0x1e3c413847708f9 0x10fc22387f109ee 0x1e3c41344f790e6 0x111c27b8381079a))) (q (q (w 0x1fc44738873087e 0xcbc3dd88f489ef 0x1b642fe88a90ada 0xc0c36d88711132) (w 0x3e404386c90afe 0x136426189090bf2 0x2a94352814d090a 0x1fc447384f7069a)) (q (w 0x120c26e866f10e6 0x13dc3f8843b13ca 0x5345858442829b 0xc0c27a414d8fe2) (w 0x1b64295895905f2 0x17f44548a5489bb 0x110c36d808309ba 0x2a9421789750d4a)))) (q (q (q (w 0x24242f5848508ea 0xe041a384d90986 0x1fc40a68873069a 0x22da23ac8e709ee) (w 0x21c35284431476 0x11d423e80ef0102 0xe041a384d90986 0x1fc40a68873069a)) (q (w 0xf320a6c8e709ee 0x105c3f8447587e2 0x10fa0a6c14d09bb 0x13d63dc897b0f1e) (w 0xc0c1a38703113d 0x3e422186c9085e 0xd3455286a50102 0x1ee424180d709ea))) (q (q (w 0x17e40a688e909ba 0x1fc447388730bd6 0x13760dc8514829b 0x2abc36e88a90b55) (w 0x13ac2798a890892 0x21cc2f886db098e 0x23a40a686d506a6 0x13d647387f10702)) (q (w 0xaec1b888c509dd 0x23c421788f5068e 0x11f404d80b50dba 0x26ac23b8aaf0f52) (w 0xe0427a84150f0a 0x1fc443985f10bf2 0x239c0a686d506a6 0x1e3c20b847a88ef))))) (q (q (q (q (w 0x20943f888731512 0x11dc30188e706a6 0x13c20a6c14d0daa 0x25044994477918a) (w 0x29b44f08a3a88f7 0x13de0e0851489eb 0x22b20a6c4a70299 0x8944bc456d8382)) (q (w 0xcba301c1350442 0x9dc18947f1856e 0xbca436c1f1104f 0x2cc0a648718106) (w 0x11fc2158aa090e7 0x227e1b1887d8906 0x2c6c0ca816f03ad 0xe341e848ad9176))) (q (q (w 0x111245bc95f071b 0x532462c3d11556 0x2152469c8d1128a 0x105c49548e78166) (w 0x15e413c857e91d3 0x77445348f1882a 0x229e064846283bb 0x24fa47ac2371335)) (q (w 0x111c221895306ca 0x24260598417120b 0x251e46880f50299 0x53249fc953127d) (w 0x234425287451212 0x63c1564909928e 0x252602a87f6928f 0x25124acc17d053d)))) (q (q (q (w 0x25e60a6890900aa 0x58c40182430eb1 0x16fc06489190d2e 0x17c458d821f0552) (w 0x11245128915010e 0x39c09880890886 0x15409984a312f2 0x10124f2c14d1212)) (q (w 0xb5c0b1834302ea 0x16fc064899708c6 0x1d6a202c2a90312 0x14742bf88d991b2) (w 0x85c202870f115a 0x4c430189e50372 0x21c079872301ae 0xf1c07386b3144a))) (q (q (w 0x2242218447069a 0x53448480550266 0x1d62202c4a312f2 0x17c40b1880307ea) (w 0x257c3fa893d0262 0x110c22480e7080a 0x242402a81330112 0x25e42518697029a)) (q (w 0x1c8c06b88d88feb 0x16cc2c848ad81e6 0x22b42be88d98862 0xd4c387819502e2) (w 0x22b6044808712be 0x16fc06487f51231 0x27940dc88ad0552 0x22435984430c06))))))) (q (q (q (q (q (q (w 0x1c8c09880e7010e 0x101402a813301e6 0x24242518979029a 0x180e0648162880b) (w 0x10160a680b30809 0x5340598a250259 0x6a40c847f591a2 0x4aa0c8c4eb09e2)) (q (w 0x1440568a7d0112 0x55c0aa867b0d2e 0x202422f894a915b 0xae434b875d015a) (w 0x1f62404c14d056e 0x10ec56c42d585aa 0xb540ab88ad0cf6 0x24660aa8696915b))) (q (q (w 0x4b216ac0ad05aa 0x202445682d5125e 0x53216ac8d1029a 0x1fd63fa840512c6) (w 0x128c3fa82d50e1d 0x1fd604780d085ab 0x20262938ac90a3d 0xb52456c35309e1)) (q (w 0xb56439814d10aa 0xf3a42ac34909c1 0xd1a44fc3d3113e 0xd4c0c848d186a2) (w 0x25e625c84e092bf 0x223c3ad49e58afe 0x17d42fc830313ca 0x61406b85eb0be2)))) (q (q (q (w 0x1c3c20284a30df2 0x111c1a484a30d66 0x21c04489150f6a 0x3d4512891301ce) (w 0xb540a68123080a 0x17c6116881a8bd7 0x19ea489c22d12fd 0x128c37c4a178946)) (q (w 0x5344398132947f 0x2b0c3b045eb8bd6 0x28fa439c4d109a6 0x23144d54a3f880a) (w 0x1f0a462c353126a 0x1112534c4290872 0x266a536c37106ce 0x17ac4694aa1844a))) (q (q (w 0x234e0e082de8bd7 0x24fa555c1f70a71 0x24fe223844306a2 0x842564c4490fb9) (w 0x105c49f4b11845a 0x2c8e20c84c69643 0xb54093812515e1 0x2c960a685eb1212)) (q (w 0x1112593c22b147d 0x17e44714b298892 0x2c9c51f80370bea 0x17ac4848051142e) (w 0x2022471cb25029a 0x22c26284470796 0x79c3da826304ce 0x49c202891511c6))))) (q (q (q (q (w 0x2c940a6890905aa 0x15742ff4b2b8bd6 0x29b42dd83470f3e 0x26ac56684ef0852) (w 0x5340938b2b06a6 0x17ac414890905aa 0x2c8c2784829964a 0x2442591c3531356)) (q (w 0x79c3da82630ada 0x245c591891511c6 0x2c9451f8a171052 0xb540938037080a) (w 0x5342f5890900a2 0x1016231844283cf 0x15b6206842f0885 0x200619f880113e9))) (q (q (w 0x17ac0288b27142d 0x17e41098909029a 0x79c0be80370bea 0x242457885eb147e) (w 0x5342f58125024e 0x214099414d85aa 0x20c15341e781ea 0x15f22f5c2ad05ab)) (q (w 0x8ac19845f5810a 0x238e0be894e9053 0x149a3ddc7bb065d 0x19ba484c5210742) (w 0x19e2488c0410096 0x244648886cd007a 0x48248ac9e30eb1 0x8b443b49178096)))) (q (q (q (w 0x1b3406c86b0929f 0x36435e49f58e42 0x148250bc72d0db2 0x2aac17a4a3f8a62) (w 0x282a555c9090a42 0x3dc17b4a0b8b96 0x207640e86c695e3 0x5ea591c0f51025)) (q (w 0x20fa592c6d3107a 0xa1436d483f8636 0x2245768a65145a 0x87415182a105ee) (w 0xac4592817b03d6 0x1b2416482c510d6 0x20fc16686dd062a 0x7c441e42858da6))) (q (q (w 0xb14435828502f6 0xc54364883f0592 0x1b4c0bd42858da6 0x2cae2478898964f) (w 0x177a596c1cb02f5 0x28ec3fe4b2f891e 0x123c4b64b318af6 0xa1618d82849667)) (q (w 0x226259ac4951069 0x65410e4b378916 0x2cee07981329673 0x3240984b3d814a) (w 0x1540c94b3f94fa 0xbdc0f582f28327 0x2d0e1ee84b49683 0x2d16157808714b1)))))) (q (q (q (q (q (w 0xbc25a3c4c109d9 0x69410e4b4984f6 0x1541c54b4b8356 0x29f25a6c48312a6) (w 0x22c142812d0192 0x73c3fc4b4f855e 0x2d0453b4b5185ee 0xb2416283190fe6)) (q (w 0x2cf25a0cb4f0542 0x2a725a9c2f70436 0x2d5609a83dd0bf2 0xa123f5c7eb0265) (w 0x2d543564b578266 0x13c33a812d02b2 0x2d4c3f5872116ae 0xa145a782a11682))) (q (q (w 0x242c17a47eb862a 0x12345a1490b8396 0x20642fc839a9683 0x2d3e18b8319050a) (w 0x17dc1e0837711f5 0x2d3c38780370bf2 0x56442588190d56 0xa140968133026a)) (q (w 0x29418b87eb0632 0x9d45a447eb850a 0x1fac0a5828491f7 0xfa43a5414b862e) (w 0x55c1cd4b4987ba 0x19d4356872307d2 0x3cc07380f50e5a 0x8f411d83150bf2)))) (q (q (q (w 0x2d3e14287eb043e 0x1ab439181571681 0x39c07a86750e42 0x13c18a85f901e6) (w 0xa143f58b4f00aa 0xa1407987f29683 0x2cfa5a0cb410fd6 0x1c9c0bd4b3f8156)) (q (w 0x2d045a9c0f3169f 0xb2416287eb062a 0x2cfa5a0c2850296 0x21c04482af0436) (w 0x2ac5a080f30fe6 0x52e14287eb0296 0x26a451b839d1011 0x7bc51284e900b6))) (q (q (w 0x7643da81ed03d2 0x3d4092821b03a6 0x110c1b28087055e 0x49605b8089088e) (w 0x76605b81630261 0x1cc16b83ef155d 0x5d40bb81ed03b2 0xd5410b8997034a)) (q (w 0xd9405b82af031e 0x29944f2872e83b3 0x5ec39482c70e62 0x1fcc393818f03b2) (w 0x17dc2f98125062a 0x5f4073814b0562 0x112404382af034a 0x22422383490886))))) (q (q (q (q (w 0x90c3014125816e 0xb1c39888030e5a 0xc54348872916a6 0x694073814b0be6) (w 0xabc0c781310892 0x2dc0448443010e 0x76411d816283b3 0x494073814b043e)) (q (w 0x4963f980b70262 0x766495818f00b5 0x1fca0c9c9ab0325 0x4940c9892b031e) (w 0x21c04482af034a 0x114c3444125816e 0x114c34b42178d82 0x17e44e442858eba))) (q (q (w 0x180c22489708c07 0x17dc390867507ba 0x13c09681350bf2 0x2dc09287f700aa) (w 0x1ab2092c7f3062a 0x112430145f9891a 0x39c42846038886 0x200e20c892a8fd7)) (q (w 0x2142092c1250fc5 0x265e092885181e6 0xabc4d4c21b05ed 0x24a422149c984c6) (w 0x120c4a9838a9253 0x272418b867293cb 0x3cc0598133009e 0x2d344a249c9824a)))) (q (q (q (w 0x29960e880f7082e 0x98c22185bf05a5 0x494059814b1252 0x228418982f29683) (w 0x4945a0808b0396 0x2bda5a0c12501e6 0x49c10d85dd062e 0x4945a080e915de)) (q (w 0x1c3a093c12510a2 0x180c4254aef862e 0x180c0ec85dc8c07 0x265c09a89c900c2) (w 0x494079813300aa 0x22c17b46038166 0x49409380f30c06 0x2b342e08ac2824f))) (q (q (w 0x212e18c8a768c07 0x7624cbc48b1069 0x4cc0d2819302b6 0x214413185dd1252) (w 0x212a0c9c0b701e6 0x1eb41318b511142 0x2dc07985dd034a 0x49409387ad0326)) (q (w 0x16c09941258296 0x122c24a86b2824f 0x7662c1874c8327 0x16ba425c1930965) (w 0x12ec38a49298892 0x29de57b883e9393 0x28ac1794b41862e 0x26361f4898c9457)))))))) (q (q (q (q (q (q (q (w 0x1f125a6c0ed05e5 0xc5c58447c583a2 0x2d4e18b86aa96a3 0x29225aac1d10a4d) (w 0xc5c38d4a498b02 0x120c04582f296af 0x22a45164b5981f2 0x2b44044857c96b7)) (q (w 0x90411e8b2696bb 0x15f459986ce96bf 0xc3404486a501f2 0x99417882f705f2) (w 0x2d860e68a3e9667 0x2d2a1fec34307f9 0x2c9a5b1c16f03ae 0x33a5b2c245048e))) (q (q (w 0x12a454d4b67802a 0x2da601b821e9537 0x27da1a5c5d70695 0xfe41a34b6b829a) (w 0x2db6078847c87f3 0x17040d983710a15 0x2dc624586ce96df 0x1e9a5b9c3ed0f3d)) (q (w 0x20225bac37106ca 0x9a45938b778316 0x13042bc857f0b16 0x1b142a08b1096f3) (w 0xf3c41f818b006e 0x1b642d284ed074e 0x27bc1c18505143a 0x16242c58347164e)))) (q (q (q (w 0x130455d84c10da6 0x2802362c1b9069e 0x1b140f785a50706 0x2802362c34f0da6) (w 0x130436986c51212 0x141427646c5869e 0x28765bc8b271403 0xd1c1c185a50a66)) (q (w 0x1b142bc85890b16 0x1b161a784c10da6 0x4542e48b2f0d49 0xa0c20d80890d9e) (w 0x1fc55e85810b22 0x14a41d583af13aa 0x1b4c1a183830b4a 0x2ddc2764abb8982))) (q (q (w 0x7bc1348b270a02 0x13042d28527126e 0x4544f386a4926f 0x92c0e984fb03da) (w 0x13ee40e86c90b92 0x2d7c59385010ac5 0x13ee28d84fb16c2 0x122c27d89550a41)) (q (w 0x45435244fb8b92 0x14e44b781f903ee 0x257240ec5c90a52 0x25560b781cd0a16) (w 0x62c27681af0441 0x214c4aa8b2703a6 0x21c36484fb103a 0xf2c1e3826904ce))))) (q (q (q (q (w 0x163421b86cf126e 0x104c2bc87b90b02 0x2aec1a389751476 0x1304369834f0d8a) (w 0xe241a189d4878f 0x22c0438083127e 0x10de1e384c10da6 0x10dc27dc4190afd)) (q (w 0x163449b44378982 0xd0c51d840b0af2 0x1b4c20c89d50982 0x287221bc4370982) (w 0x10dc26085a503de 0x1b6447c86cc8b4b 0x24242d283770bfa 0x16241e386d3068e))) (q (q (w 0xd4426084370b16 0xd0c1c443c78832 0x13041e38abc886f 0x14bc27f8346878f) (w 0x1b162c58abc8b4b 0x275240ec2a90321 0x1b1455e858d0832 0x20722c6c4c10da6)) (q (w 0x10b42ba85910b6e 0x6a42c68b27039a 0xf1c27880850f4e 0x1304045857b0982) (w 0x16de13381908aeb 0x7342db85750afd 0x13c40d4858d164e 0x15d61e387a70982)))) (q (q (q (w 0x169459382611475 0x13c40d486d3147e 0x15d429083c70f4e 0x16243de41a98982) (w 0x140c1a3458d8682 0x22c2bc858d13aa 0x24241e387a70da6 0x16360d484c10aea)) (q (w 0x28ec1a3850315b5 0x24240d4858d0af6 0xf1c3d385750a42 0xf3a0d4c6d30982) (w 0x172c36443c7870e 0x15d6229868a8a07 0xd2a2c6c0b11689 0x21bc2b545a5891a))) (q (q (w 0x130c2bf45b79152 0x1ef60d486da8d8b 0x4dc510481d8daa 0x24de058888090a7) (w 0x2556242847d0325 0x19ba320c6270c81 0x1c324aec14502ae 0x14924b7c71907b6)) (q (w 0x3641704a1d874e 0x12c3864a218606 0x14de26a85369577 0x279a513c4d3144d) (w 0x12a44ce49e78b92 0x2a4e1b58a92933b 0x602255c4ab0fcd 0x12944a141818b2e)))))) (q (q (q (q (q (w 0x14462ea85108fcf 0x244a4a1c87513a9 0xc645884913862e 0x2b6e0a789d293ab) (w 0x842588c4a30969 0xc5c4bf4b2f8632 0x282e18a8a0a92ff 0x1f4a5a2c5451535)) (q (w 0x165c23b4b5f8632 0x2dde25184b288ef 0x2b3a18fc31f0955 0x129455444ab88b6) (w 0x2d761348b5c9553 0x28ca288c5470a21 0x15144cf4a338946 0x29862528a60933f))) (q (q (w 0x21a2333c4a90ccd 0x15445b4b7982aa 0x29ae2e38a6a916f 0x132565c5991595) (w 0x15ea026c6050c1e 0x22322c8ca3b0b22 0xe1c44f46058562 0x2dee273880a8c1f)) (q (w 0x146e28d81ef03ad 0xe225bec3031069 0x22c4954b7f873a 0x2e0e0928b818552) (w 0x29625c2c2770551 0x99c1574b8781ce 0x2e0a5c5c0b11713 0x23fc2854b83816e)))) (q (q (q (w 0xcac52c450b89da 0x13c3ec48ff8162 0x2e3e0588130971b 0x14825c8c0ab0259) (w 0x242429c4b9383a6 0x1dbc0bd4b958a42 0xcae058832a972f 0xaa25ccc0b1109e)) (q (w 0x1641104b9b824a 0x2e7e0e6821c973b 0x1ca1d0c3a11139 0x2bc154407380a6) (w 0x2e8e1328b309743 0x5ec3b785830ed5 0x2e9e268817a974b 0x163a5d4c25702f5))) (q (q (w 0x160c3bf442d885a 0x1afc247875a8b1f 0x2eb62c1871c9757 0x15e25d7c1d10c39) (w 0x12545544bb1882a 0x2ed604e860a9767 0x2ea25dbc0f108fd 0x2ee617b82f5061a)) (q (w 0x1b625ddc2f91131 0x2041774bbd8bfa 0x8740f882630bba 0x2d44b44bbf8396) (w 0x2f0618a86c9107e 0x20fc5e1c0b50bb9 0x2d6a5e2c3150d92 0x15ea5adc6dd0562))))) (q (q (q (q (w 0x63c59384c304fe 0x20fc1328bc10312 0x1b2443581cb03a2 0xb1c5ad4bc1862a) (w 0x20fc0e58189164e 0x2d6e43583150d92 0x2d6c22488550889 0x63c15186d510de)) (q (w 0x7442fb85f302fa 0x159443583150d92 0x24e2151cbc5107e 0x2156221844706ca) (w 0x1b2459580f90d9d 0x1a9417c82f7062a 0x72c18a86c9061a 0x21be18a86c910d6))) (q (q (w 0x17b42908b330989 0x7c410e818f03ee 0x2cae18a86c90396 0x2cac36b886f1779) (w 0x72c0f8821d0542 0x1b2413d8b2705ae 0x21be435814b062a 0x72c17882a1177d)) (q (w 0x21bc43583150d92 0x2cae04082ae8543 0x2e8c151c2a30db5 0xc5436481d10986) (w 0x63c5954b3390d6 0xbc41798b331657 0xb1c43583150d92 0x21bc1508ba9164e)))) (q (q (q (w 0xa8618a86c90da6 0x69410e8bc10545 0x20fc150886b0356 0xa8e04082f68543) (w 0xc5436482630552 0xbc2437c83f0542 0x7cc2904b3384c6 0xbb455b4b5b972a)) (q (w 0x20fc15083150d92 0x98c1794bbf90de 0xc54364883f1783 0x2d41544bbf977e) (w 0x2f1e0c782a6978b 0xa845df82e71789 0xc54364886f107e 0xab40c68ba88543))) (q (q (w 0x29242f1486f8552 0x14f436a4a4988da 0x1b6c0d486d6977f 0x2f2e2e285c71793) (w 0x2e9a5e6c0b7128d 0x2e9a47dc8fb1696 0x26ca5e7c2c70596 0x160c52a4a099412)) (q (w 0x2f4e3b1817a97a3 0x1c325eac74502f5 0xb8a5ebc747030a 0x151c3b84bd9862a) (w 0x1fcc0384bdb8a96 0x2f7e06c86b297bb 0xb8a469c31511a5 0x17444474be18baa))))))) (q (q (q (q (q (q (w 0x2f7e0718bde911f 0x1caa5f1c37b0c9d 0x1dd22e6c5d10b9a 0x166c14d4be58b3a) (w 0x27143484be784a2 0x27143504be9829a 0x166c4774beb829a 0xc544774bed862a)) (q (w 0x37407186a491df 0x2fc63b0817a97df 0x24124e2c9c50d39 0xdc43c24905882a) (w 0xdac3c24bf386ce 0x20c2be4bf586c6 0x2fcc1a3843517ef 0x105423e8953120a))) (q (q (w 0x2fee25683c497f3 0xb824ecc31513b1 0x92c32342e1862a 0x2e8c2da89b297fb) (w 0x2ffe21887fc9747 0xfd42b14c018afa 0x301609e832e9807 0x156c5ad4c07856e)) (q (w 0x17d4154455b8a42 0x20c2fa4b5b84ce 0xebe1d785388beb 0x14e62a6804b10ed) (w 0xa8243bc03d0f65 0xc542fd4c098636 0x30360a685fa9817 0x303e2a685470e91)))) (q (q (q (w 0x2782608c2650af9 0x5d44a84c138116 0x30562eb846e92a3 0x17cc17d82bf0659) (w 0x306601b831e982f 0x18f20f2c1e50bc1 0xc14521463d8922 0x306e0748a2a9487)) (q (w 0x14845ca81f70c39 0x5344ec4c1d83a2 0x124c248863e983f 0x308e0dc8b949843) (w 0x63c16ac2d5128d 0x270e22789c2984b 0x83a31ec4930c79 0x240c34c278376))) (q (q (w 0xc42614c20f0422 0x9741794c2b8a02 0x16f42f54c2d81da 0x6cc16a4c2f831e) (w 0xb56408818f0a16 0x17aa618c3770c9d 0x3c45334c338562 0x30d617c861c94cf)) (q (w 0x187e303861f1851 0x3032614c08115cd 0x15046064c378b96 0x30ee1588b5e9873) (w 0x22ea61ec41b120d 0x4ba61fc18f00a6 0x14ec4ec4c41809e 0x16862d0832e93b3))))) (q (q (q (q (w 0x16862d085e70bc5 0x120a59dc21b1675 0x37c3004c438a3a 0x28060c58a00988b) (w 0xc541974c478982 0x178a625c3011893 0xe0c2924c4d890a 0x35c4274c4f8a5e)) (q (w 0x6e4112821e98a3 0x315615c8c4a98a7 0x22e262bc0370441 0x28bc10f48b9862a) (w 0x31660508600945f 0x316e06f80490c01 0x28862e583151441 0x17ea447c315111d))) (q (q (w 0x8b44cd4c5d8a96 0x83c14a82de98bf 0xc0418a8aa2852b 0xa52631c14518c3) (w 0xa5618085cb062a 0x23ba0c0c4bf0301 0xb7a25fc2070bde 0x113c25848ef862a)) (q (w 0x319e025821498cb 0x172c24580e31491 0x265e18089969493 0xc54071882b1491) (w 0x734292482b8b96 0x186432584549493 0x7a40f9852488ab 0xfe61fb83f883e7)))) (q (q (q (w 0xb7e18a84cd05bd 0x29ba266c02b00e9 0x1754605464b862a 0x286e0d98a1a94df) (w 0x2aa2634c4490fcd 0x9ec1534c6b890a 0x12c18f4c6d84ee 0x31c60c485ea98df)) (q (w 0x33a639c041165d 0x160c35f436f86de 0x31de18b85fa98eb 0x1f963f2887f0ee1) (w 0x1d3243fc2b9065d 0x1d5a63cc77b0a8a 0x1aaa63dc5c70b92 0x17143ad4c7d8572))) (q (q (w 0x28c6518825498ff 0x1d72640c48b0eb9 0x278c3874c8393c6 0xbdc0f58312990b) (w 0x27b41104c8785e6 0x3226565877c93db 0x1c2645cc750b5d 0xdc0be82050442)) (q (w 0x5a45184c8d844a 0x1b640d48bbe9463 0x30242fd4bbf90b6 0x122c2e485e2991f) (w 0x14ce29985249923 0x1dea63fc5c918fd 0x1ac2649c5c70b8a 0x2aa43bc4c958612)))))) (q (q (q (q (q (w 0x218c0d48860992f 0x5f401282148353 0x14ce0e785329933 0x1d2a64dc53b0eb1) (w 0x1a0a64ec5450a76 0x2d265a4867907b6 0x327e2a6854b0e8d 0x1d02277c50509dd)) (q (w 0x12cc25b848b07ba 0x328e11d821e9943 0x1f9c38c4ca58396 0x2aee55d86c6994f) (w 0x2bce4648af30d1d 0x882654c9e30d2d 0x5ea655c23f0312 0x2dda656c245048e))) (q (q (w 0xae43e94b77891a 0x32c63b5817a995f 0x1d2a639c22b18e5 0x19ca659c54d0a82) (w 0xcbc11586870572 0x199c36b4cb58662 0x2c462458b10996f 0x1af265cc48b0cf5)) (q (w 0x36c3ac4cbb8612 0x165c4c04cbd8d7a 0x1b1c43f86dc997f 0x330e5e486d49983) (w 0x33163a080dd0d61 0xc7a663c18d0bd5 0xc044cd82e30402 0x1d02171c5d701c6)))) (q (q (q (w 0xab2519c6b11466 0x84c199817d0562 0x1aac2cb86c09993 0x33360cc820e9997) (w 0x196a667c1b9165d 0xe662ef85e30732 0xcba266c2450999 0xe4c23745df8bb6)) (q (w 0x32ea1c9c489096a 0x308232dc32f0fa6 0xfd426647d39486 0x33462e5872c9977) (w 0x43a669c0e30e11 0x25c0874cd5805a 0x2540664097892e 0x232e465877c99af))) (q (q (w 0x32661568c990c11 0x1d3229cc28f0a71 0x96c5d04cd98b26 0xc6c171425b858a) (w 0x1f6e3ed82e085c7 0xac0e7853103f5 0x53c0ab866c83f7 0x294e529878299b7)) (q (w 0x20762ce859b1039 0x11b2632c3d918c9 0x17ea1dac46f076a 0x174c3ac4cdd981e) (w 0x17243ac4cdf8ef2 0xc341858b2699c3 0x1d24295874a99c7 0x1ac41858bd499cb))))) (q (q (q (q (w 0x31f663e86c099cf 0x33a638682b90e9d 0x2c2658482b9172d 0x1b52675c3190661) (w 0x1ac2676c6dd0b2a 0x7d40874cef829e 0x70450f41f5861e 0x33c60f4817a943f)) (q (w 0x1b6c679c59b0d8d 0x166c2cc871499eb 0x33dc5f2871a99ef 0x1cbc2ea877a97cb) (w 0x1fb42fd4cf98b9a 0x1d742cb870e99f7 0x1cc42ea877c99fb 0x1b5c2ea86c899ff))) (q (q (w 0x1df42e9875c9a03 0x34162e5872a9a07 0x341e39681c10ef1 0x1202684c5c70dad) (w 0x12c364448186ee 0x16643b84d0b8e42 0x343e2e886da9a1b 0x269240fc5cb103d)) (q (w 0x20743634d118276 0x1b242eb86ce903b 0x345626a8b929a27 0x1cba68bc5cb169d) (w 0x1cc268cc5cb0b8a 0x19ea68dc7090b2e 0x17243aa4d1d8b92 0x34860aa869e9a3f)))) (q (q (q (w 0x348e0a281550d15 0x349638c85970f01 0x349e347859d0d35 0x34a609f813b0d11) (w 0x34a434581490d49 0x34ae3b3817a9a53 0x34b634a84530e9d 0x5ea56bc5d315ad)) (q (w 0x114c3984d2f8ea6 0x1a1c229866a9a63 0x12cc25a8d2d07ba 0x34c669886909a67) (w 0x1ac269ac4950d81 0x122c6994d37892a 0x50c0a9868a9a73 0x19bc09f866a8287))) (q (q (w 0x52435e41438286 0x33942f24d3b8d3e 0x34162e38d049a7b 0x1cb269fc3871011) (w 0x2f126a0c7790baa 0x18a43fe4d4384ce 0x35162458aa88c53 0x34e465c82851941)) (q (w 0x13a42234ca19a66 0x34e609f85869a67 0x126a6a3ca350889 0x16543984d49874a) (w 0xdcc2314d4b8e52 0x353e1a184629a9b 0x35462c985950ee9 0x1a1a6a9c5990f05)))))))))) (q (q (q (q (q (q (w 0xf743424d558b26 0x21cc6a34d578e9a 0x28d437f4d4786a6 0x1bfe26c835310e6) (w 0x110a6a3c4d91a8d 0x354c3bb4d598f6e 0x134c2754d519aa2 0x356e13187b49aa7)) (q (w 0x164c3c04d5d816a 0x336666c874e9abf 0x1dfc6b0c5990ee5 0x1d1c2cc874c9ac7) (w 0x359e05a88809acb 0x2f626b4c3530889 0x175c3a04d6b8382 0xd942314d6d8e42))) (q (q (w 0x1f0a6b7c443088e 0x17e43914d7186a6 0x2ade55b82f28bf3 0x17ea4c3c0a7130d) (w 0x6340bd4d739a32 0x35d6057825b055a 0x26964d285870d65 0x5ea5a6c2651699)) (q (w 0xe145604d778d6e 0x19b41f486bc9583 0x2fa65f487309af3 0x1d3a6bdc0f514b1) (w 0xeba6bec6870082 0x2dc5cd41f983f2 0x2e6e2698bf8875f 0xb925fcc30b1859)))) (q (q (q (w 0xc544f342e5862a 0x2f8618a8be093cf 0x16921dec4a90779 0x129c68845a58946) (w 0x267e2e9899e894f 0x214a3cec0830f39 0x95c50448538646 0x301e18b8c069413)) (q (w 0x26324e1c4a51385 0xc643ca498d8946 0x7ee12281fa8f2b 0x234a5c2c27b1709) (w 0x17bc14a48d38baa 0x30b62a68c72852b 0x32ba43bc14110ed 0x174c50f4c738642))) (q (q (w 0x287e18c832c8ba7 0x932472c31711c9 0x12b448b416982d2 0x12b62a388a2849b) (w 0xed2451c2a11981 0x128c41543b58b9e 0x20ae26085788947 0x31925f3c31517cd)) (q (w 0xc340fd44a5894a 0x2b5e2548ad683f7 0x27fa2e9c3150ba5 0xc9412649ff8636) (w 0x16862f985a0864b 0xed2560c8c71581 0xd041fe43b58952 0x7be0f7817a87fb))))) (q (q (q (q (w 0x192a254c0d717b1 0x64c41a4c658a96 0x1b6409b86bc995f 0x2e560fb8b94826f) (w 0x1d2a424c1891091 0x1e363c687730a92 0x150c3ba4cc1934e 0x17ec4458d118ef6)) (q (w 0x179424289269aff 0x1cac2a187289b03 0x1ae42a186ba9b07 0x1d542a187569b0b) (w 0x362601e86809b0f 0xeba6c5c5c50f05 0xd245314d8d84c6 0x363e1f48cb894c7))) (q (q (w 0x351a6c8c98d0ce9 0x112453a46ff8dfe 0x351e04d832494eb 0x1ca26c9c5450e8d) (w 0x1b226cac72d0a7a 0x12143dc4d0f9a1e 0x36662e8872c9b2f 0x13826cdc5d10e61)) (q (w 0x2f7c36748e391c6 0x2d43e74d9d97de 0x1e0429e87768f9f 0x368605a88469b3f) (w 0x16426d1c1550d21 0xc045bc4da59412 0x36a60ad8a589b4f 0x17726d5c0b50f69)))) (q (q (q (w 0x2586053888312c2 0x26c26d6c15d1081 0xc0439749b1809e 0x36c604582ae9b5f) (w 0xbda6d9c04f02c5 0x168c5af4ccf999e 0x57c0664db58bf6 0x2043da4db7811e)) (q (w 0x98c17b4db9810e 0xcca6dec1d11b77 0x15562fd84b70aaa 0x36fe0a781450d49) (w 0x1b526e0c1450d99 0x3b46df4dc3828a 0x1cb42eb87589b8b 0x1ea456783469b8f))) (q (q (w 0x232c5ec4acf8a5a 0x12cc53a846c9b93 0x9f406382d688db 0x108c157808d0312) (w 0x2d413384191a86 0x9f62e4875c818f 0xa825c8c1591721 0x2f026e5c31b1b1a)) (q (w 0x359c158832f05f2 0x130c6d24dcd9b96 0x369613282f703a2 0x16826e7c9af0ea9) (w 0x374e2458dd18602 0x152c39489970ee9 0x37346a88bdd13e6 0x27ce1338daa932f)))))) (q (q (w 0xc9c5164997932e 0x1cbc2c18c91064f 0x25245c14a2d862a 0x158a6d5c31b0542) (w 0x1cac5a7823d0a62 0x36ac4028acb058a 0x1c9c394872f1a62 0x122c2c182aa900b)) (q (w 0x132463088049b57 0x22c6d88bc50312 0x11245768445081a 0x265c6e680b513c6) (w 0x13264cb80c70bfe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(29,3800452661534907310087),(38,193138595101796550231355113478),(56,95663820357678),(57,62871780364736984255660168),(72,7859258829188887683222),(75,66196547657538609962229900),(99,1117026310533013658),(126,9135411188751258165245873797788206449078548275226),(142,7748434238013682426006),(146,12416442431),(147,7600842272125008134288),(148,5866758253904959512718),(155,8855148809891132743705),(161,86871620321313),(165,12416393279),(166,95),(180,2028404386284037923462673126735878),(182,14905419600110310195234),(192,876498122026445680206932271145),(195,10847144912192706764806),(200,1040455772025569454),(201,14631010397),(205,1213336651284059412576182538961171670647357228821112301505735213834312),(208,891353402645471220991630442568),(212,1094487969752801310),(226,10994520702001000833034),(227,10994736874783114616842),(228,10994736881380184383498),(236,1089984367642452046),(238,2028404386888390116774549011906566),(241,102266796204086),(242,549502930240544813),(243,120410684514446),(247,1067478468093370536),(249,129206173704365),(250,544750745893543643508466991252),(252,16108069005),(253,8892389092256384262289),(267,1116978479696125980),(279,34156212967058508257304590),(284,2271877479334687806636249575604240),(294,2914864812663677116438),(297,1378164161762459699),(298,1378164162030895155),(301,133602945179801),(312,12214255649),(313,20273161107155378906193423845143674946),(318,136354072584312),(322,1117012564556595289),(323,119309226336310),(330,4390590832160679518250),(336,10603716638),(337,102816283967639),(341,67077994676283),(361,136351858475160),(362,9150666051479267631279),(367,20273039378020927273554197639621591080),(368,549472143847866394),(369,409860004838113311),(370,549471593488007194),(392,1044962122311000233),(398,9150539939143084458167),(399,409860003831472142),(402,355810211233259542),(403,544999332492337213),(405,101167351980187),(414,14794739153262386675778),(421,3468402267056396263453),(427,12214255646),(438,6604483882421463040082),(439,65289705903524282327285908),(442,8892371093803075444872),(444,247615514018881117783834509318),(446,8634067138824709456076),(447,12175328513094859710474),(454,8634058125027915120782),(457,4501428942383050129434),(460,20273079972564599679460396893511155778),(461,423388398120861725),(464,130307833028780),(471,100617260621887),(474,2332724720236450689190755142156294),(478,481935193277063238),(483,1058466322915647630),(508,1085492868750647441),(510,117112015798416),(513,75264598406563314047271062),(514,9150539939143084081302),(515,185825116192851),(529,16309223607),(530,87971601817753),(534,134706416476340),(539,119861063303371),(554,297135835857880420980431011864),(565,74962366992199753001500882),(566,45339219664491527796949018),(570,1085481323207401670),(571,571996609764109536384279568406),(573,1094495120471507146),(576,990912328638873675),(590,14832844956),(591,508958440845213713),(593,1094424741257109535),(594,66526628143177),(595,32437673631766),(596,698125016478736426),(597,16711803081),(598,3947882487389488463886),(606,194621209362531),(607,34760712756848120325087279),(609,15705358563),(610,16242229475),(611,16242262243),(612,5030607089437723934115040502439968),(613,13282160193960348811304),(614,72845455256526777952116878),(615,136905506963669),(622,6309335972843526832202),(623,1026942225639629000),(631,1121523314097201318),(634,133605831123154),(635,36876296263881447094837295),(636,30238650343438),(637,16309305522),(641,102265185591326),(643,1080992019110232232),(644,1117020816129196200),(645,9150666051479267508390),(648,486447590205251631),(653,130305752514731),(657,8670987641972487217325),(662,1745049),(665,1058458625931436205),(667,130307833176236),(668,35968457975834282608156703),(679,122105640351707897185026094),(682,302093037066698966042044465184),(685,129207784317098),(694,14832803990),(698,711652312129151006),(707,409860003831472150),(710,100616455323807),(711,1090003059340124272),(712,1117026313418735794),(720,545000982028189728),(722,50033282474013),(723,4501550540123550482489),(724,164716274055708887249090480861311165595714),(728,1049405241550372920),(731,41210976791860171221230402578684723230),(732,133605831172274),(742,128655343706227),(745,3948013091778883608607),(750,102816619479190),(751,553993885618470944),(757,12349530278),(760,508939747201507360),(762,16376553623),(764,981886983817895994),(768,1751936541212622854),(769,1121523315976560825),(770,101708986581021),(771,14315123789751604543522),(772,1823994135250550790),(773,1842008533760032774),(774,15089887040847405711394),(775,8670996655768945770638),(776,3318039),(777,3318043),(778,14499591230488700059682),(779,2150183021712667094620374800023562),(780,14499591248083033849922),(781,118478862892864009660907566),(782,12617998506),(783,1226679837741495606097674426274549346397913122),(784,3350823),(785,133605831172279),(787,3350827),(788,9150688571675958173881),(789,15503843417),(791,3350835),(793,136355885326525),(794,247613398103517356855681695750),(795,3187043),(796,14647165200672710262850),(797,513466439257718867),(798,1824012830908153922),(799,15052993570294320398402),(800,2711851),(803,66524144877606),(805,517974437200117819),(806,50031738740750),(807,414381198463688735),(808,14765744285),(810,1121528813870399695),(812,70124486732194071539032209),(813,8855139751011073515552),(814,355818457503318033),(815,8486335540454718029974),(816,14496743495),(817,1058459725644046478),(818,129207314800733),(819,531483586009358398),(820,36876185524866912287866959),(824,936862535235526815),(838,129207382008015),(852,133605428519066),(866,1094503367748239538),(891,133605428519069),(893,133605428519128),(895,1117024664487215311),(896,8634116677870720508108),(897,130306826453197),(962,133605361385670),(963,95667176218673),(964,495439944778072134),(965,62127709175878),(966,131956832059503),(967,125359158403281),(968,133605831098555),(969,131956831797359),(970,30789479956497),(971,1117019161626460249),(972,6107512858),(973,1117024659184681049),(974,12617998487),(975,1058460275534569670),(976,932357836364963985),(977,4169243414073973088273),(978,545000433883349047),(979,1094503917638443206),(980,125358889861273),(981,544999334170386520),(982,12215238719),(983,544969642993778713),(984,5906235423),(985,423355959239426062),(986,1035928531555958934),(987,126457998663854),(988,1058466873409683663),(989,6752310054178901164064),(990,1058472916629209118),(991,133605428519114),(992,1026940026280878283),(993,8412692695292820635790),(994,8670987648019868377263),(995,1026937277300465809),(996,133603012305049),(997,8966158066798841749654),(998,1058448728514674830),(999,133603213639863),(1000,1094478076094898346),(1001,30226576909058900492615714),(1002,1080983767806247005),(1003,1080949679992578107),(1004,10738720910),(1005,55617339760076063580045335),(1006,1049405241550602328),(1007,508958440845156369),(1008,128657491705979),(1009,12483739711),(1010,131957100691567),(1011,62128313196576),(1012,1053945129088696474),(1013,10738720925),(1014,136354878374007),(1015,1040440377856114857),(1016,279256165937053721),(1017,12483674175),(1018,7969822190145430036630),(1019,100615985512590),(1020,128657021952174),(1021,3959881776),(1022,136355885252793),(1023,4169459590705384341542),(1024,1053962173465305238),(1025,133606099501206),(1027,28412044404924499361996814),(1028,1058470170803519662),(1029,128108541165735),(1030,3959881759),(1031,7490080713748104462364),(1032,1044962122311065775),(1033,87971601793177),(1034,1094498969030713554),(1035,932341340871843994),(1036,6715330993791546343470),(1037,32989308649504),(1038,1058445978594369566),(1039,14631256187),(1040,86322065391674),(1041,2028448957264014187371642338213922),(1042,127007553347786),(1043,103915862720668),(1044,279256165400182801),(1045,1099011915513651410),(1046,1117005969500332110),(1047,1040432131183337622),(1048,614054529363309102598229131288),(1049,932341891634380959),(1050,66528171753532),(1051,14315123807345938333762),(1052,1116992773750186014),(1053,1080977170870689822),(1054,103366643802285),(1055,12215107647),(1056,102815075917977),(1057,133606032556210),(1058,16309330098),(1059,14698610838),(1060,8670811988390934077609),(1061,981870486982688800),(1062,1062978718233223343),(1063,932341340804694166),(1064,12550668447),(1065,3468235600881277681689),(1066,1026942225169875094),(1067,1094503917571162290),(1068,114363102470286),(1069,1080992564033478686),(1070,1044962120432017583),(1071,1040432130981970062),(1072,1035941174596984862),(1073,1053955573106466846),(1074,531487985331060798),(1075,1089973374874959933),(1076,544969643799085081),(1077,11678236735),(1078,103915862761628),(1079,69823878640316744065187990),(1080,103366643630231),(1081,15369625702),(1082,16309330130),(1083,423364205576634385),(1084,8892375592454766067885),(1085,14497259670),(1086,8412701700842472407194),(1087,544969643799273504),(1088,102816686727318),(1089,102816686727321),(1090,8855414550312466382990),(1091,131957100232815),(1092,129206173802669),(1093,545000433816109112),(1094,34088618819613),(1095,517946946456313882),(1096,716158662750707862),(1097,87421711761561),(1098,8486484158686758821927),(1099,544759811656337900638982529122),(1100,62129588371516),(1101,87971601817750),(1102,130307833036972),(1103,8412701699742960402574),(1104,102816753819802),(1105,9150404802557564420126),(1106,4501501006575298920503),(1107,9150562458240732831905),(1108,1116979576859156510),(1109,102816283836477),(1110,127008761307302),(1111,522480784800964637),(1112,549505682710954044),(1113,4501550554418946654258),(1114,4353710854811471257622),(1115,8634058125027579388063),(1116,53199193063047703353057306),(1117,1053944579131490446),(1118,121510196510876),(1119,97310940299296),(1120,6604465837232668205078),(1121,103908010033184),(1122,1040456872140914830),(1123,1085496717980950733),(1124,136349642858551),(1125,9150639005139001606187),(1126,127008090243279),(1127,7600878275628829687840),(1128,1040456872476901575),(1129,481918149437308975),(1130,4464643554371321651225),(1131,1085492868750647503),(1132,16443449524),(1133,33249260347934903093248014),(1134,121504223101036),(1135,87421510336535),(1136,1058466322848465038),(1137,453131393450611783193021956147),(1138,66524144861216),(1139,14698152095),(1140,126458535723158),(1141,279255616248348701),(1142,1058448728581857422),(1143,549472143847866410),(1144,133605831172277),(1145,5276264235128024588330),(1146,62126366654481),(1147,36876591447815424003498039),(1148,109408990912586),(1149,8375664084311025746090),(1150,14698496187),(1151,101167351988383),(1152,4353683833214512390169),(1153,1026936177453219993),(1154,1094500068474699926),(1155,120960977617083),(1156,129207784546474),(1157,842269349196808334),(1158,96218677321870),(1159,4353683833214512390166),(1160,927828394320977935),(1161,508936997617008665),(1162,1080983764853260320),(1163,28412671625756449282711574),(1164,119856968712225),(1165,1058466323049865370),(1166,7416487435123968778406),(1167,131953073455153),(1168,131951059410991),(1169,1103448437078949944),(1170,132505044336841),(1171,14765744330),(1172,977347647512674360),(1173,126457931743382),(1174,118761148981398),(1175,13288824982),(1176,1117027410178801816),(1177,133605361270938),(1178,127007486197902),(1179,102816686727327),(1180,1026942225639637192),(1181,1026942225169916054),(1182,936862535503962271),(1183,8523422703179470684310),(1184,14497235099),(1185,1117026313418997970),(1186,14698143886),(1187,1040432681274695830),(1188,932345739924988058),(1189,14496784534),(1190,4501550554418946785362),(1191,4169459582458443063310),(1192,136351858401432),(1193,120410617782426),(1194,115459191160925),(1195,116009215451286),(1196,6161743979463571816470),(1197,120410080493719),(1198,10604380193),(1199,1040455772629549230),(1200,1035930730914758809),(1201,1035928531287408799),(1202,1103448437078818872),(1203,73449991975806942420074552),(1204,1094477526070509718),(1205,1094477526070542490),(1206,134698362437692),(1207,1080977172481056822),(1208,534838157454886735392212123727),(1209,133605361385622),(1210,133605831188693),(1211,1094498968963555482),(1212,8375353294700218466342),(1213,1058466322915647686),(1214,6715263390866586460175),(1215,30239791251481),(1216,531485235276660767),(1217,1094498968359362743),(1218,133056142303399),(1219,101167352160409),(1220,549489186278096927),(1221,544998784213172286),(1222,62128514138129),(1223,133603213525146),(1224,8670992143371883397274),(1225,62129588420682),(1226,109412682498185),(1228,3468253615829677195286),(1229,3959816224),(1230,481935193209561117),(1231,481939042305957930),(1232,134702725243050),(1233,2914864804417272758289),(1234,65892212976519090115174422),(1235,1080993118353580239),(1236,6899884020519520125071),(1237,127007687565462),(1238,48383880978464),(1239,4501550550020094935102),(1240,788217356233130129),(1241,1099011914909311159),(1242,986376289995956366),(1243,67076316872778),(1244,4058707078016749674510),(1245,4058707078016749789201),(1246,28412671625748202878320657),(1247,3468343687822224572433),(1248,1085494518957400233),(1249,66525755678752),(1250,70727768802648049761091616),(1251,1121529913046163637),(1252,8486321992267675230262),(1253,121502343823392),(1254,16309223574),(1255,6107578442),(1256,67077994807387),(1257,51682952347677),(1258,508967234186854414),(1259,1035946675377078422),(1260,531486885618106427),(1261,133605361270971),(1262,136905641050262),(1263,109962371203209),(1264,14497235123),(1265,6107627552),(1266,1053962723422486682),(1267,50031738896413),(1268,3959881753),(1269,927841586246377526),(1270,435807790457804401714437283862),(1271,1085496717980852429),(1272,531485235478224958),(1273,133606099312814),(1274,7600896314770914394139),(1275,51683221241881),(1276,119303320600608),(1277,51683221241885),(1278,279240771163602966),(1279,4026990623),(1280,1121523315976298665),(1281,549489738181656602),(1282,1035946675645563080),(1283,134698362568796),(1284,8966135536155247419546),(1285,3959832618),(1286,3468402267055859392541),(1287,1121529911972372658),(1288,508958441114107983),(1289,36875705900513246224801823),(1290,1121529911972348054),(1291,8855274911783164182555),(1292,116010826260658),(1293,1040455771153162409),(1294,1058460825156141226),(1295,32989107322927),(1296,32438948716573),(1297,64878568759358),(1298,15503843483),(1299,1080992019110232231),(1300,136355885252797),(1301,846779545021571226),(1302,8929061867732675002431),(1303,435807789572486786967824457778),(1304,34456821090472030252384262),(1305,981897978934132814),(1306,74962256293719262833090758),(1307,8707921672962785788108),(1308,11678179391),(1309,133605831123122),(1310,12349530267),(1311,1085496717980573866),(1312,124802153930826),(1313,1842027227269890082),(1314,134156727763131),(1315,1121523315976560841),(1316,1062978718233125037),(1317,1085463728873414798),(1318,133603012305055),(1319,16309076118),(1320,133606166618271),(1321,614091403925385364340805951550),(1322,67077994676253),(1323,66528171745309),(1324,100616052662426),(1325,1080993118353596618),(1326,1040428282691272873),(1327,8855495625552529318092),(1328,549504033309188158),(1329,14496096279),(1330,986391134476787871),(1331,8670960626971927077021),(1332,1026940026213752974),(1333,531486885618106430),(1334,15638012054),(1335,531485236350664763),(1336,87971601694743),(1337,8412701696994047139994),(1338,10067058771),(1339,12214329398),(1340,63775338472162517446254671),(1341,73450951463264434129682638),(1342,118761349963929),(1343,8375371313497579864114),(1344,7785075489943191248970),(1345,136904701657289),(1346,534826973378170074553224126538),(1347,14497136791),(1348,1769670),(1349,132506655146185),(1350,1094507216374653129),(1351,14765744315),(1352,8855495625551522644155),(1353,1712329),(1354,15503917257),(1355,133605159985353),(1356,1094477526137757862),(1357,4058765631409378418702),(1358,51682415476765),(1359,680077630741143578),(1360,11878752288),(1361,101708986810400),(1362,1026942225773822109),(1363,945838390489243680),(1364,62128581632032),(1365,8855495625550381531290),(1366,100067437764751),(1367,136904500256972),(1368,66498447071048940483936400),(1369,720663362091008142),(1370,1094478076094898330),(1371,846779546632380594),(1372,1121529911972421813),(1373,7600878300365559554063),(1374,16376553698),(1375,1121529913650503881),(1376,129207784661197),(1377,127558852821199),(1378,14497259679),(1379,1058466323519676623),(1380,1049458018310078580),(1381,517972787932676158),(1382,15503917263),(1383,125358218772633),(1384,133603280773274),(1385,1089995918286594247),(1386,67077994414109),(1387,481935743771074586),(1388,932333094467453073),(1389,6308954141),(1390,10671595673),(1391,6309281903255759478798),(1392,1053942376617959478),(1393,1053955574717079606),(1394,1117006520397512823),(1395,1058448728716075162),(1396,66526560649241),(1397,1094503914618085530),(1398,14094090329),(1399,119858981978175),(1400,986391134678106271),(1401,136351656902713),(1402,508940846780121105),(1403,12215115830),(1404,6457126115804482863136),(1405,508940846780244000),(1406,66524614664224),(1407,14315123789751940145186),(1408,122407096840658888262115334),(1409,14905419600110645796898),(1410,1058459725644292241),(1411,102816485294234),(1412,9150404814659709632569),(1413,120410617757847),(1414,508958440845205521),(1415,136901412388918),(1416,6107562016),(1417,67077994405917),(1418,1058449279075868826),(1419,32438747398161),(1420,1094503917571219669),(1421,1035927981598785678),(1422,124807925784691),(1423,1085463728604979342),(1424,1040456872946253974),(1425,120407261962393),(1426,56826413414915290053197854),(1427,810742502202261534),(1428,13288783961),(1429,1040432131183337627),(1430,8412557569709665771688),(1431,495422350444281870),(1432,1117026313418776754),(1433,103366643867818),(1434,66528171491357),(1435,62129588363324),(1436,8486322025807343861928),(1437,6899870507521614798998),(1438,102815008759950),(1439,7748465777505060724878),(1440,1491007),(1441,423388947809566737),(1442,481935193277063182),(1443,1094503917638443174),(1444,131955220938833),(1445,101716571013289),(1446,1094478076094898333),(1447,837768498281513018),(1448,819754099772031039),(1449,100066027626524),(1450,1058470170803527855),(1451,133053121708095),(1452,120410080772283),(1453,134156727550135),(1454,134156727582907),(1455,62126165450784),(1456,1085496717980590253),(1457,1053944579802652841),(1458,8892141388778314014750),(1459,65289410570967669760229521),(1460,96768768688143),(1461,6174736409),(1462,990912328639144093),(1463,131957033476281),(1464,119857371389982),(1465,1085496716705767622),(1466,1094503917571219657),(1467,50033684906013),(1468,66524614721561),(1469,128106460790951),(1470,544998783004925981),(1471,119860794867915),(1472,1035941176342405270),(1473,1035941176275099711),(1474,103916131229846),(1475,100616052662429),(1476,133602945056918),(1477,133602945056927),(1478,96218006151313),(1479,100616052662414),(1480,824246153520562329),(1481,8707921672960638042284),(1482,8855504637700055998634),(1483,1116991675178483832),(1484,932346290217803935),(1485,133606300934298),(1486,7600851288121161269392),(1487,1058442681200779430),(1488,101167352135833),(1489,1094498966815842487),(1490,9150675030637351862389),(1491,124806650757288),(1492,8412557571359201657000),(1493,1089990967061004381),(1494,1116992770998689846),(1495,129205234262191),(1496,134156727894235),(1497,62127708831773),(1498,123615100178952994213257226),(1499,990912328102273181),(1500,68915671624569631903293594),(1501,103911433003100),(1502,136899801776158),(1503,1094506661450473502),(1504,103366643867802),(1505,12550856870),(1506,12349530290),(1507,1040432681274720431),(1508,1040418382992457758),(1509,127004197216286),(1510,1040432681274695839),(1511,1121521114201645228),(1512,549505682710954013),(1513,1053941280395296874),(1514,927840490828922958),(1515,8486430115490425069607),(1516,549472143847800858),(1517,128658296397871),(1518,102266259095598),(1519,981870484633411611),(1520,481918149437243418),(1521,3948017612972643278879),(1522,133056343490679),(1523,517946396499173398),(1524,9150422813659686715424),(1525,8928908745346887942176),(1526,517946396499173414),(1527,711654509138894875),(1528,1035926881885814886),(1529,133606300934345),(1530,133605361328329),(1531,134156727763095),(1532,12550840477),(1533,4058639521273291726862),(1534,98414411309094),(1535,136355885293753),(1536,9150679554580494622898),(1537,8892393620597305114769),(1538,279256166004154393),(1539,32989040074777),(1540,1294399),(1541,549504033107984443),(1542,67078129041470),(1543,128656685785135),(1544,1099011913835569335),(1545,1769651),(1546,3468402267055859392538),(1547,545000979813539888),(1548,644064778452729887),(1549,846779545021571229),(1550,1080993118353318063),(1551,7919747131),(1552,1837523629790265410),(1553,1080993118353195051),(1554,127005942538415),(1555,33247747701406211737231398),(1556,1058448728716075159),(1557,1085494518957334697),(1558,43433863757841),(1559,1121524415823536303),(1560,914281307998478367),(1561,12282282041),(1562,12550750269),(1563,64878568521787),(1564,549504033309048879),(1565,101712409255968),(1566,133605428519099),(1567,70730683775565250262589585),(1568,788217906391629969),(1569,8670992152169519866010),(1570,117570471193471488694116358),(1571,9187573052624927580329),(1572,32989308715040),(1573,3959881760),(1574,121504223100988),(1575,1085496716705767594),(1576,932341340804661275),(1577,96216797290539),(1578,66524413354016),(1579,96768768655375),(1580,117570471175457090184601610),(1581,963141229284199191599173033999),(1582,4501537035372317884463),(1583,62126366777376),(1584,12415623200),(1585,12415623199),(1586,517970588305154095),(1587,33248374904214966652682271),(1588,119304595562528),(1589,121503618818080),(1590,103916131229862),(1591,3357663238224448061471),(1592,101167352111273),(1593,544997681010171936),(1594,1089956879851757596),(1595,549504033107984439),(1596,1089999766509469807),(1597,15705260155),(1598,1116992773615460380),(1599,16242131067),(1600,136354072559709),(1601,1117012562409095200),(1602,981884780230918176),(1603,842272098311438490),(1604,74962034432828689017978942),(1605,73145768015836494453735452),(1606,423372453121941519),(1607,711635819253579870),(1608,7785373756),(1609,16242262139),(1610,113260167282749),(1611,8855491055973680406560),(1612,4516151380933638034257348543575796453140971526),(1613,1080983764786307162),(1614,131955220668523),(1615,126457662529583),(1616,74961444524348241982767136),(1617,788225053955334286),(1618,842269349196734606),(1619,8855256858896579870752),(1620,981868287556321304),(1621,824254950418817166),(1622,1085492866602901649),(1623,981870488794849340),(1624,1089970077414260850),(1625,131955220668463),(1626,74960116079502274337300512),(1627,70727990150057888049512478),(1628,119856431865872),(1629,72845418363038630533013646),(1630,8855419025868774957083),(1631,4464607511828662509599),(1632,8855495627752022433903),(1633,711631420401696798),(1634,8043708243427744768027),(1635,127005942538409),(1636,453131393155247674991562719246),(1637,1116992773615968284),(1638,33247747692399012482465833),(1639,56523849801488973494083598),(1640,131953878589552),(1641,6863008500583537827867),(1642,66498483964537087903039633),(1643,55617266144289887205113992),(1644,1117025762320244814),(1645,10470162465),(1646,70729761055518207089557551),(1647,1080992568060108912),(1648,131956026073200),(1649,6973711525362110013470),(1650,1080992567254687822),(1651,62266653421680964301078556),(1652,1117005969499996217),(1653,32988570443808),(1654,1117019162029252638),(1655,113260167282721),(1656,1026919682966642856),(1657,819742001586921502),(1658,1089971175985963038),(1659,126456051982451),(1660,133056611958907),(1661,74961887138103124998996030),(1662,1117012566570098778),(1663,1117021362931589240),(1664,1053944577990287390),(1665,1117021365079072888),(1666,15704998011),(1667,8855491099955487432747),(1668,128653464657950),(1669,7600896314764337471503),(1670,1053968764628787306),(1671,1089973375009251358),(1672,1089999768120082543),(1673,981886983952359454),(1674,8671001163215454716076),(1675,837768498281513083),(1676,16241868923),(1677,1116994974384054330),(1678,119856432111632),(1679,126458467934310),(1680,131951596797985),(1681,10604445729),(1682,1117024661198004336),(1683,1035927980054863896),(1684,86871888822305),(1685,1080962878159519856),(1686,1117005967486820430),(1687,981883686357368922),(1688,1116994972370542650),(1689,1040456322586566806),(1690,136349911810141),(1691,113260167405646),(1692,409860003764314134),(1693,1080949682677350433),(1694,72544183180912846174797884),(1695,8670987648569691291822),(1696,1080992565912625264),(1697,16308961463),(1698,62128514523168),(1699,680086977596620831),(1700,121510666338513),(1701,1117019163908300858),(1702,1117012018827821193),(1703,1117012018358452376),(1704,136355684073591),(1705,127008962789574),(1706,1116971880411979792),(1707,1089984369185931345),(1708,1035946673833361558),(1709,1035930730914758806),(1710,126456388051118),(1711,1117024656970113136),(1712,1080990362393010288),(1713,1090003066655006832),(1714,1089997567486255182),(1715,12550865079),(1716,127008090218646),(1717,4501487472134567878682),(1718,981897980947685454),(1719,1117009269914534038),(1720,8523422702080093708430),(1721,8929061866084682678334),(1722,73450766964272658568806553),(1723,810742502202245148),(1724,1080949682140225564),(1725,120408805474463),(1726,9150512881256066572303),(1727,40213893525830254419636082150400835640),(1728,986399377256710204),(1729,1053968769125048378),(1730,1053968767111782428),(1731,1053968771272532058),(1732,8633724803119682150415),(1733,136355683197048),(1734,102816619421759),(1735,981863891188031569),(1736,6862837375894808903712),(1737,1035941171442835558),(1738,1080990366889271354),(1739,1058466323049865309),(1740,1080966173405634672),(1741,1116994970424639603),(1742,981871590654828571),(1743,1117024664419237999),(1744,14698610871),(1745,102264782405665),(1746,74962366969657562588635290),(1747,66524614713369),(1748,824246153520562321),(1749,549505682710945851),(1750,102815008759953),(1751,133053390143549),(1752,116010759012502),(1753,6457085592759994351759),(1754,2474753587291223964944877933158432),(1755,6789108968389319205000),(1756,126456119541915),(1757,102816619511962),(1758,1058448729051619482),(1759,10604478497),(1760,113260301500449),(1761,126454441230369),(1762,102814941667361),(1763,1080983769819603056),(1764,5030616993865470451630607920750618),(1765,12550856767),(1766,102816619380768),(1767,569518309029994473763109552190),(1768,545000982028181536),(1769,545000981961072672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201639183151b9d 0x265e12081890439 0x373e12c8c7102f5 0x2f742ca831518b9) (w 0xaa262ec7550e46 0x1d4c19782b11b9e 0x1c8c18080b5062a 0x31744028d8716c2)) (q (w 0x373426485ff098a 0xb043e48696900b 0xc045b0c32f0562 0x13244028723062a) (w 0x20162e484c99b9a 0xbcc17c85ed16c1 0x201463f881f04ca 0x69416b44c98992))) (q (q (w 0x24dc15788a10296 0xc6c15080b104c6 0x98c04287ba8297 0x13245e082f908fa) (w 0x225a0a5c14b1396 0x36842644805890a 0x36820a5c14b0892 0x14a446e48978892)) (q (w 0x22c246ec51f08fe 0x2014193c583064e 0x1cbc39585830976 0x2862402c3150e52) (w 0xac423e8a198116 0x12cc5b0c32f090a 0x20142fd8d830602 0x26b41ee8674900b)))) (q (q (q (w 0x1ab41c387211b52 0xc9c242849508fe 0xc5418d872f0542 0x1ca42a48720864f) (w 0xc045b088b098bb 0x17ec46e838718ba 0x14a46c048b18b06 0x15243a683870a3e)) (q (w 0x1cbc3ba83010bf6 0x201419384c51162 0x225c2648d510296 0x52e26486a90992) (w 0x121426488970965 0x364c3b8414b8296 0x52c6ae8d18864f 0x52c68c8c931b7a))) (q (q (w 0x11f444b89ca8297 0x235c1e646a98992 0x132420d86a8900b 0x3b4425414b8296) (w 0x25040a544c98296 0x52c04484c90892 0xc5451687228993 0x35fc1588bc48d53)) (q (w 0x35440a586a9010e 0x2bb2264c4c91926 0x1324425c0810112 0x3d460444c98296) (w 0x36142c18b129163 0x3bc2fd8d111b06 0x132407c8c931162 0x87a264cd510296))))) (q (q (q (q (w 0x156c29384470796 0x7443e280810112 0x52c26284c91aba 0x1eea46ec14b01f2) (w 0x2044f187230602 0x23740a586a9010e 0x2b52354c14b1096 0x365c2f147bb8612)) (q (w 0x1ab42a483010d62 0x31d2425c7bb0d72 0x35cc68c884b13a6 0x225c458808901de) (w 0x52c26488dd0d52 0x15243a444c99aa2 0x1b5a193c3270a86 0x11b2354c6d50a86))) (q (q (w 0x2242bf446d8916 0x52c261884b810e 0x36e40a548b18992 0x14941e4838891bb) (w 0x14c40e6821f0ac6 0xd0c5d38509047a 0x9fc3fe81890682 0x212c15482af0afa)) (q (w 0x237404380810112 0x132445885ff0296 0xaa4314892a8713 0x21c04080890afa) (w 0x52c26488b10712 0x55c0aa866a8297 0x4d452c886a8713 0x19ae09a8a588993)))) (q (q (q (w 0x348a458ca230d9d 0x51468948dd92c2 0x152c2ca85fb1283 0x52c3358dc312c3) (w 0x1324335807111ba 0x4d44b144c98296 0x37144b08070945b 0x1324516886b1b86)) (q (w 0x4d46bd44c98296 0x1b6c32586c892c3 0x258446e4a2d828a 0x1b24632807091bb) (w 0x370c46e81450db6 0x52c264896110d6 0x99c053811c91bb 0x36fc69188dd0836))) (q (q (w 0x3bc0a584c912c2 0x52c26489611b7e 0x23764ba849a8993 0x10040a285b70db5) (w 0x36f41318c93011a 0x23c0538dc30b2a 0x2b3a2dbcdbf1a46 0x22c2567c0530cc6)) (q (w 0x370c2ca81451812 0x2182458c14b0cd6 0x1b4c45886a9159e 0x13244ae8d23028a) (w 0x336a458c14b0cd6 0x2040738131009e 0x14c5254acf826a 0x21840298cba9497)))))) (q (q (q (q (q (w 0xb140a28b27135e 0x20415782a90312 0x37146048941010e 0x348c4ae8dbf1b86) (w 0x52c09a88b1159e 0x1b4a458c5ff0992 0x36942db4941828a 0x52c26488b112c2)) (q (w 0x2b3e1fa83d08b6f 0x25846e185b71459 0x227a2dbc14b1162 0x1aa4430838700a6) (w 0x25744a081450b6e 0x52c26488b112c2 0x106c133808c8993 0x348c053808f0992))) (q (q (w 0x52c45889611b7e 0x22c44b08dbf01de 0x3544529414b8296 0x1c1c2a583190eba) (w 0x2932264c14b0eee 0x13242dbc2670cbe 0xd641bc44c98162 0x121c4dc803b0786)) (q (w 0x1db437784b5096e 0xf740a587770a92 0x2524027874f0d0e 0x2c409980370992) (w 0xee335814b0eba 0x152c18c8d8b0bf5 0x52c3bb8d510e0e 0x12da1bcc0b10b6e)))) (q (q (q (w 0xf7401d866b112e 0x2c4099804f0d0e 0x52c1bc89490e9e 0x1c1c2a58c8f0077) (w 0x17140a58d510eee 0x128a1bcc14b0f06 0x89460144c98602 0xde64f983788b6f)) (q (w 0x322232fc0b51209 0x514236466b9b7a 0x19ac39880e3016a 0x30241bc87830b9e) (w 0xec36e875d0eee 0xee1bc80c70296 0xde61c3887d12f5 0x2cb2236c30117b1))) (q (q (w 0x173e11082230356 0x3452335c7950cf5 0x1c82354c4d102ee 0x99c27d489f9336) (w 0x22c605a88e889f7 0x293a474cd531469 0x102c4664961816a 0x27ce12888b29373)) (q (w 0x2902516c09f17cd 0x304c2bf4a3586ee 0x20941cf87009483 0x25d420c89428e03) (w 0x23d43844a4f8986 0x10642354a538ce6 0x2d8605689b09627 0x29f2632c4191409))))) (q (q (q (q (w 0xdf24abc0ad12ae 0x2732207c343081e 0x23443c24c898166 0x1a1447a872e91a3) (w 0x134426a851e91eb 0x32ee2cb8716991f 0x344e64e853f0ef1 0x269268ac8e50e61)) (q (w 0x32dc36649a5829a 0x5345094cb78d9e 0x354e2cb86669427 0x275a6b9c14d0cd1) (w 0xff46a44d7b816e 0x35fe5a1867a9a93 0xc5436e8da70d15 0x365e15c880c9b27))) (q (q (w 0x1b626d2c3011a79 0x5143674da797c6 0x37360a286d69b73 0x17ea506c14d1419) (w 0x17ea6e7c14d1996 0x5546934dd599fa 0x37660aa869c9baf 0x1df26edc14d0965)) (q (w 0x369c3ac4cbb9976 0x4d42128da29b4f 0x377e0a28aa89bbb 0x27c223bc2bb08ed) (w 0x30b24f8c14d062a 0x31543874c2d8382 0xcfc1a0849a9bc3 0x37960a68b429bc7)))) (q (q (q (w 0x379e3ab85450e81 0x6a26f4c5a10e9d 0x167465b41a98992 0x27fa6f5c6d50d8e) (w 0x169e0a684b30b4e 0x29ec26083ab11b9 0x29ee67689f091bb 0x35fa6f6c59513e1)) (q (w 0x374c5114d7f890a 0x37be26483150dba 0x110a6f8c315196d 0x20e40578a819502) (w 0x1b5c6c9837b1be2 0xb6440f8def1b82 0x37bc0a2814d090a 0x284c53d4d938bfa))) (q (q (w 0x364c46e8a050802 0x378c16c881f090a 0x32240d485fd1912 0x1d7418085a694f7) (w 0x17f453d86cf1b72 0x322416c881f090a 0x32de41c8cb694f7 0x1d226c9c59d0e1d)) (q (w 0x27c46f7cc9d1a26 0x37ce53d85fe9be3 0x275a6facc891b85 0x5346054df7815a) (w 0x37e626486dc9817 0x16426fdc78d13e1 0x37c26fec17909a2 0x29ec6fd88dd14f6))))))) (q (q (q (q (q (q (w 0x369e44c8da69be3 0x369c3bc8ddf0dad 0xc046448da51b4f 0xb6440f848511ba) (w 0x16743864ddf94f6 0x167438b4dfb8e8e 0x12144b647718ee2 0x266c11b867e92db)) (q (w 0x380626486cc9bff 0x2aa2701c2cd1741 0x1b647018e059a46 0x147c2bb8a13103a) (w 0x10ac24d83ab073e 0x12146d38a050802 0x378c6ef8df11be6 0x207c53d8c891c02))) (q (q (w 0x34e2509c30105b2 0x167438c4d39813e 0x16743394da78ee6 0x37ce0a684b49be3) (w 0x37cc6dc8df71231 0xf6c6f18ddf090a 0x29ec50987590e82 0x29ee0a68a849427)) (q (w 0x2f72542c82d19b9 0xab44a3817d095a 0x1d403b80370196 0x96c0a286d716ca) (w 0x4d44ae8271015e 0x17fc16c83151ba2 0x27c46fc814d0b2e 0x2b740d444ad95ba)))) (q (q (q (w 0xe9424e8485095a 0x118c46e849b075a 0x6a65098de3085e 0x2b743678db90b4d) (w 0x118c0d4875d0602 0x127416c881f090a 0x6a6509842f1bc6 0xeb66ed88991a41)) (q (w 0xc041d68a110ef1 0x6a422f85fd1b4a 0xb6440f848511ba 0x6a60a68a130892) (w 0xeb62178add08c5 0x37e44f18ded1b85 0x12b42648860895b 0x12ca1d6c449075a))) (q (q (w 0x118c1d68add1b72 0x378c24e8449090a 0x5340d48a13085e 0x5344fb8694875b) (w 0x132669184b2895b 0x34845308b871bad 0x12146ed81350bfa 0x127422f8449062a)) (q (w 0x207c224845f095a 0x284c0d483ad090a 0xeb422f84c905b2 0x5345098449090a) (w 0x1d041ed87588353 0x1a7c09f86d8875b 0x13260a684b314c2 0x2f724fbcd930ea9))))) (q (q (q (q (w 0x28460a682d918de 0x53433389c50ef9 0x27143348cba938b 0x53414284b28cd3) (w 0x284e5518946938b 0x2d9604780a9019d 0x1b62624c2ff1891 0x266266ec6cd07b6)) (q (w 0x53c3594999829a 0x369604f89fc9b27 0x377e3a286670ec5 0x1dc46fd8a790af1) (w 0x2bea2bcc14d0986 0xb0434b4a798632 0x236e02588da95f7 0x37b63908de50ce9))) (q (q (w 0x378c21785fd08c5 0x37de24e81591912 0x1cc43848545197d 0x32fe390872b0d92) (w 0x32fa12fc25f1659 0x6a45688c09018e 0x37dc24e8101020e 0x31c5688722818f)) (q (w 0x17f408081070352 0x34b425640c7893a 0x12145688dec895b 0x40408381350352) (w 0x10043344b2d893a 0xbcc13289e1095a 0x1214596815f17d2 0x41c09a8c7b0352)))) (q (q (q (w 0x21ac24e85fd0202 0x12b60a680c71bee 0x271415c815f0cd5 0x1c8c3ae8ab50e1e) (w 0x31c4358071095a 0x4d40d484850bfa 0x37dc24e8101020e 0x4d44e540c7829a)) (q (w 0x31e0a680c70892 0x19d2080c44913c5 0x26ea256cde5171a 0x2d45c44669829a) (w 0x17f4398466b831e 0x302433587091aa6 0x12b63958485095a 0x55c3648b610ce9))) (q (q (w 0x1c842568da3028a 0x208a256c1a9018e 0x8cc225844f07c6 0x278c25a8305060e) (w 0x1c3433c85a711ca 0x1ccc371874f0d9a 0x19ba411c14d0e86 0xdec65d49bb9bca)) (q (w 0x19ca4e2c6691302 0x271434086871aa6 0x208e41f88231376 0xbca4e2c14d1941) (w 0x339a12fc2f504be 0x1404076825f061a 0x9042b140fb81f6 0xc2c186853717aa)))))) (q (q (q (q (q (w 0x352407d80ed15a2 0x1a0207dcddf093a 0x3ec0a685451686 0x121441f88230bde) (w 0x31c256885118f6 0x14de05a82ae81f7 0x12b407d8265031e 0x10642be40fb8bfa)) (q (w 0x338a4e5ca5d05ce 0x18cc4e58b970b4e 0xc3418582f9090a 0x90c2fe80ed15a2) (w 0x214463d80fb165b 0x3ee24e80c7095a 0x18cc4e5894102f5 0x2b44185830d0bfa))) (q (q (w 0x3ec4ae824301da 0x127406384ad10a2 0x5346bf874081f7 0x1c8c4288db9165a) (w 0x31ec24e81a901f6 0x12146f640fb818e 0xbe456f87d0895b 0x244433c8de90456)) (q (w 0x47e0a6811e9397 0xbe411585a10d0d 0x47c06b8ab5199e 0x244460789cb1376) (w 0x303c4118c0d04ca 0x534428886b00e2 0x6a424284ad0bfa 0x12b607d80c718f6)))) (q (q (q (w 0x1c843958d530e11 0x35d2411cb870e62 0x96c3938b4f0592 0xac047810c9223) (w 0x1c2408f80d71222 0x2fa42d38d5305f2 0x1cc441186c91a16 0x12b40638c7b090a)) (q (w 0x1cac07d87f317ba 0x5340d4849d0e42 0x9a43f440c78bfa 0x1c2411c0e9095b) (w 0x24460a6886b150a 0x27e44ddc14d1501 0x32ec1bd89170136 0x303c4888cb7181a))) (q (q (w 0x31c411886b00e2 0x121463d849d01f6 0x75417b486b829a 0x9945a68103061a) (w 0x3ec24e886b1223 0x3752063c5fd018e 0x1fa2435c14d0632 0x1c8c43582651042)) (q (w 0x17f437c87570a8a 0x12740d480c70e82 0x1b22063c0fb18f6 0x208a435c1451bba) (w 0x17ea411c49d01f6 0x208c0a681451072 0x21ac3d68071181e 0x3ec06381a918f6))))) (q (q (q (q (w 0x21ac488814d093a 0x6a424e80fb018e 0x3792063ca4f0bfa 0x2dc20140fb82ae) (w 0x31a201cd7b04ca 0x3a444940c78bfa 0x208e0768ad08bf7 0x2b5a488c0c70bfd)) (q (w 0x194c31381c5004a 0xc1c4c98513097a 0x1cb41bd88990a56 0x13646f787210e56) (w 0xbe469e41c583fa 0x12142b281c51046 0x1a0c11f89ec897b 0x2aa40a686d90cd2))) (q (q (w 0x144c1bd8c968a27 0xb4400980d48a27 0x2e9c289895d1a46 0x13a4084830d020e) (w 0x110c21f809b1046 0x20fc64484851572 0x10646f78c89097a 0x3562428565038a)) (q (w 0x106406a85b31489 0x3562428565038a 0x30440c785b51531 0x15940e2841901aa) (w 0x62c27740d5890a 0xc34500817a8213 0x271c24d83451046 0x12140e280d512ea)))) (q (q (q (w 0x31c63d81a90aca 0x244a06ac49d1222 0x1d2c386869502aa 0x368c22f8a7a838b) (w 0x1cac396837b1552 0x121441183458e42 0x12f408184ac897b 0x244406a8485068a)) (q (w 0x31c63d849d0352 0x36e42fd891881ab 0x1c8c3ac84ad9552 0x6a424280d50e82) (w 0x47a06ac0c7093a 0x31dc38644bd81ae 0xd16242834489df 0x5346f78dfb09dd))) (q (q (w 0x208c083885089df 0x281c63d85788a27 0x31ec3338da70a56 0x1dc42644579907e) (w 0x189e2ce8a608993 0x112422f85790991 0x2602264c83f18f6 0x10046f58d730ee2)) (q (w 0x144c41f84c9140a 0xd142778de31bde 0x31c06a89110352 0xd16242849d18f6) (w 0x3541a284c309f5 0x2bbc313870e868b 0x13242018db88993 0x1d042428de31552)))))))) (q (q (q (q (q (q (q (w 0x1d643aa81a90e46 0x3542618911068a 0x3222063cc7b018e 0x12146ee84b30892) (w 0x3560a681a9093a 0x18fc31b81811485 0x12cc1eb844b106e 0x1b240a289ff096a)) (q (w 0x1c2415c84a501aa 0x1b842868565090a 0x1cc438f87250e42 0x31c46e872918ba) (w 0x52a06ac14d0352 0x237406a814b829a 0x3560d48731018e 0xcba0c0c0e9131d))) (q (q (w 0x40c4c74345986a 0x31c0e8849d1046 0xeac1cf884c8207 0x10ac2178a048807) (w 0x40e08180d4894b 0x17240a68c9f19f5 0x237408187ad00e2 0x3572259c14d018e)) (q (w 0x3042264c0c711ba 0x12ca277c42b086a 0x35606a81030992 0x1ca438487e31149) (w 0x23740d4881f18ba 0x1e72081c14d018e 0x3a40978133020e 0x1dcc0c287188967)))) (q (q (q (w 0x15e63d68c0c8a27 0x6040dc88f30965 0x369c0a68071045a 0x1b620c0c7ad0af2) (w 0x38143b9871911b6 0x319422f81c50302 0x1eb40388c9f090a 0x14942e4814d0372)) (q (w 0x127408184030bfa 0x126c1cf83ab01aa 0x378c06388dd094a 0x606554872c8207) (w 0x6a4242872110d6 0x71606a85fd093a 0x7142998bcf0f9d 0x126c1d5839f0a3e))) (q (q (w 0x23746f180d5094a 0x275a06ac103018e 0x12942fd80b308c6 0x40c63386ce8207) (w 0x149437c81b9030a 0x126c1d5839f0806 0x23743aa84a50a92 0x31c24e8aef1bc6)) (q (w 0x1c3c0d487230e82 0x17f43ac410381aa 0x12743918485095a 0x40c06a81a90e82) (w 0x126c20184c88207 0x6a4391810309de 0x214a063c0d5018e 0x12c08f40d5829a))))) (q (q (q (q (w 0x6a60a689be8207 0x1aea0e2c14d100d 0x53c35e4403829e 0x12b60a286dc894b) (w 0x1c3a259c1450d8d 0xdec4dd44c995c2 0x4b46d9813289df 0x15e669887e68a67)) (q (w 0x1e0a0ecc1d90e9d 0x1c72313c5970b36 0x18de313871b0b26 0x194e3a785450ef9) (w 0x11bc0a683b70969 0x53409043b7829a 0x12d60a684b68243 0x11ba25bc14d0fbd))) (q (q (w 0x534258446f829a 0x11c60a684708963 0xf0a1e0c14d0781 0x5341df43c3829a) (w 0xf160a683c4877f 0x219237cc14d0f65 0x53424f47b3829a 0x1f3e0a6898a893f)) (q (w 0x2a723efc14d12e1 0x5343254807829a 0x1c60a680708c97 0xd2a41fc14d15b5) (w 0x534535434b829a 0x214e0a68aca909b 0x27ea432c14d14dd 0x5345ee486b829a)))) (q (q (q (w 0x22960a68c149133 0xe6a46dc14d13b1 0x534646439b829a 0xe4e0a6839291bb) (w 0x26f243bc14d10ed 0x5344d748f3829a 0x245e0a689d29223 0x36d22aac14d0aa9)) (q (w 0x5345864919829a 0xee0a6803a92e3 0x32c20a6c5431819 0x36408f49758356) (w 0xdec2478a0c9317 0x2af42c5817a935f 0x26fe1108070937b 0xf024e3c0a91399))) (q (q (w 0x202c10e49cb86ee 0x274e1c088249017 0x1be24ebcaaf1599 0x19c467a89d9813e) (w 0xdc0aa84c70322 0x35c43e086a10706 0x1dac22b845f155e 0xa245f283530c4e)) (q (w 0x27b61448be5159a 0xfbc3bf84b70d09 0x117c55788050d42 0x189c3b5844908ae) (w 0x2f944f6882506a6 0xa245f28acd0512 0x8b429c8b5e896f 0x27e653183c293db)))))) (q (q (q (q (q (w 0x8dc35f815f0d09 0x4d42f98333111a 0x27ee31385fd0efe 0x1afa502c5f311e5) (w 0x1a140af8a07900e 0x4d44fd8291140a 0x189c2fe877f07b6 0x281a4fdc4b70e9a)) (q (w 0xf6c4fd86db02b2 0x189c09a85fd0efe 0x1dfa4fdc4b70e9a 0x105c3ad4a058bfa) (w 0xf6c6f9848b140f 0x1d3431385fd0efe 0x189c22f8443096e 0x117c4ab4a458152))) (q (q (w 0x33d24abc9fb0c4e 0xa245228957028a 0x1134228863e92af 0x11462f98332889b) (w 0x4824fdcc4b0e5d 0x5ea522c09f0be6 0x1cbc5188ca504d6 0x8840c5829702d2)) (q (w 0x894118823511ba 0x27b40388be50ed6 0xadc0d486850be6 0x1240228037013e) (w 0x17f43bf8d23148a 0x1cf44ab86a10c4e 0x33d425b874d0ed2 0x348c15b84510512)))) (q (q (q (w 0x1e8a0b4c9570d42 0x2aa43a642978be6 0x29940ad88668f47 0x894027821f11ce) (w 0xa5c19980710d0a 0x5a42f98913065e 0xa5e4ab86a1056e 0x1d3414b8d450eb5)) (q (w 0x255c3508155096e 0x27f214bc627140a 0x309403844b781ae 0x189e53c832f0562) (w 0x1c12433c0370df1 0x5443ca48dd96be 0x286c42484c682a3 0xabc4a88ba90356))) (q (q (w 0x1772424c18f128e 0x27e40904957831e 0x2f12522c5ef0be6 0x2d443d4a4f84b2) (w 0x1fd60af87f490f7 0x17cc3c185a30665 0xf0a2d1c6db028a 0x17f42d14a638096)) (q (w 0xf5c2448df28b47 0x110c13c842c94d7 0x26c37c42798552 0xa5c05a871a885b) (w 0x2e0402988f494df 0x359c0a285fd0efe 0xa5c38d8a6f184a 0xa5c5c0871a91eb))))) (q (q (q (q (w 0xf54039868494f7 0x117c4ca84b5093e 0x29ec22184470892 0x32c447a821f03da) (w 0x1dfc0a28a1904b2 0xaa415681890bfa 0xa5c38d8c2514de 0x1b6c5cc8b80893f)) (q (w 0x1c6c6128a6f093e 0xcac3fb449f852e 0xa5c38d82ad0432 0x127c14b871b0162) (w 0x359c4cd872e8657 0x89419586db028a 0xcae14b871b093e 0x1cba24fca6d0a0d))) (q (q (w 0x32c415881cb13d2 0xb3435082cb058e 0x141e19582970e36 0x1a840aa82b113f5) (w 0xcac14b871b059a 0x27a60788bb891eb 0x554283834511e9 0xcac15882cd0d42)) (q (w 0xcae14b871b0be6 0x1be2283c1ab18e1 0x23d605786db1a46 0xdc4a38bcd0136) (w 0x1c6c1958d5110be 0x2dc47a4a6d852e 0x23d614b871b0136 0x1a1453dc1570665)))) (q (q (q (w 0x6ac13a8cb10476 0x29b415888f5055e 0x217c10e8037044a 0xcac6a8818f0be6) (w 0x25d247ac2970e36 0x21244fd41e983d2 0xab4158876b0592 0x1c6c1958d51031e)) (q (w 0x72c4fd4849852e 0xac447a88491962 0x63c15682af04ea 0xa5c38d832b1aa2) (w 0x1b6c02786849093 0x884424814502ae 0xab4157827503d2 0x1c6c1958d51031e))) (q (q (w 0x1c6c05a88f5052e 0x98c15341e9852e 0xcae1ea84b4854f 0x772213c4270c69) (w 0x844012800d0332 0x9bc090811f0426 0x6662fe8d50801b 0x376a0eec4171355)) (q (w 0xcbc182860d1842 0xf64376873d0ed2 0x1c141138229096a 0x9be2f9874d03d2) (w 0x1da4424cc210b41 0x27464c48f58e7a 0x185431888f50586 0x1cf43b48b030c1a))))))) (q (q (q (q (q (q (w 0x1c6c2f785f30dda 0x89c1148a6f052e 0xca415881e90e0a 0x18562fe87828587) (w 0x93413782c3057e 0x7a4382804b0be6 0x47c25a874d07b2 0x7a4382804b0be6)) (q (w 0x34198426f8e9a 0x1cf43b4800d8666 0x12c2f785f30dda 0x9bc3a681e90e0a) (w 0x774245875a84df 0x9bc6ed819914de 0xd4c0cc426f8db6 0x9bc2248a6f088a))) (q (q (w 0x1d6c24584ee857f 0x14c41a3877b0812 0x110c2f3876b0a6a 0x36bc42442c394de) (w 0x9ac162860d10de 0x1cf43b4876b1962 0x29bc14b871b0dda 0x139c60982ae84d7)) (q (w 0xa5c38d82c30ac6 0x11141a882bf0e9a 0x112453785a3044a 0x1962161c26f0332) (w 0x13be0c685010592 0x113c113822904d5 0x1e0c22986a109de 0x1c1411586850bfa)))) (q (q (q (w 0x9bc2d1822503d2 0xb0c14b871b0332 0x12c2248a448333 0xf5436d81e90e0a) (w 0x66413782bf0e9a 0x9ae3db892a8333 0x1a14160822b143d 0x4b4449815b0d42)) (q (w 0x1d6c24a80f50d7e 0x1c141808dd30b42 0x1e0c0cc8a6f03d2 0x4b2137c72f0bfa) (w 0x185215fc0e902b6 0xb0e18484950b42 0x1a842f987af0f05 0xafc342822b0bf6))) (q (q (w 0x66413782c30d7e 0x17f40f4870514de 0x17cc48c84b48333 0x1c6a137c5e70bde) (w 0x83c0dc82971666 0xccc15882ad02fa 0x8b453785ef0be6 0x6643bf81e90e0a)) (q (w 0x83e14b871b05f2 0x36ba15fcccd0c3d 0x6643bf8a79041e 0x170a0ccc1e90e0a) (w 0x289c15641e984f2 0xb3422281e906ce 0x12c006420f88be 0xb0e0738b9084f3))))) (q (q (q (q (w 0x53c36d86a10d7e 0x1c6c0cc814502aa 0xbec1964199852e 0x6fc304816d0566) (w 0x8440bf81830376 0x12c20b6c3170426 0x30e43bf417f87aa 0x53c44d86be8307)) (q (w 0x6ee09a81450db6 0x6ea0dfc1991819 0x55436d86a1014a 0x66461c41bb828a) (w 0x33c3c78076852f 0xd9e071875a865b 0x1da29ac0810261 0x316016810f018a))) (q (q (w 0x1e0a2d1c1b905dd 0xc64606461f96f2 0x6e1b9801a8c63 0x9e232cc04b17f5) (w 0x17b42f4822d0376 0x1ebe3b4873d0dda 0x1c6a3dbc30914f1 0x150431848499226)) (q (w 0x246627c86da91eb 0xdae1b5836512f5 0x376a4bac4490655 0x98c1514a278892) (w 0x29161c683d28547 0x29b607c808513c9 0x2c6a537c0f91b7a 0x16d42be4a8183a2)))) (q (q (q (w 0x2a7625c899e950b 0xaa2565c18d0bb9 0x63c2784ad78596 0x2b7e07988a095b7) (w 0x1c2570c37b08e1 0xf541de4aef8426 0x2cb601b83c0961b 0xf12599c2ff111d)) (q (w 0x2bcc5f34b438692 0x2e0601e811e969f 0x28da5c4c7ad00e1 0x303251bc51f073a) (w 0x25fa5c6c3150ba2 0x7441a2497f827a 0xdfc32081c6868b 0xdfe0e68ca2838f))) (q (q (w 0x376a320cc091819 0xdc08f4bc5890a 0xdec2a28668979f 0xb41fb80768cd3) (w 0x2f76047810e87ef 0x11425f2c29108a1 0x112441f44518a72 0x30561f48df297d3)) (q (w 0x8ba4bfc22d12fd 0x14ec606422f8a82 0x299e5528a66986b 0x3032556caad07a1) (w 0x1441e84c658a8e 0x7560ea82f098ef 0x162646c5c718c9 0x5ea64bc21f01e6)))))) (q (q (q (q (q (w 0x18d264cc30d0616 0xd2c327841f0046 0x27f408f80070726 0x37cc6ed835b01b2) (w 0xe4e0418ae68697 0x107e4cd8c5317b1 0x18d618085cb0bc9 0x314e1f183e7106d)) (q (w 0x464604813911d5 0x34ac13d82a891d7 0x32860c487671752 0x4e4302c6050551) (w 0xba407986d91812 0xba6650830d0d7a 0x358c3bf87e50f65 0x25ac26285211b96))) (q (q (w 0x32840fb81eb05d2 0x32865e082e9831e 0xba40e582f1010e 0x1e042c78a549947) (w 0x1af413f82c716ba 0x1d64670848f1102 0x6246518d2b01f2 0x328407686bd05d2)) (q (w 0x130c4c142e98bba 0x74454c818f010a 0xba605a82e8891f 0x3032440c2b90e61) (w 0x4e43604a55850e 0x1d64071872c9943 0x207c48d8d049947 0x32fe4aa8834996f)))) (q (q (q (w 0x2972666c59b1815 0xe145394ccf8482 0x33d661c807099cf 0x33ee3b5809b1189) (w 0x206a108c5e90421 0x8b4025821105ba 0xb7618a811e8423 0x30d2108c3150421)) (q (w 0xc540cc877b19f2 0x14fc1e04cf98e5e 0x2d9e0af8b669a7b 0x9e62f485ed04f1) (w 0x74410f81a30f99 0x2ff65fe871a8347 0x14c52e84c50f89 0x35260d181d1047e))) (q (q (w 0x24e2480c2b71201 0xdce06680d106e6 0x1761fc88d700b9 0x34ba49cc0ed0219) (w 0xaa26a9c2c9058a 0x26fa6b1c2c504ae 0x120a4dfc225045a 0x5ea45ec47f117a)) (q (w 0x265c10e8d71847a 0x1e4c6064d7384ae 0x1b5409f869a9aeb 0x28761ce8a1c9af7) (w 0x2dc436c8aa90d99 0x36be184866c9aff 0x30326d9c1d10a41 0x172c3944db58b26))))) (q (q (q (q (w 0x1cb46c887229b97 0x37562eb8c0c9b23 0x26f26eec30d1699 0x21450c87fd15ae) (w 0x26cc4c18a3b09ae 0x22840bd498384ca 0x316c4fe4ddf834a 0x14d440b4c5b8242)) (q (w 0x3cc379453580aa 0x1bc26f1c2a1062a 0x2b2c0a54de58162 0x7ac0bd8ad70e0e) (w 0x2f041318b8505ee 0x1bf418a86f31bca 0xc5c1508de30de2 0x2bdc15046f38632))) (q (q (w 0x3cc42746fd862e 0xebe04383ae8e0f 0x213a6f1c1931bb5 0x1bcc15080b1075e) (w 0x3cc39043af8dfa 0x4cc1d782a1062a 0x26a43794de58542 0xabc1d783150e42)) (q (w 0x1c846f280f304c6 0x1bf41508315075e 0xebe15086fd0162 0xebe1d781191811) (w 0xe761e9839d07a1 0x1ac21e9c7db13f9 0xb2441f8ba71bba 0x2d3417c8b788de7)))) (q (q (q (w 0xebc229883f0d62 0x1bcc2748b288dfb 0x2e840578591055e 0x52c37e869504b6) (w 0x96e2fe82650e9e 0xcba379c4490845 0x2a6405382b11a46 0x9940c7882f1292)) (q (w 0x260a37ecab505f2 0x99437e87e90982 0x1bf64b58ab503d6 0x1bf23edc35312c1) (w 0x377c15746fd944a 0x7ac13285f516b6 0x1d724b0cab512d6 0x16043198c91187a))) (q (q (w 0x54e0a984b49307 0x25824c1c2f91305 0x1b024b0cc110112 0x1bcc4c18b4d107e) (w 0x52c1328dfd12c2 0xebc12d85fd0dfa 0x1bce5af807084b7 0x210a37ec7cb088d)) (q (w 0x7ac6ef8843974e 0x9ec0d2826512d6 0x25842da85fe9307 0x2e8c13282a909a2) (w 0x96c05a82650552 0xabc4c18ab484b7 0xaa24c1c2650552 0x9fc4b049a9891e))))))))) (q (q (q (q (q (q (q (q (w 0x324c3e881d51352 0x30420bac1750ec6 0x5d41418c7b0836 0xbac3f441759926) (w 0x75407c896a83ab 0x130a0eacc7b1926 0x754649884b1656 0x1b5c602869c84ff)) (q (w 0x2f4c05882b10592 0x260c4b581cb091e 0x17b417c81d504fe 0x14da0eac1751926) (w 0x5d40e58bd30312 0x5d664981d50fa2 0x6e42f48c6704b5 0x1f443ce896902fa))) (q (q (w 0x7542f6817500e2 0x3cc36b41759926 0x324c0ea8ab502ea 0x75626a81ee82eb) (w 0x5d20f7c84302f5 0x130a0bacd050b8e 0x9fe2dc84151a66 0x1aea247c22d1a0d)) (q (w 0x344a421c6ad0baa 0x166c0b449618766 0x25a60e78a3e82d3 0x36a24c3c2c5130d) (w 0x153453149a981ce 0x91e12384ee947f 0x262a277c54d0cb1 0x164c4594659862a)))) (q (q (q (w 0x1ffe18c87fe9167 0x93230bc1670c2d 0x57c06243238646 0x262e18c8cb4818b) (w 0x284a32dc3190cb5 0xc6c0064a13862a 0xc6e18c8cc8801b 0x52a1a5c3150695)) (q (w 0x1714459414b8b3e 0x1ffe2a087fe9167 0x83a135c0b504d5 0x3e4682420f815e) (w 0x171c38b4a6398f6 0x2ad60fb889c9533 0x2abc3be88c90b5d 0x10d446884490f52))) (q (q (w 0x179c531895308fa 0x16e426188451532 0x31ec20a857d0b02 0x298e2e38c9302ea) (w 0x1c7a448c0eb1121 0x1b1a594c7390baa 0x89462b4b2b8572 0x2f4e07a890496b7)) (q (w 0x5d60ba82650fc1 0x1ab2153c17d054d 0x121424a847f1042 0x17243874c0588ca) (w 0x1a5c04f870e98af 0x7d60fa811098cf 0x2972648c5971819 0x1b22188c311035e))))) (q (q (q (q (w 0x38c3904cb59336 0x2b82664c6cd0e82 0x37c433f4ae181c6 0x1e4620c87909a27) (w 0x36a609a81131b7d 0x1c22595cb2b0db9 0xae43c048819102 0x12341a54ddd8e32)) (q (w 0x37965318c0c8697 0xec26f4c79b0b5d 0x16743944deb8656 0xc046034ded8e12) (w 0x1c8c69889e29be3 0x8dc3374df78b3e 0xd5265accb50db2 0x2a46db491d923a))) (q (q (w 0x37e63d48b649b6f 0x37f609a8d230026 0x1a52700c3db0785 0x1d2a701c70d1226) (w 0x232702c6d90096 0xc243564e078152 0x172444a4e098602 0x382e2e486ce912b)) (q (w 0x35c2706c48b0e81 0x15243bb4d718482 0x31cc6814e0f8e9e 0xb40894e1199be) (w 0x7542934e1382be 0x9040db41d58a3e 0x174438d4e158316 0xdc0e24e178e12)))) (q (q (q (w 0x3866224886a838b 0x346270dc5cb0d21 0x386a5f9c81f17e6 0x116c3c24e1d82aa) (w 0x387e40f8d190692 0x1cb2710c5cb0e41 0x38062f485cb1c02 0x4d40a289b50a05)) (q (w 0x12143968aa9103e 0x128470085cb006e 0x387c1a0833f0bfa 0x3bc48d49b59c42) (w 0x297c2e185731c03 0x2fcc25089b506d6 0x17f468c833f0682 0x11ea1a0cd05103e))) (q (q (w 0x376a23dc387082a 0x117c49980f51a52 0x1344552847b0892 0x121468c838714b6) (w 0xd04682881f0bfa 0x38845548cd088f7 0x1c9c55286ad029e 0x17f4242847b0b96)) (q (w 0xcba1a0c341103e 0x2f4448447b9c12 0x207c20d8cb6817b 0x26d65548e208ae7) (w 0x34644da80f50ae5 0x17f42428cd1103e 0x2f405280ce8ae7 0x55c2308675002a)))))) (q (q (q (q (q (w 0x53c3568aa51c3a 0x1c9c40f8573026a 0xf1a05ec3410b96 0x2aa46f9872107aa) (w 0x26c4824341806e 0x17b408f812101ae 0x514393881f1a32 0xd042e580bd0a06)) (q (w 0x121405e8503028a 0x17f46688d05103e 0xf6c39640bd8b96 0x5cc0bb8d168683) (w 0xe14557446182f2 0x207c05e8d190f7e 0x207c37d84611a0a 0x1ab205ecd19017a))) (q (q (w 0x2d2425a44618b96 0x12d41ec8c208ae7 0x76c30b45ed9bb6 0x185e17088ef004a) (w 0x26d634582c10db9 0xac41548ba1016e 0x3f61ad80fc94b7 0x8ee11d823f164d)) (q (w 0x1f41738b4b0199 0x4c6db435b8106 0x17fc1fb8dfc964f 0x4c3698b2705a2) (w 0x8ee09a823b1b7e 0x2c521fbcc931819 0x5c411d4b2781da 0x23c49c423b9a46)))) (q (q (q (w 0x338c5fc8b249273 0x279a11dc23b1b7e 0x1f6c3624b2584a2 0x1a52362c2670832) (w 0x14ec3954ba18a92 0x3742374bf38e5a 0x4960928c089843 0x2fbe06d8bef0d59)) (q (w 0x1c8a65bc37b1149 0x1ac25efcbdf17de 0x1f40874bef85fe 0x334c3874ce3810e) (w 0x1b6409c86bc99a7 0x34a61bd8d3c9a2f 0x34f60928a4d1811 0x1a1a6fec933018d))) (q (q (w 0x200c6a84e1d82ae 0x388616086889c3f 0xad457f8c270c0d 0x13044254aff8566) (w 0x102c22c8442984f 0x13d620584f49c47 0x368e19987fb1b45 0x38960e082951819)) (q (w 0x1c5a713c14f0d11 0xdac1a349c99392 0xd7c2134e29958e 0x11641c1880486bf) (w 0x109e6b483530f52 0x30324bbc9771285 0x152c2704e2b817a 0x152c4bc44e1830a))))) (q (q (q (q (w 0x13ac2dd88e89c5b 0x2c645ba83469c5f 0x298c1348c929633 0x54e1ee81529c63) (w 0x96a719c0e308e1 0xf40064e358766 0x7f46ba4e378456 0x1a0c01e86d89c73)) (q (w 0x5d60ba8c7e9c77 0xab415781b31751 0x51436c42ad89a6 0x1bc036810c9753) (w 0x38f61c1880880db 0x1a5a66bc2c519ad 0xbac4ad4e3f8b92 0x324c63f83870546))) (q (q (w 0x36ea151c79d1c6a 0x2b2c262495b81f2 0x362c4e0814a9597 0x2b5c5658ac11522) (w 0x2f040458b8502f6 0x256c0e78c8f0906 0x324c63f83870546 0x38d463f80f91c6a)) (q (w 0xaa24adcd190547 0x2f420d857d0c52 0x256c1338a630546 0x207a314c2a3103e) (w 0x20448d42a38546 0x18a4151895b810a 0x324c1338a628547 0x1aea151c2a30c53)))) (q (q (q (w 0x16fc2114ac1909a 0x20f40384c8f9a86 0xcbc32d82f91c12 0x98c0798c869b77) (w 0x36ec18a8c090d5a 0xb2c3448d7702aa 0x17f415882cd058e 0x2d4c49b86ac9c6b)) (q (w 0x18d249bc3151812 0x155e4cd8df30aae 0x359c35685fd0d7a 0x4d452c8dbe9c83) (w 0x28f450c89551c82 0x223c25186be947b 0x28f435586b317be 0x390608c830105b2))) (q (q (w 0x1a24054845f12e5 0xc0451e86ab180e 0x14c5174e439c82 0xacc3038c5b0d62) (w 0x1abc35386b517ce 0x94418085cb126e 0x28be51e86ab0d7e 0x27c344845f108d)) (q (w 0x1aac7218a2f0136 0x8c411a8225147a 0x19b449b822d00e2 0x39042fe86bd046e) (w 0x1fc43444a2f9336 0x19b402787d902ba 0x1af4116823700e2 0x28f435589370bfa))))))) (q (q (q (q (q (q (w 0x28be51786a50602 0x1afc20c8261141d 0x266a507c6ab0b36 0x8b40b64a2f945e) (w 0x13c35880710a7e 0x336c3ec803700a2 0x1ad451781351b7e 0x17f435e86af0d4e)) (q (w 0x5b651e86ab126e 0x4d40aa88411c4d 0x3cc4618a2a945f 0x230c3ce4a2b945e) (w 0x316c29986f298b7 0x28bc07985fd0d7a 0x28f43558689056e 0xbe457a46f3926e))) (q (q (w 0x25546f94af585e6 0x35e457a808b18b7 0x28bc3798dad0cda 0x24dc2fe86bd01e6) (w 0x64a336c16d0d5a 0x37cc379c485151e 0x2bd66df85fd1af2 0x23d40388ae71581)) (q (w 0x22c35f81690b8a 0x12140c98955187a 0x1aac49b85fd0d7a 0x19b46df8df3147a) (w 0x2c52560c16d0d5a 0x1af2413cae7104e 0x30325ddc5fd1776 0x14ec5dd8ad102d2)))) (q (q (q (w 0x242c41386bb0b8e 0x24dc2fe86bd00a6 0x2bd657a8a3d0d56 0x1afc359880f13b5) (w 0x321a407c5c50b92 0x1aac0b48a0f04d2 0x1c43798af493b7 0xf6c358893711ea)) (q (w 0x203a379c5fd0d7a 0xf6c4ed86f30b8e 0x28f42fe86bd1582 0x1bce336816d0d5a) (w 0x14f435889ab0d71 0x17f435e89810a7e 0x28540b4480f926e 0x20404486b3101e))) (q (q (w 0x1a94379808701f2 0x1ab451e86ab0cda 0x38d45a9416982da 0x17f46dd416d82d2) (w 0x19b60b681690562 0x58c51546f3945e 0xb440d285cf009e 0x5a415886b71aee)) (q (w 0x5a43798adf02da 0x1aac6d286888de7 0x228416382cf01ae 0x19b2167c16d02d2) (w 0x173a336c6f31b7e 0x6943558689038a 0x19b46bb82cb05a2 0x1bcc3528dbf059e))))) (q (q (q (q (w 0x6960b681690d6e 0x6940388c3b02d1 0x6962fe86bd02da 0x6960d28a2f1b7d) (w 0x38240b68aa302d1 0x8b450f41c5834a 0x336c3ec804f00e2 0x38240e281351b7e)) (q (w 0x17f435e816d034a 0x27320b4c1690562 0x9bc318416d8bea 0x7162af84ec834b) (w 0xb3e425841b12ed 0xb461588a1918f9 0x106e09a812d1b7d 0x178a168c16905a1))) (q (q (w 0x212c51482f31c12 0x15ec2c081690826 0x5a416781930116 0x5a416786b30b92) (w 0x382463e832e859f 0x99c041884b0836 0x5a413486ad062a 0x2d4a167c2cf0afe)) (q (w 0x6cc28544139a7a 0x10c46a641b389da 0x10fc22380a90bea 0x5a42ff450b8832) (w 0x111c054801a8b9f 0x52c0ca401b9512 0x1a42b14195834e 0xfd41a3852f0cc6)))) (q (q (q (w 0x14241aa80190a5a 0x6e00d8369132a 0x14470489ff0d49 0x145c28c83cf0c3a) (w 0x1a616783f51806 0x235c1a3852f0ac5 0x247403480170a5a 0x6d4189850b06d2)) (q (w 0x5c40b781b1035a 0x52c20c8c7d0036 0xb3c26185cf0d6e 0x5e0b486c1032a) (w 0x104c0b487cb1b9d 0x1ac42a284190b8e 0xb3c26086bb06a6 0x6c05a8dce8037))) (q (q (w 0x142c1a986b10a8a 0x5c26086bb0b8e 0x5e16781690826 0x18c200dc0b11811) (w 0x1f2463e40698a8e 0x5a436082b11c42 0x11244e3821682e3 0x106437e419582d2)) (q (w 0x1b04335814a835b 0x1fa423d41b182d2 0x104c05880811b7e 0x13040d8817104ce) (w 0xb3c0b486c10296 0x5a4360814b035a 0x33460080ce82e3 0x1a24043807b0112)))))) (q (q (q (q (q (w 0x5a409a81550836 0x2244b34017802e 0x31f466586c1032a 0x1b0203dc16902e2) (w 0x5c463e8ccb0b5e 0x3362be858102d2 0x1acc0c985c91405 0x6c620080d7082a)) (q (w 0x104c19788ab08f5 0x5c0b4817118fa 0x21c4aa407b80f6 0x376c167807b0aee) (w 0x5c03d857715da 0x104c4604017859e 0x5c463e8ccb0d56 0x1ee00b809b02d2))) (q (q (w 0x382417981b10199 0x104c197807b05f2 0x1ee0b4817118fa 0x36fc0aa80a50d11) (w 0x65403d4017802e 0xbcc7044017802e 0x31d40c985e305f2 0x31fc04481690d82)) (q (w 0x2bb46098017082e 0x11240b482170152 0x1b047048cbe80f7 0x21c00b86bf02d2) (w 0xac416880a70552 0x5a463e86c11c42 0xac47108c7d1106 0x164c64581690d82)))) (q (q (q (w 0x5a436080170d7e 0x2e54290401780f6 0x3362a985e480f7 0x1dbc0b4c0b317a5) (w 0x5c62cb859b0332 0x1df20cac0511189 0x2c4a0d8c731196e 0x13042cb876f09ea)) (q (w 0xa243f6859b0332 0x6d44d7877c836b 0xa240b88cfd0b2e 0x3cc39880e71996) (w 0x1fb4462874f0266 0x2cc14485970ede 0x10645a18446859f 0xdec01b85ef0166))) (q (q (w 0x1fb41678a510e9e 0x6d43be859b0332 0xa240b88cfd0b2e 0x6d62cb86dd02e3) (w 0x5c2167c5b31055 0x5044cd41718bfa 0x17f436e82430d0e 0xb4611281710b2e)) (q (w 0x8942f385ef1c49 0x17f42f980710efa 0x165c2cd81990982 0x156c46542d185a2) (w 0x17f416c82950372 0x1c416882250b2e 0x158455643698be6 0x104e1a98ac3115a))))) (q (q (q (q (w 0x38c20989a30e9d 0x2e5c478814119fa 0x90c120823d0d0e 0xa242f982d106d2) (w 0x17f436e859b0332 0xb92168c1710b2e 0xa4462543698372 0x165c36e8cfd0b0e)) (q (w 0x104e2fe828902e2 0x104c20dc5970959 0x1b72209c1710bfa 0xd1a23dc5970c9a) (w 0x105440a450b873a 0x104e2cd81990826 0x138c3e087030ac5 0x25cc223840f06fa))) (q (q (w 0x11f42608081144a 0x27f21bec41508f2 0x1dbc1be440f8286 0xdf62cd81990b2e) (w 0xfb41fa87a9081d 0x165c3b786dd0be6 0xf4401b847a881f 0xdf467e80e3081e)) (q (w 0x17f436e82d10826 0xa241a981710b2e 0x103e4d588cd0136 0x6c223cc13f1b49) (w 0x66426082d91902 0xdf467e80e30b36 0x1b7414482d10826 0x6c60b885970bfa)))) (q (q (q (w 0x17f42cb840f0e9e 0x17f40b8841a881f 0x11ee60c83d08837 0x6c43a7835311ae) (w 0x33f4207840b0836 0x664144841306fa 0x1dbc0b886dd0b36 0x6c616885970bfa)) (q (w 0x2b343808b7509bd 0xb460638353079a 0xb4446b878f1371 0x121451342d1818e) (w 0x129c665437d8362 0x1e1404d8351154a 0x5c436e837d12e6 0x17f43b781b105a2))) (q (q (w 0x166c0cc82890b2e 0x165c0b885fd095a 0x6c622f8a7c82e3 0x4ec0a486d51a4e) (w 0xdf614487ed0b3a 0x5c4207c5fd0fd9 0x20c40141718512 0x121425844138afe)) (q (w 0x112455783850f7e 0x16743a383db0ec2 0x104c26181711b4e 0x166c0cc87ed082a) (w 0x35ec55444138512 0x1bec2428c890152 0x369c3a3841312e6 0x166c0cc828902e2)))))))) (q (q (q (q (q (q (q (w 0x256c26144138b3a 0x10544b98a410837 0x1ae41be89168aa7 0x2abc1c087bf154a) (w 0x104c2a9844908b6 0xa2420a87610fda 0xdf62ce859b0332 0x16742cd8df50331)) (q (w 0x5c46d3848b1552 0xdf42ce874713ee 0x117c6eb44138512 0x1f9c2a9c2890fda) (w 0x369c3a384130892 0x104e2ce828902e2 0x5b62cd816d0331 0x5b422485531bb5))) (q (q (w 0xa241be89f70916 0x11242a989e282db 0xdf44e889f68aa7 0x179c0b685810512) (w 0x14940dc846c8ab7 0xd1c36a838301c6 0x14ac3b88a971912 0x369c2f3855b0a52)) (q (w 0xdf44fb876102e2 0x5b42c4859d0826 0x166c0cc82890fda 0xa241be89f70aa6) (w 0xe3c01883b082db 0x1f543f38a328063 0xdf622481711bb6 0x15ca0b4c4d102d1)))) (q (q (q (w 0x7dc6f5441382e2 0x43c0898093061e 0xb64209815b005a 0x13041c780c70892) (w 0x2abc0b4837d01ce 0x4640da8a5109a2 0x44e2cd819902da 0x378a1bec04f0ae5)) (q (w 0x1124099894501ce 0x2cc4d5837d0166 0x5c42cd81990832 0x226a1bec44902da) (w 0x378c0ad81910876 0x44c144844902da 0x2cc49f419186fa 0x64420a80f510ea))) (q (q (w 0x15cc2cd819902da 0x5c4089837d12be 0x44e144844902da 0x6461a988730a15) (w 0x44e0cc81131911 0x4945e6437d8b36 0x4946c687f2824b 0xc5c6048af71812)) (q (w 0x104e0738c08824b 0x104e20987f71811 0x19d41d7848b01f5 0xc546048413009e) (w 0x3ee6048d8d0fc6 0x98c2ee8b3b05ed 0x3ee07d8b408827 0x2284152821b0265))))) (q (q (q (q (w 0x302413182f7190e 0x6c60480fb01e6 0x6e18b8c0915ee 0x30241d783b31705) (w 0x6c3f180fb824a 0xc646ad8b888037 0x6c51c42a58fe6 0x6e00d8125054a)) (q (w 0x59c0b5899f0dd1 0xd4c10d8a44824b 0x236c3be416b915a 0x22c4f242a58e62) (w 0x279404284128a17 0xebc1d9801b0eb6 0x2b9c60483170e36 0xc5439783190e0a))) (q (q (w 0x302418a872f01e6 0xc54131872e8827 0x6fc209cb570826 0x324c48d8c7e837f) (w 0x30322adc08b0aa7 0x31943bd4561910e 0xb040aa88dc8b9f 0xdc02889188be7)) (q (w 0x324c15183c70e36 0x121434685ce8cd7 0x6641fa866b1bb6 0x114c0aa87050826) (w 0x2de22e7c5f30efe 0x15340df85af0bb2 0xb0422985cf0e9a 0x1a8438284130332)))) (q (q (q (w 0x1c6c15187a28b9f 0x28140aa87051226 0x19ae2e787830d42 0xa5e3828413052d) (w 0x173c3c1866b140a 0x60c2e786148cd7 0x60e38284130332 0x8b40aa85db19d5)) (q (w 0x19ac0c18a050e0a 0x60e35085cf0f06 0x30e43bf8beb0c29 0x55420981990e0a) (w 0x31fc350875b0916 0xf6431f41838306 0x11346ed84b5090e 0xa9c11745cf94d6))) (q (q (w 0x104c15882b70e36 0x1e0c05e87950e0a 0x55402082970be6 0x60c34287050d42) (w 0x55415188488083 0x1043a682970e0a 0xb0430a40418d42 0x1a1435081550f2a)) (q (w 0x1c14020877f0306 0x60e13c874c8083 0x154a117c7af0e09 0x129a13cc0f9082e) (w 0x131416e803719f6 0x6ec3978d3f01b2 0x8bc3a68c7f1926 0x31fc117874d04f2)))))) (q (q (q (q (q (w 0x25ec5698a90845f 0xe1c533833f07e6 0x346463f8c930ed6 0x1bb411786bf0306) (w 0x15440dd87690e7a 0x15046068705045a 0x60e38284130332 0x2d9c0328aa5021d)) (q (w 0x1960af808f019e 0x1dac02080a9084d 0x1dec3ba874d019f 0x1c142a3854b0a9a) (w 0x1dfa117c1830efe 0x6fc6498183019e 0x19445e40cf845e 0x20244f780f91c52))) (q (q (w 0xe1c4ad80cf098a 0x31fc020876b078e 0x1dfc11781bf1926 0x23f463f40658306) (w 0x6fc68c822f037e 0x2d0c22040cf845e 0x33c1bb87a9082e 0x1d3402580410ed6)) (q (w 0x1314463870500ca 0x8bc0df8c7f1926 0x6ec6a381830efe 0x33e38280650e9a) (w 0x1943a683250e09 0x1772032c09b0376 0x9144b4856309ca 0x34646b18cb10a62)))) (q (q (q (w 0x9166498041048e 0x9e615c85df1bb5 0x104c13c8449108d 0x91438d8c7f0376) (w 0x1dfc11781bf00ca 0x31fa032c0cf0306 0xfe411781bf0812 0x60c3bf80650ed6)) (q (w 0x9164e58482819f 0x12c0678279897a 0x1941ea83f50e9a 0x1dfc0dd87050826) (w 0x8bc0df8c7f0306 0x1960c1877f0c2a 0xfc443e80d71701 0x38dc2a6874d070e))) (q (q (w 0x1dac3b4873d0dda 0x1a140dd87050826 0x151c71b40cf80ca 0x1da439e86ed0ef6) (w 0x19434281bb0e0a 0x1dfc2a08e368307 0x1da439e86ed019e 0x1c1403286850376)) (q (w 0x1bb471b40cf8306 0x6ec38287690e7a 0xf1a117c0650d0a 0x8bc2a6874d00ae) (w 0x19408c8705019e 0x15c1e740cf8306 0x38dc2a6874d0232 0x1da40dd80650d0a))))) (q (q (q (q (w 0x15e38286ed0e7a 0x15c1c187a91599 0x1dd40c180410ed6 0x38dc2a6874d0a96) (w 0x1da40dd80650d0a 0x15e38286ed0e7a 0x1d6c02b83d51621 0x109202bc1bb019e)) (q (w 0x15c36d804102ba 0x1040ae8b2280cb 0x306a067c0570db6 0xc2439786bf02b2) (w 0x1b6c02082f90602 0x104c198818380ae 0x20a4342422f8376 0x1c142098065052f))) (q (q (w 0xa5a032c1830376 0x6ec3828413019e 0x3f419740cf8306 0x37424a8917100e) (w 0x1a140ae88410e5e 0x33c3ad822f0456 0x1bb40c180650d7e 0x1c1420987690e7a)) (q (w 0x15c36d80410376 0x15e07c8b148083 0x1e0c5bc80a90d41 0x21c417c84130bfa) (w 0x2043bd853b0efe 0x324c2098199181a 0x1940418c2880cb 0x48436d40658082)))) (q (q (q (w 0xc045bc86a0819f 0x17f41a387830a5a 0x104c3b587751516 0x2a8c61240fd918e) (w 0x60e02084c50826 0x104c04d80a5019d 0xc0c45c8040819f 0x346435f86db01b2)) (q (w 0x4d4550422f8e5e 0x1962117c72f045e 0x4d436d822f006e 0x201a117c72f0d7e) (w 0x25245bd429787aa 0x146c5ec856301ae 0x1cbc10f82210372 0x1541e783d11a32))) (q (q (w 0x1dfc14b88bf0082 0x1afc18181350826 0x308214bc22f0e5e 0xddc1e3875b1756) (w 0x1dec0208055079e 0xa9e35f81bf0a76 0x35c06e860f0eb5 0xa40e342dd8ed6)) (q (w 0x2f6423781df003a 0x3d4307401d81fe 0x7f43b5801d0eb6 0x1dec16e83b3026a) (w 0x1ee2014c04100aa 0xa42428bab03ce 0x1dec153806f0d0a 0x1afc18181bf0a76))))))) (q (q (q (w 0x33e2014c04100aa 0x87c0dc8bd905ba 0x10402a82970052 0x1cbc35f83031a32) (w 0x17f430f4029845e 0x1be350877f0826 0x1bc0ae8d57100d 0x1afc18181351766)) (q (w 0x1cbc11780290e9a 0x15408f86da80df 0x3fe0208413006e 0x3fc2098cfb13f9) (w 0x77e2e5846c838f 0x1cba0f3c413117d 0x36c07186bf1932 0x9dc658422f8ed6))) (q (q (w 0x1040e88ae714ba 0xa9e0ef872e852f 0x27ea1f8c275105d 0x6ec0208413068a) (w 0x52a220c2b9084f 0x2dec1e8446d831e 0x34640df44a78442 0xf6c0458244897b)) (q (w 0xdc573855b0e9a 0x31fc25e88ed01f2 0x12f602081bf1926 0x2b9c0be846d17f9) (w 0x31fc0e880f9043a 0x1e0c68c80411926 0x6fc25e877f0bfa 0x97b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741068806),(6,2231312664358587945449511297736718),(11,1277980),(13,745535),(14,1360489752121910333479434318603987711279972369),(20,8929156479063675863154),(24,39216972504261784159051219078604882064),(29,1117019166056308890),(32,16241770610),(38,193138595101796550231355113478),(43,1058466321573306543),(46,72846193301957050977468559),(50,133053457555570),(52,67078129016879),(54,63173310847859545213141137),(55,1089973375210848370),(56,11677450286),(57,62871780364736984255660168),(61,1080993118353334442),(72,7859258829188887683222),(75,66196547657538609962229900),(94,16711630971),(98,4462667441652123926058495919726737),(99,133605495619790),(102,4501514521772093308977),(103,8928913265439189237774),(106,247715023881977881),(125,1499199),(126,599235825465743483022401650747),(127,8929156455421020733466),(128,14563368992),(129,2914864812663677116442),(132,1121523314097250473),(137,5866600606471417159712),(142,7748434238013682426006),(143,279240771163602958),(144,279240771163570190),(146,128648968003619),(147,7600842272125008134288),(148,5866758253904959512718),(155,8855148809891132743705),(161,86871620321313),(165,15436537977),(166,549504032906731582),(168,30789479899153),(169,48383813427217),(180,133605898281119),(181,70730683861151236979286187),(182,126451823632439),(184,132499137585207),(186,128657491681403),(191,14026506328),(192,8855274875494112641056),(193,8929246549403800928288),(195,10847144912192706764806),(200,8523350638987691802726),(201,14631010397),(202,8523422696578978332817),(204,16241320050),(205,1213336651284059412576182538961171670647357228821112301505735213834312),(208,891353402645471220991630442568),(209,1058448728514699406),(210,36876702119279263941517344),(212,355801964828868625),(214,133606166421654),(216,136903291822233),(217,9150666051479267647654),(218,136347428249630),(221,16241279009),(223,133049095176302),(226,1085494518957351078),(227,73148535414754916058783770),(228,10994736881380184383498),(234,1058470170803470504),(236,1117025762320228430),(238,127008291545238),(239,3959767066),(241,102266796204086),(242,549502930240544813),(243,1089968424253620256),(244,75264561540096214703726742),(247,1094473677444317352),(249,129206173704365),(250,66497783078335928956305556),(252,16108069005),(253,8892389092256384262289),(263,9187568551774012235929),(264,37178638273127314790547487),(267,1116978479696125980),(279,73146985712612342948421659),(284,2271877479334687806636249575604240),(285,6899870500373311791134),(290,66196436950026726450782222),(291,8892371075658583056529),(294,2914864812663677116438),(297,1378164161762459699),(298,1378164162030895155),(301,133603213631566),(303,73450656103665879947215002),(309,126457663119534),(311,4464648056321144643616),(312,12214255649),(313,20273161107155378906193423845143674946),(316,4442367671264627556832459066957838),(318,136354072584312),(319,8966171582544116768918),(322,1117012564556595289),(323,119309226336310),(330,4390590832160679518250),(331,4908925025724608165599033334906994),(336,10603716638),(337,13893034107),(338,9150639005135377711217),(339,1089973372055797786),(341,67077994676283),(342,8597025012095827361942),(351,1226679837741495613525919272475096149085470754),(353,100615985537177),(359,9187573052624927924434),(360,8966203114341934014682),(361,136351858475160),(362,9150666051479267631279),(366,599234011043618032854153535515),(367,20273039378020927273554197639621591080),(368,549472143847866394),(369,409860004838113311),(370,549471593488007194),(372,1080966727188471920),(392,1040455770481967273),(397,55313890766013748052492302),(398,9150539939143084458167),(399,409860003831472142),(401,2914833287466285522966),(402,355810211233259542),(403,128658297176175),(405,14026473504),(406,37887480728195765903539943364824760456),(414,14794739153262386675778),(416,1080966170586767418),(418,8670811983985236181024),(421,2474701587158858499958159727386653),(427,12214255646),(429,467997858736663329068067004552),(431,16617236411973846406574649498386112518),(435,8929205979070312210459),(436,770182610449481754),(437,1058466323519627465),(438,6604483882421463040082),(439,65289705903524282327285908),(441,564567458592767445992035500180),(442,8892371093803075444872),(444,71032804604059206840533146),(446,716137765653635104),(447,1058442131310518414),(452,10201727009),(454,8634058125027915120782),(457,1058448728514576535),(460,20273079972564599679460396893511155778),(461,50033148035101),(462,113813212414094),(464,130307833028780),(470,1080983771161509969),(471,639039),(474,2332724720236450689190755142156294),(475,36876333089811752148008986),(478,481935193277063238),(479,360331405865566222),(480,495439944778072078),(481,495439944778039310),(482,495439394686681102),(483,1058466322915647630),(489,3732416490000810971946652512018458),(504,8523229028602338467990),(507,1089999760603856958),(508,1085492868750647441),(510,117112015798416),(513,128653330300961),(514,9150539939143084081302),(515,185825116192851),(519,132506587676791),(521,16241279039),(525,1035952723563503767),(527,52895744032929103753773082),(529,16309223607),(530,87971601817753),(531,133056678477880),(534,83015275634702),(539,119861063303371),(544,1090000310561030199),(550,15052993573043099418649),(552,35968457966823234995486751),(554,297135835857880420980431011864),(560,102265051373596),(565,74962366992199753001500882),(566,100617059360889),(567,549489738181591066),(568,549489187821797402),(570,1085481323207401670),(571,571996609764109536384212213782),(572,279253415547322393),(573,62871780463769990797197343),(576,990912328638873675),(583,8855491099951259574315),(590,14832844956),(591,1080992019109970070),(593,1094424741257109535),(594,131951865233441),(595,70427603770432002836521102),(596,698125016478736426),(597,16711803081),(598,136350046027809),(600,6174736464),(601,100066161770529),(602,5906235424),(603,698092029250625558),(606,133052719054958),(607,34760712756848120325087279),(609,15705358563),(610,16242229475),(611,16242262243),(612,1053962171786944566),(613,13282160193960348811304),(614,72845455256526777952116878),(615,136905506963669),(622,6309335972843526832202),(623,1026942225639629000),(624,4353895526037841174575),(631,355825057190502431),(634,16309305557),(635,36876296263881447094837295),(636,30238650343438),(637,16309305527),(641,102265185591326),(643,100617193644201),(644,1117020816129196200),(645,1053962723153830042),(648,486447590205251631),(649,8855473083357954695207),(657,8670987641972487217325),(662,1745049),(665,6457076583911337951382),(666,113811198836895),(667,12282380454),(668,35968457975834282608156703),(679,122105640351707897185026094),(681,1089986572437373051),(682,36876591438802725848416288),(683,62128581468192),(685,1089984921290883195),(688,8855491093359089336382),(694,14832803990),(697,1080977169930977312),(698,711652312129151006),(700,74960263689511699854344224),(707,409860003831472150),(710,100616455323807),(711,1090003059340124272),(712,1117026313418735794),(720,545000982028189728),(721,846779546229489707),(722,50033282474013),(723,4501550540121604096031),(724,164716274055708887249090480861311165595714),(728,1049405241550372920),(731,8892393620597304860721),(732,133605831172274),(742,128655343706227),(743,123314123359377918959812633),(745,3948013091778883608607),(750,102816619479190),(757,12349530278),(758,15052993572493544931360),(760,508939747201507360),(762,16376553623),(764,981886983817895994),(765,102815008792729),(768,1751936541212622854),(769,1121523315976560825),(770,6752310054178900934685),(771,14315123789751604543522),(772,1823994135250550790),(773,1842008533760032774),(774,15089887040847405711394),(775,8670996655768945770638),(776,3318039),(777,3318043),(778,133057081180274),(779,20272877118744098060168285864786772008),(780,14499591248083033849922),(781,118478862892864009660907566),(782,12617998506),(784,3350823),(785,133605831172279),(787,8523219982912189857824),(788,15704973435),(789,15503843417),(791,3350835),(792,67078129041455),(793,136355885326525),(794,7248511035),(795,136355683680375),(796,14647165200672710262850),(797,513466439257718867),(798,1824012830908153922),(799,15052993570294320398402),(800,86869606842478),(803,66524144877606),(805,63229301415995),(806,50031738740750),(807,414381198463688735),(808,14765744285),(809,1117021364273741935),(810,1121528813870399695),(812,265729972281516046),(813,1080949676234367008),(814,355818457503318033),(815,1094500068474937498),(816,14496743495),(817,1058459725644046478),(818,129207314800733),(819,531483586009358398),(820,481935193209561105),(824,936862535235526815),(838,129207382008015),(852,129207985717422),(866,133606367944887),(891,133605428519069),(892,17594266599438),(893,133605428519128),(895,1117024664487215311),(899,932347938948243606),(952,1053968768856678506),(962,133605361385670),(963,95667176218673),(964,495439944778072134),(965,62127709175878),(966,131956832059503),(967,125359158403281),(968,16309305531),(969,131956831797359),(970,30789479956497),(971,1117019161626460249),(972,6107512858),(973,1117024659184681049),(974,12617998487),(975,1058460275534569670),(976,932357836364963985),(978,545000433883349047),(979,1094503917638443206),(980,125358889861273),(981,544999334170386520),(982,12215238719),(984,5906235423),(985,64878904459326),(986,1035928531555958934),(987,62125561348125),(988,1058466873409683663),(989,8188231709),(990,1058472916629209118),(991,133605428519114),(993,8412692695292820635790),(994,8670987648019868377263),(995,1026937277300465809),(998,1058448728514674830),(999,66528171900990),(1000,1094478076094898346),(1001,30226576909058900492615714),(1002,1080983767806247005),(1003,1080949679992578107),(1005,133606166618295),(1006,1049405241550602328),(1007,65287861017442228441317455),(1008,128657491705979),(1010,131957100691567),(1011,62128313196576),(1012,1053945129088696474),(1013,10738720925),(1014,136354878374007),(1015,1040440377856114857),(1016,279256165937053721),(1018,7969822188495894134929),(1019,100615985512590),(1020,128657021952174),(1021,3959881776),(1022,136355885252793),(1023,62125561430054),(1024,1053962173465305238),(1025,133606099501206),(1026,8892357580805170086086),(1027,5368971293),(1029,8597218666330316988586),(1030,3959881759),(1032,1044962122311065775),(1033,87971601793177),(1035,932341340871843994),(1036,6715330993791546343470),(1037,32989308649504),(1038,1058445978594369566),(1039,14631256187),(1040,86322065391674),(1041,133603280773277),(1042,127007553347786),(1043,8670811983992618975386),(1046,1117005969500332110),(1047,1040432131183337622),(1048,614054529363309102598229131288),(1049,932341891634380959),(1050,66528171753532),(1051,14315123807345938333762),(1052,1116992773750186014),(1053,1080977170870689822),(1054,103366643802285),(1055,720925),(1057,1053944577856069660),(1058,16309330098),(1059,14698610838),(1061,16309305499),(1062,64878770217022),(1063,932341340804694166),(1064,12550668447),(1065,63229100089406),(1066,1026942225169875094),(1067,1094503917571162290),(1068,114363102470286),(1069,1080992564033478686),(1070,1044962120432017583),(1071,1040432130981970062),(1072,1035941174596984862),(1073,1053955573106466846),(1074,64878568890427),(1075,78617229123606),(1076,544969643799085081),(1077,6174736413),(1078,103915862761628),(1079,69823878640316744065187990),(1081,15369625702),(1083,25840603807761),(1084,8892375592454766067885),(1085,14497259703),(1087,544969643799273504),(1088,1116994974383554617),(1090,8855414550312466382990),(1091,131957100232815),(1092,129206173802669),(1093,545000433816109112),(1094,34088618819613),(1095,517946946456313882),(1096,986375740105891990),(1097,87421711761561),(1098,8486484158688973414439),(1099,14698340441),(1100,12483674158),(1101,87971601817750),(1102,130307833036972),(1103,927843783054589984),(1104,102816753819802),(1105,9150404802557564420126),(1106,414381198463688730),(1107,9150562458240732831905),(1108,1116979576859156510),(1109,102816283836477),(1110,127008761307302),(1111,522480784800964637),(1112,126458535723191),(1113,66528171671602),(1114,4353710854811471257622),(1115,8634058125027579388063),(1117,1053944579131490446),(1119,97310940299296),(1121,103908010033184),(1122,1040456872140914830),(1123,1085496717980950733),(1124,136349642858551),(1125,9150639005139001606187),(1126,127008090243279),(1127,7600878275628829687840),(1128,73450766964291902237212876),(1129,481918149437308975),(1130,4464643554371321651225),(1131,1085492868750647503),(1132,16443449524),(1135,87421510336535),(1136,1058466322848465038),(1137,453131393450611783193021956147),(1138,66524144861216),(1139,14698152095),(1140,9150666051479267909830),(1141,32439351369757),(1142,1058448728581857422),(1143,549472143847866410),(1145,2914864804417272725521),(1146,67078129066031),(1147,36876591447815424003498039),(1148,109408990912586),(1149,8375664084311025746090),(1150,14698496187),(1151,101167351988383),(1152,531454995955179545),(1153,1026936177453219993),(1154,1094500068474699926),(1155,120960977617083),(1156,129207784546474),(1157,842269349196808334),(1158,96218677321870),(1159,4353683833214512390166),(1160,549505682375499838),(1161,508936997617008665),(1162,1080983764853260320),(1163,5905842205),(1164,8928935763092401496078),(1165,1058466323049865370),(1167,131953073455153),(1168,131951059410991),(1169,1103448437078949944),(1170,132505044336841),(1171,14765744330),(1172,977347647512674360),(1173,126457931743382),(1174,118761148981398),(1175,13288824982),(1176,1117027410178801816),(1177,133605361270938),(1178,127007486197902),(1180,6936818032816577257612),(1181,1026942225169916054),(1182,936862535503962271),(1183,8523422703179470684310),(1184,15369224225),(1185,1117026313418997970),(1186,14698143886),(1187,1040432681274695830),(1188,932345739924988058),(1189,14496784534),(1190,4501550554418946785362),(1191,4169459582458443063310),(1192,136351858401432),(1193,120410617782426),(1195,1040434330542137494),(1196,6161743979463571816470),(1197,129207314800791),(1198,10604380193),(1199,1040455772629549230),(1200,131957099716687),(1201,1035928531287408799),(1202,1103448437078818872),(1205,1094477526070542490),(1206,134705006460988),(1207,1080977172481056822),(1208,62128312803345),(1209,133605361385622),(1210,14564335648),(1212,8375353294700218466342),(1213,1058466322915647686),(1214,6715263390866586460175),(1215,508936997617000473),(1217,1094477526070411414),(1218,133056142303399),(1219,12282405017),(1220,549489186278096927),(1221,9150404794860983148576),(1222,62128514138129),(1223,133603213525146),(1224,8670992143371883397274),(1225,62129588420682),(1227,1085468127255675049),(1228,265729972281491478),(1229,3959816224),(1230,481935193209561117),(1232,134702725243050),(1233,2914864804417272758289),(1234,8043483010116975058966),(1235,1080993118353580239),(1236,100615985537169),(1237,127007687565462),(1238,48383880978464),(1239,481935193209790493),(1240,788217356233130129),(1241,1099011914909311159),(1242,1116979579207491614),(1243,67076316872778),(1245,7969669046863015927882),(1246,9187573048776301314216),(1247,747675611052884017),(1248,1085494518957400233),(1249,66525755678752),(1250,9150566958538603757600),(1252,8634112154473641828406),(1255,6107578442),(1256,67077994807387),(1257,1040451924406165709),(1258,508967234186854414),(1259,1121523316110778572),(1260,247715573772001294),(1262,136905641050262),(1263,109962371203209),(1264,14497235123),(1265,6107627552),(1266,1053962723422486682),(1267,50031738896413),(1268,68916852234211894783967389),(1269,927841586246377526),(1270,35969712453510486592585759),(1271,1085496717980852429),(1272,64878568759355),(1273,36876702141800010991755319),(1274,7600896314770914394139),(1275,1035947773277429850),(1276,7969488879787303952398),(1278,279240771163602966),(1279,4026990623),(1280,1121523315976298665),(1283,133055067865178),(1284,8966135536155247419546),(1285,3959832618),(1286,414381198463688733),(1288,6419876808651683659807),(1289,69822218379288214724108320),(1291,8855274911783164182555),(1292,14161477815),(1293,1040455771153162409),(1294,129206643695786),(1296,32438948716573),(1297,64878568759358),(1298,15503843483),(1299,14563377184),(1300,136355885252797),(1302,4243016880121228550169),(1304,34456821090472030252384262),(1306,124808193777771),(1307,8707921672962785812686),(1309,133605831123122),(1311,360331405596942367),(1313,1842027227269890082),(1314,1053962173465280654),(1315,1121523315976560841),(1316,1062978718233125037),(1317,1085481321395208337),(1318,133603012305055),(1319,12349530293),(1320,133606166618271),(1321,6863008529724555575328),(1322,8006706650200255479862),(1323,66528171745309),(1324,100616052662426),(1325,1116993324847669278),(1326,1040428282691272873),(1327,8855495625552529318092),(1328,549504033309188158),(1329,15704932475),(1330,986391134476787871),(1332,1026940026213752974),(1333,50033081294880),(1334,1053962723153895575),(1335,8080601748624641482903),(1336,87971601694743),(1337,8412701696994047139994),(1338,10067058771),(1339,12214329398),(1340,62126433886240),(1341,34088618950673),(1342,118761349963929),(1343,8375371313497579864114),(1344,8671005645374336917646),(1345,136904701657289),(1346,1121529911972405426),(1347,14497136791),(1348,1769670),(1349,132506655146185),(1350,1094507216374653129),(1351,14765744315),(1353,1712329),(1354,15503917257),(1355,133605159985353),(1356,128655075270710),(1357,4058765631409378418702),(1358,1022375945392742442),(1359,680077630741143578),(1362,1026942225773822109),(1363,945838390489243680),(1364,62128581632032),(1365,8855495625550381531290),(1367,136904500256972),(1368,66498447071048940483936400),(1369,720663362091008142),(1370,130307833036989),(1371,846779546632380594),(1372,1121529911972421813),(1373,7600878300365559554063),(1374,16376553698),(1375,1121529913650503881),(1377,127558852821199),(1378,14497259679),(1379,1058466323519676623),(1380,1049458018310078580),(1381,8929246551607455588502),(1382,15503917263),(1383,1085481322938507406),(1384,133603280773274),(1386,67077994414109),(1387,1121496924475957398),(1388,932333094467453073),(1389,1040455772025577647),(1390,10671595673),(1392,36876185511350615042121759),(1393,1053955574717079606),(1394,1117006520397512823),(1395,1058448728716075162),(1396,66526560649241),(1397,1094503914618085530),(1398,14094090329),(1399,6419962367698016714766),(1400,986391134678106271),(1401,136351656902713),(1403,12215115830),(1404,6457126115804482863136),(1405,981868289771388985),(1406,66524614664224),(1407,64469789108231569903833894469482364962),(1408,122407096840658888262115334),(1409,14905419600110645796898),(1410,1058459725644292241),(1411,102816485294234),(1412,9150404814659709632569),(1413,120410617757847),(1414,941311152100073542),(1415,136901412388918),(1416,6107562016),(1418,1058449279075868826),(1419,32438747398161),(1420,8966176092744169758924),(1421,1035927981598785678),(1422,124807925784691),(1423,1085463728604979342),(1424,1040456872946253974),(1425,120407261962393),(1426,517963988886544413),(1427,1058449279075868829),(1428,128655343706179),(1429,1116992773749678110),(1430,644075225222864970),(1431,495422350444281870),(1432,1117026313418776754),(1433,517946396431851546),(1434,66528171491357),(1435,62129588363324),(1436,8486322025807343861928),(1438,102815008759950),(1439,7748465777505060724878),(1440,1491007),(1442,481935193277063182),(1443,1094503917638443174),(1444,131955220938833),(1445,101716571013289),(1446,1094478076094898333),(1447,74960116115560208347357206),(1448,819754099772031039),(1450,1058470170803527855),(1452,120410080772283),(1453,96218407903247),(1454,134156727582907),(1455,62126165450784),(1456,96217938993297),(1457,1053944579802652841),(1458,972865490979594376),(1459,65289410557456870878118033),(1460,96768768688143),(1461,6174736409),(1462,990912328639144093),(1463,131957033476281),(1464,119857371389982),(1465,1085496716705767622),(1467,50033684906013),(1468,66524614721561),(1470,544998783004925981),(1471,119860794867915),(1474,103916131229846),(1475,100616052662429),(1476,12215238702),(1477,133602945056927),(1478,64878904459323),(1479,100616052662414),(1480,824246153520562329),(1481,8707921672960638042284),(1483,1116991675178483832),(1484,932346290217803935),(1485,133606300934298),(1486,7600851288121161269392),(1487,1058442681200779430),(1488,927825093571960856),(1489,1094498966815842487),(1490,9150675030637351862389),(1491,124806650757288),(1492,131951999451169),(1493,1089990967061004381),(1494,1116992770998689846),(1495,129205234262191),(1496,134156727894235),(1497,62127708831773),(1498,123615100178952994213257226),(1499,990912328102273181),(1500,68915671624569631903293594),(1502,136899801776158),(1503,1094506661450473502),(1504,103366643867802),(1505,12550856870),(1506,14831779872),(1507,1040432681274720431),(1508,1040418382992457758),(1509,127004197216286),(1510,1040432681274695839),(1511,644048833722179610),(1512,549505682710954013),(1514,927840490828922958),(1515,8486430115490425069607),(1516,549472143847800858),(1517,128658296397871),(1518,8117288054694580789388),(1519,8043618172539943247899),(1520,481918149437243418),(1521,3948017612972643278879),(1522,535958595448340503),(1523,517946396499173398),(1524,1777693),(1526,517946396499173414),(1527,927827290380279867),(1528,1035926881885814886),(1529,1080992565912526906),(1530,133605361328329),(1531,134156727763095),(1532,12550840477),(1533,4058639521273291726862),(1535,136355885293753),(1538,986399381551554618),(1539,32989040074777),(1540,1294399),(1541,67078129041467),(1542,67078129041470),(1543,128656685785135),(1544,1099011913835569335),(1545,1769651),(1546,62128581246993),(1547,545000979813539888),(1548,644064778452729887),(1549,846779545021571229),(1550,1080993118353318063),(1551,7919747131),(1553,1080993118353195051),(1554,127005942538415),(1555,133606435250331),(1557,1085494518957334697),(1558,481928594797748241),(1559,1121524415823536303),(1560,914281307998478367),(1561,12282282041),(1562,549504033309417534),(1563,64878568521787),(1564,549504033309048879),(1565,101712409255968),(1566,133605428519099),(1567,70730683775565250262589585),(1568,788217906391629969),(1569,8670992152169519866010),(1570,117570471193471488694116358),(1571,9187573052624927580329),(1572,32439351377949),(1573,3959881760),(1574,121504223100988),(1575,1085496716705767594),(1576,932341340804661275),(1577,14315123807346273828881),(1578,66524413354016),(1579,119858982248502),(1580,117570471175457090184601610),(1581,945841693990191136),(1582,1035941176476033082),(1583,62126366777376),(1584,12415623200),(1585,12415623199),(1587,8043600154838469697559),(1588,119304595562528),(1589,121503618818080),(1590,103916131229862),(1591,3357663238224448061471),(1592,101167352111273),(1593,544997681010171936),(1595,936862535235395729),(1596,1089999766509469807),(1597,15705260155),(1598,1116992773615460380),(1599,16242131067),(1600,136354072559709),(1601,1117012562409095200),(1602,981884780230918176),(1603,842272098311438490),(1604,16309223583),(1606,64878367195183),(1607,16712097975),(1608,549505682375163959),(1609,16242262139),(1610,113260167282749),(1611,62266579585166722964086928),(1612,1026924631440031901),(1613,1080983764786307162),(1614,131955220668523),(1615,126457662529583),(1616,1116978477548183583),(1617,8855419042361449373723),(1618,842269349196734606),(1619,8855256858896579870752),(1620,981868287556321304),(1621,824254950418817166),(1622,1085492866602901649),(1623,981870488794849340),(1624,1089970077414260850),(1625,131955220668463),(1626,8855274911782358220830),(1628,119856431865872),(1629,1117021362663121002),(1630,8855419025868774957083),(1632,8855495627752022433903),(1633,711631420401696798),(1634,8043708243427744768027),(1635,127005942538409),(1636,8043708259925788049435),(1638,549502383840256055),(1639,1085494515534741673),(1640,131953878589552),(1641,8043618185727237677083),(1642,66498483964537087903039633),(1643,55315034689386229911437448),(1644,1117025762320244814),(1645,10470162465),(1646,1080977170870444062),(1647,1080992568060108912),(1648,131956026073200),(1649,990890335050899596),(1650,1080992567254687822),(1651,71032804604058107328569498),(1652,1117005969499996217),(1653,32988570443808),(1654,1117019162029252638),(1655,113260167282721),(1656,1026919682966642856),(1657,819742001586921502),(1658,783693413291532350),(1659,126456051982451),(1662,1117012566570098778),(1663,1117021362931589240),(1664,1053944577990287390),(1665,1117021365079072888),(1666,15704998011),(1667,8855491099955487432747),(1668,128653464657950),(1669,7600896314764337471503),(1670,1053968764628787306),(1671,1089973375009251358),(1672,1089999768120082543),(1673,1035927979517992976),(1674,9150422761980157100064),(1675,1080950782457413665),(1676,16241868923),(1677,1116994974384054330),(1678,119856432111632),(1679,126458467934310),(1680,131951596797985),(1681,10604445729),(1682,1117024661198004336),(1683,1035927980054863896),(1684,4169446095851635728398),(1685,1080962878159519856),(1686,1117005967486820430),(1687,981883686357368922),(1688,1116994972370542650),(1689,1040456322586566806),(1690,136349911810141),(1691,113260167405646),(1692,409860005374976025),(1693,1080949682677350433),(1695,8670987648569691291822),(1696,1080992565912625264),(1697,16308961463),(1698,62128514523168),(1700,73148683038287243408384145),(1701,1117019163908300858),(1703,1117012018358452376),(1704,136355684073591),(1705,8043613682685285965914),(1706,1116971880411979792),(1707,1089984369185931345),(1708,1035946673833361558),(1710,126456388051118),(1711,1117024656970113136),(1712,1080990362393010288),(1714,1089997567486255182),(1715,12550865079),(1716,127008090218646),(1717,4501487472134567878682),(1718,981897980947685454),(1719,1117009269914534038),(1720,1085492866602901679),(1721,596756014607177867081553363110),(1722,8855473078960579854398),(1726,9150512881256066572303),(1727,8855419053359652667422),(1728,986399377256710204),(1729,1053968769125048378),(1730,1053968767111782428),(1731,1053968771272532058),(1732,8633724803119682150415),(1733,136355683197048),(1734,102816619421759),(1735,981863891188031569),(1736,8855419042363597078560),(1737,119857237147681),(1738,1080990366889271354),(1739,66524413354015),(1740,1080966173405634672),(1741,1116994970424639603),(1742,981871590654828571),(1743,1117024664419237999),(1744,14698610871),(1745,837753097735831600),(1747,1080990366620901488),(1748,8117414156033902870561),(1749,549505682710945851),(1750,102815008759953),(1751,85771571142672),(1752,116010759012502),(1753,1062978719843836079),(1754,549505682711101502),(1755,828748653367795848),(1756,119857371365409),(1758,1058448729051619482),(1759,10604478497),(1760,113260301500449),(1761,126454441230369),(1762,102814941667361),(1763,1080983769819603056),(1764,5030616993865470451630607920750618),(1765,126456320450662),(1766,128653464518689),(1768,545000982028181536),(1769,545000981961072672),(1770,531485235276660795),(1772,128653061865505),(1773,6174736416),(1774,1117024661197946937),(1775,8412557572458243481754),(1776,8043600137796039696416),(1778,1053940177259315262),(1779,1053962173397459034),(1780,614090800643080692942035091512),(1782,1035930181091385402),(1783,131957100494959),(1784,32439284260889),(1785,6174670880),(1787,8043618169239059775520),(1788,8412634119907006685320),(1789,1035941176207663182),(1790,1094496219311980698),(1791,8486150854381987651616),(1792,1058466323049865373),(1793,62266395009605503776317472),(1794,8855364983772758269967),(1795,945853788618694804),(1796,12483526717),(1797,119857371635742),(1798,119860592615502),(1799,1117019165250486383),(1800,614090803668783572938941390880),(1801,66498484090637877469454481),(1802,72846340961464289745772680),(1803,1089973376619864118),(1804,14563377181),(1805,102264782938136),(1806,136349106503713),(1807,1117019165250732151),(1809,133604958216342),(1810,302090618993554676767716147247),(1811,85772107784216),(1812,8670996655769617293516),(1813,1121498569716383806),(1814,8375353290849712988198),(1815,1080990919330308294),(1816,15705006203),(1817,4501415426636164587551),(1819,272377034223455931813167620113),(1820,8855473050373008637999),(1821,8855148803294063091727),(1822,8670987641972487307438),(1823,119856968982552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8940dd84130661 0x10402b82f9097a 0x34640df8c7f1926 0x6ec4cd4057837e) (w 0x3a458a41bf844a 0x3cc41344bd8616 0x90411e8cb1097a 0x1c1c3a644bd8082)) (q (w 0x15c25e877f0a7e 0x31e225ec04100ca 0x10403284bd0e0e 0x6fc39744bd80ae) (w 0x1c6a25ec4bd037f 0x66404d80b1116a 0x8840be86a10826 0x213c02084bd00aa))) (q (q (w 0x77a28dc04101ce 0x1cbc28d86bf05ba 0x15441981b903a2 0x1c1a16ec4bd0082) (w 0x22d228dc04100ca 0x1cbc0ef80d711be 0x34440c7871b0a36 0x6e4110817d05ba)) (q (w 0x104c0cc883300aa 0x1a8425e80570082 0x1a8415b84268333 0xb7602b819918f2) (w 0x9d40c18a1b1961 0x734058882f0602 0x1040c78c25043a 0x1dd463c84bd0376)))) (q (q (q (w 0x60e02b874d0a92 0x6640c182dd0e35 0x325c64c85328307 0x23b40e8804f14ba) (w 0x60c3978065175e 0x1d3463c85490eea 0x15c020876b0332 0x2bb441f4183897a)) (q (w 0x213c63c8ae70116 0x1940c18add0d7e 0x666079804100ae 0x2b7402a80290261) (w 0x60c02080a50332 0x3d45d58df28053 0x2944d880291aae 0x60c56e81bb0082))) (q (q (w 0x294037812c8053 0xa40cc818315ba 0x30405f83748053 0x7b408a810d154a) (w 0x1d6c0eb808f03d6 0x77c06c80e30d7e 0x1b6c3b580650e5e 0x1dfc63c8d110052)) (q (w 0x6e402b877b0a76 0x131c0b5804080df 0x77402b8d1118f2 0x15c63c8d1100de) (w 0x1c6c04d847680df 0x5ac56d878303ba 0x1bc35083530caa 0x31e468884c70826))))) (q (q (q (q (w 0x1dec29d877f0082 0xa448c406f80ae 0x8bc30e872e817f 0x33c0ee875b063e) (w 0xa436d81bb01fe 0x2fc35084c71856 0x63c10f80370e36 0x1dfc6888041043a)) (q (w 0x15c63c877b0a76 0x3f43ad406f80de 0x2a24397898501c6 0x27f401b822111da) (w 0x1b6c0dd84130242 0x14fc3bf84d90052 0x10402b8acd0e9a 0x6e415340bf80de))) (q (q (w 0x46c060c21f11da 0xa436d8041006e 0x3f60718a06819f 0x3f4397808b15cd) (w 0x26c22180cf023e 0x6ec0208413017e 0x2fe03780290db6 0x7dc27285630bfd)) (q (w 0xa5c10e8909143a 0x1bc0208baf03a2 0x1afc673875a819f 0x33c39780d901c6) (w 0x1a843d4845d08be 0x104c3b5811f09f2 0x1bc01486db0376 0x12d2067c0bf0e36)))) (q (q (q (w 0x3f602b81bb0776 0x1dac3078367038d 0x3f43a6411b8376 0xdc476872f0236) (w 0x10405f8449019e 0x2fe03780290db6 0x2fc61282b1084d 0x185205fc04100de)) (q (w 0x1dd429e877f0296 0x1c6a067c057017e 0x14f43bf86150882 0x1bc02b80bf0eea) (w 0x304020406f819e 0x15243a680ff017f 0x35c0dd87751a22 0x71a060c05700de))) (q (q (w 0x35c01486db0376 0x2fa060c0c100de 0x35c0608c79179e 0x15c0dd841300de) (w 0x1afa014c0290db6 0x266c184872f164e 0x8940dd81e705f2 0x11d2037c0290082)) (q (w 0x86445640bf869e 0x1043b58065118a 0xa46888c79098e 0xa40df805700de) (w 0xbc40f888fa8053 0x1060c7821d178e 0x15e0eb80a712a1 0x1962be85b51261)))))) (q (q (q (q (q (w 0x1be34a853f0d3d 0x1f7a060c59b1819 0x108c01440cf816e 0xfc4fc88f281fb) (w 0x223c233856e81ff 0x165c2c18251106a 0x12bc237411b8b96 0x122c452416b8f12)) (q (w 0x121c24488368307 0x4d43f58d228333 0x7fc47741bb9c4e 0xa20dfc25117da) (w 0x2c6437d41c78b72 0x77e5d0869a83af 0x1d3a0f3c4a30051 0xa20f6c687007e))) (q (q (w 0xebc5e741ff8afe 0xebc57c86dd0766 0x35c30e82f90766 0x3cc36e8ca101e6) (w 0x48436e421981da 0xecc1d7803700aa 0x1a1c02a86dd0282 0x30320a0c90d00a6)) (q (w 0x1ddc29e82f70ab6 0x1e044c783b3075e 0x8be10c821d0482 0xbdc13ac08b1355) (w 0x8640a0809b045e 0x1ea44a98c828283 0xd6c06981350892 0x22c3b7809f0d46)))) (q (q (q (w 0x92c041829f00fa 0xecc1d7861d05ee 0x5f402a86dd1696 0x1c744868219034e) (w 0x2ce20a0c1410312 0x22c5cb81f11356 0xbdc58382630106 0x5060a082190c3a)) (q (w 0x5040c4c98f0c6d 0xa5e0c78bc2845f 0x504117896b1aa2 0x2d470f41418432) (w 0x50414b82198fda 0xa9e2188a28845f 0x21c30e84430afa 0x8bc31b84190102))) (q (q (w 0x50410c82970312 0x383c10ccc0d0313 0xc5c4c78d8b0282 0x8be17b82630e3a) (w 0x1d7400d85c90431 0x2dfc27285628037 0x194c3c088891b66 0x7dc10e801b0a7e)) (q (w 0x5043a782f503e2 0x68c4858b968037 0x24fa0fbc1d1160e 0x2e5c00d80830116) (w 0xbdc583822f0ede 0x91463f401b83a2 0x1c740458317181a 0xdc17b81891b7a))))) (q (q (q (q (w 0x62c0d78b4703ee 0x333c3c083df0a7e 0x8bc52e823f0d0e 0x7440a0874f0036) (w 0x3b4650811e8037 0x3cc36e80d7006e 0x6c0798c090036 0x8bc10d85dc835f)) (q (w 0x7de13180b1105e 0x302407983170e3a 0x7de07981f68433 0x8be3298ad107ed) (w 0x86411782e71bc9 0x6bc02a865301e6 0x4640fb871d036a 0x27940458af0845f))) (q (q (w 0x914333875c848b 0x7dc38e81b5045e 0x3cc08c82190efa 0x7de0d780550e9e) (w 0x3e4117c41713c9 0x263c0144245835e 0xb765e18636852f 0x86c16e8a9d0f21)) (q (w 0x1d743a781890372 0x30340d7877d048a 0x91468186530432 0x200c0144189835e) (w 0x15f4153879c848b 0x9a420c843f088e 0x50410d82dd06b7 0x96c57243678312)))) (q (q (q (w 0x86c1d982dd06ce 0x1e4216ec1890282 0x6240d783530986 0x5343bb435b86b6) (w 0x86c10c877d115a 0xb740c48e310282 0x5360d7835b098e 0x1c20d7caed1bb5)) (q (w 0x171c34e421995ce 0xd6e2e3874885bb 0xd9e395884d0e59 0x2e9a1bac301111d) (w 0xacc30b43df8616 0x2e7a1fbc19d04a2 0x4ec4034413847a 0x109e0ec85ae8847))) (q (q (w 0xa2220c5750db9 0x9840144415882a 0x119e2c5802884c3 0xa223ac57b0051) (w 0x130401444778afa 0x9a613480288913 0xa2251c565098d 0x102c01444af8aee)) (q (w 0x106620c80288817 0xa2132c2650051 0x99c01444bd8b12 0x1306499802884cf) (w 0xa2262c5650989 0x11ac01444c79286 0x1396546802888d7 0xa228dc7a70051))))))) (q (q (q (q (q (q (w 0x28ec0144533949a 0x133e26780288adf 0xa22bacabf0051 0x2af401445778f0a) (w 0x15f654b80288af7 0xa22bfc6f70051 0x2d74014458995a2 0x16e659880288b17)) (q (w 0xa22c8c5910051 0x15942c745db9762 0x177e2b28ba48b1f 0xa22f9c9b30051) (w 0x304401446158fa2 0x187e55c80288c2f 0xa2335ca090051 0x2e6c014466d92e6))) (q (q (w 0x1a865fa80288d0b 0xa235fc9050051 0x17d401446db9746 0x1ba661e80288beb) (w 0xa2376cc470051 0x15946a846f3977e 0x1bf62b28d648def 0x3462380c56519b1)) (q (w 0x13ec01447038aca 0x188e311802889f7 0x343a382cd430051 0x197c01447078aca) (w 0x1c6e42580288cbf 0xa231bc5650c6d 0x208c01440c7818e 0x1cf63df80288e5f)))) (q (q (q (w 0xa23a6cb4d0051 0x2344014425f84be 0x1da664480288eb7 0xa20ecc56503b1) (w 0x15940f4476b92d6 0x83e2b2820e83d3 0xa23baca850051 0x15946a4477b937a)) (q (w 0x1e0e42b80288eff 0xa23c2cb470051 0x7bc014425b84b6 0x1e8e4c1802883df) (w 0x31fa13fc27f0051 0x159464947a78aca 0x1efe42280288f5f 0xa23e0c7db0051))) (q (q (w 0x37f401446fb8df6 0x1f2e2b28e168f93 0xa2362c6c50051 0xb4401447918f22) (w 0x1f46613802885a3 0xa20d6c1ad0051 0x2fdc01447d994a2 0x1f7e2b28aca8fb7)) (q (w 0xa23f1caeb0051 0x388c01444f589ea 0x200e64780288fe7 0xa22a9c5650aa5) (w 0xb3c014416982d2 0x20265c58028859f 0xa22adc5650ab5 0x75c014406580ca))))) (q (q (q (q (w 0x75e2b284268053 0x1cb2213c78715dd 0x166460645658fae 0x1f5e02a88c48f0f) (w 0x3032407c3271819 0x10544f24815862e 0x254c2b684a09047 0x8722b6ca8f020e)) (q (w 0x1f142238b1d117e 0x4d442783170ada 0x22c30e82f910a2 0x20a605980f305ee) (w 0xadc3be81b10d39 0x22c414832f0572 0xc5c30e82f705f2 0x6c6428813501e6))) (q (q (w 0x20546f78c2b064d 0x2cc427825d02f6 0x128c3b181cb01e6 0xc4a414c1b103a2) (w 0x20ae0468281020a 0x72c428882905e6 0x20a60d880f30166 0x157464c849d0061)) (q (w 0x13b461583470ab2 0x20546f783271516 0x20a4206808b05e6 0x299410d87630946) (w 0x213c0d881cb03a2 0x3cc0598133009e 0x10640e5882a8063 0xc414b82690b12)))) (q (q (q (w 0xc607980b310a2 0x10cc08282810131 0x266221808d0186 0x30e6f784fd064d) (w 0x21343a58a9b0eb1 0x13b440741059692 0x22c25182f70436 0x6c628683170832)) (q (w 0x15ca140c09905e5 0x127622481350bfa 0x5f424e864703ed 0x92c13484a309da) (w 0x6c449584430502 0x14340278851109e 0x3cc05981330062 0x127618b887e8363))) (q (q (w 0x62406185fd0209 0x22c17982f9093a 0x4d44278317082e 0x1434027803710a2) (w 0x30e07980b30266 0xae4606854503ad 0x110c22485bb03ee 0x3cc4278133062e)) (q (w 0x4141348280820b 0x214401881b10186 0x262061c0f30166 0x214413485890832) (w 0x4162cd80998166 0xbba061c0f30186 0x1774158821b1186 0x2bdc6b38d8d04c6)))))) (q (q (q (q (q (w 0x2cc4288133026a 0x15b2061c0f30186 0x2b9c58a87a70116 0x2cc4288e310fc6) (w 0x2c82061c0c301e6 0x4d43f5418981ea 0x1c842a2872a8363 0xa0631b8c0c83ef)) (q (w 0x1c208ac0930229 0x1d5a177c5f70a8e 0x5540dd44fd9936 0x157606087188ab3) (w 0x1c7453b82870f9d 0x1a3c0a489168adb 0x15b4355844908be 0x16ee19f8d4e8293))) (q (q (w 0x1c722fbc49516f9 0x2aba407c2870f9e 0x1fc087880f0746 0x2d043898bb716da) (w 0x4fc5e2814901e2 0xa021d1c4490d1e 0x20565a0828708be 0x278a1d1c3a30b8a)) (q (w 0x1c3c40a868f027e 0x1b1c2e284490746 0x1aac09c83568747 0xd5e04384768273) (w 0x12ca187c1f1061d 0x4e609c8135084a 0x3072259c08908ed 0xe842b148158912)))) (q (q (q (w 0x14c1fa83cf094e 0x5c60b88d1a8743 0x2ce2253c14f0d59 0x1d72414c16f0396) (w 0x1ae206ec6c101ba 0x20c35f482b829e 0x1c4c419c1c70e36 0x2aec45d86f09083)) (q (w 0x1c3413f8bfb006e 0x10c41a38381070a 0x11dc1a48365050e 0x21c36384470cda) (w 0xddc37480f50102 0x1054389873d08fa 0x11241388dda84ff 0x106a1b2c27f090a))) (q (q (w 0x19b44208415119a 0x204336441b86ca 0x2c3c3f6443186ca 0x30240f18c0d0f16) (w 0x9c419286f10fc6 0x1c542a4809b0692 0x106c2bb84890e1a 0x210405986c706ee)) (q (w 0xd9433684310982 0xc0c54c8c4c8863 0x130c1a88aa50d56 0x1c4c1b285771082) (w 0x16043ed427f84fe 0x19b420a870904fe 0x10c4536843106ca 0x9fe20d83650cda))))) (q (q (q (q (w 0xe040a48499124d 0x1c4c557880e8607 0x195c0d043658606 0x16ac1ae85a88343) (w 0x376c25a83970922 0x17f438e8637175a 0x9c4385871109b2 0x18da1aec7190892)) (q (w 0xa1c6068713155e 0x18f45d681a08837 0x68638e870b0e22 0x106e2e28a770835) (w 0x1ebc3d380f119cd 0xcfc0a487130f96 0x17f465344318836 0x29522bbc70d04e2))) (q (q (w 0xf6c58745a999ee 0x1bc418c880e8f97 0x106c18188ce8633 0x9c4181c9e30e1e) (w 0xd744e446f18892 0x1c3c20d84b9118e 0x1c64138844913c6 0x66c38a480f8de2)) (q (w 0xc642cf871706ba 0x191431e8657101e 0xd9438683d9067a 0x12d44f1870f0de2) (w 0x11246ed84910e22 0xe44218828704e2 0xec20cdc70b0836 0xb40cd83850a5e)))) (q (q (q (w 0xd9438683dd0ce6 0x12141ea86f10e32 0x278c6ed84b50e1e 0x106c0a482710892) (w 0x66c1ae8cf68337 0x1eb413884490606 0x1e841c08c848337 0x11242dd81610aee)) (q (w 0xc0e0cd841b04e2 0xc665a084310b51 0x12d41f483e70341 0x9c422486371bb6) (w 0x19cc18c845f09b2 0x6860a4830302be 0xe8a181c7cb0e19 0x145438b41a18342))) (q (q (w 0xb9423886630ad2 0x8401186730e1a 0xdc0718039008a 0x132010c271063e) (w 0x182c30085cf18a6 0x161c243809d0042 0x1c446ed84b5063e 0x1a3c138870b0dbe)) (q (w 0x1b1c0d0870908be 0xa1c20d843103fa 0xc0a010c19b0892 0x106c25a83d513a6) (w 0x1c3c67b844904e2 0x10c41438c0d0042 0x16ea010c56d1682 0x10ec338402395ba)))))))) (q (q (q (q (q (q (q (w 0xf5440c870d0266 0x56c33984b502a6 0x1a3c0fe82710892 0x106c0cd802308be) (w 0x1fac0a4802101ce 0x1cb2011c0210292 0x2d246f9404d8a7e 0x54e29f87188293)) (q (w 0xc6a094c04f0251 0x14ec34e419b8136 0x1f3c3b741a18d3e 0xc546c68726850f) (w 0x5dc0bc817316a2 0x13442bd42e59812 0xb94606430389ae 0xcf640887608633))) (q (q (w 0x152c3b18db300e1 0xd7626a84d10a86 0x147a1b2c37b09dd 0xe8e26a84d1070e) (w 0x176a20dc5c50605 0x1f3a218c4d109ae 0xb943e7452f8a96 0xc6620d83188ad3)) (q (w 0x15343b183a30e89 0x15a43b743a385de 0xb9403883a30adb 0x1f3a2bbc4310bfa) (w 0x15dc4088bf106ba 0x134c26885fd0ede 0x5dc0b9843105ca 0x2b0c3a2457782f2)))) (q (q (q (w 0xc641ae85450ec2 0x134c2688db30ec6 0x166c18cc2e509aa 0x15ee2bb84310e26) (w 0x15ec03883a31819 0x1c4c2cd841b05ca 0x19f21d1c4310aee 0xb94112824314f6)) (q (w 0x19f40ab8df28863 0x2cf44a0457787aa 0x2d1458880370ab2 0xf542bb83f50e8a) (w 0x122c26984310ac6 0x36cc3b183a30ea6 0x2c221d1c4d509a2 0x5cc14483a30bfa))) (q (q (w 0xa1a1d1c17702f2 0x2fc41ae82e50bfa 0x13441d187131022 0x5dc0b982e509a6) (w 0x21cc3a2428782f2 0xb94038856d0a9a 0x1c42fe876f0a5e 0x1efa143c2e5050e)) (q (w 0x205a143c28704d2 0x1adc34c86d302b2 0x28345bc80d701c6 0xe1c3a9848b0306) (w 0x1d8c3a281d506ee 0xb9426885430a92 0x60e0bc81730602 0x60c172841b1221))))) (q (q (q (q (w 0x17f43b782870e4e 0x1d4c20084808307 0x288c242856b0a2a 0x11d42ef88350976) (w 0x7046b5824b01ae 0x2e4c2a5876311a6 0x13442ca818300e2 0x106c17284d509ae)) (q (w 0x5cc14387270602 0x17f43b7817902ee 0x92c2b484748307 0xc0426b84d111a6) (w 0x1c45c9876305de 0xa1c39382e509aa 0x13442fe876f02ee 0x2c245f6830283ab))) (q (q (w 0x5f40ea88110e26 0x17f40c1876109da 0xa1c39384d309a2 0x60e0bc817702e6) (w 0x166c2cc833d0e25 0x2fc429e864a83ab 0x5e40b981830ece 0x30da0b9c72702ee)) (q (w 0x1d9c17280710a82 0x282a0bcc7270306 0x5dc39381831846 0x2044389825109a2) (w 0x1c9c26984d102f2 0x21343b1417382e6 0x60c3b382e502e6 0x13440ea41738606)))) (q (q (q (w 0x5e6181817789a6 0x5ca0eac1730d52 0x2e1c35b417982f2 0x4d40a789410e26) (w 0x1c41168c5f1c4a 0x17bc0ea876302f2 0x106c172872702e6 0x1ada0b9c1830ece)) (q (w 0x53c4a086990bf6 0x7a20bcc17302aa 0x75605782cd08be 0x134c26b8c3b0b85) (w 0x5e463481830ece 0x1dbc3b08ac30e8a 0x13442f985930b32 0x1d9c0b984d309ae))) (q (q (w 0x35143a242878306 0x176c56181790ea6 0x1c4c2cd859d0ec2 0x135c2688071050e) (w 0x60c3b382e509a6 0xc2439786b682f3 0x176c3a98b3705f2 0x5e46d981770ec6)) (q (w 0x1d9c26a84d709a2 0x5ca0bbc1730306 0x1d9c67a81770632 0x106c17281770306) (w 0x5de0ab8c1482e7 0x1cb439485991871 0x1c41778d8882f3 0x1d6429e87548307)))))) (q (q (q (q (q (w 0x5b60b68dec850f 0x5cc21d84590f85 0xc0e3818c0c85cb 0x1ea218cc173068d) (w 0x5cc49d433d82e6 0xd760b98902868f 0x11aa1d1c1730f85 0x5cc0bd441b82e6)) (q (w 0x10c60b98aae82f7 0x2a92235c1730f1d 0x5cc462448182e6 0x134e0b9893e89a3) (w 0x235a26ac17314d1 0x5cc26f44d782e6 0x14be0b98bb889bf 0x21ba2b4c17310a9))) (q (q (w 0x5cc35f456d82e6 0x15ee0b98a728aef 0x197a2d4c1731009 0x5cc1bc45bb82e6) (w 0x97e0b9825e86f3 0x1d6a2e1c1731959 0x5cc1fc45df82e6 0xcb60b9832c87f3)) (q (w 0x27a22f9c1730ef5 0x5cc678465f82e6 0xdce0b983728cfb 0x35ca34cc1730f8d) (w 0x5cc6ef46a982e6 0x1760b9805c8d6f 0x183a35fc1731ae1 0x5cc168460f82e6)))) (q (q (q (w 0x6560b9819485a3 0xa2369c1731c51 0x5cc4eb402982e6 0x1c4e0b987d68de3) (w 0x37e20c4c1730311 0x5cc419472782e6 0x2e41af80ba82e7 0x152c66140b9872e)) (q (w 0xa86150807105de 0x264a11dc23b12b9 0x25321afc33b066e 0x13da1cbc3390676) (w 0xcec19b889905de 0x13de38f850d1652 0xf12389c0b30e25 0xcd428a81b916d2))) (q (q (w 0x1d162a2833b066e 0x165c3a9c5fd0e7d 0x1d162e387448eb7 0x1e2403188e50ea5) (w 0x151419b8335078a 0x1d1411282430cee 0xa7409a8a7080c7 0x17f439f82b911ca)) (q (w 0x1b2c01b82010416 0xcd428a84ef078a 0x151418b833b066e 0x1d6c03182891712) (w 0x13bc36540638e66 0x18a100c337066a 0x26dc39a40638b8e 0x11da105c339066e))))) (q (q (q (q (w 0x1ba420a85890c66 0x9a42fe820b01f2 0xe5c39f46e98b8e 0x1ba43ad85c70bfa) (w 0xdc18f87348b8f 0xfb41ce814513a6 0x1ba65668353067a 0x1a4c3a2c03709f1)) (q (w 0x18c2e3871f0dd2 0x36455886ae8ea7 0xfd44fe816101ae 0xe741e8842f0866) (w 0xd4c18b87530746 0x4f404f8119159a 0x171c38f86e90d26 0x1c4c365416180c6))) (q (q (w 0x18c2e384f702c2 0x58627786f480c7 0x10ce1a28c4b0e3d 0x21fa1cbc5c5072d) (w 0x2b1c2d445c78602 0xcec2e888f68dd3 0xcdc71947538672 0x10d4014475b8672)) (q (w 0x139446385db0632 0xcd427740298912 0xd4c37444e5866e 0x1cca277c387159a) (w 0xcdc4e744e589ca 0x5cc2edc7350672 0x18e03187390912 0x166c2fe83970e7d)))) (q (q (q (w 0x16741cb406380c6 0x1d8622487688dd3 0x1d8e19c8337136d 0x10ce2a584330de9) (w 0x288c39a80a90cd9 0x1d8436581450866 0x1cfc22484530d26 0xf7433b44338bfa)) (q (w 0x2c1c2b184b10b86 0x131c28e85170e66 0x1a14260891b0d42 0x3c42428481092e) (w 0x1a4a258c41516da 0x1b2c0aa80eb1126 0x1c7c18089ff065e 0x1abc51187350962))) (q (q (w 0x249424044b1907e 0x131e20a83870f72 0x15643658b610ced 0x122c6ed814502ae) (w 0x1bd439984c70e6a 0x1abc258854b0a92 0x10ce2fe8433107e 0x150c51181730e69)) (q (w 0x1cdc21987390986 0xc5c39f82b90dd2 0x18c39b859d0bfa 0x12c62eb875a80c7) (w 0x1cd228bca9f068d 0x314436545c38962 0x1c7a342c4b108e2 0xcdc34246a18ea6))))))) (q (q (q (q (q (q (w 0x13cc49146858672 0xcec19a84e08dd3 0x1d6e39b859d09c3 0x1d86031835f0e75) (w 0x1cec2a083210f65 0x1d9e37a859b00c6 0x1e42270c4e10e6d 0x1d9c3ad87390912)) (q (w 0x1ce23adc6f50ec2 0xcd43c547619326 0xc847124767866e 0x1d6c38f85410edf) (w 0x18c39d86f5045a 0xc640dc89088ef7 0x15d424484cf052a 0x1cfc116877b0e72))) (q (q (w 0x179c0b6859b0b2e 0x1bd4031873b0512 0x1cd214ac75b0e3e 0x13822bac5411baa) (w 0xc842ba81730912 0x1c7c031873b0dea 0x1d6c14a84f70e72 0x1d6c38f82950ea6)) (q (w 0xc86244895e852b 0x1c7c2e1895b0cd9 0x1f8c040894a89c3 0x1e42270c29509c2) (w 0x5cc2e144f78986 0x13de26184f70e3e 0x268446c44e189c2 0x1f8c134808908ee)))) (q (q (q (w 0x1cfa2bac29503a2 0x11dc2c087ab1c56 0x1cec39b853d010e 0x11241d983af00c6) (w 0x106427084f70aea 0x12c439a84191236 0x138427b85750e3e 0x175c05986848963)) (q (w 0x30c38f89450e6a 0xa5425886cb00aa 0x1e9c1c38b548963 0x14f414a8c0d0f5e) (w 0xecc1d780630e76 0x1cdc25884c50d42 0x13863b3873a8963 0x12c6258873300c6))) (q (q (w 0x18c40a85cb0e3d 0x9a453144f7852a 0x12c42e284f71652 0x15d661a873889ef) (w 0x170e19c833b0ae1 0x1cd438f8d390d95 0x23841c980b30d26 0x2b3414a84d105ca)) (q (w 0xe4e2588a2506a6 0x14c36589710ced 0x18c39d839300aa 0x12c45668449052a) (w 0xa543c58732852b 0x18c39d8337066a 0x18c39d84f70aea 0x179c3b14295862e))))) (q (q (q (q (w 0x12240b94393852a 0xe4c39a87610963 0x18c39d833b066e 0xa542ce87370b36) (w 0xa56244862280c7 0x51428b8bcf078d 0x246c06b80f50d96 0x1ccc1d784150f72)) (q (w 0x138439986c509c2 0x10ca1c9c0630e16 0x1cfc34985950582 0xe1439b8431067a) (w 0xe4c60480290df6 0x6b445840298e7a 0xa41c9c6c5016a 0x1aba014c0630e16))) (q (q (w 0x16ec077844910d6 0x1214031870b01fa 0x20fc35740298052 0x15dc33680eb0892) (w 0x18c3858029016e 0xebe2988a488053 0xebc2938997174d 0x10ce1208220875f)) (q (w 0x1d8a014c0290bb5 0x112406744e18bae 0x56c33b83dd135a 0x1c2c05b812d026a) (w 0xc6a067c0e700c6 0x15437a84f78456 0x1fdc01b80cf0e66 0x4b40ad8677026a)))) (q (q (q (w 0x18c38580b701ce 0x2b340808734819f 0x1ce439d873709de 0x1bd417785410a96) (w 0xf741df451780aa 0x19dc06785170e66 0x4b401b813502b6 0xcd405b80e70fee)) (q (w 0x33e031870b066e 0x1c2c18a8d8d0e3d 0x1e2c39d431580c6 0xefe19b83350bfa) (w 0x1cca28bc5c30051 0x171401443bf877e 0x164c1df873e8a63 0xa412585310a2e))) (q (q (w 0x145c2cc873704ea 0x2dc014824b0a62 0x2dc30280630e16 0x33c357814f062a) (w 0x1cfa067c0630e16 0x14f439d85fd0296 0x9d6031870b0e6e 0x166413a80cf0c81)) (q (w 0x1bd218ac7370052 0x1ccc38f824d14de 0xc5415185d10f4e 0x1b2c0a28c090136) (w 0xa4031870b019e 0x14c44718516849b 0x1cdc2cc8275049a 0x1c2c014833b066a)))))) (q (q (q (q (q (w 0x1cd40ee824d80c6 0x12dc48d427589c2 0x302413a809b010a 0x1cd406786cb028a) (w 0x1b2c272871f09c2 0x33c1004275819e 0x2b3423588248403 0x286444486b6862b)) (q (w 0x1c2c48d8bc10bba 0x1ccc07c838700c6 0x80610582750402 0x80403180b50e15) (w 0x1cfc2c983968403 0x1ce41af873b0caa 0x80401484a3049a 0x80606786cb09ca))) (q (q (w 0xa419c833b06d9 0x2d6c09040298bde 0x26c158820b8666 0x3024014882f178e) (w 0x63c06786cb028a 0x80437a80630e16 0x2c7c33b4029849a 0x1e2c1ee80370e76)) (q (w 0xcdc19a8789078a 0x18c3858275831e 0xa412682010dea 0x63c6d889aa8053) (w 0x1c2c12682010dea 0x2d4014873300c6 0x9d2014c0630e16 0x93415187330bd2)))) (q (q (q (w 0x584031870b0052 0x1b2c01482a30e66 0x1c2c19b8335019e 0x3e46de402980c6) (w 0x33e1c1831880c7 0x38408f4161869e 0xa45da4201808a 0x9d60c58432849b)) (q (w 0x1eba19ac3df04bd 0xcde38187a700c6 0x174408c8d0b023d 0xcde19b80710546) (w 0x1832191c13d0645 0x134a19cc2270452 0x9ac19dc417016a 0xd7e204831884d7))) (q (q (w 0x15a21b6c0a90ad1 0x2bb43f3439788e6 0x242c583817a877f 0x110a1efc1d10346) (w 0xe1c26044338832 0x246206809088e7 0xa0225bcdb50db9 0x10ac2b444e18f4e)) (q (w 0x10bc6b7442b8936 0xd7c2b4449b8886 0x13960c98aa886bf 0xdc656683711585) (w 0x49a28bc0b503b9 0x49e05880e71352 0x3122298ce311a09 0x1ba423a4147828e))))) (q (q (q (q (w 0x5f453184890f0a 0x165c14d829d0496 0x298c043857688eb 0x12341d6457598f6) (w 0x106a2e1cddb096a 0x106e244841909ea 0x1c643c085c70e59 0x10cc20c82ce89eb)) (q (w 0x9462c42cf8836 0x134220dc0290206 0x82419945c78136 0xcf4195879e8bb7) (w 0x1a7c6b483530892 0x48438c809b013e 0x7f431888870bb6 0x2aca195ce391bba))) (q (q (w 0x117c34f460582b6 0x19060a587308c63 0x2bda32ac2cb18e1 0x3ee604831701f6) (w 0x3ec5114317981a 0x80462c81988cef 0xa425a8ddb07b2 0x22742b1468581f6)) (q (w 0x1372349c16f0482 0x13762c4861d0976 0x16c214dc0fb0535 0x9946a045b18892) (w 0x1ed2350c7af14c6 0x2d4167826505d2 0x9aa350ccd10d42 0x1e9c6cc82e901f2)))) (q (q (q (w 0x11ca135c2a30d42 0x171467086a181f2 0x1a7c19180708d5f 0x20405486d915ce) (w 0x1d2c122809b0166 0x10640ff84890d5e 0x3ec13587190b8a 0x9ae66f87a704d2)) (q (w 0x3032191c38d1269 0x4821c6c0fb1a4a 0x1b6470281450d0a 0x1c6422487650dd6) (w 0x306a342c0fb0766 0xcbc3ea82f902b6 0x112407d82b716d6 0x1c643ac80710d0a))) (q (q (w 0x1e5434146af81f6 0x1a7c69082b70d5e 0x1abe07d80710e32 0x17ec35e84a50b85) (w 0x11243ac86850d5e 0x170e07d83b300e2 0x1a16566845f0dfd 0x1abe18681cf0c39)) (q (w 0x68e0d1877f00b1 0x5fa365c38511f9 0x2b341c188250892 0x5fe36587590916) (w 0x1f92365c82f00e1 0x1c62374cdef03ba 0x3545128e050d96 0x1b6439686bd0cb2))))))))) (q (q (q (q (q (q (q (q (w 0x159419740d581f6 0x3d406a46f581f6 0x3bc06b80f9010e 0x4dc04f899881ab) (w 0x1b6209bc72d0db2 0x1cb412886bd1442 0x1c6407a80f901de 0x1de45318d6a8e17)) (q (w 0x21c06b888f0fa2 0x3bc07c85650e5a 0x1de46838be08e3f 0x159439680d70fa2) (w 0x3ec03880ef01f2 0x35431884428e67 0x35604480811abe 0xc5c32c82091035))) (q (q (w 0x1b6406b833701aa 0x3e42b286bd0e5a 0x1c6407780f51a2e 0x1c439980fb0e3e) (w 0x7f43da40d581f6 0xaa415888ea866f 0x1cb436c80870102 0x3bc07a86bd01f2)) (q (w 0x19662a583168c63 0x1c7e07d8d991819 0x1e341c383690a4d 0x9446cc80d70fca) (w 0x18c438c80f90e5a 0x1cb46cc8ccd098a 0xda6318871901f2 0x1b4c3dc83a5078d)))) (q (q (q (w 0x71c33682450986 0x71e04480870102 0x35c08f8369006e 0x36fc07d80f50db2) (w 0xb821b4c0f501de 0x1cb44fe86f50516 0x1f4453180fb0aca 0x354417870b0e32)) (q (w 0x3e4043808101ae 0x3bc68b83690db2 0xcec38c40d581ea 0x1bc41c5428b81aa) (w 0x5cc26089530912 0xa242cd8d25082a 0x16ea145c0d50516 0xcee06a8da71ac2))) (q (q (w 0x206c197819d05bd 0xa2c19d42df81f6 0xcee17487e88517 0x112422d88d50f01) (w 0xe2e6f4878086d3 0x38ac34f87810576 0xda42be85df0f1a 0x11dc2c084350632)) (q (w 0x15dc05480830d3e 0x35423e89530516 0x130638c80fb082a 0x99c23b85810555) (w 0x12143968cd1082a 0x105426080d508fa 0x9a44c881fe8557 0x35420a84830556))))) (q (q (q (q (w 0x4240e581ee8983 0xd3c30f87e9052e 0x11f423b84350632 0x130426189e512a6) (w 0xaac134841503fe 0x18cc39741ef81aa 0x35423b847d03de 0x128420a82ab04d2)) (q (w 0x9a423b843512a6 0x105406a847d0556 0x4d45a4880683df 0x134c3c642ab8d7a) (w 0x354606808b0106 0x3ec0f78d990516 0xa2c3748c0c886b 0x246c0f78d990106))) (q (q (w 0x3ec04580d5086a 0x130607d8560886b 0x13763b987e509b9 0x1a7c1b981070625) (w 0x1c6430e8b4b1202 0xdce695884f0db2 0x12041c5834d06b9 0x7bc1458bd10d7a)) (q (w 0x241c24280d512a6 0x7bc2c782b90b3e 0x1e0450084dc86bb 0x34ac1b982e706ba) (w 0x241c03e824b0516 0x156c24183770e32 0x246c251877904ba 0x3540f7895304c6)))) (q (q (q (w 0xdce04584350106 0x137c00c85bd01a5 0x2404523869f09d6 0x14c1e58b390f02) (w 0x72c48581f106ba 0x1b641b9816f107a 0x1f4125828b109e 0x1c6424189070106)) (q (w 0x128c21a855b04c6 0x7bc04580d51236 0xa2c48d855b0982 0x6606a808b03de) (w 0x254c48380830ad1 0x34e21a80d50116 0x3ec4b0854d0431 0xcee131833a8433))) (q (q (w 0x154c145891b0ac1 0xd7607d81ef01aa 0x7bc2a9828b0ac1 0x1f9432543739236) (w 0x7bc06a891b0ee6 0xf2c45d438b8e5a 0xe2c1ae8adb031e 0x246c25184830676)) (q (w 0x22ea1aec1ef01aa 0x214c3b9438b92b2 0x13062c787808797 0x3ec06a841706e5) (w 0x15404d838a86e7 0x105c48d828b109e 0x1cb4128837301aa 0x4821b9c0fb03de)))))) (q (q (q (q (q (w 0x311414f8009028a 0x1bac15a82b30c0e 0x3ec39686d90eca 0x6f41288be70052) (w 0x23bc396891b0ef2 0x154c145809b05c2 0xc041b981ef04a2 0x2639680d5082e)) (q (w 0x1a7c090c2b71459 0x7bc004808d011e 0x10d41b986d90e5a 0xc5a004c0d5082e) (w 0x285c09b408d8fca 0x1a143f28c0a826f 0x1cb448d84a30aa6 0xdcc00481370d3e))) (q (q (w 0x7bc06a84170516 0x1c6420b835c8013 0x14d45d440098012 0x6f607d832f026a) (w 0x6f415b836d0d3d 0x241c4a982f305f2 0x105c48d833b0e32 0x6600c800901aa)) (q (w 0xcec00c895f0795 0x246c3bc81ef0946 0x3ec20b80d50012 0xf5411280768013) (w 0x6f607d87f08033 0x86460685c503dd 0x243a5828b01aa 0x1de2069c0d301f6)))) (q (q (q (w 0xa2c38f42198976 0x1b2a170c1ef01a6 0xcee07d878d1966 0x10fc22d84c106d1) (w 0x1c6409b848106a2 0x134c1b680b50d3e 0xb843c6847d12a6 0x7bc14580d5082e)) (q (w 0x62209bc0d30012 0xb843c681370136 0x7bc15b8be70012 0x7be38c80d30e5a) (w 0x2c8c09488910555 0x3540f7869f014a 0x241708cb300e2 0xcea06ac0fb026e))) (q (q (w 0xb8406980b1086a 0x354004c1370012 0x36b402d8b3c81a7 0x34c6598c0d1b8e) (w 0x4aa06ac0fb00e2 0xe6a094c15d00a2 0x224c09a86bd1692 0x1d6442789b1025a)) (q (w 0x354095c0a501a6 0x166c22f876881ab 0x35d20f7c119036a 0x34c3b48d690f4e) (w 0x3ec38c81ef014a 0x37740ab87948517 0x4a4341828b08be 0x4ac03881ef01aa))))) (q (q (q (q (w 0x35607d80a50e32 0x34c3ea8e190d79 0x35a410785fe8253 0x2e44052812901fa) (w 0x5743ea814901aa 0x35452c8b91026a 0x53c0d740d581a6 0x22407386bd0faa)) (q (w 0x35605280d301aa 0xb3a094c18f1011 0xd4c45b412b8166 0x7be09580d31bde) (w 0x2a0407d85650fe1 0x1e3402a869f0e32 0x12ca145c1350fca 0x99c4a485ff0b6a))) (q (q (w 0x2cc42742ab8a66 0x14d4155828b01ce 0x7be06a81ef0f1a 0xa2e3ea8d3b1bb5) (w 0x7bc3c9812b110d 0xaae0ad8c4083df 0xf3c26883830fc9 0x546158815085c3)) (q (w 0x1c43c989ab1432 0x1a7c02880550d06 0xd7607d80b301aa 0x110c0b18b050861) (w 0x39c3c987e50bfe 0x4c409984d10112 0xd7605980d506ba 0x13c09a84490ae5)))) (q (q (q (w 0x22c3fb8a590886 0x32cc19d8071010e 0xcee07d80b306ba 0x4b435e80d71665) (w 0x1cb405981ef0fd6 0x17a42f78c9d0062 0x32cc038833b0e32 0xadc625435d81f6)) (q (w 0x1cb41ae813506d3 0x32cc64e80710062 0x17bc2f480d50d3e 0xc607d833b0e32) (w 0x39c0ad884f123d 0x2cc0a383330d7a 0x1c6415b81350062 0x3ec06a869f0676))) (q (q (w 0x257c2008a7e828f 0x17bc2f487931356 0x2a4c0bf83fe86bb 0x22c17b851d104a) (w 0x221c02889ab12be 0x3cc06181330f26 0x5fe018833b0166 0x9440a3853506b9)) (q (w 0x1c64018817f0e5a 0xc60f780b30676 0x34c3ac85d70aba 0xac437a414781f6) (w 0x14d45cc80e7026a 0x5fe0a382d91292 0xdc028891f0635 0x258c04381350fee))))))) (q (q (q (q (q (q (w 0x3ec03880310f6a 0x28640a8868283df 0x1c40f789ab032a 0x35434f814702fe) (w 0x200c5ff414781f6 0x1da4299826708ee 0x369c60641518832 0x51c20c89ab02a2)) (q (w 0x34c3ac85d70062 0xdc18d414781f6 0x1d6401889f082ff 0x2cc0a341ef81a6) (w 0x3ec6ea8758828f 0x166c0d881128637 0x4a4122411383de 0x36c455341298162))) (q (q (w 0x49c0948d61031e 0x44c38c80b10e96 0x51c0ad8b49026a 0x30340898719170e) (w 0xc406987590bae 0x29d42d2411381f6 0x2c435e87590516 0x4a6069811301aa)) (q (w 0x1c6469d837d0635 0x35406981130252 0x3cc08240d58062 0x34c1358031181a) (w 0x41607d80d50e5a 0xcbc17c85a30429 0x2f0c158817d01f6 0x41438c82631ace)))) (q (q (q (w 0x4cc0388135006e 0xc405980c310a2 0x3ec06a872d01e6 0x4166f8872c81ab) (w 0x166c39682510535 0x4a606989148227 0x112406a86d9028a 0x3ec4fe414781fa)) (q (w 0x80401c83ea8363 0x66431c8c590c86 0x7be01480fb090e 0xb843318cdf1819) (w 0x270c1f3874b0d06 0x1bac25a83d503de 0xe4404d87590eca 0xcf408f80fb006e))) (q (q (w 0x1a7c20c809b0886 0x1e0469281b1013e 0x1c6406a86d901a6 0x5146ed80fb028e) (w 0x110a145c0d50db2 0x11243cd82e18152 0x11e2145c4190516 0x117c170431b81f6)) (q (w 0x1064145831b0d3e 0x35436c81470e32 0x84e07d8212828f 0xcca10ac0fb0429) (w 0x3ec198428b81f6 0x47e07d811e8637 0xcba14ec0fb0539 0x3ec14c432f81f6))))) (q (q (q (q (w 0xa7e07d829e8533 0x2232198c0fb0f65 0x3ec3e7433381f6 0xd7607d865c8677) (w 0xa1b6c0fb0ccd 0xa430440038052 0xe2e014860a86e7 0x18fa1c8c029106d)) (q (w 0xa430c439b8052 0xfae01486008797 0x9ca1ffc0fb1345 0x3ec5bc42738052) (w 0x1c607d8070886b 0x2bf222dc0291601 0x3ec426447981f6 0x12ee014863c8967))) (q (q (w 0x3112260c02918b1 0xa41cc44dd8052 0x149e0148a308733 0x15522a9c0fb1221) (w 0xa4006455581f6 0xafe07d82be801b 0x11322adc0fb0c4d 0xa422a444d8052)) (q (w 0xd1607d834488ab 0x32321a5c0290695 0x3ec1e9455d81f6 0x158607d8c9087a7) (w 0x2bfa2b4c0290bd9 0xa471b457381f6 0x163e07d8da28afb 0x21a22d1c0290b9d)))) (q (q (q (w 0x3ec4df45a581f6 0x9e607d82788b6b 0x29821b3c0fb06cd 0x3ec08145bd81f6) (w 0x173e01487d28207 0x109a0ccc0290331 0x3ec07f442781f6 0xa0607d828081ff)) (q (w 0xc0a2f6c0fb0f0d 0x3ec0c1430381f6 0x5e607d81788307 0x82a014c0290171) (w 0x3ec10040b981f6 0x30607d80c08403 0x1382105c0fb096d 0x3ec23a44b781f6))) (q (q (w 0x138607d84f488eb 0x38e220dc0fb0835 0x3ec2ed44f581f6 0x3ee07d832a8bb7) (w 0x3102195c0d70361 0x129436c868301d2 0x278c09a814502ae 0x122c45585e28c03)) (q (w 0x9ac4f084770b02 0xa72135c0ed08ca 0x369c38c80710a26 0x182e076876a8c13) (w 0x1b6230cc0d50db1 0x129469081450bf6 0x4a621984490252 0x130a2fdc4191355)))))) (q (q (q (q (q (w 0x4a404087910fc6 0x7fc1a489788c3b 0xa7c22f824b087e 0x144c15b8ddd0d3e) (w 0x187403887930c12 0x21404d87731b4e 0xecc12d87190252 0x17fc2d985f483ff)) (q (w 0x7fe09481ff159a 0x144e3c688151bdd 0x144c0698ce10719 0x187c643438d83fe) (w 0x106404089e104d6 0xe3406987590252 0xe342248600871b 0x170a1c6c0d30eb2))) (q (q (w 0xe340ff874b01a6 0x9ac65e8146871b 0x1d641c684190db2 0x1be20a3c0d501a6) (w 0x1a7c36c8e05027a 0xba405780b700e2 0x4a404d81ff028e 0x4f62eb834a8253)) (q (w 0x2f7a0a3c28902d9 0xa240b8416d8232 0x6b605a81ac82e3 0x17b20ffc0f31b89) (w 0x164c18b426b8a86 0x4ee09d813c8697 0x47c18d82db165d 0xb6e5ed8316827b)))) (q (q (q (w 0x9221c6c50910f1 0x1bdc18b42498a0e 0x173467b808c8a0f 0x144e52987188a13) (w 0xc5a211c4230d55 0x31543be45c38f5e 0x180638b872b0baf 0x170a304cd05062d)) (q (w 0x157436b461d97b6 0x189e67b81728c3f 0x11f2318c0bd062d 0x153418b447d882a) (w 0x18e629683188c67 0x17b231ec81f062d 0x7cc1c6463f8f4e 0x20940e985fd02de))) (q (q (w 0xe0c19f83ed189e 0x84c26d83c282df 0x7ce06b811e83a7 0x2ada1c6c2b1065d) (w 0xdc08f426584ca 0x136e112828a87db 0xc5a321c83b062d 0x218418b465d8a92)) (q (w 0x1b2e62e83168ccf 0xc5a369cc0f062d 0x27c08946e98f4e 0x171c08946f5856e) (w 0x1c2e6f783168227 0x1c7e651888f0e59 0x117c01c87f50d05 0x47c0d8809b0982))))) (q (q (q (q (w 0xad46ee86070dd6 0xa2437587650562 0xbec37a869f1946 0x1cb438f856505fa) (w 0x1407080288073 0x6c427c8ddb096a 0x114c04f813f0176 0x1d3c15d8694800b)) (q (w 0x13c02a86788053 0x257409a84248177 0x4fe0aa81bb19b6 0x1c42a6889b0d61) (w 0x6ec09a80a516c2 0xad609f8155029e 0x35215dcb6100e1 0x14d403885658a82))) (q (q (w 0x31da341c2b5026a 0x4fc34183f506a6 0x29430242b5856a 0x18160a286c8814b) (w 0xc5a341c3db04f1 0x2cc0c446f58546 0x1cbe70a80708313 0x1cce3a0853f0eb1)) (q (w 0xfc44a347358916 0x1cde674828a87e3 0x1cc469888d50d21 0xeec26086f88e73) (w 0x112c5358df30722 0x18fc3a34391889e 0x1be4024838a8777 0x1b7c38885a3049a)))) (q (q (q (w 0xe546f945a38402 0xed21cac3d70782 0x1c21dac11f0092 0x1cfe581873b984a) (w 0xed23a9c22d0019 0x7be0d8811f03de 0x2c1ac83eb0331 0x80423487890782)) (q (w 0xf641ed81ee8017 0x65c11c419987ae 0x239432382fb05fa 0x40c03841ef893a) (w 0xf664478270876b 0x38021f5c13511cd 0x119c23b4469882e 0x166c181426184c2))) (q (q (w 0x23d23adc2d908cf 0x16042f047618b36 0x1d9e47a80708ec7 0xc5a3b4c1b5062d) (w 0x15045c6477b98f6 0x13441728acc8eff 0x1e161a8831885cb 0xc5a1abc41906ad)) (q (w 0xb3c2ba4787828e 0x1e2667b85c28aeb 0x19f23c5c8bb00e1 0x1e3e11082230356) (w 0x12043d4c0150e4d 0x9dc0fa47ab8932 0x105c70387ab0222 0x36fc6918135011e)))))))) (q (q (q (q (q (q (q (w 0xfac6df80ef12ba 0x1c42a68ccc83eb 0xf0c00c821284ef 0xd240bd802f0a9a) (w 0xc740be818d0196 0x261c2c688ff12c6 0x129c09a827704e2 0xdc05689b100e2)) (q (w 0xcf422c845f19de 0x2240288a7d08ba 0x100a00cc55919b6 0x111c1a483c506f6) (w 0x153400c82450fa2 0x1c401b805119de 0x15640568cdb1362 0x4c40fa8d930112))) (q (q (w 0x4b42ac80ad026a 0x662ac80ad026a 0x62017c699079d 0x2f7200cc1350fd6) (w 0xc62056c3a50752 0x36fc09a80ad10f6 0x641b180891a46 0xef46e640cb8872)) (q (w 0x7d45868db884ef 0xc7600c83491b82 0x28dc2748ce3055d 0xea41d3831d1b9a) (w 0x32c2218347067a 0x36fc6918135015e 0xd8c1aa801903ea 0x373408d82ce8197)))) (q (q (q (w 0x117c21d84ad077a 0xd246e08d2307aa 0x27ca18ec36306aa 0x165c22182cf0802) (w 0x9c43028d230152 0x2a469143478032 0x22405643a98032 0x110c2fe83fb015b)) (q (w 0x4d41a384ad0752 0xd8c1aa8dbf1a46 0x32c1388301063a 0x6430281f51b72) (w 0x7d46dc83d504ee 0x32e1a480191b82 0x36fc09a80ad088d 0x32c0548d23067a))) (q (q (w 0x1112056c0191a46 0x348c06580ad0152 0x33b418b40ad8032 0x9de29e86768197) (w 0x166409c80af0fe5 0x9dc5d441398b3a 0x2b346e181391b72 0x12f423b41399a46)) (q (w 0xcf409c42778816 0x25741f783f50d32 0x2b400c81f51a46 0x4e65258070815b) (w 0x1c218ecb050c71 0x154c256434780a6 0x37321b1c0191b86 0x152c2a18071063a))))) (q (q (q (q (w 0x646e1895d06c6 0x6145f68432863b 0x356406882710562 0x1c409a80a9011e) (w 0xc7419f87a886c7 0x644ae81351b7e 0x178218ec0191a46 0xef62c183a98602)) (q (w 0x19721e1c0a90489 0x37046e184ad0b2a 0x335218ec019063a 0x14b422183190112) (w 0xd8a1e2c0a9011e 0xd541e2839f0f42 0x14b42228b670632 0x370c22f80a9011e))) (q (q (w 0x348c6df895d0c0a 0xc7600c8135063a 0x166c1b685251b99 0x1d402f882f04e2) (w 0x9ec0bd830f03d6 0x4c044808b021a 0x4d45b2844301a2 0x23c054831d015a)) (q (w 0x646e081f51b72 0x11243ee856280eb 0x160c2ff82430b26 0x153419d430f895a) (w 0x117c256830f00e2 0xc546e080c700ea 0xc6401683ab073e 0x14b4056801903ea)))) (q (q (q (w 0x11745b34075863a 0x143c210863a861f 0xec4294846f08e2 0x37341c7854506f6) (w 0x36e406b84d90fa2 0x14a41de433b9b82 0x5ae2a6816a86ab 0x5ac038882f07b1)) (q (w 0xcec1aa83b106ee 0x12b42238dc10692 0x289417c86051b72 0x117c06b8089010e) (w 0xb41e2810f022e 0x4d4187831900ea 0x2a4056801903ea 0x2574047831d0a5a))) (q (q (w 0x1d600c8dbf0032 0x348a056c24300e1 0x207a00cc01900ea 0x181203ac01907d6) (w 0x6600c80750b96 0x1d604a830b0219 0x4d4015830d1271 0x25746df8d230032)) (q (w 0x36dc0d5832c822f 0x1d4087817b0026 0x4d407680a9011e 0x25746df8d230032) (w 0x9740484075822e 0x2d9c009831902f6 0x1c9c07680a9011e 0x45c03a802d067a)))))) (q (q (q (q (q (w 0x4d46918dbf12ba 0x4d400c88510032 0x660ad87ea8027 0x1d4a03ac4490cc1) (w 0x135422340918a82 0x109435d4117888a 0x4d46e68dd9029e 0x5ae29a807082b7)) (q (w 0x17d20d5c1730ef5 0x166c0b441f592ca 0x94013851482d3 0xc3e11e8070804f) (w 0x1c20e5c1cb00e1 0x424038431d9216 0xcb617c84348213 0x1c219dc34500e1))) (q (q (w 0xc3412f435587be 0xd14364425f866a 0xd1640a8070866b 0xd8e15b85db0df1) (w 0x156a1b6c17d0539 0x2674355439f8602 0xec65aa80708757 0xc6a194c32907ed)) (q (w 0x122c18080cd819a 0xf164f58714877b 0xf6659585550db1 0x155a1efcd95062d) (w 0x150c3be43eb96e2 0x150c38b43f78eee 0x8f611e882887f7 0x100e0b381650429)))) (q (q (q (w 0x1d5a19acc550669 0x14f438a406980d2 0x1e3c4a344218e32 0x10ee2a487148873) (w 0x15c22ec267105d 0x11c618088a280af 0x70416fc22705bd 0x87c03844d59336)) (q (w 0x143e2e48740843f 0x123e10a848f0425 0x10e2034c06900e1 0x1c3a21cc18f07e2) (w 0x1b7c38486ab0276 0xee4237413b8e22 0x7bc360446f9be6 0x123412886a70d6a))) (q (q (w 0x7be3d3846f0bf2 0x7bc3918b330d65 0xffc01b84390276 0x6c4038809b023e) (w 0x4646df85510206 0x382419741ef82da 0x149661283ff8562 0x12342038ae10d75)) (q (w 0x11bc32285f9090e 0x49408f82010006 0x36fc3f081b10142 0xe09d816d0232) (w 0x6c4092c09b059d 0x1272237c16d0403 0x1c8c3ae86b305fe 0x36fc09d846f0006))))) (q (q (q (q (w 0xed2001c1ef0232 0x36fc0b680030a4a 0x2c7c0f640038232 0x63c18f813b806e) (w 0x12b43988a110766 0x4642c986370eba 0x11be01b843883df 0x6c4246c11f0136)) (q (w 0x1e9c0f783168a4b 0xb3c04185b883df 0x99c29b45538912 0x5c4669818f0b2b) (w 0x47c01b8b1e8b73 0x346c0c7835d0cea 0x154e2a98c2486bb 0x2f8a2edcdd30e39))) (q (q (w 0xfc58f86811972 0x63c2a9811f006e 0x7bc2dc835d0bb6 0x384c19e403f82e2) (w 0xdec33489bb0cea 0xbe405782cf0e56 0x122c2d08df7018e 0x35c0718cd30e62)) (q (w 0x12c08f85e70766 0xc0b8803f00e2 0xe009863d03de 0x1cfa01fc2df165d) (w 0x11e4158870f0976 0x27fc24e85a71386 0x1d7440f899b0602 0x1b943a88db90e46)))) (q (q (q (w 0x1cc2001c1190006 0x4ec21640c78696 0x1c7209dc18f1426 0x26c50941ef86ea) (w 0x10b657d8c4a86bb 0x304a2dcc0590871 0x309415885371252 0x176e0c787310b06)) (q (w 0x26c2f0cdb115d9 0x178605785e08beb 0x153403885870bb5 0x176c071848d0bde) (w 0x12362f7854d00e2 0xedc2d780e10721 0x1c2444085830916 0x17a439286e10e62))) (q (q (w 0x122c1db43918bde 0xe441dbc0e30bd2 0xe460098003091a 0xd76180835d0b0d) (w 0x1236038855303ee 0x1434880a9059d 0x1cc439587091102 0x12342a287250dc2)) (q (w 0xecc001854d0722 0x123607182008723 0xe4600183b70721 0x309410e855300ad) (w 0xe4202bc243031e 0x169434b43918026 0x354c2f543b78eba 0xb046254553831e))))))) (q (q (q (q (w 0x104c2a9842c8b4b 0x37843ae8723031e 0x36e2216c75d0e46 0xe446f3842d0232) (w 0xecc001854d00e2 0xc7c01b85c68007 0x40456643918b0e 0x1d3c62a870c885b)) (q (w 0x178469645538e42 0xdc56781828bb7 0xcf404f86a28307 0xd7403845e18362) (w 0x1c842a985f985c6 0x13fc28d46398006 0x99c2b78319069e 0x117227fc48913de))) (q (q (w 0xac40c780b90136 0xd4c23d451b984a 0x15be216863888f7 0x18e6180838d1849) (w 0x1743cf463b8e46 0xedc172833d08b2 0x1c8c1808acd06a6 0x164c31d80690232)) (q (w 0x146c02ec2a30eba 0x135403840698e82 0x17427f875700d2 0x1d4414482a30602) (w 0x15bc39180030e82 0x2b342d88ac28007 0xae4625872280bb 0x15bc3ae80030e1e)))) (q (w 0x13341d040038026 0x1a61fa80530486 0x90e071835d0769 0x1c21aeccb30349) (w 0x3a18a4a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,9150670555078358155295),(2,299611716010112045488078577689),(4,131956093673584),(5,149740858681649660500602734775714600706075),(6,272377033559373145159623761934),(9,33),(11,1277980),(12,10671595665),(13,9150643509288452178040),(14,1360489752121910333479434318603987711279972369),(16,977381185301667894),(17,119309226369078),(19,4501501008774590324747),(20,9150512885651294593079),(23,954876934013198478),(24,131952066560111),(28,4868318102952823195198904185651231),(29,1117019166056308890),(31,166076738787670567766920763606845916184590),(32,69823841746828046554751146),(38,1080966172600033338),(43,614091105789413929959304601714),(46,8523413689377173192760),(49,1058466321506164911),(50,7748465774756885626994),(52,596757828733772546174040121489),(54,63173310847859545213141137),(55,1080977170468036632),(56,1425454),(57,62871780364736984255660168),(58,10067058759),(61,1080993118353334442),(70,1080992568865407094),(72,34155843964615892427595790),(75,66196547657538609962229900),(76,102815008768114),(82,716158662683533454),(86,132503030603822),(92,6457108054124959883286),(93,788217355561451536),(94,16711630971),(95,1085494517682487497),(96,67077927714871),(97,12550791327),(98,4462667441652123926058495919726737),(99,9150422797168556228666),(101,9150620975343839592478),(102,4501514521772093308960),(103,1058462474557808840),(105,16107921520),(106,16107430000),(110,9150566931048664883227),(125,41210936160199455351396705961651732511),(126,14497013874),(127,65286052903217594582163473),(128,14563368992),(129,355810211233259546),(130,8855274886487618084889),(132,1121523314097201198),(137,4868350295743324740861199970140215),(138,8117414168678488031372),(139,113812742258830),(141,4464630029826665177143),(142,7748434238013682426006),(143,17594266632206),(144,517946396431867929),(146,129208119345175),(147,927842140230508701),(148,131953945624688),(149,129208119713906),(155,131956093468784),(156,1085481321059459118),(157,337600155664690681400873430625106176245791),(158,33247636971401622816284686),(159,1179681),(160,9150517408498885935224),(161,86871620321313),(163,126456320417847),(164,1080977169931010080),(165,15436537977),(166,1116995523670302840),(168,12282224754),(169,1080963973576777782),(173,15704342561),(176,8671010162719537586375),(180,1022437522607628343),(181,113810192195630),(182,981886983817388059),(183,8892389103253648261294),(184,1117025211222253623),(185,15168397426),(186,128657491681403),(187,7584055313),(188,72544035516888265494315055),(189,12081004712),(191,55313890914666620683411488),(192,8855274875494112641056),(193,596757828733844603215032868879),(195,10847144912192706764806),(196,15503941791),(200,8523350638987691802726),(201,14631010397),(202,1040445324047597713),(204,19109680905698101652654307808546906138),(205,55312414747264123628871694),(208,1080992563630825496),(209,581897712522198554209873543283),(210,36876702119279263941517344),(212,355801964828868625),(213,1053966565538414702),(214,15503646834),(215,115458787999776),(216,17594266632214),(217,9150666051479267647654),(218,136347428249630),(221,10200817688),(222,32989040082969),(223,302092128416821739677337133103),(226,1085494518957351078),(227,1035948321221492850),(228,10994736881380184383498),(229,102815948431406),(233,294662978610349518316584165390),(234,1121523862846251123),(235,614080523629902323574029008952),(236,1117005965138223182),(238,127008291545238),(239,1035941174194331672),(241,102266796204086),(242,549502930240544813),(243,513460389326315551),(244,75264192533139554221342835),(246,9150512881256066441231),(247,9150404781670534701082),(249,85214298890254),(250,5571461710694033588280),(251,1053955574985515066),(252,16108069005),(253,8892389092256384262289),(255,12550627361),(256,8671010108831722364954),(261,9150296696378989854750),(263,9187559539074044993651),(264,37178638273127314790547487),(265,495422350444249102),(266,495421800352890894),(267,1116978479696125980),(268,8855491060922825105507),(271,96768432914478),(279,128657558978714),(284,2271877479334687806636249575604240),(285,842269348189184030),(286,8892366574258851537069),(289,69822218000946813294870559),(290,126457662849138),(291,8892371075658583056529),(292,8855261411430918094992),(294,15089589791725851959306),(297,1378164161762459699),(298,1378164162030895155),(301,102816619053134),(303,68613440133636077340803186),(304,136903292002418),(306,846779546632380530),(307,12282388594),(308,12550824050),(309,67077927690343),(311,4464648056321144643616),(312,12214255649),(313,2474751111713303089134939434221640),(314,1085494515534733454),(315,136903493304434),(316,542281209871170356056636514318),(318,136354072584312),(319,120408737988662),(320,1116992771334234222),(322,1117012564556595289),(323,1080990369036755034),(325,3758489632),(330,1058472920723415154),(331,102815746965618),(332,531455546046693414),(333,531455546046693398),(334,531455546046595094),(335,531454995955236886),(336,783713204232380446),(337,13893034107),(338,9150639005135377711217),(339,136355885293757),(341,788217356501598353),(342,8597025012095827361942),(346,127004264226849),(349,87421443252270),(351,149741191130541283453327168935843458269218),(353,100615985537177),(359,129208119640178),(360,1085494518622142578),(361,136351858475160),(362,9150666051479267631279),(365,1053968764830138415),(366,128653062004760),(367,20273039378020927273540684092161736736),(368,14497235097),(369,409860004838113311),(370,127007485796494),(372,1080966727188471920),(375,11677851755),(385,102262501171310),(391,132503030833198),(392,1040455770481967273),(394,127008425763018),(395,8188248174),(396,14228750536),(397,4026925088),(398,842268248410013742),(399,409860003831472142),(400,8671010159969080557682),(401,8634116677870653325454),(402,355810211233259542),(403,128658297176175),(404,2474738729894763263530924283142190),(405,85214298890262),(406,12684566553),(407,4026990624),(408,7919788142),(409,3758358557),(410,581884714798452962866128748574),(411,1035928531555762223),(412,15089887040847741313058),(413,1058448720527736864),(414,14564294809),(416,1080966170586767418),(418,8855495628299160141870),(419,113809185431598),(421,67078330409070),(426,1058448727105191982),(427,16375832690),(429,128656685883470),(430,594273483038243237021895483424),(431,995415927863967894),(433,33549720847840844401811478),(434,3948013102775342063647),(435,1080992565912584250),(436,32439284269081),(437,1058466323519627465),(438,752166012715458582),(439,65289705903524282327285908),(440,127008761307337),(441,222653386407942),(442,63225878470682),(444,8670956116774760267930),(446,716137765653635104),(447,1058442131310518414),(452,10201727009),(453,224852409663494),(454,12415631392),(456,8523328057208417288223),(457,128657558790258),(458,495439394887696398),(459,995415927863992470),(460,2474741207588452109309130480164936),(461,1837523629186318408),(462,113813212414094),(463,1040432126820311072),(464,8523219946076536823834),(465,977397681265098894),(468,67077994807355),(469,55011880658551818038984735),(470,1080983771161509969),(471,72846451511323793389117610),(472,1058470170803527726),(477,8486484171882576592974),(478,4501514521772026191904),(479,945838392703836192),(480,495439944778072078),(481,126457662873714),(482,1035941176207597622),(483,1058466322915647630),(485,1769969634775760968),(489,455617247314543112848134103066),(492,5030631847936425760767821197082654),(495,8855473085557649621050),(501,8043492047004855697438),(502,78617229123610),(504,1040432131384664214),(507,1117021365884354671),(508,132505379938449),(509,1053942375812751414),(510,117112015798416),(511,102266997800992),(513,60476293931022),(514,9150539939143084081302),(515,185825116192851),(517,14295916658),(519,132506587676791),(521,1085496714558021798),(522,14698569842),(524,1728626),(525,7890052946971171092316472484290583),(527,52895744032929103753773082),(528,1080990366620835894),(529,819740899457548319),(530,87971601817753),(531,6420115518127054569486),(533,121510666272918),(534,127007485288480),(536,16711885004),(537,14496743538),(538,8120664089),(539,119861063303371),(540,1040432130981806222),(541,1035927977303072822),(544,1116979579207753758),(550,1837523629521862681),(552,35968457966823234995486751),(554,36271464338120168576712728),(557,14942272545964605792262),(558,1040432130981806194),(560,102265051373596),(563,102262299803703),(564,129207314800797),(565,14832836817),(566,100617059360889),(567,1040432130981806095),(568,9150404802557497311262),(569,1058466322848104562),(570,69820004526785198222139414),(571,134154512908402),(572,8120606752),(573,69823140860574652617195551),(574,120960977158258),(576,121510733349021),(580,129208120270962),(582,71032914811581907085819935),(583,72544183090834253537394702),(589,1117014217716859030),(590,66524480462880),(591,1080992019109970070),(593,15705333875),(594,131951865233441),(595,102265050841121),(596,698125016478736426),(597,16711803081),(598,136350046027809),(599,124808731189362),(600,129208120205426),(601,7919771755),(602,5906235424),(603,1117012566570066030),(605,222657816272968),(606,136905641074802),(607,34760712756848120325087279),(608,14351814606019314769930),(609,15705358563),(610,15436898419),(611,8892389109850852008050),(612,1053962171786944566),(613,13282160193960348811304),(614,72845455256526777952116878),(615,136904366006386),(616,127007485771918),(617,1040451924539949206),(619,132505379938511),(621,11878727712),(622,14351832620417824284678),(623,121510599155912),(624,9150666026737302634528),(626,981870488257683488),(631,1085496718316495055),(634,1080990362594361391),(635,55313890766013197289922574),(636,30238650343438),(637,15168102514),(638,1080992568060010586),(641,102265185591326),(643,1117019159613300846),(644,8855491124149710405747),(645,1053962723153830042),(647,119860592861262),(648,486447590205251631),(649,8855274924976497934368),(651,127008291545271),(657,8670987641972487217325),(658,8523220016995036815386),(659,4206118886174890213382),(662,1745049),(663,6899906535768945041562),(664,1917051),(665,101167351980146),(666,113811198836895),(667,12282380454),(668,35968457975834282608156703),(679,122105640351707897185026094),(681,9150512904349971759136),(682,4501537040869473320992),(683,62128581468192),(684,1245217),(685,1040432126820319264),(686,7919722543),(688,67078330368055),(690,131952066551855),(692,1837523629454778400),(694,8523238036351483216022),(697,7869847303250813371053856885358626),(698,127003660345458),(699,120406859235442),(700,74960263689511699854344224),(701,986399382491603098),(702,33249149599904920546566161),(703,120960977182834),(707,409860003831472150),(708,103366643630194),(709,134153036587122),(710,100616455323807),(711,102264782389296),(712,1117016964482875506),(714,12282282098),(720,545000982028189728),(721,55009482455701102111481881),(722,66524413165593),(723,4501550540121604096031),(724,1085484072322023622),(730,91268995489841),(731,8892393620597304860721),(732,69823066965558152855208080),(733,120408805425266),(734,67078129066063),(737,128650780237934),(739,127007485706263),(742,128655343706227),(743,3689767689093768347682),(745,3948013091778883608607),(747,9150638961150818443296),(749,9150512902699630665806),(750,102816619479190),(751,8523382169133691535474),(752,614083851238074754250192445466),(757,12349530278),(758,67077927714919),(760,508939747201507360),(761,1121520563573293170),(762,100616454742039),(763,66528171483165),(764,8523219970817360396319),(765,127007485771890),(768,9150639005139538362400),(769,1121523315976560825),(770,102265185058849),(771,14315123789751604543522),(772,128655343665262),(773,842273747042017394),(774,15089887040847405711394),(775,1058466322848104590),(776,3318039),(777,3318043),(778,846779546565165170),(779,1098993770350174322),(780,16107044894),(781,118478862892864009660907566),(782,1053968764561678383),(783,1053929182142521374),(784,3350823),(785,124259512279154),(787,1035952173807485047),(788,15704973435),(789,15503843417),(791,3350835),(792,136901680873582),(793,67078128787503),(794,7248511035),(795,136351656632435),(796,1040432130981060640),(799,119854485848167),(800,1117019163908825146),(801,8855364983773429940254),(803,66524144877606),(805,63229301415995),(806,50031738740750),(807,414381198463688735),(808,14765744285),(809,1117021364273741935),(810,136901480013993),(812,67078128984111),(813,1080949676234367008),(814,67078128984143),(815,8080516178031825715357),(817,1058459725644046478),(818,129207314800733),(819,8486430102299238907934),(820,481935193209561105),(821,8338770595064497520754),(822,120411019985010),(824,936862535235526815),(827,7919747163),(830,98967926169768),(833,542281209981985928487714938894),(834,1080990919330226329),(838,129207382008015),(841,72846414752957380297089193),(844,116562259992721),(848,1058466322848374898),(852,72844680538322124993282214),(855,129205167038621),(859,842274846687944858),(863,132503232192687),(866,128656753483890),(869,8486430117692401696826),(873,1053955570690605103),(877,1017916332539568242),(884,119854687215726),(886,9187537021625127215218),(888,136904701501644),(889,1080950779638833182),(890,113811735363694),(891,136354877857907),(892,17594266599438),(893,120960977666162),(894,1035941171979771982),(895,1117024664487215311),(896,1117005965272440910),(897,12483256435),(898,12349530226),(899,837756400364838942),(901,1080992567254794358),(905,127007485976735),(909,15167873138),(911,594277112176858300195380060191),(919,72846340961464289342849070),(921,1080983771161682010),(922,1080983771161682013),(923,9150512902143968935968),(924,74960263689514451116441655),(925,127005942538286),(926,120960977551474),(930,78618772627481),(934,846779546565058674),(941,63229301055543),(944,549502384041549871),(945,134698362568764),(947,95665699864689),(948,1116959785179602974),(949,842273747041992818),(951,36876296263860005342937135),(952,1053968768856678506),(954,1121511768352768114),(957,128657491148910),(959,531487985532100655),(961,1058472920119394418),(962,127007821758663),(963,1035930177064779831),(964,1053968768856645742),(965,1053944578527313966),(966,131956832059503),(967,833264898855452814),(968,15168135282),(969,131956831797359),(970,30789479956497),(971,1117019161626460249),(972,6107512858),(973,1117024659184681049),(974,12617998487),(975,1058460275534569670),(977,842273745968218226),(978,545000433883349047),(979,14630740083),(983,15704481907),(984,5906235423),(987,62125561348125),(988,1058466873409683663),(989,8188231709),(990,1058472916629209118),(992,127007486042226),(994,8670987648019868377263),(996,995408780903792754),(998,1058448728514674830),(1004,127007485845618),(1005,134154512687218),(1007,8375664083211111284851),(1008,128657491705979),(1009,1058448728514576498),(1010,131957100691567),(1011,62128313196576),(1012,1053945129088696474),(1014,136354878374007),(1015,1040440377856114857),(1017,117108257243250),(1019,100615985512590),(1020,128657021952174),(1021,3959881776),(1022,136355885252793),(1023,62125561430054),(1024,1053962173465305238),(1025,16711606386),(1027,5368971293),(1029,8597218666330316988586),(1030,3959881759),(1032,1044962122311065775),(1033,87971601793177),(1037,32989308649504),(1038,1058445978594369566),(1039,14631256187),(1040,86322065391674),(1041,1053962723153625202),(1042,127007553347786),(1043,8670811983992618975386),(1045,126454307012641),(1046,1117005969500332110),(1047,1040432131183337622),(1048,614054529363309102598229131288),(1050,66528171753532),(1052,1116992773750186014),(1053,1080977170870689822),(1054,103366643802285),(1055,720925),(1057,1053944577856069660),(1059,14698610838),(1063,932341340804694166),(1064,12550668447),(1068,114363102470286),(1069,1080992564033478686),(1070,1044962120432017583),(1071,1040432130981970062),(1073,1053955573106466846),(1074,64878568890427),(1075,78617229123606),(1078,103915862761628),(1083,25840603807761),(1088,1116994974383554617),(1090,8855414550312466382990),(1091,131957100232815),(1093,545000433816109112),(1095,517946946456313882),(1096,986375740105891990),(1098,8486484158688973414439),(1099,14698340441),(1103,927843783054589984),(1104,102816753819802),(1107,9150562458240732831905),(1108,1116979576859156510),(1110,127008761307302),(1111,522480784800964637),(1112,126458535723191),(1113,66528171671602),(1123,1085496717980950733),(1124,136349642858551),(1125,9150639005139001606187),(1138,66524144861216),(1139,14698152095),(1140,9150666051479267909830),(1146,67078129066031),(1148,109408990912586),(1149,8375664084311025746090),(1150,14698496187),(1152,531454995955179545),(1155,120960977617083),(1158,96218677321870),(1159,4353683833214512390166),(1161,508936997617008665),(1165,1058466323049865370),(1168,131951059410991),(1170,132505044336841),(1171,14765744330),(1173,126457931743382),(1174,118761148981398),(1175,13288824982),(1182,936862535503962271),(1187,1040432681274695830),(1191,4169459582458443063310),(1192,136351858401432),(1193,120410617782426),(1195,1040434330542137494),(1197,129207314800791),(1198,10604380193),(1199,1040455772629549230),(1202,1103448437078818872),(1206,134705006460988),(1207,1080977172481056822),(1210,14564335648),(1213,1058466322915647686),(1214,6715263390866586460175),(1215,508936997617000473),(1220,549489186278096927),(1221,9150404794860983148576),(1222,62128514138129),(1227,1085468127255675049),(1229,3959816224),(1230,481935193209561117),(1234,8043483010116975058966),(1235,1080993118353580239),(1236,100615985537169),(1237,127007687565462),(1239,481935193209790493),(1242,1116979579207491614),(1245,7969669046863015927882),(1248,1085494518957400233),(1249,66525755678752),(1250,9150566958538603757600),(1256,67077994807387),(1257,1040451924406165709),(1258,508967234186854414),(1260,247715573772001294),(1262,136905641050262),(1263,109962371203209),(1264,14497235123),(1265,6107627552),(1267,50031738896413),(1270,35969712453510486592585759),(1271,1085496717980852429),(1272,64878568759355),(1274,7600896314770914394139),(1275,1035947773277429850),(1279,4026990623),(1280,1121523315976298665),(1285,3959832618),(1292,14161477815),(1298,15503843483),(1299,14563377184),(1300,136355885252797),(1306,124808193777771),(1311,360331405596942367),(1313,1842027227269890082),(1314,1053962173465280654),(1315,1121523315976560841),(1319,12349530293),(1323,66528171745309),(1324,100616052662426),(1325,1116993324847669278),(1327,8855495625552529318092),(1329,15704932475),(1340,62126433886240),(1344,8671005645374336917646),(1345,136904701657289),(1347,14497136791),(1349,132506655146185),(1351,14765744315),(1354,15503917257),(1356,128655075270710),(1363,945838390489243680),(1364,62128581632032),(1365,8855495625550381531290),(1370,130307833036989),(1373,7600878300365559554063),(1377,127558852821199),(1378,14497259679),(1380,1049458018310078580),(1382,15503917263),(1386,67077994414109),(1387,1121496924475957398),(1388,932333094467453073),(1389,1040455772025577647),(1390,10671595673),(1392,36876185511350615042121759),(1393,1053955574717079606),(1394,1117006520397512823),(1395,1058448728716075162),(1396,66526560649241),(1398,14094090329),(1401,136351656902713),(1403,12215115830),(1409,14905419600110645796898),(1410,1058459725644292241),(1411,102816485294234),(1413,120410617757847),(1416,6107562016),(1418,1058449279075868826),(1419,32438747398161),(1421,1035927981598785678),(1422,124807925784691),(1423,1085463728604979342),(1426,517963988886544413),(1429,1116992773749678110),(1430,644075225222864970),(1434,66528171491357),(1435,62129588363324),(1438,102815008759950),(1439,7748465777505060724878),(1444,131955220938833),(1447,74960116115560208347357206),(1452,120410080772283),(1455,62126165450784),(1457,1053944579802652841),(1463,131957033476281),(1464,119857371389982),(1465,1085496716705767622),(1467,50033684906013),(1474,103916131229846),(1475,100616052662429),(1478,64878904459323),(1479,100616052662414),(1483,1116991675178483832),(1484,932346290217803935),(1486,7600851288121161269392),(1492,131951999451169),(1494,1116992770998689846),(1497,62127708831773),(1502,136899801776158),(1504,103366643867802),(1505,12550856870),(1507,1040432681274720431),(1508,1040418382992457758),(1509,127004197216286),(1510,1040432681274695839),(1512,549505682710954013),(1514,927840490828922958),(1515,8486430115490425069607),(1516,549472143847800858),(1517,128658296397871),(1522,535958595448340503),(1523,517946396499173398),(1524,1777693),(1527,927827290380279867),(1528,1035926881885814886),(1529,1080992565912526906),(1532,12550840477),(1538,986399381551554618),(1539,32989040074777),(1543,128656685785135),(1545,1769651),(1547,545000979813539888),(1548,644064778452729887),(1549,846779545021571229),(1550,1080993118353318063),(1551,7919747131),(1554,127005942538415),(1557,1085494518957334697),(1558,481928594797748241),(1559,1121524415823536303),(1560,914281307998478367),(1561,12282282041),(1565,101712409255968),(1567,70730683775565250262589585),(1569,8670992152169519866010),(1572,32439351377949),(1573,3959881760),(1574,121504223100988),(1578,66524413354016),(1579,119858982248502),(1581,945841693990191136),(1582,1035941176476033082),(1583,62126366777376),(1584,12415623200),(1585,12415623199),(1587,8043600154838469697559),(1588,119304595562528),(1589,121503618818080),(1590,103916131229862),(1591,3357663238224448061471),(1593,544997681010171936),(1597,15705260155),(1598,1116992773615460380),(1600,136354072559709),(1601,1117012562409095200),(1602,981884780230918176),(1603,842272098311438490),(1610,113260167282749),(1615,126457662529583),(1617,8855419042361449373723),(1618,842269349196734606),(1620,981868287556321304),(1621,824254950418817166),(1623,981870488794849340),(1625,131955220668463),(1626,8855274911782358220830),(1628,119856431865872),(1629,1117021362663121002),(1632,8855495627752022433903),(1634,8043708243427744768027),(1635,127005942538409),(1636,8043708259925788049435),(1638,549502383840256055),(1639,1085494515534741673),(1643,55315034689386229911437448),(1645,10470162465),(1646,1080977170870444062),(1650,1080992567254687822),(1652,1117005969499996217),(1653,32988570443808),(1654,1117019162029252638),(1657,819742001586921502),(1659,126456051982451),(1662,1117012566570098778),(1663,1117021362931589240),(1664,1053944577990287390),(1666,15704998011),(1668,128653464657950),(1669,7600896314764337471503),(1670,1053968764628787306),(1673,1035927979517992976),(1674,9150422761980157100064),(1677,1116994974384054330),(1678,119856432111632),(1679,126458467934310),(1680,131951596797985),(1681,10604445729),(1682,1117024661198004336),(1683,1035927980054863896),(1684,4169446095851635728398),(1686,1117005967486820430),(1687,981883686357368922),(1689,1040456322586566806),(1690,136349911810141),(1691,113260167405646),(1695,8670987648569691291822),(1696,1080992565912625264),(1698,62128514523168),(1701,1117019163908300858),(1706,1116971880411979792),(1708,1035946673833361558),(1710,126456388051118),(1711,1117024656970113136),(1712,1080990362393010288),(1715,12550865079),(1718,981897980947685454),(1719,1117009269914534038),(1726,9150512881256066572303),(1727,8855419053359652667422),(1728,986399377256710204),(1729,1053968769125048378),(1730,1053968767111782428),(1731,1053968771272532058),(1735,981863891188031569),(1736,8855419042363597078560),(1738,1080990366889271354),(1739,66524413354015),(1741,1116994970424639603),(1742,981871590654828571),(1743,1117024664419237999),(1744,14698610871),(1747,1080990366620901488),(1748,8117414156033902870561),(1749,549505682710945851),(1750,102815008759953),(1751,85771571142672),(1752,116010759012502),(1759,10604478497),(1760,113260301500449),(1761,126454441230369),(1764,5030616993865470451630607920750618),(1765,126456320450662),(1768,545000982028181536),(1773,6174736416),(1774,1117024661197946937),(1776,8043600137796039696416),(1782,1035930181091385402),(1783,131957100494959),(1785,6174670880),(1789,1035941176207663182),(1791,8486150854381987651616),(1793,62266395009605503776317472),(1794,8855364983772758269967),(1796,12483526717),(1797,119857371635742),(1798,119860592615502),(1799,1117019165250486383),(1800,614090803668783572938941390880),(1805,102264782938136),(1806,136349106503713),(1814,8375353290849712988198),(1815,1080990919330308294),(1821,8855148803294063091727),(1822,8670987641972487307438),(1823,119856968982552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe821dac0b50871 0x38342ab43a18206 0x16f439643b78e96 0x18dc26ac72108b3) (w 0x146e1ba870c89ff 0x11622b7c733062d 0xc39087310b26 0x1c6222cc5f90f4e)) (q (w 0x116427f80e306ea 0x18dc2de80030f4e 0x38c28d87a708b2 0x1e9c001845909fe) (w 0x1ccc1a5875c88b3 0xd2e3d3800308b2 0x18ac2aa82b11849 0x1cb4063854100e2))) (q (q (w 0x1e9c00187310b26 0xfb444240c78696 0x306405a84d088b3 0x31c1a585930eba) (w 0x146e315855489ff 0x16c606383910695 0x1ba20b0c41d02c1 0x17d42aa441d89fe)) (q (w 0xdc2f582b10df2 0x73412445f58f4e 0x1d642fa885f0442 0x35c0364249831e) (w 0x26941e78c6d0126 0x26c28e8d2f0362 0x217c655822106fe 0xb5412480530872)))) (q (q (q (w 0x150427e8071031e 0x13fc2d88759083a 0x1b6063834b0006 0x1cb46ee8c190225) (w 0x1b41a580030e32 0x31e44085548127 0x1e9c56684490722 0x24c03686370696)) (q (w 0x31e31580c68127 0x146a089c2370515 0x1d6438782498572 0x1e9c00180930eba) (w 0x51403686370696 0x24e053882e80db 0x1382053c03705c9 0xc3a58ca30742))) (q (q (w 0x6cc25783be8697 0xe460c78947105e 0x1c41c880af0af1 0x1c8439883db06ba) (w 0x11bc03843918bce 0xefe1bd8c6f0782 0x1df220ec43900e1 0x161c04d83bf059e)) (q (w 0xefe2f7874f07b6 0x1c2237c5870721 0x11bc04d8c6f08ba 0xdcc316445d8722) (w 0x10c2e98c1704a6 0x1d2421c8071045a 0xdc003809b059e 0x1174371831f0b0e))))) (q (q (q (q (w 0x1e1448391077e 0x2b82021c5871a35 0x1141c58649080e 0xdec32783c1090e) (w 0x10c09280a10efa 0x179c2f786ef0e3a 0x10e68d882d07b6 0x26c22488f90889)) (q (w 0x1c5c1bd87e70b0e 0x165c2c3809b059e 0x1c4168d1b0086 0x10e24482d4800f) (w 0x10e2022c2850fcd 0x11602280af10ce 0x20bc0d984af154d 0x63c022809b128e))) (q (q (w 0x33f41d6835d00e2 0x179c00387410eba 0x1f9c0058df2800f 0x1b841ed853f0742) (w 0x1c2005c2430e4a 0x14943b340438086 0x4640058cc91ada 0x844021400b800e)) (q (w 0x1d04391856f0fc2 0x11d2005c0070016 0x1163f08043824a 0x1cc438488810b7a) (w 0x1c29f89f100da 0xc036834b0016 0xc5c1008dee8367 0x4640d98cc91ada)))) (q (q (q (w 0xc036834b000e 0xae402283168367 0x6cc399875d0e1e 0x1b400180070016) (w 0xe7c39040078696 0x11624486fe8017 0x6ce03687c1000d 0xc5a100cbf3062d)) (q (w 0x14c191421189fa 0x94e572845880a7 0xfbc13785e10e39 0x14c038847b07aa) (w 0x2b345728d2504a6 0x23a42448cfd01c6 0xc68d8ae5159a 0x94e0d9800700da))) (q (q (w 0x22043968043018d 0x1c00187310e12 0x10e03682530366 0x10e021806d0919) (w 0x1f8412980030401 0x26c2fd40438086 0x10c003806d0b0e 0x1143f082108087)) (q (w 0xc00382530086 0x9e2001c14500da 0x35540f683dd082e 0xc18b85930e02) (w 0x10e6318c24800f 0x1161eb84931be5 0x1834036c44d0ad1 0xfe20d9c045057a)))))) (q (q (q (q (q (w 0x57c01584cd012e 0xaf45818cea812f 0xc0404e83731896 0x15ec1c2833c8403) (w 0x5604a801501a2 0x25c5cb8cd7058a 0x1a8c123815f00be 0x1b0437c809b0402)) (q (w 0x46406b80d901be 0x10c03886ef0eda 0x1c4025811f0b26 0x164c38087310086) (w 0x2cd2003c0070006 0xc5a021c6ad1c12 0x225c2d74007800e 0x1c42c18c250562))) (q (q (w 0xc39087310a9a 0x25638180070bde 0x217c04080851885 0x157c37c8811006e) (w 0x63c2dc809b173a 0x2c5c33c40858232 0x214038854d01a3 0x25438180070006)) (q (w 0x80631c8094810b 0x25c5ea801519ad 0x1a54123815f00be 0x46462584350562) (w 0x35c4fa809b0602 0x266c104811f0df2 0x804038854d0e9e 0x1c0c0038095010a)))) (q (q (q (w 0x37ca003c0030232 0x562d7844f0b9e 0x178c26584bb0cad 0xa2c11980150f4a) (w 0x1c0c2c185af089e 0x1b84392863709b2 0xf7444087090e62 0x1c2a886750e42)) (q (w 0x17e0508372802b 0x1892042c5d10651 0x214406409586e6 0x3fa042c76d0e3a) (w 0x211a04bc4b50892 0x8c33981a90136 0x2146cb80070006 0x143400380151336))) (q (q (w 0x153c06f805e810b 0x33a418b837517ce 0x136404286e30e1a 0x1c31b85510a1a) (w 0x18ca02fc0150ba2 0x17c06880858ba2 0x560038637002a 0x16b202fc7030501)) (q (w 0x1842a88239033e 0xc1c18286e10e4a 0x345402f832f0a9a 0x1cc438488810b06) (w 0x5400386370e42 0x1744286832881bf 0x1c743b6899b101a 0xa3420d857281ff))))) (q (q (q (q (w 0x1534192832f1416 0x1c74128830101fe 0x3fe3b686ef0e9e 0x312c0ce81e50471) (w 0xc042c184791336 0x365c2e887110dbe 0x37c07f8637010a 0x1544003801500c2)) (q (w 0x1e2ff80070aa6 0xa00ac2d500e1 0x1a32003c0070962 0xc5449340618902) (w 0x1c07fc38701bf 0x2a442340078006 0x67e704849c833b 0x1a0a9c1530e19))) (q (q (w 0x2fc0304007828a 0xfcc1e64061870e 0x10c39841a9869e 0x36409d8dc88087) (w 0x4ee3d785930d82 0x4ec2e188350ca5 0x121400380431c12 0x6060c0872083cb)) (q (w 0x357c100cbb30d81 0x6045c685930e02 0x121400381e51bde 0x36441a81ee83cb) (w 0x10c704832f18fa 0x2a2a06cc1e5090a 0x1c20f2c0070946 0x357c1a88c5f15b6)))) (q (q (q (w 0x37bc0c083170946 0x7946f782810f5e 0x1ebc00180d90902 0x3660a28485000e) (w 0x10c704813b0b85 0x10f46d84043800e 0x36432880428277 0x164c2e140438006)) (q (w 0x25e1ee809681b3 0x1c3d780430501 0x232c02589d48087 0x364038874f0f02) (w 0x10c00384a305aa 0x10e00387af0502 0xb044a380af0d39 0x17bc2a285ad0562))) (q (q (w 0x160c251881109e6 0x3642ed85aa81b3 0x20440c784f30b06 0x1c432985ef0946) (w 0x365c57140d9981e 0x10c32981f701b2 0x15a2021c013000e 0x1144e1839b0896)) (q (w 0x8c15c805c81b3 0x1cb202ec593159a 0x2a45a740c7818e 0x1cc438e81dd0136) (w 0x60600180430a2e 0x77631588811115 0x604001851700b9 0x10e00384a30086))))))) (q (q (q (q (q (q (w 0x1763be853b0f01 0x1a1c0f683dd04f1 0x12c01f41818e9e 0x60402b80711196) (w 0x1cc43b684150602 0x194c3a7828919fe 0x1c0218119095a 0x19201fc5ff0006)) (q (w 0x2d8c20a82670126 0x16dc09e4065984a 0xf3401b852909c6 0xddc1fa83cf0a22) (w 0xbbc2be85150d0e 0x12e403280711196 0x1cc4377876d0006 0x17fc003877d19fe))) (q (q (w 0x10c001803f0c46 0xc5a01fc119095a 0xfc38e8cff02e2 0x15fa01fc0070ca6) (w 0x1e043a7820118d6 0x12b40218003007e 0x35c23e403f8232 0x26c6ed81b1090a)) (q (w 0x2b3420a84491356 0x464256803f00cb 0x6b201fc0030086 0x15c03840938086) (w 0x18bc12a864680af 0x78411c80d9032e 0x23944ff8097060a 0x1c8437087250aa2)))) (q (q (q (w 0x1c440870903ee 0x7f40218093007e 0x92c04d829a812f 0x6062b08a630aea) (w 0x9fa0cbc56104fd 0x10c001809718aa 0x65a04bc093007e 0x25c0388c0f1a0a)) (q (w 0xfc02180070006 0xae40c040978126 0x10c001827f0b2e 0x25c6f78093007e) (w 0x1baa04bc013000e 0x9fa0b2c1650ffe 0x7d44d541818b2e 0xae456684150892))) (q (q (w 0x24c0c0809704fe 0xe0018043007e 0xfe4cd830105bd 0x10e6ee82b90549) (w 0x1df2049cd83062d 0x25e37b83f710ca 0x1c520c0c0030a0d 0x1bdc1ef41ad87f6)) (q (w 0x13743a8860683c3 0x366c18b41e581c6 0x1c0c0c041ed8dee 0xc0441a8e0e8303) (w 0x30cc19741ef98ba 0xc0464f807108da 0x127438a41f598ba 0x7d42a983010a92))))) (q (q (q (q (w 0xc0c08c5d1c1e 0xdc180841e83eb 0x1c0c3ae80e3063e 0xc046c042018e62) (w 0xe1c28f8529070e 0x1cc42a580710402 0x1c0c00184c50eee 0x15441cc8df28403)) (q (w 0x122c2d7844f0896 0x1c9437b814b1102 0x2f4435642118b06 0x1c8c1c38469180a) (w 0x143438180030422 0x8460fa81810402 0xc0a58dab1bc1 0x7d40c082010e06))) (q (q (w 0x2eb41d442338422 0x147c294814b18aa 0x8041088233070e 0x7d43818003098a) (w 0x1c0c0f041818302 0x7b66cf81ec83c3 0x36ac0fac287062d 0x7b600181ed0dee)) (q (w 0x7840f68cc10a0d 0x6043818003098a 0x1c0c37b80928303 0xc0c080970127) (w 0x78662a81ac812f 0x1bdc04b814b062e 0xc0c080930e06 0xc6a583168127)))) (q (q (q (w 0x60604d8576812f 0x1b8439280050d21 0x216418c41ed8e62 0x1fb418b42018d32) (w 0x8ce15883d28423 0x8e61bf8cab02f5 0x2aa422484850df5 0x26c49542538fce)) (q (w 0x9561d984150362 0x25a119c233065d 0x52c3ae4097903e 0x25c180823301c6) (w 0x207c108881f0006 0xc32040978006 0x24c06b85ba8467 0x25b41ab426f812e))) (q (q (w 0x130c23987b9051b 0x172c12a874f09f6 0x9bc0a584150602 0x25c04980030466) (w 0x1ce42ec84348467 0x1fb418b83c31c36 0x130c23987090e62 0x24c04b800302e6)) (q (w 0x9560d880d70466 0x20fc39e84990d59 0x1a44224833d070a 0x95404d809f0cda) (w 0x24c00181730986 0x307c1198709012e 0x25e00182330fda 0x106460980a90239)))))) (q (q (q (q (q (w 0x1434889e30892 0x52c38486e10e4a 0x35c391816d0e62 0x360c62e80d708e6) (w 0x33e1a680ce800b 0x47c01b8117079e 0x6c404d87f309ae 0x2204002870903da)) (q (w 0x365462e8d830296 0xc04980970e62 0x178c2c08356800b 0x131c2398e09180a) (w 0x360c0028723070e 0x24c0018d9518ba 0x33a2002c0970bd2 0x71a0b6c2b90876))) (q (q (w 0x79a0e3c0d707da 0x152435841ed8602 0x5b60b68c4a8467 0x1404981ed0eb9) (w 0x9be630870484ab 0xc0415c81e70e1d 0xcf449683188537 0x9bc14d8c4a854b)) (q (w 0x956049800504aa 0x11ca0f0c14b03c1 0x71e1fb8e0f038e 0x9540e3814b02d9) (w 0xc0498097000a 0x11cc146873c82db 0xc042f4816d070e 0x24c04b800504aa)))) (q (q (q (w 0x25c00181c703c2 0xe0498255000a 0xa002c5cb0e61 0x24e2fe8003828a) (w 0x66204bc4030019 0x328c3a586eb0eca 0x90c396416d875a 0x2c3a5419987b6)) (q (w 0x6661d681990017 0x1d620e3cb110e45 0x2c0e3839f0486 0x9444c4400b8332) (w 0xeb40b683db0e42 0x304387416d92de 0x2f4005816d1622 0x1c820b6c0930006))) (q (q (w 0x301c34a41998682 0x2e049800a838f 0x38c32683b90f31 0x38e1d68199076e) (w 0x12400841e19622 0x11540f2835906c2 0x312c60382b3051e 0x12440d887b10602)) (q (w 0x8d41188df30926 0x2f42cf85bd0636 0x1d643a886e50006 0xcba008c7230602) (w 0x4943ab84b30522 0xc043ac870f0022 0x38c0f087410e46 0x2e005809302da))))) (q (q (q (q (w 0x26ea008c2c7149d 0x1d52024c09b144e 0x2d412240e38c7e 0x6660cc8b1083c3) (w 0x122c18b8aa91ac1 0xc00583bb017a 0x38e00580e30126 0x786071800b03c1)) (q (w 0x79605e8cf7062d 0x7b40ccc1990e45 0x27dc2de875883db 0x38c04981ed0e82) (w 0x7840058003017a 0x1cb420b868281c7 0x342c1da807083c3 0x1c8408c81e1006e))) (q (q (w 0x4f20f0c0e30126 0x1c209ec04b045a 0x34c09e81ed985e 0xf6c06942318006) (w 0x4ec01b8278846b 0x90e0c7885d076a 0x34c121813d00e1 0x24c0f08231046a)) (q (w 0x4ec278423181c6 0x8c41cf874a846b 0x38a0f0c1e10126 0xc5a0f0c1e11162) (w 0x2c2a118c4c50c4e 0xdc58e82230a3a 0x128c3418443087e 0x1c340118719082e)))) (q (q (q (w 0x108c24086508447 0x4f403882231506 0x1c34384871912de 0xc0f0809301c6) (w 0x8c400180bd0182 0x7840718003017a 0x177c1958952827b 0x19b404d87db097a)) (q (w 0x27c1954223882a 0x117c218869112a6 0x8c613f84150446 0x88e0698c690445) (w 0x2f433687630fb5 0x71a121c301082a 0xc04672824308be 0x12242fe82310446))) (q (q (w 0x784071827f02e6 0x1cc20e3c003027a 0x159c4f342238ac2 0x10243c24231915e) (w 0x376a121c443088a 0x117c33642459a6e 0x319c18f869084ab 0x2b34268845f006e)) (q (w 0x642137c09b013e 0x64626c8acd08ae 0x1be213ccb8d0e11 0x134390426f84de) (w 0x90e19e8242809b 0x25ec0a1807f06dd 0xd3c1b581a91236 0xe1c09a848101de)))))))) (q (q (q (q (q (q (q (w 0xbbc0ad407f92b6 0x6a613587148287 0x1c32146c7e50f0d 0x9b4293428f8cba) (w 0x614023829f053a 0xcac239401f803e 0xcf454382a4808f 0x1be2136c319069a)) (q (w 0x376a00fc1b1003e 0xe9439e429b8c56 0x1e4a14fc9d30702 0x8c56642a58a6a) (w 0x34b401481d6857b 0x1d52014c59b0e9e 0x6d432141d79a8a 0xb3e40e83168583))) (q (q (w 0x24f216acb110e1d 0x34fc28f8a5f074e 0x2b343cb42df870e 0x12ac0c842ef8892) (w 0xc8e49e8070862b 0x8ce2fb82330d71 0x1e1a194c0bd0f0d 0x734038432b9a0a)) (q (w 0x7460e88070839b 0x1c202dc1fd00b5 0x884038421d843a 0x90612080708443) (w 0x1e4a0c7c18f00e1 0x13c038434183fa 0x86e10d8070809f 0x1c202ac05500e1)))) (q (q (q (w 0x8fc038418b8316 0xd2e0fe8886847f 0x1c21a7c52300e1 0x7f43fc4359921a) (w 0xdae582807086c3 0x257a1b7cb1b00e1 0x1f14038437383fa 0xdfe3e6807086eb)) (q (w 0x1c21c5c84f00e1 0x19c403843919732 0x1ce03980708733 0x1c21cdc85f00e1) (w 0x2f3403843a19022 0xe9e41e8070874b 0x1c21d4c8fb00e1 0x1bb403843ad9856))) (q (q (w 0xede6528070876b 0x34fa1dcc1fd1ab9 0x265c03843bb83fa 0xf065008070877f) (w 0x1c21e6c1fd0fd1 0x2c5403843d39016 0xf7e573807087af 0x1c21f6c82f00e1)) (q (w 0x333c03842e985d2 0xfce5e3807087df 0x1c21fdc6a900e1 0xc4403844038d7e) (w 0x101e58f80708623 0x1c2204c7e300e1 0x7f471e441b983a 0x108e4138070883f))))) (q (q (q (q (w 0x1c221cc95700e1 0x104038401b8036 0x5360a680708083 0x1c20a0c14100e1) (w 0x7f421344138826 0x10ee2368070884f 0x1c211ec23d00e1 0x7f415040c38186)) (q (w 0x8ee11d80708543 0xc8221ec71300e1 0xebc038432183fa 0x2e605c8070875f) (w 0x1c2031c06300e1 0x97c038427584ea 0x10fe540807084bf 0x1c2093c1fd024d))) (q (q (w 0x68c038444b8d26 0xaae15580708347 0x1c20b7c1fd02dd 0x1e3c0384335866a) (w 0xfc61f88070889f 0x1c222ac1fd1ab1 0x7f40a140bb8176 0x11662dc80708287)) (q (w 0x1c211cc23900e1 0x7f40c1445d8caa 0x14e02980708307 0x1c2034c06900e1) (w 0x192c3844071987e 0xcba0fec4210e2a 0x108636483010026 0x46e180811b0d9d)))) (q (q (q (w 0x10861448b2b0841 0x5640b544698006 0x10962128cda88db 0x4d40aa81bb0576) (w 0xa9609a82a488df 0xe2a23ac7f304d9 0xa7404d847b81ce 0x894704822102fa)) (q (w 0xae40a388e5065e 0x183a240c46900aa 0x1ca2243c05501d6 0x51c2408c550cb2) (w 0x67e243819e8903 0x5bc492835f0e79 0x207c0cf83870166 0x17fc23484810e06))) (q (q (w 0x67e0a386ca82df 0x67a1afc0b30aed 0x11820b7c16f18aa 0x48c0758aed107e) (w 0x1c0c473841506be 0x48e0b78469103e 0x183c1b781b90951 0x20ac02880a482df)) (q (w 0xc5c09f854b193e 0x11bc0aa81bb028e 0x472052c4690246 0xa74125809b082a) (w 0x61407582b90c8e 0x1c0c6e5881f08c2 0x5540dd846f014a 0x48c2348147029e)))))) (q (q (q (q (q (w 0x1d7406e801c814b 0x5ac0ae868702de 0x15423686c11a6a 0xa2418b8e0f0a92) (w 0x232418087770a1a 0x11a40a3846f1896 0x19640528731000a 0x51c05280050eee)) (q (w 0x767078316800b 0x1b62052c3290009 0x29206ec6d50a7a 0x2f4666411d9b2a) (w 0x53e625811c8247 0x51c0fa848b0199 0x53c4d380390602 0x2f4052878d01ba))) (q (q (w 0xe608e84c5000a 0xc614383bd0061 0xe4052878d05be 0x131400280bd023a) (w 0x53e62f86d88073 0x7e431a84851b51 0x35c290807b0a52 0xc04505888f0372)) (q (w 0xe4262860504a2 0x57607382aa80f7 0x55e25381570cea 0xc0444780d71025) (w 0x55c09a81550376 0x2f427a803900f6 0x1a6a01cc147000a 0x11c04d809f04aa)))) (q (q (q (w 0x1e3400281370a7a 0xa1a023c0390de6 0x1bcc180804703ce 0xe601c811d014a) (w 0x11e62f82e30eb1 0xc04018805502dd 0x2f40528d950f1a 0x13d401c8289000a)) (q (w 0xc600280bd028e 0x1e340a282a501b9 0x142fe8031014a 0x1e9c07a860e800b) (w 0x1c36480c700aa 0x112421e83d88063 0xa2401885d1159a 0xc60028007036a))) (q (q (w 0x1b2426a81890f4d 0x1c1604039800e 0xe203dc5d1000a 0x1c0da8031171a) (w 0x14fc3cd40a5800a 0x2d2456e84b51a5a 0x2c9400b40c78032 0x6240528733018e)) (q (w 0x6d4018803900f6 0x1a32018c005000e 0x46c36e403980fe 0xc5c41d803900f7) (w 0x1b2401881b51b7e 0xe600280070e0e 0xe40ab82b50eb5 0x11c2018c0050062))))) (q (q (q (q (w 0x1c21040398512 0x2b7439c407f800a 0x2960028007036a 0x1c0c7048ad50d59) (w 0x2963988583014a 0x2322063c07f18aa 0xf2a06ecc4b15ba 0x186c191839902c2)) (q (w 0xf8c1ee83e70e9e 0xaec3438df307aa 0x37469a8c4b1192 0x2945c680c70eda) (w 0x1c0da84d90a1a 0x1fc0188551000a 0x3332018c07f08de 0xae42e8828b097e))) (q (q (w 0x1504111407f8062 0x1fea052c0310e5a 0x1c0c0528301037e 0x1e02052c0310572) (w 0x6d405287310efe 0x2960188005000e 0x17a063c1b51719 0x18ac445405f8512)) (q (w 0x37639888810e42 0x13bc08dc4491905 0x4762a6874f159a 0x47209bc0eb0af5) (w 0x6d414480dd00fe 0x15340528005000e 0xc0a02fc03100be 0x370203fc605056a)))) (q (q (q (w 0xad46df807b00c2 0x6d403f80c70a9a 0x1c02f8031014a 0x4ac3de4031800a) (w 0x1e0028031000e 0xc52018c59b0c62 0xa240b6826f006e 0xc5a02fc007000a)) (q (w 0x4f436440618aca 0x4840ce806e80f7 0xc402681891076 0x1400384310de2) (w 0x296302807a80ff 0x1fe00385fd00fd 0x1403f838501bd 0x2ecc09b86ac818f))) (q (q (w 0x3334396872100f6 0x67206ec007017a 0x20ec090806f08be 0x4c06e8189009a) (w 0xcfc0638005000e 0x1c2fe807f070a 0x31e091800680ff 0x37600286f1000d)) (q (w 0x1c7a06fc0c70331 0x20ec39a8301019a 0x66400380bd01be 0x2a545628318819b) (w 0x1400380cd0862 0x29206fc0dd00fe 0x37c063804d02ae 0xad441d40a581ba))))))) (q (q (q (q (q (q (w 0x37406f80a5028a 0x25d441240a5800a 0x2941c18005159a 0x37602a8314818f) (w 0x25741c4846d19b5 0x296052836b018e 0x52415d81bd00dd 0x33406087350602)) (q (w 0x4c00380bd0332 0x17a037c07f014a 0x17e39686c90a82 0x15043ac82e30db1) (w 0x302018c05f0062 0x2f4018805f8aca 0x1fc0378013000e 0xc62018c0070bfa))) (q (q (w 0x269c6c8836b099e 0xc42448007148e 0x140188321000a 0xd3c18c406f8512) (w 0x291c1da84cf0be6 0x1bc023807f8912 0x2f240038489134e 0x1be00280310a1a)) (q (w 0x12c2052c04d038d 0x1cca060c0050062 0x494060800b0b0e 0x14345e4806f014a) (w 0x12005c0050062 0x1600580310256 0x1fc267841f0631 0x12005c489148e)))) (q (q (q (w 0x1600385fd0026 0x142e6859b0119 0xc610c8772800f 0x15442d89010341) (w 0x291c2cd86850322 0xe22037c4a31bde 0x13c060c135084a 0x312c0378042818f)) (q (w 0x119c5f982510b36 0x1e1448005000e 0x1294690846d1751 0x10e6f7815b0a76) (w 0x1e002800708ce 0x1c037c34b062d 0x1e2cd80050b9a 0x1a42066c00506cd))) (q (q (w 0x117c22b83a30e8a 0x346c0528acd06a6 0x29614480cd1bda 0x1ab406fc0eb08f9) (w 0x2cdc24284950e46 0xadc2c7411d9552 0x2b7433a8691046e 0x1c8408e8e090032)) (q (w 0x1c05286c901ba 0x346c002872b0e5a 0x33614480cd1bda 0x1c8a08ec9e30e45) (w 0x3824242848b01be 0x1f643908a791552 0x29436484b31bda 0x1439580070512))))) (q (q (q (q (w 0x1e2a052c0cd0e5a 0x292066c09b06da 0x1404640a58026 0x1da206fc003036a) (w 0x3ac15541218006 0x1a0419782ff1086 0xae40ad8b5f0226 0x35042ea87e11a02)) (q (w 0x29400280df19fe 0x92402e40df8006 0x6d400283171bde 0x186202ec0df0006) (w 0x71a02ec05d0006 0x117c56640df9bde 0x14682805c81d7 0x3414021831680bb))) (q (q (w 0x1400181b500ba 0x31c06681308087 0x10a02ec135000a 0x341400181b500de) (w 0x34141464043800a 0x14304406f800a 0x3ac1b4869c819b 0x1bc066853b1bde)) (q (w 0x44e00280a50086 0x37bc03780eb0085 0x1a7a091c005019a 0x44c0918125820a) (w 0x48c06e86d88247 0x140668def0226 0x19ea06ec06f0086 0xfa46c788251862)))) (q (q (q (w 0x14c22484b507aa 0x1bc41a98acd053e 0x1bc0038005038e 0x29406e80430bde) (w 0xa7c0298cb48227 0x1c00286f106a6 0x3741be804300de 0x28d439e4053814a)) (q (w 0x2aa42428b7102e6 0x44c5e480530d9a 0x2941be806f000e 0x3ac092405381ba) (w 0xdf402986d9038e 0x29403780dd0bde 0xd2c19540538086 0x292037c00500a6))) (q (q (w 0x1b6206ec05318be 0x3ac3ec869f020a 0x5ca021c043000e 0x1af44d7875902d2) (w 0x1d2c06f86d90032 0x1dbc49083170086 0x1c03780dd0ef2 0x14c1a58d05014a)) (q (w 0x482003c013000a 0x1e2a021c0051a0a 0x81c145405380aa 0x2960a380cc80df) (w 0x146c18c5507ed 0x33600380a50bfa 0x4fc6e182bb0d35 0x2940a1854302aa)))))) (q (q (q (q (q (w 0x29600280cd02b6 0xae446482bb1c39 0x176003817100ba 0x10e00385fd0085) (w 0xa240fb81dd0e61 0x1402185ef014a 0xae421e8652819b 0x2941448c4b1656)) (q (w 0x33400280030086 0x3742a385d681bb 0x3360218005019a 0x25746df806910c5) (w 0x50c02e8143026a 0x1414480cd00bb 0x1a60018043000e 0x11ac073847d0239))) (q (q (w 0x2941a98acd0732 0x1ab4021800503ee 0x7dc364862b107e 0xc02180a5000a) (w 0xc01c406980d2 0x3154329403980d2 0x2940218069087a 0x180201cc039000a)) (q (w 0x1414480390a8e 0x14144805d0086 0x17f40018043000e 0xfac3644005800e) (w 0x122c2ab40078db2 0x1438487190e1e 0x10e37b808c8073 0x1cea02ec00515ed)))) (q (q (q (w 0x2c420e40698562 0x33600281fc814b 0x87a06ec6310bfd 0xdc4cd81cd044a) (w 0x1d54008831f02f6 0x11742cc87290daa 0x73412c817a81bf 0xac404d821f0552)) (q (w 0x266c6258587044a 0x3654143831f006e 0x117406f800701ba 0x3342ff84c5134e) (w 0x58a06ec05d019b 0xe4416682c70472 0x374058813108f6 0x3362ff80cd00aa))) (q (q (w 0x1f9431840dd8a12 0x37fa06fc5ff019a 0x115c2188381005e 0x122c2f2402f9b42) (w 0x14ac05e802f0eaa 0x37fa017c7290602 0x1664394802f068e 0x17fc06f8d0d1ac2)) (q (w 0xe2017c0dd019a 0xe6002802f04fe 0xe42ff802f1005 0xe600282bd005f) (w 0x88433e82c70e75 0x3360c7845d0736 0x5ec0e684db0439 0x1cec15882c7031e))))) (q (q (q (q (w 0x17fc017803908ba 0x128c0f684ec81bb 0xe40c780dd01bf 0x144a01cc5ff005e) (w 0xd1c18a40dd800a 0x3762ff802f01ba 0x3740c7807f0f15 0x4162ff8039005e)) (q (w 0xfb4158809b0171 0xd1c65a826707e6 0x3740c78039020a 0x63c03f8053005e) (w 0x17fc017803901ba 0xe60638b8e805f 0x1cea017c013005d 0x348c1a38239058a))) (q (q (w 0xe609a803912ba 0x9c401c807112b9 0x1545c74039800a 0x1c602a80a480a7) (w 0x1401780930d8d 0x52c03fc00515ee 0xbc2fe80030dba 0x2b41fa80728127)) (q (w 0x277c4a88163006a 0x21c29680e7055e 0xc641c580530722 0x1540588117069a) (w 0xd0c59f8404806b 0xd41c8834d0112 0xe2c02a802f022e 0xd603f80930162)))) (q (q (q (w 0x1fdc1c880e707fd 0x14e049805500fe 0xc36480691895 0x1fc038807f00a6) (w 0x14e01785fd00a6 0xe202ac14b0db9 0x14c09a803502d6 0xcda017c02f0bfa)) (q (w 0xd605b87f7010e 0xe60588267066d 0x1bd2029c6f50d8d 0x33b401786d50a96) (w 0x1a600180050d8e 0x1438a854b0421 0x140f14071805e 0x1ce37a807180e2))) (q (q (w 0x1dda03fc6f702a1 0x1fc039854b0296 0x1a60348071005e 0x1b3a038c6590da9) (w 0xc044f188350cca 0x1b7436487bd0c56 0x14a039c00300d2 0xbc03986d70a8e)) (q (w 0x3742029c003000a 0x1b1c029851716e2 0xc03486c90dba 0x23d40174053800a) (w 0x14e009805280e7 0x14a030c061005d 0x36c203fc00515ee 0x3d41bc891b09d2))))))))) (q (q (q (q (q (q (q (q (w 0xeec1c380b1017e 0x24e0298069005e 0xb5c0198b850229 0x324215816312a2) (w 0x135c0c6812d0f3e 0x6546d88a190112 0x2b3405b89ab0852 0x24c029806906a6)) (q (w 0x1a2019c07f0bfe 0x2962049c07f0a2e 0x28642068089114e 0x2dc37f8a8b088e) (w 0xcc2518353159a 0xce029807f00d2 0x26a415887951971 0xbc14d81930a66))) (q (q (w 0xcc029807f00d2 0x2ac56c40338126 0x2e1c09a8cdb0ab2 0xcc034c271026a) (w 0x1c22019c00500a6 0x1438c827118be 0x17f40194053805e 0x2f40bc405380a6)) (q (w 0x11a03fc02f0066 0x1c01784c50776 0xbc26283bb00fe 0x24e3188032800f) (w 0x1ab2052c02f0682 0x11cc4108da117d2 0xdc04b40b988ca 0xbc396822d0e4a)))) (q (q (q (w 0x1c8c08080fc817f 0x2e600380530172 0x246c0778e090be1 0x260178009082a) (w 0x14c019843101f9 0x317c01740c7800e 0x198c71d40dd8172 0x1b643ac864d006e)) (q (w 0x2e400480c701ba 0x1e029802f000e 0x2fc18a400981fe 0xbc39686c90a82) (w 0xba003c0070066 0x53c0038009008e 0x19da003c02f000e 0x4c00340098a82))) (q (q (w 0xcc05e8072800f 0x1c1a58092808f 0xafc5af4073805e 0x1d7c40d82fb05fa) (w 0x166411681c10dce 0x140398d611a1a 0x1fc01780070696 0x1fe2f686d480e7)) (q (w 0xf941f082731bb5 0x1b12049c48b1be6 0x1ce029800700e6 0x6440be8037091d) (w 0xcc2518a47115a 0x1c039802f0696 0x1cc3e08052800f 0x382453c4007800e))))) (q (q (q (q (w 0x17f4009800680a7 0x79401940078066 0x1152039c02f0682 0x1d5405b89e30892) (w 0xeec03980a50b32 0x1ce2628007005e 0x2f400281a90e2d 0x9ac3bc40a58066)) (q (w 0x1cc05e80470ee6 0x5fc01a40478066 0x11c6b0822d016e 0x294003802f0682) (w 0x317c38c403580e6 0x106413040478e12 0xbc002804680e7 0xbc01a8039008f))) (q (q (w 0x1415e4035800e 0x2e01a80330016 0x18201cc17d084d 0x1860198007017a) (w 0xdc6d8803901a9 0x2dc18a81951356 0xd401780610bde 0x2e019800b000e)) (q (w 0x2862017c0b71355 0x1b1401784a30c06 0x1c01a800b008e 0x2e01985fd0066) (w 0x1c005800500d1 0x1b1c0a9813c800f 0x1b52005c007000a 0xc0460f85990ab6)))) (q (q (q (w 0x1c03d81e10db2 0xe7c026402f8016 0x1ccc06980070f1a 0x13441d878d0bf2) (w 0x2e003800b005e 0x1b1c0a9827f01c5 0x1b32017c007000a 0x35fc36c800704a6)) (q (w 0x2c017800703c2 0x17e414a87328067 0xcc026883b0f1a 0xce003800b005e) (w 0x1c0198def03c1 0x2dc2017c00b005e 0x2aa435284850afe 0x1b3436c83db100e))) (q (q (w 0x2e0058007005e 0x7a2017c00515ee 0x1ca463480b718c2 0x127c31886fd0b32) (w 0x2dc2ff845d000e 0x227a019c02f0016 0x112410e87e7044a 0x36c40bd8443039a)) (q (w 0x1c019818f07e2 0x2c05b85ff08ba 0x5dc05d4033805e 0x62429f80cd0e6a) (w 0x2c00380330f1a 0x1fda019c5ff005e 0x1d541bd8089165a 0x166468680b71256)))))) (q (q (q (q (q (w 0x13c5a486310dfa 0x24ac45880890fee 0x1c0198def0bfe 0xd6017800b016e) (w 0xe8411a85c10885 0x2dc01a818f074a 0x128c2ff802f0016 0xce00580d50066)) (q (w 0x1c019812700a5 0x2a019c00b005e 0xba019c03301aa 0x2e005803302a2) (w 0x33b2017c0030a05 0x1ef468040338006 0x4c00540358e0e 0xc01986668017))) (q (q (w 0xe60018503000e 0xac043807d0219 0xb140bd81eb0a6e 0x10ec056873b043a) (w 0xc36382470dba 0x164c042800b000a 0x1c36686c90dba 0xfa015c0030072)) (q (w 0xc36886c9000a 0xac5e480570382 0xc36380390d92 0xe401a800b000a) (w 0x312c364402b8006 0x11e001803f936a 0x57c023402b8056 0x2bc22c402b8056)))) (q (q (q (w 0xac00286c7000e 0xc01f80390006 0x164c6168bc8807f 0xd436486dd062e) (w 0x1c366854d0072 0xc015866f007e 0x1b1c1c6873a8057 0xe436482ff000a)) (q (w 0xe6001802b0d4a 0x1b3201fc9b51891 0x11e00380030c66 0xbe01c8033005e) (w 0x2f6406b85771b39 0x164c5e480af0382 0x1436386dd008e 0xd436486a505fe))) (q (q (w 0xe4017803f0006 0xc364802b0d4a 0x141e240038026 0x17f4001402b800e) (w 0x11403640038016 0x140158278805f 0x8cc707402b8dee 0x1c448830318ba)) (q (w 0xce01580ab0dee 0x64c0f786f70605 0xac00380330586 0x383c2d281de8057) (w 0x1bdc18b800718ba 0xae001802b0e06 0xb5a019c1890005 0xcc01540358192))))) (q (q (q (q (w 0x1aac2298b768067 0x63c38e870f0d1e 0x13c15d815d080e 0xe6001800b000a) (w 0x14642b183fd1add 0xefc28082c91382 0xfc46d8817b0806 0x1c209873b0162)) (q (w 0xfe0c780030016 0x110c1f880350b19 0x13c405b83a50276 0x63c01f84a31382) (w 0xc019803900ba 0x212015c00b0056 0x14384870d0c6e 0x1c82002c02b000e))) (q (q (w 0x1ba201ac54d01a2 0x8c436040398066 0xfe2c987310eba 0x2fbc5ec82030635) (w 0xe42a68721198a 0x1e9c0158007007e 0xc00289a90066 0x35f405b84f68067)) (q (w 0x1c01c85931aaa 0xcc00180050056 0xcc0158007006a 0x1600585fd0026) (w 0xa003c05d0005 0xe003800502a2 0x131420d400585b2 0x1a8400140078006)))) (q (q (q (w 0xe1c1d884c50017 0x1024001402b8006 0xc00380f90067 0xd63f28788800f) (w 0xe6001850b05ed 0xa01fc2570005 0xc2c001404784ba 0x13e0e78002809b)) (q (w 0xa029c1d10005 0x3e4001405784d2 0x186078800280bb 0xa034c0f70005) (w 0x3a4001407b85da 0x216079800280fb 0xa043c0ed0005 0xbd400140a585e2))) (q (q (w 0x2e61798002815b 0x72205dc2f70005 0x1407240bd800a 0x31e0e58002817f) (w 0xa064c2630005 0xc3400140cd85ce 0x34e175800281a3 0xa06ec3610005)) (q (w 0xa5c00140e3920e 0x39e555800281cb 0xa074cb3d0005 0xdd400140ed8b12) (w 0x3c62c5800281df 0xa079c37f0005 0x177400140f5863a 0x3e6428800281ef))))))) (q (q (q (q (q (q (w 0xa07ec8a10005 0x185400140ff8a5e 0x4165ac80028203 0xa086c6170005) (w 0x19ac00141138ada 0x45e1d38002822b 0xa08ec6db0005 0x2fe400141218752)) (q (w 0x4961db80028247 0xa096c1fb0005 0x359c00141318772 0x4ee6d68002826f) (w 0xa09ecbc10005 0x321c001413f8e9a 0x51e60d80028287 0xa0a4c3cd0005))) (q (q (w 0x1dac001414f9786 0x54e1eb800282a3 0xa0aac3df0005 0xba400141578cbe) (w 0x5763ce800282b7 0xa0b0c33b0005 0x96c0014163951e 0x5ae1fd800282d3)) (q (w 0xa0b6c6b70005 0x1e44001416f8f46 0x5de156800282e3 0xa0bcc7df0005) (w 0x108c001417d8836 0x61621c800282ff 0xa00dc01b0005 0x2c1c00140418082)))) (q (q (q (w 0x5360a680028323 0xa0a0c1410005 0x8f4001419583fe 0x26604c80028333) (w 0xa061c0c30005 0xd14001419d8476 0x18e0318002833f 0xa0d0c25f0005)) (q (w 0x23f400141a98c16 0x6f621f80028377 0xa0dfc3550005 0x68c00141c18d5e) (w 0x4a609480028347 0x7a001c2650005 0xd640bd4005800a 0x3d60c880f5003f))) (q (q (w 0x298a01ac0070069 0x5ca0e3c31700ae 0xd601a80070986 0x130c31186290085) (w 0x5ea003c007006a 0x1c22e80c70022 0x17405d4007806a 0xd406480070087)) (q (w 0x14c5318210800f 0x6b424e83f6806b 0x2e417c8053006a 0x36142c187ba806b) (w 0x726030821107ee 0xe5a01ac05d0069 0x22c08280e312a6 0xd4066807b0106))))) (q (q (q (q (w 0x42c0838076806b 0x125c0bf40778626 0x8740d3807707f2 0x22c201817b01c6) (w 0x6fc0a9819100b2 0x1c0cc804300ba 0x10a015c02b006a 0xf24225404380ae)) (q (w 0x7c241895307a6 0x2ec045840302f6 0x7240cc80390322 0xac01a80070f5e) (w 0x7e00980350086 0x7e00f85fd000d 0xae0a7816d026d 0x170c01ac14b07ed))) (q (q (w 0x17f41d981690dee 0x10e003801f00c6 0x18a419385fd0a0d 0x4542c8407780c6) (w 0x130c03b85fd04ce 0x7c003804300c6 0x5f4046400780ba 0x1dea00fc7a7098a)) (q (w 0x25bc16a40438fca 0x1de15c816080c7 0x6f203dc0570149 0x23606b811f006e) (w 0x2e200fccf7003d 0x1c00f40a59826 0x2244ee8356803f 0x394040805301ca)))) (q (q (q (w 0x3362ff801f00a6 0x334071c4c302e1 0x5140ce401f803e 0x41603b870e819b) (w 0x14a4082858313a1 0x14c0a084c50a42 0x14c04680e4820f 0x412046c007020e)) (q (w 0x504003808d0b92 0x2cac19a408d80a6 0x14c0a0808d0d8e 0x2572046c01f0bfa) (w 0x14c00f808d0272 0x41626280ee811b 0x72083c0770eb9 0x1c5200ec7ed00ee))) (q (q (w 0x2343f6801d051e 0x1724083870e803b 0x7c2fe8007003a 0x36fc0438032803b) (w 0x1c0468105003a 0x112404380a4803b 0x178c2d78d8505f2 0x160c24582b917a2)) (q (w 0x1fb463d83f71b0e 0x1c00e8c7b062e 0x6b43bd40338fda 0x1fb4003801d0066) (w 0xcc00e80e28067 0x50200ec01f0bfa 0x131402980ef0296 0xeba00fc01d000e)))))) (q (q (q (q (q (w 0x43413d87fd086e 0x17fc04080890552 0x99c0a881010766 0x1c029801f02d2) (w 0x5d418b401f803a 0x74003801f006a 0x7c26184fb0dee 0x17f40be401f803a)) (q (w 0xd61a381248067 0x2fc401a898d0cfd 0x11742cc87550022 0x1f940ad87a7062e) (w 0x4c2fe84c50066 0xd6003801d003e 0x86c0bd82c70bd5 0x1bf203bc45d018e))) (q (q (w 0x56c18b859903ae 0xd419380070f4e 0x7400f84c50066 0xce009801f0bfa) (w 0x5a402981a909c9 0x13ea01ac5fd02b6 0xcc00380350986 0x682003c01d003e)) (q (w 0x1c6df84fb010e 0x7400f845d0066 0x14c11740078186 0x7e0438dbe803b) (w 0xdc40dd84df02c5 0x2cd43554033959a 0x128c01940358e3a 0x2912046c00700a6)))) (q (q (q (w 0x14c1a988ad0436 0x1c04680530946 0x8842738a44811b 0x23411740a580a6) (w 0x194c18b40e380a6 0x1ebc31b8193106a 0x2e417c80e3009a 0x128c04683ad02f6)) (q (w 0x31c00385ff00a6 0x1c341d5870e809b 0x11c0bd408d8e2e 0x1c2ff84a3075a) (w 0x136029804d018e 0x7046df849d0069 0x54c0c882f902f6 0x1c2ff83ef0036))) (q (q (w 0xcc01c401b809a 0x34465740338946 0x3d417c817b029a 0xcc1f780ad0322) (w 0xd604d890e8067 0x13400380330bfd 0xa9c23b401b8036 0x3b402b8419159a)) (q (w 0x11da019c0070036 0x1cba01cc2830832 0x2ad4169856300d6 0x11dc51483430a5a) (w 0x140412080590832 0x1c01c817b04ea 0x6c05c80c70bfe 0x6c02b803300a6))))) (q (q (q (q (w 0x17400dc01b01ca 0x2240c981ae8067 0xcc00d8081010e 0x24ba00dc01b003e) (w 0x34ca00fcb1d0102 0x87438d80810112 0x3240204033800e 0x6c00a84a300a6)) (q (w 0x63c2ca4015800e 0x1c00d80150073 0x5dc636815c802b 0x128c4e084ed02f6) (w 0x540c78053018e 0x712020c0070036 0x5ac18783f30242 0x540c78041043a))) (q (q (w 0x6c01c80070036 0x2aa43864015800e 0x234679401b8e32 0x104462d40398b36) (w 0xf441ce83d50632 0x13ac278821b014a 0x31c1e0817b0246 0x128c0038015148e)) (q (w 0x106003835300a6 0x14c385401d803a 0x64c00d859b009b 0x1ebc0918041003a) (w 0x14c25183c102f6 0x6e0638007002a 0x11c05c82f90635 0x14c25183c102f6)))) (q (q (q (w 0x8940638007002a 0xe4385401b8036 0x48c6df401d8f5e 0x14c25183c102f6) (w 0x6c00a80c7000e 0x1342cd80208037 0x2040448a250886 0x1c00d80530f5e)) (q (w 0x20c04584d28037 0x8600d80070176 0xe60bd80d10159 0x55404580831355) (w 0xd4c7174041800e 0x1042518007159a 0x7040d1817a8083 0x128c1888038808f))) (q (q (w 0x8400d8007008e 0x2c7422340398082 0x22c041886d043a 0x6c0be815502a6) (w 0xe400e40478072 0x64402380410042 0x2894003401b8036 0x7c07940218036)) (q (w 0x35fc06b811f006e 0x174043801d02fa 0x6e009801b0042 0x1c00a83530211) (w 0x884033810e803b 0x7e11f802d036e 0x7c02c85b50635 0x12f4221831900f2)))))))) (q (q (q (q (q (q (q (w 0xd4423b87750b66 0x42409487c90832 0x1c00a85050316 0xc4c00e8823071e) (w 0x67c076805705f2 0x1c063817b0036 0x3c200ec01b01ca 0x34c040808913ba)) (q (w 0x7e00e801b002a 0x45a010c31300f5 0x21c010803303e2 0x33400d801f003a) (w 0x17f400d801500e6 0x3fc436401b802a 0x87406f815502a6 0x113c03b815108ba))) (q (q (w 0x540c785eb058e 0x61200ac01b000e 0x1c00d80150102 0x33dc27a80078186) (w 0x93c1598298802b 0x7616d80068037 0x1ba00fc6590e29 0x105c48d40218572)) (q (w 0x181c18385e2805b 0x6c07084c10916 0xb43aa811f0df2 0x1d7c2c18c9f0042) (w 0x33dc003854b0dce 0x562fe80148037 0x8601280950179 0x9600a88e50eed)))) (q (q (q (w 0x8a418b82090035 0x1b5467b8007004a 0x1c32c80150eee 0x33dc003801f19ee) (w 0x171467b800705b6 0xddc3cc40158026 0xfd41e383cf0eaa 0x7cc01b803d0cfe)) (q (w 0x35c00381030e8e 0x33dc0038659002a 0x13d467b800700e2 0x18742e28cf7000e) (w 0x59200accf7000e 0x81414e401b82ce 0xce1b98006804b 0x2324140820d0539))) (q (q (w 0xc9400340398b36 0x11e2cd83308083 0x14e003804d9966 0x8202ccbcb062d) (w 0x86109821503b6 0x15ec23f8c951899 0x176121833f070a 0x178c1828b030515)) (q (w 0x1743a0845b0916 0x7643718743000e 0x28434a811f01ae 0x33a437c809b013e) (w 0x17f402385e90a9a 0x14e0298015000e 0x153400a859b00b1 0x14e00380530d9a))))) (q (q (q (q (w 0x13600385fd0099 0x1343a785c50ac1 0x16602980070096 0x13402c82090e6d) (w 0x13600380530096 0x1343668bcb0c65 0x1362cd8015000e 0x166c029c6d3000d)) (q (w 0x82026c04d0f5e 0x12e420085710526 0x47c00d80331356 0x1c37c809b0142) (w 0x13e434f401b8b36 0x6c2a080fb01d6 0x17142cd80070a1a 0x8625180328037))) (q (q (w 0xb9401c401b8036 0x540268007062a 0x1d840034033806e 0x150418a80fa8073) (w 0x17142cd8007008e 0x54026801b006e 0xcf42c186a28037 0x135c25c879f0ad6)) (q (w 0x26ac200842906e6 0x27c1a98acd0bfa 0x166c00386f90136 0x54026801b0b8a) (w 0x542e380328037 0x171400d8037009a 0x6e00a804d0042 0x6c00a8bcb0071)))) (q (q (q (w 0x16ba010c01b0db2 0x112445486dd1656 0x166c00a8acd0bfa 0x6e010801b009a) (w 0x1c6438886df0121 0x17f431b4021800e 0x1c342a680210662 0x1b1c0038abb000e)) (q (w 0x6c0118acd0036 0x26c03a4015802a 0xf6c19287e7147e 0x13a404480e68037) (w 0x5ec2228443009e 0x4dc0088ad70b7e 0x4606480b501ee 0x17fa010c2cb198d))) (q (q (w 0xc92011c0150022 0x5ea019c04b0336 0x2ec07e818d009e 0x32401cc2a9055e) (w 0x13604d80d7008f 0x4c202ccc3b026d 0x8e00a80070046 0x3423c833901b1)) (q (w 0xac409b405d8f02 0x5402c800680cf 0x75427385ea80b3 0x112434f8445059a) (w 0x1ae3b28569089a 0x113403580af0d3d 0x290c02287650ad2 0x1d2c3758765065e)))))) (q (q (q (q (q (w 0x1112022c0070452 0x117c0ea80af09ce 0x1ac0d9869e80d7 0x8a402282b10bd6) (w 0x1bac3b28007044e 0x1c65980970e96 0x93403640458eca 0x1be4081869f004e)) (q (w 0x114018820f072a 0x1d943d780071966 0x1743bc874b0dd6 0x1d943758e050e96) (w 0x1c659801500b2 0x6e415f40278046 0xc1c352815716be 0x29e43db8b71060a))) (q (q (w 0xd7436e80211552 0x1ebc659828919ba 0x8c36686d10d86 0x9c36c8015045a) (w 0x9c03f84d9000e 0x1c65980230f5e 0xcba011c5fd0043 0x89c11481b31486)) (q (w 0x70c10a4027805e 0x274310824d030e 0x12c1928229005e 0x22cc20084d2805f) (w 0x18ca018c0390496 0x16600380458b8a 0x1762c283050bc5 0x12c192804d023d)))) (q (q (q (w 0xccc05f404d800e 0x3c1b2875d08ca 0x184430980a30002 0x8a41138b031062) (w 0x1db437784d9005e 0x1c144854d0efa 0x12140b18c808003 0x42c283050bc6)) (q (w 0x6003804b023e 0x104000854d0065 0x1642f38593009a 0x600380150046) (w 0x1be4007c209062d 0x19c145402f8b8a 0xc6c17c813c8067 0x1c380802f01ae))) (q (q (w 0x5400080230362 0xc6018874e805f 0x44c0bd82c90d29 0x5c22d812d013a) (w 0x1d0402e80db1606 0xe4018803f1c1a 0x1714371874301ae 0x1c11586790136)) (q (w 0xc4007811e8063 0xcc2e28701000e 0x840008023005e 0x303c198400f802a) (w 0x8c3808007001e 0x1bdc19840018002 0x1c0118001193e 0x2f2c011820a8003))))) (q (q (q (q (w 0x1c00086cd0a9a 0x1c02286cc801f 0x400786d50b32 0x542fe80108003) (w 0x3e00a80070262 0x2b345618b6f026d 0x54000800f0946 0x4c4003400f8bfa)) (q (w 0x3e00780150023 0x3240a440218bfe 0xb5a017c0070047 0x1fbc09b8a2501fa) (w 0x46c56640318192 0x5437a85170b26 0x3c2838001001e 0xce00a80010546))) (q (q (w 0x2b345b9833d0061 0x54010800f06a6 0x4600a80110002 0x2b0c56685831591) (w 0x442518bdb0efa 0x151c2f7800f0002 0x600980070066 0x17a007c05b025d)) (q (w 0x40038af70b8a 0x2c461d82a88023 0x400380c901aa 0x16c07440118022) (w 0x4c00840158276 0x85a010c5fd0023 0x640c98ddb0666 0x624018caf3138a)))) (q (q (q (w 0x12842178ac48067 0xc60188163118e 0x2cc01880dd1255 0x16c00c8033098a) (w 0x440598133002a 0x6600380010042 0x2c40938b850285 0x400380c9027a)) (q (w 0x17f425b40198032 0x860088019005a 0x1c25183730f11 0x200cc0190042) (w 0x13c01540218162 0x1c01180c90176 0x6600080850032 0x8e38680150051))) (q (q (w 0x1c01180b7008d 0x404280010bfa 0x15340088c9f181e 0x2ea011c0070032) (w 0x103404585a90a3a 0x1c1b983531356 0x1ae40ac82ee8053 0xae42c18a570b5e)) (q (w 0xa43aa87150eee 0x17f401680b301f2 0x152c2f780110002 0xa601180070032) (w 0xa4251837317b5 0x660118019000e 0x5ec0bc89c10075 0xb405d8b85009e))))))) (w 0x842fe80c9027a 0xbc00c80230022 0x118032 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1294451),(1,103366442541170),(2,292188307457485764812016443414),(3,46),(4,64878770085935),(5,129207314800754),(6,272377033559373145159623761934),(7,7600779221730224898095),(8,10335707168),(9,33),(10,113260369223727),(11,1277980),(13,508950191756541983),(14,128658296488054),(15,8486321996116703756335),(18,35665377961692736818167823),(19,30226060296631598023180313),(26,5571448165806331281439),(32,43432857034774),(33,1080992568866193526),(36,4501419935183594061847),(41,128656685875318),(42,1117019163707293726),(43,1466482),(48,14698127515),(49,8855419053361263460384),(50,8523382164179311132703),(52,14698143899),(62,10671595675),(66,1302683),(72,34155843964615892427595790),(73,302093641566587840894637662240),(76,10671571058),(83,127007485796367),(96,10671489057),(98,4462667441652123926058495919726737),(101,9150620975343839592478),(103,1058462474557808839),(125,41210936160199455351396705961651732511),(129,355810211233259546),(142,124257230577778),(143,17594266632206),(148,16107061360),(149,129208119713906),(157,10671562897),(159,103366375219314),(163,103364831731869),(180,12281856078),(183,100615649935474),(184,1851506),(185,15168397426),(192,120406858940439),(193,596757828733844568576121626639),(202,1269793),(203,8080493626495295438958),(210,36876702119279263941517344),(213,1053966565538414702),(218,136347428249630),(221,1794250),(227,128650780229742),(233,294662978610349518316584165390),(249,85214298890254),(256,954876934147416206),(290,927827291051507744),(307,12282388594),(310,116562125750425),(315,136903493304434),(318,136354072584312),(319,120408737988662),(322,1117012564556595289),(325,3758489632),(333,127007485296672),(334,531455546046595094),(335,1040451924339040370),(336,711631420736790558),(359,8670789456645277466654),(360,1085494518622142578),(366,128653062004760),(368,14497235097),(394,136904701501582),(395,8188248174),(400,8671010159969080066095),(402,355810211233259542),(406,12684566553),(407,4026990624),(409,3758358557),(414,14564294809),(416,131956831281199),(421,131957099716655),(429,128656685883470),(431,120407194812530),(433,33549720847840844401811478),(457,128657558790258),(481,126457662873714),(508,132505379938449),(517,14295916658),(519,132506587676791),(522,14698569842),(524,1728626),(534,127007485288480),(536,16711885004),(537,14496743538),(538,8120664089),(544,1116979579207753758),(552,35968457966823234995486751),(570,932357283320610930),(571,134154512908402),(574,120960977158258),(580,129208120270962),(589,1117014217716859030),(600,129208120205426),(609,15705358563),(612,1053962171786944566),(636,30238650343438),(647,119860592861262),(662,1745049),(664,1917051),(668,35968457975834282608156703),(684,1245217),(686,7919722543),(698,127003660345458),(699,120406859235442),(720,545000982028189728),(721,55009482455701102111481881),(723,4501550540121604096031),(765,127007485771890),(783,1053929182142521374),(788,15704973435),(793,67078128787503),(813,1080949676234367008),(817,1058459725644046478),(820,481935193209561105),(822,120411019985010),(827,7919747163),(833,542281209981985928487714938894),(888,136904701501644),(892,17594266599438),(930,78618772627481),(952,1053968768856678506),(961,1058472920119394418),(970,30789479956497),(988,1058466873409683663),(1014,136354878374007),(1017,117108257243250),(1024,1053962173465305238),(1038,1058445978594369566),(1041,1053962723153625202),(1046,1117005969500332110),(1052,1116992773750186014),(1055,720925),(1075,78617229123606),(1083,25840603807761),(1098,8486484158688973414439),(1138,66524144861216),(1146,67078129066031),(1161,508936997617008665),(1191,4169459582458443063310),(1202,1103448437078818872),(1207,1080977172481056822),(1214,6715263390866586460175),(1215,508936997617000473),(1221,9150404794860983148576),(1230,481935193209561117),(1237,127007687565462),(1242,1116979579207491614),(1245,7969669046863015927882),(1260,247715573772001294),(1264,14497235123),(1270,35969712453510486592585759),(1271,1085496717980852429),(1275,1035947773277429850),(1292,14161477815),(1325,1116993324847669278),(1329,15704932475),(1340,62126433886240),(1356,128655075270710),(1373,7600878300365559554063),(1382,15503917263),(1394,1117006520397512823),(1396,66526560649241),(1398,14094090329),(1401,136351656902713),(1403,12215115830),(1455,62126165450784),(1464,119857371389982),(1465,1085496716705767622),(1502,136899801776158),(1508,1040418382992457758),(1515,8486430115490425069607),(1522,535958595448340503),(1543,128656685785135),(1579,119858982248502),(1587,8043600154838469697559),(1589,121503618818080),(1593,544997681010171936),(1597,15705260155),(1598,1116992773615460380),(1602,981884780230918176),(1615,126457662529583),(1620,981868287556321304),(1629,1117021362663121002),(1645,10470162465),(1652,1117005969499996217),(1653,32988570443808),(1662,1117012566570098778),(1668,128653464657950),(1673,1035927979517992976),(1678,119856432111632),(1679,126458467934310),(1681,10604445729),(1682,1117024661198004336),(1683,1035927980054863896),(1684,4169446095851635728398),(1698,62128514523168),(1727,8855419053359652667422),(1747,1080990366620901488),(1751,85771571142672),(1789,1035941176207663182),(1793,62266395009605503776317472),(1797,119857371635742),(1800,614090803668783572938941390880),(1814,8375353290849712988198),(1823,119856968982552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4600880850001 0x4400380150ab1 0x14406040158002 0x660ca8135025e) (w 0x60008011002a 0xcba008c3870375 0x5c200ac7951b5e 0x2d7c00340218912)) (q (w 0x26c06b816e8047 0x5a40038325023e 0x5a4003804b0002 0xadc38640298002) (w 0x4010402b8d2a 0x4a469180228043 0x1054341402d8002 0xbc2e48c66805f))) (q (q (w 0x1c02580010082 0x1c544b781d2805f 0x12c01783170a72 0x4094822d193e) (w 0x1b1a015c02b000e 0xb4015868b056e 0x1a22015cd230042 0x15dc2248061107e)) (q (w 0x27c18b8e3f0cda 0x319a016c09b0002 0xb4347827f0b46 0x103c00383250002) (w 0xa72016c007193e 0x1c345eb8dfb013e 0xb6003802d0d2a 0x1c36886c3004d)))) (q (q (q (w 0xb434586cd0516 0xb671f8316804f 0xac01385fd15e5 0x2862013c0211a46) (w 0x99c2448783023a 0x17f402a402b8002 0x8e01580230db2 0x1b62017cb5f0251)) (q (w 0xc2fe82f914f2 0xa401182b1136a 0x9c00380011a46 0x92c01a827e8047) (w 0xadc5318c7b0aea 0x418b8a9905ba 0xc5a013c007181e 0x34a4387403186b6))) (q (q (w 0x27b438b827f12de 0x1c02580010252 0x165c27c86a28067 0x2ba438740358096) (w 0xd4347827f0e3a 0x1c00080330bfa 0x244c0944033804e 0x1a546918001000e)) (q (w 0xcc41685fd0e1a 0x9e6918023004e 0xc9404f82dd062d 0x168c3874033800e) (w 0x4019868f04fe 0xd604f83248067 0x122c1bd80490649 0x349c01a827f13ee))))) (q (q (q (q (w 0x1c01985e70ee2 0x37ec01840338002 0x1c0118c0f0066 0x187a013c0271a46) (w 0x8e01380070046 0x4017c02f000d 0x8c41c85fd0063 0x1a2c36382b71a46)) (q (w 0x348c0148023804e 0xac417c8002804f 0x1c094803114f2 0x4fa018c5fd0002) (w 0x110441f86a5065a 0x1a2c00080310dba 0x8e0118d23004e 0xbe4184813f0d49))) (q (q (w 0xc6034835e804f 0xce0348c6b08f9 0xca01ac0010961 0x2d7a019c0130002) (w 0xadc03140398026 0x351434b403b8026 0x1c01980390076 0x8c00081290026)) (q (w 0x409480131c06 0x16ba019c5fd000e 0x1d7414284350bb2 0x2bdc0da8e3f0b92) (w 0x6d401883170232 0xc608c800115ee 0x1c018812b193d 0x20c2ba40318002)))) (q (q (q (w 0x208a01cc00114c6 0xe418b403b80d2 0x303c08c8af7036a 0x8c0198af30062) (w 0xec63d4039800e 0x1c60787ed062e 0x8c01c80010062 0x196a018c03315e6)) (q (w 0x5bc154807d0562 0xc40008267000e 0xc401180b10046 0xccc00b40338ab2) (w 0x2dc52d816f00fa 0x17f400082670232 0x156401880330046 0xf3c06783d0802f))) (q (q (w 0x5a4579802e8047 0xbe00080170766 0x32a2018c001038d 0x4378829f09f2) (w 0x2b342248315006e 0xa7c1d98169190a 0x2b3422480010de2 0x1a2c48986c68067)) (q (w 0x5a400381290066 0x17f400080170766 0xe615083168067 0x5ca01dc011002d) (w 0xec01fc4c30002 0x1434d40418066 0x116000800712fe 0x114004c0090e1d)))))) (q (q (q (q (q (w 0x278413b4045800e 0x198c21882010816 0x21dc01b867f008f 0x349c003859d09f2) (w 0x12600083b302d2 0x1be43398037008d 0x5a4003804d90ee 0x25f2027c0010766)) (q (w 0x5a40038037008e 0x13a023c0010766 0xecc0b480450092 0x27c01640458002) (w 0x1c440238090805b 0x114003802d0dbe 0xb600083b302d2 0x1b7c38880470019))) (q (q (w 0x1140168d27013e 0x5c02083b302d2 0xd040008129045a 0x23d2006c0070066) (w 0x4a4006881d1c16 0x400b83b302d2 0x1a006c0070082 0x4049402d9226)) (q (w 0x27dc01687110a56 0x5a402187711a4e 0x31ec00080170766 0x167c0008129001a) (w 0x362fe80410066 0x5a400383210061 0xb600080170766 0xba018c00100c9)))) (q (q (q (w 0x1d141e8402f801a 0x165c351868707ea 0xfd443383d08067 0x21dc01780330ce6) (w 0xecc0b4800715ca 0xbe00b800d0002 0x26ac400840b08c5 0x2b34018802f0136)) (q (w 0x5a400680070642 0xbe00b80010766 0x1a7438b818313b1 0xecc0b4832106a6) (w 0x3ec00385470002 0xbc01685e90a82 0xecc0b4800d000e 0x1572016c001002e))) (q (q (w 0x1c0168bc91072 0x5c1d98169001a 0x1468f402d8002 0xecc0b487ed000e) (w 0x5a43f683170002 0x1c3a017c0010766 0xec01780338cee 0x5a4006802d0fda)) (q (w 0xee00080170766 0x26c20a849b0f71 0x10433b8c668083 0x3401687ed0076) (w 0x400b83b302d2 0xec26181aa8077 0x5a4006802d0fda 0xee00080170766))))) (q (q (q (q (w 0x1c5434d809f06c5 0xb4003803b0a96 0x400b83b302d2 0x401c80068077) (w 0x34240088e0a8073 0xb43f6803b0072 0x5c1d98169001a 0x72006cd230002)) (q (w 0x404c401198f6 0xf0a006c00d010a 0xd400bc00d0002 0xc5a005c0010016) (w 0x6e003801b0a1e 0xd0400d89ed1bf5 0x18c0008129000e 0x253c003401b9afe))) (q (q (w 0x11d404d8004803b 0xdc01e8d1d0cc6 0x1c44a8d1f003a 0xd0418b800d0002) (w 0xcc0008129000e 0x841a0800b0036 0x15c13b4005800e 0xf4689866304da)) (q (w 0x400686f9006e 0xa445af401d800e 0x766d38007003a 0xb600380010099) (w 0x74016809b0865 0x34002845f0036 0x1601080010016 0xd040028e0b059d)))) (q (q (q (w 0x1600580070042 0xc5a00dc0010251 0x1fb40038c7304fa 0x1c00480070682) (w 0x14010801b0fda 0xa46bf40058016 0x400281690766 0x262fe80058016)) (q (w 0x38b200bc021002d 0x11d44f78b730692 0x34003802f0136 0x315c68f85e90002) (w 0x6e3f68007112a 0xdc1fa852d0045 0x3443b86f90cfe 0x259200ec0070a96))) (q (q (w 0x15c20c847715da 0x1ddc15c801d0136 0x400383170a96 0x2c003801b003e) (w 0x2401087ed000a 0x207401c4009802e 0x2600580091c16 0x382c06540178052)) (q (w 0x17f42a6802b002e 0x2c002800902d2 0xb82002c001000e 0x26000800d0832) (w 0x22002c0130009 0x1be2004c00d08be 0x27b4416400b97ca 0x14c418b8d250062))))))) (q (q (q (q (q (w 0x2a00bc0070696 0x27b4116882d014e 0x5c70883171a4a 0x1c1a58009001a) (w 0x413f400b800a 0x2a42fd40178016 0x25bc00680010037 0x1c6400b84c9034a)) (q (w 0xd2c004800b0e3a 0x2392005c005000e 0x1be43a78ce9004a 0x7cc0c04017864a) (w 0x11240818244803b 0x60433680d700c2 0x2400080170136 0x741924017800e))) (q (q (w 0x1c00b882d0096 0xcf200bc0010012 0x400b8acd053e 0x151c0cb4017801a) (w 0x5c38b871d1532 0x240028001000e 0x5c63d8052802f 0x4006801b000a)) (q (w 0xfe4062833c8037 0xc9404d87f31376 0x894360868701ae 0xdec4ce8669023e) (w 0x4003804b08a2 0x762458597001a 0x122c00e829b1059 0xb4400d8cbb19fa)))) (q (q (q (w 0x31ec00580010012 0x44200dc005002e 0x19cc06b815f011e 0x2aec3868669023e) (w 0xb44216800d000e 0xc24355870f0002 0x1c3c24585a705f2 0x31ec00d87170e3a)) (q (w 0x24002800b002e 0x5e002803f0017 0x2c3f680050021 0xe2005c0170012) (w 0x1436381b51a12 0xe4a005c0090016 0xa400540118002 0x33ac1168bbc802f))) (q (q (w 0xb3400182f9000e 0x5a2001c001001a 0x431480070c66 0x6c01385a08037) (w 0xc36e801116e2 0x14000800b002e 0x5640a340038026 0xc09d800c800b)) (q (w 0x2600485fe8017 0x31f2002c0050019 0xbe400280150612 0xc00385fd1316) (w 0x3a002c00b0012 0x336c09a801900fa 0xc003800b000a 0x2ac042816e800b))))) (q (w 0x340008003000a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h32 h48 h62 h67 h69 h73 h95 h96 h107 h112 h126 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1132,Z2064,Z3317⟩,⟨(R u73 (R u65 Z443 65) 73),(R u82 Z1331 82),(R Z2327 u125 125),Z3913⟩,⟨Z701,(R u62 (R u32 Z1504 32) 62),Z2680,Z4029⟩,⟨Z926,Z1880,Z2965,Z4163⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),Z3506⟩,⟨Z529,Z1369,(R (R Z2381 u112 112) u126 126),Z3937⟩,⟨(R Z749 u143 143),(R u63 Z1571 63),(R (R Z2748 u119 119) u125 125),Z4053⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),Z3075,(R u18 Z985 18)⟩⟩,⟨⟨Z310,Z1215,(R (R u107 Z2218 107) u111 111),Z3670⟩,⟨Z598,(R u32 Z1413 32),Z2525,Z3959⟩,⟨(R u32 Z785 32),(R u98 Z1736 98),(R u63 Z2815 63),Z4104⟩,⟨Z1038,(R Z1982 u167 167),Z3117,Z1038⟩⟩,⟨⟨Z353,(R u73 Z1271 73),Z2269,Z3824⟩,⟨Z633,(R Z1470 u157 157),(R Z2620 u179 179),Z3985⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1814 34),Z2904,Z4142⟩,⟨(R u18 Z1087 18),(R u48 Z2025 48),(R (R (R u62 Z3199 62) u64 64) u190 190),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1139,(R u107 Z2091 107),Z3325⟩,⟨(R u73 (R u65 Z450 65) 73),Z1341,(R u48 Z2331 48),Z3918⟩,⟨Z716,(R u62 (R u32 Z1516 32) 62),Z2697,Z4034⟩,⟨Z948,(R (R Z1900 u69 69) u97 97),Z2994,Z948⟩⟩,⟨⟨Z262,(R u32 Z1187 32),(R u98 Z2145 98),Z3546⟩,⟨(R u107 (R u73 Z542 73) 107),(R (R Z1390 u95 95) u123 123),(R u63 Z2396 63),Z3943⟩,⟨(R Z771 u95 95),(R u32 Z1617 32),Z2753,Z4059⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),Z3091,(R u82 Z1000 82)⟩⟩,⟨⟨Z318,(R Z1234 u96 96),Z2223,Z3706⟩,⟨Z610,Z1428,(R u34 (R u18 Z2551 18) 34),Z3965⟩,⟨(R u48 Z790 48),Z1746,(R u63 Z2823 63),Z4109⟩,⟨Z1048,Z1988,(R u63 (R u62 Z3127 62) 63),Z1048⟩⟩,⟨⟨Z385,(R u73 Z1280 73),Z2285,Z3868⟩,⟨Z647,Z1479,Z2636,Z4007⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),Z2932,Z4147⟩,⟨(R u82 Z1103 82),(R u48 Z2031 48),(R u63 Z3238 63),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),(R Z1153 u151 151),(R u73 Z2097 73),Z3428⟩,⟨(R u73 Z489 73),Z1351,(R u62 (R u48 Z2341 48) 62),Z3924⟩,⟨Z720,(R (R Z1550 u96 96) u126 126),(R Z2722 u181 181),Z4042⟩,⟨(R (R Z964 u67 67) u81 81),Z1905,(R Z3017 u126 126),(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u32 Z1197 32),(R u98 Z2157 98),Z3582⟩,⟨(R u73 Z550 73),Z1394,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3949⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2783,Z4063⟩,⟨(R u82 Z1010 82),Z1955,(R (R Z3096 u64 64) u188 188),(R u82 Z1010 82)⟩⟩,⟨⟨Z335,Z1248,(R u48 Z2241 48),Z3773⟩,⟨Z614,Z1440,(R u98 (R u82 Z2577 82) 98),Z3973⟩,⟨(R u32 Z794 32),(R u107 Z1780 107),Z2859,Z4125⟩,⟨Z1064,(R (R Z2009 u111 111) u119 119),(R u63 Z3137 63),Z1064⟩⟩,⟨⟨Z401,(R u18 Z1302 18),(R Z2302 u173 173),Z3900⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z4017⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),(R Z2938 u185 185),Z4153⟩,⟨(R u82 Z1113 82),Z2043,(R u63 Z3242 63),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1161,(R u107 (R u73 Z2106 73) 107),Z3491⟩,⟨(R Z511 u66 66),(R Z1363 u155 155),Z2364,Z3933⟩,⟨Z724,(R u63 (R u32 Z1562 32) 63),Z2733,Z4046⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),(R u63 Z3029 63),(R u18 Z972 18)⟩⟩,⟨⟨Z302,Z1205,(R u107 Z2198 107),Z3635⟩,⟨(R Z588 u140 140),(R u32 Z1401 32),Z2488,Z3955⟩,⟨(R u32 Z780 32),(R u34 (R u1 Z1668 1) 34),(R Z2805 u126 126),Z4093⟩,⟨Z1023,Z1962,Z3113,Z1023⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u73 Z1264 73),(R u107 Z2253 107),Z3813⟩,⟨Z621,Z1447,Z2594,Z3977⟩,⟨Z804,(R u34 Z1801 34),(R u128 Z2896 128),Z4129⟩,⟨(R (R Z1075 u69 69) u81 81),(R u48 Z2016 48),(R u62 Z3184 62),(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3906⟩,⟨(R u73 Z663 73),Z1500,Z2670,Z4024⟩,⟨(R u82 Z914 82),Z1854,(R (R Z2959 u123 123) u125 125),Z4158⟩,⟨(R u82 Z1121 82),Z2056,(R u63 Z3246 63),(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1133,Z2070,Z3318⟩,⟨(R u73 (R u65 Z446 65) 73),(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3914⟩,⟨Z707,(R u62 Z1510 62),Z2681,Z4030⟩,⟨Z934,Z1881,(R u62 Z2966 62),Z4165⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),Z3521⟩,⟨(R (R Z536 u9 9) u43 43),Z1375,(R u63 (R u48 Z2385 48) 63),Z3938⟩,⟨Z751,(R u63 Z1572 63),(R Z2749 u119 119),Z4055⟩,⟨(R u82 Z997 82),(R u98 Z1938 98),Z3081,(R u82 Z997 82)⟩⟩,⟨⟨Z314,Z1218,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3691⟩,⟨Z604,Z1418,(R (R Z2537 u81 81) u97 97),Z3961⟩,⟨(R u48 Z786 48),(R u98 Z1739 98),(R u63 Z2817 63),Z4106⟩,⟨Z1039,(R Z1983 u167 167),(R Z3121 u123 123),Z1039⟩⟩,⟨⟨Z362,(R u73 Z1273 73),(R Z2275 u112 112),Z3848⟩,⟨Z634,(R Z1471 u157 157),Z2623,Z3993⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1826 98),(R Z2908 u119 119),Z4144⟩,⟨(R u18 Z1088 18),(R u48 Z2026 48),(R (R (R u62 Z3200 62) u64 64) u190 190),(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1141,(R u107 Z2093 107),Z3327⟩,⟨(R u73 (R u65 Z452 65) 73),Z1344,(R u62 (R u48 Z2332 48) 62),Z3919⟩,⟨Z717,Z1532,Z2699,Z4036⟩,⟨Z950,(R (R Z1901 u69 69) u97 97),Z2995,Z950⟩⟩,⟨⟨Z287,(R u32 Z1190 32),(R u98 Z2148 98),Z3553⟩,⟨Z544,(R Z1391 u123 123),(R u63 Z2398 63),Z3944⟩,⟨(R Z772 u111 111),(R u32 Z1618 32),(R u62 Z2755 62),Z4060⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),(R (R Z3092 u64 64) u188 188),(R u82 Z1007 82)⟩⟩,⟨⟨Z320,Z1235,(R u48 Z2235 48),Z3726⟩,⟨Z611,Z1429,(R u34 (R u18 Z2557 18) 34),Z3967⟩,⟨(R u32 Z791 32),Z1765,(R u63 Z2824 63),Z4110⟩,⟨Z1051,Z1997,(R u63 (R u62 Z3128 62) 63),Z1051⟩⟩,⟨⟨Z386,Z1288,(R Z2297 u173 173),Z3895⟩,⟨Z648,Z1481,(R (R Z2641 u119 119) u123 123),Z4009⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),(R Z2933 u185 185),Z4148⟩,⟨(R u82 Z1107 82),Z2034,(R u63 Z3239 63),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z184,(R Z1154 u151 151),(R u73 Z2100 73),Z3447⟩,⟨(R u73 Z491 73),Z1355,(R u62 (R u48 Z2343 48) 62),Z3926⟩,⟨Z721,(R (R Z1552 u96 96) u126 126),(R Z2724 u181 181),Z4043⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1906 34),(R u63 Z3019 63),(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u32 Z1199 32),(R u98 Z2158 98),Z3613⟩,⟨(R u107 (R u73 Z551 73) 107),(R u32 Z1395 32),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3951⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R u32 Z1631 32) u64 64) u160 160),Z2789,Z4079⟩,⟨(R u82 Z1011 82),Z1958,(R u128 Z3109 128),(R u82 Z1011 82)⟩⟩,⟨⟨Z336,(R Z1259 u9 9),(R u48 Z2242 48),Z3774⟩,⟨Z615,(R Z1443 u96 96),(R u98 (R u82 Z2583 82) 98),Z3974⟩,⟨(R u48 Z795 48),(R u107 Z1789 107),Z2863,Z4126⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2010 u111 111) u119 119),(R u63 Z3138 63),(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z402,(R u18 Z1306 18),Z2307,Z3901⟩,⟨(R u73 Z656 73),(R (R Z1496 u95 95) u125 125),Z2647,Z4018⟩,⟨(R u82 Z909 82),(R u98 Z1840 98),Z2946,Z4154⟩,⟨(R u82 Z1115 82),Z2044,(R u63 Z3243 63),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1167,(R u73 Z2109 73),Z3495⟩,⟨Z512,(R Z1364 u155 155),(R (R Z2376 u112 112) u126 126),Z3934⟩,⟨Z735,(R u63 (R u32 Z1563 32) 63),Z2736,Z4047⟩,⟨(R u18 Z974 18),(R u34 Z1918 34),(R u63 Z3031 63),(R u18 Z974 18)⟩⟩,⟨⟨Z307,Z1211,(R u107 Z2205 107),Z3637⟩,⟨(R Z590 u140 140),Z1404,Z2499,Z3956⟩,⟨(R u48 Z781 48),(R u34 (R u1 Z1669 1) 34),(R u63 Z2808 63),Z4095⟩,⟨Z1025,Z1968,(R u128 Z3114 128),Z1025⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1265,(R u107 Z2257 107),Z3816⟩,⟨Z622,Z1455,Z2614,Z3978⟩,⟨Z805,(R u34 Z1810 34),(R u128 Z2900 128),Z4130⟩,⟨(R u18 Z1077 18),(R u48 Z2019 48),(R u62 Z3187 62),(R u18 Z1077 18)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u82 Z1325 82),(R Z2324 u111 111),Z3908⟩,⟨Z671,(R u32 Z1501 32),Z2673,Z4026⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1866,(R (R Z2960 u123 123) u125 125),Z4159⟩,⟨Z1126,(R Z2058 u112 112),(R (R (R u63 Z3247 63) u64 64) u191 191),Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1135,(R (R Z2086 u9 9) u43 43),Z3321⟩,⟨(R u73 (R u65 Z447 65) 73),(R u82 Z1334 82),Z2329,Z3915⟩,⟨Z709,(R u62 (R u32 Z1513 32) 62),Z2682,Z4031⟩,⟨Z935,Z1886,(R u62 Z2972 62),Z935⟩⟩,⟨⟨(R u1 Z211 1),Z1182,(R u34 Z2132 34),Z3524⟩,⟨(R u73 Z539 73),(R Z1388 u95 95),(R u63 (R u48 Z2390 48) 63),Z3940⟩,⟨Z752,(R u63 Z1573 63),(R (R Z2750 u119 119) u125 125),Z4057⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),Z3085,(R u82 Z998 82)⟩⟩,⟨⟨Z315,Z1224,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3703⟩,⟨Z606,Z1423,(R (R Z2538 u81 81) u97 97),Z3963⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1740 98),(R u63 Z2820 63),Z4107⟩,⟨Z1044,(R Z1984 u167 167),(R u63 (R u62 Z3125 62) 63),Z1044⟩⟩,⟨⟨Z380,Z1274,Z2276,Z3854⟩,⟨(R Z643 u9 9),(R Z1473 u157 157),Z2624,Z3997⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2912,Z4145⟩,⟨(R u18 Z1089 18),(R u48 Z2028 48),(R (R (R u62 Z3201 62) u64 64) u190 190),(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1148,(R u107 (R u73 Z2094 73) 107),Z3328⟩,⟨(R u73 Z455 73),Z1349,(R u48 Z2333 48),Z3922⟩,⟨Z718,Z1534,Z2700,Z4038⟩,⟨Z952,(R (R Z1903 u69 69) u97 97),Z3001,Z952⟩⟩,⟨⟨Z288,(R u32 Z1191 32),(R u98 Z2151 98),Z3560⟩,⟨(R u107 Z545 107),(R (R Z1392 u95 95) u123 123),(R u63 Z2402 63),Z3945⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R u32 Z1628 32) u64 64) u160 160),Z2776,Z4061⟩,⟨(R u82 Z1008 82),(R u98 Z1949 98),(R (R Z3093 u64 64) u188 188),(R u82 Z1008 82)⟩⟩,⟨⟨Z323,Z1236,(R u48 Z2236 48),Z3756⟩,⟨Z612,Z1430,(R u34 (R u18 Z2560 18) 34),Z3969⟩,⟨(R u48 Z792 48),(R u107 Z1777 107),(R u63 Z2826 63),Z4111⟩,⟨Z1053,(R (R Z2005 u111 111) u119 119),(R u63 Z3135 63),Z1053⟩⟩,⟨⟨Z395,(R u18 Z1290 18),(R Z2299 u173 173),Z3896⟩,⟨(R u73 Z650 73),Z1490,(R (R Z2642 u119 119) u123 123),Z4011⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),(R Z2934 u185 185),Z4149⟩,⟨(R u82 Z1108 82),Z2040,(R u63 Z3240 63),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨Z185,(R Z1155 u151 151),(R u107 Z2102 107),Z3488⟩,⟨Z497,Z1356,(R u62 (R u48 Z2345 48) 62),Z3928⟩,⟨Z722,(R u63 (R u32 Z1557 32) 63),(R Z2726 u181 181),Z4044⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1910 34),(R u63 Z3023 63),(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u32 Z1200 32),(R u98 Z2160 98),Z3632⟩,⟨(R u107 (R u73 Z554 73) 107),(R u32 Z1399 32),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3953⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),Z2795,Z4083⟩,⟨(R u82 Z1012 82),Z1959,(R u128 Z3110 128),(R u82 Z1012 82)⟩⟩,⟨⟨Z346,(R Z1260 u9 9),(R Z2247 u43 43),Z3794⟩,⟨Z617,(R Z1445 u96 96),(R u98 (R u82 Z2586 82) 98),Z3975⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z1795 u67 67) u97 97),Z2869,Z4127⟩,⟨(R (R Z1072 u69 69) u81 81),Z2011,(R u63 Z3139 63),(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z403,(R u82 Z1316 82),Z2311,Z3902⟩,⟨(R u73 Z657 73),(R (R Z1497 u95 95) u125 125),Z2652,Z4020⟩,⟨(R u82 Z910 82),Z1850,Z2948,Z4155⟩,⟨(R u82 Z1119 82),Z2047,(R u63 Z3244 63),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z1177 u95 95) u119 119),Z2117,Z3496⟩,⟨Z517,(R Z1366 u155 155),(R (R Z2378 u112 112) u126 126),Z3935⟩,⟨(R Z747 u143 143),(R u63 Z1566 63),Z2745,Z4048⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R u63 Z3036 63),(R u18 Z981 18)⟩⟩,⟨⟨Z308,Z1212,(R u107 Z2211 107),Z3639⟩,⟨Z594,(R u32 Z1406 32),Z2512,Z3957⟩,⟨(R u32 Z783 32),(R u34 (R Z1729 u2 2) 34),(R u63 Z2811 63),Z4097⟩,⟨Z1032,(R Z1979 u167 167),(R u128 Z3115 128),Z1032⟩⟩,⟨⟨(R Z350 u69 69),(R u73 Z1267 73),(R u107 Z2258 107),Z3820⟩,⟨Z628,Z1456,(R Z2615 u179 179),Z3979⟩,⟨Z808,(R u34 Z1811 34),(R u128 Z2902 128),Z4131⟩,⟨(R u18 Z1081 18),(R u48 Z2020 48),(R u62 Z3194 62),(R u18 Z1081 18)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u82 Z1328 82),(R (R Z2325 u111 111) u125 125),Z3911⟩,⟨(R Z694 u142 142),(R u32 Z1502 32),Z2678,Z4027⟩,⟨Z917,Z1867,(R (R Z2961 u123 123) u125 125),Z4160⟩,⟨Z1129,(R Z2059 u112 112),(R u128 (R u127 Z3295 127) 128),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1136,(R (R Z2088 u9 9) u43 43),Z3323⟩,⟨(R u73 (R u65 Z449 65) 73),Z1337,(R u48 Z2330 48),Z3916⟩,⟨Z713,(R u62 (R u32 Z1515 32) 62),Z2696,Z4032⟩,⟨Z941,Z1892,Z2989,Z941⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1184 32),(R u34 Z2135 34),Z3525⟩,⟨(R u73 Z541 73),(R (R Z1389 u95 95) u123 123),(R u63 (R u48 Z2392 48) 63),Z3941⟩,⟨Z755,(R u32 Z1607 32),(R (R Z2752 u119 119) u125 125),Z4058⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),Z3087,(R u82 Z999 82)⟩⟩,⟨⟨Z317,Z1227,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3704⟩,⟨Z607,Z1424,(R (R Z2539 u81 81) u97 97),Z3964⟩,⟨(R u32 Z789 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2821 63),Z4108⟩,⟨Z1046,Z1985,(R u63 (R u62 Z3126 62) 63),Z1046⟩⟩,⟨⟨Z384,(R u73 Z1277 73),Z2283,Z3866⟩,⟨(R u73 Z645 73),Z1478,Z2630,Z4005⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2916,Z4146⟩,⟨(R u18 Z1094 18),(R u48 Z2029 48),(R u63 Z3237 63),(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1151 u151 151),Z2096,Z3385⟩,⟨(R u73 Z486 73),Z1350,(R u62 Z2339 62),Z3923⟩,⟨Z719,(R (R Z1548 u96 96) u126 126),(R Z2721 u181 181),Z4040⟩,⟨Z961,(R (R Z1904 u69 69) u97 97),(R Z3016 u126 126),Z961⟩⟩,⟨⟨Z289,Z1192,(R u98 Z2154 98),Z3561⟩,⟨(R u107 Z548 107),(R (R Z1393 u95 95) u123 123),(R u48 Z2450 48),Z3947⟩,⟨(R (R Z774 u95 95) u111 111),(R (R (R u32 Z1629 32) u64 64) u160 160),Z2782,Z4062⟩,⟨(R u82 Z1009 82),(R u98 Z1950 98),(R (R Z3094 u64 64) u188 188),(R u82 Z1009 82)⟩⟩,⟨⟨Z334,Z1239,(R u48 Z2240 48),Z3765⟩,⟨Z613,Z1436,(R u34 (R u18 Z2561 18) 34),Z3971⟩,⟨(R u48 (R u32 Z793 32) 48),Z1778,Z2829,Z4112⟩,⟨Z1058,(R (R Z2008 u111 111) u119 119),(R u63 Z3136 63),Z1058⟩⟩,⟨⟨Z399,(R u18 Z1299 18),(R Z2300 u173 173),Z3897⟩,⟨(R u73 Z651 73),(R Z1494 u95 95),(R (R Z2645 u119 119) u123 123),Z4013⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),(R Z2935 u185 185),Z4150⟩,⟨(R u82 Z1109 82),Z2041,(R u63 Z3241 63),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1156,(R u107 (R u73 Z2103 73) 107),Z3489⟩,⟨Z498,(R Z1362 u155 155),Z2362,Z3930⟩,⟨Z723,(R u63 (R u32 Z1560 32) 63),Z2732,Z4045⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),(R u63 Z3025 63),(R u18 Z971 18)⟩⟩,⟨⟨Z300,(R u32 Z1202 32),(R u98 Z2163 98),Z3633⟩,⟨(R u107 Z557 107),(R u32 Z1400 32),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3954⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),(R Z2804 u126 126),Z4091⟩,⟨Z1021,Z1961,Z3112,Z1021⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1262,(R u107 Z2252 107),Z3799⟩,⟨Z618,(R Z1446 u96 96),(R u98 (R u82 Z2587 82) 98),Z3976⟩,⟨(R u48 (R u32 Z797 32) 48),Z1799,Z2875,Z4128⟩,⟨(R (R Z1074 u69 69) u81 81),(R u48 Z2013 48),(R u63 Z3140 63),(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z405,(R u82 Z1319 82),Z2320,Z3904⟩,⟨Z660,(R (R Z1499 u95 95) u125 125),Z2656,Z4022⟩,⟨(R u82 Z912 82),Z1852,Z2958,Z4156⟩,⟨(R u82 Z1120 82),Z2053,(R u63 Z3245 63),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),Z3498⟩,⟨Z518,(R Z1367 u155 155),(R (R Z2379 u112 112) u126 126),Z3936⟩,⟨(R Z748 u143 143),(R u63 Z1569 63),(R (R Z2747 u119 119) u125 125),Z4051⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),Z3071,(R u18 Z983 18)⟩⟩,⟨⟨Z309,Z1214,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3641⟩,⟨Z596,(R u32 Z1407 32),Z2513,Z3958⟩,⟨(R u48 Z784 48),(R u98 Z1735 98),(R u63 Z2814 63),Z4099⟩,⟨Z1037,(R Z1980 u167 167),(R u128 Z3116 128),Z1037⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1268,(R u107 Z2259 107),Z3823⟩,⟨Z632,(R Z1469 u157 157),(R Z2616 u179 179),Z3983⟩,⟨Z814,(R u34 Z1812 34),(R u128 Z2903 128),Z4141⟩,⟨(R u18 Z1082 18),Z2021,(R (R (R u62 Z3198 62) u64 64) u190 190),(R u18 Z1082 18)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3912⟩,⟨(R Z695 u142 142),(R u32 Z1503 32),Z2679,Z4028⟩,⟨Z922,Z1875,(R (R Z2964 u123 123) u125 125),Z4162⟩,⟨Z1130,(R Z2063 u112 112),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),Z1130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
