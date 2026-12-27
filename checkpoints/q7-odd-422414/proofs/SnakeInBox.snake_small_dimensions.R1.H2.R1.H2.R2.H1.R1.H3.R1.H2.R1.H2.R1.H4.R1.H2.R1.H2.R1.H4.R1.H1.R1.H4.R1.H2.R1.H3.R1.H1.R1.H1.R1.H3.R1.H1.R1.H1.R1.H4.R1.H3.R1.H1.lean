import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 101717107875993) (lf 127558852821190) (lf 128653464518686)) (node (lf 12282224791) (lf 47834058006599) (lf 134706483585203) (lf 12282224791)) (node (lf 88521357631633) (lf 114912858300559) (lf 3260709) (lf 88521357631633)) (node (lf 7583703081) (lf 118761685926038) (lf 3424615) (lf 7583703081))) (node (node (lf 95118293082253) (lf 103916399583387) (lf 59930564976683) (lf 131953878499386)) (node (lf 32437673615371) (lf 5973352521) (lf 138554908508340) (lf 32437673615371)) (node (lf 15503532199) (lf 114912858284177) (lf 3522871) (lf 15503532199)) (node (lf 1378164162030895155) (lf 12765570287955625000986) (lf 3391859) (lf 1378164162030895155))) (node (node (lf 7674566190327676371080) (lf 8389107757) (lf 62129722712109) (lf 7674566190327676371080)) (node (lf 103914654638229) (lf 50033081278475) (lf 16980484285) (lf 103914654638229)) (node (lf 15637749897) (lf 133605361361107) (lf 3342661) (lf 15637749897)) (node (lf 12416622771) (lf 139103053766869) (lf 3359103) (lf 12416622771))) (node (node (lf 117108525703317) (lf 4094107697) (lf 1135039063399170220) (lf 117108525703317)) (node (lf 86441664369572614550765582) (lf 6241787981) (lf 3350935) (lf 86441664369572614550765582)) (node (lf 12684992683) (lf 16443449557) (lf 3359067) (lf 12684992683)) (node (lf 828762948696850582) (lf 6375989279) (lf 117657945423896) (lf 828762948696850582)))) (node (node (node (lf 2617434119) (lf 101716906541208) (lf 1908841) (lf 102266795671606)) (node (lf 1253401) (lf 47834057990151) (lf 133605831098546) (lf 1253401)) (node (lf 88521156264080) (lf 114363102478478) (lf 3211559) (lf 88521156264080)) (node (lf 16174686381) (lf 1777753) (lf 3391851) (lf 16174686381))) (node (node (lf 17043571204107) (lf 103366643761306) (lf 1630362445917274154) (lf 119861129461846)) (node (lf 102815008792731) (lf 14564270279) (lf 206715971502136) (lf 102815008792731)) (node (lf 1384489) (lf 1080978823360118984) (lf 3522875) (lf 1384489)) (node (lf 12550840499) (lf 120960977617098) (lf 3277173) (lf 12550840499))) (node (node (lf 1269909) (lf 103916399599773) (lf 68727060930605) (lf 1269909)) (node (lf 8117288054694580748428) (lf 12175328519691929477130) (lf 778303) (lf 8117288054694580748428)) (node (lf 58827831861259) (lf 16309215443) (lf 3440975) (lf 58827831861259)) (node (lf 16443187381) (lf 139103053766813) (lf 3473791) (lf 16443187381))) (node (node (lf 47830836387863) (lf 1441185969646010416) (lf 1657386792527921200) (lf 47830836387863)) (node (lf 87971601793166) (lf 14832738507) (lf 3547567) (lf 87971601793166)) (node (lf 15906349229) (lf 1761367) (lf 3539291) (lf 15906349229)) (node (lf 100617260679318) (lf 194621209395299) (lf 100066027552796) (lf 100617260679318)))) (node (node (node (lf 109962438246537) (lf 33539064422427) (lf 7584161865) (lf 1490998)) (node (lf 7969714099905612644488) (lf 127007486189767) (lf 7852679221) (lf 7969714099905612644488)) (node (lf 1482925) (lf 62127843434573) (lf 3162419) (lf 1482925)) (node (lf 132503030833297) (lf 5973286937) (lf 3178861) (lf 132503030833297))) (node (node (lf 9961593089371192508422) (lf 4094124077) (lf 129758144512202) (lf 131956025983066)) (node (lf 120409073885339) (lf 15638077641) (lf 68727329366109) (lf 120409073885339)) (node (lf 11879653543) (lf 50033618231379) (lf 3440961) (lf 11879653543)) (node (lf 133603213631667) (lf 120410617757850) (lf 3424633) (lf 133603213631667))) (node (node (lf 1728663) (lf 139100905906333) (lf 139104396091627) (lf 1728663)) (node (lf 8117414157133615890572) (lf 129207314800843) (lf 3162371) (lf 8117414157133615890572)) (node (lf 15772000427) (lf 6241820755) (lf 3244369) (lf 15772000427)) (node (lf 31339772796951) (lf 995415378645057692) (lf 86871082516496) (lf 31339772796951))) (node (node (lf 47832447049751) (lf 630857) (lf 16174948529) (lf 47832447049751)) (node (lf 18144022470681) (lf 15906513101) (lf 3359007) (lf 18144022470681)) (node (lf 11812552870) (lf 12617996333166656897046) (lf 3342685) (lf 11812552870)) (node (lf 3825655833) (lf 16242262243) (lf 138548935098396) (lf 3825655833)))) (node (node (node (lf 5033287691) (lf 11584834534455804051482) (lf 132506789404841) (lf 113262180548666)) (node (lf 1269787) (lf 126457663258823) (lf 139104664576213) (lf 1269787)) (node (lf 56628540137479) (lf 12396716465226405969936) (lf 3359031) (lf 56628540137479)) (node (lf 63225878454323) (lf 119311240331416) (lf 3375473) (lf 63225878454323))) (node (node (lf 113260302041231) (lf 68723570860061) (lf 129207784521898) (lf 1982578)) (node (lf 14698373275) (lf 1663051) (lf 1711436585126035516) (lf 14698373275)) (node (lf 12416589993) (lf 1522279351986061395) (lf 3195205) (lf 12416589993)) (node (lf 3825639475) (lf 68725718605853) (lf 3375485) (lf 3825639475))) (node (node (lf 945853788618670228) (lf 516151) (lf 139104127639725) (lf 945853788618670228)) (node (lf 18144022421519) (lf 128657491869899) (lf 3260675) (lf 18144022421519)) (node (lf 3288703019) (lf 14564368595) (lf 3359063) (lf 3288703019)) (node (lf 11437260579666835849238) (lf 6376087631) (lf 85772107743256) (lf 11437260579666835849238))) (node (node (lf 14429659287) (lf 1745097) (lf 1666395641519816786) (lf 14429659287)) (node (lf 2214830105) (lf 1695823) (lf 3522847) (lf 2214830105)) (node (lf 1450033) (lf 119311441649815) (lf 3309923) (lf 1450033)) (node (lf 466997) (lf 1612345848116068390) (lf 117658348077086) (lf 466997))))) (node (node (node (node (lf 1543626759) (lf 101717040857256) (lf 127558852821158) (lf 131951999451166)) (node (lf 14429708439) (lf 56630151028807) (lf 134156727894226) (lf 14429708439)) (node (lf 88521357598865) (lf 114912858267791) (lf 3309861) (lf 88521357598865)) (node (lf 7583703057) (lf 972895731106496662) (lf 3457383) (lf 7583703057))) (node (node (lf 112710479126669) (lf 102816351084699) (lf 58830516477995) (lf 133053390143546)) (node (lf 50029859659787) (lf 7047094345) (lf 7852597337) (lf 50029859659787)) (node (lf 127005875314855) (lf 132505178595473) (lf 3359035) (lf 127005875314855)) (node (lf 102816619602099) (lf 12765570287955624935450) (lf 3424627) (lf 102816619602099))) (node (node (lf 7674638247921714299016) (lf 8389107741) (lf 68726792478797) (lf 7674638247921714299016)) (node (lf 121508719763613) (lf 58829174300683) (lf 16980353213) (lf 121508719763613)) (node (lf 8560118009301034123400) (lf 16309199059) (lf 3211591) (lf 8560118009301034123400)) (node (lf 12685058227) (lf 121510733455517) (lf 3383707) (lf 12685058227))) (node (node (lf 954862087519273109) (lf 4094107681) (lf 1974385) (lf 954862087519273109)) (node (lf 86441664369572064459407374) (lf 7315529805) (lf 3449251) (lf 86441664369572064459407374)) (node (lf 15906218155) (lf 14564368533) (lf 3391835) (lf 15906218155)) (node (lf 101167352135846) (lf 1859683) (lf 119856968712216) (lf 101167352135846)))) (node (node (node (lf 4765048839) (lf 1531963) (lf 7584161895) (lf 113261912113206)) (node (lf 119307817394325) (lf 56630151012359) (lf 2007157) (lf 119307817394325)) (node (lf 160532187676712) (lf 114363102445710) (lf 3244331) (lf 160532187676712)) (node (lf 11879653521) (lf 5973401685) (lf 3441003) (lf 11879653521))) (node (node (lf 43432789811215) (lf 102816283967642) (lf 1630361895557480490) (lf 1753174)) (node (lf 120407194837147) (lf 15638012103) (lf 206715971371064) (lf 120407194837147)) (node (lf 3288670247) (lf 941365585509941392) (lf 3350935) (lf 3288670247)) (node (lf 133603213615283) (lf 990912328639266970) (lf 3342709) (lf 133603213615283))) (node (node (lf 1466517) (lf 139100906021037) (lf 13429734148749316948012) (lf 1466517)) (node (lf 8117414157133615939732) (lf 120410416455883) (lf 25636356158) (lf 8117414157133615939732)) (node (lf 1342104577746755594) (lf 16309248211) (lf 3457359) (lf 1342104577746755594)) (node (lf 12685058197) (lf 139103053717661) (lf 3506559) (lf 12685058197))) (node (node (lf 47832447000599) (lf 1441185969646010400) (lf 1657386792259289136) (lf 47832447000599)) (node (lf 87971601760398) (lf 15906480331) (lf 3383707) (lf 87971601760398)) (node (lf 11879669927) (lf 48934106587207) (lf 3178845) (lf 11879669927)) (node (lf 1515577) (lf 133606435250403) (lf 102265050841116) (lf 1515577)))) (node (node (node (lf 109962438312073) (lf 32439015923739) (lf 7584161833) (lf 128655075131446)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 8389566549) (lf 7969822190145161576596)) (node (lf 12081004712) (lf 62127843434569) (lf 3277107) (lf 12081004712)) (node (lf 132503030800529) (lf 12691760790363645214744) (lf 3244397) (lf 132503030800529))) (node (node (lf 10671497359) (lf 4094124061) (lf 129758144512170) (lf 1884262)) (node (lf 12550660251) (lf 15638143177) (lf 1711436585663037532) (lf 12550660251)) (node (lf 12416524455) (lf 63227757764691) (lf 3522881) (lf 12416524455)) (node (lf 16308953267) (lf 1810525) (lf 3449251) (lf 16308953267))) (node (node (lf 1466523) (lf 1135011022429913260) (lf 132507057873101) (lf 1466523)) (node (lf 1302559) (lf 119860593524939) (lf 3187075) (lf 1302559)) (node (lf 129205167038635) (lf 6241853525) (lf 3342673) (lf 129205167038635)) (node (lf 30239992635415) (lf 1135028616763703452) (lf 100065222246416) (lf 30239992635415))) (node (node (lf 10256777044238889312262) (lf 696393) (lf 1085497268139327664) (lf 10256777044238889312262)) (node (lf 2214846493) (lf 14027432077) (lf 3408159) (lf 2214846493)) (node (lf 11812552846) (lf 12617996333166656798742) (lf 3318163) (lf 11812552846)) (node (lf 466999) (lf 1892455) (lf 100066161770526) (lf 466999)))) (node (node (node (lf 2885902347) (lf 11584834534455803985946) (lf 128108541313192) (lf 119859250413626)) (node (lf 32437673631771) (lf 126458200129735) (lf 139104664576181) (lf 32437673631771)) (node (lf 1324087979945549830) (lf 132505178595533) (lf 3408183) (lf 1324087979945549830)) (node (lf 63225878470707) (lf 1794139) (lf 3457393) (lf 63225878470707))) (node (node (lf 1187857) (lf 4094074909) (lf 1941613) (lf 2064508)) (node (lf 1286173) (lf 50033081294923) (lf 16980549853) (lf 1286173)) (node (lf 11879653513) (lf 1522279352254496851) (lf 3227973) (lf 11879653513)) (node (lf 4094074931) (lf 68725718491165) (lf 3391869) (lf 4094074931))) (node (node (lf 10537345173) (lf 516127) (lf 1135039063399416012) (lf 10537345173)) (node (lf 17044242358287) (lf 5436448843) (lf 3285391) (lf 17044242358287)) (node (lf 7315234859) (lf 14832804051) (lf 3424599) (lf 7315234859)) (node (lf 11437260579116744491030) (lf 6376087583) (lf 86871619387416) (lf 11437260579116744491030))) (node (node (lf 100615985504407) (lf 1745101) (lf 1666395641519816754) (lf 100615985504407)) (node (lf 2214830097) (lf 12322848423588720623686) (lf 3178789) (lf 2214830097)) (node (lf 3288702993) (lf 118211661586583) (lf 3342691) (lf 3288702993)) (node (lf 466985) (lf 1612345298024710182) (lf 119857371365406) (lf 466985))))) (node (node (node (node (lf 2617368583) (lf 101717040857240) (lf 127558852591782) (lf 133051511095326)) (node (lf 14429905047) (lf 56630687899719) (lf 134156727894194) (lf 14429905047)) (node (lf 88521223381137) (lf 113813078204559) (lf 3326245) (lf 88521223381137)) (node (lf 11216124826914660876304) (lf 118761685827734) (lf 3211625) (lf 11216124826914660876304))) (node (node (lf 112161730035853) (lf 103366643826858) (lf 1630362445917470794) (lf 138550948364346)) (node (lf 50031738740763) (lf 7047159881) (lf 7852466233) (lf 50031738740763)) (node (lf 15503646887) (lf 132505178579089) (lf 3391803) (lf 15503646887)) (node (lf 12282405043) (lf 12765570287405265141786) (lf 3539315) (lf 12282405043))) (node (node (lf 7674638256168252850316) (lf 103916399665309) (lf 68726792478765) (lf 7674638256168252850316)) (node (lf 121508719730829) (lf 58829979607051) (lf 139104664395965) (lf 121508719730829)) (node (lf 1400875) (lf 133605361377491) (lf 3162443) (lf 1400875)) (node (lf 16443154611) (lf 139103053766861) (lf 3408255) (lf 16443154611))) (node (node (lf 1237015) (lf 4094042145) (lf 62129722695761) (lf 1237015)) (node (lf 88521357582479) (lf 7315628109) (lf 3482023) (lf 88521357582479)) (node (lf 12685025453) (lf 16443482325) (lf 3440987) (lf 12685025453)) (node (lf 101167352135830) (lf 63229100089443) (lf 1245208) (lf 101167352135830)))) (node (node (node (lf 92919001391241) (lf 33539064487979) (lf 7047274569) (lf 117659958689846)) (node (lf 119309428072601) (lf 12027664488512367419398) (lf 8389566579) (lf 119309428072601)) (node (lf 1417385) (lf 113813011087502) (lf 3309867) (lf 1417385)) (node (lf 16174686377) (lf 5973401673) (lf 3457387) (lf 16174686377))) (node (node (lf 43432789794827) (lf 1548349) (lf 130307900334251) (lf 1785946)) (node (lf 12550643867) (lf 13490512009) (lf 206715166064696) (lf 12550643867)) (node (lf 3825606697) (lf 1080978823225868432) (lf 3375425) (lf 3825606697)) (node (lf 16308936883) (lf 120960977617050) (lf 3252619) (lf 16308936883))) (node (node (lf 1269911) (lf 139100906021021) (lf 13429788191944845393964) (lf 1269911)) (node (lf 8117414157133615939724) (lf 129206509478091) (lf 2072817) (lf 8117414157133615939724)) (node (lf 1342130966025822218) (lf 1744981) (lf 3490127) (lf 1342130966025822218)) (node (lf 16443220149) (lf 139103053652125) (lf 3539327) (lf 16443220149))) (node (node (lf 30238650327047) (lf 1441185969645944864) (lf 16175177961) (lf 30238650327047)) (node (lf 87421510402190) (lf 13758980237) (lf 3244303) (lf 87421510402190)) (node (lf 11879669903) (lf 48934106587159) (lf 3244381) (lf 11879669903)) (node (lf 3825655861) (lf 15705358563) (lf 1277980) (lf 3825655861)))) (node (node (node (lf 1812062219) (lf 94902964506261946789871642) (lf 13282160193960348811304) (lf 131953610063926)) (node (lf 7969822186296669536392) (lf 127008023109831) (lf 8389566517) (lf 7969822186296669536392)) (node (lf 1368103) (lf 62127843434513) (lf 3309875) (lf 1368103)) (node (lf 1466419) (lf 119311441764505) (lf 3342701) (lf 1466419))) (node (node (lf 13892722831) (lf 8389107771) (lf 1062978719843958954) (lf 1917034)) (node (lf 14698143899) (lf 14564270217) (lf 1711436585663037500) (lf 14698143899)) (node (lf 11342766217) (lf 63228026200147) (lf 3547567) (lf 11342766217)) (node (lf 16308986035) (lf 68725718605909) (lf 3187075) (lf 16308986035))) (node (node (lf 1728667) (lf 1135011022027194524) (lf 132507057873069) (lf 1728667)) (node (lf 18144022454295) (lf 128656686547147) (lf 3195139) (lf 18144022454295)) (node (lf 15772115115) (lf 7852466261) (lf 3293523) (lf 15772115115)) (node (lf 11437260579666835947558) (lf 1135028616763637916) (lf 119856431841296) (lf 11437260579666835947558))) (node (node (lf 10671562903) (lf 178126521466952) (lf 1990771) (lf 10671562903)) (node (lf 2214846489) (lf 15906611405) (lf 3440927) (lf 2214846489)) (node (lf 11812520078) (lf 12617996332616565440534) (lf 3514795) (lf 11812520078)) (node (lf 3825655849) (lf 1612345848116297798) (lf 102265185058846) (lf 3825655849)))) (node (node (node (lf 5033385995) (lf 11584834533905444192282) (lf 131957033337000) (lf 1523770)) (node (lf 50029859676187) (lf 1646665) (lf 134706483601589) (lf 50029859676187)) (node (lf 1324114368224616454) (lf 114912858316945) (lf 3424567) (lf 1324114368224616454)) (node (lf 1378133375436881971) (lf 51133398278219) (lf 3482023) (lf 1378133375436881971))) (node (node (lf 114908697059465) (lf 8389107765) (lf 68727060930667) (lf 131956831289446)) (node (lf 121506840682651) (lf 58829979623499) (lf 16980549821) (lf 121506840682651)) (node (lf 15637815465) (lf 133605092925651) (lf 3260741) (lf 15637815465)) (node (lf 7852204085) (lf 12839352759550854397980) (lf 3416479) (lf 7852204085))) (node (node (lf 14295441557) (lf 4228341791) (lf 1080994218401956012) (lf 14295441557)) (node (lf 86441664369572614550798358) (lf 6241755211) (lf 3293443) (lf 86441664369572614550798358)) (node (lf 7315267629) (lf 16443416787) (lf 3490135) (lf 7315267629)) (node (lf 101717107957927) (lf 6376054863) (lf 100065759117336) (lf 101717107957927))) (node (node (lf 118208171548823) (lf 14228750536) (lf 1666395641519685682) (lf 118208171548823)) (node (lf 2214797329) (lf 12322848423588720590862) (lf 3195173) (lf 2214797329)) (node (lf 7583703085) (lf 118761685926086) (lf 3359079) (lf 7583703085)) (node (lf 466969) (lf 128108608413863) (lf 1294366) (lf 466969))))) (node (node (node (node (lf 4764852231) (lf 101717040758936) (lf 127008761233574) (lf 138549069316126)) (node (lf 118209782210711) (lf 56630687948871) (lf 134156727763122) (lf 118209782210711)) (node (lf 88521290514576) (lf 114363102478534) (lf 3162407) (lf 88521290514576)) (node (lf 11879686289) (lf 118211594469526) (lf 3359083) (lf 11879686289))) (node (node (lf 1171471) (lf 103366643826842) (lf 1630362445917470762) (lf 1687630)) (node (lf 10671595675) (lf 14027399367) (lf 206715971502168) (lf 10671595675)) (node (lf 126456052383911) (lf 132505178546321) (lf 3440955) (lf 126456052383911)) (node (lf 133602945179827) (lf 121510733439179) (lf 3228021) (lf 133602945179827))) (node (node (lf 7674638256168252833928) (lf 139100906021045) (lf 68727060930637) (lf 7674638256168252833928)) (node (lf 6936696433977169445004) (lf 12175328513094859710474) (lf 1139544861982818492) (lf 6936696433977169445004)) (node (lf 58827831877675) (lf 14698602707) (lf 3342667) (lf 58827831877675)) (node (lf 12685090997) (lf 121510733389981) (lf 3441023) (lf 12685090997))) (node (node (lf 30238650343447) (lf 3825606689) (lf 1657386792527921232) (lf 30238650343447)) (node (lf 87971601793174) (lf 14027432139) (lf 3514795) (lf 87971601793174)) (node (lf 12684992653) (lf 9003002018649834406036) (lf 3490139) (lf 12684992653)) (node (lf 101167352037526) (lf 194621209362531) (lf 86871887822876) (lf 101167352037526)))) (node (node (node (lf 110511187435657) (lf 33539064487963) (lf 7047274537) (lf 119858981978166)) (node (lf 6789122479188201341064) (lf 118211393167559) (lf 7852679253) (lf 6789122479188201341064)) (node (lf 1482921) (lf 1712209) (lf 3211569) (lf 1482921)) (node (lf 16174686353) (lf 5973401625) (lf 3539307) (lf 16174686353))) (node (node (lf 43432789794823) (lf 4094124085) (lf 130307900137643) (lf 126458467762266)) (node (lf 14698127515) (lf 14564335817) (lf 2072701) (lf 14698127515)) (node (lf 7046897705) (lf 1728595) (lf 3408193) (lf 7046897705)) (node (lf 12550856883) (lf 120960977551514) (lf 3375481) (lf 12550856883))) (node (node (lf 1466519) (lf 139100905971869) (lf 13429788193594314162220) (lf 1466519)) (node (lf 8117414155484147122316) (lf 129207314784459) (lf 2064624) (lf 8117414155484147122316)) (node (lf 12550774955) (lf 5973385299) (lf 3211601) (lf 12550774955)) (node (lf 1499191) (lf 1135028616763703500) (lf 83572547584016) (lf 1499191))) (node (node (lf 47830836371463) (lf 1441185969377509408) (lf 16175145137) (lf 47830836371463)) (node (lf 1318945) (lf 14832771277) (lf 3211543) (lf 1318945)) (node (lf 11476983951) (lf 12617996333166656897094) (lf 3293533) (lf 11476983951)) (node (lf 3825655849) (lf 16242229475) (lf 131951865233436) (lf 3825655849)))) (node (node (node (lf 2885804043) (lf 11584834534455804051498) (lf 132506789404873) (lf 138550679928886)) (node (lf 7969822190145161560200) (lf 117661570236615) (lf 13724936101522781667380) (lf 7969822190145161560200)) (node (lf 56628540153895) (lf 12396576851988690042896) (lf 3326259) (lf 56628540153895)) (node (lf 32439284441139) (lf 119311441666201) (lf 3285391) (lf 32439284441139))) (node (node (lf 13892837519) (lf 68723570860077) (lf 129758144315562) (lf 1966192)) (node (lf 120409073901723) (lf 15638012041) (lf 1711436585662906428) (lf 120409073901723)) (node (lf 15637749927) (lf 63228026216531) (lf 3178821) (lf 15637749927)) (node (lf 1482805) (lf 68725718605901) (lf 3219847) (lf 1482805))) (node (node (lf 1728691) (lf 516155) (lf 139104127639757) (lf 1728691)) (node (lf 18144022454287) (lf 128657491853515) (lf 3227907) (lf 18144022454287)) (node (lf 128655344107691) (lf 7852499029) (lf 3342675) (lf 128655344107691)) (node (lf 11437260579666835947542) (lf 6376087639) (lf 1179664) (lf 11437260579666835947542))) (node (node (lf 12282175639) (lf 1679561) (lf 64329148555347) (lf 12282175639)) (node (lf 2214846481) (lf 8707854109071898132620) (lf 3490079) (lf 2214846481)) (node (lf 11409866894) (lf 119311441748167) (lf 3260771) (lf 11409866894)) (node (lf 3825655833) (lf 1612345848116297766) (lf 113260301500446) (lf 3825655833)))) (node (node (node (lf 5033517067) (lf 103916399648939) (lf 1925227) (lf 126456320278586)) (node (lf 50031738724379) (lf 5973286983) (lf 134706416484532) (lf 50031738724379)) (node (lf 12282306727) (lf 132505178595529) (lf 3506487) (lf 12282306727)) (node (lf 1378164161762459699) (lf 12765570287955625001034) (lf 3359091) (lf 1378164161762459699))) (node (node (lf 114910844690577) (lf 4094009373) (lf 62129722712141) (lf 131957099724906)) (node (lf 121508719730843) (lf 58829979639883) (lf 16980484317) (lf 121508719730843)) (node (lf 15637881001) (lf 14430150867) (lf 3293509) (lf 15637881001)) (node (lf 7852236853) (lf 12839492372788570325020) (lf 3441021) (lf 7852236853))) (node (node (lf 99516339658901) (lf 4228309023) (lf 1135037413930401964) (lf 99516339658901)) (node (lf 86441664369572614550798350) (lf 7315497035) (lf 3326211) (lf 86441664369572614550798350)) (node (lf 11879686315) (lf 14832836821) (lf 3211609) (lf 11879686315)) (node (lf 101717107859607) (lf 6376054815) (lf 102264782405656) (lf 101717107859607))) (node (node (lf 118209782161559) (lf 1630279) (lf 1666395090623021106) (lf 118209782161559)) (node (lf 88521357631641) (lf 12322848423038629232654) (lf 3227941) (lf 88521357631641)) (node (lf 3288670225) (lf 972895731106496662) (lf 3408231) (lf 3288670225)) (node (lf 101717107974297) (lf 127008828350631) (lf 126454441230366) (lf 101717107974297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc22320c2af04f9 0x15f2321c30d054e 0x170c27846458b86 0x374323c52d09e3) (w 0x192e03c83808c93 0x14b2326c40b0c65 0x29406e464f8b86 0xc74184465184b6)) (q (w 0x13a42994653806a 0x19562d985b08a67 0x29430e46578a62 0x196e1f584008cb3) (w 0x187232ec349070d 0xe5c13e465f84ae 0x198e20584a68cc3 0x132a332c04f0911))) (q (q (w 0x19a627386678b96 0x19b6070866b89ee 0x13ac337c5c10995 0x16ba339c5af0ce3) (w 0x19142d746758b86 0x148e2e185228cef 0x42c29f85730a05 0x19cc255467984ea)) (q (w 0x160e27285828cf7 0x19cc331467d87f6 0x19d633a85188ce7 0x107233fc2d10751) (w 0xb9c3204681826e 0x1662342c30b0d07 0x1a262e086878b86 0xc7618e832104f9)))) (q (q (q (w 0x19ba345c0530911 0xa6a337c4eb04ae 0x13e2346c30d0c86 0x16b42c944f989d2) (w 0x1a3e13a844d0a76 0x892348c15502ed 0x9fc18646938362 0x3ac02680e88d2b)) (q (w 0x6d405982268d2f 0x1a6e03a81e48d33 0x5cc0bb8131024d 0x1a7e03281e48d3b) (w 0x18b2350c0b50759 0x37a351c62b07ae 0x1a1418646a5814a 0x101409f81e28d0b))) (q (q (w 0xf6c2fe46a78246 0x3dc2eb46a98c5a 0x13ec2da85108d57 0x752288c10b033e) (w 0x8d413446ad83e6 0x1ac60e484a08d5f 0x1ace15382af0709 0x9f22bec6870af9)) (q (w 0x1a1e15382990636 0x1a0a35ac5230a59 0x16b429d46b786b2 0x1aee13a856d0d73) (w 0x49420146bd877a 0x9b432380e08d7f 0x93411346c184b6 0x1b1601b80e88d87))))) (q (q (q (q (w 0x152a363c25704d9 0x15d42a6454b8b3a 0x1476271851c8a9b 0x1b262dd85bd0a5d) (w 0x18ea365c5bd0a49 0x18ea366c61d049a 0xa5418346cf8792 0x171e2e384ca8da3)) (q (w 0x1b4e1e282cb075d 0x18aa330c3950cc1 0xdc31346d587ba 0x14662e185188daf) (w 0x12aa36cc67503b1 0x146429646db8cae 0x764273851e8dbb 0x16cc2ad46df89ee))) (q (q (w 0x1562370c4f50ab7 0xdcc2d785598b86 0x147427a46e38956 0x15262ad85488dcb) (w 0x9f2373c12503d1 0x16f42dd43c5878a 0x139e27384f68dd3 0x144a27bc1f30c21)) (q (w 0x136e28081a109b6 0x1412280c53704e9 0x892270c10b09c2 0x53c282c22900a6) (w 0x1bb612c85f28dd7 0x17f2377c07501cd 0x5540b846f187be 0x1bd60aa84368de7)))) (q (q (q (w 0x3b237bc2590c21 0x1b2c28d46f9806e 0x1bf62d784aa8df7 0x10ca37fc08301cd) (w 0x2d4073470187d6 0x158e2de85628e07 0xc2a382c3eb0911 0x10642024707851e)) (q (w 0x49420247098242 0x1c3609281768e17 0x1c3e11a82330be1 0x132c136864f0b81) (w 0x193e20583f88b83 0x1802378c6f10c55 0x18d2388c60507ca 0x1c5631c871387ca))) (q (q (w 0x1c5e2f6809d0c59 0xe5438cc33f0701 0x172e2ba85ca8e37 0x1dc38ec1af03c9) (w 0x1396272859a8e3f 0x17b431d83b90c59 0x9e413d832c8b37 0x161e2e18586865b)) (q (w 0x43c10247218b5e 0x16cc2d14205840e 0xb5a293c527040f 0x170c2cf45a385ce) (w 0x170e07f80e68b3f 0xeb41d882e905a9 0x1c960d782268e47 0x1b2625b86c904d5)))))) (q (q (q (q (q (w 0x1c9e21285870b71 0x16fa394c5af0959 0x138e2d884b709c6 0x16c60e081c7044d) (w 0x16fe13586b50431 0x1cae31383d90c59 0x13ec396c5b509a1 0x1682397c10b0002)) (q (w 0x1b5c37845a18b7a 0xad400846d78daa 0xad624686068023 0x2398c19503c1) (w 0x76a268c4d309a2 0x18e40cd82170df6 0x76433a84ac89a7 0x1cce0af81568df7))) (q (q (w 0x9f239ac6b50435 0x66c10e4737863e 0x13a429447398992 0x14a602880e689d3) (w 0x189a39dc5230b71 0x1cf636a86a305a2 0x10ca39fc40b0959 0xf842fe474188a2)) (q (w 0x1aa416887438c4e 0x132411985be8e8b 0x1d1e0aa81728b7f 0xf122dfc19b0b7d) (w 0xf161d483c18782 0xec236ac6d50c4d 0x75a3a4c0b9068e 0xeb23a5c26b0dba)))) (q (q (q (w 0x16742c6474d8172 0x5840b281728b1b 0x1d3e09881728b3b 0x16223a8c19b0431) (w 0x13a410b45898b7a 0x1d56059861c8ea7 0x12e22a2c5b50a89 0x1541d74757887a)) (q (w 0xa623adc3a90eb3 0x1d761c383810552 0xe1a3afc28f0709 0x724104476180aa) (w 0x1d961a283b08ec7 0xc322c0c5b30b01 0xd7c13e45b3852a 0xbbc35983810ecf))) (q (q (w 0x1da602683808d67 0x20c3b5c0b501d9 0x1dbe17483ac8edb 0x1bf235bc6b70709) (w 0x43410446fd891a 0x1dce1c784aa8ee3 0x15f6235857d07f1 0x12e23bac48b0951)) (q (w 0x163421447278e4e 0x1de601b830c8eef 0x13ae27585b90971 0x9d4000872d0a6d) (w 0x1cb60cb872e8a6f 0x13143bdc1cd0941 0x1df60d881e8898b 0xf523bfc1b10455))))) (q (q (q (q (w 0xe021e9c3d304f6 0xd9424143d5868a 0xd061a083ad0f03 0x42a3c1c2d1060d) (w 0x1dbc1d844db89b6 0x1e160d884888edf 0x7923c3c3ff07dd 0x158c2e241a5834a)) (q (w 0x1e2e265839f0f13 0x1e3615d82c10a6d 0x1e3e15882a70809 0x127a3c8c2d50751) (w 0x9aa240c1c50902 0x84c23f449f8db6 0x13ac2b042138856 0x10f421244eb873e))) (q (q (w 0x9d435c85508ac3 0xcc429b4317862e 0xafc04e83a28aa3 0x7140e682248d73) (w 0x1e4e14a83868db7 0x159a3a7c74f02ed 0x14ac2a346698cd2 0x1e5600082c709be)) (q (w 0x10c23cbc1fd0959 0x40c075479988ae 0x1e6e0d884848207 0x121a3cec08301d9) (w 0x75a3cfc48b032a 0x106420147a18dca 0x172c2ae47a38246 0x19ac32845cb8996)))) (q (q (q (w 0x1e962e284ca8cd7 0x132c2dd85bd0b89 0x9d22e2c4b30b77 0x16e425a45418a82) (w 0x1ea602783808f4f 0x39a2e4c5c90995 0x15d42ae47ab81de 0x87427485cc8abb)) (q (w 0x14d4290421d8996 0x132c0eb85cd0a43 0x12241b087a88a6b 0xa641be47ad8906) (w 0x1ec604281e48f5f 0x7920e2c1c50941 0x1c406e47b380a2 0x1a2634484ca8f6b))) (q (q (w 0x9d23dbc40b07e9 0x1a04203453b8a76 0x16f43d246818802 0x16f610d85258a4a) (w 0xfea3dcc1cd044d 0xf8c1fa47bb800a 0x1efe05283a28f7b 0x122229fc53f04e9)) (q (w 0x1a3a0e2c483038a 0x15d42b3468f82ba 0x15d603881d68acf 0x39a1b3c06106cd) (w 0xb4c21847c18102 0x149629282188f87 0xe8232bc65704d5 0xdf23c4c4cb0f12))))))) (q (q (q (q (q (q (w 0x4d400947c5852a 0x13161b284c48027 0x194238dc0790e35 0x95c357465187b6) (w 0x1ab612c86ac8d5f 0x23dac25f0f69 0x137c00044dd89ba 0x135626a800089bf)) (q (w 0x226bc4d70001 0x13ec085400189b2 0x13ee27e810a89b3 0x42a27ec4ff0215) (w 0x14e413a410b8a06 0x9d629e827489ff 0x141a265c5cd0995 0x16dc26a45038b6a))) (q (q (w 0x13ee2db84fa89ab 0x169a27fc5b709fd 0x16b426b45078b5a 0x13f62d684fc89af) (w 0x15da29cc5ad0a75 0x165c000453b8b2e 0x9d62cb82748003 0x15ba29ec5730aa9)) (q (w 0x15cc26e45558ae6 0x14fe2b9853e89bb 0x137a28bc52b0a2d 0xd7424044df8a56) (w 0x14ae1ef87b48903 0x14fe1c6838b0a7d 0xe941ba80db05fd 0x17242b1855b0a96)))) (q (q (q (w 0x12a22b7c7a50b8e 0x16bc23484b504c2 0x1e9433884e50dd2 0x8cc13542618b92) (w 0x103420786788ae7 0x165e338852c8aef 0xbfa28ac4dd0a29 0x27429545498a92)) (q (w 0x16b61ad87808b4f 0xd76242835d0911 0x16d614482810a6d 0x155a2dbc59704dd) (w 0xcbc24345cd89be 0x1cee39d821a8f03 0x6cc3dac08103c9 0x199c27380dc8f8f))) (q (q (w 0x1f2e299826a8f93 0x11823e6c59704d5 0x65434f47cf82c6 0x138e27184aa8d3f) (w 0xf9433187210ac1 0x1340f24561891a 0x112422386788e43 0x1f4637484b48893)) (q (w 0xe02344c68908cd 0xafc3c547d3865e 0x4be09784148f17 0x10561e583cd04f9) (w 0x12ca2cac4e10b29 0x1441be47d5887a 0x112a3ecc3850faf 0x14f42bc444b8b26))))) (q (q (q (q (w 0x79219cc3e70672 0xfac0e2453d83fe 0x1f6e1f584308b27 0x125a3eec2930709) (w 0x120a3efc4ad037a 0x129a3f0c499067a 0x1fc1c247df8fbe 0x1f9624d84848fc7)) (q (w 0x1f9e17082dd05f5 0x12aa3f4c2eb05a9 0x672097c4a7025e 0x2bc1d647eb83a2) (w 0x114c16784308fdb 0x11ac172868e8fdf 0xe12347c40b08ce 0xb7421247f184fe))) (q (q (w 0xa4c1be47f385ca 0x1f5624687d48feb 0x100a3fbc00d0285 0x89a155c4070556) (w 0xba43e147f98162 0x8aa3fdc3eb0fb6 0x16c02c47fd836a 0x200602981e48fff)) (q (w 0x1aba401c2350969 0x1b1a402c18103f6 0x1e32403c2350b2e 0xa1c1b7480980de) (w 0x7ec0c082689017 0x12dc24a84930892 0x111c23344938972 0xa4c3ec44478622)))) (q (q (q (w 0x20361a483808527 0xeba407c2b9075d 0xb563c8805505aa 0x16aa3c8c1b103c5) (w 0xf0c13e481189c2 0xbd43e74813878e 0x5323e7c4310872 0x10c240ac4fd0a16)) (q (w 0xbbc320481788a6 0x8d4135464186be 0xb3e16787989033 0x11e23ccc5090239) (w 0x7a240dc5c7040e 0x207e042881d835e 0x172c405c3371015 0x20861a584888b97))) (q (q (w 0x208e17a82eb0751 0x89a412c2ef04f9 0x1f3c3ad48278362 0x20ae14a84009053) (w 0x143a416c3590cfd 0xb1a0c2c18509f6 0x1f62163c5010a8a 0x13c113450f852a)) (q (w 0x20a616888288a8b 0x131a416c35f1059 0xb3440b482f8902 0xb443ac867e902f) (w 0x20c602e80588eb3 0x150a419c48d096d 0xcbc325454389fe 0x20d613c83d08c97)))))) (q (q (q (q (q (w 0x20de0be818109c1 0x103e207811707ed 0x1d9a41cc07101c1 0x2e41d8483b85d2) (w 0xc6c39b483d8696 0x194603886508637 0x11ca39bc12b0f31 0x52421547998876)) (q (w 0x1fb61a587ec8293 0x1e4a41fc2b30d01 0x1002420c055009a 0xcdc1b8483f907e) (w 0x89c02580ca9087 0x211e246849e908b 0x2b4424c1b5044d 0x21362dc84929097))) (q (q (w 0x138a28bc5170a81 0x27c1d044e3891a 0x214627b84a8909f 0x1772429c0a70ddd) (w 0x554115485583fa 0x21661f5843890af 0x216e20884130891 0x21760fc823d04d5)) (q (w 0x8f413581bd096d 0x217e05184dc837b 0x8aa329c2cd0ca5 0x8a2430c2290386) (w 0xd6424148638162 0x8d4419486586c2 0x21a60c7817290cf 0x2192435c1550451)))) (q (q (q (w 0x643ca486587d6 0x1e1e23a87868f2b 0x5da3e7c7ef0f9d 0x5d2399c1750e66) (w 0x48420147ef831e 0x21be2ac872890db 0x152614385491015 0x202e21982eb05a5)) (q (w 0x19dc1fc48718872 0xfe60fe840b095a 0x19de066804901a1 0x5c2439c137024d) (w 0xf6c06f48758242 0xbd421b4877813a 0x19fc3a2827d028a 0x148c1f683610436))) (q (q (w 0x18e42968489090e 0x26426485bf04d6 0xa3c1c0884100a6 0x1d0c1a3804d070e) (w 0x8cc2fe80f30de2 0x2e430e80af0bda 0x148e30884f70d52 0x10dc25b81450e75)) (q (w 0x180a2dfc3ed0916 0x8b4136473b899a 0x21ee02683b090f3 0xeb243ec04d0755) (w 0x21437843c18782 0x22062c083f690ff 0x21f6320887d0d51 0x21ec1c04883860e))))) (q (q (q (q (w 0x1e0c320837c90f7 0x45437d48858cfe 0x1bee20084070812 0x1bec1f8804f090d) (w 0xe541b085e503ee 0xe2403288850992 0xa543e2887f0c22 0x1d0c37887930d52)) (q (w 0x12ac08a86d88df7 0x9f4159840503ee 0x1d9424382cb0916 0x18441c480650992) (w 0x1794027884110fe 0xa543e286fb00f2 0x1d0c37887930d52 0xb2c43e86d08db3))) (q (q (w 0xfc420082b304fa 0x1f1444286fb0db2 0x1d0c37882950f26 0x220c1c346d98d52) (w 0x1bee3a186f106fa 0x161c215814502e1 0x4dc09e84ad0b5e 0xe2420482b30836)) (q (w 0x66c3a6861c8837 0x7dc03284c903ae 0x17941c3887f0c22 0x1d0c37d82cb0cc2) (w 0x1bc41be835f0d52 0x1234266863a8f8b 0x16bc39f84ab0c6e 0xe2443ec5190e7f)))) (q (q (q (w 0x21fc30881f70f8a 0xb2c33085e5070e 0x1aa431c837d0df6 0x1b6431986f10e86) (w 0x11cc2b086368f8b 0x5840b6863b08be 0x1d34113822b0986 0x21f40eb819b0c3a)) (q (w 0x1a14341804d009e 0x18e438a841b0f8a 0x18d436c86330992 0xae40328389110a) (w 0xe1c43f861103ee 0x1bec16586610bca 0x1bc41be86a90e86 0x22141c383ed0cca))) (q (q (w 0x1b6435487430de2 0x121c11c85be83ef 0x2e4029861d0912 0x18ec1d988130bda) (w 0x208c1e283a90132 0x1b6426482cb0ede 0x1bc43a181f7051e 0x1da43b243a98d52)) (q (w 0x9f43548745105a 0x1d0c0fb828f0752 0xfb43d6441b8de2 0x1b641d4827d0836) (w 0x1bc43a181f7051e 0x106e1af83ac8753 0x158602780530702 0x5d4113817910f1)))))))) (q (q (q (q (q (q (q (w 0x26c39c45bf8992 0xfec08a85bf0c3a 0x162c29984e90b02 0x1a740a2842b0b1e) (w 0xec430882b9060a 0x17b4026887f01e2 0x9fc1af83c30702 0x1c5431a85fd0c72)) (q (w 0x179436c86330752 0x1d0c0fb85610e36 0x1cfa078c6f10d52 0x7ac08a83fb0c8a) (w 0xe24182c1e503d2 0x13429183810b17 0x1aa42b080f1075a 0xea438a863904fe))) (q (q (w 0x1bc40fb86d90c66 0x12dc11c85ec81e3 0x21ea2b0c3b30786 0x1aa40788745105a) (w 0x19fa078c7430de2 0xc122c7c2cb0f9e 0x163c38a863904fe 0x18cc1d483ef078a)) (q (w 0xe2429180530db2 0xb2c1d8804d0702 0x7dc14780f104fa 0xd1c37886a90e86) (w 0x9f2078c6f10d52 0xe04154876f0836 0xd1c05a81f7870e 0xdc36b872b0106)))) (q (q (q (w 0x1cd4363430581e2 0x5dc0bc81450466 0xea607784c902ea 0xf1626481f10e95) (w 0x1b5220dc1c304a9 0xc14078872b0eda 0x10f40c786368a47 0x30c214863b0212)) (q (w 0xec41d682b90986 0x76408a817500a2 0x14642c381450c6a 0x14b4115822710ae) (w 0x7c41e2826b032a 0x179403280ef0992 0x187405b80ed00ea 0x18421e2c0f1060a))) (q (q (w 0x2dc07683c50102 0xf16078861d060a 0x3b2214c08301e1 0x1a8c214c4290eaa) (w 0xf160788305078a 0x10a607883050851 0x2dc2c7c54501d9 0xf1411684290d46)) (q (w 0xf1630e830501e2 0xf14078875501d1 0xd6c41243c5860a 0x10a615383b1075e) (w 0xc2c01f84710659 0x121c11c84d2807f 0xeb440983650bda 0x18ec01f8173028a))))) (q (q (q (q (w 0x19426482790782 0x1340748051009e 0x1ccc08a80810c22 0xf1410580830e7a) (w 0xfe07883050a46 0x1a74093810d02ad 0x8d4393432d8e66 0x121c25d863b087a)) (q (w 0xf8c1f883ad0766 0xac418f86370802 0x13c185803f04fa 0xb2c15c804d00a2) (w 0x20c39e832d0c6a 0x148c1e2820b0102 0x158201fc0f1060a 0x18ec07886a1091a))) (q (q (w 0x66c0ed851b0dd2 0xf0413e83410c72 0xcb401f829107fe 0x1cf41658733022a) (w 0x14404180650992 0x82c02680810c22 0xc140788523078a 0x1dac02680510762)) (q (w 0x1a2a01fc30501e2 0x3c407683ed0692 0xac6182803f0d46 0xe1c1c0827f0b15) (w 0x18e41f2805300aa 0x2104319832d0562 0x3c407683c50416 0x148c01f86a30c6a)))) (q (q (q (w 0x168c18542b1860a 0x18da18fc7790597 0x4240c7832d87f2 0x9fc1c4808d0bca) (w 0x1a740f283870702 0x29c02980550c66 0xfc35185231082 0x5cc08a80eb01da)) (q (w 0xc2a1fcc30501e2 0xc8c19644018d6e 0x45438d85e50212 0x15f2196c38904fe) (w 0x194c2eb81830c9a 0xcb4343827d0c6e 0x45415880eb061e 0xe044208633014e))) (q (q (w 0x1541c3828f04fe 0x148c18280f101da 0x422196c03f0d46 0x198401280130086) (w 0xa3c1968309059a 0x5ac0a883870702 0x3b41fc80a700aa 0xfc35182b101d6)) (q (w 0x4e07883050a46 0x4c05383a90bd9 0x3c407680eb0132 0x12d2009c3c5060a) (w 0x122431c4025888a 0x1a8c04180128563 0x1c0a009c0f1007e 0xd1c3ae403f8106)))))) (q (q (q (q (q (w 0xc161a2848881e3 0x101a196c12503cd 0x10a418443a9852a 0x66c23e43c5861a) (w 0xae421d843687f3 0xa362a1828c8853 0x1e4a238c19b03a9 0x100614a85b30802)) (q (w 0x134e1ac83770d09 0x15fa291c2950809 0x150e1fd842b0b12 0x1fc22b0c16908c1) (w 0x13c0f1457d8712 0x121a2d1c1e70b17 0x2cc07645bf80a2 0x10cc17584388ccb))) (q (q (w 0xbf614382fc8d07 0xdc218ac31508d5 0x90c2f6468780e2 0x1a8e22a84328d17) (w 0x1a0c21985610451 0x8d43a984ca8ac3 0x52c26e850c8d53 0x143605a86ee8297)) (q (w 0x1bb235bc6eb0225 0x53c08946d584b6 0x12141ae86b08daf 0x96e12d85fc8db3) (w 0x1992093c12702e1 0xaac14b46ed80ea 0x7a402987c08ddf 0x1bee1f584068de3)))) (q (q (q (w 0x892381c3eb0805 0x4cc0b84715838e 0x9fc20347278272 0x1cd612585048e57) (w 0x7a439cc1af0cbd 0x8ac0b786ec8e7b 0x54422c84328e7f 0x77439f865e88b3)) (q (w 0x8a239ec25b0e7a 0x1bda39fc14f0b3a 0x1cf612d80750e7a 0x1d5238ac1c10e29) (w 0x96c39e874384ae 0x1d16092875c8e7b 0xbea3a5c73d0211 0x29c37f42fb857e))) (q (q (w 0x1d561a4875c8ea7 0x8aa37fc0b30dfd 0x6bc0f4876582de 0x1dae13f82fe8ed3) (w 0xcc3b482590ba5 0x197c059808301da 0x1db401d874a8edb 0x5bc40e86f68e97)) (q (w 0x1d2c054879d01ca 0x39632f86ff0cbe 0x20723a5c2590c1d 0x3b401b82050e8a) (w 0x1cf4041865f0166 0x1d1402b822a8e8b 0x39632f80e50166 0x21c23a2c0b70451))))) (q (q (q (q (w 0x55421c476d82aa 0x1e0624587808ef3 0x1c8a3cec2590c2d 0x15c11345298a52) (w 0x17ec3e2c0b90762 0x1a8a3e7c2b9057e 0xfdc2ff46a382a2 0xcae13d832a8fe3)) (q (w 0x208e08681570e4d 0x242412c40b08d1 0x9344314871801e 0x1fae0dc87ea90c7) (w 0x9f243cc2bf0745 0xa643ec4327864e 0x1a2621e86888fb3 0x21ee15982a90cb5))) (q (q (w 0x44c43ec41910d9 0xb4e13d82d290ff 0x1722441c2d10611 0x179233ec3e50cfa) (w 0x2043784885871e 0x221e442862a8de3 0x5d2444c3ed0911 0x190a09bc13d026e)) (q (w 0x17f216bc27705ae 0xf6c3df46438d56 0x1a1e1ef86868d57 0x1ae21ebc3d71085) (w 0xf6c35246b987b2 0xf7e1ef88388d4b 0x14a22e5c3d90b95 0x95c4034529816a)))) (q (q (q (w 0x1aa612b86a88f7f 0x1a921f0c3e10add 0x97c1ef425d84ba 0x15be1ec878a87bf) (w 0xc7a2a4c3dd0a91 0x58c22e431f806e 0x135c276803082c7 0xd7425084848063)) (q (w 0xfde1f283f68943 0x21ca1e2c2d10789 0x4540ba43fd87fa 0x29c3e044ed804e) (w 0x2040d981e88d4b 0xa6e16b829a8f17 0xaac20e431f863e 0x1940f048078806))) (q (q (w 0x210e43783729073 0x3aa445c07b01cd 0x1c2c2ff488d8102 0x1182447c27f050e) (w 0x101a230c4330d06 0x20440046ef8dde 0x168a400c0810df2 0xafc2154891824a)) (q (w 0x225607281e49127 0x17402c83590129 0xd660aa850480bb 0x117a44bc15102e1) (w 0x1fc0f242eb85d6 0x226e0d886d89133 0xeba44ec1a30225 0x9fc371489f8162))))))) (q (q (q (q (q (q (w 0x44c09f870b071e 0x12242d8848b07da 0x14402685f9090e 0x6c43be8065010a) (w 0x53c0aa86d50992 0x176c0f582570bea 0xe3c42146e38e7a 0x207404280650bf2)) (q (w 0x100c203840904fe 0x7ac12b85f50992 0x16c2264c73d0bb6 0x44c44e81e9009a) (w 0x95c2fa86d5029e 0xad4205873a8e17 0x16bc255c4ab095a 0x138c303473b8ab2))) (q (q (w 0x8b41d683b30986 0x1cec1eb85fb044e 0x13403285f9071e 0x6bc40e808500a2) (w 0x181439e85db03d6 0x1b541f884c90bfe 0x1b8c12b85f502aa 0x95c3e785f48993)) (q (w 0x12ae0f584aa89c7 0x11e40ce848f0a2d 0x17da23cc25708fe 0xae42718517861a) (w 0x161c1fd842b04fe 0x71c25585af0c8a 0x45408f816f0226 0x18040a781450992)))) (q (q (q (w 0x1b5412b85f502aa 0x138c35f85fe89c7 0x55423a83f10daa 0x1fc2271c2570bea) (w 0x16bc08a81250c8a 0x102409f84ad0e16 0x1212385c1eb0daa 0x49408983ed0392)) (q (w 0x1b540d886e3023e 0x95c2fa814f02aa 0x1c4438584e28dc7 0x55436a81250bfe) (w 0x138e23a82570bea 0x15fc15e85a108f1 0xd1c1fd85430bf6 0xe141c0827f065e))) (q (q (w 0x1c4427183890722 0x77c08985ff036e 0x96408a811f024a 0x554300814f028a) (w 0x1cf42ed82570bea 0x6de26486d508ea 0x9fc44782b90a2d 0x19142c383fb0856)) (q (w 0xe3c38584ab0b5e 0x4940b785ff0e22 0x51436a84c9022a 0x95c2fa81550c02) (w 0x17e423a873d0bb6 0xaa43b341b7836e 0x8221c8c381070e 0x1ada1fdc73d038e))))) (q (q (q (q (w 0xfec12b85f50222 0x12ae02681e888f3 0x226c0dbc1b70c09 0x17d40aa84af07da) (w 0x49425544c984ae 0x89411384c90957 0xf5a264c2570bea 0x227426444e3871e)) (q (w 0x95c2fa83fb08f2 0x6de37181b687f7 0x11e612b85f5044a 0x95c2fa81a30d6d) (w 0x71c12581128993 0xfec30384c90a2f 0x145c23c82570bea 0x95c2fa83fb0c0e))) (q (q (w 0x4cc0db817087f7 0x6de36a83fb0272 0x6dc0f2804d0455 0x95c2fa86d5035e) (w 0x17d4111872087f7 0xfec36a81b704ae 0xae41d885fa88f3 0x17d439286d48993)) (q (w 0xec223cc47904ae 0x132421545178572 0x5142ac858709c6 0x7f41c786fd07f6) (w 0x88430281550c02 0xfec12b85f508f2 0x1c7c2ed81550e22 0x181c0f2806500a2)))) (q (q (q (w 0x78c08f8113048e 0x53c36a81b7043e 0x95c2fa847907f6 0x138e09281e28993) (w 0x1ec42fc84c90bfe 0x1b540db8479043e 0x11e612b85f507f6 0x79409280511111)) (q (w 0x55423c81b10f22 0x1b540db82570bea 0x16ec41941b787f6 0xe843c084b687f7) (w 0x199c33885670b72 0x216c1c684a688f3 0x21c19644498892 0x150e0cd81d68993))) (q (q (w 0x156638a87270225 0x1e6a2bfc247044d 0x153417f45878f72 0xafc31645bb8cce) (w 0x19c2f045f58c4e 0x95c23845e180e2 0x1774034860c88e3 0xd140fb45dd8bc2)) (q (w 0x178603881d883ef 0x1792292c2570a49 0x3d413545ff8e3e 0x6c0a641f183e2) (w 0x53612b82170432 0x18360d985bf03c9 0xfe22dfc04f0b7d 0x7cc2db43f9866e)))))) (q (q (q (q (q (w 0x19160d884868b6f 0x1dc235bc0570f51 0xcc34b46e38222 0x1bf60aa88628d2f) (w 0x10cc23081690a09 0x162c196446182aa 0x165e00985968b17 0x89a385c0130ce1)) (q (w 0x162a388c0ad0352 0x1afc0928807027e 0x165e2cb826e8b17 0x1ab40eb80090239) (w 0x100c09b88068013 0x1c8605682268e3f 0x6bc40e804d10ad 0x1d9e1a5874c8e77))) (q (q (w 0x1dc609280350e65 0x119a3bec03301d1 0x1634213478185c2 0x1ea600987be8f37) (w 0x14ba265c0130995 0x20440e47b98fa2 0x8223e7c1250f7f 0x8aa38ac7270e2a)) (q (w 0x5bc33247d1835e 0x210e05084d08fe3 0x10da225c4fd0895 0xc52166c453059a) (w 0x9c0ba43158306 0x13f603684d088a7 0x1d4242dc50309b1 0x210c26c475184ae)))) (q (q (q (w 0x223e29682689113 0x7922fcc5dd0bf1 0xfac377489b8db2 0x228e0a884369143) (w 0x112192c325064d 0xf9423f43278042 0x12b41aa8496914b 0x165422744978952)) (q (w 0x1e942c4842a889f 0x71c0f1459587ca 0x6cc41041e38386 0x229e0f985e89043) (w 0x42a0d0c5150341 0x58412a485f90be 0x13b2454c2270456 0x5fc13748ab82f2))) (q (q (w 0x1c43d0852a915b 0x22be0f684d88f43 0x5ca458c02b0cd9 0x7cc42a48b3830e) (w 0x177403585da90ab 0x47c0ba48b586d2 0x91c08948b78316 0x7cc2e948b98496)) (q (w 0x10be21787e89177 0x14921c1c76b0705 0x7cc3e6476b832a 0x1c430747cd8be6) (w 0x139c43b46298c52 0x6460c883268fd3 0x1822066c0210199 0x9440664327814a))))) (q (q (q (q (w 0x17c12780ca819b 0x1ce277807290ef 0x44a277c1af0e41 0x66c29247218402) (w 0x22fe1228112917b 0x59c06448c18492 0xccc29b416784a6 0x28c16283a484a7)) (q (w 0x57e0af81129187 0xa5441f82930d01 0x1a0633887288527 0xe041c382a90731) (w 0x20fe20586808e53 0x22520d2c0770349 0x9143884895810e 0x22d60e788b48e23))) (q (q (w 0x86a10cc2570431 0x95c10a421b84ae 0x85e12b8216842b 0xbea17ec3dd05f9) (w 0xf6c46142fb87b2 0xf760d1858687b7 0x1e820f8c25903e1 0x95c10e458784be)) (q (w 0x16de12c85b6843b 0x16ea2dec2570b79 0x6dc3e645bb87b2 0x1f361f584828f43) (w 0x150a2f0c25f0bc1 0x97c2ba454384ae 0xf661ec88788aeb 0x18c2195c2790655)))) (q (q (q (w 0x10f431a4879904a 0x18b42fa85489187 0x166c1fd45498c4e 0x1bca462c6390c76) (w 0x6bc44a46f3823e 0x1fd63fa827c912b 0xf62317c8790c5d 0x6bc3d84879813e)) (q (w 0x15160268544918f 0x40a3e0c1010f81 0x15c0f441038066 0x42601981089193) (w 0x232e02d8105011d 0x334065824f0225 0x16c006800f082a 0x1f460aa87d0919b))) (q (q (w 0x23a467c3c90759 0x1a32008c0930022 0x3fc44548d185a2 0x229619b88a49117) (w 0x5c2456c1fb1159 0x1e62469c18d023e 0x15c3d947998812 0xaa415680948f67)) (q (w 0x121c1b286b0812b 0x1442156c1b30f8e 0x154244436582b2 0xf94449451180a6) (w 0x235601a88688f8f 0x1a9a46bc08503ed 0x21407846a78362 0x1976042865c81e3))))))))) (q (q (q (q (q (q (q (q (w 0x1d4246cc3470e99 0x22d42fc45278a4e 0x22d61a481c48bf3 0x22d246dc6b70911) (w 0x20322d6c3ed0b5a 0xd2c35048b58106 0x237e24586c891bb 0x1e82470c17902e5)) (q (w 0x15bc30047a18026 0xe82471c5fb0bee 0x2062472c013014a 0x3d42ec481984ae) (w 0x95c3b584788bb3 0x19c32444798026 0xf3a0f8c01303e2 0x175a1e7c27704f2))) (q (q (w 0x11e2324c5e501fa 0x1dae11a85fd014a 0x18ec31688b50766 0x11e611a847891cf) (w 0x238a474c1fd1031 0x45c0ec48e391ca 0x19a4427411783ea 0x176607985d883eb)) (q (w 0x1f4073809908f1 0xf4c1d9876b01fe 0x239c1e7835f0732 0x230c31b43998c5a) (w 0xe661cc863a879f 0x21e42f64479899a 0x17b435c85fc8ed7 0x1ae63d285630c6a)))) (q (q (q (w 0x17f2427c01304ae 0x189a43cc5ed01e6 0x22d41d9862d109e 0x17d435585fc909f) (w 0x95c47146ab8c6a 0x1fd41f688da9187 0x1e942b188c3065e 0xf341d9801304ae)) (q (w 0x213c45a83990796 0x1b7c06e43cb8c5a 0x19a435546df8026 0x242334c01304ae) (w 0x1fea355c05b00f2 0x1f4c47244bf897e 0x1e943e4856300ca 0xecc45a85fd014a))) (q (q (w 0xf423e9c01304ae 0x1fec1f582f50fc2 0x1f4e3e9862c8feb 0xe623fdc2771069) (w 0x7e426c44bf897e 0x95c0fa85ec906b 0x1ef446d41f58026 0x2394197837d04fe)) (q (w 0xc542eb86970bfa 0x160426686370c9a 0x199c2e385990ace 0x189c25f86330ce2) (w 0xf2c1cc82570766 0x18b400987d301de 0x18d43b5862686fb 0x95c1d987a50ac6))))) (q (q (q (q (w 0x1e7c29243cb8026 0x27c119832f0ce6 0x17b431b81f50c66 0xf2c3fa801304ae) (w 0xe6423c83890766 0x18420fac62d06fa 0x19404381950a6a 0xcbc2458391090e)) (q (w 0xecc334856f0cf6 0x4c31a862704ae 0x18ca1e5c5e503fa 0x7f41e5887b107e) (w 0x18dc20a86610bca 0x11e41be838904ae 0x4c1cc81f5079a 0x7ac44841f58c5a))) (q (q (w 0x6ae0d586d686fb 0x30c0fa88490c39 0x187205ec3d3017a 0x1941c141f583ea) (w 0x1724458832f0a96 0x175c15f802b0ade 0x4c31386350bfa 0x125442f83d88057)) (q (w 0x5ec0bf856300da 0x1e9445883890cf6 0x184427b802b0b6e 0x189c31a85fd0bae) (w 0x89a015c0130daa 0xaa0d5c2290356 0x2f40fa86ff0766 0xe0e04281e88057)))) (q (q (q (w 0x18ea1ccc1b1024a 0xae0fa83990056 0x21d410f8349090d 0x92412284c50226) (w 0xe660c780ad1092 0xae1e981f50056 0x1bfc01583990c85 0x18b41e980bd03ea)) (q (w 0x18ea015c4cf0b5a 0x8b428240bd879e 0x2fc3fe439984d6 0xac0aa83d31096) (w 0xbd417486f48057 0xd6c1af87ae817f 0xae01581f486b7 0xac1afc4c30d31))) (q (q (w 0x4c35c43cb83ea 0xecc1e586270c5a 0xf2c1af86d48797 0xaa1afc1f50056) (w 0x2fc1e843cb8fea 0xd7c1e581f506b6 0x93442540bf8ff6 0x2fc0fa802b06b7)) (q (w 0xd7e0098788817f 0x426073810901d9 0x7d425d83490c89 0x372015c0bf0056) (w 0x4c07040bf8026 0x386009836e81bb 0x38a06fc01301bd 0x4c1d140e38026)))))) (q (q (q (q (q (w 0xdbe00983a083eb 0xdca1cfc013073d 0x4c1ba43738026 0xdc6009837086eb) (w 0xbfa1d0c0130749 0x4c36042ff8026 0xe96009866c8747 0x14d21e5c01309d5)) (q (w 0x4c33d43cd8026 0x9860098260879f 0x1e921e8c0130b8d 0x4c33343d38026) (w 0x125600985c888f3 0x1f2210ec0130439 0x4c3f344bf8026 0x13ae009866e8987))) (q (q (w 0x1a2229ac0130d51 0x4c33e454b8026 0x171e009881a8b5b 0x17122e4c0130ce5) (w 0x4c1fd45c58026 0x1496009852487f7 0x17022dbc0130b6d 0x4c2ca45c18026)) (q (w 0x16f600985bc8b2b 0x20fa333c0131179 0x4c46246698026 0x19be00986808cdb) (w 0x11e2009c0130cd5 0x159c23c466b8fd2 0x19ce2ae83728ce3 0x17762ee85f90be5)))) (q (q (q (w 0x5c22fcc6e106e9 0xdf4135467b90e6 0x1bbc0a883f086fb 0x1c6233ec18702e2) (w 0xd1c3c94681810a 0x106410087f68d13 0x139c23c41238246 0x11a354c0e30d2f)) (q (w 0x10da35cc0910c82 0x14cc42646c185e2 0x95c11a84cb0e16 0x1b5e02680ea8dab) (w 0xf4a048c05b0121 0x1c2c44746e18dd2 0x1c660aa874e8deb 0xabe15782a90f05))) (q (q (w 0x1c8a186c2cb0619 0x1a723b5c0b900a2 0x494203469d82aa 0x4dc23788068f07) (w 0x12343b941378806 0x10cc22a85608ee7 0x1e2619b835e8ac3 0xe823cfc09b0b0d)) (q (w 0x149c1fc47a5866e 0x18860cd86208a4f 0xdd21b7c33706dd 0x15cc2f647af866e) (w 0x1c5c0f847bd8c3a 0x1f0a0f8c6110bca 0x1782218c43105ce 0x5541cc47c98dba))))) (q (q (q (q (w 0x1f9e27284948fa7 0x14da0a8c1511165 0x158c1db83b507b6 0xf4c2b782890502) (w 0xa0619b82bf07c2 0xec21edc7cb0995 0x1ddc24a43e185a2 0x1fa632380be8eef)) (q (w 0x12523fac05b0191 0x1c2c3d347f78b1a 0x6ec26d443d887a 0x14cc290826b03aa) (w 0x165c265818102fa 0x136e0aa87408377 0x1dda3a0c54d08f1 0xafc1d04777857e))) (q (q (w 0x184c3fdc3370f4f 0x1812403c60f0c16 0x17dc2fd86010ff6 0x150c25283f88c0b) (w 0x15a429080710d0e 0xcdc2b282070ab6 0xc0a3872e87f3 0x12fc06f821b002e)) (q (w 0xf4c365847909ce 0xc442a044a584ae 0x13c42b45418626 0x15a633984788acb) (w 0x12342e24673850e 0x5ec0bf88348b8b 0x20ea0bfc26d04d6 0xaa6184830b0552)))) (q (q (q (w 0x9aa343c1ff0e41 0x96c1e947218fd2 0x1fee2ae84788fd3 0x165a215c7f70855) (w 0x1d42f247f784b6 0x7f42ff84f69037 0xf8c15845ff83d6 0x1dac31688930502)) (q (w 0x4540ba80350c4e 0x1e431586110bc2 0x190c07a85e500ee 0x51431a80510bfa) (w 0x12542c685210456 0x17fc134817904d6 0x13c0268227045a 0x1922134c4cb0a66))) (q (q (w 0x3bc13480750efa 0x89c11685ff04d6 0x132c299804f009a 0x96c04086f684d3) (w 0x132c2ff87ca8ed7 0x13c0268227045a 0xb9422545ff8ed6 0x13442b82688f97)) (q (w 0x206a134c76b009e 0x1b342f6887901f2 0x187411385ff04d2 0x8722ffc04f009a) (w 0x63443a46cd8336 0x150c36e88188ed7 0xdd41a7833a9037 0x8bc085483586e6))))))) (q (q (q (q (q (q (w 0x8c444480de907f 0x13e403681ed03de 0x132c1d285970b82 0x86411784d8909b) (w 0x22ba427c0db09fa 0x213c25f83cd1086 0x213e26584e90e5a 0x213a3e5c15d0f95)) (q (w 0x8c40f7802d005e 0x14b4136826f109a 0x834135484d8e16 0x756095812d03aa) (w 0x21c2106c25f036d 0x2a41144105820a 0x2b4063485f849a 0x21ce0ff811290e3))) (q (q (w 0x22260ff81a303c9 0xf7a447c17902e9 0xf422fcc0710bf2 0x62408948819102) (w 0x68c4698171115f 0x179407a85fc8347 0x1c4e38986329163 0x1b023d7c2870f5d)) (q (w 0x55421942e785ce 0x97634b825c8d83 0x22ce09985b10225 0x1aa245ac1250ddd) (w 0xdca106c0d3041a 0x1b5c362437380d6 0x1d0c37c46a9806e 0x1b5e37b81b70102)))) (q (q (q (w 0x6dc12b80b30c31 0x22f60db80ed0dae 0x1b5c12b87650c31 0x22f405981af03d2) (w 0x6dc12b86d70c32 0x6dc37b80810dee 0x6dc069825a836f 0x12fc34f8524836f)) (q (w 0x197614a865c8c33 0x166c43c88df0c89 0x8b401b80b900aa 0x1bac2ce88570492) (w 0xfb4099811303d6 0x226c0f481e51112 0x18ec03b84cd0362 0x1b9a2cec5e5099a))) (q (q (w 0x17942ce869f80ee 0x3d424f459d8362 0x15142fe848b045a 0x1b9c44380810b7e) (w 0x7f404481b10cba 0xfb40aa8714893f 0x127c134889b03ca 0x133431d80890362)) (q (w 0x22cc0f442698b3a 0x5840d885bf0c1a 0x191402a88270efe 0x6dc1348626893f) (w 0x1dfc0b088b284d3 0x127c25e84ce8b3b 0x72408986eb0c1b 0x7a40f28133093e))))) (q (q (q (q (w 0x18342a241338362 0x209a099c2690266 0x6c40f281e90b3a 0x58c39a845c8363) (w 0x726467887882c7 0x692134c24d0ff1 0x29c3e041a583fe 0x48e0c9812288bb)) (q (w 0x4a0c9c2570ae5 0x97c36f401384ae 0x58e0b1845a84bf 0x158218fc037063d) (w 0x5a422f445b82aa 0x2ae05585c2893f 0x1ab22b0c1f30be5 0x22ac2f045738dba))) (q (q (w 0x114e0bc84528b3b 0x17b2012c2370049 0x1c4c4404237813e 0x32a2e1c6330c72) (w 0x4f443a416782ce 0x2943d3460d90da 0xd240da84888cbb 0x18dc32688508913)) (q (w 0x1b760f986088daf 0x206236fc1f30c29 0x60c2e8471583e6 0x1e446546038c06) (w 0x1e9e33086aa8ecb 0x1e423e0c1830b81 0x47e08f86f30272 0x1892379c07900b1)))) (q (q (q (w 0x90e38785eb0486 0x3822f5c18d115d 0x1dc196470f850e 0x11fc0ca86e68ff3) (w 0x214623a83e307de 0x50e090818d0285 0x3ee2f680fb0bad 0x1362440c02705fd)) (q (w 0x4b425c81bd02ba 0x20520aec26d04d6 0x86410b801b02b2 0x85e17286bc837b) (w 0x21c2370c6e10ead 0x6d442b475780b6 0x396072825a90e3 0x1eda338c67107b1))) (q (q (w 0x9ba444c28707ca 0x12c064489b81e6 0xc9c30748af80a6 0xa261448834864f) (w 0x27e04f82330b79 0x22f616d82e30849 0x1442255c1b30955 0xe541c048c387d6)) (q (w 0xcf43d648c5867a 0x1eb607c85ec867b 0x5a60e381690225 0xabe41682af04f9) (w 0xdd217fc54d05fd 0x21ec13e482d8ff6 0x2941d0486590ca 0x1a541ba487b866e)))))) (q (q (q (q (q (w 0x7a409f889c8d2b 0x1440d8489d83ce 0xf823c2c78500aa 0x21aa465c051009a) (w 0x203220dc8570836 0x11bc201480d8b7e 0xeb425d81c488df 0x14441a583410906)) (q (w 0xadc0a0841c838b 0xade040825a8283 0x1484137859d07bd 0xfc21a0c53309f2) (w 0x12ee092825b0f16 0x12ec1f5873b0c45 0x12ee37b8257024a 0x1bbc072c0e50991))) (q (q (w 0x1bdc25d859d824a 0x12ee0db82f904b6 0x96c0db82f90b39 0x167c2d787728b3b) (w 0x18ac2ef833710a2 0x20439e81eb04ae 0x168c040881d04b6 0x96c2ce812501ca)) (q (w 0x39612c86110976 0x18ac31c88870a91 0xfbc3b680270c6a 0x6dc17c81b101da) (w 0x222c1cd80e5112a 0x20412d865f0152 0x1fc411540a984b6 0x2a407286328363)))) (q (q (q (w 0x5bc07640a98dee 0x8ac45485b103c2 0x2a4059825b035e 0x184415b84af04b6) (w 0x2a612b861d04b2 0x39631a86710c4d 0xdca12bc3c9113d 0x70437342b7871e)) (q (w 0xdce15c875a8383 0xc2a1c7c1f307b5 0x10121fec17507fa 0x1562098c13d0262) (w 0x83c1e6440582ca 0x1bba25dc4bf07b6 0x155c41a4549806e 0x138c20282248b3b))) (q (q (w 0x1b8a202c12502e2 0x121a0abc15700ee 0xae4109459f8ec6 0x233c1e4832f075e) (w 0x8e611c83fa8427 0xbea21ec48d0879 0x99c23545df8e82 0x1bec31c46238952)) (q (w 0xc1618286388dc7 0x171a1b0c3610ef5 0x1634212856f0962 0x1bee15f80a9092a) (w 0x18e239dc03301d9 0x1d5431c473d8ffa 0x1d5625e877a8e83 0x1444242835d1092))))) (q (q (q (q (w 0x180c3fb435d836a 0x4fc04b46038ac2 0x19ba04bc141083a 0x1044189846b04ce) (w 0x179209fc70b0b32 0x1f9c235406b80d6 0x174407a85ce8283 0x3f407b85da8823)) (q (w 0x12342e340fd8822 0x8d410c4411866e 0xb041d0441d814a 0x12743e642c18146) (w 0x62444b449d8b26 0x174638086388b9f 0x18e21a2c3450c71 0x6b431c41a7834e))) (q (q (w 0x126e24d8638835b 0x18e2242c4850c71 0x121c31c44838906 0xfae1f58638890f) (w 0xfc20dac1b50c71 0x126431c43f188ea 0xd0e1a186388933 0x18e21a5c34b0c71)) (q (w 0x6cc31c43498692 0x176e34c86388367 0x18e21f7c47507dd 0x1f8431c45938b26) (w 0x196e32d86388d33 0x18e2380c7db0c71 0x1fb431c4763907a 0x1f6e42486388ee7)))) (q (q (q (w 0x18e236cc6d90c71 0x1a4c31c44a18942 0x1e463c886388d27 0x18e23f0c7e50c71) (w 0xf7431c46458c8a 0xf561ea863887bb 0x18e20fbc1f70c71 0x216431c45bf8b7e)) (q (w 0x1d9e3b386388fcb 0x18e2336c4750cd9 0xab431c47cd8f9a 0x1f9e4108638855b) (w 0x18e23f6c8d70c71 0xac31c45118a22 0x1fc642586388057 0x18e20d5c1ab0c71))) (q (q (w 0x1dfc31c47f791ba 0x19f623a867c8eff 0x18e2382c7050c71 0x209c31c47038e06) (w 0x181623a86048ffb 0x170a099c1330c71 0x1a9c31c447588ea 0xd6e1ad86388b87)) (q (w 0x18e2244c4890c71 0x230c31c411f823e 0x207643286388d4f 0x18e2406c80d0c71) (w 0xcf431c482190e2 0x209e4628638867b 0x18e2255c4ab0c71 0x71431c47858f0a)))))))) (q (q (q (q (q (q (q (w 0x1e2e3c58638838b 0x18e241ac8a10c71 0xd7431c459f8b3e 0x127624e863886bb) (w 0x8c410a815904d9 0x7bc0f681d109b2 0x18b20f6c4e90a66 0x193418a4215866e)) (q (w 0x18e605380fa862b 0x1d2e3a580a90f39 0x19b431680a90c75 0x2a41dc86708cdb) (w 0xe3e12c838e8153 0x141411686ff01de 0x19c40aa86348ce3 0x89c116838e8ce3))) (q (q (w 0x72c031479d80ae 0x16404583630182 0xe6202cc2270702 0x1ab40f985190a5a) (w 0xfc4201811502de 0x1d7402c8195036a 0x3bc37c82590f3a 0x3b4338841f0dfe)) (q (w 0x1e7202cc0b30106 0x18e05986ff01de 0xe041c481f30cdd 0x164031840904b2) (w 0x1da430840598106 0x2cc02c808301da 0x18e1a3872280b3 0xf32045c0ef0ea5)))) (q (q (q (w 0xf943cd40c18336 0x102c1fb4363892a 0x19c601780e287ef 0x123441982170969) (w 0xf5e3fd83d6842f 0x4840c5803302e9 0x80e0e382028d5b 0x121a37fc055090d)) (q (w 0xcbc2414753832a 0xff417584728ed3 0xbae01a83230612 0x49e086814f024d) (w 0x18b21fec4f70f79 0x195c2544237846e 0x1eb42f2465783e6 0x144402781f68f37))) (q (q (w 0x9c399479d860a 0x1d4e24587528f5b 0xcce19983570b8d 0xa8e151828507e9) (w 0x1c7a3fdc69107e1 0x156404a45498a92 0x22e40988109052e 0x217c01b804f0096)) (q (w 0x1a4442b886b02e2 0x2cc2a483f102aa 0x22e42824095899a 0x5bc45c858e8213) (w 0x25409080b30212 0x14140b7858e812b 0x7cc13541098166 0x20f605988608263))))) (q (q (q (q (w 0xfc401b813702e9 0x14642968130826f 0x18442c781d9045a 0xbe40db8137022a) (w 0x1aa407786ed10aa 0x2cc076856500ca 0x1bba09bc7cf006e 0x15960aa81b787e2)) (q (w 0x2cc43085eb099d 0x4dc2b2809502e2 0x5bc41e81128acb 0x21522b2c5650242) (w 0x1d2c1ed858f8dda 0x144074872301de 0x1d1c0b986650442 0x163c37a4665845a))) (q (q (w 0x1bdc116866502f2 0x424348458f826e 0x221c39585688ccb 0xfc437b862b0dda) (w 0x16dc40345698cca 0x3ac04c80b701de 0xf4e1e9856301da 0x18ac1e980650ad1)) (q (w 0x5d40bc86650dee 0x159409b858f0212 0x1fec45a4095812a 0x4dc2b28095024a) (w 0x4de0f585a28213 0xde61bc83950d09 0x12121e9c34b0e45 0x120a2b2c42707c6)))) (q (q (q (w 0x173419d45698916 0xa1c339882d069e 0xe9425f8015005e 0xd3e26284868677) (w 0xf82262c4090ee9 0x1c122c7c6a70696 0x173637c8051009e 0x44a22ac4551145)) (q (w 0x5d222ac45511a6 0xfac2c54665831a 0x406080877c8d0b 0x190628786410da1) (w 0x13e4137845301b9 0x2e43e846918a66 0xb405180de8da3 0x199609086648ddb))) (q (q (w 0x165a37bc8bf0355 0xe42382c18301ee 0x21840894391874e 0xe9e0aa87190e7e) (w 0x1a2a19fc33f1061 0x1cae116863b0fe2 0xace28782b31055 0x64a042c0850d11)) (q (w 0x131424240f981f2 0xf54167881c890b 0x20743ee42cf87d6 0x27c30e44c584fa) (w 0x12f406785ed0c5a 0x122415887cd0096 0xbb417485110692 0x1a0c22b81450e02)))))) (q (q (q (q (q (w 0xfac34c82cf098a 0xd2419e8592813f 0x100204fc09f07d6 0xa7c25340cf80ca) (w 0x1ed2158c40d07ea 0x96a167c25b0e72 0x1efc12d433d8e86 0x6c412d440d8cbe)) (q (w 0xb3c20681df03ba 0x964308833d0cbe 0x127424d87cc8363 0x54261853683bb) (w 0x1e342dd839f0742 0x6c419b838d0716 0x77e0d88696802b 0x63423984cd08bd))) (q (q (w 0x2641d3410d821a 0x9661ef852b004e 0x6c40eb86e5017d 0xb3e0d887d284b7) (w 0x1412165c2cb0b65 0x220a0a9c24902a6 0xfb4157867f05de 0x13418283d50e82)) (q (w 0xdd2157c05500a6 0xc160d885ad03a6 0x1e2219ec3e50c7d 0x4943c5439f8362) (w 0x20e041809e87ab 0xf7a206c0a70ef9 0x115e0d881310c8e 0x9ba1e7c1b1079d)))) (q (q (q (w 0x6c4136426f8362 0x2fe0d880be84db 0x37a06ec1b101b9 0x6c407140df8362) (w 0x75e0d881d681c7 0x9aa0ecc1b103b1 0x6c40ed426b8362 0xe960d883a483b7)) (q (w 0x1c2a1e6c1b10799 0x6c4130445f8362 0x12260d884ca84c3 0x11e21e8c1b107a1) (w 0x6c424a44798362 0x126e0d8856e892b 0x124a24ec1b1097d 0x6c436444938362))) (q (q (w 0x13160d885ca897f 0x211a265c1b110b9 0x6c42a545378362 0x15be0d885c68a97) (w 0xfea2d6c1b10b91 0x6c42dd43fb8362 0x16ee0d885c08b67 0x19a22cac1b10b29)) (q (w 0x6c433745c18362 0xe660d883988b8f 0x45a1afc1b106bd 0x6c41be41178362) (w 0x165e0d8859686fb 0x7c22e4c1b10f79 0x6c40dd41f18362 0x172e0d8884e8377))))) (q (q (q (q (w 0x22b22e2c1b10b89 0x6c40bf465f8362 0x19a60d8867282ff 0x752337c1b11099) (w 0x6c414041d58362 0x19ae0d8866a8503 0x1dda215c1b10855 0x6c430c46738362)) (q (w 0x11d60d884748c33 0x1f0233fc1b11135 0x6c41ed46838362 0x9760d8825c87b7) (w 0x3920aec1b102b9 0x6c41a040e58362 0x5060d881408683 0x12ea0f6c1b103d9))) (q (q (w 0x6c42ef44bb8362 0x10460d884108bbf 0x4fa21ec1b10879 0x6c432b413f8362) (w 0x4c60d881308caf 0x20b211cc1b10471 0x6c406046898362 0x19c60d886708183)) (q (w 0xd8a34bc1b10dc1 0x6c437a43638362 0x260d880088d33 0xcea199c1b10665) (w 0x6c4348433b8362 0x1b260d886ec8d23 0x1c12370c1b10e41 0x6c41fe46e58362)))) (q (q (q (w 0x6c60d883d687fb 0xf3e1e787530799 0x7c21ebc45908b5 0x16404a41f18bb2) (w 0x116e1978688812b 0x22ea2ecc09b0b79 0x1bb62dd826b0306 0x32237ac4890a66)) (q (w 0x15f4327470180aa 0x56c0a5457d8b82 0x52e15f8893084a 0x8fc31284ef0be1) (w 0x1fba0adc22d0462 0x17c609284ef806a 0x9ac10c81eb0e61 0x1c3c24587688433))) (q (q (w 0xb0c0a446258cc6 0x14940e8849c8293 0xb0e00b881483a3 0x946010825101a1) (w 0x153e27f854f0631 0xbfe14382ff08f1 0xcb2310c6210c29 0x1ad409841c18382)) (q (w 0x135403946b58ea2 0x61e0c3864280e7 0x44a030c06104f9 0x143a128c05b04a2) (w 0x40a1bcc40106f2 0x4e40af407d80fa 0x18ea0afc17502ee 0x21e41a380af0392))))))) (q (q (q (q (q (q (w 0x204c00787a68e0b 0x70c0b3400f878e 0xd1c379800f0196 0x21e445880ef00b6) (w 0x1c1405784af0c86 0x3e077803f10f2 0x3ea01fc31d0611 0x22e045879b00fa)) (q (w 0x302065c23507f5 0x1fd20b3c66704c6 0x9f20e1c2ef05e6 0x21e407781c30d02) (w 0x22c15380551162 0x15446642ef86ee 0xc3c2ef43778d56 0x9fc313800f0c5a))) (q (q (w 0xffc45781e8878f 0xbc41e386350862 0xe04359866105e6 0x22c4077807f05de) (w 0xa64045800f10f2 0xc94267407f854e 0xbbe32188b1072a 0x1694274841d0bf9)) (q (w 0xcbc0cd848d08fa 0x22c403c8381013e 0x1844007862d0c3a 0x70a179c08b0c76) (w 0xbcc14c43c780aa 0x22c03f82ef054e 0xbbc2ef863485df 0x189c007862d061e)))) (q (q (q (w 0x2640e142ef84fe 0xca417381450d9a 0x3bc21883eb099a 0x18442ef86350c3a) (w 0x18b4313830f04fe 0x22c443c82a70532 0xca20e1c00f0116 0x18d40e182f108a2)) (q (w 0xc3c13f807f0bbe 0xbbc007862d0c4e 0xf1c1c3407f854e 0x22c4330887901de) (w 0x22c458807f00f2 0xa9e0c084d88387 0x1fc0e180790709 0xc7203fc08b1162))) (q (q (w 0x22c32188b10e36 0x51446a407f80fe 0xb9e325835e8387 0xbbe0f5889909ed) (w 0xbbc34c803511c1 0x14942de8195028a 0xa841a9831685e3 0x11ac23485c105c6)) (q (w 0x1934178826504c6 0x117c2cc803b05f2 0x122c246880c84c7 0x12d43cc84a88543) (w 0xbbc34c81790542 0x18ec11a841d032a 0xb9c1318637099a 0x1ba43658643014a))))) (q (q (q (q (w 0x18cc22f85af0fd2 0x18b430e807f0bfa 0x133a131c08b001e 0x61c33b8113049e) (w 0x114154800d031e 0x8c07780350082 0x190c1cb839504fa 0x22c131887900fe)) (q (w 0x22c2020c08b1162 0x123440140458116 0x1f0c13b87d8849f 0x18ec127843b07de) (w 0x3c020845f0b72 0xbbc25442638c3a 0xcd40ca81990aee 0x110c22286fb08f6))) (q (q (w 0x1fa42d0863507ca 0x63c2394199891a 0xe242538409099e 0x1234321807f04c6) (w 0x16e412781990876 0x18cc22f85af0c76 0x3c31680410c4e 0x66604580450c3a)) (q (w 0x11ec248848f0cf1 0x1f8c308819b081e 0x11043db827f0506 0xf442c083e5087e) (w 0xa641bb837e849f 0x3bc3e1827700f2 0x1092131c64310f2 0x93e1f282bf049e)))) (q (q (q (w 0xd541c984ff0abd 0xc4418985c10952 0x10ec412846704ce 0x102c127863504c6) (w 0x18b41f7808906d2 0x162422f85af0b32 0x189c31987e90b42 0x104022861d0332)) (q (w 0x22631b800f0116 0x1e402d87010eb9 0xe5c33084150046 0x190c0cc84cd0112) (w 0x10404580ef10f2 0x1e43a04089808a 0x10602080450112 0x58424d84370c69))) (q (q (w 0x15406381c70226 0xe04049800d065e 0x16c03c80ef0d56 0x116313800f0c5a) (w 0x1024253845f0b5d 0x133c0c7838908e6 0xac022863b091a 0x8c17a82e90c82)) (q (w 0x1fc007841504fa 0xae1d980410e36 0xce2022c3970209 0x7d41d0842506a2) (w 0x11e43f485670b12 0xb6415f82f70876 0x2641f986a70c6a 0x1842044c6270c5a)))))) (q (q (q (q (q (w 0x187404486e70cce 0x2640298841045a 0xac01180c901a2 0x3bc1b4804504fa) (w 0x1e403f808b001e 0x190c02d80410e36 0x22c404588790116 0x914063400f8116)) (q (w 0x9243ab402b80be 0x22c400780ef0042 0x1ae2010c64310f2 0x44c00687650272) (w 0x1e402d802b0192 0x22c400780ef015a 0xae010864310f2 0x9f408981a9067d))) (q (q (w 0x1e402d8105001a 0x8c33087a7015a 0x21e432180210056 0x16400780ef1162) (w 0x134c1c3400f801e 0x742154021870a 0x7ac1ed401b8036 0x8e1e485ec803b)) (q (w 0xae167864704b1 0x10637b82490355 0xdf200dc01b01bd 0x4540ec4045846a) (w 0x1fe32c862c80bf 0x1024256867508e1 0x22e0c481268113 0x14aa049c48d0a4d)))) (q (q (q (w 0x11e4273861100fe 0x14ac40340c78c56 0x3460bc826c8193 0x1272082c15f0659) (w 0x6cc373412780e2 0x2bc3ff413982ae 0x2642d800882af 0x57e1f484df0af5)) (q (w 0x41609281c10209 0x41207cc1fd01f1 0x127406f8065004e 0x1fc0b0c47909ce) (w 0x184438a863a8333 0x14cc266861d049f 0x98e0cc82598912 0xfac04f804f0db1))) (q (q (w 0x22443c182ab052e 0x762136c3eb024a 0x135411a86990e6e 0x834338802d09ee) (w 0x1484052861100e2 0x18ac23c84e70912 0x5142de41d9801e 0x7640928171046a)) (q (w 0x29432183f3031e 0x202c3f2429981a6 0x133414c863a8543 0xa6631682630c3a) (w 0x22154c0390209 0x8d435a42d98256 0x224433e887285c7 0x18aa091c1250246))))) (q (q (q (q (w 0x27e0328071013e 0x13340b8826d0271 0x4e60c781251122 0x4c12e8027019d) (w 0x197c118883e819f 0x5fe26884dd02fe 0x1742173c1ad0fc1 0x196c185816f08da)) (q (w 0x77443f42e98dc6 0xa4413e82ef8686 0xfac40b86a305d2 0xba4177831a85d3) (w 0x222174c3eb0d46 0xea44158389022a 0x8d41ed40898a1e 0x34c2f8864285df))) (q (q (w 0xbc614c82630c4e 0x18ec03f82350125 0x1334007862b0c3a 0x98c17886110c5a) (w 0x63c0c882ea8127 0x3bc1748191806a 0xbc443c84cd0646 0x190c14c86270126)) (q (w 0x642049c26301a6 0x6042e541918646 0x1b412e85b7005a 0x66c35a825b0462) (w 0x189c30884f70c6e 0x664049861d014a 0x33c30e425b8c5a 0x18b40cc825b018e)))) (q (q (q (w 0x1942da8688818f 0x162c1f188510666 0x59a067c00f0c56 0xaec067861100e2) (w 0x159c2d083a10582 0xcdc23c87e9073e 0x189c30e862d00fe 0x3c315809301a6)) (q (w 0x6426840cf818e 0x1a24071856b000e 0x10441998065077e 0x13e42c583e310a2) (w 0x159c1d082dd0912 0x2941cf833708f2 0x3cc06987e90b42 0x6630e800f0c56))) (q (q (w 0xae42ae80350d29 0xfe42a183a10a3e 0x6430884f700e2 0x18b4321807f066e) (w 0x18ac04980d30c3a 0x6606780c7001e 0x31e12e802706f1 0xa9a067c0930c6d)) (q (w 0x165c27e8231045e 0xb427b861107b6 0x66430e825d0026 0x59e3168627019e) (w 0x13da12dc0350595 0x195424242638332 0x45427a81950e06 0x27c12f86510b0e)))))))))) (q (q (q (q (q (w 0x18ac05283eb0c22 0xfac30e829304c6 0x6640b380190126 0x31e063885484bf) (w 0x31c12d86e50bad 0x1c400940c7852a 0x33c063862b0c22 0x187412f819902ce)) (q (w 0x175401a8400818f 0x12ec37280650c52 0x186c318860f03e6 0x24c0b38199018e) (w 0x33e1f1858a818f 0x7a20b3c1250e65 0x38c03281998366 0x13e40928167004e))) (q (q (w 0x187405286850912 0x1a7a0b3c0930032 0x640b385e30366 0x20d207ac0c701ea) (w 0x122429085e1022a 0x18ac308801909ee 0x1fca0b3c0c7001e 0x15e42b883bf07ce)) (q (w 0xb426e84df06a2 0x834338865d03b2 0x187403f863501ca 0x1c443c80bb0c4e) (w 0x122427c862b0c22 0x1fa42c484790ace 0x641f9800f01a6 0x18b406380f502ce)))) (q (q (q (w 0xaac03080968177 0x18640e83eb0e06 0x44a04bc7710c85 0x59e1f5845905ce) (w 0x86c0be81970585 0x8d440286af083a 0x14b407181670c76 0x146c28c84e70d96)) (q (w 0x45409085e10a3e 0x1fc27b865300c2 0x187431686430c6e 0x3bc049841f1162) (w 0x2ec00c80d310f2 0x18ac07a861100e2 0x1eb200cc0c7001e 0x14842f08061822a))) (q (q (w 0x1fc27b820d0912 0x3c315861100e2 0x6606380f50032 0x1a42049c0270619) (w 0x4941548065026e 0x44a05dc48901a6 0x1940c281c10252 0x9ac348815b045e)) (q (w 0x173c0f5881904de 0x118c09284cd1122 0x122430e85330076 0x16dc30b403b8176) (w 0x1ba410b40bb8f52 0x26c2978353054a 0x1c5429b8657097e 0x13dc11a848d05c6))))) (q (q (q (q (w 0x1874266863b0c22 0xee00c839b0076 0x233c19780cf08fd 0x264107863b0bda) (w 0xdf40b082350466 0x22063c4eb0a5a 0x26118822f0302 0x13dc0cd81310cde)) (q (w 0x14842d080c70c22 0x13ac24487e90a5a 0xec30e86370c4e 0xee00c83f301a6) (w 0x604016802f0b95 0x31e33783a502fa 0x9b4067c4f707b5 0xec266863b046a))) (q (q (w 0x27c06340f58c3a 0x3d431b86850c22 0xee313803b0c3a 0x1b9c464805307c1) (w 0x204c3ad4053824a 0x644658052813f 0x1b3c2f640538076 0x18ac038879f1036)) (q (w 0x13dc0cd875b0c82 0xb44029861d0c22 0xec2c780190076 0x7ac2cb403b8032) (w 0x3d60f984ba80a7 0x18ea094c34b0b25 0x4de1d984cd10ce 0xf2414e86d50c75)))) (q (q (q (w 0x56e43c83b31026 0x49433e86870b45 0x34c00786431162 0x1c406041678076) (w 0x59c060c61109ee 0xec007861d0c56 0xa44190830682cf 0x640b382d1013e)) (q (w 0x34c01d864310f2 0xf0c1e48128813f 0x21e400c877310f2 0xee04f803b01a6) (w 0x18740b0809b0bd9 0x13ac29683fc813f 0x59e1fd86168253 0x27e04f81290c39))) (q (q (w 0x4a61f884170d7d 0x187422f852d049d 0x18da094c03b0252 0x16e431a863b0faa) (w 0xf24409812908be 0xecc01d8019013e 0xf24065863a813f 0xecc04f861d10f2)) (q (w 0x232204fc01901a6 0x220439940cb86f6 0x32c31383ab0572 0x1e0c092809904fe) (w 0x6404f83f102c2 0x4a601d84790a9a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910736390),(4,6287826782410755496058979652878385),(7,1761313),(8,55616786528941771532173456),(9,409860003831472150),(10,7018540701569695622919586365095942),(12,127008224264223),(13,86442144147048117584379915),(14,12415631392),(16,968387732626915470),(17,139103053766684),(18,14020088509751536082989),(21,71031291376486988984352799),(24,351289568034635782),(29,129208119935007),(31,954876934013198478),(32,842265499832369266),(34,11806956639301738651680),(41,12415533088),(44,14429937823),(46,64382089098023535004270728),(47,1396207697464320022),(48,128655343017999),(49,1053962723758031002),(53,83568722632727),(57,3173083188253604003846),(62,118208171548817),(63,119859249930267),(65,1058472920454783090),(66,1040451924875927735),(68,571996610391686173595617656887),(69,1085493966584332461),(72,7969714102104837243016),(73,1053962173465280527),(74,8523238035251233284211),(75,70730683775565250262450209),(79,1040453022440644639),(84,4612167953620597448730),(85,986375740105891990),(93,1135007165615308832),(94,138554573144173),(95,1288047087694594070),(96,819718359938981919),(99,34155069255419537026965526),(100,470998320466051795553780915749505871372314),(101,968389931717550246),(102,76472675437228434505547921),(103,12214304800),(104,175933739204640),(110,1288047087694561294),(111,1288047087694594062),(112,1540279456911474758),(113,1288046537603203086),(114,1053955568677117978),(120,1035948325248549047),(122,265742616732360726),(124,175925820104729),(125,10470162465),(126,86871620321313),(128,87421711761553),(129,87421443293329),(130,127005875159182),(132,8523359635189951357043),(133,222104838832168),(134,8892384613398117712041),(139,1396172513025007638),(143,1058448729051570290),(145,596756922297770343022726357107),(147,391843406298734618),(148,571993285513546301833593749535),(151,113652309221987349571502152),(152,175925887426592),(153,102816619053134),(155,1711500364383936571),(156,72846303955387251690709106),(159,508955141706686497),(160,62129386946608),(161,8892375605647496257672),(164,13355924648407215857675),(165,896300930824261719805153853446),(166,94911671576630870917136428),(168,129204227285134),(169,129205167038621),(171,8080619758073603629206),(173,8154447255767018332193),(174,117279825469335655615528992),(175,513468638280368134),(176,1040432121384263706),(177,1080994218401956027),(179,9297978731509888548918),(180,130304812982440),(191,11806181937145454870534),(194,4132304886632550826000),(195,97318390186017),(200,623994626214472011642167337105),(201,1441184320109936669),(204,100616455241842),(208,4206118886174890213382),(209,8892172917275649982630),(210,12282405017),(211,100617462112370),(213,846779545558401138),(214,12148170866),(216,517963990832963606),(217,12282388594),(218,12550824050),(219,8634116675671562698867),(221,34458555084417158242156576),(222,777458383419313630123598946344),(224,127005875413142),(225,132505043869739),(226,15168397426),(228,9335038905074752634913),(232,18136064266755552825303066),(234,792375319070627035314632597536),(235,1396146674501828630),(237,1396146124410372118),(238,1058472920119418994),(239,287),(241,103916131229862),(246,1072173342002614473207792746519),(248,8043600157041653940255),(250,1558296054712582170),(251,986406526230118514),(257,103916265455784),(258,12416630936),(259,3449203),(262,247715023680618510),(265,503678055741790088286143465109240276279323),(266,119854485659731),(267,940872213031908473189024890908),(268,6491148554827686996450446789574682),(270,32438948806682),(283,119857236893723),(284,563013181514407965),(289,138550948626493),(296,626464157440065782947870089361),(297,34759827421229969580310534),(299,1139531115805499549),(300,132503634886688),(302,409860003831472142),(304,563013732679909480),(308,1139531114798792861),(309,175925887434784),(311,175925618933792),(314,220457719136328),(320,37783175096029308653264927),(324,846853145309220564802562342919),(326,25995004526041467670028294),(329,1080990919330291919),(333,70730646931632093518160014),(336,71032915316054894205812850),(337,13208332681419567013961),(341,127008761258150),(342,9298154424128266035314),(343,8486488680432690905202),(344,13873563895874768879689),(345,1040455773166624969),(346,1134993975368638494),(347,1540278906014588953),(353,3910943954999190028303),(355,32039633624114613744893962),(358,1085496716705767594),(359,1441281085924638752),(361,119861063303371),(362,1053963273782280396),(363,1053962173465305230),(364,6287799533827022899667315519225895),(373,623994626214472011643241201809),(375,68723436617760),(381,12322906976431257542726),(382,12322888959833724805134),(383,463918595677175822),(386,6936868843000473018281953585455155),(390,1053962173465280654),(394,1657451114293485585),(395,3099417838839076028432),(398,116562259992721),(399,8634112174271495790751),(402,132505379938449),(403,8043618185727237677083),(405,117112015798416),(409,517967839459205205),(413,282281462117727569246406565910),(414,8855491060922825105507),(416,15975272211790069760031),(418,120410953375858),(420,14430134386),(421,14698569842),(423,995410979054829682),(428,15772123323),(429,139100771557490),(430,15168135282),(431,50583642456090),(432,138554908549309),(433,517973337956999210),(434,34456378341592113569161256),(435,73752592536779443454320793),(439,12765664863547799822362),(440,1540279456911474710),(441,14765744203),(442,1540278906820018198),(446,1441278886632980512),(449,118209782366374),(455,4026982432),(456,8154447287109207810198),(460,1441254696504721440),(463,517964540790104090),(464,1558295504352788506),(465,2213825479221526577166),(466,17594266599438),(467,129205166882958),(468,1040455773166624934),(480,1139531116342476954),(482,1058466322848104590),(485,37782916774058281973399612),(486,30790016974870),(487,7748145969697802084374),(488,420),(489,1053962723153625202),(490,127005875232882),(491,1058470169796780186),(492,12765628834750780792858),(493,4026990624),(494,8338770595064497520754),(495,10551929453568162258958),(496,1058466323049865370),(501,129208120270962),(503,15436898419),(504,15705333875),(507,13208386732862775025702),(509,68727195009084),(510,1441254147555033120),(514,1040434330542162090),(518,87971601817745),(519,1612345298024587305),(520,563013181917323351),(522,139103053611165),(525,9298217461877927280794),(532,129204025663563),(533,58830449360938),(535,130305953980587),(542,563013182924087356),(547,13577366650333038239821),(548,7626495531045867648397989466505256),(549,33853944816841031007174696),(551,37480832969660159670714408),(553,11140472847),(554,8892389100503392747690),(555,3210003715041821712398),(556,139103993348269),(557,116004315774998),(558,100615985537169),(559,413),(560,1135039063265132731),(567,1085494518957351078),(568,11437499272096421175334),(570,1053968764360261670),(572,428),(576,16443400371),(577,134155586912370),(579,134154512908402),(580,432),(585,114859759342609027713007676),(586,424),(587,113652751979875015265288244),(588,139104664330354),(590,17594266632214),(591,1135037413930401981),(592,1135031362992357490),(594,264937304471315608136763826202),(597,127005875200114),(605,2176968032515577339926),(607,4612208486565724749856),(609,1504253408134668358),(610,4243215057748501389391),(612,1040449723772100767),(613,175930249486368),(616,26105430022),(618,26373865478),(619,26642300934),(620,213308745809960),(621,1139543212648317115),(622,27179171846),(623,27447607302),(624,224853617901608),(625,127005942538418),(626,3481969),(627,3514655),(628,3547451),(629,3383355),(630,11811479567),(631,132505044041873),(632,3383583),(635,1491001),(636,3547423),(637,216057524879400),(638,1751930493697449994),(640,213310893555784),(641,3186983),(642,12617998506),(643,3252597),(646,120407261962393),(647,127008090284239),(648,15167873138),(650,20602503174),(651,120410617364555),(654,3449143),(656,3547447),(657,1044962121573064870),(658,32989308665882),(660,1053962723153674399),(661,10551929453568162258970),(665,3547457),(666,68723436568618),(668,218258695880776),(669,3285347),(670,824258249557745814),(671,222657078026316),(672,1837530776011939919),(674,12617998487),(676,8855477611153683955871),(677,563012083009781840),(678,3514703),(679,4132449019414960472080),(680,27506272503542194532073478),(682,3318109),(684,102816753746090),(685,3449175),(686,3514711),(688,100066161795102),(689,3416411),(690,109416789487935323655462954),(691,3514715),(692,124258907758706),(695,63779392733266),(697,176475307655206),(698,11437373169657520209951),(699,3874280172425214066732),(702,108206793631063079668613158),(703,1139513522210095258),(704,3449191),(705,3481959),(708,3416427),(709,131956899332279),(710,3481963),(714,517972787932512298),(715,3758489632),(717,138553096110173),(718,123323051687098434535866390),(719,7748465774756885626994),(723,86441553801710807428620317),(726,63779258556504),(728,102816753819802),(729,409871001766641678),(731,3691380768),(733,4026925088),(734,32989308600346),(735,16375799922),(736,62129319903288),(737,8523287577596651708530),(738,68727195140188),(739,6980042808),(740,1441254145809383456),(742,8671010159967536889970),(743,132506923147430),(748,270248416054075421),(749,103366643671154),(750,963870386419859479),(752,11437373169657520111647),(757,16174710961),(762,119860592730187),(764,26297162157928485549760526),(767,1237050),(769,8855256897383848738846),(770,7018293144695921463842028973703194),(774,127008761004201),(780,55617339480852335115362330),(784,8855274924974552252467),(785,113652604369893078814294049),(786,7627032830268414454350940281167951),(791,111230030877649032968880176),(796,87421577461793),(801,10604380193),(802,1098993770350174322),(804,10201727009),(806,15435964521),(807,1612350795918393382),(810,3449209),(811,522474735406604320),(814,104576031409769848825667615),(816,119311441690777),(817,1693417239149863000),(818,132506654679182),(820,463919145969901590),(821,409845160357371918),(822,1135026963334717500),(823,2914851306263915266079),(824,10551893411576601034759),(825,486447589735653418),(828,3099395317540793450536),(829,1049465169229775018),(831,1441182670305615901),(833,62126433763345),(836,47834259308566),(837,10470006845),(838,1035945575932575886),(839,7464233777429623068099558614106184),(841,846779546565165170),(843,563012083009683516),(844,4026990640),(845,828762948696793241),(846,1058472368820109454),(847,127005875388569),(848,120960977617055),(849,132506923581613),(850,100616052662429),(851,129208119681138),(852,13892845727),(854,127004935708817),(855,1441220604195176496),(856,138554908508345),(859,14497276083),(861,191870416814152),(862,3431499767861029175324),(864,129758144512187),(865,1139513522008596634),(866,113810192195738),(867,1441184870067208224),(868,10551947481160811274251),(870,517946396431958042),(872,129207314636983),(873,1139531116141191322),(874,563012082002886715),(875,1693485416723169396),(877,134702725243050),(878,102266795671609),(879,131953610063929),(880,2213861508018545573910),(882,62126165319697),(884,3416445),(885,12617998509),(886,11806735941478715457568),(887,1040455773099507878),(888,100616455323807),(890,819734304602423328),(892,113810125045910),(894,1139539913039372445),(895,134152365236338),(899,968388282987126926),(900,132506654916777),(902,127005875323022),(903,12618036865563303231567),(904,12550840477),(905,128658296430691),(906,1441220604195168288),(907,119857236664347),(908,129205167005838),(909,14430150809),(910,102816686727318),(911,1080990919329890446),(913,1053962723422486682),(914,103366643867802),(915,12416532649),(916,968390482211307670),(917,138551015391293),(918,17833685210871661313736710),(919,234211372563513350),(921,128655344058510),(922,139100771688618),(925,87421510402193),(926,102815746965618),(927,102815948292238),(928,1035946125620854898),(930,986391685037899935),(932,120410953302203),(934,120960977617083),(935,11409891470),(936,11585073225236054728730),(938,16443408573),(940,129207382008015),(942,1035946125889749142),(943,972895730905194646),(944,118210788810902),(945,120410080764018),(947,120960977428594),(949,132506654687401),(950,1058470171877425339),(951,120410617782426),(953,120960977182834),(956,129207784521915),(957,138554908508349),(958,87971601793169),(959,842273747041992818),(960,13577312604388730839117),(961,127008761233591),(962,124257364795506),(963,124807925784691),(967,127007620407462),(968,842274297670320242),(969,1040449725517127830),(970,3911061066183834984454),(971,206715166064665),(973,10470228001),(974,124259512541298),(976,819741997626818590),(977,1085494518957400233),(978,12765664862997775466522),(980,68723436552224),(981,87421510402081),(983,103367400792108542871592982),(984,118209849516210),(985,14161477815),(987,1612350795918622790),(988,1445724207648178236),(989,13208332681418425622535),(994,120410080772283),(995,109412029908202684592807978),(996,11843201539279130247199),(997,33853944816850376856051752),(1000,129205167120538),(1003,118761685827735),(1005,103366643630194),(1007,113652751979875015265550420),(1008,1139534962686836850),(1011,124259512279154),(1012,3408030),(1013,1378133375638200343),(1014,986406528176308338),(1015,132502292406414),(1016,103366643654770),(1017,1630361895557636173),(1019,120960977199218),(1020,127005942538393),(1022,846779546565034098),(1024,113811803005087),(1028,225331384385924658206475542551),(1031,120960977158219),(1032,205062408601640),(1034,3910943954999190028298),(1036,1441220604195176480),(1039,118210050842790),(1040,129205166882930),(1041,128655344214185),(1042,1657386792527913008),(1043,968391028141899890),(1044,9298240006267967594703),(1047,9335115471769533120691),(1049,1711436585595797564),(1051,224857711607857),(1052,828762948696850455),(1053,121510599155912),(1056,127008023109787),(1057,1751932692720738310),(1058,8117414171977224265882),(1064,13651613032275862511698),(1065,87971601817753),(1066,12215058489),(1067,129205167079578),(1072,102816485294234),(1073,1139531114798727325),(1076,132502560841870),(1077,129205234262170),(1078,127558852821161),(1079,188573224206392),(1082,127005405561001),(1083,76472675473257231524511897),(1084,10604478497),(1085,104576326557677776622018591),(1086,132506655146153),(1090,10201276503),(1091,14362542169),(1092,108203104115611853010952271),(1094,100616052662414),(1095,11141234737),(1096,15503655095),(1100,968375087236792473),(1102,8597025012095827361942),(1106,111829881547431942942285874),(1107,100066027577372),(1109,3288653839),(1112,10604445729),(1113,842274846687944858),(1114,1040455773099507895),(1115,100616656527502),(1116,139100906021032),(1118,1630361895557537869),(1120,103916399558813),(1123,118210050850999),(1124,116010759012502),(1126,76470461755878696518033545),(1127,1139531116342124698),(1128,8671005662968670707854),(1129,132503433461929),(1130,132505044074641),(1132,120960977658043),(1140,1441220604194979865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc409482970f05 0x9dc16a41298076 0x27c01d80190252 0xb62094c259013f) (w 0x7662388231045e 0x1b7c31085b70262 0x147422f852d0c2a 0x2409841e987a2)) (q (w 0x184427b85b70336 0x14b428e861d03d2 0x4a404f845f07a2 0x3c091400987e6) (w 0x306060862a813f 0x162a091c00f0c3a 0x22c43218123013e 0xec1f880d30012))) (q (q (w 0xef4139812e8013 0x155429f85850136 0xb9408584fb094a 0xfec01284b503f6) (w 0x8d424688190996 0x18ac31a84cd0c76 0xe6c1f9861d010a 0x122429984630032)) (q (w 0x2422f85b90b5e 0x7cc04440858076 0x21430e80c10c22 0x216004803b07e2) (w 0x22601d83f10b16 0x184427b819b0ae9 0xf4428e80890c3a 0xfc404282930c56)))) (q (q (q (w 0x210a042c0090076 0x25c091408980de 0x21401d80d30012 0x6cc34f859e8013) (w 0x6444888230696 0x18ea042c0090076 0x117c29684cd008a 0x203c21540458c3a)) (q (w 0xdf42f682110792 0x58429680990136 0x18d42c583e308be 0x6430e8045099e) (w 0x56c3b940458076 0x190c09c809f8c6e 0x34c022861d10f2 0x3d2022c0190012))) (q (q (w 0x11412c40c180e2 0x13741f1814881eb 0x1624117810b0f3a 0x5f40c0806d0c56) (w 0x31c06087e907b6 0x184427b86370cde 0x3d431a861d0c4e 0x2401d801901a6)) (q (w 0x122c2b240c7808a 0x6140a38025088a 0x133431d86af0256 0x16e429680f708c6) (w 0x6543f4858908be 0x178403883cd032e 0x34c30e83d10a3a 0x3d6308800f0c56))))) (q (q (q (q (w 0x1cb42d58413092d 0x834338802d09be 0x117c2d78231041e 0xf340cb847909ce) (w 0x140c144811c8217 0x60441b84d90aae 0x11e42ae869902fa 0x47411a810a823b)) (q (w 0x65c2f080f50c6e 0x13dc1e883cd0a3a 0x18d4313861100e2 0x31c007862b0c3a) (w 0x641cd83f3008a 0xf3a022c0090076 0xe240f9879300ca 0x31e2878611068a))) (q (q (w 0x184406380c10c55 0x2404280450c3a 0x13340c840c18032 0x34c321887901de) (w 0x30430e8879013e 0x2401d8045010a 0x18b2004c0d30032 0x8cc2ec401981ca)) (q (w 0x26c10985ec808b 0x7ac2be40858132 0x1d7446487b3022a 0x1c3c14380148183) (w 0x75440a40c7866e 0x1b342db849102b2 0x18ac06086110dae 0x1b240178065018e)))) (q (q (q (w 0x189c31b825d0026 0x1334316807f0c66 0x139c22f85af0a5a 0x11e42b3855d0a9a) (w 0x241e885810a3a 0x22ac02981e6818f 0x8413f864f022a 0x14e01383d10b02)) (q (w 0xe7c43d82dd0f29 0x60416140e58006 0x16dc366849102fa 0x18ac02986110dae) (w 0x974009806501ca 0x18b403f86330c6e 0x16bc2b380c705f2 0x1334004845f08f2))) (q (q (w 0xbfa009c61d083e 0xcbc15c868901b6 0x17b41e488cf075e 0x31e14380990136) (w 0x8c42c883110899 0x8642688141104a 0x194037802d1156 0x454063849d01be)) (q (w 0x3c431582870c9e 0x18cc205841f095e 0x187427585990a5a 0xf442c0847909ce) (w 0x31e313848909d2 0x20dc21d854108cd 0x1244247822d098e 0x16dc09883c90916)))))) (q (q (q (q (q (w 0x31c30883fd0dae 0x4c319840b0c4e 0x166429684cd0c6e 0x2430e84eb0b5e) (w 0x17b41e48758818f 0xb4421c8145008a 0x241f7861d018e 0xcd428040138026)) (q (w 0x197414187f309a2 0x159c31380190292 0xc3431a862d08f2 0xfdc13f800b004e) (w 0x18cc31b87b704ba 0x18b403f86350c3a 0x16241e885810e26 0x133400980d30fd2))) (q (q (w 0x18406f400b8012 0x18cc31b808507ee 0x2c38986350c3a 0x139c2c082070b12) (w 0x4c23c83d10fd2 0x2e00480d3099a 0x12dc25a81fb0f95 0x8d440c87a90996)) (q (w 0x16e430e863b091a 0x107c005845f0a5a 0x2264315401388c6 0x6f422485e5032a) (w 0xd4c0f581f903fa 0x18442d784e90302 0x12243d483fb07b6 0x8d4130865708be)))) (q (q (q (w 0x18ec24685ad0816 0x4c30e86330c6e 0x4e0058009083e 0x1160a38445084d) (w 0x4b43f983510cf1 0xfec26582b1004a 0x16e42c0858907b6 0x1ea42b7852d0b5e)) (q (w 0x13ac1e887e9046a 0x1874319863b091a 0x2c00987130c6a 0x119a005c00901a6) (w 0x9aa009c8bd087e 0xd4410b40258f72 0x29404d820f07f6 0x21646785ec80c3))) (q (q (w 0x13dc30880710975 0x214005834a814b 0x1fc30e80990136 0x31e03c81f68137) (w 0x9f204dc09b0c75 0x125a06dc31d0e0e 0x7b2072c4e10b56 0x1224372802909fa)) (q (w 0xa40bf40f5893a 0x2fc03287408217 0x7ac30c411d83be 0x26c004811c8253) (w 0x57c3db411d8016 0x18cc3138287005a 0xf442c0841f0c6e 0x139c06f849d00de))))) (q (q (q (q (w 0xdb4312412b88f2 0x18cc313862d0cba 0x4ac1f686350c6e 0x12742d7855d0ace) (w 0x474315845f08f2 0x1874266800b0012 0x14ac308411d8136 0x14c319412f8c56)) (q (w 0x14f2029c63700ca 0x22dc0894139834e 0x175c09c814782a2 0x117c29685e50216) (w 0x1a40018065004e 0x139c06f80530c56 0x24a034c49d08f2 0x139c06f80270536))) (q (q (w 0x37c029806908f2 0x2423c849d09ce 0x26c30e84cd0016 0x5c10e4053823a) (w 0x184407a81d30062 0xbe4010827f0c9e 0x18dc001802700ca 0x127423c84e701be)) (q (w 0x8631983d10b02 0x84034c0a50c55 0x24266811d00a6 0x8631d861d0136) (w 0x194029c2af03ed 0x139c06f8027093a 0x6040a0409388f2 0xe2c284811b0a82)))) (q (q (q (w 0x189426f84d50c9e 0x18cc326802d050e 0xfb40e786270c6e 0x157422f85af0256) (w 0x37c00183d10b02 0x24c315847909ce 0x2342052c49d099a 0xfb43f340f5804e)) (q (w 0x24c05280f50217 0x18ec23c84e701be 0x8404d800b0012 0x2961c485c08127) (w 0x2c0108053025d 0x139c06f802700ca 0x24049849d08f2 0x4a41ed40218136))) (q (q (w 0x8403f861d046a 0x7f400b807280a7 0x8d440c87150b7a 0x127406f80030c3a) (w 0x11e429684e700fe 0xe010836908be 0x15d405181190341 0x182436e852b0bc2)) (q (w 0x2c004861f0c36 0x14941b285bc80e7 0x206438a81fb064e 0x14c03982350176) (w 0x14b4273851d0996 0x18ac22f847907a2 0x84257800b0006 0x14e04c87ec8007))))))) (q (q (q (q (q (q (w 0x532039c33b0c65 0x144c0cf853502b2 0x1bc26b80010a16 0x122427487a900e6) (w 0x189c11a83db03f2 0x2240ae4001839e 0xebc01383b301ba 0x107c00082d1078a)) (q (w 0x28404c82350736 0x139c22f85b90a5a 0x14c315810b08f2 0x1874001800b0012) (w 0x6e41b240018042 0xf6c29285bd025a 0x187411a80010f52 0x6010800b039e))) (q (q (w 0x18440e88099018d 0x2154034823507b6 0x430e823507b6 0x600580210006) (w 0xe330875f04f9 0xa1c3d7806f0029 0x159c2ae854d098a 0xd4346400b88f2)) (q (w 0x2c3138643001e 0x11e42b387a50572 0x18ac06980090c66 0x18b403f8001001e) (w 0x7d421484b8802b 0x19a41c685508043 0xbfc06c802f005a 0x14e007862b0742)))) (q (q (q (w 0x1c3c344838d1011 0xedc1da8053073a 0xa1c23c85670aba 0x62034c00f0c56) (w 0x16f40a280690042 0x18b4266863b046a 0x11e42b3845f0b72 0x14fc3ef40738c4e)) (q (w 0xd7c0fa83310576 0x11e42b3845f0b5e 0x22629d85a90af2 0x14c29f839d0e1d) (w 0x15342bc80890986 0xa1c23c85670aba 0x14a044c00f0c56 0xa1c1ec82bf0986))) (q (q (w 0x4fa029c00f0c56 0x1a422384930a7e 0xfa42bc8089046a 0x18dc20587b700a6) (w 0x18ac313828700e6 0x1664296862d001e 0x159c2a6845f0b72 0x1a61e8858108f2)) (q (w 0x5c26883e90f75 0xdac07185010af2 0x1ce1b6838d0a7e 0x18ec11a81c30b79) (w 0x18cc0348643099a 0xb84347408981a6 0xe343ef409384e2 0xefc2b685070a72))))) (q (q (q (q (w 0x7d41a880930137 0xc22049c40b0742 0x2941b340a1806a 0x11ac20a849904ce) (w 0x2841878321063a 0x1702051c40b065e 0xd34133868f071a 0x284187831d08d6)) (q (w 0x24c15c80a306be 0x3cc007862b083e 0x159c22f85af0b32 0xefa049c40b08f2) (w 0x10fc3c040a18d76 0xe840fa83510136 0x159c22f85af0b32 0x14327409b88f2))) (q (q (w 0xe341b580e30aa2 0x15a4331400586da 0x282002c32f000a 0x282051c38d0716) (w 0x198c0708357050a 0xb14002835f0146 0xfb431a809b057a 0x3cc315863b0126)) (q (w 0x16bc32188b110f2 0x11e42ae84e708be 0x102c00783d10b02 0x34c00080090c66) (w 0x12c41338824800b 0x152a049c6630b82 0x24c1c68073062e 0xe840fa8351076e)))) (q (q (q (w 0x166407b800f0c56 0x159c273845f0b5e 0x102c1e8858108f2 0x1a5c010863480e7) (w 0xc5c2a582c68043 0xedc1da8093071a 0x514039801f0042 0x102c00282350b7a)) (q (w 0x1a417c80890c6e 0x16642d785b90ace 0x3c315845f08f2 0x18cc316801501ee) (w 0x403f861d0012 0x18ac1c6813e800b 0xd4c0494015801e 0x5422386d50d7a))) (q (q (w 0x102c22f85af0b32 0x1441c480908043 0xcbc0898371001a 0x8c0e48877019a) (w 0x1574007862b01de 0x190c43c88b108f2 0x1a606a809901a6 0xe341c582db0a9d)) (q (w 0x8433482fd05fe 0x11e42a6800f0c56 0x11ec158806080e7 0x4dc3ac87130ade) (w 0x117c2dc85af091a 0x189c1e882070b02 0x35c034863b00e6 0x3cc1cd863301aa)))))) (q (q (q (q (q (w 0xfb4241406181ee 0x16e425b848b07c2 0xeb41d9823508be 0x189c04c80610696) (w 0x35c034863b00e6 0x3cc1cd863301aa 0x20a431a406181ee 0x1dcc31d83ef087a)) (q (w 0x189c030863702b6 0x1a431d823500e6 0x3cc07b80d501ae 0x34c43c86330736) (w 0x11dc188862280c3 0x19c41ba802d04a6 0x1664007862b01c6 0x1574273845f0b5e))) (q (q (w 0xbfa00ac01508f2 0x8c00a80d906e6 0x16043db840b01e6 0x18ac319828707a2) (w 0x1dcc43c4015801e 0x133431b801501a6 0x2430e80610c4e 0x1400080f30046)) (q (w 0x23c1008250802b 0x16c466807710ee 0x21e445880ef015e 0x8c4408405b8c86) (w 0x5c20585bd092e 0x65c26680310c6e 0x17840eb80e30232 0x184427b8071022e)))) (q (q (q (w 0x5417c805b0246 0x3dc315863b0046 0x139c22f85af01e6 0x3c1e8851d08f2) (w 0x187403080d30c66 0x560048001000a 0xdd4016838d04a5 0xa1c07186690ce2)) (q (w 0x108421a8634802f 0x5c06c82ff0572 0xfec25a82e50876 0x3c31583ef091a) (w 0x1574273845f0b72 0x5e0a2863308f2 0x19c401684df0b39 0x8e2ae84e701c6))) (q (q (w 0xb2418c84230545 0x7c26f85470aa6 0x1bc17e82ff05b6 0x8400b802301b2) (w 0x3dc007862b050e 0x160423c854d01e6 0x8d42de863307a2 0x1d6446a80bc802f)) (q (w 0x12341fd84b50766 0x12bc321845f0b72 0x189c11a85bd028a 0x18740308015002e) (w 0x34c00080090736 0x21a43214017800a 0x38c0328156803f 0x22c41a5801f004e))))) (q (q (q (q (w 0x5c04f80d310f2 0x14942de8195028a 0x21e40308015046a 0x139c00280d30c3a) (w 0x6004800108f2 0x160f7818104dd 0x4641d280070c9d 0x1e1e8858100da)) (q (w 0x14741d284ed03b5 0x1f5c001400987a2 0xe13e828f0cc2 0x11fc19785170855) (w 0x19e200ac3d1040e 0x3c3154017853e 0x8600085fc803f 0x10ec15c87a50c5d))) (q (q (w 0x51413284330872 0x1eac04c86cd0ea2 0x16642b384e900ca 0x13ac23c8489079a) (w 0x66c00f81f307de 0x165c08a888e8047 0xb6244852108e2 0xcc31b81830bad)) (q (w 0xb60f985b7005a 0x7c03580ef0a19 0x66c0f983cd005a 0xc4011802c8063) (w 0x8e26680210c3a 0x392016c0ef0d51 0x16bc0c0817d045e 0x7cc22f85b707b6)))) (q (q (q (w 0x8c25786370c9a 0x8401680238c3a 0x16e11985ec8063 0x1794443886f056d) (w 0x40c31c40618c56 0x184034c07501ce 0x18dc313864d050e 0x3c00f81f30c66)) (q (w 0x84018802301de 0x209c0014023899a 0x1874177863a8007 0x3ea011c02303e6) (w 0x3bc034403190a6 0x1924206879a80c3 0x8c030c0ef00c2 0x29c08040238042))) (q (q (w 0xae421d83ca80d3 0x17f2035c4390866 0x165a036c0230076 0x165a039c5d70306) (w 0x122429083db03b2 0xfcc30e81f30336 0x1b603680610046 0x44c0ee80570fc1)) (q (w 0x133422c85490242 0xec2fe808307d6 0xa8203ac06d0046 0x1bbc02880ed02de) (w 0x71408985cd03ba 0x1a8c43e80830d4e 0x1d403bc4cf07d6 0x1b4011803b0bfa)))))))) (q (q (q (q (q (q (q (w 0xee05a86f88047 0x1922036c33d0c79 0xc601980ef0062 0x17e032805f0e65) (w 0x403ac0610bf9 0x17b403485d680ff 0x7cc2db81930306 0x8430e845f0a5a)) (q (w 0x1d600080750c6e 0x8c018805f01d5 0x133403a402381de 0x13e4014801a80bf) (w 0x17c31d401b8912 0x187422f852d0e2a 0x17f40f980228053 0x401484890a42))) (q (q (w 0x29c02d83da8003 0x1be440081eb0c3a 0x401086110102 0xa600086108047) (w 0x51a01dc0810075 0x190c4588035034a 0x17e018888c80b7 0x8c30880ef00b6)) (q (w 0x61c089405b8002 0x16540a28173034a 0x18cc01a868d0572 0x1d600786431162) (w 0x1f9c041c29b0619 0x190c01a88b700ea 0x16c31a802d07da 0x40118611001e)))) (q (q (q (w 0x51c0ff87f8805b 0x17c32188b1006a 0x184404b805b81de 0xc4399405f8002) (w 0xb4092805b00be 0x8e00080230c22 0xb61a582ad0fed 0x18ca02dc07b0205)) (q (w 0x430880230182 0x7ac019807280bf 0x160402f84c9020a 0x4308808707a2) (w 0x22143cb85e480bf 0xc5432685d700b6 0x2144042821480b7 0x17b404080a71192))) (q (q (w 0xdf411a82330c76 0x184402d858b024a 0x14b4313861d0002 0x81c22f85af0b32) (w 0x18dc02f862b07a2 0x8202fc0230042 0x1792039c02907aa 0x117403e85ed01f2)) (q (w 0xc5402d85d70c56 0x117c27285330b5e 0x430884950912 0x16e01186270c3a) (w 0x1ca03ac0210c6e 0x3c202fc07500be 0x16c01040738046 0x3bc09286f080b7))))) (q (q (q (q (w 0x17c308802100b6 0x133402dc6370002 0x2d4040873a80bf 0x1a4121866d0042) (w 0x1a6010802900be 0x7ec0bd844b0969 0x8e41dd848d0996 0x18ec2e485d70d8e)) (q (w 0x14b42dc861d0bda 0x90c02d846308be 0x1d6014807b0156 0x19b203ec0ff0d49) (w 0x1d4042c07d0486 0x23a42f240758052 0x226296861d0c76 0x107c02f807508be))) (q (q (w 0xfd2034c02100d2 0x1143f983330aee 0x8d426582871066 0x18cc31d87130c6a) (w 0x1cc315861d0c4e 0x117c2dc852d0052 0x8c24a858d0b06 0x1140428088808b)) (q (w 0xa4034845f00be 0x23410440458042 0x1fbc092861080d3 0x8402d80010066) (w 0x1e3c39482968003 0x1e8c21684730656 0x234c38484190402 0x70446481130bd6)))) (q (q (q (w 0x8c2e788910102 0xce092802100b6 0xe040e080690de1 0x22d404384c90196) (w 0xcc1f887a3080e 0x8c0008029024a 0x1fc02d80450042 0x401680288003)) (q (w 0x222000c05f0042 0x8402d807d099a 0x1a6a011c45f0052 0x7ac29285e5032a) (w 0x172411b823301f2 0x14b430e80230bda 0x4010802908be 0x86105800180fe))) (q (q (w 0x14b4011c4f7059d 0x8a014c00108be 0x14b40aa886310f2 0x8e267800108be) (w 0xb600082d10ec5 0x8e00086d10045 0xb443bc83ef0059 0x2084000402d8002)) (q (w 0xb7c11d844e8067 0xd8c098823f0856 0x17bc31f806d081e 0x117c29686150c7a) (w 0x131a022c4950b06 0x233c369848102c6 0x2c412682690792 0xa7c146405b8002)))))) (q (q (q (q (q (w 0xd0400987b7091e 0x1c4c36b80070b82 0x18cc31a84f70c9a 0x16c02286110bfa) (w 0x117c2d7859905f2 0x12bc24a858d0b06 0x17e0a280230912 0xf24467842f105d)) (q (w 0x2c4126825704d2 0x8fc00b40698002 0x4c1fa8491091e 0x1b5c00281310b82) (w 0x18cc27b864d0e26 0x1a42f680450c22 0x1664296805f0c6a 0x16342c1845f0b5e))) (q (q (w 0x51401184af092a 0x21e402d80688027 0xe62009c0230026 0x117c296801789ee) (w 0x5a02dc00110f2 0x14b4009886310f2 0x4e267800108be 0x411580570e45)) (q (w 0x17e0d48000802f 0x2034c2470001 0x554000406d848a 0x1d60da800080e7) (w 0x203ec0b90001 0x2dc000407f8162 0x21611180008103 0x2043c0b30001)))) (q (q (q (w 0x8940004089815a 0x2461148000811b 0x2049c2270001 0x8ac0004097849a) (w 0x27e010819c8137 0x2050c14f0001 0x87c00040a3835e 0x29e1258000814b)) (q (w 0x2055c2490001 0x1b6c00040ad8442 0x2c63a68000815f 0x2059c73d0001) (w 0x1d1400040b58a0a 0x2e63b68000816f 0x205dc0210fd5 0x16c400040bd8e7e))) (q (q (w 0x31e34980008183 0x2065c7910001 0x191400040cd8f8a 0x35637e800081a7) (w 0x206cc57f0001 0x1bac00040e187ba 0x3962ac800081c7 0x2075c7110001)) (q (w 0x22e400040ed8ece 0x3ce463800081e3 0x207ac7250001 0x1fc400040f78fa2) (w 0x3fe0d5800081f3 0x2080c81f0001 0x1c7400041038efe 0x42e1ac8000820b))))) (q (q (q (q (w 0x208bc86b0001 0xf5c000411990ae 0x47646080008237 0x6ea091c0210bfd) (w 0x1b0400041298042 0x4b626d80008257 0x2097c7fd0001 0x151400041378e32)) (q (w 0x4fe16780008273 0x20a0c8d90001 0x9a400041338266 0x5260d18000828f) (w 0x20a6c8b30001 0x170c000414f8e6a 0x47e08f800082a3 0x20aac89d0001))) (q (q (w 0x106c000415788c2 0x56e3c2800082b3 0x20aec35d0001 0x2184000415f880a) (w 0x58e1ad800082c3 0x20bdc8450001 0x1f6c000408b8116 0x16602c800082ff)) (q (w 0x204ac0950001 0x1b4400041098212 0x10602080008303 0x20c1c7490001) (w 0xe9c00041858d3a 0x64e3958000830f 0x52a0a9c1530001 0x176c00040218042)))) (q (q (q (w 0x65e36180008297 0x44a000c02b0001 0x1a0c2e9402b8e9e 0x2f4015419b8c2a) (w 0xd444740bd82c2 0xfb40e2419d822a 0x782009c0130046 0xf6c1d881eb00a2)) (q (w 0x10ac08a822d0572 0x193438984750126 0x4cc051807d0c6a 0x1460a2863705f2) (w 0xe0c0ca80850029 0x11d444481150c56 0x18d431981450e26 0x19343f384950b06))) (q (q (w 0x8c1f680510c4e 0x26a028c0130c6e 0x686051819f80fa 0x133a028c01300a2) (w 0x6820d1c879028e 0x6cc1f28015028a 0x1fc31a81a3032a 0x4c028863310f2)) (q (w 0x8b406740138046 0x14603e80930047 0x18442fe80710011 0x1dbc2f583910c56) (w 0x15c02f80cd0162 0x2140ca8013009e 0x52004c051014a 0x11a00ac6350e26))))))) (q (q (q (q (q (q (w 0x11e12a80c50186 0x11c19283c302b1 0x44c0588171026a 0x58401c80570bd6) (w 0x1f4023c187022e 0x22c1f7812d033e 0x14601680090026 0x240288075033d)) (q (w 0x19ec180810c80a3 0x44c01583b10ede 0x58404d80570bd6 0x4c03e808b002e) (w 0x462004c0510012 0x21e403f80d5008e 0x4c0458073005a 0x63c26682ea805b))) (q (q (w 0x1c8c143845a808f 0x17f403880470c4e 0x21e4321863300fe 0x2400f8611005a) (w 0x3ca004c0130116 0x1452016c101029a 0xf6c05d801b00de 0x542eb862b074a)) (q (w 0x9c2fe86350e26 0xbe409984ef02ea 0x5340918104802b 0x3d41168145002a) (w 0x6040d080a1005a 0x22da00ac0090026 0x21e4321811d006a 0x5600480f5002a)))) (q (q (q (w 0x5e40c786430b75 0x2407a822d002a 0x743d940158026 0x60439180f5045a) (w 0x6cc07084a08037 0x12342b7401d899a 0x1c8c266832f0c76 0x7431a863307ca)) (q (w 0x4c0c083ed002a 0x4aa004c07d0012 0x4e1f781170982 0x36c18e82ed0085) (w 0x1e4006805d007e 0x1bb40f58855006a 0x8b4022811304d6 0x12bc049819701b2))) (q (q (w 0x2840a284890a66 0x18dc2e08632801b 0x3435b838909ee 0xf7c308400d8026) (w 0x18ac04185fd004e 0x4c24484f9001a 0xd4041400d8012 0x4c006800f0c86)) (q (w 0x13dc137400d8012 0x340bc84890a66 0x25c20a817a801f 0xb5c00780ef10f2) (w 0x24009800d02da 0x24404b805a801b 0x18b2006c00d001f 0x18d431386330f8e))))) (q (q (q (q (w 0x2e424a858d028a 0x3c00483ef001a 0x654049400d899e 0x560b188788027) (w 0x4a42cb819d0bad 0x18dc2fe84f70dca 0x7600680150c22 0x1b2400281bf0e5d)) (q (w 0x18cc30880cf000e 0x1624484f90a66 0x11042d786d7002a 0x18d4316867308be) (w 0x1cc31b85fd0c4e 0x740068009028a 0x232003c4cf001e 0x22ac327400d80ea))) (q (q (w 0xc3427b827f0b2e 0x160c06f8027030a 0x24244849509f2 0x1c31985fd0132) (w 0x22443c400f8c6e 0x3e003800f003b 0x9bc36b817d0009 0x117c27b85330b5e)) (q (w 0x189c31686370912 0x1c2fe800f003a 0x1c40cd40058012 0x2242f34007874a) (w 0x2640138186801f 0x65a016c0bf01ba 0xed42bb403f832a 0x195425984a9076e)))) (q (q (q (w 0x14c4120823d0dd2 0x13dc09f80250a5e 0xfbc219848d0876 0x18b4266863b0c66) (w 0xc2f2402580e6 0x13c4016806500ce 0x4fc000852d0c56 0x1cc166802509ee)) (q (w 0x2400285fd0c22 0x446a86428003 0x2e2000c073000a 0x224019400387de) (w 0x4001802910f2 0x133400240018012 0x1234009847a804b 0x1a2c0c980890e26))) (q (q (w 0x81c31d80cf045a 0x4e000802507a2 0x1404580470c86 0x35c02940058002) (w 0x11e417f854d0ace 0x18b431385fd057e 0x4c00f86350c66 0x60048001000a)) (q (w 0x3c43358027026d 0x18aa002c3ef02ae 0x166c3d8806b066e 0x234c09681690c76) (w 0x21e42f6822d000a 0x3dc0518089011a 0xfbc09580730002 0x16004862d0bfa)))))) (q (q (q (q (q (w 0x71c35882d308a9 0x13402a81e501a6 0x31c17c80f1099e 0x4cc0d98103023e) (w 0x40048073000a 0xe940f58838800b 0x175c32180a30dca 0x4541868027006a)) (q (w 0x160c3db83f704fe 0x4e31a85fd092a 0x9d41db84430b89 0xac419a809f0a26) (w 0x1234265856f08f6 0x14cc0e784cd0c76 0x160c22f85af0912 0x18cc1e88207092a))) (q (q (w 0x9638986350c5a 0x2294044803f0c75 0x9400f88790822 0x18d438980130c6e) (w 0xf4410386330c5a 0x4e0008009000a 0x84017828b0b65 0x189c005801f0d92)) (q (w 0x18b431a87130bea 0x13e42c685fd0c66 0x140098489092a 0x141f6815b0012) (w 0x29c07140018002 0x30c0ac40058226 0x13c26086a101ce 0x464095811700ae)))) (q (q (q (w 0x1652004c0810236 0x33405b82b9028a 0x18cc31a80cf045a 0x2e00083ef0012) (w 0x2c07786c50a51 0x41f780810012 0xc01b81848013 0x164004831f0007)) (q (w 0xcdc182400b8002 0x18d43138287114a 0x81c30886330c5a 0x18ac00583d10ab6) (w 0x402c80090006 0x404380328007 0xc0ae40098006 0x6a001c00907da))) (q (q (w 0xc00080810076 0x1ec44381b08013 0x18ac04386f900ca 0x16417c81330c5a) (w 0xfd4251856e8017 0xf942c18337098a 0xfb431a849502b6 0x18ac31982870c5a)) (q (w 0x4c04380f68027 0x164004800b0c4e 0x403080030002 0xe03980628003) (w 0x183a003c0070c05 0x6b406c40098262 0x9c01a80068017 0x185c21e8614800f))))) (q (q (q (q (w 0x4d40b840138c26 0x3440ba401b8276 0x4a012c1210043 0x44c06c80138262) (w 0x12242998007004a 0x4149862b0142 0x24c116811907e2 0x51c21e863a8053)) (q (w 0x8b4014863510f2 0xa608c86370126 0x229c31685a70c21 0x1c1ed8025023a) (w 0x11e427385fd045a 0xa4c31584890a66 0x1c4344402587e2 0x18ac3168611066e))) (q (q (w 0x4640128092805b 0xb413f830c804b 0x9432185fd006a 0xfc400082930052) (w 0xd2c1a740258232 0x14cc010402981da 0xd243158489000e 0x3c425e8121090e)) (q (w 0x86049822d099e 0x40108015099d 0x114c2dd4015804a 0x11e427385fd07be) (w 0x22010c62b0c22 0x17b438f80270cd6 0x44c09080210006 0x28400080d9032e)))) (q (q (q (w 0x1e84244853307e2 0x4c08c8015045a 0x4642448533045a 0x65c26740038126) (w 0xe001800990f2 0x121c11683490041 0x44c0908093097a 0x28400184cf01b2)) (q (w 0xe04d80090002 0x17f413f83c10059 0xfc414984070556 0x44c090805700e6) (w 0x4050800300be 0x13dc2e34009899e 0x21b435b84090712 0x17c08981210dde))) (q (q (w 0x1cc1f880a10002 0x3f2004c0030012 0x2403a4015811e 0x17741d140098006) (w 0x862fe8107011e 0x5e40c580390f26 0x1443a87270036 0x61c0138001012e)) (q (w 0x58402b8117045a 0xc004804f0096 0x8b40034005899e 0xa4c3158091017a) (w 0x141f880090002 0x53c0b08112800f 0x2441168012804b 0x14cc00480250027))))))))) (q (q (q (q (q (q (w 0xe2002c0050912 0x48443a81770316 0x240008007000a 0x44c0558878800b) (w 0x14004809102c2 0x12c0278014800f 0x21d4393801b0316 0x400280ef000e)) (q (w 0x2405980090006 0x60c41d81408007 0x17f2002c50f0566 0x5d4013800788ae) (w 0x4c40f987c88013 0x2408a85fd002b 0x5ac2374009845a 0x24308402d8002))) (q (q (w 0xfc4002802d0c56 0x26000800300e6 0xa541d4816f0619 0x1c5c370402d80e6) (w 0x17f4017c07103e6 0x21f408980eb0c22 0xb4315822d0142 0x24c004807307e2)) (q (w 0x44c02f80030002 0x284001800110fa 0x52004c07307e2 0x18441f886ef022a) (w 0x18ac039822d0f42 0x240008723068e 0xe3c0b3400980e6 0x2403680158b36)))) (q (q (q (w 0x21f40898093045a 0xc03983f1099a 0x2a2004c0a10002 0x182c30785e9013a) (w 0xce2f986130c2e 0xfc443e805f0225 0x2405080010006 0xa04316400980e6)) (q (w 0x21f407581128077 0x2841f8800910f2 0x26001800100e6 0x1e30880070c55) (w 0x1a8c1ff838710f2 0x8b408981530b9e 0x5840138057009e 0x1dac0c38119022e))) (q (q (w 0xfe00480010006 0xbe315802f0c21 0xad42f383b9097d 0x10e2b085fb0c0e) (w 0x8b40138005000d 0xfc400b8091017a 0x44c0558014800b 0x940488161045a)) (q (w 0x400180050ed6 0xea002c03f0012 0x17f40c88627002e 0x18d443c86430c76) (w 0xfc00280ef003e 0x4004876b004a 0xd8424340058006 0x7c2004c3490a1e))))) (q (q (q (q (w 0x72c08385bf0022 0x44c1018041039a 0x1842008c22d0142 0x1dec243832f0bf2) (w 0x9fc181810d04f6 0x199420c8709004e 0x28403980470022 0xa426680090c56)) (q (w 0x140bf80750bfa 0xf4c004c0030002 0x121a008c00500e6 0x50a00ac1cd0692) (w 0x127c1028473007a 0x121c3bd827b0e36 0x10640c680390692 0x133400a81130cca))) (q (q (w 0x24c05080030002 0xca00ac073000a 0x127c2394017871e 0xa5c13b878f003f) (w 0x48420c818d0e12 0x5400b806d0226 0x1334049822d0022 0x28403980030002)) (q (w 0xafc21540098012 0x189c1e983e30c5a 0x190c03681910942 0x2407788790c6a) (w 0x51403980750126 0xe0018005099a 0x2ca004c5730261 0x1842001c0050006)))) (q (q (q (w 0xa4c002c62b024e 0x264008c5fd07e2 0x56000800300e6 0xa002c0050bf9) (w 0x1194339401780fa 0x189c31684ad05f6 0x153431b863509ee 0xe2422f85af08f2)) (q (w 0x1541c3838104fe 0x960018145009a 0xa600b8073002a 0xa431580c90c09) (w 0x11e42738567002e 0x1cc0018099002a 0x562668003003a 0x13cc2b1836f0c59))) (q (q (w 0x18ac2cd86110a56 0xb404480150bfa 0xfc400180990002 0x62014c01700e6) (w 0xc04c80890b36 0xa400b801980e6 0x56001801d002a 0xc04c88410009)) (q (w 0x1cc01240298002 0x26400280170052 0xa400c40058006 0x1600b8005099a) (w 0x5400280f910f1 0x82002c003015a 0x1c9c00d81790092 0x44c013803510ea)))))) (q (q (q (q (q (w 0x22411680690056 0x4001804d029e 0x21040004015800a 0x4f429180148033) (w 0x1a4089812110ea 0x14000810b029e 0xe409b4015899e 0x42a00dc8750316)) (q (w 0x1400a801b01e2 0x1343b040158002 0x5600a84ce8037 0x400180990022) (w 0x44c03480b48023 0x53c00083f10c1a 0x19fa010c015000a 0x22401985ed03e6))) (q (q (w 0x37c013817302f2 0x5c00280030132 0x1224299847909ce 0x9601080150022) (w 0x17dc30380a9001d 0x8401286010bf6 0x26400a80170022 0xbc021400f8006)) (q (w 0x560858011845a 0x1f426680190112 0xe200cc00f0006 0x1e1c0bb8171031e) (w 0x5200dc0b90036 0x5c00d8089099a 0xc002800f0032 0x1f400880b4802b)))) (q (q (q (w 0x2104044800f099a 0x460018001000a 0x2d2007c4cd001d 0x224019838f045a) (w 0x4400a80050006 0xa007c00f002e 0x121a007c00f003a 0x1d40068055097a)) (q (w 0x133c001800f000a 0x6b405786fe801b 0xe1c00340118226 0x13402a822d07fe) (w 0x5cc05a80270a22 0x14007800102e2 0x62400840078006 0x4006876b000e))) (q (q (w 0x740018005001e 0x28c0af40038006 0xc2c583f100e6 0x1d542df40058002) (w 0x44c0a8829704f2 0x32c0cc812f0182 0xe0c050813305f2 0x57c25581250366)) (q (w 0xc00280078366 0x78c09c40058002 0x1e8c201811302aa 0x49403980a107e2) (w 0x360008003000a 0x5240c480e509c5 0x14092800d02e2 0xc00380010006))))) (q (q (q (q (w 0x2ac04840038002 0x2540b184ce800b 0x1e00080030142 0x8b400380fb0de9) (w 0x44c356817f0c6e 0xc00080a1012a 0x5c408a8008800f 0x18441168165032a)) (q (w 0x16408480b50232 0x260008003000e 0x2422f852d0025 0x1c02c8109029e) (w 0x3ea004c0010006 0x24006c0ef0efa 0x1c02c8109000a 0x1c05980030002))) (q (q (w 0x25400584ce800b 0xc00080050222 0x1e0438002800b 0x1600180870009) (w 0x26077803101d1 0x42405080230121 0x4003800900b2 0x7c0a540098006)) (q (w 0xdc14b82770f1e 0x199420c818d0e12 0x16405081130242 0x400484cd00ee) (w 0x2ca002c0050006 0x240018005010e 0x43c01180fe800b 0x1b40068009000a)))) (q (w 0x43c001800901fe 0x160018087000a 0x1c3407b8037036d 0x16408480a1000e) (w 0x400281250006 0x4001800507aa 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h23 h32 h48 h55 h59 h60 h61 h67 h73 h95 h96 h97 h112 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z1428,(R (R Z2641 u119 119) u123 123),Z3976⟩,⟨(R u73 Z550 73),Z1751,Z2948,(R u73 Z550 73)⟩,⟨Z805,Z1988,Z3493,Z805⟩,⟨(R u32 Z1200 32),(R (R Z2219 u111 111) u123 123),Z3787,(R u32 Z1200 32)⟩⟩,⟨⟨Z287,Z1481,Z2710,Z4061⟩,⟨Z632,(R u34 Z1810 34),(R (R Z3017 u114 114) u124 124),Z632⟩,⟨(R u87 Z950 87),Z2044,Z3579,(R u87 Z950 87)⟩,⟨(R (R Z1260 u9 9) u17 17),(R Z2299 u61 61),Z3835,(R (R Z1260 u9 9) u17 17)⟩⟩,⟨⟨Z401,(R u32 Z1515 32),Z2757,Z401⟩,⟨Z709,Z1867,(R u128 Z3218 128),Z709⟩,⟨(R u82 Z1012 82),Z2096,Z3641,(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),Z2361,Z3880,(R u82 Z1316 82)⟩⟩,⟨⟨Z498,(R u32 Z1617 32),(R Z2805 u114 114),Z498⟩,⟨Z749,(R u34 Z1916 34),Z3328,Z749⟩,⟨(R u82 Z1107 82),(R u98 Z2157 98),Z3733,(R u82 Z1107 82)⟩,⟨(R Z1388 u95 95),(R u63 Z2402 63),Z3929,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1446 u96 96) u124 124),Z2647,Z4034⟩,⟨Z565,Z1764,(R (R Z2964 u123 123) u125 125),Z565⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2008 u111 111) u119 119),Z3500,(R (R Z829 u96 96) u112 112)⟩,⟨(R u87 Z1212 87),Z2223,Z3803,(R u87 Z1212 87)⟩⟩,⟨⟨Z302,(R (R Z1497 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z4114⟩,⟨Z647,(R u98 Z1827 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z647⟩,⟨Z970,(R Z2058 u112 112),Z3596,Z970⟩,⟨(R u73 Z1267 73),(R (R Z2323 u111 111) u125 125),Z3847,(R u73 Z1267 73)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1534,Z2768,(R u73 (R u65 Z437 65) 73)⟩,⟨Z719,(R Z1877 u33 33),(R u63 Z3246 63),Z719⟩,⟨Z1043,(R u73 Z2106 73),Z3683,Z1043⟩,⟨(R u82 Z1329 82),Z2365,Z3884,(R u82 Z1329 82)⟩⟩,⟨⟨Z519,(R (R u32 Z1628 32) u64 64),(R (R Z2881 u55 55) u64 64),Z519⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1936 98),Z3339,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2170,Z3741,(R u82 Z1120 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3944,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1455,(R u60 Z2664 60),(R (R Z4041 u48 48) u112 112)⟩,⟨Z613,Z1778,(R u60 Z2969 60),Z613⟩,⟨(R u82 Z910 82),Z2014,Z3553,(R u82 Z910 82)⟩,⟨Z1224,(R u60 Z2243 60),Z3810,Z1224⟩⟩,⟨⟨(R Z323 u23 23),(R u32 Z1502 32),(R (R Z2747 u119 119) u125 125),Z4129⟩,⟨Z654,(R u98 Z1837 98),Z3194,Z654⟩,⟨(R u82 Z997 82),Z2065,Z3616,(R u82 Z997 82)⟩,⟨Z1274,(R (R Z2328 u111 111) u125 125),Z3860,Z1274⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1546,Z2781,(R u73 (R u65 Z447 65) 73)⟩,⟨Z723,Z1892,Z3317,Z723⟩,⟨(R u87 Z1053 87),(R u34 Z2122 34),Z3691,(R u87 Z1053 87)⟩,⟨Z1344,(R Z2377 u112 112),Z3897,Z1344⟩⟩,⟨⟨Z531,(R u34 Z1719 34),(R u128 Z2905 128),Z531⟩,⟨Z778,(R u98 Z1943 98),Z3460,Z778⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R Z2193 u59 59),Z3749,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨(R u32 Z1400 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3960,(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z1470 u61 61),Z2680,Z4053⟩,⟨Z618,(R (R Z1795 u67 67) u97 97),Z2997,Z618⟩,⟨Z937,(R Z2037 u48 48),Z3572,Z937⟩,⟨Z1242,(R (R Z2275 u112 112) u124 124),Z3826,Z1242⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1510,(R (R Z2752 u119 119) u125 125),(R (R Z4138 u48 48) u112 112)⟩,⟨(R u73 Z663 73),Z1852,(R (R Z3201 u61 61) u64 64),(R u73 Z663 73)⟩,⟨(R u82 Z1007 82),(R (R Z2088 u9 9) u33 33),Z3633,(R u82 Z1007 82)⟩,⟨(R u18 Z1290 18),Z2339,Z3873,(R u18 Z1290 18)⟩⟩,⟨⟨(R u73 Z455 73),(R u63 (R u32 Z1560 32) 63),Z2788,(R u73 Z455 73)⟩,⟨Z729,(R (R Z1904 u69 69) u97 97),Z3323,Z729⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),Z3716,(R u18 Z1077 18)⟩,⟨(R Z1366 u59 59),(R u63 Z2396 63),Z3918,(R Z1366 u59 59)⟩⟩,⟨⟨(R u73 Z542 73),(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),(R u73 Z542 73)⟩,⟨(R u32 Z789 32),Z1958,Z3467,(R u32 Z789 32)⟩,⟨Z1182,Z2205,Z3773,Z1182⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z2619 u55 55) u59 59),Z3970,(R u60 (R u32 Z1407 32) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1442 u96 96) u124 124),(R (R Z2642 u119 119) u123 123),Z3977⟩,⟨(R u73 Z551 73),Z1752,(R (R Z2959 u123 123) u125 125),(R u73 Z551 73)⟩,⟨Z808,Z1991,Z3495,Z808⟩,⟨(R u32 Z1202 32),(R Z2220 u123 123),Z3789,(R u32 Z1202 32)⟩⟩,⟨⟨Z288,Z1490,Z2719,Z4062⟩,⟨Z633,(R u34 Z1811 34),(R u60 Z3085 60),Z633⟩,⟨Z952,Z2047,Z3589,Z952⟩,⟨Z1262,(R Z2300 u61 61),Z3837,Z1262⟩⟩,⟨⟨Z402,(R u32 Z1516 32),Z2761,Z402⟩,⟨Z713,Z1868,(R u128 Z3219 128),Z713⟩,⟨Z1021,(R u73 Z2100 73),Z3644,Z1021⟩,⟨(R u82 Z1319 82),Z2362,Z3881,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z511 u66 66),(R u32 Z1618 32),Z2859,(R Z511 u66 66)⟩,⟨Z750,(R u34 Z1917 34),Z3333,Z750⟩,⟨(R u82 Z1109 82),(R u98 Z2158 98),Z3735,(R u82 Z1109 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2488,Z3930,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1447,(R u60 Z2652 60),Z4038⟩,⟨Z604,Z1765,Z2965,Z604⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2009 u111 111) u119 119),Z3521,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u87 Z1214 87),(R u60 Z2226 60),Z3805,(R u87 Z1214 87)⟩⟩,⟨⟨Z309,(R (R Z1499 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),(R (R Z4115 u48 48) u112 112)⟩,⟨Z648,(R u98 Z1828 98),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z648⟩,⟨(R u18 Z971 18),(R Z2059 u112 112),Z3613,(R u18 Z971 18)⟩,⟨Z1268,(R Z2324 u111 111),Z3849,Z1268⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1535,(R Z2776 u50 50),(R u73 (R u65 Z440 65) 73)⟩,⟨Z720,Z1880,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z720⟩,⟨(R (R Z1044 u17 17) u23 23),(R u73 Z2109 73),Z3684,(R (R Z1044 u17 17) u23 23)⟩,⟨(R u82 Z1331 82),Z2374,Z3885,(R u82 Z1331 82)⟩⟩,⟨⟨Z522,(R (R u32 Z1629 32) u64 64),(R (R Z2884 u55 55) u64 64),Z522⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1937 98),Z3341,(R (R Z775 u95 95) u111 111)⟩,⟨(R u87 Z1156 87),Z2172,Z3742,(R u87 Z1156 87)⟩,⟨Z1394,Z2525,Z3945,Z1394⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1464,(R u60 Z2665 60),Z4045⟩,⟨Z614,Z1780,(R u60 Z2977 60),Z614⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2017,Z3559,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1227,(R Z2245 u48 48),Z3813,Z1227⟩⟩,⟨⟨(R u87 Z334 87),(R u32 Z1503 32),(R (R Z2748 u119 119) u125 125),(R (R Z4135 u48 48) u112 112)⟩,⟨(R u73 Z656 73),(R u98 Z1839 98),(R (R Z3198 u61 61) u64 64),(R u73 Z656 73)⟩,⟨(R u82 Z998 82),Z2067,Z3619,(R u82 Z998 82)⟩,⟨(R u73 Z1277 73),Z2329,Z3861,(R u73 Z1277 73)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z1548 u96 96),Z2782,(R u73 (R u65 Z449 65) 73)⟩,⟨Z724,(R (R Z1900 u69 69) u97 97),Z3318,Z724⟩,⟨Z1058,(R u34 Z2128 34),Z3696,Z1058⟩,⟨Z1355,(R Z2378 u112 112),Z3901,Z1355⟩⟩,⟨⟨(R Z536 u9 9),(R u34 Z1720 34),(R Z2908 u119 119),(R Z536 u9 9)⟩,⟨(R u32 Z780 32),(R u98 Z1944 98),Z3462,(R u32 Z780 32)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R Z2195 u59 59),Z3756,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z2594,Z3964,(R u60 (R u32 Z1401 32) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z1471 u61 61),(R (R Z2697 u114 114) u124 124),Z4055⟩,⟨Z621,(R (R Z1796 u67 67) u97 97),Z2998,Z621⟩,⟨(R (R Z938 u17 17) u23 23),Z2040,Z3574,(R (R Z938 u17 17) u23 23)⟩,⟨Z1248,Z2276,Z3829,Z1248⟩⟩,⟨⟨Z353,(R u32 Z1512 32),Z2753,(R (R Z4140 u48 48) u112 112)⟩,⟨Z671,Z1854,(R u128 Z3215 128),Z671⟩,⟨(R u82 Z1008 82),(R (R Z2089 u9 9) u33 33),Z3635,(R u82 Z1008 82)⟩,⟨(R u18 Z1293 18),Z2349,Z3874,(R u18 Z1293 18)⟩⟩,⟨⟨(R u73 Z486 73),(R u63 (R u32 Z1563 32) 63),(R Z2800 u114 114),(R u73 Z486 73)⟩,⟨Z735,(R u34 Z1906 34),Z3324,Z735⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),Z3719,(R u18 Z1083 18)⟩,⟨(R Z1367 u59 59),(R u63 Z2398 63),Z3919,(R Z1367 u59 59)⟩⟩,⟨⟨Z544,(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),Z544⟩,⟨(R u32 Z791 32),(R Z1979 u55 55),Z3488,(R u32 Z791 32)⟩,⟨(R u32 Z1196 32),Z2211,Z3774,(R u32 Z1196 32)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R (R Z2620 u55 55) u59 59),Z3971,(R u60 (R u32 Z1412 32) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z1443 u96 96) u124 124),(R (R Z2645 u119 119) u123 123),Z3978⟩,⟨(R u73 Z554 73),Z1754,(R (R Z2960 u123 123) u125 125),(R u73 Z554 73)⟩,⟨Z814,Z1997,Z3496,Z814⟩,⟨(R Z1205 u23 23),(R (R Z2221 u111 111) u123 123),Z3794,(R Z1205 u23 23)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1495 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z4064⟩,⟨Z634,(R u34 Z1813 34),(R u60 Z3087 60),Z634⟩,⟨(R u87 Z961 87),Z2053,Z3591,(R u87 Z961 87)⟩,⟨(R u73 Z1264 73),(R Z2302 u61 61),Z3841,(R u73 Z1264 73)⟩⟩,⟨⟨Z403,Z1532,Z2762,Z403⟩,⟨Z717,Z1872,Z3222,Z717⟩,⟨Z1023,Z2102,Z3661,Z1023⟩,⟨(R u82 Z1323 82),Z2363,Z3882,(R u82 Z1323 82)⟩⟩,⟨⟨Z512,(R u32 Z1620 32),Z2871,Z512⟩,⟨Z755,(R u34 Z1922 34),Z3335,Z755⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),Z3737,(R u82 Z1113 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2499,(R (R Z3931 u48 48) u112 112),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z184,Z1452,(R u60 Z2655 60),Z4039⟩,⟨Z610,(R Z1768 u33 33),(R u60 Z2966 60),Z610⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),Z3524,(R u82 Z906 82)⟩,⟨(R u87 Z1215 87),(R u60 Z2231 60),Z3806,(R u87 Z1215 87)⟩⟩,⟨⟨Z315,Z1500,Z2733,(R (R Z4124 u48 48) u112 112)⟩,⟨(R u73 Z650 73),(R u98 Z1829 98),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u73 Z650 73)⟩,⟨(R u18 Z981 18),(R Z2063 u112 112),Z3614,(R u18 Z981 18)⟩,⟨(R u73 Z1271 73),(R (R Z2325 u111 111) u125 125),Z3854,(R u73 Z1271 73)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1536,(R Z2778 u50 50),(R u73 (R u65 Z443 65) 73)⟩,⟨Z721,Z1881,(R u128 (R u127 Z3292 127) 128),Z721⟩,⟨(R (R Z1046 u17 17) u23 23),Z2117,Z3686,(R (R Z1046 u17 17) u23 23)⟩,⟨(R u82 Z1332 82),Z2375,Z3886,(R u82 Z1332 82)⟩⟩,⟨⟨Z529,(R (R u32 Z1630 32) u64 64),(R u128 Z2896 128),Z529⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1938 98),Z3385,(R (R Z776 u95 95) u111 111)⟩,⟨(R u87 Z1158 87),Z2174,Z3745,(R u87 Z1158 87)⟩,⟨(R u32 Z1395 32),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3952 u48 48) u112 112),(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1468,(R Z2670 u50 50),Z4046⟩,⟨Z615,Z1789,(R u60 Z2978 60),Z615⟩,⟨Z917,Z2021,Z3560,Z917⟩,⟨Z1235,Z2253,Z3817,Z1235⟩⟩,⟨⟨(R u87 Z336 87),(R u32 Z1504 32),(R Z2749 u119 119),(R (R Z4136 u48 48) u112 112)⟩,⟨(R u73 Z657 73),(R u98 Z1840 98),(R (R Z3199 u61 61) u64 64),(R u73 Z657 73)⟩,⟨(R u82 Z999 82),Z2070,Z3620,(R u82 Z999 82)⟩,⟨(R u73 Z1280 73),Z2335,Z3866,(R u73 Z1280 73)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z1552 u96 96),Z2783,(R u73 (R u65 Z450 65) 73)⟩,⟨Z725,(R (R Z1901 u69 69) u97 97),Z3319,Z725⟩,⟨(R u87 Z1064 87),(R u34 Z2131 34),Z3704,(R u87 Z1064 87)⟩,⟨(R Z1363 u59 59),(R Z2379 u112 112),Z3908,(R Z1363 u59 59)⟩⟩,⟨⟨(R u73 Z539 73),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2912,(R u73 Z539 73)⟩,⟨(R u32 Z783 32),(R u98 Z1948 98),Z3463,(R u32 Z783 32)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R Z2196 u59 59),Z3763,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨(R u60 Z1403 60),(R (R Z2615 u55 55) u59 59),Z3965,(R u60 Z1403 60)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z1473 u61 61),(R (R Z2699 u114 114) u124 124),(R (R Z4056 u48 48) u112 112)⟩,⟨Z622,Z1799,Z3001,Z622⟩,⟨(R (R Z940 u17 17) u23 23),Z2041,Z3575,(R (R Z940 u17 17) u23 23)⟩,⟨(R (R Z1256 u9 9) u17 17),Z2281,Z3830,(R (R Z1256 u9 9) u17 17)⟩⟩,⟨⟨Z386,(R u32 Z1513 32),Z2755,Z4154⟩,⟨Z701,Z1860,(R u128 Z3216 128),Z701⟩,⟨(R u82 Z1009 82),Z2093,Z3637,(R u82 Z1009 82)⟩,⟨(R u18 Z1303 18),(R Z2351 u48 48),Z3875,(R u18 Z1303 18)⟩⟩,⟨⟨(R u73 Z489 73),(R u63 Z1569 63),(R Z2802 u114 114),(R u73 Z489 73)⟩,⟨Z747,(R u34 Z1910 34),Z3325,Z747⟩,⟨(R u18 Z1089 18),(R u98 Z2151 98),Z3722,(R u18 Z1089 18)⟩,⟨Z1369,(R u63 Z2399 63),Z3923,Z1369⟩⟩,⟨⟨Z545,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2935 u59 59) u61 61),Z545⟩,⟨(R u32 Z794 32),(R Z1983 u55 55),Z3489,(R u32 Z794 32)⟩,⟨(R u32 Z1197 32),(R (R Z2217 u111 111) u123 123),Z3784,(R u32 Z1197 32)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z2630,(R (R Z3972 u48 48) u112 112),(R u60 (R u32 Z1413 32) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z1445 u96 96) u124 124),(R (R Z2646 u119 119) u123 123),Z3980⟩,⟨Z557,Z1763,(R (R Z2961 u123 123) u125 125),Z557⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z2005 u111 111) u119 119),Z3498,(R (R Z827 u96 96) u112 112)⟩,⟨(R u87 Z1211 87),(R (R Z2222 u111 111) u123 123),Z3801,(R u87 Z1211 87)⟩⟩,⟨⟨Z300,(R (R Z1496 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u73 Z645 73),(R u98 Z1826 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u73 Z645 73)⟩,⟨(R (R Z967 u67 67) u81 81),Z2056,Z3593,(R (R Z967 u67 67) u81 81)⟩,⟨Z1265,Z2307,Z3845,Z1265⟩⟩,⟨⟨Z405,Z1533,Z2767,Z405⟩,⟨Z718,(R Z1875 u33 33),(R Z3228 u125 125),Z718⟩,⟨Z1032,(R u73 Z2103 73),Z3670,Z1032⟩,⟨(R u82 Z1325 82),Z2364,Z3883,(R u82 Z1325 82)⟩⟩,⟨⟨Z518,(R u32 Z1623 32),(R (R Z2880 u55 55) u64 64),Z518⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1932 98),Z3337,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1119 82),Z2166,Z3739,(R u82 Z1119 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3940,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z185,Z1453,(R u60 Z2656 60),Z4040⟩,⟨Z612,Z1777,(R u60 Z2968 60),Z612⟩,⟨(R u82 Z907 82),Z2011,Z3546,(R u82 Z907 82)⟩,⟨(R u87 Z1218 87),(R u60 Z2233 60),Z3809,(R u87 Z1218 87)⟩⟩,⟨⟨Z318,(R u32 Z1501 32),Z2736,Z4127⟩,⟨(R u73 Z651 73),(R u98 Z1836 98),Z3177,(R u73 Z651 73)⟩,⟨(R u18 Z985 18),Z2064,Z3615,(R u18 Z985 18)⟩,⟨(R u73 Z1273 73),(R (R Z2326 u111 111) u125 125),Z3858,(R u73 Z1273 73)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1545,(R Z2779 u50 50),(R u73 (R u65 Z446 65) 73)⟩,⟨Z722,Z1886,(R u128 (R (R (R Z3316 u96 96) u112 112) u124 124) 128),Z722⟩,⟨(R u87 Z1051 87),(R u34 Z2119 34),Z3690,(R u87 Z1051 87)⟩,⟨Z1341,(R Z2376 u112 112),Z3895,Z1341⟩⟩,⟨⟨Z530,(R (R u32 Z1631 32) u64 64),(R u128 Z2903 128),Z530⟩,⟨Z777,(R u98 Z1942 98),Z3424,Z777⟩,⟨(R u87 Z1167 87),(R Z2191 u59 59),Z3747,(R u87 Z1167 87)⟩,⟨(R u32 Z1399 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3957,(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z1469 u61 61),Z2679,Z4049⟩,⟨Z617,(R (R Z1794 u67 67) u97 97),(R Z2990 u50 50),Z617⟩,⟨Z926,(R Z2033 u48 48),Z3561,Z926⟩,⟨Z1236,Z2258,Z3823,Z1236⟩⟩,⟨⟨(R u87 Z346 87),Z1509,(R (R Z2750 u119 119) u125 125),(R (R Z4137 u48 48) u112 112)⟩,⟨Z660,(R u98 Z1841 98),(R (R Z3200 u61 61) u64 64),Z660⟩,⟨(R u82 Z1000 82),Z2076,Z3632,(R u82 Z1000 82)⟩,⟨Z1288,Z2337,Z3868,Z1288⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u63 (R u32 Z1557 32) 63),Z2787,(R u73 (R u65 Z452 65) 73)⟩,⟨Z726,(R (R Z1903 u69 69) u97 97),Z3321,Z726⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z2134 34),Z3706,(R (R Z1074 u69 69) u81 81)⟩,⟨(R Z1364 u59 59),(R u63 Z2394 63),(R (R Z3909 u48 48) u112 112),(R Z1364 u59 59)⟩⟩,⟨⟨(R u73 Z541 73),(R u98 Z1735 98),Z2920,(R u73 Z541 73)⟩,⟨(R u32 Z785 32),Z1955,Z3465,(R u32 Z785 32)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2198,Z3771,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R u60 Z1404 60),(R (R Z2616 u55 55) u59 59),Z3969,(R u60 Z1404 60)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1478,Z2700,Z4059⟩,⟨Z628,(R u34 Z1801 34),(R (R Z3015 u114 114) u124 124),Z628⟩,⟨(R u87 Z948 87),Z2043,Z3578,(R u87 Z948 87)⟩,⟨(R (R Z1259 u9 9) u17 17),(R Z2297 u61 61),Z3833,(R (R Z1259 u9 9) u17 17)⟩⟩,⟨⟨Z399,(R u32 Z1514 32),Z2756,Z4158⟩,⟨Z707,Z1866,(R u128 Z3217 128),Z707⟩,⟨(R u82 Z1011 82),(R u73 Z2094 73),Z3639,(R u82 Z1011 82)⟩,⟨(R u18 Z1306 18),(R Z2355 u48 48),Z3876,(R u18 Z1306 18)⟩⟩,⟨⟨Z497,(R u63 Z1572 63),(R Z2804 u114 114),Z497⟩,⟨Z748,(R u34 Z1911 34),Z3327,Z748⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3726,(R u82 Z1103 82)⟩,⟨Z1375,(R u63 Z2401 63),Z3924,Z1375⟩⟩,⟨⟨Z548,Z1746,(R (R Z2938 u59 59) u61 61),Z548⟩,⟨Z804,(R Z1984 u55 55),Z3491,Z804⟩,⟨(R u32 Z1199 32),(R Z2218 u111 111),Z3786,(R u32 Z1199 32)⟩,⟨Z1423,Z2636,Z3975,Z1423⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
