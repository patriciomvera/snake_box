import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2567496 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11677958190) (lf 155655) (lf 155655)) (lf 96218744414351) (lf 14027448521) (lf 14020088509751603462204)) (node (node (lf 12013756563) (lf 15435874405) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835947558) (lf 119311441649815) (lf 3227973)) (node (lf 121508719730837) (lf 103916332548268) (lf 1810593) (lf 3457393)) (node (lf 127005875314855) (lf 14564335817) (lf 1941613) (lf 126454038577176))) (node (node (node (lf 109962438312073) (lf 117660227125306) (lf 109962438312073) (lf 109962438312073)) (lf 97318524493969) (lf 102158438020455122562727954) (lf 3383707)) (node (node (lf 30238247673863) (lf 15436054630) (lf 30238247673863) (lf 30238247673863)) (lf 3825655849) (lf 14564384969) (lf 3539279)) (node (lf 18143888220177) (lf 1441185969646010416) (lf 827491) (lf 3473785)) (node (lf 12416589993) (lf 129207314800843) (lf 1657386792527921200) (lf 15369207836))) (node (node (node (lf 43431850270727) (lf 15704342595) (lf 43431850270727) (lf 43431850270727)) (lf 102816485367955) (lf 6241820755) (lf 3162411)) (node (lf 48930482233367) (lf 101716906541208) (lf 12765570287405265141786) (lf 3473755)) (node (lf 352291) (lf 1745101) (lf 127558852821190) (lf 3539327)) (node (lf 90068884532266470469812234) (lf 15906513101) (lf 1099011914909499570) (lf 13825761358))) (node (node (node (lf 7674638256168252850312) (lf 14362124374) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852236853) (lf 1761367) (lf 3473719)) (node (lf 12550643867) (lf 103366643761306) (lf 14832853205) (lf 3539303)) (node (lf 1876141) (lf 127008023060679) (lf 1925227) (lf 9664593936)) (node (lf 12684992683) (lf 114912858267791) (lf 134706416615636) (lf 1335416)))) (node (node (node (node (lf 9518817198302440800262) (lf 117659958689846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218677297294) (lf 14027399313) (lf 3187075)) (node (node (lf 15944596496403) (lf 917605) (lf 15944596496403) (lf 15944596496403)) (lf 101717107957927) (lf 118761685827734) (lf 3162439)) (node (lf 8117414155484147122316) (lf 516143) (lf 1712289) (lf 3391859)) (node (lf 1035927981128999074) (lf 15638012041) (lf 68726792478797) (lf 10201530392))) (node (node (node (lf 2885902347) (lf 126456320278586) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 133605361361107) (lf 3522845)) (node (node (lf 10268893331) (lf 15704490090) (lf 10268893331) (lf 10268893331)) (lf 66524279136281) (lf 14564270233) (lf 3195219)) (node (lf 1297054836503805968) (lf 1441184869865881632) (lf 1876195) (lf 3375485)) (node (lf 15637881001) (lf 1679437) (lf 64329148555347) (lf 133051376877596))) (node (node (node (lf 11745239183) (lf 1015875) (lf 11745239183) (lf 11745239183)) (lf 133603213631667) (lf 7852499029) (lf 3408175)) (node (lf 119307817394325) (lf 33539064422427) (lf 120960977617098) (lf 3162463)) (node (lf 1400995) (lf 1630279) (lf 127008761233574) (lf 10939924496)) (node (lf 129205167055019) (lf 8707854109071898132620) (lf 66528306159701) (lf 14631067738))) (node (node (node (lf 3422740499) (lf 14362214486) (lf 3422740499) (lf 3422740499)) (lf 12685058227) (lf 52232775721031) (lf 3391803)) (node (lf 120409073885339) (lf 4094124085) (lf 121510733389981) (lf 3391851)) (node (lf 30239724216359) (lf 126458200129735) (lf 1630362445917470794) (lf 85772107743256)) (node (lf 15906250925) (lf 114363102445710) (lf 66528305946681) (lf 102266258800686)))) (node (node (node (node (lf 2617368583) (lf 126456051843126) (lf 2617368583) (lf 2617368583)) (lf 62125695688745) (lf 63227757764691) (lf 3293443)) (node (node (lf 117108525670547) (lf 983141) (lf 117108525670547) (lf 117108525670547)) (lf 101167352135846) (lf 66526426882121) (lf 3244363)) (node (lf 10805764239) (lf 4228358201) (lf 106993846205060452603936802) (lf 3539315)) (node (lf 7046766631) (lf 58829979639883) (lf 110016824868412175078228012) (lf 95667980976156))) (node (node (node (lf 24740957921293) (lf 12483231802) (lf 24740957921293) (lf 24740957921293)) (lf 32439284424723) (lf 120410953375891) (lf 3227941)) (node (node (lf 14429659287) (lf 16241328242) (lf 14429659287) (lf 14429659287)) (lf 8120639529) (lf 52233044189259) (lf 3408215)) (node (lf 10805780625) (lf 811075) (lf 1892455) (lf 3473789)) (node (lf 58827026571307) (lf 7315529805) (lf 1666395641519816754) (lf 11678277678))) (node (node (node (lf 113261375783055) (lf 15369617486) (lf 113261375783055) (lf 113261375783055)) (lf 8929043885775664726162) (lf 16443416787) (lf 3522863)) (node (lf 7969822190145161576584) (lf 11584834534455803985946) (lf 120410617757850) (lf 3162467)) (node (lf 10773348927599370633250) (lf 56630687948871) (lf 62129454243881) (lf 9664225296)) (node (lf 1417261) (lf 52232238784583) (lf 68727597867093) (lf 15436374118))) (node (node (node (lf 5570453523) (lf 14630559834) (lf 5570453523) (lf 5570453523)) (lf 12416622741) (lf 47834326425623) (lf 3408193)) (node (lf 120409073868947) (lf 68723570860085) (lf 6376087639) (lf 3539307)) (node (lf 56628540203047) (lf 7047028807) (lf 130307900334283) (lf 100065759117336)) (node (lf 1433647) (lf 62127843434569) (lf 1693419987324829752) (lf 119858445107246)))) (node (node (node (node (lf 4765048839) (lf 12214796342) (lf 4765048839) (lf 4765048839)) (lf 7583703085) (lf 63227757748243) (lf 3449251)) (node (node (lf 954862087519273109) (lf 128658296356966) (lf 954862087519273109) (lf 954862087519273109)) (lf 100617260679318) (lf 66526426767385) (lf 3408207)) (node (lf 10738679950) (lf 4094107697) (lf 1053968771944571042) (lf 3375481)) (node (lf 11879653543) (lf 99739700883462732043010058) (lf 62129722695761) (lf 113260167282716))) (node (node (node (lf 112161730035853) (lf 14630469699) (lf 112161730035853) (lf 112161730035853)) (lf 92487031319405306755432466) (lf 1089988771796639890) (lf 3162407)) (node (lf 118209782145171) (lf 101717107875993) (lf 50033349713947) (lf 3342681)) (node (lf 10805813393) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 3408255)) (node (lf 58827026554891) (lf 14832738507) (lf 133605898215603) (lf 12483584058))) (node (node (node (lf 97316511015053) (lf 133054732320846) (lf 97316511015053) (lf 97316511015053)) (lf 4094074931) (lf 14564368533) (lf 3522869)) (node (lf 50031738724379) (lf 102816351084699) (lf 68725718605853) (lf 3408231)) (node (lf 1417385) (lf 98530627489893313900199942) (lf 108807456308923179341512744) (lf 9664503824)) (node (lf 4094042157) (lf 12322848423588720590862) (lf 112434528969722038816768052) (lf 1335408))) (node (node (node (lf 14161191059) (lf 14630649946) (lf 14161191059) (lf 14161191059)) (lf 9002857885867424759956) (lf 12617996333166656798742) (lf 3522881)) (node (lf 51131384602653) (lf 8389107757) (lf 1810649) (lf 3285391)) (node (lf 88859811084653856798556166) (lf 14027399367) (lf 129758144512170) (lf 117657945423896)) (node (lf 11142112670088899674126) (lf 62127843385361) (lf 1711436585663037532) (lf 128654538260526))))) (node (node (node (node (node (lf 548871) (lf 102266795671606) (lf 548871) (lf 548871)) (lf 96768768688294) (lf 114912858284177) (lf 778303)) (node (node (lf 14161240211) (lf 15436914790) (lf 14161240211) (lf 14161240211)) (lf 11437260579666835947542) (lf 118211661586583) (lf 3260741)) (node (lf 8117288054694580748428) (lf 103915929829532) (lf 1777873) (lf 3482023)) (node (lf 127005875364007) (lf 15638077641) (lf 68727060930667) (lf 128653061865496))) (node (node (node (lf 1812062219) (lf 119859250413626) (lf 1812062219) (lf 1812062219)) (lf 97318457409704) (lf 120410953392339) (lf 3522833)) (node (node (lf 47832447000599) (lf 15704391786) (lf 47832447000599) (lf 47832447000599)) (lf 3825655833) (lf 14564384921) (lf 3244369)) (node (lf 2214830105) (lf 1441185969646010400) (lf 860261) (lf 3539321)) (node (lf 11879653513) (lf 119860593524939) (lf 1657386792527724592) (lf 126454307012636))) (node (node (node (lf 43433863553039) (lf 917571) (lf 43433863553039) (lf 43433863553039)) (lf 133603213615283) (lf 7852433491) (lf 3244331)) (node (lf 48930482233365) (lf 1531963) (lf 121510733439179) (lf 3490139)) (node (lf 417827) (lf 1876173) (lf 127558852821158) (lf 83572547584016)) (node (lf 102816082665643) (lf 14027432077) (lf 133605831098546) (lf 14362001443))) (node (node (node (lf 7674638256168252833928) (lf 15369683030) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852171285) (lf 52232775721043) (lf 3506487)) (node (lf 14698127515) (lf 846779546229620890) (lf 14832853197) (lf 3309929)) (node (lf 1876149) (lf 127008023109831) (lf 59930565173291) (lf 133050571571216)) (node (lf 11611234445) (lf 113813078204559) (lf 134705476960436) (lf 1015843)))) (node (node (node (node (lf 1335443) (lf 119858981978166) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 941365585509941392) (lf 3195139)) (node (node (lf 46732801122323) (lf 1876080) (lf 46732801122323) (lf 46732801122323)) (lf 101717107859607) (lf 118211594469526) (lf 3211591)) (node (lf 8117414157133615890572) (lf 4228341815) (lf 120960776274080) (lf 3424627)) (node (lf 1384489) (lf 1663051) (lf 68727060930637) (lf 10201563160))) (node (node (node (lf 5033385995) (lf 128655343566906) (lf 5033385995) (lf 5033385995)) (lf 63225610018867) (lf 120410819158163) (lf 3293473)) (node (node (lf 100615582834835) (lf 16241279088) (lf 100615582834835) (lf 100615582834835)) (lf 3825639449) (lf 977398781112287384) (lf 3277139)) (node (lf 10805813401) (lf 581699) (lf 1908965) (lf 3391869)) (node (lf 15637749897) (lf 5436448843) (lf 64329148555315) (lf 10469965852))) (node (node (node (lf 13892722831) (lf 117661569302606) (lf 13892722831) (lf 13892722831)) (lf 133602945163411) (lf 7852433429) (lf 3440943)) (node (lf 119309428007049) (lf 32439015923739) (lf 990912328639266970) (lf 3211615)) (node (lf 1466531) (lf 47834058006599) (lf 1908841) (lf 95667175669776)) (node (lf 837765199746654370) (lf 1695823) (lf 66528306159669) (lf 1876003))) (node (node (node (lf 5570224147) (lf 133055269191766) (lf 5570224147) (lf 5570224147)) (lf 12148170901) (lf 52232775720983) (lf 3522875)) (node (lf 12550627475) (lf 4094124077) (lf 14832803997) (lf 3441003)) (node (lf 56628003282983) (lf 1646665) (lf 1630362445917470762) (lf 10200834072)) (node (lf 12684992653) (lf 113813011087502) (lf 1693419988130267224) (lf 11677491246)))) (node (node (node (node (lf 4764852231) (lf 128655075131446) (lf 4764852231) (lf 4764852231)) (lf 3288719377) (lf 63228026200147) (lf 3326211)) (node (node (lf 117108525703317) (lf 1876088) (lf 117108525703317) (lf 117108525703317)) (lf 101167352135830) (lf 48934106505241) (lf 3260747)) (node (lf 10403111055) (lf 4228358193) (lf 106994141352965631956762658) (lf 3309941)) (node (lf 3825606697) (lf 50033081278475) (lf 130307900154029) (lf 100066027552796))) (node (node (node (lf 112710479126669) (lf 12483264570) (lf 112710479126669) (lf 112710479126669)) (lf 63225878470707) (lf 133605092909203) (lf 3260709)) (node (node (lf 118209782161559) (lf 16241361010) (lf 118209782161559) (lf 118209782161559)) (lf 8120639513) (lf 51133398278219) (lf 3424599)) (node (lf 1319065) (lf 598083) (lf 57731273482279) (lf 3539325)) (node (lf 58827831877675) (lf 7315628109) (lf 1666395641519685682) (lf 12214255651))) (node (node (node (lf 1187857) (lf 126457662455886) (lf 1187857) (lf 1187857)) (lf 8929061900174174208146) (lf 14295916693) (lf 3162419)) (node (lf 1269787) (lf 11584834533905444192282) (lf 1810525) (lf 3309923)) (node (lf 1384611) (lf 47834057990151) (lf 66527500754985) (lf 113259361976336)) (node (lf 3288703019) (lf 52232104534031) (lf 68727597867061) (lf 15704342563))) (node (node (node (lf 10134659219) (lf 15369715802) (lf 10134659219) (lf 10134659219)) (lf 16443187381) (lf 12617996333166656897094) (lf 3440961)) (node (lf 981886983818403986) (lf 68723570860077) (lf 6376087631) (lf 3244397)) (node (lf 56628003266567) (lf 5973352521) (lf 130307900137643) (lf 102264782405656)) (node (lf 26941189349415) (lf 44535523123217) (lf 68727329366109) (lf 11677769774)))) (node (node (node (node (lf 22541666230281) (lf 12214829110) (lf 22541666230281) (lf 22541666230281)) (lf 3288670225) (lf 63228026183699) (lf 3482023)) (node (node (lf 1237015) (lf 15435956326) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 12691760790363645214744) (lf 3440975)) (node (lf 10738647182) (lf 4094107681) (lf 1089997568963535010) (lf 3408249)) (node (lf 12416524455) (lf 120410416455883) (lf 62129722695729) (lf 117658213859356))) (node (node (node (lf 1171471) (lf 827459) (lf 1171471) (lf 1171471)) (lf 102816619602099) (lf 1089990970819895442) (lf 3211559)) (node (lf 14429905047) (lf 101717040857256) (lf 12765570287955625001034) (lf 3359067)) (node (lf 10805780625) (lf 1679561) (lf 1612345848116068390) (lf 3441023)) (node (lf 58827831861259) (lf 15906480331) (lf 134156727894226) (lf 548899))) (node (node (node (lf 114908697059465) (lf 13825409102) (lf 114908697059465) (lf 114908697059465)) (lf 7852171315) (lf 16443482325) (lf 3359031)) (node (lf 50031738707987) (lf 846779546229620890) (lf 68725718556701) (lf 3424615)) (node (lf 1482921) (lf 98531217821732469624815622) (lf 108807751456828358694338600) (lf 15369109520)) (node (lf 7315365933) (lf 12322848423038629232654) (lf 112434676543674628493180980) (lf 16241279011))) (node (node (node (lf 10403111059) (lf 133055537627226) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 12617996332616565440534) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 8389107741) (lf 14832836769) (lf 3375473)) (node (lf 88859811120682653817520134) (lf 14564270279) (lf 129758144315562) (lf 119856968712216)) (node (lf 11142112670088899641358) (lf 12396576851988690042896) (lf 1711436585663037500) (lf 11677859886))))) (node (node (node (node (node (lf 548875) (lf 12214362166) (lf 548875) (lf 548875)) (lf 96768768688270) (lf 14027448465) (lf 25636356158)) (node (node (lf 14161436819) (lf 15704342629) (lf 14161436819) (lf 14161436819)) (lf 11437260579666835849238) (lf 118761685926086) (lf 3293509)) (node (lf 8117414157133615939732) (lf 516155) (lf 14564335777) (lf 3539313)) (node (lf 819750800968704162) (lf 14027399305) (lf 62129722712141) (lf 10201464856))) (node (node (node (lf 2885804043) (lf 12483076154) (lf 2885804043) (lf 2885804043)) (lf 97318323159184) (lf 133605092925651) (lf 3375385)) (node (node (lf 47832446984211) (lf 133056611369066) (lf 47832446984211) (lf 47832446984211)) (lf 8120639543) (lf 119311441666201) (lf 3293521)) (node (lf 2214830097) (lf 1441185969645944864) (lf 893029) (lf 3187075)) (node (lf 15637815465) (lf 128656686547147) (lf 1657386792259289136) (lf 128653330300956))) (node (node (node (lf 43433863536651) (lf 16241279043) (lf 43433863536651) (lf 43433863536651)) (lf 133602810945683) (lf 6241853525) (lf 3326251)) (node (lf 48932092846089) (lf 33539064487979) (lf 121510733439131) (lf 3539291)) (node (lf 811043) (lf 1876181) (lf 1044962122311188646) (lf 85771570872336)) (node (lf 129204361732267) (lf 15906611405) (lf 2007157) (lf 14362632278))) (node (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 93091568025198314593337364) (lf 48934106587207) (lf 3522871)) (node (lf 102814874558611) (lf 102816283967642) (lf 14832853149) (lf 3342697)) (node (lf 1026919682631073954) (lf 117661570236615) (lf 59930564976683) (lf 9664659472)) (node (lf 15906218155) (lf 114363102478534) (lf 66528306077785) (lf 1335420)))) (node (node (node (node (lf 1327250) (lf 12214640694) (lf 1327250) (lf 1327250)) (lf 3288719405) (lf 1728595) (lf 3260675)) (node (node (lf 29139004497941) (lf 16241279077) (lf 29139004497941) (lf 29139004497941)) (lf 100617327796375) (lf 1777753) (lf 3293511)) (node (lf 10805797015) (lf 4228341807) (lf 1859683) (lf 3473779)) (node (lf 3288670247) (lf 50033081294923) (lf 68727060930605) (lf 10469269532))) (node (node (node (lf 5033517067) (lf 12483166266) (lf 5033517067) (lf 5033517067)) (lf 32439150206995) (lf 133604958691475) (lf 3178789)) (node (node (lf 118207768879251) (lf 983152) (lf 118207768879251) (lf 118207768879251)) (lf 8120639541) (lf 1794139) (lf 3342675)) (node (lf 10805813393) (lf 614467) (lf 1941733) (lf 3416479)) (node (lf 1400875) (lf 6241755211) (lf 64329148424243) (lf 10469998620))) (node (node (node (lf 113811198713999) (lf 119860592590926) (lf 113811198713999) (lf 113811198713999)) (lf 133603213598867) (lf 14564368595) (lf 3457327)) (node (lf 7969714099905612644488) (lf 11584834534455804051498) (lf 120960977617050) (lf 3318163)) (node (lf 1859747) (lf 56630151028807) (lf 66528037642343) (lf 100065222246416)) (node (lf 1053937981860438178) (lf 44535523139655) (lf 68727329415253) (lf 1876131))) (node (node (node (lf 3422773267) (lf 14362280022) (lf 3422773267) (lf 3422773267)) (lf 16443154611) (lf 48934106488855) (lf 3350935)) (node (lf 14698111123) (lf 4094124061) (lf 14832738461) (lf 3457387)) (node (lf 56628540153895) (lf 5436416071) (lf 1630362445917274154) (lf 10939990040)) (node (lf 15906349229) (lf 1712209) (lf 1693419988130267192) (lf 113261375242286)))) (node (node (node (node (lf 2617434119) (lf 12214730806) (lf 2617434119) (lf 2617434119)) (lf 7583703087) (lf 63228026216531) (lf 3350935)) (node (node (lf 954862087250813074) (lf 1015909) (lf 954862087250813074) (lf 954862087250813074)) (lf 828762948696850582) (lf 66526426882073) (lf 3342667)) (node (lf 87971266216078) (lf 4228325425) (lf 106994141370980030466244642) (lf 3342709)) (node (lf 7046897705) (lf 58829174300683) (lf 130307833233612) (lf 102265050841116))) (node (node (node (lf 112711552868493) (lf 13825065027) (lf 112711552868493) (lf 112711552868493)) (lf 92484965266054652776169490) (lf 133605361344659) (lf 3309861)) (node (node (lf 12282159251) (lf 1015928) (lf 12282159251) (lf 12282159251)) (lf 66524279021593) (lf 51133398278171) (lf 3473751)) (node (lf 1319057) (lf 630851) (lf 56631493189671) (lf 3359103)) (node (lf 32438747488267) (lf 7315496973) (lf 1666395090623021106) (lf 12215148598))) (node (node (node (lf 44532435656719) (lf 128656685744206) (lf 44532435656719) (lf 44532435656719)) (lf 1482805) (lf 14832836821) (lf 3277107)) (node (lf 50029725442067) (lf 103916399648939) (lf 68725718605909) (lf 3342691)) (node (lf 1417379) (lf 56630151012359) (lf 66528037642313) (lf 117657408552976)) (node (lf 4094009387) (lf 12322848423588720623686) (lf 66528305913909) (lf 15704809578))) (node (node (node (lf 10403094675) (lf 126458467762266) (lf 10403094675) (lf 10403094675)) (lf 12685058197) (lf 12617996333166656897046) (lf 3473729)) (node (lf 1286173) (lf 68723570860061) (lf 6376054863) (lf 3309933)) (node (lf 56628540137479) (lf 7047094345) (lf 129207851638955) (lf 10201096216)) (node (lf 25841409253391) (lf 62127843434513) (lf 68727329366077) (lf 15369355310)))) (node (node (node (node (lf 92919001391241) (lf 12482797626) (lf 92919001391241) (lf 92919001391241)) (lf 7583703081) (lf 102157552558725185994768402) (lf 3514795)) (node (node (lf 30238247673875) (lf 133056342933606) (lf 30238247673875) (lf 30238247673875)) (lf 3825655861) (lf 14564384981) (lf 3457359)) (node (lf 10335993998) (lf 4094042145) (lf 1089999767986790562) (lf 3424633)) (node (lf 11342766217) (lf 129206509478091) (lf 62129454063665) (lf 119857237147676))) (node (node (node (lf 25839664226315) (lf 1876035) (lf 25839664226315) (lf 25839664226315)) (lf 100617462112403) (lf 1744981) (lf 3309863)) (node (lf 963870386017198226) (lf 101717040857240) (lf 12765570287955625000986) (lf 3391835)) (node (lf 1335331) (lf 1745097) (lf 1612345298024710182) (lf 3473791)) (node (lf 90067113590792198824411146) (lf 13758980237) (lf 134156727894194) (lf 1335363))) (node (node (node (lf 7674566190327676371080) (lf 13825441870) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094107701) (lf 14832803989) (lf 3408183)) (node (lf 50031738707979) (lf 103366643826858) (lf 68725718491165) (lf 3457383)) (node (lf 1876137) (lf 118211393167559) (lf 108807751488355205353373736) (lf 126453501706256)) (node (lf 7315234829) (lf 114912858300615) (lf 112434676557187076642734132) (lf 16241680498))) (node (node (node (lf 12013723795) (lf 14630715482) (lf 12013723795) (lf 12013723795)) (lf 31339772796967) (lf 119311441748167) (lf 3178821)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 1810641) (lf 3408241)) (node (lf 100617059377319) (lf 15638012103) (lf 1062978719843958954) (lf 10201374744)) (node (lf 11142112669538808283150) (lf 14027448525) (lf 1711436585662906428) (lf 133052584837166))))) (node (node (node (node (node (lf 548883) (lf 113261912113206) (lf 548883) (lf 548883)) (lf 96768768655502) (lf 14027432081) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 15705350250) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437260579116744491030) (lf 118761685926038) (lf 3342661)) (node (lf 8117414157133615939724) (lf 516151) (lf 1777825) (lf 3359091)) (node (lf 1035923583082487970) (lf 15638143177) (lf 62129722712109) (lf 133051108442136))) (node (node (node (lf 5033287691) (lf 15369453626) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 118211795902611) (lf 3490077)) (node (node (lf 47832446984199) (lf 15704457322) (lf 47832446984199) (lf 47832446984199)) (lf 66524279136297) (lf 14564368537) (lf 3162451)) (node (lf 2214797329) (lf 1441185969377509408) (lf 958565) (lf 3219847)) (node (lf 12416524425) (lf 128657491853515) (lf 1990771) (lf 10469900316))) (node (node (node (lf 43433863536647) (lf 983107) (lf 43433863536647) (lf 43433863536647)) (lf 102816619585683) (lf 7852466261) (lf 3359023)) (node (lf 84628054252200188107210760) (lf 33539064487963) (lf 121510733373595) (lf 3244381)) (node (lf 1368227) (lf 125358554317000) (lf 127558852591782) (lf 9663963152)) (node (lf 129205167038635) (lf 15906480269) (lf 68727597867123) (lf 14630469667))) (node (node (node (lf 1812127763) (lf 128657222615126) (lf 1812127763) (lf 1812127763)) (lf 12416622771) (lf 48934106587159) (lf 3359035)) (node (lf 120407060603027) (lf 1548349) (lf 121510733455517) (lf 3359083)) (node (lf 1368103) (lf 126457663258823) (lf 58830516477995) (lf 9664692240)) (node (lf 12685025453) (lf 114363102478478) (lf 66528306077753) (lf 100067235512366)))) (node (node (node (node (lf 1543626759) (lf 15369420854) (lf 1543626759) (lf 1543626759)) (lf 3288719401) (lf 50033618231379) (lf 3285391)) (node (node (lf 86321931657363) (lf 16242221170) (lf 86321931657363) (lf 86321931657363)) (lf 828762948696850582) (lf 66526426882133) (lf 3162443)) (node (lf 10805797007) (lf 4228309039) (lf 63229100089443) (lf 3506547)) (node (lf 3825541159) (lf 58829979623499) (lf 110016382146554406048989228) (lf 10940022812))) (node (node (node (lf 15944059559947) (lf 133053390143546) (lf 15944059559947) (lf 15944059559947)) (lf 63225878454323) (lf 133605361377491) (lf 3195173)) (node (node (lf 12282175639) (lf 1015920) (lf 12282175639) (lf 12282175639)) (lf 3825541145) (lf 52233044189267) (lf 3359063)) (node (lf 1319069) (lf 680003) (lf 2007269) (lf 3441021)) (node (lf 32438747504683) (lf 6241787981) (lf 1666395641519816786) (lf 11677319203))) (node (node (node (lf 13892968591) (lf 13825253454) (lf 13892968591) (lf 13892968591)) (lf 6863008549520194945170) (lf 14832804051) (lf 3506479)) (node (lf 7969822190145161576596) (lf 11584834534455804051482) (lf 120960977551514) (lf 3514795)) (node (lf 434221) (lf 56630687899719) (lf 62129454243913) (lf 102264245534736)) (node (lf 1053944578930204834) (lf 52232238784587) (lf 68727329415221) (lf 15435874339))) (node (node (node (lf 5570256915) (lf 14362312790) (lf 5570256915) (lf 5570256915)) (lf 12685090997) (lf 52232641470487) (lf 3375425)) (node (lf 14698373275) (lf 8389107771) (lf 995415378645057692) (lf 3506539)) (node (lf 30239724199943) (lf 5973286983) (lf 1630361895557480490) (lf 95667712540696)) (node (lf 15906218125) (lf 62127843434573) (lf 1693419988130136120) (lf 117659421818926)))) (node (node (node (node (lf 4764917767) (lf 133053121708086) (lf 4764917767) (lf 4764917767)) (lf 62125695688721) (lf 50033618214931) (lf 3416479)) (node (node (lf 954862087519248530) (lf 1876092) (lf 954862087519248530) (lf 954862087519248530)) (lf 101167352037526) (lf 66526426865689) (lf 3359055)) (node (lf 10738679958) (lf 4228259873) (lf 133606435250403) (lf 3252619)) (node (lf 89464347826477860678582280) (lf 58829979607051) (lf 130307430383788) (lf 10469531676))) (node (node (node (lf 94568470151309) (lf 14362001475) (lf 94568470151309) (lf 94568470151309)) (lf 92487031301390908245950482) (lf 981902380739747986) (lf 3326245)) (node (lf 14429642899) (lf 101717107974297) (lf 52232909905995) (lf 3490135)) (node (lf 10805813401) (lf 630857) (lf 1612345848116297798) (lf 3383707)) (node (lf 58827831894059) (lf 14027432139) (lf 134706483585203) (lf 12482723875))) (node (node (node (lf 82209907429036952849072136) (lf 13825343566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3825639475) (lf 16443449557) (lf 3391797)) (node (lf 50029725442059) (lf 103916399583387) (lf 68725718605901) (lf 3359079)) (node (lf 1482915) (lf 56630687883271) (lf 66528037642281) (lf 119856431841296)) (node (lf 7315234859) (lf 12322848423588720623630) (lf 68727329169461) (lf 917539))) (node (node (node (lf 12013707411) (lf 128657491050586) (lf 12013707411) (lf 12013707411)) (lf 16443220149) (lf 12617969311018801217558) (lf 3506497)) (node (lf 51129505521691) (lf 8389107765) (lf 1576312102422495310) (lf 3342701)) (node (lf 88858040197222780681601030) (lf 7047159881) (lf 129758144512202) (lf 113259898847256)) (node (lf 11142112670088899674150) (lf 62127843418129) (lf 68727329235005) (lf 126455514972206)))) (node (node (node (node (lf 109962438246537) (lf 113262180548666) (lf 109962438246537) (lf 109962438246537)) (lf 7583703057) (lf 102158438002440724053245970) (lf 3547567)) (node (node (lf 47830433718291) (lf 15436021862) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136309) (lf 119311441764505) (lf 3490127)) (node (lf 1318945) (lf 3825606689) (lf 1876069) (lf 3449251)) (node (lf 15637749927) (lf 129207314784459) (lf 1657386792527921232) (lf 10469810204))) (node (node (node (lf 25839664226311) (lf 15435874371) (lf 25839664226311) (lf 25839664226311)) (lf 133602945179827) (lf 5973385299) (lf 3424553)) (node (lf 1253401) (lf 101717040758936) (lf 12765570287955624935450) (lf 3440987)) (node (lf 319523) (lf 1876169) (lf 127008828350631) (lf 3506559)) (node (lf 90068884478223274941366282) (lf 14832771277) (lf 134156727763122) (lf 13825064995))) (node (node (node (lf 7674638256168252850316) (lf 119861129461846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852204085) (lf 16443416725) (lf 3424567)) (node (lf 10537361555) (lf 103366643826842) (lf 12839352759550854397980) (lf 3506535)) (node (lf 1482925) (lf 127007486189767) (lf 128108407095464) (lf 128652524994576)) (node (lf 11879686315) (lf 114912858300559) (lf 134706483601589) (lf 983075))) (node (node (node (lf 14161207443) (lf 14630748250) (lf 14161207443) (lf 14161207443)) (lf 31339772796951) (lf 119311441748119) (lf 3195205)) (node (lf 103914654638229) (lf 103916399599773) (lf 14832771233) (lf 3441009)) (node (lf 127005338443943) (lf 13490512009) (lf 129207784521898) (lf 15369175064)) (node (lf 97318524477583) (lf 114912858316945) (lf 1711436585126035516) (lf 11677925422))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164245bc42f0909 0x8543a548b98a4a 0x16dc24348bb843e 0x51429c45b78526) (w 0xe041a348bd827e 0xfac1bc83e6917f 0x230e1a485369183 0x1b5a462c8bb0b49)) (q (w 0x2c424348c78e6e 0x232e39b866e9193 0x1c82466c07b05bd 0x233e36e85ed0c36) (w 0xb7a33cc61f0cf1 0x1c7c38e48d181a6 0x1bfa46ac67311a7 0xc9a46bc71d0e3e))) (q (q (w 0x2dc00648d9843e 0x237628b854091b7 0x191a252c4a5068d 0xc1c3f348df8e6e) (w 0x15342f548e18612 0x239639f860491c7 0x1cd4302461d8c3a 0x1c64474c62111cf)) (q (w 0x23b639b871891d7 0x1c62477c7370e69 0x238c29b88f1918e 0x1cdc33348f38a9a) (w 0x1a14366863491eb 0x17ba47bc33902a2 0x235419348f991d6 0x186c36e48fb8bde)))) (q (q (q (w 0x23fe075800c91fb 0x32480c19b0525 0x23bc38c49038496 0x241647588e291df) (w 0x196a323c8cb0c8d 0x2bc14948ed91da 0x1322484c779120f 0xa6c149490b8742)) (q (w 0x243e0cf855e921b 0x22fa488c42f0991 0x24561f48913876e 0x1cd448bc7370df5) (w 0x153430285a51233 0x247618481fa9237 0xffe1ff8403068d 0x100e055824b0525))) (q (q (w 0x92c2e1853f0531 0x248607684cc923f 0x239e310830511cd 0x164431887170de5) (w 0x724104459182a2 0x248e0b881f68de7 0x1bea492c2490525 0x92416e492791be)) (q (w 0x24ae10a83269253 0x24b6302861f0e81 0x1e9a497c0eb05bd 0xd24239493185da) (w 0x46c03d81189267 0x24be126892e926b 0x181249bc1670531 0x13c10349398616))))) (q (q (q (q (w 0xc1418388029277 0x245648a83ea927b 0x231249fc1a90521 0x6dc0fc48c58a9a) (w 0xc2418287e89283 0x52c126800c9287 0x251e20283e8928b 0x194a4a4c1350235)) (q (w 0x8dc31686538e4a 0x2ec08e423782a2 0x253615282809297 0x109424384570b75) (w 0x25461778320929f 0x25424a9c2730bc5 0xc3410a81f70c8e 0x174c17885fa92ab))) (q (q (w 0x8442ab85a092af 0xde41c084888423 0x256e48b86d692b3 0x235c2d0495d8b3e) (w 0x160c2a6895f8be2 0x234617388d092c3 0x244a4b1c8f50cdd 0x1c5c3404913889a)) (q (w 0x137c19c86c712cb 0x1b1e0c1854289bf 0x20224b3c0b10235 0x25a608b80af0162) (w 0x324b5c04f0231 0x13c403496d8f8a 0x1ed4006496f8fce 0x25c631087288f6b)))) (q (q (q (w 0x1a724b9c3050649 0x1b3c34f49758e06 0x197a327c64f0d3f 0x1cb4338465f8c32) (w 0x25e619289778e56 0x1aea4bdc0e70019 0x1cb4334497d8e6e 0x1ee44bd882292ff)) (q (w 0x1f263e4800c92f7 0x25ee4bd80e901ca 0x21ba4c0c97d0e51 0x324c1c87f09e2) (w 0x1ee400649858fca 0xd1a4c3c0df0f73 0xd8c1f249898802 0x262627189889317))) (q (q (w 0x19924c6c73b0c09 0x127c252492d925a 0x1fc4027884c893f 0x13cc27a885e894b) (w 0x264630d864c931f 0xd1a4c9c67503f6 0x13c4405499587fa 0x1f3400649979012)) (q (w 0x324ccc3470f9b 0x1f1442f899b81da 0x196a4cec4f309ea 0x23542f7465b8e6e) (w 0x268632d866e933f 0x1c7c35949a3850a 0x269639b86ae8d67 0x1c0c39e49a78e32)))))) (q (q (q (q (q (w 0x1936302864d1353 0x187c32849ab83f6 0x1a6a4d6c1fb0ca3 0xa9443649af8d66) (w 0x60c14c49b19012 0x26d6396872a9367 0x19524dbc04f0409 0x8e631982390c1e)) (q (w 0x183e43187c502c9 0x592319c67d0671 0x18da3e2c8970fca 0x3230ac1510c2a) (w 0x2a408b46378102 0x16f24dcc0eb0fcb 0x26f629489bb8a5e 0x121a4dfc0ef0239))) (q (q (w 0x52c14c49c18862 0x3ac3e449c3828e 0xc1c3da49c581de 0x15ea4e4c0eb138f) (w 0x13c08e49cb8392 0x273e28b8578939b 0x45a4e8c9930649 0x1cdc34b49d381da)) (q (w 0x1af639686bc93ab 0x275e25e86b18d62 0x14ea4ecc36307d1 0x8224edc6190db6) (w 0x105443a49dd8306 0x1eb24f0c89d13bf 0x1cd24f1c2ef05da 0x232e30283251196)))) (q (q (q (w 0xbb43d149e585f6 0xbb441749e79052 0xbec40049e98f52 0xbec45449eb8f22) (w 0x153429d49ed8f4a 0x27c64ad85a493df 0x324f9c7b10019 0x1f0400649c39386)) (q (w 0x14a429785ba8f83 0x27de213848693eb 0x1cfa4fcc147030d 0x91c14949fb8d9e) (w 0x1c024ffc0ab13fb 0x7b42bd4a018c36 0xf042cb4a0383c2 0x1cdc3734a058a5a))) (q (q (w 0x17c2503c7190dcf 0xaf2504c59f11ae 0xc9a15ec2bf02b6 0x264c19342bf8426) (w 0x16824c9c6030426 0x1c7c3854a0b924e 0x28361db83a68e17 0x19bc507c7370e0d)) (q (w 0x284e09581169423 0x133426883b90749 0xc8a50bc04f142b 0x286e2fe8a1992ee) (w 0x1ca24c9c1711325 0x287e2b48a1d8dce 0xd1a510ca0f0df5 0x89c16e4a238846))))) (q (q (q (q (w 0x25c64b88706944b 0x17c2513c0df022d 0x18643974a298e32 0x282230cc71d0bfa) (w 0xb7a504c5830a9a 0x1c6a515c26704de 0x17b42fc8a2d936a 0x258e4b182ce945f)) (q (w 0x1c943034a318646 0x544004862d1467 0x28de0d881b9146b 0xb7a2e4c5c90bdd) (w 0x1cb43844a3985ce 0x17bc23582829477 0x188430b87190cba 0x11ae30187070e12))) (q (q (w 0x118c14188ed0bdd 0x180c23585b308de 0x11be0db81fc88d7 0x185e384872d0db1) (w 0xc92383c2a5114d 0xa3a384c1f90c8e 0x22147c167044e 0xda2303c6090c0e)) (q (w 0x2d4006460986f2 0x28f64da86fc91db 0xf9a51fc5c70b65 0x73a304c3eb0c12) (w 0x1cb43244a4183be 0xa943c44a438cd2 0x6dc3ff4a458546 0xa943f34a479062)))) (q (q (q (w 0x292e07784cc9493 0x17f230fc61f0cd5 0x26c08e4a4d8b8e 0x29460b8853c949f) (w 0x146e0a685290a35 0x1982529c8f50e51 0x6b41684a558c36 0x199e31082090cce)) (q (w 0x11ae11985c708d5 0x28a252bc2a5064d 0x15342f84a598a9a 0x245e48b869694b7) (w 0x28c230dc61b0ce9 0x1c02518c60305da 0x168c193861b8c36 0x297e1198a3094bb))) (q (q (w 0x16d2530c2a510f9 0x282c0fc4a638466 0x299603f81169417 0x299e19189a10505) (w 0x1bb2534c0f10999 0x79c10246ed8e06 0x6641024a6b83c2 0x295652a86dc94db)) (q (w 0x1ba2537c233059d 0x187c16646e98e5a 0x249e49381f894e3 0x19f4353c7250d4d) (w 0x29d619c841d14e7 0xe6433e87250d1d 0x171c42e468f8672 0x2626270898894ef))))))) (q (q (q (q (q (q (w 0x236253cc04f13e5 0x84c3b048d98c06 0x12542f84a7b8ff6 0x7c410a8a7a94fb) (w 0x29ee45d8a7a94ff 0xfa2540c5830bfd 0x116404c4a838a12 0xd1a138c08704e2)) (q (w 0x122c243835d093a 0x121c1bd8366950b 0xd742444a878916 0x160c2d14a898942) (w 0x2a3638f86da9517 0xfaa480c90113f1 0x138c2674a8f86c6 0x2a4e27183469523))) (q (q (w 0xd1a54ac4e30991 0x13c1f34a9788aa 0x2a6e284811a9533 0x47254ec3b90999) (w 0x244c2444a9f81da 0x127425083469227 0x2a8e04180f29543 0xb02552c507022d)) (q (w 0x2a842444aa782b2 0x2aae22783469553 0x2a4a556c04b1175 0x26b43914aaf89c2) (w 0x2ac624a85ee935b 0xf8408d4ab38b8e 0x2ade2808118956b 0xa1255cc3dd0909)))) (q (q (q (w 0x14ea52ac53b14aa 0x17fa4adc5a512b6 0x6142a14a1f943e 0x265620089949577) (w 0x296a55ec04f07d5 0x26b63018171135a 0x2afe3e484f112d9 0xa62560c19b13f1)) (q (w 0x45c0408ac39202 0x1db40064ac5816a 0x214427988728edb 0x188439485fe958f) (w 0x24519867c8c43 0x8c451a4a338672 0x27c429c4ac98452 0x178a4f8c54d02e2))) (q (q (w 0x13cc43e4acb84ee 0x54c0064acd90b6 0x1f2427987c082a7 0x201a568c083159f) (w 0x1dea569c80b09e6 0x16f256ac77709e6 0x92414c4ad78a1a 0x2134278884a95b3)) (q (w 0x13d44284adb931e 0x13d44b64add90c6 0x9241724adf8f82 0x174c2e888f695c3) (w 0x215427a886695c7 0x1d5427a875295cb 0x1fb427a87ee95cf 0x21a427a885695d3))))) (q (q (q (q (w 0x2084278882295d7 0x2194278887495db 0x1fbc27887f095df 0x1de4278877a95e3) (w 0x1f9c151876e95e7 0xa8c0b8878095eb 0x180c141828715ea 0x160c26c85fe95eb)) (q (w 0x21a4278887895ef 0x2bee09a811895f3 0x121a28cc5290a31 0x116c2dd4afd885e) (w 0x2c0621484cd15ff 0x26e24b1c96312e5 0xe841f24b038266 0xd443f68995160b))) (q (q (w 0xd243fa85170fee 0xa0c4d08326960f 0x8e611c81509613 0x170a54eca9d09a1) (w 0x14fc28d4b0b8492 0x8f611e8292961b 0x1ce2587c5c711f1 0x181425d8b118d7a)) (q (w 0x6c15a80c69627 0xe341c98a32818f 0x2c5e28b85ba962b 0xc8a58cc3a50991) (w 0x267c1914b1b85f6 0x2c7607782de933f 0x16d258fc8e10c09 0x1aea590c56f0596)))) (q (q (q (w 0xb92310c4bb0c42 0x160c2b44b238aea 0x2c9e1bf8020964b 0xfec19c89650d45) (w 0x28ca351c373087e 0xd1a20bc417081e 0x18124b2c4a9094e 0x1bec39f85a10626)) (q (w 0x1aec36187370d9e 0xb7235dc4bb0c42 0x18a39fc26d04ee 0xd8c2454b298042) (w 0x29b653682089657 0x1b0a596c7390c09 0x69c00f461d8c3a 0x1dbc15985f0834f))) (q (q (w 0x2cc6098811a965f 0x8742d04b338096 0x18d40a88551166b 0xbe419c86850d9a) (w 0x17e42ff844704c2 0x16f259bc6fb0e52 0x23844a18b398492 0x97c2e783230ffa)) (q (w 0xbdc2fd82f70b8a 0x4b407081188b9f 0x155c59a4b3b8096 0x24b64968282966b) (w 0x1c0c59ec73d0c09 0x2d061ed8b3f8d3a 0x1fa25a1c3070505 0x27ec35b49399272)))))) (q (q (q (q (q (w 0x1cb459649fb8c0a 0x17e45a3c72b168b 0x1cac39687389693 0x1a1e34383388e57) (w 0x15fa39cc0cf0edd 0x2ec2434b4b8a1a 0x18144d486dc969b 0x26a63fd854d0a6e)) (q (w 0x2d3e3fa80bb1509 0x2d3a5a8c0b30edd 0x7945a54b4f8682 0x1fd43fd859711e6) (w 0x2d4e52485ec9697 0x14dc36b87370e32 0x15340f2857f0a1a 0x12141a487fb0b2e))) (q (q (w 0xd043fa85c508ae 0x23c42f84b558fee 0x1fdc3fd854d0a6e 0x2d664bb85fe96af) (w 0x324aec95d0a6d 0x2d765428b5b80fa 0x2d3c3ff8b550b7e 0x2d3e1a087f50f62)) (q (w 0xb9c16e82ef0fd1 0x17ec188860496ab 0xc462e285ed1002 0x240c3f389451271) (w 0x16043d883110b7e 0x1c0c390873d0e62 0x1fec2a6859f0e02 0xda41f283ed0ffe)))) (q (q (q (w 0x1fdc2c08b4f15e2 0x1fd455084849273 0x47c08b4b4f8682 0x2d8636786b696bf) (w 0x2d8e302872b0bfd 0x2d2e1a085c51695 0x168418ac3150c09 0x1cdc38186fb0e7a)) (q (w 0x153429b86d70dba 0x14343fb87fb16ae 0x13cc2c08b4b0b76 0x2d3c3f787ff06a2) (w 0x1fc449c87ed06ce 0x1cf41884b4b8fee 0x1cdc38187190e52 0x143429b86d70dba))) (q (q (w 0x165c2a681e50afe 0xd042c087f50ff6 0x2002188c7ed09e6 0x4ec28584d3166e) (w 0xfb41fa83ef0e96 0x1b5c39b86fb0b3e 0x1ebc3f5854d0a6e 0x1fec5b2c48d0fe6)) (q (w 0x1dbc18885bb0a1a 0x16045a58491092a 0x2d3c3f787ff06a2 0x1fc449c87ed06ce) (w 0x187c3a043118fee 0x266a169c60505a6 0xc4426889398f62 0x266e5ad84868623))))) (q (q (q (q (w 0x136439b87290bf1 0x42430287910e6a 0x7b40f787e70616 0x165c12580810fd2) (w 0x1fd43d8800d128a 0x142a5a5c8010b02 0x2bc45a54b4f8266 0x17142e183410fe2)) (q (w 0x15c42dd845b08be 0x117c31b84cc88bf 0x170c22b845b1336 0xc442b887b10b76) (w 0x238c46b859e8623 0x15c633c8b1a88bf 0x199231bc11f0231 0xaa44964b4b8cf6))) (q (q (w 0xfb42cf4b5b8146 0x231448c8b1e96cf 0xc4c2fd4b698ffe 0x1bfc39786050b42) (w 0x238c38e871f0e76 0x17143fb87fb0a9a 0x17b25b5c8010ffe 0x23be5248b1f11de)) (q (w 0x1cae302872b0bf5 0x45a5b6c2f5059d 0x4cc3b74b6f8266 0x150c481818496e3) (w 0x165c28b81590abe 0x170c3d887f50682 0x1212188c3110a2e 0x1234242490386ce)))) (q (q (q (w 0x2dd61b483e496e7 0x16825bbc9450395 0x1b5c39b86fb155a 0x14343ff854d0a6e) (w 0x1fec3d88b770afe 0xa445a94aad8fee 0x61c36b87370e32 0x178c2a6815b0a6e)) (q (w 0x171428687ff12a6 0xd2455685bf0b86 0x1fd43d883e507ce 0x1e42556c7f70ff6) (w 0x178a5a9c4d9025e 0x2de63fa8b7784da 0x12341a884870fdd 0x1c6436d85f10a6e))) (q (q (w 0x1cec04d87370e3e 0x238458f892d0e6a 0x2dee2a687e71492 0x34c3c8812d020d) (w 0x17fc16788bb09b2 0x1bec394866b0b42 0x1cd43a087370cf6 0xc0418282ef0c0a)) (q (w 0x2dec11f82490fd2 0x16ec28687ff0a9a 0x1fec1e3822716f2 0x1fb427988010fee) (w 0xf141e08593155a 0xc443fa83470776 0x1714477423f8b02 0x27e414843c78a9a)))))))) (q (q (q (q (q (q (q (w 0x254c2f1815b078e 0x13cc11f85bf0ffe 0xeec2c08aad0fda 0x1fdc3fd85930782) (w 0x8fe3fa8311068e 0xf1e148815b13f1 0xeec11f84c90fe1 0x1fd41888347078a)) (q (w 0x16ec5bb85c2847f 0x8fc556c51711df 0x250a11fc7f50622 0x38c3c843118492) (w 0x2de64fd847296ef 0x1c7438f873b163d 0x1c763f382a90be2 0x1dba48cc9190c09))) (q (q (w 0x22ec1598b7b8276 0x1c642d085f116fb 0xd9c2444b7f8df6 0x2e0e21989f29703) (w 0xce436887250cf9 0xfc42e88515170b 0x1b7c2cf88e30a6e 0x1cdc36786fb0e32)) (q (w 0x153423986af0d6e 0x14544ae46b786a2 0x1d2c36683f50da6 0xce43b7813b0d0a) (w 0x124424784950a16 0x2ba41a886b7091a 0x2e0c3f78b750fda 0xeec1e283c11002)))) (q (q (q (w 0x1fcc3d787eb0752 0x10342c085610b4e 0x1ffc3fd854d047e 0x2d4c35d46b78fee) (w 0x1fec2a68b750716 0x1fdc3ff842515e2 0x20042858581081a 0x113422784290fe2)) (q (w 0x1fd435b823f068e 0x11cc4d28b7e8d77 0x13641c5862096a7 0x14343c889eb0afe) (w 0x12543b78b65026e 0x1fb41a88b530922 0x20042cb81e50d76 0x1fbc3fd854d0a16))) (q (q (w 0x10a43f8842515e2 0x1fd41a3844d089e 0x10343fb87ff0d6e 0x250a35dc581047e) (w 0x7940f68b691252 0x1fec3fa85970c0a 0x1c04381873d080a 0x1fec2a683ed0b3e)) (q (w 0x12445c24b538b02 0x2574239838d0a2a 0x2d4c3f6835107aa 0x1c0c39b86b50d2e) (w 0xfb42cf87010df6 0x1fc457887ef0d76 0xd1c21e8429084a 0x1fac3fd854d0d6e))))) (q (q (q (q (w 0x169c3fa87f30f5e 0x8fc20685810ac2 0x14da35bc7f70ffe 0x4ec3a546bb8a9a) (w 0x257603f82928e03 0x15fa5a9c38b0afd 0xd1c1dd85930396 0x2d960c085428b27)) (q (w 0x1502340c6810671 0x2e1e2a58b6986ca 0x243e2a0890f0a91 0xb44334cb450cd1) (w 0x2e265c1823e968b 0x16f42f1827705bd 0x10dc2c98083010a 0x2e24256823f0f62))) (q (q (w 0x164e35b87f50a2e 0x1ec42c9842d0019 0x10d40064593847e 0x8fc3d885930fe2) (w 0x164e1ce8b74847f 0x17f235bc347132a 0xe7c54a4b8993d6 0x250a5c5c7f1152b)) (q (w 0x1a1419c4b8d81de 0x2d5c159876e971f 0x236c243848d0946 0xf9428683490f62) (w 0x236e1ce83fd0aee 0x14343ff82b316ad 0x1c725abc7f511de 0x2d5c1a4848b0176)))) (q (q (q (w 0x1fec3ff854d09e6 0x128c3b78b8b0fee 0x236c3f68903091a 0x1ffc3fa8347047e) (w 0xa440ad81868e3b 0x9242df89530bc6 0x1cf430288e11286 0xd4429b86dd0e06)) (q (w 0x1ec427886b70fda 0x1fdc3fd87ff0a9a 0x1fbc3fa88ef0a1a 0x1fd41a38b8b0e3a) (w 0xacc0918322830f 0x14f40c8855c8dbb 0x29cc19c455d8a6e 0x1b0e36786c28e3b))) (q (q (w 0x1fea188c31111c1 0x26a43fb48db920a 0x236e46d87f69353 0xb3a539c50d1351) (w 0x127448146698cd2 0x26a25c5cae916af 0x11b42f84b918622 0x2e4e3f38a490506)) (q (w 0x1e4409788ed022d 0xbbc16780d301b2 0x19ac5c982490fd2 0x1cdc33d87190cca) (w 0xc4430287350e82 0x1ec45c887fb0a9a 0x1ffc332c2270fee 0x16ec28685bf0fde)))))) (q (q (q (q (q (w 0xe8c2bb466b9002 0x162c26b85f891db 0x1ca433e83391727 0x1cd436887370e4a) (w 0x236c30285150922 0x1ebc3f583110cca 0x1fec2b085a70fe6 0x2bc47f81168ccb)) (q (w 0x19f64a188e10266 0xa6c52481670521 0x1c6436d85ed0a72 0x1cd439d87370e3e) (w 0xa440c582c08db7 0x14e431e816702ee 0x1cdc34286d70d9a 0x1c641a783570672))) (q (q (w 0x2dac2f588f30b16 0xc1c33e876f092a 0x143436d8605163e 0x1fec2a686650b86) (w 0x1fcc3d887af0fd6 0x17143fb87ff087a 0x19ac0c388010bbe 0x14345c8434f8fde)) (q (w 0x23822efc5bb0b7e 0x14344d4863d8176 0x12141a4899b0b86 0x61c3d8849d090e) (w 0xacc5a846658ffe 0x19941a7466b9492 0x1fb41a885de869f 0x177e3fb84e11216)))) (q (q (q (w 0xd3c3f887ff030e 0x1c0428546658fde 0x17b2342c3ed07ea 0x1c6439e85a5062a) (w 0x1a7439b87030df6 0x1fec2a683d50d2e 0x4d43a543158fee 0xc541f683f50a16)) (q (w 0x1fb43fb83510ff6 0x116c264890b0716 0x1ffc0c386650b8a 0xc563f7834f0fe2) (w 0x1fbc18a84570bbd 0xd3c3f887ff030e 0x13844858902862b 0xd3c3f88315093a))) (q (q (w 0x13844854315830e 0x1ec45ae434f95e2 0x2e2c1a783410fea 0x143446785368bbf) (w 0x170c2a683490b8a 0x1fec242866b0b7e 0xd3c24e8a850bbe 0xd043fa83151716)) (q (w 0x61e3fb87ff030e 0x12f218ac0d30979 0x1ffa2efc6051622 0xd444d446659352) (w 0x1a761a883d48d2f 0x92c0ac855f1575 0x170c4a2800d0396 0xb540f081ca8db7))))) (q (q (q (q (w 0x1fd43d886da85ab 0x8fc0c389cf0a2e 0x1b6e1b18484830f 0x1f9a380c0d3022d) (w 0xacc4cf47038526 0x1cee1a483d88e6b 0x24da39ec2a3064d 0x1b5c23a85390136)) (q (w 0x17c438c87370d5e 0x19f43b784950566 0x1ffc3fd854d11c2 0x10b44f9467d8f62) (w 0x1abe0c387f5068e 0x94a28cc14d0a31 0x51c0c242538296 0x178629785e0830b))) (q (q (w 0x94228ec14d0a39 0x5240e542518296 0x73e0a481ce8397 0x6220e6c1490399) (w 0x52c1274189828e 0x1b5e2978952849f 0x157a2f1c52f0bc5 0x14b42cb455f8a56)) (q (w 0x165629685948b2f 0x2b2a39bc1491481 0x52c16a47b188b6 0x6fe0a081be85ab) (w 0x176a2acc5230ab1 0xcac1ad45db8a4e 0xe66196839886b7 0x156a0e0c1410381)))) (q (q (q (w 0x149c2ee455b8a46 0x176629385d88bbb 0x5da11ac1430469 0x14942c74177827e) (w 0x108619784208b1f 0x107a20ec32f0839 0x5040de441f865e 0x5ee09f817a837b)) (q (w 0xd620bcc13f02f1 0x51428943598656 0x14460a285108a27 0x254228ac1450a29) (w 0xc1c4a648cf860a 0x8de0a1823691ff 0x28da351c32f0d45 0xcb458a49378282))) (q (q (w 0x105e1978416929b 0x22308c6110011 0x182c00446138c26 0x2630680088c17) (w 0x542306c62d02a1 0x18c40a8462d8c5e 0x54631a81508c5f 0x9920cbc63f032d)) (q (w 0x196413246318cae 0x18d633f833884cb 0x13da19cc6830671 0x1b2427b463f8d96) (w 0x18163a0860489ef 0x65a318c72d0c61 0x1b3c31341978e3e 0x188e33d86228c4f))))))) (q (q (q (q (q (q (w 0x992314c67b0c51 0x1c9436842658cf6 0x196639286888caf 0x190231cc7250c71) (w 0x1c9427b46418e4a 0x19ee39386a889ef 0x18b2305c7270c15 0x1c9c31a462d8e4e)) (q (w 0x18be38b862e8c6b 0x1a4a33fc7170d01 0x1be400446818df2 0xce637c83388013) (w 0x1a32315c6cd0c55 0x1b3435246838d9a 0x184636686108d13 0x1912346c6cd171d))) (q (q (w 0x19b430946458cda 0x51e0a3800c8c27 0x320abc1570019 0x4f4006414d829a) (w 0x5260a4800c827b 0x320a5c14b0019 0x1ef4006415582aa 0x1a4e3e8800c8cdb)) (q (w 0x32352c7dd0019 0x1e3c00646a98fb2 0x1b2e3f0800c8d93 0x32366c7d50019) (w 0x2c0b2400d8e92 0x59619885128017 0x1452288c3310a21 0x14840b245138662)))) (q (q (q (w 0x1446290851082cb 0x1472289c5210a25 0x14bc3d845158a52 0xa4c36b85bc8a3b) (w 0x10dc33e807f0a1a 0xc44301840d0fde 0x18f4561467d91c2 0x1fdc18888e10cfa)) (q (w 0xe7c5c684ce8cfb 0x1b3e1a0867d09c6 0x1b46248848f0d19 0x1acc36986f988e6) (w 0x1ffc4d4898d0a26 0x15842d387eb0fe6 0x1abc36783a9081a 0x1adc3f68351030e))) (q (q (w 0x1fdc3fa8af10fde 0xf9a38bc6af0682 0x1fb41fe839d14f2 0x101c462471f89e6) (w 0x9ac04a472587da 0x34c3c881370212 0x130416a850b09b2 0xe2c1de83b90976)) (q (w 0x10342dc85770af2 0x2532084c71f0682 0x12ec25e879101aa 0x1ebc3f984d309da) (w 0x17d42fb8b3685ab 0xb54285811f0646 0x19ac2f885ed088e 0xd241a683550912))))) (q (q (q (q (w 0x4242de850d1352 0x10343d787eb0fe6 0x1af4474854d0752 0x234c3028679165a) (w 0x2cf45008725131a 0x1fec219871f0d9e 0x128c59742d58fee 0xd241f2434d891a)) (q (w 0x14341ce89a90e4f 0x42416a85bd0fda 0x15344c688d3069a 0x1fec59e8a010e4a) (w 0x1b3c3fb8b2d0d7a 0x2922084c4330e3e 0x1b5c2f6866b0b6e 0x234c1a681090b8a))) (q (q (w 0x1fec3ff854d131a 0x1b3c1a087f71002 0x61c219871f047e 0x4263f887170d5e) (w 0xe7c2bb850d0cc9 0x1adc2bb8b0715d2 0x424217839f0fde 0x61c11f87f50d9e)) (q (w 0x522084c6af0682 0x52a16ac347085a 0x20c0a3434d810a 0x157c0e582df0a86) (w 0x178c0ad815f04ee 0xb541a0834d0b7a 0x145c4e781870fea 0x1a72084c109047e)))) (q (q (q (w 0x160c40042d58722 0x4243fc854d0b3e 0x1a622dbc7fb0ffe 0x3645b646658d7a) (w 0x17ec18c85ec8d3b 0x28044da87190b42 0x1abe59e8b2d11d2 0x1f9c3918b4b15e9)) (q (w 0x19ac05d80b10bda 0x1abc578894f0136 0x1714188854d0b06 0x20043fd87ff044e) (w 0x1fdc28c85c30b76 0x4243fc87f5068e 0x2cf450085b68d6f 0x22ea2dbc3ed0fee))) (q (q (w 0x2dfc2d0849516f6 0x2cf4474850b1402 0xc442c1854d0b6e 0x16f440087fb0ffe) (w 0x113422887ef15e2 0x146435b844f084a 0xd1c08487f90fee 0x294c2fd45b78fea)) (q (w 0x38c3f489e3059e 0x1fec2c1831101de 0x34c11385c51002 0x10a458085c30b76) (w 0x14643fa83470b6e 0xc8a2dbc1090ff2 0xacc58d46b785da 0x10dc04285bc8d9f)))))) (q (q (q (q (q (w 0x1c7e1b988f68e2f 0x238a396c2b3064d 0x57c0e64741945a 0x1d2628e85e305ba) (w 0xc0a3c7c07f1585 0x7840e647b183c2 0x20c3dec2e505be 0x1f56474866e8fa3)) (q (w 0x1af42fe88d10979 0x1f664748b2d0e52 0x15b23eec9190b45 0x29e41f447e18592) (w 0x19ac0b38296929f 0x17c429d829b1492 0x10dc343837306da 0x86410e80850c2a))) (q (q (w 0x17442cf85a10b7a 0x1c6447e85c50ba6 0x23a459e86af0df6 0x15343d787eb0fe6) (w 0x25445c18af092a3 0x1ffc47785830cfa 0x14643fa88010ff6 0xd0408487f90fee)) (q (w 0x11d233ec5b70752 0x23a24a8c5ef134e 0x133c57486fb171a 0x138c1db83fd0e4a) (w 0xc443de894292a7 0x8740a8499b971a 0x174c2d086d10432 0x23a435786fb16fe)))) (q (q (q (w 0x269e3d787eb0fe6 0x11ca51bc39b16e9 0x269c5b0850b091a 0x1fb4574835111ca) (w 0x1fbc4a9899b146e 0x160c206842f0a9a 0x200447787fb0ffe 0xd041d4867d09c6)) (q (w 0x1fdc28c87f50b6e 0x4122dbc1090ff2 0x26bc1ed467d81c2 0x26be2278afe92a7) (w 0x11462de84510b85 0x462520c6b10981 0x87c2d14a5381a6 0x2b2e1d383e49577))) (q (q (w 0x13cc57886db0fd9 0x2c943768b3c95eb 0x1fc257fc7f90ff6 0x2ba427984251632) (w 0x10945784b118fda 0x28745924b158852 0x27ac28683910bfe 0x138427589af0fe2)) (q (w 0x2c7e400858309a6 0xb9c4f580e105bd 0x1cc42df85c50bf6 0x2bfc37683111286) (w 0x1fe44008583164a 0x152c3574b2f8ff6 0x16ec5b483110b8a 0x1ffc597850d08a2))))) (q (q (q (q (w 0x1fec3fc88010b06 0x18f457f880096a3 0x152c146854296bb 0x26c49686af0fce) (w 0x11442dd85c5044e 0x18f43358b5d0a1a 0x1fc41c88b51090e 0x20042c187ff1632)) (q (w 0xd1c3fd87ed163e 0x4243fc85b70fea 0x1e4417f81cc851b 0x34c26c82df05ca) (w 0x250c36184c10976 0x16e45928aff0dde 0x10343fc87fb0a1a 0x1bbc1b2890e8ddf))) (q (q (w 0x10a421287f10722 0x16dc3f688010fea 0x2d425aec1090ff2 0xa343f8849d0722) (w 0x1fb458f8b5d1632 0xd1c2db81090ff2 0x2d1a146c7fb0fea 0x27ac2df85ff0622)) (q (w 0x200426984eb08b6 0x17ec0d68b5496a3 0x1bf437389b50ad6 0x22ec2d14b5d8df6) (w 0x2db61f6840516d7 0xf9c29f81110531 0x2d745b6850b07ca 0x14342e28b2f0716)))) (q (q (q (w 0xc4447085c30b7e 0x1fec3fc88010b06 0x247c5248b1a96bb 0x4bc0888a790f22) (w 0x1ffc1c583e507ce 0x23a437d8b6d0cde 0x47c3fd88010b06 0x2dfe17c8614923f)) (q (w 0x171435785fb0aae 0x5942dd85cf0daa 0x169c3d787f30a1a 0x173e47487290cde) (w 0x47c2e7891f165d 0x23a437d8b6d0a16 0x2d443ff853116ba 0x1fe440087fb0b06))) (q (q (w 0xf9c1258a788b9f 0x2cbc5ad838b0fce 0x16fc28682270622 0x115c3f7876f0b76) (w 0x173c24e8503094e 0x53422845cf8ffe 0x247e2e7842d0622 0x2d542fd85e70645)) (q (w 0x15ac1c781ad134e 0x160c28685b90dde 0x23a4394866f0ff6 0x47c3fc8b3d0dda) (w 0x22ec4f58324871f 0x1dbc09d81370ddf 0x243c1a48473092a 0x2db4285811f071e))))))))) (q (q (q (q (q (q (q (q (w 0x263433786fb0d66 0x1fc43f7891f11d2 0x10a42278425089a 0x16dc14685cf081a) (w 0x160c3ff87f5068e 0x1fec08487f91002 0x1fb458f8b10851b 0x1b6c578438f8ff2)) (q (w 0x27ca2e7c45509c2 0x1b6a48fcaf11242 0xe3c2e7891f093a 0x4243fd828d162a) (w 0xa363fa83470b6e 0x14341ea8349121d 0x1fd44728aff0d3e 0xd4c1a58a32871f))) (q (q (w 0x269e05a814c8b9f 0x2c462ab855511ed 0x168a58ac9190b3d 0x10343104b1f9402) (w 0x13b43a489eb0b7e 0xa341a0810909a6 0xd24286890e965f 0x275437383d50ad2)) (q (w 0x101c45d85a30df6 0x186c1944b5187da 0x27ac15983f50b46 0x4bc3b7874b1176) (w 0x142c08f8133026a 0x1fd41c88b2f16a2 0x160c4a187ff0622 0x1fe42db828d0ff6)))) (q (q (q (w 0x1f4453c4b2f8212 0xee43a483e70b7e 0x1d261fe83410212 0x1f4421b8a7913b1) (w 0x1fb41fe874916ba 0x4241888943165e 0x12b414683410b6e 0x276617d85fe8e93)) (q (w 0x23bc373850d0ad1 0x18842ff840d0e52 0x1fd426984ed13d6 0xfd452e4b2f8682) (w 0x1dbc3a588bb0566 0x297608f81370272 0x4d433c88bb0649 0x27ac26c85ff0e66))) (q (q (w 0x142c08f8a5d0f22 0x1ffc2c18b51165e 0x16dc3fa83910ff6 0x1d2408487f9051a) (w 0x13b44f58b6294bb 0x13645b14b2f89a6 0xc9a5a8c79113d6 0x22ec1598b5d8faa)) (q (w 0x2e3e09b81390ede 0x142c08f87ff16a2 0xff43fd8583165e 0xa343a48a5d0fda) (w 0x2e1a3a4c1090ff2 0x1fc21b4a5d8a1a 0x1cc13a8094965f 0x2d4608b8103020e))))) (q (q (q (q (w 0x10dc31e81470531 0x2e1e47089430fa2 0x178c0af81cd0e7d 0x250c1888b870b7e) (w 0x12b414683410212 0x1cfe30986d48623 0x17ea59fcb3f07ad 0xbec5b14b87947a)) (q (w 0x25142df4b9189b2 0x17e417785c50fd2 0x11cc20684b30bfe 0xe443f683e50692) (w 0x10344994b958716 0x2e5e28688ef121e 0x26d45b08b95164a 0x1fbc59688e50dd2))) (q (q (w 0x2e563fd85830fea 0x2a945ccc0b713e5 0x2e6c06f89f29737 0x140c5c88791172a) (w 0x123414683410b6e 0x1fe43fd85830e92 0x17c2188c3110212 0x27ca3a4c32711aa)) (q (w 0x10342df4b918016 0x2e6e01d811a972b 0x23da188c3111001 0x89c56b4b9d8366) (w 0x1fec2c18b6295af 0x187425f4b638ff2 0x92c05a8292973f 0x2e8e113890c9743)))) (q (q (q (w 0x266a5d2c6e90ad1 0x160c3ee499b8212 0x1fec45d88010fbb 0x4243fc83ed080e) (w 0xa3418887f11336 0x15ac0168398974f 0x5941f885691753 0x185436a86950d0e)) (q (w 0x136c2f382190b3e 0x17ec19282b1055a 0x1e444f58b1b0bfe 0x160c3d787eb0fe6) (w 0x2b8c2fd4bab9002 0x168c5aa821d0432 0x15a42b583cd035a 0x1fb428685b90696))) (q (q (w 0x11cc1a483e5121e 0x1fcc3fa84c9081a 0x160c3ff87af0fd6 0x2e5c57f43cd8ff6) (w 0x1fbc3fa83cd0716 0x1bec59689b50dd2 0x20044728b6111d2 0x4dc5d543cd8ff2)) (q (w 0x1254285876f023e 0x19bc37d83cd091a 0x2cb447486e9136a 0x16dc29885a70fde) (w 0x266c27183a90682 0x1ffc14683110fe2 0x4243fc87fb174e 0xbbc07487e8879b)))))) (q (q (q (q (q (w 0x2b8e58d83230f22 0xacc571812316ed 0x2dde2868afe95c7 0x10bc26488ef0716) (w 0x4243fa8801079a 0x1fc44cd84e30682 0x1322084c28d0622 0x10cc2454311876e)) (q (w 0xfa453c80b7079b 0x13cc3f683fd06c6 0x2ba24cdc7f115e2 0xedc1fe84c9085e) (w 0x10d453c4b9789c6 0x2ba41cd83e70992 0x10bc49c8a9c974f 0x266c2718b97174e))) (q (q (w 0x4262db828d0212 0xa36020835507b1 0x12f425f841b1299 0x199425d435589e6) (w 0x16de1a483d48837 0x1dbc332c0af019d 0x23842f6829b0566 0x1ca439788e911a6)) (q (w 0x134c28089eb0bfa 0x13ac22e84551002 0xd1c40087fd0b8e 0x1fec2a681090fea) (w 0x2e64542499b8fee 0x113c4cd8b8b15e2 0x266e3fa834709c2 0x1ffa5c5c9810979)))) (q (q (q (w 0x18f4474499b9336 0x2e9e5a385fc972f 0xd245d5c09b08f5 0x34c286890f022e) (w 0x1fd420a84bd0b5e 0x1fbc5cb8486975b 0x26944be8a0f175a 0x14044f585fd0e52)) (q (w 0x1ff43ff85c709a6 0x113c22a88010212 0xd1c27087f109d6 0x1fc25cbc99b0fea) (w 0x16044764af595ea 0x1ca42d785f90a1a 0x12f435f897d0e16 0x25460518950975f))) (q (q (w 0x11544cd8af5172d 0x1fd41a384e1089e 0xe445d286989337 0x1fe4287858305aa) (w 0xb563f887ed11da 0x18862c183910c41 0xc8a36fc6c30dbd 0x2e2c2fe4af58faa)) (q (w 0x2eb25c5c2f501b2 0x1ca44d2897d141e 0x2e9633c8328972f 0x16b425e4bad8e66) (w 0xf522d6c5fd0d3a 0x16ca34ec59f122e 0x2cb43ec8a3b044e 0x7945a9869c8fb3))))) (q (q (q (q (w 0xd4447685810b2e 0x1fec3fb851b0a9a 0xd2437c469d8fda 0x1434288890f0da6) (w 0x239451d8b610b5e 0x17f237cc531165a 0x171c26c82fb172e 0x2d44f94b538ffe)) (q (w 0x23840708117172f 0x1ca45c94bb19286 0x1e445d888e90df2 0x1fcc3fa869d16a6) (w 0x15843fd84ad0fd6 0x1ff440085c7082a 0x1a761f687ff0212 0x1fdc3988a011189))) (q (q (w 0x136417d8b530bfa 0x2e4e3ff85c70ff6 0x45c08c80b514f1 0x2ece4a188e101c2) (w 0xb9c3b780930209 0x2ed619383250566 0xe2c28685810aed 0x26d425d85af0bf2)) (q (w 0x19bc338897d141e 0xbbc07087e8976f 0x4625dac325176a 0x2ee60708b0314f2) (w 0x233c14d86651491 0x1dbc0498bb90fd2 0x1d2c4008bb5024e 0x1f545d9850b080a)))) (q (q (q (w 0x22ec5c987911766 0x142c1f6869d080a 0x1fec4cd87f5068e 0x1ffc08487fd1002) (w 0xca41598b708127 0x136409a8bb71176 0x47c097879113d6 0x105440085c70126)) (q (w 0x1fec08487fd0ffe 0xbec4bc85fc8127 0x2eba332c5c709b2 0x121c08b840d01a6) (w 0x17f439488e90c7a 0x1a7625684d905f6 0x103425985b70909 0x7945aa85fa8b6f))) (q (q (w 0x143447685810b2e 0x12b42d985af044e 0x2c442f64b559002 0x19ac17b82f90b16) (w 0x16dc24385fd0bf2 0x28ec34f8b55081a 0x2cb447287190e52 0x1a743c88bb111d2)) (q (w 0x1ebc3f587f30fda 0x1fec3fa8347087a 0x4243fe88010b8e 0x16de4cd850b07da) (w 0x1a7631e8ab50911 0x165a55ac1250cc9 0x2ebe2bf8b7183ca 0xf7428d8bb58aee))))))) (q (q (q (q (q (q (w 0x1ce25dcc4850db6 0x1ce614d866b0566 0x233c173867d0fd1 0x114c39c87d50642) (w 0x1a7455a87911772 0x16dc202874b1176 0x266c3fa83470a16 0x200404987ef0ff6)) (q (w 0x16de3ff81090ffa 0x103426c8bb70651 0x1e444f588bb0566 0x4bc09a876f090e) (w 0x20042e381330c7a 0x1b3c3b7467d823e 0x22ec399813b0cf2 0x136417d86650bfa))) (q (q (w 0x1e4234ec11f0b8e 0x47c33e869d171e 0x24c3f788010b6e 0x1fec08487fd0ffe) (w 0x1fdc5a987908127 0x4243fe82d51762 0xfb440087fb095a 0x2ecc5c9879085ab)) (q (w 0x4243fe82d5080a 0x1fda16ac3ed1002 0x15345b685b796d2 0x23a435786fb0a96) (w 0x171c3fd87ef05aa 0x1ffc08487fd1002 0x19f621389f285ab 0x1fd41a3863d090e)))) (q (q (q (w 0xe3e1c8838e8c7b 0x15345b687f70fda 0x18f447486af0df6 0x266c28583ed05aa) (w 0x1ff42e385950a2a 0x20042c187ff0212 0xb5604987f90ff6 0xca426c89770c01)) (q (w 0xacc3c889eb1176 0x4cc3b7812f026a 0x160c16a811f1002 0x24c3fc88010b8e) (w 0x1fec08487fd0ffe 0xb561598b0e8127 0xa4c14c890f1581 0xd24113850d0fce))) (q (q (w 0x16cc2d7809b0146 0x2694507847508e6 0xacc2e385ef0e32 0x1dbc24687ff1002) (w 0x12743f78415094e 0x1ff43fa83470126 0xaa44a840938212 0x180630c85ee8b2b)) (q (w 0x18662d78a5d0bd5 0x163e2c7868d0de9 0x27ca31ec73f0a21 0x2e34266869d8856) (w 0x1b3e4cd87f5068e 0x143c4718a071649 0x1b3c3f846f58b8e 0x1f5457146cf8126))))) (q (q (q (q (w 0x121c03d89f28e73 0x51a4a8c423099a 0x2924149829100f6 0x11941138b0f0536) (w 0x243c28685af0b62 0xf541a483510fee 0x1fd426484cd0716 0x1a7c4c6870b0b8e)) (q (w 0x1fb434e87ff11ca 0xfb440087f5068e 0x243c28787f692ef 0xf743fc851515fe) (w 0x1fd4264890b0716 0xd1c4bb869d0ffa 0x1ff436788010fea 0x1fc44cd850b0212))) (q (q (w 0x2df44f249778126 0x19bc09787911636 0x47c3fd87ff11d2 0x1fe42c1872a940f) (w 0x1fbc50389768e57 0x1fd41a3880112a2 0x1b3c04987f11336 0x133439c880092ef)) (q (w 0x25dc22684a70ede 0xd1c04987f10d9e 0x24e3ff899b0fea 0x1b3e5788b99090d) (w 0x1b3a4b3c13312cd 0x1dba33ecaf10cfa 0x28045718b6d169e 0x17ec39987310cf2)))) (q (q (q (w 0x38c3fc89eb0b06 0x200430184cd069e 0x1fec2e3869d15d2 0x1ff433e89511002) (w 0x1274226891e869f 0xd1c0848093069e 0x24e3ff899b0fea 0x23da1a7c4d91715)) (q (w 0x2d7233ec58d0b16 0x267a34ec2b3024e 0x1cd2367c2b305de 0x10543f7473585f6) (w 0x25461d08bb4923f 0x16b24bbc2ef1195 0x16922d6c4d901b2 0x281e193899b8c36))) (q (q (w 0x180c17d897915ed 0x266e4cd832492f3 0x1dba3c7c0850f1d 0x47c09b88bb0e5a) (w 0x89c16f472d8272 0x2bde4da8b8894bb 0x42c08380750129 0x2d4e16a876e969f)) (q (w 0x234c30c4b6d8946 0x186646d898d0e16 0x2e42589c3911625 0x1c7420f4b7d8fea) (w 0x1c76009835a883f 0x17b25c5c40d0975 0x2e362ab85a50326 0x10ea5c7c5830bf1)))))) (q (q (q (q (q (w 0x2e46244848500fe 0x23b25c9c0b10911 0xbe40a84b998a2e 0xf5c38e83d49763) (w 0x2ece28b85768e3b 0x2ec25dac0b30911 0xeb41ea4bb18d1a 0xd242a04bb7875e)) (q (w 0x168c0ec85fa9773 0x16c412b81510b1a 0x155434686d30a22 0x171c5878b8d0bd6) (w 0x26d44c688d30e16 0x2eee59e8a01165a 0x16cc113827f0e05 0x1072381c29b0136))) (q (q (w 0x2ef62d885af00e2 0xbbc2fd4bbf941e 0x2f0e1a484889783 0x2f161d983ad0ad1) (w 0x1b92381c70308e9 0xd8424246e58c2a 0x2ab419e8186978f 0x171c5c741878fea)) (q (w 0x2f260778116971f 0x8fc0f2833b0b2d 0x8fe28b8bb30afe 0xdf62a4837d0a85) (w 0x23b25e5c2770bc5 0x2f3628b8bb30772 0xb845e7c26904a1 0x19bc1934bd185ca)))) (q (q (q (w 0x133c041843897a7 0x138c1cf8a9517ab 0x2041494bd78682 0x27cc5edc07b17b3) (w 0x171c47c829b1492 0x17ea5eec7ff099a 0x1b4430a858b05e6 0x144411786d30daa)) (q (w 0xd4423285af0b66 0x1dbc34283d5171a 0x1fac3f9848d092a 0x2f74179c5c70f5e) (w 0x234c4da869f1402 0x2cb44728b3d0e16 0x13241c587fb131a 0x2f762b087ff0fde))) (q (q (w 0x13943c882f5174d 0x2f7e3ff85c709a6 0x2d4e24684a916a5 0x2804179870311f1) (w 0x1c2c46989b50d3e 0x2cb44728b3d0d66 0x133c1c587fb131a 0x2f7420684390106)) (q (w 0x2f5c049833d17be 0x20043fe85c70fde 0x142a179c5610ffe 0x1be424687f70e4a) (w 0x4bc59e8a010c32 0x1fd404983a90ff6 0x171c1e587eb0fe6 0x1fc420a85610ffe))))) (q (q (q (q (w 0x26d45aa46198fde 0xcec4c68b2d0e16 0x20042e383cb0c32 0x1ffc3f787f1082a) (w 0x171c1a786198f22 0x1fbc3f884151002 0xb1c2fe46f98ffe 0x1af44da85b3097a)) (q (w 0xb1e4c68b2d0e16 0x1fc420a86f909a6 0x1ff42e387ef05e6 0x2f02179c7ff1002) (w 0x1ff42e387fb0b06 0x1fe459689b50ffe 0xbce3f4880105e6 0x11cc28b854b1771))) (q (q (w 0x123c22088db0bd6 0x17ec2fe858b09be 0x4241b587eb0fe6 0x15043fb46f98ff6) (w 0x2c1c381c3510a96 0xfbc5db859f0692 0x1fac3f985f309be 0x12b4084836b067a)) (q (w 0x87415888ce9773 0x2f762cd85ec9783 0x1a1c30a82ad0642 0x1be42c6858b09b6) (w 0x1fac3f985fb0bfa 0x1fec084836b0f5e 0x233c2f385a08df3 0x137434386150432)))) (q (q (q (w 0x174433e85ff1772 0xbbc5e086f90ba6 0x234c4da869f1402 0x239459e86790d66) (w 0x1fec302898d165a 0x1ffc3d787eb0fe6 0x12b4084836b0fde 0x14341a487028df3)) (q (w 0xfbc5e28bb70b3e 0xb4407b89728e07 0x1a1c30a81b30432 0x17ec224870309be) (w 0x255c1778bc116c6 0x1a7c50087fb0b06 0x19e430f86e9136a 0x181459688e5167a))) (q (q (w 0x1fac3f986f90ff2 0xdac3f787ff0f5e 0x1fda07bc4ad0212 0x3dc40046978d2e) (w 0x23ba07bc2f30fd2 0xe2c5c546f9881a 0x61e11f81870e07 0x11cc25d838d0da1)) (q (w 0x144c36988ef081a 0x1fdc34b83510a1a 0x1fcc3fa8561030e 0x169c3f787ff0fd6) (w 0x1fc41798109067a 0x1af44c686b301ee 0x1f8425f4b8b965a 0x1fe45b183910b06)))))))) (q (q (q (q (q (q (q (w 0x1fc43f488011716 0x2cb437486bd01ee 0xe8c11f47e18ff6 0xf2c2b085130d2e) (w 0xcec2d387ef0ffe 0x1fcc26a868d0da6 0x20043f084d70fd6 0x4241b580f70fe2)) (q (w 0x6cc0a84b8b85e6 0xe442c189570ada 0x1ebc5e08b8b0ff2 0x181433c87e90ffe) (w 0x1fec59689b50dd2 0x1fac3f984d50d1a 0x1fc440087e109ae 0xbcc084836b01ee))) (q (q (w 0xbce28686f881ef 0x134c2728af71659 0x134c2728b888df3 0x2bde1a884728fc3) (w 0x16da3e8c0850fa1 0x160c357854b0a9a 0x1ff42e387f90a2a 0x134c26c86188b6f)) (q (w 0x2f5c3f884150fb2 0x1fbc1e580930b6e 0x1ff42e387fb01ee 0xf522dbc7ff1002) (w 0x13245dd838b08ca 0x14342d7840d0822 0x168c2a085830b16 0xde446288bb0fee)))) (q (q (q (w 0x1fcc1f684090706 0x1c2c3f787af0fd6 0x2804472869f131a 0x10463ff85c7167a) (w 0x4ec3c888bb13c9 0xb52232c11f026e 0x104428542d5892a 0xb543b7846516a6)) (q (w 0x26d43f087ff0fde 0x1ff42e387fb165a 0x10462db87ff1002 0x142c2c1840916d5) (w 0x2d5426987f90d0a 0x10443f884150fb2 0x2d4c16a876f08ca 0x1ff42e385b70676))) (q (q (w 0x1fbc40087ff0796 0x26d44c6870b01ee 0x1fec59e8a01165a 0x1e444f586dc85ab) (w 0x1e4409286ee8823 0x10445bd44658e96 0x195c0b2446588ca 0xbe41c8860d15fe)) (q (w 0x19f40c385ff0ff2 0x155c2e985d10fee 0xacc2f888f90a9a 0x1fcc24684a90ede) (w 0x20043ff87af0fd6 0x26d435e898d11a6 0xdac2d387fb165a 0x160c3fc45b78212))))) (q (q (q (q (w 0x23745bb85408c33 0x133c2a6838b0fee 0x1dbc1598ae30be2 0x1234254837b070e) (w 0x1862342c1090ff6 0x22ec3fb85a311ba 0x10241c18379118a 0x54230cc10907da)) (q (w 0x174c34683210432 0x135c26a85f70aae 0xacc2db85f111f2 0x12a4342876f0fe2) (w 0x1fac3f9850b091a 0x19e440087ff0f5e 0x1fec4c688d30c0a 0xc822dbc10906d6))) (q (q (w 0x19f415885f7843a 0x17fc2fe85d30ba2 0x2c4c1798b248d0b 0xbce59686e90722) (w 0x15fc47681c70b2d 0x61c34b83a30a1a 0x13943f882f30ff2 0x1fd4269868513d6)) (q (w 0xf2c3d787eb0fe6 0x19e43f788010ffe 0x2cb44da86bd0c0a 0xcf419d80f70ff6) (w 0x3de16a810906d6 0x16dc232c72d08c9 0x1ffc16a861901ee 0x280430286791002)))) (q (q (q (w 0x1f6207bc7fb167a 0x2ab216ac5c7082a 0x8fe3fa823f0986 0x16de1c383830a15) (w 0x1a5e1f7858b0b3d 0x128c2bb83c10a15 0x1ce42d7876f0a1a 0xe7c54a84cf081a)) (q (w 0x1b764c6870b0b8e 0x10342a0850d0b5d 0xde446284850fee 0x16dc28583ed0812) (w 0x119436e80931542 0x2cf433c870b1402 0x1fd43fd8605131a 0x20043fe85c701ee))) (q (q (w 0x12345b645b78ffe 0x133c1c5871c8dbb 0x1fa40a880e90d06 0x15342ab855507da) (w 0xbbc4f582f905ee 0x11942fd86af0a16 0x1a7c36e87fb0b06 0x2cb44728679136a)) (q (w 0x1fcc2db87f90c0a 0x171c07b84610f5e 0x1be43ff88010ffa 0x1ffc40087fd0b8e) (w 0x12e425983548b6f 0x15542d780410826 0x169428683d907aa 0x1d2c45d85770692)))))) (q (q (q (q (q (w 0x101c1e083b71722 0x1ff43d787f30682 0x2e42020c3ed0fe2 0x1fe21aac33d06f2) (w 0x1c9402087f7071e 0x142c1f683550126 0x1af434f8a0108ca 0x2cf436e86790e16)) (q (w 0x18144c68b2d11ca 0x1ff42e380f70ff6 0x16dc3f887ff1002 0xcf41b08b908083) (w 0xe3c28d88ec871f 0x27ac2c084ed0126 0x2e3c2fe85f90ff2 0x1fec59686dd136a))) (q (q (w 0x171c2db804109a6 0x20043ff83cb0ffa 0x246430c404181ee 0x142c3ea84648973) (w 0x1ffc3fd84b90b6f 0x10408484a11002 0xd8453944b981ee 0x10bc45b88ef0692)) (q (w 0x128419e87ff0fea 0x2e0c24346198212 0x17b42fa8b368d07 0x1a5c341866b0be2) (w 0x1a140c387f70a9a 0x1af44da8a010ff2 0x23a4179867911a6 0x18144c68b2d167a)))) (q (q (q (w 0x1ebc3f587f30fea 0x1fc419e84d306d6 0x12843ff87fb0c32 0x3dc02084b90212) (w 0x14442d740419002 0x61e1d284ce81ef 0xbce58c84390106 0x2eaa25cc2490521)) (q (w 0x18662668117081a 0xd1a335c1ad0599 0x2dc2274c4e909ce 0x1a0e2bb857f078a) (w 0x18be3178643037d 0x94a321c1850a85 0x1bbe14c829704ce 0x474244803b0e75))) (q (q (w 0x11541df88be8df3 0x1c965ea84c88e3b 0x133239cc2ef0645 0xbbc4b940e781ce) (w 0xb8404082508e77 0x19040de47d985ba 0x1c2c2d741bd8c1a 0x91c14c47e1931a)) (q (w 0xcf41a080929177 0x23163738b24917f 0x2bda48cc24713e5 0x27ee4fd8a73882a) (w 0x592571c4350b85 0xefc1a34af7970a 0x2cde12482de95ff 0x144a5a9c8fd0a6d))))) (q (q (q (q (w 0x1c5c2dd4b55970a 0x144c32b860c8e2f 0x1c9e1c5872696d7 0x4622d6c2f50b59) (w 0x12ea5b6c04b025a 0x26944be84730e4e 0x1a0c1a0872496e3 0xd8c2a04b7792a2)) (q (w 0x2e0e025811896f7 0x2e161f2837b16e9 0x1c925c4c44d1215 0x2dc4fb4b8b8736) (w 0x7960f281ca93ef 0x133a5bbc3a116ed 0xd745c84bab89d2 0x11545c44b91867a))) (q (q (w 0x2ee61af83e49713 0x242c267808313e5 0x18d43454bbb8742 0x86410e86148d17) (w 0x154c0b6853897ab 0x2dc620a8b708aa7 0x17625efc257046d 0x2de2389c68d0e26)) (q (w 0x2ea45924b798692 0x10cc05c84869753 0x10d407884d097c3 0x2f961ce83e497c7) (w 0x164a5f3c433090d 0xe9c4c545938676 0x2fae2e285be97d3 0x2aaa5f6c24d05c9)))) (q (q (q (w 0x23ac2f84aab8772 0xb5416387e891d7 0x8d2163c7ff0b8e 0x89c2de42d58caa) (w 0x122c1f184ca8cab 0x2fbe21584cc8997 0x15ba5f8c23314cd 0x10d40734bf38376)) (q (w 0x2fd6226843a81cf 0xd8c244807f0db5 0x20c03d8b2a97ef 0x15041c3890e97f3) (w 0xf061e0834697f7 0x13025fec41508e9 0xfa41c58363123e 0x10545bc491f87ce))) (q (q (w 0x12d423987ee96f3 0xfa448f834906c6 0x2e4a25ac6c316c2 0x1054239491f893e) (w 0x1ca45c787f89727 0x1fbc0498b71073a 0x251c1f3836306f6 0x1fec3fa88bf132a)) (q (w 0x23925b8c7ff091a 0x1ff42e388db096a 0x26544a3837b0212 0x1fd402087ed117e) (w 0x40a25ac48d0ffe 0x23c14980330102 0x29243b780ab12ca 0x4e43fa829b0566))))))) (q (q (q (q (q (w 0x2ffe2e3899e9493 0x1ff42e38b7111b5 0x251c25a837b0212 0x12343ff80410fda) (w 0x2dc658787fc896b 0x2654285804b0969 0x1fb409c87f5117e 0x29245b844b58082)) (q (w 0x12d43f889f301ce 0x22fc4ca850b091a 0x20043fa80410fda 0x121225ac7ff0272) (w 0xb7a524c35d0866 0xbbc3f480e5128a 0x1ca43424b7185ce 0x300e474866f1803))) (q (q (w 0x162c2fa86a311b5 0x16942d086850976 0x19bc37d87290d86 0x153447488e50416) (w 0xdfc1c587f700c2 0x1fcc4a383e706be 0x22fc4ca87af0fd6 0x14c3fa80410fda)) (q (w 0x12c1b587ff0ff6 0x13b427280930fe2 0x1fb409c84b509a6 0x45a1bfc8010082) (w 0x23a452c44b5816a 0x12ec358847a8d47 0x1b7636e87fe928f 0x243c1f2839d0a29)))) (q (q (q (w 0x29662d38b790676 0x1dbc09382b311f5 0x1b743f78a5912ca 0x22fc4ca848d11b6) (w 0x171c3fa80410fda 0x105416348db8ffe 0x13b40498b910fde 0x169c46d850b09a6)) (q (w 0x1043f688bf132a 0x1fc453d874b0fea 0x12a434e876e858f 0x236e084869d8ffe) (w 0x23ee1ae8a49129d 0x1ca43428b7114f1 0x1fcc1f488e90cde 0x1ffc3fd87af0fd6))) (q (q (w 0x236c28584d306d6 0x1ff4084874b14f6 0x26541bf8801058e 0x1043f687f5117e) (w 0x10dc5b88684929f 0x23a4477866f0e52 0xd241af89a90a1a 0x142c26988fb129e)) (q (w 0x1ff4084836b11b6 0x1ebc3f587f3058e 0x1043f688bf132a 0x29ec3fd874b0fea) (w 0xb1e40087ff06fe 0xb1c3d7c7d50e59 0x1fba163c7ff0ff6 0x150424684411266))))) (q (q (w 0x142c1d784df0dba 0x1cb42d18b8f0fee 0x2d842a5854d0aaa 0x1abc33786fb0e52) (w 0x171c28a88e911ca 0x26543f587f30b4e 0x1fd402087ed117e 0x1fe42c187ff01ea)) (w 0x4df8ff6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(5,1026919682631073939),(6,9799073808),(32,783678017511079982),(73,112163609231406),(99,693282995252667918627511648273),(115,1094495670428213395),(123,111838699131638170830815314),(132,133604085973038),(158,1196067),(163,1368210),(164,1400978),(165,1466514),(166,1859730),(168,14905419600110310195234),(169,1384594),(170,1417362),(171,1482898),(178,194621209362531),(187,10846928735012546469894),(188,10847144907794660253702),(189,10847144912192706764806),(194,100067236446375),(195,8634067138824441004186),(196,126456052383911),(203,127243279689435022388150280),(211,109963579097225),(222,2028384577127457100133599765872650),(223,10994736874783114616842),(224,10994736881380184383498),(229,102266259734699),(230,128654538801323),(231,128655344107691),(242,130304611565739),(264,13577348635934796931113),(282,11289668611578937106450),(283,282280554095039643588122443794),(284,2312442300355490579888528234397714),(286,828762948898046099),(287,601709892007988351047201833006),(295,837769598330101906),(296,1089971177462849682),(297,1089973376486105234),(306,130870499888155476302905364),(312,4401802874728299242425065558687891),(326,100949106390483070995275783),(327,828762946816860199),(350,12416630936),(351,11806195461140489961489),(355,8043564128790498492462),(361,3468267141473241481242),(362,14757656497436332810258),(377,599233709292125307270466224332),(392,990912328639324365),(394,12765845008632473411666),(412,14794739153262386675778),(422,1728691),(423,37783211930970660580843549),(426,8929206035155875668169),(428,12027664488512367419398),(429,12027736550504451858438),(446,127008761258150),(447,6420174082513322885166),(455,8929264583050610270409),(460,12175256455500821782538),(480,1067478470241165512),(483,8486331036855292018862),(486,1094492920239800467),(511,1026937277300465809),(513,1094475876802961555),(520,96720485738736051384860697),(523,2028466291749516060052333485178886),(525,12359741918334014865482),(526,12470404365078758055954),(527,2312442308819152052944432278290450),(528,12470512453668838203410),(552,133605831123122),(559,299616552525281457371286798416),(562,96720485761254052944396334),(565,309521584070567438007828676663),(567,91277847263391892178780174),(591,1026940026482163865),(594,981863339888590894),(602,100616052621459),(604,1094477526137757862),(613,544759813907237043329574289551),(623,318540852737410508979124787905394867830830),(628,1026942225773822109),(635,1751952487889944654),(648,194620672491619),(649,194621209395299),(650,16242262243),(652,15705358563),(653,16242229475),(654,16443482301),(681,13208413748962376736809),(684,13282160193960348811304),(685,13282196222757367775272),(686,7302553858654636807934968194465862),(687,15638003880),(696,15975443351874511831069),(711,2271899778577775247328590166507564),(712,2515288693821595256373964144181282),(713,8671005660219488985293),(714,299616551824215101230518034457),(715,15906472108),(726,63145348290970495287153816260730904605),(731,4462664965770901409443203340812334),(740,13872496542212319518776),(743,16617114724944771795730637837180223498),(748,13724918087124272185396),(749,13724936101522781667380),(750,13724936103172250435636),(751,3468402267056396288026),(752,16443654356),(753,16443408564),(763,11806425148020893351977),(768,37783396497491139636985912),(770,28991799358),(771,14351864145614343323654),(772,1035945575932575886),(773,14499438098204019736582),(774,14315123789751604543522),(775,963869287847886934),(776,14942159955973048975366),(777,15089733908562725388294),(778,15089887040847405711394),(779,3039591),(780,846817485871673477529476980806),(781,3023169),(782,23287545918),(783,3547451),(784,2535581007247571375893920432644156),(785,3547409),(787,3514653),(788,3547421),(789,3318049),(790,14499591230488700059682),(791,2150183021712667094620374800023562),(792,126034796609696959604080660),(793,14315123807345938333762),(794,14499591248083033849922),(795,10335928353),(796,3186983),(798,262474119589653374185372729350),(799,1765463286772056142),(800,3186987),(801,8560329705972183711912),(802,3350827),(803,2629935),(806,20334755902),(807,2744623),(808,3547439),(809,3186995),(810,134156727894067),(811,3187043),(812,3187015),(813,3383607),(815,3449143),(818,309521584070549409864685453341),(819,1022591369079290824800615227418),(820,3468267142023601340442),(821,11585325427914766245938),(822,1196099),(828,3547457),(829,3219795),(830,20771479616325677961960456857401491490),(831,14647165200672710262850),(832,3285323),(833,129207784677578),(834,4237577169922119083631047376055497164075794466),(835,15052993570294320398402),(836,3318097),(837,12064621030353373036610),(838,14942313105852063088706),(839,2028463814962558657141726528421898),(841,15436234854),(843,13577366650333038239821),(846,537326731992180984526227750929),(847,3514703),(849,36574175471425635465281592),(850,16241541234),(851,3187027),(852,1196144),(855,309521584107542002496432750654),(856,2842967),(857,3449175),(859,11806195462790361382941),(861,13208413754460270772294),(862,3416411),(865,3514715),(867,1044962122311065775),(868,10470178844),(869,1196152),(870,15704670314),(871,309521584107429387213960642585),(872,122408203798455938494070850),(875,16443408569),(877,1040450275608510671),(879,2941275),(882,13318999609771288756258),(883,3383659),(884,3416427),(886,3481963),(887,8929061901822569136274),(889,1058448728514674830),(890,309521584070648513799190675530),(892,827009236169686802115452338255),(896,10738647067),(897,12766097270135124099163),(899,128649974456375),(900,18740564029514220810010638),(901,3449203),(905,2434178864865468816033824912195636),(907,9003105606939157643476),(910,125359158403281),(911,16617155289764583561958767352223170594),(914,8929215044004330766538),(915,114363101438023),(917,4746514688171374208080023122313262),(922,309521584107429387212148678681),(923,128655344148651),(924,11806479191216354689056),(925,1441220604195110944),(926,11806195460590801256473),(927,13097485548602093813766),(928,14056963983500848717912),(932,36573843362460719949152288),(950,10201743384),(967,1035943925054292115),(983,430851798728374461317603901486),(984,103915929821340),(986,12215009334),(988,12483444794),(990,1053945129088696474),(992,13825622094),(994,98967590600828),(996,14630928474),(998,1876114),(1000,1053958323832209555),(1002,21542715454),(1004,8929070911221921120426),(1006,37783101309054662612598832),(1008,4280162592940142247998),(1010,87971266240659),(1115,1094495120471548102),(1116,13429788191944845393964),(1117,842273746773524627),(1118,196819561537571),(1119,14295613486),(1120,113813011112078),(1121,1612398074985767010),(1122,15237573616967099367498),(1123,3383655),(1124,118761685926041),(1125,423372453860212768),(1126,846779546229465235),(1127,1441220604195176496),(1128,102816283074587),(1129,3449209),(1130,3088705),(1131,3088753),(1132,11806425166162566578193),(1134,1094503917638443206),(1135,3383599),(1136,12215238719),(1137,13872496542763753201752),(1138,28723363902),(1139,27716730939),(1140,27716730942),(1141,4464580491881910616120),(1142,8707921672962785788108),(1143,1094500068944937170),(1144,3088743),(1145,36574286196931022469922886),(1146,3383611),(1147,2028448957264014187371642338213922),(1148,4464634535077439062072),(1150,3481959),(1151,1396182408629731366),(1152,8486326530506415726742),(1153,8486475169637500305608),(1154,36574286196931022201487422),(1155,101167352135833),(1156,7896035226496384286744),(1157,1058466873409683663),(1158,100617260548153),(1159,1040456873416392902),(1160,1094495670428688586),(1161,68916704768359992030445718),(1162,8412692695292820635790),(1163,3023183),(1164,842273747646136366),(1165,36574175471425634928410672),(1166,1360113478899384334),(1167,1026938926232289433),(1168,120960977617043),(1169,91277699689437103546294314),(1170,1094477526137757846),(1171,13613976375965979590670),(1172,1094478076094898346),(1173,11806425148020624842784),(1174,3468267139824309649430),(1175,133603280773267),(1176,85769423659067),(1178,10738622606),(1179,2170465435547780508135207559380998),(1180,120408201453614),(1181,113811266068646),(1182,12483739711),(1183,1049439330438029478),(1184,91277847263391892245962766),(1185,12483674175),(1186,16308986035),(1187,232760536037201907819716591638),(1188,10067517582),(1189,118209782169742),(1190,2028466290842674116885172300431366),(1192,1058470171944542412),(1193,12654889816365401161742),(1194,37783101092860987563130918),(1195,14020088512500382261301),(1196,118211527385238),(1197,34155991790795352554471462),(1198,950360688727310483),(1199,36574175493949131160223792),(1200,309521583996834513706558095408),(1201,18740564079055466381180954),(1202,125358889861273),(1203,14429659278),(1204,720660613042978870),(1205,113811198836890),(1206,14362493014),(1207,819733752497750062),(1208,3121523),(1209,1441184870067208224),(1210,3481935),(1211,4612109390881181007904),(1212,309519165923780305768411299869),(1213,86322065391674),(1214,3383643),(1215,3416379),(1216,3121499),(1217,119861129740383),(1218,1196156),(1219,102265118744634),(1220,1026942225773895887),(1221,1040449725382910154),(1222,28186492990),(1223,119861129502799),(1224,3481903),(1225,255044362147287244147764895758),(1226,125358554357967),(1227,981902378725531702),(1228,116561924391058),(1229,34155991687202664849211424),(1230,117658146824271),(1231,36574286084318489246892064),(1232,2629943),(1233,11843088949288445984790),(1234,3383639),(1235,15235211415),(1236,569505010808981633105635295278),(1237,3468267135425726169102),(1238,20106865603576428544311360690059599886),(1239,133605831188693),(1240,117659958689849),(1241,1040432131183337622),(1242,3416445),(1243,113811266068650),(1244,102815075868819),(1245,133606032556210),(1246,16309330098),(1247,120409073827982),(1248,986407080079573139),(1249,12282151058),(1250,12550627418),(1251,12215009343),(1252,102816552280127),(1253,1062978718233223343),(1254,113811198787734),(1255,1094504467595583658),(1256,18740564029514220541575182),(1257,120407261888659),(1258,3383631),(1259,12654889823513367691290),(1260,1711436585126035485),(1261,1896072624640409638),(1262,1040432130981970062),(1263,8486484121853924925523),(1264,8929260079443331440723),(1265,10469482555),(1266,4612109390880442679325),(1267,1035930179346415677),(1268,1089973374874959933),(1269,95667981099054),(1270,128653330300989),(1271,13208413754460270542886),(1272,299615645461936815731579945007),(1273,11678138414),(1274,16309330130),(1275,118761685950611),(1276,126455515512999),(1277,284757342343890301735884415038),(1278,842274297670189203),(1279,842274297670213779),(1280,3481969),(1281,129206173802669),(1282,15906513068),(1283,34155991687202664580775968),(1284,309521583996834513706558292024),(1285,279807093712827554014836375566),(1286,128657491894475),(1287,3383667),(1288,3039553),(1289,86321998798998),(1290,1053962723422486682),(1291,8634062630274930524303),(1292,1715905546915610656),(1293,37783211921947516931080224),(1294,3121515),(1295,37782916841616125345742908),(1296,3039601),(1297,8412701704141611303112),(1298,103366643761203),(1299,87971467542675),(1300,1855549573910167608),(1301,102816753819802),(1302,3121529),(1303,37783396497499936804012088),(1304,28714165183877209697525786),(1305,2028448957264014187361744988487686),(1306,2028404384168011861222355525255174),(1307,69521315265630145689002184),(1308,102816283836477),(1309,3416435),(1310,3121521),(1311,13651153631026661179442),(1312,12654889822963007832090),(1313,2580783),(1314,10201014327),(1315,837765196256469035),(1317,120960977617083),(1318,14020088512500852293692),(1319,10335928343),(1320,13208332681418425950255),(1321,10738581531),(1322,257522660594037598166517596182),(1323,11806461176817576706080),(1325,13872496541113814548536),(1326,103366643630131),(1327,284754923200821343185275166746),(1328,119852807692343),(1329,13651108582383788974135),(1330,116009215410323),(1331,18740564065547416412356630),(1332,990912328639144083),(1333,103915594293390),(1334,96218677321870),(1335,94904919870141509616984090),(1336,15975159623998677336106),(1337,846785747288966696202599587919),(1338,2028463815567242959403672777801746),(1339,927808051544481870),(1340,113809252540462),(1341,11678122033),(1342,13872496536164938219545),(1343,9664077871),(1344,14020088508102268911676),(1345,113812742348942),(1346,8412683686994054316182),(1347,1035946125889749142),(1348,118211393167510),(1349,13577366650333239574576),(1350,3449191),(1351,1040449725315760270),(1352,120410282213530),(1353,1026942225773920456),(1354,129207314825421),(1355,1026942225639637192),(1356,114363102478511),(1357,14026981518),(1358,120410617782426),(1359,120406590775438),(1360,125358889951436),(1361,981900729727025307),(1362,14563885206),(1363,101716906582168),(1364,1026938926232289430),(1365,1026942225236975816),(1366,8966176092744169717970),(1367,125359158419656),(1368,13872496542762007986201),(1369,113643639274792352479641625),(1370,309521584070549409864685428753),(1371,14832320654),(1372,7969961829225159319755),(1373,1657386792527724561),(1374,113813011087535),(1375,119861129920607),(1376,126456253759655),(1377,1035928531555958934),(1378,1035928531287408787),(1379,125908712800351),(1380,16616688732438838669006218255830958086),(1381,8634058125577939419334),(1382,119860592836703),(1383,119860593049695),(1384,981900731069194335),(1385,981897980679020598),(1386,981897978665754648),(1387,134156726853683),(1388,1094477526070509718),(1389,119861130412127),(1390,125908444364895),(1391,117661569794143),(1392,1094477526070542490),(1393,1094498968963268755),(1394,1053959974374162527),(1395,963883579619401744),(1396,963883581632667694),(1397,117661569515615),(1398,981902378993967162),(1399,1035947775424774239),(1400,981902378188660782),(1401,981902376712265752),(1402,423372453860278304),(1403,282281160255261593010564563010),(1404,119861129642079),(1405,10335953038),(1406,1094495120471548054),(1407,1026942225304133832),(1408,1094498968963555482),(1409,12550611091),(1410,1058466322915647686),(1411,4929207434120440933641659452284974),(1412,18740416487088478195286038),(1413,1094498968359362743),(1414,133056142303399),(1415,37783396492988639521259576),(1416,20106865608529699711243525526577840162),(1417,32342234076958386819817534),(1418,4169450606599028211774),(1419,1099011915513651410),(1420,8634067138824709456076),(1421,11806479191216153165853),(1422,120409141239986),(1423,1914091971287842864),(1424,7505387856700126030729720984199195),(1425,8670992143371883397274),(1426,13356005721448725102666),(1427,109412682498185),(1428,515043509127709532471063355532),(1429,1040449725517127830),(1430,27918057534),(1431,981902380739747991),(1432,84122707042446),(1433,113809722359953),(1434,1657391190910009385),(1435,1094478076094898330),(1436,1099011914909311159),(1437,113812004118673),(1438,28454928446),(1439,3468348217263261204494),(1440,3468343710914586329102),(1441,1396146674501828630),(1442,3468267142023601274906),(1443,25569247294),(1444,4612208495364099768382),(1445,3547447),(1446,118761685926071),(1447,544757697290793403921059741836),(1448,66498742218954119836795020),(1449,1914087023150121030),(1450,282282369181081207639739269186),(1451,8486470664938361307336),(1452,1445724207111176252),(1453,36573474423075646063656985),(1454,423372453591777312),(1455,10335993889),(1456,3514711),(1457,579408531270820612395946704942),(1458,1044962122311065769),(1459,1657439569421631592),(1460,8560329705974331457736),(1461,282282369181081190045405478946),(1462,113809990828177),(1463,10336018582),(1465,118211594469465),(1466,8486466158589753508040),(1467,8929282601847367581903),(1469,1044962122311327951),(1470,810743601982406702),(1471,123617277192007761833295906),(1472,8486475169637231820950),(1473,113810192154769),(1474,8486479672687237652682),(1475,1661896989761962044),(1476,1058466323519676623),(1477,73148129640483477639520461),(1478,113652604392412726822567977),(1479,114852565094406983399596124),(1481,103367400751576146292432966),(1482,134156727500883),(1483,100616992120878),(1484,73450951463264433928257740),(1485,10738647055),(1486,145657470096019569166547312004427082432546),(1487,3468402267055859417114),(1488,133603012305043),(1489,100615380738099),(1490,1950091627758747680),(1491,4612208487667383910460),(1492,60154260313955814260865013033078472780),(1493,8412701696994047139994),(1494,1715904447135481888),(1495,1067482319471345866),(1496,20771215883096574528309361907557793826),(1497,1094504467595583690),(1498,972895730301067417),(1499,12322848430735546228806),(1500,1040445877025063113),(1501,8670960626971926970414),(1502,916177787583101432530488442964),(1503,1022640630961644136171813126228),(1504,11806479223655571611689),(1505,118761685434439),(1506,1630361895557636173),(1507,1040450275608510665),(1508,120409073909910),(1509,16443408573),(1510,73450951463264434129682638),(1511,1089975025887764626),(1512,8929066404872709161106),(1513,1855517135095595040),(1514,15089945614031377539106),(1515,1090000317138518221),(1516,828762947153215635),(1517,101167351947411),(1518,113643491678320666631143473),(1519,282280554205729115229634494482),(1520,1094493471136735379),(1521,1094495119531794579),(1522,1058460275534569670),(1523,1094493471136465043),(1524,70730683825120790760251596),(1525,133604757094517),(1526,1094477525197996179),(1527,990912328840200339),(1528,284744949599716521992184397846),(1529,13355924648406880313355),(1530,1089990971155439762),(1531,1040450275608486035),(1532,1040449725315375251),(1533,1040456873416532166),(1534,103367400751576146292432918),(1535,309521584070535899066608844832),(1536,4594389093098609053895618868417870948171481122),(1537,170161290326065380217912093907499444830242)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567496,get4 s2567496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42434e87af0a15 0x13945dd84df0ffa 0x29ec3ff82c7095a 0x26541bf874b0ff6) (w 0x1fd402087ed117e 0x13645d342c79002 0xb1c4f587910fe2 0xdfe40087ff0b8e)) (q (w 0x146a26fc72b0ff5 0xf94341809306be 0x137c5dd83a109c6 0x1ffc4f585c706fe) (w 0x1fb445f89950b4e 0xb1c40087f50082 0x1dbc3ea84108127 0x42416384a90ffe))) (q (q (w 0x26a21bfc0930ffa 0x8fc4a8850d160e 0x265427785b6847f 0x1fd402087ed117e) (w 0x24c3fe81090676 0xdfc16387ff0ff6 0x12a61ae88b68823 0xcec45f823f1775)) (q (w 0x104425487ef0ffe 0x24c3fe810906fe 0x142a049c0410fda 0x1814269867908ca) (w 0x26541bf809316c6 0x1fd402087ed117e 0x27ac3ff87fb1002 0x89c1484041858e)))) (q (q (q (w 0x8fe057811a8127 0x46a163c5c70c01 0x6942af437f8096 0x174433e4411870e) (w 0xad42f844658ba6 0x145c48742b58aae 0x178c0af859689bf 0x180603f81468b6f)) (q (w 0xb9c34ec2e11005 0x1cae06f87b48dbb 0x16042c1857b1025 0xc9439d86dc8e5b) (w 0xf5c1c5872c8dbb 0x1cb650089750b46 0x1cb43d7c1ad03f1 0x1222396cb3d1322))) (q (q (w 0xfd439647d58946 0x206c40a8a7f11c2 0x1cb627a874d0fce 0x19e432887af0db9) (w 0x7c401d872c8dbb 0x2a43b8472d80a6 0x1fce08f8127022e 0x200c092866f0e75)) (q (w 0x3ac3c9899711d2 0x13423fbc0df01da 0x140453247f9886a 0x204245fc4cf09a2) (w 0x14342a5854d0a82 0x204c2c185690b42 0x22fc1c583a107c6 0x1bc43828605132e))))) (q (q (q (q (w 0x20543fb87f30dba 0x118401d881b1032 0x201c3da82130612 0x16b440d46dd8e5a) (w 0x63c15681af046e 0xc840fc81fb059e 0x194430f87290d86 0x181447488e50cf2)) (q (w 0x13d4184880d1032 0x2052396c2ed01a6 0x202c401872d042a 0x37c07680eb0f26) (w 0x6b434e472d80ca 0x236e2df88168d3b 0xb9c34e48fb8b8a 0x194419088cf03f2))) (q (q (w 0x1dc415986050cf2 0x206c40c81170152 0x1cb440a8215026a 0x12c40387b509ea) (w 0xc2401d86dd0e9a 0x1fdc3f98b5c8d3b 0x1fda36ec815043e 0x4cc40a8117043e)) (q (w 0xacc3b8472d8152 0x118440c86dd0e5a 0x25bc3da881b09ea 0x1a743f380490e9a) (w 0x125458187708dbb 0x1b7449e87b51032 0x168c1a584648e5b 0x28041ec82b50bde)))) (q (q (q (w 0x19cc33a89d511a6 0x45a15ac4f50cde 0x1e4c03e87f7825e 0xca417382fb05be) (w 0xfd410f82b3056a 0x201458188150ee2 0x3ac3f9880d0f66 0xec3968819127a)) (q (w 0x1d343da86dd12de 0x206c34e87e70092 0x1a761598818856b 0x10c440b8ab51015) (w 0x121c3a687930866 0x45c5528135025e 0x1b7640c881b016e 0x1994396c8fb1435))) (q (q (w 0x128c3b881230566 0x202c24382fb09b2 0x3b404080830f26 0xc2410a86dd01be) (w 0x2dc40d8819102a 0x1ece3da82b51012 0x1a82406c1c905c9 0x1be417d82b3174a)) (q (w 0x4cc30187930ee2 0x2a943f986dd025e 0x20243da80b7022e 0x87c40c881b056a) (w 0x1243a6881507ea 0x1b763d9896f0fce 0xd2433789d507b1 0x200c24581250e76)))))) (q (q (q (q (q (w 0x3ac041879315a6 0xfd436e80df01da 0x2dc40d8815043e 0x124027874d0f6a) (w 0x20243d987e712de 0x15fa15ac03b056a 0x136440d46dd8a2e 0x1ece03d87b48df3)) (q (w 0x25223f9c2f50bfd 0x1ece15a874d0f66 0x23ee2aa85570cf9 0x1ed2499ca5b1021) (w 0xacc396494f81da 0x4cc49e8771156a 0x24d404080eb0106 0x1e4c37c82fb0f6a))) (q (q (w 0x206c40c82b50e56 0x202c3d98815043e 0x4943c946f9929e 0x1be63d986f90e56) (w 0x17bc2e285c711b5 0x2f424a807f00fa 0x19cc469811d1012 0x1dc440c82b30652)) (q (w 0x1d3440a821f0266 0x206c17d811f026a 0x1be408c812f0f26 0x2dc3da472b856a) (w 0xad437c811d0e56 0x1be630d8a8a856b 0x1cae15682f70645 0x1cb6106820f0c19)))) (q (q (q (w 0x1ece27684eb068d 0x236e170826905c9 0x253e407800b0f69 0x16fa4b7c5c70b5d) (w 0x11342dd49a98102 0x8224f5c51708ae 0x275a524ca6d0312 0x8da4ebcb93082a)) (q (w 0x1cdc104423780e2 0x20c2644737840e 0x5fc2a14a59899e 0x2d8e0978118960f) (w 0x13c1f44b7181c2 0x2cbe2268b2e96f3 0x29ca514c9a51451 0x29ca4a9c35112a6))) (q (q (w 0x1ed2520c4151482 0xeec1d14a7381d6 0xb7a5c8c57f0af2 0x68c5934ba5849a) (w 0x1d22593c05d00be 0x2e9e10a87498a9a 0x17c4478c8f10a75 0x42a5ddc2b30a9a)) (q (w 0x2eba083c10700ea 0x80a085cbb30a2e 0x20416e4baf82fe 0xd7c1a34c0585c2) (w 0xd1c22a84cc980f 0x302e0ad85e29813 0x16c2606c16703f5 0x28842cf4c0f8466))))) (q (q (q (q (w 0x185e30b85ae9443 0x1222608c5810b45 0x52a609c4850c02 0x6dc4934c1580fa) (w 0x2dc54f49279516 0x180c1518a66953f 0x305e134830294cf 0x2c2260cc2ed14cd)) (q (w 0x268c1934b098546 0x2fd65fa84889837 0x1344267844f15fd 0x5640e74aff86f2) (w 0x1cdc5248189183b 0x16ec136824e983f 0x28341f44c218b86 0x244c1f44a0d957a))) (q (q (w 0x268e4d183229227 0x2af630182ed0546 0x2a1a4e9c0b713a5 0x10bc2e14c238862) (w 0x16ec13685c2984b 0x93c2e1426d885e 0x2c22136c42f04da 0xdec6044b098c06)) (q (w 0x309e2458487153a 0x1cea604ca9d1811 0xa5a614c21f0df2 0x29144d14c2b8306) (w 0xb7c41049a38c06 0x822616c2e705de 0x306a617c149028e 0x67c0c24c318546)))) (q (q (q (w 0x144a619c5410a92 0x3c03482330e7e 0xa0429e81b7036a 0x231c0fb81fb050a) (w 0xc9c33788df0cb6 0x7da39fc1710c06 0x290c1684c35836e 0x2af60918abc9487)) (q (w 0x30de176812512e5 0x1cfa61cc12711b1 0x1cfe1518213024e 0x15da55ec0a31579) (w 0x45a0f2c57f03ca 0x2dc3b64c3b816e 0x152261fc779187b 0x2bfc1f34c4186c6))) (q (q (w 0xd8c6194aff87d6 0x66c12982929887 0x311637789f902b6 0x7da5facbf50915) (w 0x5ac51a4c47842a 0x143c2d7417382e6 0x312e10b874e9893 0x15ea626c2330b65)) (q (w 0x180c60d4c4f8b02 0xcac34583589837 0x1a2e51d85b286b3 0x7da4f8c21713e1) (w 0x8cc1404c518ca2 0x14ac5bd888298a7 0x85439e4c558a52 0x2a3c4898b2a8e7b))))))) (q (q (q (q (q (q (w 0x191c0fb491386c6 0xcc42908a348c8f 0x31660f6859698af 0x30225e1c48d1785) (w 0x3026245848706c2 0x11562138455090d 0x47262dc24b1585 0x25b262ec0ed00fe)) (q (w 0x1ebc1724c5f816a 0x2c24337822711be 0x1ebe10a86030e7a 0x7dc16681670125) (w 0xa42049c6510c3e 0x318614b8b09982a 0x287a631ca2d0bf5 0x1fc2df4a1f8b06))) (q (q (w 0x319e0b381f698cb 0xc2c11482f10599 0x180c0518c3085e3 0x1d5c57982130617) (w 0x13c408f81350266 0xc2e093830a98d3 0x1f22635c0a90f91 0x23e63580cf011e)) (q (w 0x23c55280df0f91 0x2e6c0fd4c6d98d6 0xbec192866f11be 0x31ac636879d024a) (w 0x180c185877b10fe 0x46a185cc6909e2 0x1f22637c04b18d6 0xdfc638c11900f6)))) (q (q (q (w 0x2b6c18587570096 0x2be2185cc6909e2 0x2afa185c30b042a 0xf8408c811b00f6) (w 0x23c3bd4c6995b6 0x17c417d84950f3a 0x21fc43e82a50642 0x1bfc33c88d30a06)) (q (w 0x151c2a585a50e0a 0x85c1f6860318d2 0x2be427884050eae 0x59c0b88aef15b6) (w 0x49c39e408f8616 0x30dc3ce8c6d15e6 0x301239ec2170c06 0x7e457682e7035a))) (q (q (w 0x19e4328873d0642 0x1cf61098af90c06 0x143443b89370ad5 0x23ec43d85430a2e) (w 0x171c2e985d10a96 0x1bc439185ef0be2 0x2be443f887d0e7a 0x20e43e38871091a)) (q (w 0x2984032816902de 0x12c3ab803b02ce 0x5c45778abf126a 0x31a62788adb0616) (w 0x16842f6849108c9 0x123c47d4c6d8be2 0x11942fe85ef05ee 0xfdc5d84c738aaa))))) (q (q (q (q (w 0x168c2ff85d30ba2 0x31b42aa8c730bf2 0x1c1439187330426 0x1cf42698af910fa) (w 0x1d5c634850b10fe 0x298449a803b0096 0x21c456d808f157e 0x5a427888390f8e)) (q (w 0x1a041cc408f8616 0x15bc355803d0b12 0x24dc21087090ad6 0xd24286887708ee) (w 0x21ec2a385430a2e 0x2ffc2e985d10a96 0x21c424a85ef0be2 0x1b9c4d284f11072))) (q (q (w 0xc9c33988d30cde 0xbec43e82130c06 0xa8c05184f1131e 0x11dc03287c888ef) (w 0x1e743ab8af310fe 0x47c09781350266 0x5bc0b48aef011e 0x13c4185816702e2)) (q (w 0xbb410989d0811f 0x47c09787570f3a 0x47408b803b0096 0xa4c123808115da) (w 0x1f2456d8603016a 0x23c4058c6102ce 0x143c2b5408f89e2 0x2d455f430b836e)))) (q (q (q (w 0x21ec2e3887e88ef 0x237c3378c368b13 0x1d5c01d860303f6 0x1e744e28aed0096) (w 0x20414c816701be 0x46c27887c9022e 0x1d5c1098adb08ee 0x2b6c23b811b0096)) (q (w 0x145c43b468189e2 0x264c2e181b715de 0x278c092887b0e12 0x37c576879d08d6) (w 0x1f240418081138a 0x46c08b87570076 0xaf410a8c6b18de 0x180c57c887f10fa))) (q (q (w 0x23c14d84f115b6 0x3062340c681132e 0x171c4c1473d8466 0xa6455f824b10f6) (w 0x260e15e847710fa 0x3ac30681af15d9 0xfc12a811d0c0e 0xb04032803b007a)) (q (w 0x66c55f81fb03ee 0x2be44c1855702ce 0x125423b85f10bde 0x237c469887d057a) (w 0x84c193866f0ce6 0x4d4099875715e6 0x23c14d8681023e 0x20e43e388710c06)))))) (q (q (q (q (q (w 0x125443e403d89e2 0x1294638811a807f 0x23e278898f007a 0x2ffc4cf8beb10f5) (w 0x21fc43e82fb092a 0xa8c340c4f10c06 0x1e740998af3132e 0x23c08f84f1025e)) (q (w 0x305455f807f08ee 0x59c333866e88ef 0x180c1768abd0646 0x271457646678546) (w 0x4bc3ce811f0cce 0x34c047813315e6 0x13c42528477023a 0x199e01e8af1131e))) (q (q (w 0x1a024c1c9c50239 0x3cc0408083121a 0x474333880b1306 0x4bc3ce811f08ee) (w 0x1294047813315e6 0xf64c784f1007a 0x180c15984950e91 0xbc0188a34811f)) (q (w 0x35404480fa805f 0x11de28785b08063 0x12962bc83bb0afd 0xf62333c2151415) (w 0xfd42d2468186a2 0x193632681fc8e93 0x3bc486c39f1521 0x263e07081169307)))) (q (q (q (w 0x215c44d835107b5 0x269607782e0932f 0x12942bc8c5905c1 0x28d653886049417) (w 0x2c0c4134a6185de 0x3bc1724a718016 0x2af607687e49523 0x52455fc1470405)) (q (w 0x2bbe6028abe95db 0x2bba576c00b15d9 0x113c21d4af18386 0x2eb45404af9898a) (w 0x2ec617d812509b2 0x15345f5cc630bd9 0x114436b4c598b06 0x3ac08e4c638b7a))) (q (q (w 0x20414c4c698152 0x27e602789f898db 0x2142684c6f8236 0x31ce1be836498e3) (w 0x150a63ac5170a91 0x9bc16e4c778a2e 0x6840cd820298f3 0x31f61a4854898f7)) (q (w 0x1f4263fc44f086d 0xb82640c2e5038e 0x1ed2535c1c314d6 0xc1c5b780af0152) (w 0x31e61338c789907 0xc1c1828a731005 0x4cc08d4a739906 0x29cc643c0af190b))))) (q (q (q (q (w 0x87c1fa895a9913 0x20841a8882d0a9a 0x59c0c18829150e 0xc1440f88310532) (w 0x3ac04080830e9e 0x29cc057804f0092 0x5541828c831912 0x250c07589f292b7)) (q (w 0x256c1848c831913 0x3ac413800a92b7 0x320c182895b1386 0x29cc05782b9056e) (w 0x20c45dd882c92b7 0x256c18287731052 0x60c1a4848d02ce 0x122c24380810532))) (q (q (w 0x2ec4e180bb0106 0x60c0284a739286 0x27e2645ca871907 0x89455f49f99656) (w 0x87c5d68a4c991b 0x20cc41682fb09b2 0x10cc411882f1062 0x47c14d8a870862)) (q (w 0x2ec4e1804f022e 0x29cc4a580490e9e 0x171c4194bad8f2a 0xf6434d88d30bde) (w 0x1d3c40f860307ea 0x20b4418848d105e 0x214243848b0692 0xa6c0c182990496)))) (q (q (q (w 0x12402780bb0076 0x4bc5d64c8f9296 0x29cc4e18117191e 0x29ce4a183050176) (w 0x18545d6c6d502c9 0x32461c883d4991f 0x24f2649c0df1875 0x272408c4a7394e6)) (q (w 0x3ac61d4c9594e6 0x325e024800c9877 0x325c08d80bb1929 0x271a64aca731876) (w 0x4d43a64c998176 0x32644e18c95060e 0x326610082e4992b 0x121a64dc2470532))) (q (q (w 0xc1c3a6427184e2 0x2dc08e80491936 0x32565398c9501d6 0x5242188a17153d) (w 0xaf250bc1c901de 0x2dc4ad8271048e 0xb7a54fca730292 0x2140e18a2b0606)) (q (w 0x2a7e5398149153e 0x272264dc0bb1385 0x2a7c08680eb1386 0x2dc4e349c994e6) (w 0xad254fc94b023a 0x52445d8c9d860e 0x38454f81110402 0x271a4e4ca731392)))))))) (q (q (q (q (q (q (q (w 0x2a7e61d8c9b1876 0x271a4e4ca731392 0xc1c40549c79936 0xaf464588ba993f) (w 0x4740278c9500a6 0x271c05b8a7301d6 0x2141724c9592b6 0x27244e380eb192a)) (q (w 0x109c1a349c794e6 0x2df61848b7c9393 0x66c4fc812d1915 0x91c45d8271023a) (w 0x2ec64d80eb1876 0x32045158b7c84e3 0x22ec0cd88e1048e 0x238413880bb01d6))) (q (q (w 0x9c64ad8a73138e 0x23824fcca0f0b65 0x9c613889c71936 0x106e301841b07b5) (w 0x22924e3ca7710b1 0x171c3b14a738b8e 0x171c43d4c818ece 0x325660a82de9917)) (q (w 0x32861c9838d082d 0x253a5c8c1c91721 0xc1c3c94ca3860e 0x329e0e4857e994b) (w 0x2da25cac5c51729 0x206a654c33f0a56 0x299450a4cab860e 0xcec19e84ee995b)))) (q (q (q (w 0x101c2048346995f 0x9741d7871e8813 0x17e42cf81d90326 0x31ea38fc5a10bf6) (w 0x1682658c159039e 0x32d610a8cb38a9a 0x2cfe2798391167d 0x133265bc391097d)) (q (w 0x185c29b4cb981d2 0x2c562c18b148c2f 0x237265dc1b70ad5 0x190a1c3c38706f6) (w 0x5640e28cbd8abe 0x150c0d28206997f 0x193c0fd4cc182fe 0x165624a85948c9f))) (q (q (w 0xf9a329c6530c19 0x1341f34cc38742 0x3645cf4cc5880a 0x256c0674b9f861a) (w 0x20c424a8772998f 0x206424a87709993 0x33361c1855e9997 0x333e3b684950d95)) (q (w 0x31b605a8c6d0969 0x334619e83410815 0x121a669c0ed028d 0x25c42fd4cd58106) (w 0x335e28c85c292e3 0xa5c148807d04a5 0x996117826499b3 0x336e0d2819f040d))))) (q (q (q (q (w 0x270a66ec0b7185d 0x2ec4a58cdf81d6 0xcec1d388c099c3 0x27f605a89fc99c7) (w 0x474672c0eb028d 0x33a6183880899cf 0x2cba01ec4610079 0x20c57c4b2f88fe)) (q (w 0x33ae02689f295f3 0x22fa62fc0bb18bd 0x2c0a548bf81da 0x2ff62788bfc99db) (w 0xdfa1aac38106a9 0x51462b437f825a 0x23be4fa88ee98af 0x1c4a20fc32f083d))) (q (q (w 0x13cc4fd47138a4e 0x1cf6091873c93f7 0x199a60cc1231831 0x3b465646678612) (w 0x28de19d8a36995b 0x290233ec5250cf9 0x13c44a34a4189e6 0x23ee29188fa928f)) (q (w 0x1c22232c52508c9 0xc144bb47098612 0x30c61838c3092ef 0x5ca530c30514c1) (w 0xc245d34173827e 0x24e1868092974f 0x2c4a186c4f11725 0x13c44eb4b1389e6)))) (q (q (q (w 0x254e27a895293af 0x2ec25c9c04f1419 0x131c1d34bb1843e 0x11442f185bc874f) (w 0x33c61d08cc499df 0x20cc679c2fb1435 0x293e01d8a4e99eb 0x23da67bc50f0a71)) (q (w 0x14ea47bc5870b0a 0xedc1d14cf986a2 0x33f6134829299f7 0x33fe42e83511141) (w 0x170a680c0df0969 0x92c14c4d038106 0x338c1b44d05816a 0x157a5c9cb9319c7))) (q (q (w 0x11e2683c54306fa 0x180c1a8854d1452 0x22842a688b49a13 0x2d45ec84b49a17) (w 0x3436057811697b3 0x31822adc6e50ab5 0x2d461746e5828e 0x344602489489a1f)) (q (w 0x344e2bc84a50b2d 0x345644e854d1161 0x345e44c854d114d 0x1b2a68cc00b185d) (w 0x152268dc8930016 0x2f6c4e64c7398e6 0x347602786e51a1e 0x472608ca011821)))))) (q (q (q (q (q (w 0x171c4374d1f816a 0xe442b74d2190d6 0x349613882929a47 0x318a693c0b30525) (w 0x10542d74d298492 0x34b62768aa09a57 0xd6248cc9190525 0x171c44b4d2f892e)) (q (w 0x1a92698c893111e 0x2c36589850b8e 0x2c0a64d339a62 0x8ec6764d358a52) (w 0x34e600581469a6f 0x34ee3b183f510b1 0x34f645785c71155 0x34fe3d584d910f9))) (q (q (w 0x35063d484d910f5 0x20226a1c1d50379 0x15342f64ccb9996 0x3c463882de9a8b) (w 0x351e0e48aee98e3 0x3ec044808d005d 0x10bc2dd402f81fa 0x2a0451e8a8a8113)) (q (w 0x35265ea8686947b 0x121c245837b152d 0x352e24a8bfc952f 0x15e26a6c5810b41) (w 0x13420f4cd1303d2 0x2e41494d4f8716 0x354e0c182909aa3 0xa4c14b81811a6d)))) (q (q (q (w 0x355e5a38a4c9aab 0x1ca425e8b950bf9 0x2e5647288e90d86 0x17aa6acc3a116e9) (w 0x356e33e88fb0922 0xa0a6aec0bb1855 0x25c42d84d5f8466 0x31e463d8d3492e3)) (q (w 0x6a45848d5498f3 0x27626b0c1810a86 0x12c3a149d98b06 0xbec1928935024a) (w 0x358e30185010eda 0x27643998679042a 0x26245794d6589a6 0x15b41c58a99151e))) (q (q (w 0x358c1058205035a 0x1dbc33c86e7009e 0x27646b287330e52 0x2a3e2c184d30efe) (w 0x13ac579899517d1 0x2a3c3b484e509da 0x2bca547c77f0f06 0x262438e844f0db6)) (q (w 0x1db26b1c77f132a 0x262c1dc8aa117ee 0x1e126b2cd630efe 0x1e2c1af8b05151e) (w 0x2bcc27084e3068e 0x2a3e3bf8d631aca 0x1dcc0d682e71349 0x26d44a081f90bfe))))) (q (q (q (q (w 0x168438286fd0ca2 0x180c2a68583042e 0x1dbc3a187890f0a 0x1e0401d804f0096) (w 0xe8455b87830f16 0x131e54784d3098e 0x131e26388bf0ed9 0x121624284c307c9)) (q (w 0xee45558c3f152d 0x84c55a4d638efe 0xd1c3c384ed0ed2 0x1db424384550866) (w 0xd740258743187e 0x2a641f283e70ede 0x1dec01e86030efe 0x131c3c484f915e6))) (q (q (w 0x358c61f8a8888ab 0x131c579803d08aa 0x87c4cd44558f16 0x131e301812505f6) (w 0x1e2c3b487890a9a 0x10143c284eb0e86 0x1e0422a83ed132a 0x45a22ac77f151e)) (q (w 0x1314241899b8a02 0x1ddc27a877915aa 0x30fc2444a8f88aa 0x2b542718aa1151e) (w 0x1ddc27a87790efe 0x30fc2434a8f88aa 0x138c3bc8aa1151e 0x11543bb8ad509ea)))) (q (q (q (w 0x2d43b644558efe 0x221c00586cc951f 0x2bce0058148956b 0xa64149826f0336) (w 0x214c0b88806987f 0x35964a180409ac7 0x314a52ac17114a9 0x73c1024c53860a)) (q (w 0x220c0058692839f 0x35a600586a49acf 0x18126b5c38b0ad9 0x5c444f4c5198a2) (w 0x10bc6134d6d9032 0xde41c088b6984f 0x22de1828b3c8703 0x2b5a334c3050cd1))) (q (q (w 0x17b447f85390b8a 0x2b5e469865f151a 0x7da6a6c20b1a99 0x79c1014d6f835a) (w 0x8541924c7998f2 0x8c611882869ae3 0x171430a858d0bf5 0x143428985bd0daa)) (q (w 0xb3c01481be9ae7 0xa4a0dfc305059a 0x31926bac24b18ca 0x16342d04c65982a) (w 0x313620a8c4c9aef 0xe161c2805b003d 0xf5c1a883911131 0x233c4544d7987b2))))))) (q (q (q (q (q (q (w 0x2d665ac88ce9af7 0x2d7265dc5831975 0x1f42434b5d854a 0x27f43724d7d810a) (w 0x2a9e0af8aa69aff 0x341a6c0c3f50fb9 0x72c0fb815902ce 0x17c3aa4d83835a)) (q (w 0x361608f83ed00aa 0x212a6c3ccb510d1 0xec47483d30c12 0x21a42a686670612) (w 0x33ba1e9c5310716 0x361a1e3cc63078e 0xf4e2b383d30df6 0xf1e4108249078d))) (q (q (w 0x46a333cbd90dc9 0x2daa6c4c0af009e 0x2dfa5b5c5c70ba6 0x134c6014b7f85ee) (w 0xfb41b9811f0a16 0x280433c85a5064a 0x300e2468b3d0c0a 0x17441b9858b16a9)) (q (w 0x17b42d285a10b8e 0x19cc33a88d31402 0xdcc33e4b558642 0x17f42fd85a5088a) (w 0x19c433a89b51402 0x25a44ce884a9b17 0xc9408f899d9b12 0x17a415687791b16)))) (q (q (q (w 0xa9415889b10566 0x218441b8c0316aa 0xc822f4c86d0f86 0x2daa46ac5f111aa) (w 0x280447185a10b1a 0x1534339867511a6 0x2dac5008d769807 0x26742a68905167a)) (q (w 0x1de46018325023e 0xa9415889b10566 0x1f0c43085e911aa 0x17a6434886d0a9a) (w 0x20840e481e915dd 0x17a44cec2e705de 0x17a643788670a1a 0x2dac5aa82ad1b15))) (q (q (w 0x6b40fb816b1806 0x160443785790b1a 0x19d446f8a01196a 0x1f0c43088370cde) (w 0x21a42a688670a1a 0x300e2f487ef10da 0x35de08f8bd912d9 0xc94190829b1362)) (q (w 0x27fc4b64c039806 0x26c415987791b13 0x17d42f68d8b8536 0x19d44698a01196a) (w 0x2084436854d0ce6 0x325408b4d8d85de 0xc9c08f80e11b1f 0x1e6c177882105ce))))) (q (q (q (q (w 0x362c6c68d9185f6 0x300c43782ef1042 0x17a43f7886d10d2 0x23565aa88d48bd3) (w 0x47c024893512d9 0x17b439186790646 0x21b43e1886116d6 0x4ec3334b5590de)) (q (w 0xacc3bc89b10536 0x87c3aa8b550277 0x86410e82150fde 0x17a4434886d0a9a) (w 0x2d544ce886e96ab 0x8543f788670a1a 0x2bba2f4c8690bd2 0x15e468981e903da))) (q (q (w 0x2ce46904b558392 0xc243f74c038b8a 0x17a4182882116aa 0xc822f4c50d10ce) (w 0x36464378d8d9b22 0xb3c4b4c0d312d1 0x47c2e285bd044e 0x364e177873b0bf6)) (q (w 0x365641080af1249 0x26c415987791b26 0x26d46c8829b054a 0x1c1437e86790c3e) (w 0x365e437886d0b42 0x3666269848d0a15 0x19ae102861f0cd5 0x212c5408ceb0e66)))) (q (q (q (w 0x366e0f883ef075e 0x212c3918ceb0cd5 0x1a341b983f114b6 0x544113824b1b36) (w 0x17142e985d10b7a 0x7c43e18861106e 0x212c67581ce8cd7 0x366c0af868d07e2)) (q (w 0x5441138085049e 0x174433585bd0b76 0xbbc5f585c50ba6 0x1f0c43088371042) (w 0x7c42c1854d0ac2 0x16f4126896c839f 0x1a32335cbeb0b8a 0x15b42f883ab06e6))) (q (q (w 0x1abc37688d30ba2 0x33ae2c18b3d131a 0x212a6cdc9450b79 0x15b41c583cf198a) (w 0x17142f687190dce 0x5440d68ceb1b36 0x19ac17382f715de 0x1f0c4308837039e)) (q (w 0x8120e7c5830a9a 0xbbc16681ad0092 0x19ac4a288208cd7 0x17b42e285bd044e) (w 0x1c1437f861f11a6 0x160c2a681cf0b3e 0x8743aa813b10de 0x365c105821f0432)))))) (q (q (q (q (q (w 0x21bc2c1886d0a9a 0x26c40db83c68277 0x19e43738d910ada 0x32d41e987050df6) (w 0x143409d87ef042a 0x21b4287886b0a62 0x73e2f4886f0b06 0x8141f381ad1ad5)) (q (w 0x2bc3bc43c7809a 0xf4e14d82b3052e 0x21a2335cbd50e29 0x3bc21b41cf839e) (w 0x33ba662c92f05be 0x2c2c2288cc504ee 0x20846748b390492 0x21ac0e78cc5860a))) (q (q (w 0x73e28685e90a1e 0x17622f4c0250381 0x17b2675c25f0cd6 0x171432a4d6b8562) (w 0x7440d68d129b23 0x30aa6cdc1bf059a 0x36760c18b099612 0x2194467829b1362)) (q (w 0x317c14c4d9f839e 0x8cc40481831b43 0x368e11381cf10ca 0x9546b985571ad5) (w 0x21ac2de8cef0b8a 0x234c6cd82271b46 0x19c433988f5136a 0x21840f88d9f0cde)))) (q (q (q (w 0x1914433850d0f86 0x21a40e785110daa 0x35ae41082ef10da 0x1a326b9cd830af1) (w 0x168c2e88555075e 0x16042fd85ff0b42 0x237c4da8a011ae6 0x35ce33786710cea)) (q (w 0x18540e881cb1a25 0x35cc4678bc1055a 0x20841778d6b0fde 0x14343e18861106e) (w 0x1b54369886710ca 0x21b443481cf0a22 0x35844d885ec9ad7 0x59c2a18d070a96))) (q (q (w 0x15e40d681c703ee 0x73c432850d10c6 0x234c33788df10da 0x2dfc2fd4d838ce6) (w 0x21846c185810422 0x73c28886d50f86 0x2d543f7886d10d2 0x26d428688671ad6)) (q (w 0x360e33a8a010ce2 0x150c17c854b11a9 0xa040b4816716d6 0x16f440489b1044e) (w 0x20dc2e28d211806 0x73c43287c310c2 0x35ac5aa87ef10da 0x2356434850d10ce))))) (q (q (q (q (w 0x360e337865b1b06 0x7ea6cfcd8b10d9 0x17b22f4c1f70bd2 0x192c469865f11aa) (w 0x155c68381670bd2 0xbdc17c86150316 0x1fbc6c18d9f0642 0x21846b582c316aa)) (q (w 0x219c432850d0f86 0x73c28886d50c8a 0x12e22f4c86d10d2 0x2c2c49288d58c02) (w 0x34044b649259a52 0x6b40af8d129ad7 0x89c04282cd049e 0x20222ddc5bd0b76))) (q (q (w 0x5a447f4d6b9ad6 0x360e2de8809044e 0x2dac1568bdd12ad 0x21b410c821d17aa) (w 0x1b543e1886110d2 0x26d42f481cf0a22 0x2f7633988d30ce2 0x21a45aa82150fdd)) (q (w 0x143443385e91b3f 0x20225eecbdd1042 0xbc42a18227127e 0x183c30f817f1b36) (w 0x17b40d681c50e46 0x14342c0859b0af2 0x1b54322886710ca 0x21a43f781cf0a22)))) (q (q (q (w 0x8a440441c584aa 0x152c30f86c71b36 0x7144ab8beb0e66 0x8645ea8b6b055a) (w 0x1f0c43088691782 0x191443388650a1a 0x17a45ee886d05de 0x1fbc0e785110daa)) (q (w 0x71410a8868838b 0x367c41041c58bd2 0x17a4433850d038a 0x17a62d38cd8838b) (w 0xebc22485c715ed 0x2a042fd85a106ea 0x2eb2322c5831516 0x255c2fd8bd50b8e))) (q (q (w 0xbbc43485830c8a 0x73c3e18861106e 0x19d45008671136a 0x21a249fc1c510da) (w 0x73c43088370c8a 0x19d45008671136a 0x323a57bc1c510da 0x17ec5b5c5c70ba6)) (q (w 0x2eb62c18219043a 0x1f0c4308af710d2 0x21b433889b5039e 0x29742d94af7838a) (w 0x1a1c26a844112f6 0x5945c785c7075e 0x15542ab86150daa 0x16ce2c18a8b0b42))))))))) (q (q (q (q (q (q (q (q (w 0xeb422285550d0d 0x171c2b685ef0bda 0x2bbc0b281ad171e 0x8545ea87ef0daa) (w 0x160c2d9820b0632 0xbec17c879b10d2 0x208457b82e705ee 0x234c500886d127e)) (q (w 0x19d43738a0f136a 0x20dc33786710ce6 0x7140e787c310c2 0x1c1430f8d92927f) (w 0x20dc2fd86451a42 0xbbc0e7850d10c2 0xacc3bc82a50b06 0x24fc46781c510da))) (q (q (w 0x59c61a87ee8c8b 0x16842a585430d8e 0x1ccc39886511402 0x143446789b10c8a) (w 0x160c49f81cf10ca 0x30741014645838a 0x2f5436a4a5d9a0e 0x314c47f81650452)) (q (w 0x59c0c188091362 0x2eb43998b4b14ba 0x82c10a87ef10da 0x1f0c43088690c8a) (w 0x15840e788650a1a 0x191641082ef038a 0x19144368d8b0641 0x5646b04a5d927e)))) (q (q (q (w 0x344257bc1831a0e 0x150c0b382850136 0x20244d88beb0a96 0x2dac3998b4b15ee) (w 0x8645d687ef0eaa 0x297410a821f043a 0x218c43088690b06 0x73c432850d0f86)) (q (w 0x29760e2864510da 0x34845b585571b2d 0x21b428687c310c2 0x160c0e78a5d05f2) (w 0x30424d4bad838a 0x59c40486b9050a 0x155c2a186c70c2a 0x17b4222854b0aaa))) (q (q (w 0x1f0c430831b0bde 0x234c0e788650a1a 0x20dc2d985f90dfe 0x21b416187c310c2) (w 0xc9c4348bad0b06 0x14344328af71362 0xbe417d879b10c6 0x191452e82e705ee)) (q (w 0x196c49f81cf038a 0xd7c56d449b941e 0x13ac27684e5068e 0x152c24685410a16) (w 0x2a2c2d085ef07da 0x1cc43978a0111a6 0x160c43688e90936 0xc9c08f8869175a))))) (q (q (q (q (w 0x14344328af71362 0x297417d879b10c6 0x24fc0e781c50c8a 0x17e41f68d988937) (w 0x1c643948a8b0bde 0xc9c08f849b0df6 0x218c5d68af71362 0x191443688650a1a)) (q (w 0x21a42c181cf127e 0x360c5b5449b838a 0x21842e28d211806 0x1ae60e7850d0f86) (w 0x2da426b83cb09ed 0x185430683790d0e 0x15542ab850b0a82 0x17b424684450a96))) (q (q (w 0x143408f831b0bde 0x1ae42fc84d311d2 0x160c24d87ef0cb6 0x21a42d986ff11a6) (w 0xbec3cd886d0586 0x297417382f705f2 0x21940e28a0f0c8a 0x20dc43087c3039e)) (q (w 0x13dc6c5832689ef 0x13de322893f10da 0x59c0fd803b16e1 0x28042d0854b0a86) (w 0x143446f84f70e62 0x297417d879b10ca 0x21a42c181cf0c8a 0x13de24d87ef038a)))) (q (q (q (w 0x6b426a897b05c1 0x59c1d781f70d0e 0x1c442a185f90ca2 0x152c2aa8b6b0c2a) (w 0x2a2c2d082110b66 0x1fbc27b86fb0e52 0x20dc43485830936 0x219428687c310c2)) (q (w 0xbec3cd886d0586 0x297417382f705f2 0x7160e781c50c8a 0x7dc0fc801102f5) (w 0x126e0248b7082f7 0x85410f87ef0eaa 0x191417d879b10d2 0x5e20e2ca5d038a))) (q (q (w 0x71443744f7802a 0x150c66d8d06838b 0xa9c14f86148b67 0x341c0d48c608c8b) (w 0x2bdc3f746b98a86 0x14344318ce90612 0xc1441081cf10ca 0xb40de41c5838a)) (q (w 0x341c0d48b08839f 0x368249fc6c70306 0xb3429c822702ce 0x6b40e288f5118e) (w 0xa6c6bb4a5d8af2 0x2974337873b0642 0x21b449f88650a9a 0x29765aa8821133a)))))) (q (q (q (q (q (w 0x365c2d08d21170d 0x15344ce8a5d0b02 0x2976436893f10ca 0xe2c26984c910bd) (w 0x2c945c7840d096e 0x1b9c50789b51892 0x348437d86fd0d5e 0x160c09d85a110d6)) (q (w 0x15340e28a5d10ce 0x21bc436893f10ca 0x17142dd8d208277 0x6b417844b79042) (w 0x1604222867d0af2 0x17f42f785550aae 0x234c25b85ed0bf6 0x19c433988f5136a))) (q (q (w 0x267441083210cde 0x20243e1883716aa 0x174458844b790da 0x17ec4ab85a10366) (w 0x26d4500856b178a 0x19bc33886750dce 0x160c17788cf16b2 0xf3c2aa868e8b77)) (q (w 0xb425883ad0ba2 0x2a042fd8a8b0b42 0x26d45008b250ad6 0x19c433a86e711d2) (w 0xeb62c183210cde 0x15ac0d680e105c1 0x73c2b5468f8dce 0x25b20e7c583164a)))) (q (q (q (w 0xa0411382df01ca 0x59c0e786f11696 0x15342ab88650a86 0x1a3c37d85a10a96) (w 0xbdc17d82f90f36 0x16ec41083ad05ce 0x20dc25b88670b06 0x7c40e287c310c2)) (q (w 0x26c4437886d1012 0xdbc232413b8276 0x1aec0b585ed0be2 0x234c35c88650a9a) (w 0x1f0c41b83210ce6 0xf4c0b3886d038a 0x15e40d681f702ce 0x231c46f886d0b02))) (q (q (w 0x255c6b98150839f 0x84433889b50586 0x25b225bc6751402 0x7b425b8821180a) (w 0x6b42bc8d1303a2 0x219435c816703ee 0x20dc33a8a011b0e 0x21b43f787c310c2)) (q (w 0x7ec01d8d84896f 0x168c43286b902ce 0x348235cc86d1b0e 0xacc3bc85fb1b26) (w 0x7bc35c46f18642 0x6b40f485791a26 0x1ccc39880931402 0x237c436827b0de2))))) (q (q (q (q (w 0xa6c19281cf11ea 0x89c48340938642 0x300c492886b0b62 0xacc3bc80931042) (w 0x73c25b83210536 0x1fbc0e288df141e 0x59c630409390da 0x15e40d687ef03ee)) (q (w 0x25fc4b482d0839f 0x6b441081cf0c92 0x47c13d85791b12 0x7be2f385fa839f) (w 0x73c2c084b78b42 0xc8414d82b30ef2 0x19bc37d8729064a 0x363a049c86d0126))) (q (q (w 0x1e6c0e7c0e1025e 0x1ae617d88210c93 0x24c378c2e705de 0x35bc68940938276) (w 0x190c2a1815902ce 0x16941b984648dfb 0x1bf42a585ed0be2 0x7dc0b8816910ca)) (q (w 0x20dc2c08579035a 0x234c40487ef0f86 0x249633a8a010ce6 0x1684432854b0df9) (w 0x19d450089251b0e 0xb9c35c46fd8fde 0x237c37e8d8c8d73 0x17b42fa85a08dfb)))) (q (q (q (w 0x1bf43378d8c924b 0x219c049886d1362 0x15460640938276 0x155443283fb0a86) (w 0x361c1d583cf0a96 0x1a241928a8b0b42 0x1cc40a886791402 0x17ec15682b10e66)) (q (w 0x1f0c4308837075a 0x1e6a1fdc583038a 0x1a2617382fb0d1e 0x20840d88c0307f6) (w 0x23a45928cbb0ad6 0x21b40e288df0dce 0x7bc1d641b18b06 0x91c21c41ef8b06))) (q (q (w 0x25ec6168cb90492 0x1a3421e84d510be 0x300c2fc84d3075e 0xbe40a888210f36) (w 0x7bc17b82ef05f6 0x2a2c2d082110aaa 0x21b40d886fb0e52 0x7143e18861106e)) (q (w 0x24c2c1813b0fde 0xb9c17d86488277 0x16ec35c83ac8363 0x218441b886d1362) (w 0x4ec04981c50f86 0x4ee06f87e48127 0x5ee306863902f5 0x21942a681710a71))))))) (q (q (q (q (q (q (w 0x24e049886e87f7 0x91c45d807b1019 0x110447d443d829a 0x2934324c5fb0bda) (w 0x19c433989b511a6 0x8bc148829b0642 0x34842d785b1044e 0x20dc28b818310d6)) (q (w 0x21bc17781c50f86 0xf445bc884a8523 0xc82347c34907da 0x1c1433c83d387a6) (w 0x14e40b3868f0b4a 0xa44432854d0d76 0x231c0e282ef11d2 0xa46437886d141e))) (q (q (w 0x1bca35cc1830879 0x20340b38ad90226 0x146c2a682490a72 0x231c0e286b910ca) (w 0x219c148882110da 0x348460742918fde 0x1a3c2d246b990d6 0x145c432854d0d76)) (q (w 0x233c33a8a010d72 0x714474886d1362 0x202450788c70126 0x19242fe46fd90de) (w 0x19c433989b511a6 0x8ac16e82e70642 0x34842d785b1044e 0x7143e1883710d6)))) (q (q (q (w 0x6c4190464990de 0x1694382867912af 0x21942a686bb0d1e 0x71447486490a2e) (w 0x21b40e48a0f118e 0x1bf441089b110de 0x1fbc14888090126 0xce2148c8670126)) (q (w 0x1aac2d2884b07e2 0x217c20e88fb1216 0x162c26984af0882 0x26d450085fb0bfa) (w 0x218441b86710cea 0x242219cc40d0f86 0xc84324c29b0566 0x1c4113822f0672))) (q (q (w 0x21ac69085af0b62 0x23a44368a0f038a 0x17f2347c86f05de 0x11941ac85eb088a) (w 0x16942c5836d07a2 0x26d44698a011b0e 0x20dc33886730cea 0x21b42a687c310c2)) (q (w 0x59c0b583d306b3 0x153435d85390032 0xbbc347851710ca 0x21b443788c7038a) (w 0x110453a43d191d2 0x194c11a43d3895e 0x16341e98a4d05ee 0x168c5c685550b16))))) (q (q (q (q (w 0x19c44da80710b4a 0x19d4500867311a6 0xab4158867c846b 0x17b42d0843f06e6) (w 0xebc1e944418bd6 0x11042aa85990bf2 0x26d44698a01046a 0x1c433886730cea)) (q (w 0xc84324886c846b 0x16bc2d88227046a 0x218441b886b1a42 0x21b413d81c50f86) (w 0x8d643788210362 0x12e41ac829b0641 0x14e400c816702d6 0x145c432854d0d76))) (q (q (w 0xf4441081b1046a 0x231c0e288e910da 0xc820b5c86f141e 0x1c411581b10672) (w 0x1ae42d785b11042 0x21bc0e2886b1a42 0x145c1fd407190da 0x23a443689b100e2)) (q (w 0x202450788c7038a 0x219c148809302d6 0xeb4344882080e3 0x1f0c43088370b76) (w 0x5ae4368583038a 0x36520d8c0af1855 0x1de40d887ef1976 0x5ac14d89b10566)))) (q (q (q (w 0x145437381c510da 0x24c03885610a32 0x35ac3cd407190de 0xdcc2f5416b89b6) (w 0x5ac47d86870b4a 0x17ec1d9858d0c2a 0x145c4358d21149a 0x21bc3e18861106e)) (q (w 0x17146ba814c82d7 0x259428584d30bfa 0x6c628d88630b26 0x119433e844511c5) (w 0x6c442583f10d0a 0x15342d285a107da 0xab43bc816b10ca 0x26c41528bc10566))) (q (q (w 0x1f0c430883710da 0x1ca438c86fb0126 0xa6c39d811f05de 0x21bc038866f119e) (w 0xa6c4ff814c82d7 0x255c4d882b30ef2 0x1c4337809310da 0x219c0b5882110de)) (q (w 0x168437881ee8127 0x218441b886f0b06 0x1c439486fb038a 0x462038c09310da) (w 0x12410340938092 0x25b409a893482d7 0x1d5410a87ef0092 0x15aa038c071043e)))))) (q (q (q (q (q (w 0xe8452c41b18dda 0x1c6038886883df 0x8d6038864919d1 0x92440680eb12d9) (w 0x1fbc67483051042 0x25b2148c0710612 0x33a40c18c5f1176 0xc243f783051042)) (q (w 0x146c5aa433980e2 0xc1441082910672 0xa4603883090fde 0x14640c18c5f15b1) (w 0x33a41828821198a 0xce603883090fde 0x31621acc95b120d 0x25c44328227046a))) (q (q (w 0x21ac28a8d21127e 0x21a443683390b06 0x33a43f7829110ce 0x71603881c50612) (w 0x1c211ac20119cd 0x91c4b6429199d2 0xbec3cd80e105be 0xb9c03883051042)) (q (w 0x1c6148886f038a 0x22da0e2c4350b7d 0x1762148c5830362 0x34c08e43398e2a) (w 0xf4610f8748875b 0xfee2e18451086d 0x10de2ff8565097d 0x2e2a220c3fd146d)))) (q (q (q (w 0x23fa25cc34109c6 0xc14465456582ce 0x16ee22185dc8b27 0x164a2eec6390c19) (w 0xc14537459385da 0x194e11986688c93 0x233a344c21512ed 0x6dc51a468f842a)) (q (w 0x144c29e46ab860a 0x1bc632b85108d73 0x14442d885bb0b69 0x183430a86570e2a) (w 0x14442e585b08b77 0x7da37ec6d302a2 0x26c5af4755835e 0xa4a431c0d30f87))) (q (q (w 0x6dc166486f98c6 0xb340368bde920f 0x16d2036c30505a2 0x6a45b249098a1e) (w 0xa560b382949217 0x17b42f884470bb5 0x6dc52189408bb7 0x1ea42e387ac92af)) (q (w 0x25c6152879292d3 0xb924bdc21314ad 0x28ac3d8c2df0f62 0xcac197847a933b) (w 0x28d610d83269363 0xbec3cc4a378542 0x29761a88a509487 0x7241708c1705c9))))) (q (q (q (q (w 0x23a433782be94df 0x291434e8770857f 0x29d615781508d3b 0x26aa57bc2151195) (w 0x27d444749ab82e2 0x7360e682dc9613 0x1c22588c88f1ad1 0x1d32109c2130086)) (q (w 0x22ba5acc765054a 0x21025b2c7a705f6 0x2e1e19788391626 0x1a025c5c29b1a4d) (w 0x19a2327c1710c9e 0x60466c4b8d844e 0x59c14d8296975b 0x33a5eec1fb064e))) (q (q (w 0x24ac5b24097812e 0x2c0064bdf8646 0x291e52388a69807 0x2d72389c3750e25) (w 0x5c467c4c0d842a 0x30761a8853c981f 0x30b642a858310ad 0x216a4b8c9710f55)) (q (w 0x346a61ac807054a 0x1b224a7c94f054a 0xc244e84c598016 0x323e00586a893a3) (w 0x32ee11984150b69 0x40e18081eb0205 0x7ae06d80dd0c21 0x2bca662c19d01a1)))) (q (q (q (w 0x5c467b41df83be 0x20b46a2883099b3 0x6dc4534ce99052 0x33b41fd4cf99062) (w 0x20b40db88a29a4f 0x35a605782969ac3 0x349a625cc4b1059 0x323a005c00b1a6a)) (q (w 0xd4444d4c8f9116 0x300e3ad8c029a4f 0x35ae42e8c2d0bfd 0x12226b7c3a103c9) (w 0x2e40a64d7397f6 0x22bc58788aa9aeb 0xd8c62a8d729aef 0x20cc0db88a89ae7))) (q (q (w 0x2fec30086da9b07 0x341c298836318aa 0x35ce2988d728db7 0x2eb26c2c78f1889) (w 0x160c1854bad82b6 0x1d843b187670e9e 0x14ac2a0430b8ebe 0x35de6bb88ac9b0f)) (q (w 0x8f26c4c3630911 0x160c659423d8156 0x228c69e84769b17 0x160c5394d8d9156) (w 0x364e2c18b4894e7 0x31622bfc1490afd 0x2a0443c4c598f42 0x1445fc89c29b2b)))))))) (q (q (q (q (q (q (q (w 0x366e07684b49b2f 0x1aa42a6830511d5 0x367e34986cb0f72 0x2ec08b8d970235) (w 0x1d94021885a9b2f 0xe9e1dc83a69b43 0x30f2692c0bb1a49 0x2bc5474c3d8162)) (q (w 0x368e095813a951f 0xb42167c305059d 0xc1416642d1860a 0x25061828940859b) (w 0x3242340c4f50d01 0x1f44664c9189e6 0x255e1828956919b 0x33f251bc307146d))) (q (q (w 0x148c2ad4cfd84de 0x6f60a081bc8ab7 0x249a6a1c1411a85 0x14942c74927860a) (w 0x2dae0a28b6a8b1f 0xf4a61fc1e1187d 0xc244bd43d3865e 0x26ae18789aa92f7)) (q (w 0xb4a606c30f1819 0xc3c52a42d3860a 0x13c62788d7894ab 0x2b225aec30716b9) (w 0xc145a24ac98286 0x16b618285ac968b 0xba5a0c4f31681 0xc146af402f8242)))) (q (q (q (w 0x24ae184892a8243 0x241a65bc4f3196d 0x149c5b54907860a 0x193e187864e96d7) (w 0x226a6afc0b50291 0x270a6bcc8ad1b1a 0x1d7a5ecc0bb17b2 0x36360db8d61042e)) (q (w 0x1e52410ccc91041 0x342a664c82309b2 0x21d26d2c8eb161e 0x11e45fe8da786a2) (w 0x36ae1fa86809b53 0x1d9444f8da110b6 0x36b61fa89269b43 0x1e0a4d8c9b1106d))) (q (q (w 0x52a6d7c867092a 0x171c68a4db1848e 0x2416a4db39a16 0x23ac6d28d148013) (w 0x219424a878085ab 0x36d62e3878a9b4b 0x25a26dbc71f0bd9 0x322c2ff85fb09b2)) (q (w 0xb546bb4c8b8bf6 0x35de1fc868c85ab 0x15c2f680c50bd5 0x1c1437f862311a6) (w 0x1b9202bc3f50e92 0x349413880c5848e 0x17b42a68d668c47 0x35da6dccc8f1a66))))) (q (q (q (q (w 0x2a844814d7787ee 0x1c7a6ddc42f152a 0x3cc08b471f8cfa 0x35cc0cf86da9b7b) (w 0x36b236dcb7b1882 0x2f1c1a34d73842e 0x36b626c884c978f 0x18c26dfc1ad0599)) (q (w 0x91c6a84dc1811a 0x37161388bd89b87 0x2702689c1491a25 0xacc5d349c18172) (w 0x2e9e34986a90eda 0x2b626e3c0b51175 0x12d26e4c2491202 0x2e45614dcb825a))) (q (q (w 0xc243fd4dcd848e 0xd2420686169b9f 0x37462a685c70a1e 0x34326e9c1311371) (w 0x210433e4dd581c2 0x2dfc3434dd78fa6 0x376e6a48cb29bb3 0x37760a68d290dc9)) (q (w 0x22ea598c0491661 0x230a480c2471202 0xb9c38448c3918e 0xb9416f8709835a) (w 0xb7c12381489bbf 0x3843644de185c2 0x1e3c2664de381d6 0x191e32383249bcb)))) (q (q (q (w 0x31126f3c0eb0d51 0x317c4e14c458b4e 0x4c43c24de981da 0x19ae33585da9bd7) (w 0x37b60e4824705c9 0x52c6f7c14905c9 0x37ce05a89cc9be3 0x1822571c24b15c5)) (q (w 0x3ac3654df58742 0x37e61a888589bef 0x2e0215fc309057d 0x2e0621d833d089a) (w 0x50e0a181450b69 0x2272484c4151211 0x37e65fe84791bf2 0x28d25c0cb81150d))) (q (q (w 0x4446874a358562 0x2576042895c9bf7 0x2e842df845b0dad 0x11846f44dfd8496) (w 0x340e0408d029bd3 0x258a14ac29b0529 0x4bc08d49638c06 0x23d411389069bff)) (q (w 0xc940b3866f0532 0xbb40db86030c8e 0x22d4047878a8c8f 0x38061d08afe91eb) (w 0x118e23184690c2d 0x1eb2234c2fb17fd 0x17c230bc8331462 0x231c46985371a5e)))))) (q (q (q (q (q (w 0xfdc1fc866f0ce6 0x153410f8a0711b2 0x1c2518c2b30c06 0x13cc4294d2f807a) (w 0x13cc42b4e0390ea 0x13cc3ab4e0590f2 0x271c27985889c0f 0x28465088a3e8b13)) (q (w 0x1e52704c9e3120d 0x1b9267ac60319ea 0x146422885bd0dae 0x382e05a814b016a) (w 0x2b0a706c1250d91 0x13c6174e0f8296 0x2b8c7058e0f1c23 0x23c42d4e0b8a32))) (q (q (w 0x383e27a88530eee 0x1464709cae315bd 0x44c3fc4e0b9c16 0x37d41d08951029a) (w 0x5323fcce0b0882 0x13c6e48d6f18b6 0x1fe63fc8e0b1bea 0x3b425a85010999)) (q (w 0x1fe63fc8adf086a 0x10bc2e18ae30295 0x33d44f18a1a98b7 0x2a545508b4c99eb) (w 0x10bc4fa8c5b0a32 0x26541f247f98ff2 0x23ba5a6c49d0902 0xc82597c49d165e)))) (q (q (q (w 0x19e437d8719124a 0x281a62dc6e1118e 0x34ba6fac54d0566 0x37d2705c7f90176) (w 0x10945424df58c06 0x1b5a212c3fd132a 0x10cc2e146d7893a 0x191c3d54e158496)) (q (w 0x270a323c831114e 0x1fe46978e0b1c2a 0x2e8436b85be9c17 0x1b5e125843317c2) (w 0x1fe46978e0b029a 0x1bec3948db68ff3 0x125c37586e711a6 0x160c2a686f5164a))) (q (q (w 0x27245424db78a1e 0x10345b949c99512 0x1aec62485eb0692 0x1cbc4638a0f11a6) (w 0x1cbe2a6850f0e52 0x2a162118ab90991 0x224c55cc72f171d 0x223c44388971a62)) (q (w 0x17e25b9c8831116 0x223c69888930e5e 0x2ae2397c8970b06 0xacc67a4ab98b8e) (w 0x28045b34cf58c06 0x238c1c58721170a 0x15342c1848d0dea 0x1bd439388f28e43))))) (q (q (q (q (w 0x223c4438d310a1e 0x34c42c1845e8e4f 0x117e2a68887112e 0x238e2c18a211891) (w 0x1c92479c0ed17dd 0x1dda1ddc3410776 0x13d442d4a2189ea 0x1c825c2c86d16cf)) (q (w 0x1b3434986a50b8e 0x1c864c286a90d96 0x1b9414c80af0581 0x55c0a981470296) (w 0x3b46f98de497df 0x118c3a04c4997de 0x160c2fc854d0a1e 0x1b3434986a50b8e))) (q (q (w 0x2614354896d0d96 0x31242808d9a8e83 0x1fe428d8b770e82 0x132a5bbcc4909a6) (w 0x45c3c789c109f6 0x37a44e6811d1386 0x15a265cb770176 0x212c3bc854d1a42)) (q (w 0x87c707886510da 0x4cc09a803b15ce 0x3b46cd811d023e 0x132c57587f9016a) (w 0x2fba02bc4cb15be 0x15c05d8a870862 0x132e69780578996 0x37cc5528d7d1585)))) (q (q (q (w 0x5f463744fb8176 0x121c56182990a0e 0x2ec27d80830102 0x191e32387fe89f7) (w 0x132c05d84fb1385 0xd2447885ec8997 0x2b3424485890a9a 0x296a27dcadb0a0e)) (q (w 0x231c2a6853b1786 0x1e3e33988d30cde 0xa6c25a816709f5 0x2144ae80830532) (w 0x381405d8a871702 0x15c2658adb1c06 0x11f426440578ff2 0x13ee17d899e8997))) (q (q (w 0x1ddc3cc85c70e69 0x13d442c885d10b6 0x47c099812f00e2 0x12545b347358c06) (w 0x1c4510873500e2 0x2e461147358266 0x207c27988228ff3 0x21fc279885c91e3)) (q (w 0x207c26c87f29443 0x2fea5b3c84d0f32 0x29f43b74b779b0e 0x19cc46f88d303f6) (w 0x59c193854b0cde 0xa6414d85410c8e 0xec1f187d10a2a 0xe8421a808512ba))))))) (q (q (q (q (w 0x4cc097813514f6 0x2964490811d023e 0x2d40768d9b1be6 0x15c301807117de) (w 0x29f66cd8bee8c8f 0x191e69786470a02 0x1b4c34881651751 0x2a2c26e8d770cfe)) (q (w 0x1b9c4da8a011ad6 0x19c433a85550ba2 0x2ffc4af899f0cde 0x125417d821f11b2) (w 0x1ddc3cc8ae70566 0x47c099812f026a 0x2bac56d84ad0c06 0x30b45728835109e))) (q (q (w 0x2b7a33fc4f510ba 0x384a348cadb1b36 0xbec5ff88590a2e 0x1ddc3cc82b3092a) (w 0x47c099812f0cfe 0x15c29886030d22 0x216c27a885d15b6 0x191e323807109ea)) (q (w 0x2fdc609814d1881 0x35d41e6469186c6 0x2f944878515029a 0xd8c34884a11542) (w 0x191c02b853118aa 0x213e2188a68879b 0x257e23e8515121d 0x2ec55289c11385)))) (w 0x1d5a5d4c6471bd2 0x1fc25e1c4f307ea 0x5fdc7ed09e6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,1338782651207984607975840436797446),(5,73450656238788712510881960),(6,9799073808),(23,3166841946425577600608726120151796729356886022),(24,703177750965524787600633831443),(30,14630510679),(31,981834202763419673),(32,95663820357678),(43,15436537951),(54,52174511276858908223245567086349860904),(56,1753174),(68,1099011914909573335),(71,299615645461923308780518637593),(73,96218006110353),(75,4381525416582647063610353536647314),(98,102816686727347),(99,693282995252667918627511648273),(115,1094495670428213395),(123,111838699131638170830815314),(129,544750745893543643508466991252),(131,8117414157133615882380),(132,133604085973038),(133,1094503917571113162),(144,11437499272096421175318),(157,87971467567251),(158,1196067),(161,203417369329699),(163,1368210),(164,1400978),(165,1466514),(166,1859730),(168,14905419600110310195234),(169,1384594),(170,1417362),(171,1482898),(178,194621209362531),(181,96768768655505),(185,2089335797133173826439968242941962),(187,10846928735012546469894),(188,10847144907794660253702),(189,3367551376800435427685103380448792050972033058),(194,100067236446375),(195,8634067138824441004186),(196,126456052383911),(203,127243279689435022388150280),(211,109963579097225),(216,1914089222441812010),(222,247605539200129040543652315146),(223,777516413555760094553181634604),(224,10994736881380184383498),(226,1099011914439475347),(229,102266259734699),(230,8633923006042299809964),(231,12617998493),(239,1026919682966642856),(242,1058470170803519662),(244,129207784317098),(245,122407096840672632358789126),(247,1058466873409659027),(264,13577348635934796931113),(265,2914855805465093472273),(280,93694038682141518159069203),(282,842269349062697110),(283,282280555164959807612756787240),(284,2312442300355490579888528234397714),(286,828762948898070675),(287,100616052613262),(295,837769598330101906),(296,1089971177462849682),(297,1089973376486105234),(306,1072091137112929527678898708500),(310,73450582456316567458594962),(312,14429921343),(326,100949106390483070995275783),(327,828762946816860199),(328,37783101309056862575353898),(330,824256598410469415),(346,1490998),(350,12416630936),(351,423369154452783121),(355,37783396492987540009615416),(358,1414163272303001642),(359,1414163272303001626),(360,1414163272302936090),(361,423370803921633306),(362,73148498133946209327890488),(376,11585118260682304167978),(377,599233709292125307270466224332),(389,896341737088615979290546528272),(390,12618090910408166268998),(392,990912328639324365),(394,12765845008632473411666),(412,15053083660431359901748),(422,1728691),(423,37783211930970660580843549),(426,1089990971021205705),(428,100617260572735),(429,12027736550504451858438),(446,127008761258150),(447,113809990795409),(448,1094495120404390089),(450,114910240563337),(451,1094503917571219657),(455,8929264583050610270409),(460,12175256455500821782538),(467,128657693171867),(470,10067492891),(477,8929291605748087439565),(480,1067478470241165512),(483,896331460222980056011221336171),(486,114363102322783),(488,1657386792259280913),(489,247616723276773655335487995922),(509,8966135553199758000274),(511,1026937277300465809),(513,1094475876802961555),(516,125358554357905),(520,15638143153),(523,2028466291749516060052333485178886),(525,227808473316528056540720521230),(526,12470404365078758055954),(527,282280555275775397087943393298),(528,12470512453668838203410),(530,8966144558749409992854),(539,63145347823023719496319548222385512474),(542,8670992134575521915046),(544,1035948325181448397),(552,133605831123122),(554,121506236194840),(559,599233709623725292301102809168),(561,287236849568908836341021352023),(562,2535600817311215543840439949131810),(564,309521584070535899066340212765),(565,309521584070567438007828676663),(567,91277847263391892178780174),(571,13651113095330943262770),(578,66801232180508277658476742),(589,102816082534545),(591,1026940026482163865),(594,129207784546474),(596,8966104026902922125513),(602,100616052621459),(603,7708226811039945284971416212938800),(604,1089991520709894349),(611,37783101295544413486030865),(613,8117553800062038524103),(623,8966176092744169619654),(628,1026942225773822109),(632,827014676888993628745944915982),(635,10847144907794660253719),(637,309521584107429387213759315997),(648,194620672491619),(649,194621209395299),(650,16242262243),(652,15705358563),(653,16242229475),(654,16443482301),(681,13208413748962376736809),(684,13282160193960348811304),(685,297137347494716228791800496162),(686,7302553858654636807934968194465862),(687,15638003880),(690,1396207701826396210),(696,15975443351874511831069),(703,129207784521874),(708,8929206029652008542303),(711,277331515939597768003812868140),(712,2515288693821595256373964144181282),(713,423370803787333661),(714,36574286111353832382849049),(715,15906472108),(726,7708172398800109287982643586490397),(729,1040455770481934478),(731,134706080940236),(733,4125806661722910743014263376384913609589063714),(740,13872496542212319518776),(743,16617114724944771795730637837180223498),(748,13724918087124272185396),(749,931043344219167655751412285492),(750,10884029392041627942946),(751,3468402267056396288026),(752,16443654356),(753,16443408564),(756,6863017558368784269427),(763,11806425148020893351977),(768,14161338519),(770,28991799358),(771,14351864145614343323654),(772,1035945575932575886),(773,14499438098204019736582),(774,14315123789751604543522),(775,963869287847886934),(776,14942159955973048975366),(777,15089733908562725388294),(778,15089887040847405711394),(779,460560847296346835834538033178),(780,846817485871673477529476980806),(781,3023169),(782,23287545918),(783,3547451),(784,2535581007247571375893920432644156),(785,118210050842687),(787,3514653),(788,3547421),(789,3318049),(790,14499591230488700059682),(791,2150183021712667094620374800023562),(792,126034796609696959604080660),(793,14315123807345938333762),(794,14499591248083033849922),(795,10335928353),(796,3186983),(798,262474119589653374185372729350),(799,1765463286772056142),(800,3186987),(801,8560329705972183711912),(802,123617129618052973334986786),(803,14362796127),(804,11585073225236054728730),(806,3468267134875634810894),(807,2089320948200596116642836349575182),(808,3547439),(809,4243174508307478405146),(810,134156727894067),(811,3187043),(812,3187015),(813,3383607),(815,3449143),(818,309521584070549409864685453341),(819,12349530272),(820,423371354281492506),(821,511805285337479961771746383858466466177058),(822,1196099),(828,3547457),(829,3219795),(830,2535581007851665260734022372622370),(831,579420623517691055749278195799),(832,12322888959833724805134),(833,129207784677578),(834,4237577169922119083631047376055497164075794466),(835,15052993570294320398402),(836,4612194976866287083552),(837,1878064824006098994),(838,14942313105852063088706),(839,11806479219253901197359),(840,127008090284239),(841,15436234854),(843,13577366650333038239821),(846,12215058489),(847,3514703),(849,36574175471425635465281592),(850,16241541234),(851,3187027),(852,1196144),(853,3948026603128125538351),(855,309521584107542002496432750654),(856,2842967),(857,3449175),(859,11806195462790361382941),(860,108211921663782136048042022),(861,13208413754460270772294),(862,3416411),(865,3514715),(867,1044962122311065775),(868,10470178844),(869,1196152),(870,15704670314),(871,309521584107429387213960642585),(872,122408203798455938494070850),(875,133605092679827),(877,127008761372879),(878,1094503917571096746),(879,2941275),(882,12349530258),(883,3383659),(884,3416427),(886,3481963),(887,8929061901822569136274),(888,213862125977699),(889,1058448728514674830),(890,309521584070648513799190675530),(892,11843372707404541722672),(894,549957784193497929607120731413282958934050),(896,10738647067),(897,12766097270135124099163),(899,128649974456375),(900,6973639401789924311054),(901,3449203),(905,2434178864865653283477311055216692),(907,9003105606939157643476),(910,125359158403281),(911,2329668603827925542803029412029136331589442111276283396130),(912,73148646198858786809700498),(914,8929215044004330766538),(915,40213893523380369419058556848378273880),(917,11806479223652149010464),(918,14315123789751940145186),(919,73148461663806873517482076),(922,1089988771393577055),(923,1053944579131490446),(924,11806479191216354689056),(925,1441220604195110944),(926,34760122461037210118594582),(927,17115737447974693725267195275279278097),(928,73148646198857132977938524),(932,13577312602188029493265),(938,91276187042908412123127846),(950,10201743384),(967,794822490518586642600475164710),(983,31073828172354533782437102365253484558),(984,842272098311438490),(985,125359158263965),(986,12215009334),(988,12483444794),(990,1053945129088696474),(992,13825622094),(993,10335035415),(994,98967590600828),(996,14630928474),(998,1876114),(1000,1053958323832209555),(1002,118210788794518),(1004,8929070911221921120426),(1006,37783101309054662612598832),(1008,4280162592940142247998),(1010,87971266240659),(1017,14020088505352482938909),(1019,10537353366),(1020,8486488680436113793171),(1030,1058448728716075162),(1040,963872585039945786),(1063,990912328974688403),(1073,2214813719),(1079,1094498966547349654),(1115,28454928443),(1116,13429788191944845393964),(1117,842273746773524627),(1118,196819561537571),(1119,14698496147),(1120,113813011112078),(1121,1860096054491144290),(1122,15237573616967099367498),(1123,3383655),(1124,118761685926041),(1125,423372453860212768),(1126,103366643605651),(1127,1441220604195176496),(1128,102816283074587),(1129,3449209),(1130,8966067982160903987351),(1131,3088753),(1132,11806425166162566578193),(1133,102816485294234),(1134,1094503917638443206),(1135,3383599),(1136,12215238719),(1137,2535588437306359771240771785211984),(1138,28723363902),(1139,27716730939),(1140,27716730942),(1141,4464580491881910616120),(1142,8707921672962785788108),(1143,133605831114962),(1144,981897980947456058),(1145,120960977641619),(1146,376371252812591740726368665632),(1147,18777556488058129388781529378379333666),(1148,4464634535077439062072),(1149,2535600816102142132265419658395682),(1150,3481959),(1151,1396182408629731366),(1152,8486344547653704138899),(1153,8486475169637500305608),(1154,36574286196931022201487422),(1155,11585037196439035723823),(1156,111829881547431942942285874),(1157,1040455771153162409),(1158,129207314784410),(1159,1040456873416392902),(1160,1094495670428688586),(1161,8523422700980246069390),(1162,8412692695292820635790),(1163,3023183),(1164,6899911046515800588334),(1165,36574175471425634928410672),(1166,1360113478899384334),(1167,1026938926232289433),(1168,120960977617043),(1169,91277699689437103546294314),(1170,7627097172625338603273428251639856),(1171,309519165923712734181814820878),(1172,1094478076094898346),(1173,1441214006924009504),(1174,3468267139824309649430),(1175,133603280773267),(1176,85769423659067),(1177,931000429492393648415188647990),(1178,10738622606),(1179,2170465435547780508135207559380998),(1180,120408201453614),(1181,113811266068646),(1182,12483739711),(1183,127008761110703),(1184,11142315338119512449038),(1185,12483674175),(1186,16308986035),(1187,27808651550416138681237526),(1188,10067517582),(1189,118209782169742),(1190,2028466290842674116885172300431366),(1191,819754099772031033),(1192,1058470171944542412),(1193,284757342233196325944452268046),(1194,37783101092860987563130918),(1195,32340979549718945017839630),(1196,118211527385238),(1197,12416393279),(1198,116010826260627),(1199,599233709697994210938191503560),(1200,309521583996834513706558095408),(1201,28714202090876157072506906),(1202,125358889861273),(1203,14429659278),(1204,1089956879851757596),(1205,113811198836890),(1206,14362493014),(1207,13651153631026661310546),(1208,100066027577372),(1209,1441184870067208224),(1210,3481935),(1211,563001634427633696),(1212,309519165923780305768411299869),(1213,11806461172968749006865),(1214,3383643),(1215,3416379),(1216,3121499),(1217,129207314784443),(1218,1196156),(1219,102265118744634),(1220,1026942225773895887),(1221,1040449725382910154),(1222,28186492990),(1223,102815075901590),(1224,3481903),(1225,255044362147287244147764895758),(1226,125358554357967),(1227,827013467077824878019646930958),(1228,116561924391058),(1229,14832320662),(1230,842274847090507930),(1231,36574286084318489246892064),(1232,2629943),(1233,45942686296976130216034326),(1234,120409141239978),(1235,15235211415),(1236,1099011913835307155),(1237,3800452647788931833870),(1238,20106865603576428544311360690059599886),(1239,133605831188693),(1240,1540348726613663766),(1241,1040432131183337622),(1242,3416445),(1243,113811266068650),(1244,102815075868819),(1245,133606032556210),(1246,16309330098),(1247,120409073827982),(1248,986407080079843475),(1249,12282151058),(1250,12550627418),(1251,1089984367642452046),(1252,8412683685344585105555),(1253,1062978718233223343),(1254,113811198787734),(1255,1094504467595583658),(1256,2213825487468333629454),(1257,120410952958099),(1258,3383631),(1259,34760011924706101771681818),(1260,14020088508102268911645),(1261,1896072624640409638),(1262,1040432130981970062),(1263,8486484121853924925523),(1264,8929260079443331440723),(1265,10469482555),(1266,4612109390880442679325),(1267,1035930179346415677),(1268,1089973374874959933),(1269,1094503917571219669),(1270,128653330300989),(1271,13208413754460270542886),(1272,299615645461936815731579936785),(1273,11678138414),(1274,16309330130),(1275,118761685950611),(1276,1860050425496617010),(1277,34760417753075723381891134),(1278,102816686727315),(1279,842274297670213779),(1280,3481969),(1281,129206173802669),(1282,15906513068),(1283,34155991687202664580775968),(1284,309521583996834513706558292024),(1285,1058470169796755610),(1286,8634058125027579388046),(1287,3383667),(1288,11843372711803125121074),(1289,86321998798998),(1290,1053962723422486682),(1291,986406528444915883),(1292,1715905546915610656),(1293,37783211921947516931080224),(1294,3121515),(1295,37783101309056862441259068),(1296,119860592869471),(1297,8412701704141611303112),(1298,103366643761203),(1299,87971467542675),(1300,1544801199621603384),(1301,102816753819802),(1302,3121529),(1303,37783396497499936804012088),(1304,1349348909256789893604516292838356022550732806),(1305,2028448957264014187361744988487686),(1306,11806461176816637050897),(1307,1441182120080048145),(1308,102816283836477),(1309,3416435),(1310,37783101309053563100954672),(1311,13651153631026661179442),(1312,284757342233196325944452268058),(1313,927827293534535741),(1314,10201014327),(1315,1053944579064004651),(1316,1035927981598785678),(1317,120960977617083),(1318,14020088512500852293692),(1319,10334953487),(1320,13208332681418425950255),(1321,10738581531),(1322,31435871654542306642878486),(1323,11806461176817576706080),(1324,120960977551507),(1325,13872496541113814548536),(1326,108202661326189092844003375),(1327,284754923200821343185275166746),(1328,563001634427650090),(1329,13651108582383788974135),(1330,116009215410323),(1331,28714202072861757489225750),(1332,990912328639144083),(1333,842269349196808334),(1334,96218677321870),(1335,8670811983992618975386),(1336,6641602578040591900730),(1337,73148645725928042867335277),(1338,122105197386626057571155993),(1339,927808051544481870),(1340,113809252540462),(1341,11678122033),(1342,14698340512),(1343,9664077871),(1344,14020088508102268911676),(1345,113812742348942),(1346,66499000725604620700360911),(1347,1035946125889749142),(1348,118211393167510),(1349,13577366650333239574576),(1350,3449191),(1351,12282159128),(1352,120409074057386),(1353,1026942225773920456),(1354,129207314825421),(1355,8412710711340798935190),(1356,114363102478511),(1357,14026981518),(1358,120410617782426),(1359,118210050654271),(1360,125358889951436),(1361,981900729727025307),(1362,14563885206),(1363,12416557208),(1364,1026938926232289430),(1365,1026942225236975816),(1366,8966176092744169717970),(1367,125359158419656),(1368,13872496542762007986201),(1369,113643639274792352479641625),(1370,1053941280395296874),(1371,14832320654),(1372,532352000289206517292780544092),(1373,1657386792527724561),(1374,120407261913235),(1375,96768768688274),(1376,126456253759655),(1377,1035928531555958934),(1378,1035928531287408787),(1379,125908712800351),(1380,2028404386284037923462673126735878),(1381,8634058125577939419334),(1382,119860592836703),(1383,119860593049695),(1384,981900731069194335),(1385,981897980679020598),(1386,981897978665754648),(1387,1042418959786412277014991396902),(1388,1094477526070509718),(1389,119861130412127),(1390,125908444364895),(1391,117661569794143),(1392,1094477526070542490),(1393,1094498968963309715),(1394,1053959974374162527),(1395,963883579619401744),(1396,963883581632667694),(1397,117661569515615),(1398,8412526042313250930856),(1399,846779546095444138),(1400,846779546095444141),(1401,1026919682631098536),(1402,423372453860278304),(1403,4169387533112218869792),(1404,133055739748507),(1405,10335953038),(1406,1094495120471548054),(1407,8412701699742960402574),(1408,1094498968963555482),(1409,12550611091),(1410,1058466322915647686),(1411,1044962122311000233),(1412,15369650290),(1413,1094498968359362743),(1414,133056142303399),(1415,37783396492988639521259576),(1416,1089970077414260850),(1417,3948017612972844769342),(1418,37783101309060161110409278),(1419,1099011915513651410),(1420,8634067138824709456076),(1421,11806479191216153165853),(1422,120409141239986),(1423,1914091971287842864),(1424,7505387856700126030729720984199195),(1425,8670992143371883397274),(1426,13356005721448725102666),(1427,62871485144761566481203340),(1428,515043509127709532471063355532),(1429,1040449725517127830),(1430,27918057534),(1431,8966135553199959629975),(1432,96217536315537),(1433,113809722359953),(1434,1657391190910009385),(1435,1094478076094898330),(1436,1099011914909311159),(1437,113812004118673),(1438,28454928446),(1439,3948013103325701980174),(1440,3357663246472329019406),(1441,1396146674501828630),(1442,423371354281426970),(1443,25569247294),(1444,4612208495364099768382),(1445,3547447),(1446,8412692696942088110231),(1447,544757697290793403921059741836),(1448,66498742218954119836795020),(1449,1914087023150121030),(1450,129207784399023),(1451,8486470664938361307336),(1452,100065222270992),(1453,36573474423075646063656985),(1454,544987235649716256),(1455,10335993889),(1456,3514711),(1457,10537353358),(1458,10469900349),(1459,940900323914954319882678534222),(1460,8560329705974331457736),(1461,37783396502000237560561704),(1462,113809990828177),(1463,10336018582),(1464,12550643854),(1465,8929278100447434563676),(1466,8486466158589753508040),(1467,127008761389254),(1468,114363102445743),(1469,1044962122311327951),(1470,810743601982406719),(1471,15089999657227509891106),(1472,73148498570861901555875986),(1473,113810192154769),(1474,117661569581151),(1475,8634058061797673951294),(1476,1058466323519676623),(1477,968374537145229369),(1478,806196014372839450),(1479,114852565094406983399596124),(1480,8670987648019868377263),(1481,70730646931632093517963406),(1482,4929066278123741773621262914387994),(1483,100616992120878),(1484,73450951463264433928257740),(1485,10738647055),(1486,145657470096019569166547312004427082432546),(1487,28413151371721600143843357),(1488,133603012305043),(1489,100615380738099),(1490,1094478076094660755),(1491,69518843095631657204834336),(1492,14698340447),(1493,8412701696994047139994),(1494,8929264565456276480169),(1495,1040428282691272873),(1496,37783101309053011734274065),(1497,1094504467595583690),(1498,972895730301067417),(1499,12322848430735546228806),(1500,1040445877025063113),(1501,36574175471422335722242073),(1502,916177787583101432530488442964),(1503,1022640630961644136171813126228),(1504,11806479223655571611689),(1505,8043428996612488831055),(1506,1630361895557636173),(1507,69823878770938177635631308),(1508,120409073909910),(1509,16443408573),(1510,73450951463264434129682638),(1511,1089975025887764626),(1512,8929066404872709161106),(1513,1855517135095595040),(1514,15089945614031377539106),(1515,1090000317138518221),(1516,118209849516192),(1517,101167351947411),(1518,6491118844266153455190125421264910),(1519,11806618802804601774112),(1520,1094493471136735379),(1521,1094495119531794579),(1522,1058460275534569670),(1523,1094493471136465043),(1524,70730683825120790760251596),(1525,37783396497499936803749944),(1526,1094477525197996179),(1527,1499282),(1528,284744949599716521992184397846),(1529,13355924648406880313355),(1530,8929206034604978520210),(1531,1040450275608486035),(1532,1040449725315375251),(1533,981897980142149678),(1534,12618090910408166268950),(1535,309521584070535899066608844832),(1536,4594389093098609053895618868417870948171481122),(1537,810742502202146832),(1538,103366643761299),(1539,8523422699330979070151),(1540,69823878784448976383066262),(1541,16443408553),(1542,4464621024276342235168),(1543,108202698242195238399959087),(1544,1914160141344309296),(1545,118761685827751),(1546,1466519),(1547,103915862720668),(1548,28714165179373609868795926),(1549,28714054498908068703895574),(1550,13208332681419566997542),(1551,8634112156677162000526),(1552,8966135548799832473746),(1554,1094498968963571890),(1555,8966144560948835467414),(1556,37783101309046964621672465),(1557,1040432681274695830),(1558,1053955570891857998),(1559,11745247374),(1560,2029358041783033077782),(1561,1040455772025569454),(1562,113261912113209),(1563,1441184319573041169),(1564,11806425166162566520849),(1565,118210050654355),(1566,14429642776),(1567,8412566578558389280918),(1569,8523413693780991590574),(1570,69520097640890996886749299),(1571,11142342361366476963878),(1573,837748699420827695),(1574,111829918476942290041921591),(1575,129206173646957),(1576,3468267135425726201894),(1577,11437499272096421175334),(1578,125908511481958),(1579,29922832695026112912244742),(1580,810742502202245148),(1581,888878731603387024313650970672),(1582,120410684416142),(1583,12282159190),(1584,12349530278),(1585,133605830893746),(1586,134156727279763),(1587,11142585555746422120490),(1588,102814606057614),(1589,119857036320858),(1590,100616455323795),(1592,986399381686542483),(1593,1040455773099507878),(1594,1094503917571063974),(1595,1094503917638443174),(1596,68613513974664914764382374),(1597,101716571013289),(1598,127008760971335),(1599,995415378779332754),(1600,1089950282781990928),(1601,8523323604193573470351),(1602,10268885134),(1603,12282175630),(1604,95667914006574),(1605,940907577912458740395236229180),(1606,6457135138404014637200),(1607,98967590600816),(1608,12322906976431257542726),(1609,118208238690451),(1610,103366643630231),(1611,96217066496016),(1612,6899884020519520125071),(1613,14429905042),(1614,1491007),(1615,119858981978175),(1616,2028466291749516073564784185065478),(1617,819754099772031039),(1618,100066027626524),(1619,1058470170803527855),(1620,1040457423172321486),(1621,12214829119),(1622,1053962723153674387),(1623,121510666248348),(1624,1053944579802652841),(1625,13577348635934797389872),(1626,13577348635934797389871),(1627,12765628834750780792858),(1628,990912328639144093),(1629,111829881506892948957519927),(1630,8523413685532976595112),(1631,71032915316044996990574763),(1632,1040455770481959054),(1633,1058466322915647630),(1634,65288783422209257534333078),(1635,7969714099905612644415),(1636,8043618171438351753274),(1637,963870386016690230),(1638,15638077608),(1639,83572682334295),(1640,117112015798416),(1641,14698209435),(1642,972895727415115923),(1643,1094503367748239538),(1644,108203104088588605979025455),(1645,128104850071694),(1646,118209245274254),(1647,102816619389078),(1648,118210050842766),(1649,70730646931632093518160014),(1650,12550725787),(1651,102815545606286),(1652,13872987473606244515896),(1653,2434178864865948503441732438204450),(1654,1026919683100868776),(1655,133605830852786),(1656,1058466322848276625),(1657,37783211921947516662448157),(1658,3772914461354864234992746438590489),(1659,13208386729564038815782),(1660,1053944575439527979),(1661,119860794867915),(1662,103916131229846),(1663,1035941172315086919),(1664,100616052646035),(1665,133605830647955),(1666,133602945056915),(1667,127008760987814),(1668,2454451367623817491130021256298518),(1669,126452159619177),(1670,100616052621465),(1671,100617059229838),(1672,11745280145),(1673,129207784276114),(1674,1089997561312190569),(1675,1053968764226060393),(1676,8412526041763293757582),(1677,98967590600824),(1678,113811803005103),(1679,100615649910926),(1681,13355924648408021327914),(1682,118209782366271),(1683,1035889492785487943),(1684,1094498966815842487),(1685,13651113095330339184727),(1686,1026942225639727261),(1687,14631485535),(1688,16242221173),(1689,1089970077414260853),(1690,124806650757288),(1691,8412557571359201657000),(1692,1026919682631073959),(1693,8929151952371149840465),(1694,133049028092016),(1695,981870489063325789),(1696,8929206002164486258781),(1697,247606446115881703097323814922),(1698,13872496542763753201720),(1699,1058449279075877039),(1700,2292159898610742275262896285294626),(1701,103367622207080622914215958),(1702,1657454966879428712),(1703,120410617364555),(1704,968375087236792467),(1705,1040432681274720431),(1706,69823878640316744065187990),(1707,37783396492988639789695036),(1708,71032878391039350506381512),(1709,4192710258614144095408718211193115768867061794),(1710,1040449723772100783),(1711,12282323095),(1712,1053944574902657067),(1713,8486430115490425069607),(1714,102266259095598),(1715,1035926881885814886),(1716,101167352037529),(1717,14020579451587936239676),(1718,1035927977906790439),(1719,8670987648569691291822),(1720,11806425148020893278240),(1721,309519165923708230582120095758),(1723,122407908650548009959440401),(1724,13651680614313188261938),(1725,11806970107764993884208),(1726,118761685672083),(1727,12550865079),(1728,309519165923775795572653817873),(1729,1053944575707963435),(1730,73148498539320759702372502),(1732,1040450275608486038),(1733,111225787635561995961163824),(1734,70729023284802011896602667),(1735,103366643679386),(1736,133605830336563),(1737,37783212016547850399481918),(1738,114855996206814692429742140),(1739,8523364136590689697936),(1740,114359947468889),(1741,120408805474451),(1742,127005942538415),(1743,8486340023707742437432),(1744,827013467077969007503118884911),(1745,10537345171),(1746,8486466127797655748697),(1747,8486484108109022879815),(1748,6937153602757642903437406078885910),(1749,100949475365900790123339790),(1750,8043708226386321326109),(1751,8634040080387332194393),(1752,12550856883),(1753,8929260026118024339561),(1754,684613671666475032),(1755,1393961290849892376354790209204789168790847513),(1756,931004058041005668197806841912),(1757,601709891971126388097375912136),(1758,8043618173639455850642),(1759,1414224295265525810),(1760,1032477053826637493076628840473),(1761,968376736571383955),(1762,118209782218815),(1763,102816619479187),(1764,8966153550553756844182),(1765,824245053807550609),(1766,8486470650642897944723),(1767,11677859903),(1768,522470845250187321020674564199),(1769,102814606057617),(1770,842273746370928793),(1771,4746393366420488496021469271588904),(1772,2535548813854562320350263904632866),(1773,4103501831972760588003893858323376422833782818),(1774,133603213631634),(1775,56523849801454888566390798),(1776,103366643867802),(1777,12550627356),(1779,12550627440),(1780,120410953146523),(1781,88520417738776),(1782,8670811988390866796691),(1783,102816283836562),(1784,12550619282),(1785,932345739924947091),(1786,299615645461923304932227940377),(1787,12550627448),(1788,6937183316948720518830955654995990),(1789,100617059311767),(1790,1094496219580260499),(1791,10537320590),(1792,8670996655768945770638),(1793,1035947774887903327),(1794,119860592771167),(1795,981863889979957264),(1796,11585257898659300130863),(1798,85771705131025),(1799,569514683359304237254332252192),(1800,13892968594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d9a611ce070ea5 0x320c14c4b67985a 0x2ec0418d7d1296 0x4d42838487159e) (w 0xf345d480bb00ae 0x6dc4aa4c418c8e 0x13cc43b88230fe2 0x2c340e584a516ce)) (q (w 0x26d424581670306 0x20c06f8c6d1876 0x17bc55389c30e36 0xa6c24684a31542) (w 0x31045ec850b022e 0x2ec5638e050b12 0x28843238acd00ae 0x2b3a4aac3cd1752))) (q (q (w 0x2ea432389550dae 0x2b4408b46d7879a 0x13e4280848712ab 0x191c5d480bb0dae) (w 0x13cc3ce43cd879a 0x180c36746d78f32 0x60c6368ace8d9f 0x127428284091b2e)) (q (w 0x14165638057079a 0x121c4aa85090799 0x141605d8ba90a0a 0xff462a83631551) (w 0x15c29880bb0a0a 0x242c5d64057879a 0x15e02b8646879b 0x1512282c60317e1)))) (q (q (q (w 0x28642fd454582ce 0x10344fc46478c06 0x2a842f78a950e32 0x103451f49f9891a) (w 0x26c3378487141e 0x142c08f85050646 0x180c11982ef13f2 0x2c62282c2a50b8e)) (q (w 0x284446743118622 0x2a824fcc2a50466 0x117c4454a118736 0x5c460d445f9106) (w 0x37443664a19854a 0x1b2c34986a90d4a 0x296426483e5130a 0x2aa610f89f88993))) (q (q (w 0xd1a568c39d1541 0x27425b3c4a11126 0x1eac3ff82fb1ada 0x2dca4e8c057116a) (w 0xd7428d834712a2 0x134c27c84850d22 0x2e3a242c4e109c6 0x224c4438db9145a)) (q (w 0x5844458897111e 0xd1a516c16302ba 0x10bc4fa8aa10952 0x23bc55586828953) (w 0x11a44504aab935e 0x30a2234c89d0f46 0x204c3a6880307ea 0x2ea640a881b100e))))) (q (q (q (q (w 0x180c69e8b65133d 0x35ca5f8c12f023e 0x1b3400687c10086 0x24e44c287b90d52) (w 0x13ea49cc0ed01de 0x13ee3018a210b12 0x168c2ff8bc31b59 0x306c2c18dd69837)) (q (w 0x87c17d85d10ba6 0x48c5ff4c419846 0x22ac3c288af16ca 0x31be0778d8e9893) (w 0xb9c4f182fb1066 0xfd410f8b1e9907 0xc8c4e38c810cea 0x1d0a58fc603133e))) (q (q (w 0x51c2a14d21824a 0x296c2f884690a96 0x180c191867311a6 0x180c6248c830246) (w 0x1bd2624c4a3091a 0x341c6b38a09079e 0x51c366815502ae 0x1f0435281530d52)) (q (w 0x1454656848d130a 0x282665686ca879f 0xf3c217814d11dd 0xf3e24e8cad1412) (w 0x2d42504c12309f5 0x35ce0198acf01be 0x308c5048d758dae 0x17bc39186791872)))) (q (q (q (w 0x2b5424e848d0b12 0x361e5638aa10946 0x2b3c05b80df1549 0x155c2aa8c410dae) (w 0x234c50085f10bde 0x19c43398675136a 0x2b542468c231872 0x31067028a210946)) (q (w 0x2dc21989a91549 0x48c4cf85c5159e 0x2b54246860305f6 0x38146c38a210946) (w 0x2a846208d750a0e 0x29141e78ac7159a 0x128c02b82b50a0e 0x78c01b43cf893a))) (q (q (w 0x1b2201bc57b0792 0x38c3b6814d1892 0x128c54a890d085e 0x58468941e393a6) (w 0x1a740f18aa10a52 0x141c4e980570946 0x1eac0918a5e83c7 0x3bc07188b11062)) (q (w 0x2a54486842f01a6 0xad40f18b670f12 0x127425180570d3a 0x11f446e41e3879e) (w 0x127424684fb155a 0x128c56a82a9158e 0x380c566805715a6 0x234c2f88a5b0a96)))))) (q (q (q (q (q (w 0x180c0918b1b0ce6 0x128c56a82a9091a 0x2884566805715a6 0x26a62198ace8793) (w 0x123452d8e03155a 0x2b541548ac7093a 0x2b3402b8ad30946 0x30e46b98c229883)) (q (w 0x1b5c62087230cf2 0x141c7028d870792 0x2b3456a8aa10552 0xf3c0f18ad3158e) (w 0x78e24e84a300ae 0x160c1e4c4f310ed 0x78a1e7ce05185a 0xf2442a41e389f2))) (q (q (w 0x15c15282b48793 0x267c5398b1e9883 0x4d408f860305f6 0x168c2e588f69893) (w 0x155c2aa85ef0b92 0x19d450388d31402 0x87c61c83f50ce6 0x212444a876710ba)) (q (w 0x312445988a90fc6 0x4d408f860317e2 0x20b450b82e48b93 0x23fc6298cd3044e) (w 0x84c2a181910ff6 0x143c2b1889b0ab2 0x1a3435386e3177a 0x191c1d9854b0c66)))) (q (q (q (w 0x1d8469e8a4d0bda 0x215c42188891146 0x145425684611156 0x14445de88a48323) (w 0x191c32b86a70b06 0x148c2f2854d0c66 0x171c69d859e8767 0xeca2acc5ed14e6)) (q (w 0x160c2c583b39082 0x6442ac85e50c8e 0x283c4da88d31402 0x19c433986750cb6) (w 0x180c58d82fb0cde 0x23fa0c8c4ad08c2 0x59c34681510456 0x168c2a185850b0e))) (q (q (w 0x28042a58d0b0aae 0x19bc33a8a070cb6 0x217410f8c3907ea 0x212444a88af0ece) (w 0x64445988a90fc6 0x180c2e484970932 0x64628a8135023e 0xbec2b1c5c70c8d)) (q (w 0x1e143c385878b06 0x47c0c887830f16 0xfd437c41918266 0x1e9410f8c390b93) (w 0x1eb43cc87450ed2 0x43426646a78f4e 0x6442178afd021b 0x4bc09981350d4e))))) (q (q (q (q (w 0x310402b850b056a 0x131408b419183c6 0x48c3bf80b11192 0xbec6988a1b023e) (w 0x14bc44b87a10112 0x138427283470a52 0x180c0c884d309c6 0x2a4a0c8c1e31882)) (q (w 0x4cc067850b08ba 0x15c14d869d0162 0x87c2e447fb9126 0x22b43d587651636) (w 0x142c08f812f026a 0x22d43fd8aaf0c06 0x64442d8893114e 0x288c266419183c6))) (q (q (w 0x141441680ef121a 0x32022e4c88b1156 0x191c2f289c707a2 0x179609a811f163e) (w 0x121a01bc39f006d 0xdc4cc410d821a 0x19d450085e50b02 0x310430182fb1636)) (q (w 0x10c409a812f023e 0x1724285810d0846 0x78c0c88057056a 0x243407787948b93) (w 0x1e843d483470a0a 0x4bc02b82b50b92 0x644285810d0846 0x297c419450583c6)))) (q (q (q (w 0xd1c48680d301de 0x141444b88b30f5a 0x47c02b82b51882 0x142c0868423025e) (w 0x43421781e30322 0x1f32282c1e30a16 0x286c08f85c993a6 0x225c3d08d3105f6)) (q (w 0x240a47bc3470c06 0x23dc21789f5155a 0x134c27184e109ca 0x78c62081910a0a) (w 0x19d4608803689c7 0x2c6c10f83f5068e 0x22b43d587650846 0x47c0978135021a))) (q (q (w 0x1fec44986030a16 0x216c4498aaf116a 0xde0f1819109c6 0x21ec33e822b1b81) (w 0x13642ab88390f8e 0x17f42f684970932 0x26d417d858909f6 0x2c6c33988d30ce2)) (q (w 0x15c56982a50c06 0x145c32a41919442 0x380c2f186310457 0x23ec2a68255011a) (w 0x17cc41c87c70bda 0x288456684d909b6 0x59c63b8e02811b 0x144c2af81970aa6))))))) (q (q (q (q (q (q (w 0x19f4369818b0036 0x17c426384991aee 0xa9441a87bf11f6 0x234c10f805715a6) (w 0xf3c70285830a4a 0x2b342e985d10b4e 0x20e43e388fa84ab 0x174c12a84f307a2)) (q (w 0x9567028acd0ba2 0x15341a08b991c05 0x9542fe85ed011a 0x306c2c083cf0322) (w 0x231c4da88d31402 0x19bc33886730cea 0x308c17d8b1b043e 0x4d470286d715aa))) (q (q (w 0x142c08f812f0266 0x15c56982a50c06 0xdc0f18a21159a 0x4240588b30811b) (w 0x49410a8ad51846 0x19e458d83210246 0x180c17d8a810e66 0x2c45988bfa8323)) (q (w 0xc8456a8c23042a 0x286c33c8123024a 0x64454085890e66 0xa9430183c91c0a) (w 0x134c566805715a6 0x2343d986d705f6 0x64601b8ac71442 0x2aac28b89a91205)))) (q (q (q (w 0xdc563808d03c6 0x2be408b41918322 0x2b5412ac0b11192 0x162450d811f0246) (w 0x1ecc36b82fb0322 0xa94510808d09a6 0xdc5698ac7159a 0xde02b860303c6)) (q (w 0x2361a084291631 0x2b9c047c21f011d 0x4cc09a867f0eee 0x64627a8aeb023e) (w 0x2b6c0c88cad15bd 0x8aa0f1c03700e2 0x267c5338e0f0b8a 0xbec0518495043e))) (q (q (w 0x4d43cc877715ce 0x180c08f812f0266 0x2b7a115c2a509ea 0x12ae56d84ab157a) (w 0x89c0518c19103d 0x13342df877701de 0x12ac21484a708ae 0x13d456d8add155e)) (q (w 0x12ae0738ade88af 0x8ac28584570f32 0x1c415a8aeb09ea 0x2b74557805703c6) (w 0x217222bc03715b6 0x115c271c07109ea 0x2e1222bc037170a 0x1dda0f1c03703c6))))) (q (q (q (q (w 0x23cc56f44fb892a 0x115c0f18bd7068e 0xdc56e8adb155e 0x78e5d8875c806f) (w 0x115e09181270e89 0x14160a5815719dd 0x154e50c809b0f1d 0x47c099869d1635)) (q (w 0x21ea2abc0570c06 0x320469e88a51762 0x28ba2f1c9690b8e 0x1e943d185830a9a) (w 0x178c50d82fb16ca 0x3ac60f45f38c06 0x2de42408c2f139a 0x30c232ac057009e))) (q (q (w 0x87c51881750142 0x4cc09a877f0eb6 0x15c407851f023e 0x16f46be86a88143) (w 0x21e426c8a1b0b8a 0x180c3d388af16ca 0x4cc522812f023e 0x1a4428c8057056a)) (q (w 0x78c3d1467f8a0e 0x30ba0f1c8751142 0x24aa3c7c10914f2 0xad40b88a7f0aa6) (w 0x2dc5f3455380ae 0x154c0f188988f8f 0x4d4097811f0cfe 0x15c15a8133148a)))) (q (q (q (w 0x22b233fc5070d22 0x22d445387ab12f2 0x1e3c53f867f10fa 0x4d4097811f0f8e) (w 0x17ca33fc0370a0e 0x22bc43c85f389b2 0x23643a2478f8f4e 0x2fac39182fb0cf2)) (q (w 0x178e2c185e30bda 0x30e45bc88c30cdd 0x1e2c3b388010a1e 0x15342a985e31166) (w 0x21da0f1c78f03c6 0x78c3d288a90be6 0x1d945d888ac83c7 0x21f445a88a70f56))) (q (q (w 0x1a4433f81e30aa7 0x4cc09a8507148a 0xad401b811f025e 0x53428245e380ae) (w 0x2fe455245f38f8e 0xd8c5bb814d016e 0x29144d686ca8cff 0x12c354869314fe)) (q (w 0x42408d84330076 0x146432a8b2f11de 0x1234251849d0cfe 0x15c15a80370be6) (w 0x115c0f1478f8bc6 0x1fee02b82b5054a 0x230e08c83a707cd 0x291402587fb0aa5)))))) (q (q (q (q (q (w 0x1ecc12a84551186 0x178c02b82b50a16 0x1e3c28a80370db6 0x154e690876884ab) (w 0x34f20f1c7fb03c6 0x1fee2f785f11b66 0x23de3b081270f09 0x1e0c3c589610f01)) (q (w 0x1d74185874a9207 0x73c47b89031872 0x78c193832105ce 0x24520f1c60314f6) (w 0xc2e24e811b0902 0x1c6433c86e703c5 0x145436d87fb0e46 0x78e02b82b5148a))) (q (q (w 0x227c3ff81271325 0x12c0f187890eca 0x1954522830b0076 0x1b6c12a848d0946) (w 0xad401b878f0a2a 0x27d20f1c5e300ae 0x1c9a12ac5f308fa 0x2b2c12a8b731b32)) (q (w 0x225c62a888b17d2 0x178c0f183431126 0x33cc3a241e3806e 0x9563018c810ece) (w 0x1204593837f0071 0x128c09a804b07d2 0xdfe05b89c88073 0x13c54c8c2f073a)))) (q (q (q (w 0x1ff42b188008903 0x47c16f8ddf05ce 0x142c6be80eb14f6 0x52401d804b0b02) (w 0xf9c2bb81e50d06 0x1a4428d839d094a 0x15de0aa8d128ac7 0x29ec522856313a1)) (q (w 0x79401d804b1606 0x12041bf839d07ce 0x4bc08f8057056a 0x2dc2438083022e) (w 0x1a442f9851b0aee 0x225c53d86648903 0x1e844398893111e 0x4bc24089cd026a))) (q (q (w 0x121c0418117023e 0x17cc28d8577016e 0x279a2b1c6030d22 0x194419081fb02e2) (w 0x227a2f1c6030cf2 0x211c3c487650e7e 0x1c8c2f78ce90fbe 0x2042df85c50bc6)) (q (w 0x4240a68c3b01be 0x7922f1ca7b11de 0x178c28d85771876 0x12c552834908fa) (w 0x2a645a683e50076 0x12742468ad10616 0x128c522867f0a0e 0xad401b81e30ac6))))) (q (q (q (q (w 0x19e461c430b80ae 0xe452d875b0e46 0x224c3bf8c551116 0x291418581610686) (w 0xad42b1848d0946 0xe601b805703c6 0x108c264839b1331 0x43434885f30862)) (q (w 0xe42408aaf0a16 0x143c5df41e3806e 0x223c6988719088a 0x2dec6dc872f0e4e) (w 0x25444a78089156a 0x224c62a88971116 0x14bc0b083430a56 0x15c0b1852902ba))) (q (q (w 0xf2c256863f0cf6 0x132c1f2430b88c2 0xc2c55781e31422 0x65a01cc0370072) (w 0xf9a00dc01b02da 0x30820cbc4cf021e 0x15c2148b0101de 0xc2e0a98d0683c7)) (q (w 0x1bd435244c9828e 0x261436586cd0d52 0x78c2648693199e 0xe6c1a388f3029a) (w 0x4cc0cb838b0742 0xe4038803d155e 0x53426444cb806e 0x158e21a89208993)))) (q (q (q (w 0x110428c81e3068d 0x2abc2b184c91ab2 0xdc01c8071007a 0x23cc264872083c7) (w 0x78c25c83471712 0xdc55784cb0a16 0x78e01c8071007a 0x273455b86010999)) (q (w 0x341c3218cd3009e 0x1c401e803700ae 0x14ac0ae85290072 0x27d4516444183c6) (w 0x1f3225cc4d30986 0x143c23144cb8ac6 0x132c4478d310e4e 0x220c5ba854d0972))) (q (q (w 0x25444a788870882 0xd0c44988971116 0x58c294815d02c2 0xe4038803d03c6) (w 0x21ea01bc057006e 0x2b3a01cc85909e6 0x12841c781e38f8e 0x1192220c03715b6)) (q (w 0x1efc2f68c1b0036 0x26d44698a01106a 0x19c433986751786 0x2c6c17d84c7043e) (w 0x4d436b8ad51846 0x180c08f812f0266 0x6e2a6805715a6 0xf3a231c4a10be5)))))))) (q (q (q (q (q (q (q (w 0x162428d8a2f0d06 0x142c26983a308c6 0x1104701854d0036 0xdac19d8a211c0a) (w 0x2b6c2508acd1882 0x444544401b806e 0x1204565411187d2 0xcec03884a106ba)) (q (w 0x6c01e8037067e 0xf3e10f8a3c8037 0x22bc5b28d3d0bf9 0x120612a87648883) (w 0x12e617d85c71435 0x24e2263c21f1be9 0xcec0c3810f185e 0x14040868431026a))) (q (q (w 0x5342bb410f8942 0x434218810f030f 0xdc250801b0a02 0xdf455c8d66821b) (w 0x54c35286a902aa 0x1b344c28157028e 0x134c23185150d96 0x142c4e9818713a6)) (q (w 0x6c01b84a1021a 0x43e0c88070821b 0x1c415a822b15d5 0x1e620c8cb8500ae) (w 0x43a115c79b09ea 0x4342718b850322 0x1f02087c10d0e6a 0x23ec2f8419189ea)))) (q (q (q (w 0x19cc4da88d30bfe 0x2c6c2e885d30ce2 0x180c24a8123133e 0x115455e87c088c7) (w 0x20d43df84630997 0xad457584f5054a 0x13941158c8300e2 0x43c5c2805709a6)) (q (w 0x118e00d810d09c6 0x118c03885630321 0x21620c8c10d0036 0x132a231c86b09ea) (w 0x286c038812309ea 0x139411582fb1882 0x43c00d860309a6 0x132e0868b850b8e))) (q (q (w 0x133408b807f0871 0xa94235881f01de 0x132c03882b509ea 0xcf402b819108c6) (w 0x43c5c2801b006e 0x2192086c10d09c6 0xd74088410f9c1e 0x142a088c037021a)) (q (w 0x12842548111090a 0x6c01b833d0676 0x23c3d14111821a 0x47c17d8b650f36) (w 0x4bc17d8745025e 0x87c47a4191826a 0x12163b388a1115e 0x6445338d91133d))))) (q (q (q (q (w 0x47c30180a3092a 0x1db402b82b500e2 0x15c099869d0222 0x14042b184c9029a) (w 0x47c24244a98036 0x1b2a242c1350266 0x158c26484850952 0x6c280811100e2)) (q (w 0xd7c5bc8c328953 0x132e086803700ae 0x11a45f8808f1901 0x180c24a8191133e) (w 0x23e09a812f023e 0x1da20c8c2fb0c8d 0x1e0c3c387850b0e 0x4cc097811f011e))) (q (q (w 0x143c462866e811f 0x227c45388ad0aae 0x121404788b10f56 0xe8425485150996) (w 0x1c428081970716 0x4bc088810d0036 0x23e02b81330d3a 0x45c55885c518c9)) (q (w 0xc9c33988d300e2 0x180c34e845508ae 0x1394047811100ae 0x3b421a84cd14f6) (w 0x6c5bc84cb029a 0xdc1af83e90096 0x2af400d4197821a 0x320c50f4469811e)))) (q (q (q (w 0x1eac45388ad116a 0x134c2728469032e 0x5340768435099a 0x2c141f2850d0716) (w 0x43401b835f0996 0x45a0cbc01b011e 0x131421a80bd817a 0xcf402b851911de)) (q (w 0x6c0478111006e 0x22fc0a643e5832e 0xcec1f283a112a2 0xf96086801b006e) (w 0x1db4242c1270019 0x245453c804b174e 0x142c2b1848d06f6 0x43401b833f067a))) (q (q (w 0xf940cb801b011e 0x65c28c85048953 0x65e2548469030e 0x12a600d85630d95) (w 0x12a41f284690d95 0x2c1428a4197832e 0x6c01b835f0996 0x9521f2c197021a)) (q (w 0x12c22084571872 0x1c6c4618679136a 0x146c3fd89510e46 0xcec038849507ca) (w 0x23c088810d006e 0x6c27284d3032e 0x13c3d787fe84ab 0x20c407781190076)))))) (q (q (q (q (q (w 0x1eac051873d0246 0x21b440c88b1115a 0x43402b869d04aa 0x13940cb808f0222) (w 0x248212ac4550036 0x2c1439080ed14ca 0x954285837b07ca 0x444086801b006e)) (q (w 0x1d0212ac197011e 0x1324269851b12a2 0x9544b284690a16 0x434088808f032e) (w 0xdc19d833f0036 0x202427a88068037 0x13d43bc403780ae 0xf443af408f8eee))) (q (q (w 0x20b44ec8832821b 0x33ca088c7951056 0xfb426341978c06 0x13f400d42558036) (w 0x87c37c8c3886f7 0x2b546118a4507cb 0x6c1f68133026a 0xf92220c05715a6)) (q (w 0x2b6a1f2c01b07da 0x48c0c841e383c6 0x10244fb8ace8323 0x2b6c00d83e51846) (w 0xf946114469958e 0xaa4234849d0812 0x2b4c5638adb0036 0x2554464446980ae)))) (q (q (q (w 0x2b54254c4a30162 0x2b6c510844108d2 0xf261e48e05159a 0x110656d80b7159d) (w 0xf9445382551131 0x180c10f8a071a16 0x2fc34e801b07da 0x142400d446980ae)) (q (w 0x131e55085f2898b 0x132e1e4801b07fa 0x222c3ad82a907c9 0x224c4078887112e) (w 0xf2420280570996 0x30f421244cb8036 0x7c06844258036 0xaec25180b10266))) (q (q (w 0x10940b1815d0efe 0x6c200840500ae 0x11a2212c3c90996 0x12c46db4469824e) (w 0x1d8c640875d1572 0x1d7c3ab87590ece 0x11a43b287470ea2 0x109428a86db080a)) (q (w 0x1aa2258c01b0792 0xff4258888b06fe 0x2d9a258c01b0792 0x123424e8aa108be) (w 0x145436d83fd07da 0x29145d8445f8036 0x1e0c3b887430f0a 0x4cc3b4878b0ef6))))) (q (q (q (q (w 0xf242028057025e 0x12bc47144cb8036 0x1e1c2a685c71572 0x1e2c3c0877b0f06) (w 0x145436d83ed0f12 0xf2421284b10036 0x247c1f08966895f 0xff41bf86a9095e)) (q (w 0x3421bfc3c90036 0xaec00fc01f0162 0xdfc0b1815d0efe 0x109422f84b10996) (w 0x6c200840500ae 0x27c21bfcd2f0792 0x1da21e4c01b07da 0x236419282a305f6))) (q (q (w 0x180c54587050cf2 0x109610f801b07da 0xe042178aaf0621 0x1aa21c0c37f0036) (w 0x117e262837f13a6 0x20ba257cc6f104d 0x12c63b188a51852 0x162c2c184db0765)) (q (w 0x31242f28a4d0aaa 0x47c1bf84ad0ab2 0x4cc09786a705f6 0x10943b243b3826a) (w 0x2ea425883b3114e 0x283c08f801b07da 0x234c33889b50cde 0x155c33a8a010ce6)))) (q (q (q (w 0x4bc02b869d0d4e 0xe921d9c1350266 0x3bc1d2c4cf076e 0xdfc00d84ff0766) (w 0x1e1a1d9c45f08c2 0x10963b188a507ca 0x65c1f285c7114d 0x115c35384250902)) (q (w 0xde448f84550d3a 0x13842728aaf0812 0x6c02b84d3077e 0x65e1c0845f06fe) (w 0x87c1f289f90ee5 0xf9602b82b5001a 0x45c669830b06cd 0xf9405887d512b2))) (q (q (w 0x2aa4415430b8036 0xc2c02b88130ebe 0x6a185cc4106fe 0x30a21d2c37f074a) (w 0x20c43d583e5824a 0x38c18588a70eca 0x102435283a501de 0xc4420684230862)) (q (w 0xdfc00d83ed032e 0x117c1c083b30a2a 0x268c2a28468832f 0x320c48f809b08aa) (w 0xde44ac8767024a 0x2abc20487ad0706 0x13fc1df84e109ca 0x15c40d837f0036))))))) (q (q (q (q (q (q (w 0x49420487668617 0x34c07187ad0c2e 0x8cc18883a50846 0x22cc1bf801b1066) (w 0xc2c02b881b054a 0xe040cb88b50a2a 0x3bc1d2431188be 0x117c1bf830b0622)) (q (w 0x65e0cb83810a2a 0xd0c20581350b91 0xdfc00d8197067e 0xc2e4c4801a832f) (w 0xff41a38aa11509 0xdfc185801b0802 0x3bc60f430b832e 0xf243fa804f0232))) (q (q (w 0x2dec441850f0142 0x222c3ad80891622 0x14ac449880f110e 0x14a40ae852f02c2) (w 0xf2c202830b02c6 0xdfc00d8057032e 0xbec1e7408988c2 0x10245758ae70143)) (q (w 0x8ac5728add09c6 0x6c269808907da 0x65e1bf84e509c2 0x1e82185c88b068d) (w 0x221c3ad88970142 0x139426983ed1312 0x65c200830b080a 0x6c1df837f09c2)))) (q (q (q (w 0x65e235881e8143 0x23420483e515cd 0xfb4152846b08c6 0x2b9401b837f0036) (w 0x13d440f808915ba 0x3bc07180710456 0x2e14050837f074a 0x224271808915d6)) (q (w 0xdfc47986a8811b 0xff4200830b0142 0x20aa185c01b011a 0x534610431188d6) (w 0x15c4ca88f30852 0x186c19043818036 0xa9410f82ef1516 0xe9600d83ed0c06))) (q (q (w 0x221c3ad8827101e 0x2841bf80570702 0xc2c00d808d080a 0xecc44983808767) (w 0xe0604680a106fe 0x23cc00683a50f71 0xece00d8405132a 0xecc3ad83a5104d)) (q (w 0x22921d2c01b080a 0xdfc15283a50622 0x1c4185808d0142 0xe0402b82b50112) (w 0x265447986ca8113 0x23400d80891126 0x2612044c0a106fe 0x22444b899511e6))))) (q (q (q (q (w 0x2841bf808d0036 0xf7454181188113 0x22407784cf07be 0x6c04680a106fe) (w 0x13d415481968113 0x138c0388b8508c6 0x140c0f1408d806e 0xf4c51f40a18036)) (q (w 0x126429284dd141e 0x64467a866f013a 0x48c58d873d1412 0x288401e86030dae) (w 0xe411985890552 0x276478805715a6 0x2ffc20481271845 0x6c301848d093a))) (q (q (w 0x2b4c1548ac715b6 0x34c5a8419180ae 0x49c10f83c312c6 0x6c6118cd10816) (w 0x65e0978e0515aa 0x37c6be8091010d 0x10240c38441084e 0x2740c88355032e)) (q (w 0x2884044801b05de 0x8cc5668ac715b6 0xdec56a80a10072 0xe6478805715a6) (w 0x10bc1cf89f5098d 0x214a048c0891222 0x16f4575851714b6 0x19cc11385c511a6)))) (q (q (q (w 0x48c58d8c190d9e 0x28c27a80890c06 0x2e1424a80370552 0x207c27184ab0456) (w 0xe4048807109ea 0xdec048808f06f6 0x274c0c3409d8072 0x646044801b0a12)) (q (w 0x23601c809d011a 0xe40468191011d 0x237412a810e8073 0xe0c1bc8127043e) (w 0x10241a38aeb15ce 0x2b740478b850852 0x24341bd8091099a 0xe400d80a101de))) (q (q (w 0x30ec567408d8112 0xe400d8adb0a12 0x15c5e78dee8123 0x10240e4805080af) (w 0x2dc03e8add05ca 0x31bc08b811900ae 0x3bc00d84ff09c2 0x84c574409d8112)) (q (w 0x89c17281ad0392 0x1254507884b147e 0xbec2ab899f0cde 0x4bc09a822b15ce) (w 0xaa40448603023e 0xde5c285c7006e 0x31bc08b807f00ad 0x23c2718463006e)))))) (q (q (q (q (q (w 0x274266840d0322 0xe4046809101de 0xe63e38186806f 0x2dc49a83e10911) (w 0x2242818509030e 0xf403880578036 0x29640c3408d806e 0x25442948aaf011f)) (q (w 0xff4044808d0742 0xde00d80370802 0xdc09984a915b5 0x2af40c88ade811b) (w 0xde04680370266 0x23a02bc07100ae 0xe844a885291312 0xdc1fe8057007a))) (q (q (w 0x18f200dc0890036 0x115c2a940378662 0x1dcc0918794807b 0x22600d88e880af) (w 0x2c4a046cd9510ed 0xc1439c408f881a 0x27600d89768123 0x1872050c0d3196d)) (q (w 0x64665b810f8036 0x65e3bd81230f39 0x15b465b82c91501 0x23a437686c30e52) (w 0x160c18288b711ca 0xbbc04641e38036 0xc145c68b948427 0x26bc277422b8036)))) (q (q (q (w 0x9565e68517078a 0x1932115c0d90455 0x35aa185c01b02e2 0xe440f1431185de) (w 0xd5610f875e83c7 0x1f1c35481e30d99 0xc1459689b50622 0x2f1a0f1c01b09a6)) (q (w 0x6c310431193ea 0x78c5a3821286f3 0x78e00d830509a6 0x42a109c2f50455) (w 0x8ae00d8aad0e06 0xa120f1c03903c5 0x32da1bdc2a702da 0x22a21bfca811302))) (q (q (w 0x2cb458986bd0456 0x26121c0c01b112e 0x78e27c81e30f8e 0x23ba1cfc3911649) (w 0xe964548519011e 0x239a1d9c54d07a1 0x14ac32143bf8036 0x326a1e1c52902ba)) (q (w 0x4943ab43c98f8e 0xf4e10a8320879f 0xf7628b83611865 0x21444fa808f110d) (w 0xf7e34e8326811f 0xe7a1f0c01b1195 0x1b9c47783e58a1a 0xde4394840d0817))))) (q (q (q (q (w 0x1e5441682fb0222 0x44640f882b1066 0x2bd2212c01b15e9 0x1db2220c01b0d3a) (w 0x30ec36484558246 0x378c17d898488bf 0x327422082e71b1e 0x2172231cc3b0792)) (q (w 0x118c08844699486 0x13e428084d303c6 0x78c088850108be 0xbec1bf446b89a6) (w 0x378c4c286cd0f82 0x2c0c08b80d31bce 0x35aa1bfc1330162 0x11aa240c01b168e))) (q (q (w 0x78c269811106fe 0xe7c50e89d88223 0x20ac4198795105a 0xdfc231446b903e) (w 0xdfc464845e86ff 0x1274286846b0a02 0x134c088844f135e 0xa942b8411183c6)) (q (w 0x6c49e88030c0a 0x45c21980f286ff 0x1e541bf80bb150e 0x2c41b387d486ff) (w 0x20cc657837f00ae 0x113c5ab436783c6 0x20c4280836686ff 0xd9e088825503c6)))) (q (q (q (w 0x2384302867907bd 0x2ec6e444638036 0x4cc09a8a7f08c6 0xee44e58109023e) (w 0xd9c65784ef078a 0x32bc088825506fe 0x30ec0a4857a88c7 0xd9c27783c50772)) (q (w 0x32bc088825506fe 0xc246b8411188c6 0x2c44e2811686cf 0x2cb2231c1230ef6) (w 0x2344da8501153e 0xbec0f1882309a6 0x6c088887f0f3a 0xc2408f8af688d7))) (q (q (w 0x118c57b44a98036 0x272c08483090952 0x21e427783c50772 0xbec235825506fe) (w 0x44443f88230f3a 0x42600d8caf03c6 0x4463ae81710e99 0xb7c12181c319d9)) (q (w 0x2e46ee424385c2 0x95612481830532 0x5221bfc9450f79 0xee64948b3701ca) (w 0xe7c2fc8b3516d5 0x25f450086ed0e52 0xde425d82f90d82 0x118e00d85830722))))))))) (q (q (q (q (q (q (q (q (w 0x13ac2768d2d0621 0x20c4231840d08d7 0x207c4158833105a 0x12a629884d3104e) (w 0x2cb416f86bd0629 0xc5600d848105ce 0x19bc25e88d10d09 0x2cb447486bd136a)) (q (w 0x1f4c44288a71146 0xc541c08b131082 0x14a42dc87b306d6 0x103427684eb09a6) (w 0x197c2b244ab8036 0x1ecc4c6822706fa 0x214442d8807062a 0xdf218ac01b09a6))) (q (q (w 0x13e43d983611826 0x222c23188928963 0xc541c084b1110e 0xc4420684ab062b) (w 0x134c12a84f9193a 0x95627684eb0a62 0x122405d88e10955 0x34b43d9846b06c2)) (q (w 0xc52188c2550a52 0x13b429884d311c2 0xc44477840d04aa 0x14741dc425589d6) (w 0x12a418882551672 0x1f2212ac10903c6 0x954439846b0866 0xc4c65942558212)))) (q (q (q (w 0x2c4c25d86c11402 0x20a41c8858306f2 0x20ac419882d1062 0xc4600d84d3103e) (w 0x1f4c45384651145 0xdac0c585ff0bfa 0x1ecc67689b51626 0x2cb424083a5170e)) (q (w 0x33bc59c8c9d011e 0xb9c17e82ff0a3a 0x26bc477840d09a6 0xc440e7801b0a32) (w 0x14644d788ef081a 0x23e08481e304aa 0x2ce43948c9f11d1 0x134c173851d011a))) (q (q (w 0x21fc28c81cf0036 0x4240f1808f1046 0x2514172408d84aa 0x2f5434b8686811f) (w 0x17442fa854d1966 0x1a14674882904c2 0x19bc37d87190456 0x2cb447486bd136a)) (q (w 0x209c401893d054a 0x20c440e88250f6e 0x134c00d882d1066 0x1ecc1b584ed09d6) (w 0x42469683c9104e 0x78c40f8827011a 0x8ae070808e8317 0xc8c10582e715dd))))) (q (q (q (q (w 0x724115810884ab 0xc460c5822b811a 0x145c1e183dd1555 0xc561528ad68627) (w 0x4240468d2d0071 0xc5618a898c8073 0x224c2a68171061e 0x222c441880f0fea)) (q (w 0xc4404683130072 0x2f846ee40398036 0xe412489bd1a5a 0x205201cc18b0212) (w 0xc520c5c89b02e2 0x21e443a81710a9a 0x1ecc11583dd0fe2 0x208c439808d0212))) (q (q (w 0x21f44058c9f03c6 0x1f22046c01b0072 0x4244398d2d17c2 0x263201cc039011a) (w 0x6c5ae408d8036 0x78e12a83268213 0x216a115c01b0bbd 0x34b41c74255938e)) (q (w 0x6c23943118f66 0xc5600d84be8627 0x11e21b0c01b0975 0x6c23d43818036) (w 0xe9600d8474871f 0xf5a1dcc01b0981 0x6c1ec43c38036 0xf5600d83d48793)))) (q (q (q (w 0x27921ebc01b07b5 0x6c58743d98036 0xf7600d892c87b7 0xd3a231c01b16b5) (w 0x6c47c434f8036 0x11ae00d86ae88cb 0x2cb2239c01b0c09 0x6c47244758036)) (q (w 0x11ee00d8b3c88f3 0xb4a240c01b0b29 0x6c2d642d38036 0xa3600d828c8953) (w 0x1862255c01b176d 0x6c02044b18036 0x12ee00d89968083 0x2e7a25ec01b14c1))) (q (q (w 0x6c58a44bf8036 0x131600d87e08983 0x2412263c01b0b25 0x6c5a444cb8036) (w 0x13ce00d8d6489c7 0x19a227ac01b1aad 0x6c6c044fd8036 0x140600d88b689ff)) (q (w 0x10da148c01b0521 0x6c35544378036 0x142600d87dc8a0b 0x314228ec01b0d11) (w 0x6c4d545458036 0x155e00d864e8aa7 0x30322acc01b1689 0x6c57b45658036)))))) (q (q (q (q (q (w 0x15de00d86528ae3 0x1a8a16ac01b05a9 0x6c6c945878036 0x164e00d8da88b13) (w 0x23aa2cac01b1b3d 0x6c4d845ad8036 0xafe00d82be8b93 0x246a2efc01b1bf1)) (q (w 0x34c1dc401b8036 0x179610280408bc7 0x20bc4f480d912ad 0x2d841c045f38f52) (w 0x181610380408c07 0x13c61c884f110cd 0xf22188c4e50621 0x367402046178692))) (q (q (w 0x18661b383230536 0x1ea230dc4d31501 0x87c3b1461d85f6 0x63e0c781f68c43) (w 0x2caa31ec2ab14e9 0x1cec45c463f8862 0x6542ad4647836e 0x5ea327c5a10c9b)) (q (w 0x19445ee418f831e 0x37c35246538cf2 0xba41904655822e 0x6d43088151053a) (w 0x7e40b4816f035e 0xc1c33c865103f6 0x16e02d80cc8ccb 0xc52334c0a90d49)))) (q (q (q (w 0x19e4600467581ae 0xc1417784730112 0x38433481168cff 0x2114446867f105e) (w 0xdac45984d30fb6 0x4943d487b31156 0x1d8c458811f111e 0x195633486548cff)) (q (w 0xc840fd8295102d 0x11cc33c86510cca 0x1ff44a1882f042a 0x19407580810076) (w 0x1a9408d81171662 0x1f6c422888d0cd2 0x19fc32a87a905f6 0x19ba14ac8b3023e))) (q (q (w 0x1a0e190867f8112 0x1a9214ac2951155 0xb9c17d87a9020e 0x41e459867f0642) (w 0x205c14d811f0ccd 0x3272344c8b1054a 0x1a8e08f895b0cce 0x47c3518689020d)) (q (w 0x19a408d4689852a 0x16608f868900b2 0x17cc0e5857b1149 0x2cc46e9803b0ffa) (w 0x21ec33486a50236 0xcc01a83bd0e4a 0x25942518295023e 0x205a01ac4a7111e))))) (q (q (q (q (w 0x41c15284a78cce 0xd403186a30196 0x47c28588b100b2 0x26d423a4035852a) (w 0xbec4a18c8b00b3 0x2cc43d486a501d6 0x22c432a8669022e 0xd41dd85811166)) (q (w 0x142c251888f12ca 0x16a01ac11f052a 0x1a9408d811700ea 0x47c01a85030cd2) (w 0x1a9403d8b30806b 0xc5c45582150082 0x8540208093006a 0x47c4558035062e))) (q (q (w 0x16e6d186a4806b 0xd43b181250f52 0x20bc17381ce806b 0x19fc45988cf0642) (w 0x20bc24d87fc80c7 0x1a9203ac3050612 0x8540208049126a 0x22c445582b300c6)) (q (w 0x48c3d48075023e 0xd43c381270ec6 0x18e1848570806b 0x94a03ac1b705a5) (w 0xf8203bc26b00ee 0xbec1b340cb85ce 0x94e03187fc820f 0x9ae4ad89ff0dc9)))) (q (q (q (w 0x285214ac12f131d 0x186a18bc0f100fe 0x91c0a3449b85ce 0xc0a2b8c2970526) (w 0x36c417245f389ca 0x3bc6f081e10c37 0x1a260c185488cab 0x3272351c3910835)) (q (w 0x105411546a79b8a 0x1abe20a83b88d57 0x20b2367c2dd1059 0x3bc3de46d78466) (w 0x290401d83ac8dcf 0x20408e43ad92a6 0x1bd605a80511586 0xe3a37cc08917a5))) (q (q (w 0x23840204703882a 0x169404486fa8e37 0x84e26c82128e43 0x11d2391c21f0211) (w 0x8cc1ee47259476 0x1cbe5b0838e8e4f 0x11e239ac0590bf5 0x85437c473996c2)) (q (w 0x13c627883c28e7b 0x11ea345c68b08e9 0xe84268473f92ea 0x56c0af82228e83) (w 0x1d2e376847a8e8f 0x151a39ac5830e69 0x8240d2803b0c2e 0x11ea30bc17f175e))))))) (q (q (q (q (q (q (w 0xe6c603474d91fa 0xe6e1ff83e707d2 0x8e2128c08504a1 0xa0414282f700d2) (w 0x86433c8b4b0646 0xffe37c8473043a 0x78a11cc2590471 0x3ac55f41e38392)) (q (w 0xbfc17e8aec8eb3 0x10541c883b885fb 0x1de640588071026 0x312a3c7c0590bfd) (w 0x1ebe0fd81fd1b1a 0x1a1a3d9c9331031 0x20323dfc3f107de 0xbb42ac47cd982a))) (q (q (w 0xabc01747d581b2 0xabe26c82fb0652 0x1f7609282ed07c1 0x11e21a7c5c7069d) (w 0x1f861a886038c06 0x1e3a3fdc21f0139 0x171c271478f85de 0x105e20b8312900f)) (q (w 0xa4a404c50f1135 0x222c69b8c8f04de 0x89c6bc480b82fa 0x19e4191829b0526) (w 0xb9c04684730e16 0x494688876090cb 0x105435148678f4e 0x215c43c835109b2)))) (q (q (q (w 0x2734434803b0caa 0x219c4328623023a 0x22ac28d85791146 0xbfc3d38de715c2) (w 0x226c40581ed03c2 0x379c6f088af0306 0xeb61c883ac8cab 0x195414c82470d51)) (q (w 0x195405a86a88cab 0x1a8e05c86a88cab 0x20c22b7c74b0add 0x204268474b854a) (w 0x21960db856e9017 0x27ba433c1ad0979 0x8cc16948b788da 0xcc42b488409173))) (q (q (w 0x10fc21048bf865a 0x176221fc381071e 0xbbc3c785fb0892 0x28522ecc0890e52) (w 0x1bca078c0f10fa2 0x1f460e482050332 0x1345d7851b1721 0x230e3e881c90442)) (q (w 0xa4a462c54d14a9 0x181211dc2b70476 0x212a302c20b042a 0x216442a88531212) (w 0x854545484b909a 0x1c0e1a887029197 0x23463f089e10749 0x94e01a82531155))))) (q (q (q (q (w 0xf2246cc1c90af1 0xdd432648e187ea 0x66c5158af28c9b 0x2396051838091c7) (w 0x13c4b5807b0235 0x1ffe55987fe91cf 0x1ec2474cb970fcd 0x37841238cfd025e)) (q (w 0x23a408b811d14f2 0x32243f383050fd2 0x1f9e18483070fda 0x20b23f4c04f1a1d) (w 0x1ca44ec8655060a 0x2734069831512fa 0x1fb654c838b0fd2 0x208a474c9c51399))) (q (q (w 0x2734474873719a6 0x23ae687804f060a 0x1fb602785610fda 0x208a475c04f11d5) (w 0x23ac6618d0f11d2 0x1bca474c04f060a 0xac419448eb99ce 0x163c10f867d1062)) (q (w 0x34944d9836906d6 0x1edc40e80f30102 0xed4131844b11d6 0x3ec2fe85ff03ba) (w 0x19e4314872901fa 0x34c18a86c512fa 0x13c1828d0f139a 0xe2c5bc82fb01ea)))) (q (q (q (w 0x3ee09284ad1532 0x1fa44e680eb185d 0x13c18280fb1056 0x23aa07dc7ed11d2) (w 0x3ec3af874f1a1e 0x3ee02783050fda 0x3f602787e91535 0x3b40408d251725)) (q (w 0x13c68789cd185e 0x77404089b283bb 0x13c68789cd185e 0x327407e80fa83bb) (w 0x2a6c47440fb8fce 0x327407d84d90fd2 0x327207dc7e7009e 0x77207ec7e70fd2))) (q (q (w 0x4bc3ca81dd91d6 0xc1407d80fd0236 0x3ee3f38c9d009e 0xc14419804f03b9) (w 0x13c64e80fb1a1e 0x1fa468840fb8fce 0x3ee64e87e701f6 0x32741828cdf103d)) (q (w 0x1f9a07ec11d01f6 0x3ec182881f1932 0x1f0407582470532 0xc1407d881f01fa) (w 0x2d43e040fd993a 0x3ee64e80fb01fa 0x3f61f583b707d1 0xd8c21980b90915)))))) (q (q (q (q (q (w 0x98e075837e83bb 0x26ea1b4c2e70849 0x2b840f088e31a6a 0x9be137819b0492) (w 0xa64149814d01d6 0x34a40a6892f0492 0x23521b5c2490526 0xdac4d38b0b1a52)) (q (w 0xa641378b3686d7 0x22aa137c2490526 0x4c408b43b58e7a 0x472098c0ef0162) (w 0x8546b043b7919a 0x8f615b823c87d7 0x248a15bc0df1b95 0x106c07d444b861e))) (q (q (w 0xeee1e283ba8837 0x311a1e2c3050d6d 0x342407d448b8612 0x117e08f845e8b1f) (w 0x1f72317c1410c5d 0xc143c746b7860a 0x1f760278b928f1f 0x191a3f3c30917bd)) (q (w 0xc24329464783ae 0xabe09182ae8ca7 0x1fb6202804b07cd 0xc2a46ac1c90409) (w 0x724505430b861e 0x23ae0718a1291d3 0x24ac10589b70081 0xf041f348f1864e)))) (q (q (q (w 0x369c42f43c19182 0x21d21f3c4f10792 0x217c3ab88791b56 0x2306021876089e3) (w 0x1092479c73f1b55 0x40c08248f58546 0x1dcc15988308207 0x1d2e3a58802820b)) (q (w 0x23e640a82a51159 0x20ca481c2a50121 0x24164f1879505f6 0x26ca0e2c24d0389) (w 0x143428d85b5044e 0x339437949158b4e 0x24866a088b29237 0xf5a491cd2710ad))) (q (q (w 0x29ec1f049298076 0xa40e9862e925b 0x335a317c2cf059a 0x24be125843303ba) (w 0x24ce2868b5308f5 0x155a3d9cccb0f65 0x229a10bc043042e 0xf0a2abc81314ae)) (q (w 0x143c35d49398722 0x6dc2ac495186a2 0xc8c1b388f892a7 0x11ec376856886cf) (w 0x10fe1a9843e92ab 0x226a4abc3f51575 0x22ac43c88a31212 0x254443a495990d2))))) (q (q (q (q (w 0x217e43e887710be 0x18324b0c2b30ed1 0xa74150872d0eaa 0x8c605282308eab) (w 0xeae1d583b10ad1 0x233a2b4c5171a05 0x14142a2866f04fa 0x9f617781b70112)) (q (w 0x258e415850f1051 0x112a4b2c04f1491 0x71c4714977836e 0x2514406497985ca) (w 0x16b4236828492fb 0x14e428986d50c8a 0x11cc5a5847b11fa 0xabc10d802e88db))) (q (q (w 0xd1a017c4d905f6 0x299210dc9eb070e 0x113406642af81be 0x22346958860819b) (w 0xe1e293852110e2 0x1abc43f83d90f39 0x22cc6c588a48c8b 0x1d7a430c89d1162)) (q (w 0x1be2438c75d1212 0xe740f2498194f6 0x263625e88ae83cb 0x9ba066c4530199) (w 0x2c2c1fd808300fe 0x2f046ad498f8492 0x1041058af09327 0x1f9c19382e7120a)))) (q (q (q (w 0x8542f247e78646 0x241421245e58416 0x268e0598c2a932f 0x340c21a8b0111dd) (w 0xa6c4ae89709353 0x123409980ce9357 0x24143b48b5f133e 0x1e4c65282df0902)) (q (w 0x1eac631886f1796 0x1e403f840d1a06 0x1714219879b085a 0x1e64d580850b7a) (w 0x2d7c48289710849 0xc14125807d1a06 0x1e42e1824d0f2a 0x10b647e850080f3))) (q (q (w 0x26ae2a181a91a0d 0x157a03cc0790d91 0x1e9a0d5c3890356 0x1e621c4c7ab1a8a) (w 0x1243a2404d809a 0x14243c8821f0bca 0x17e22f2c1ad1196 0x1a1c2e88465088a)) (q (w 0x1ca4337832116fe 0x100c36444658112 0x100e14d896112e2 0x155423245f98f56) (w 0x119604486fb0b42 0x17442e983731a91 0x11942ce846b0b5a 0x1e343cf85e50756)))))))) (q (q (q (q (q (q (w 0x22437d87ab0f2e 0x160c23d86ed0ad6 0x22437d85f9166a 0x1e428687ab0b06) (w 0x1d143df804c86e7 0x87c3028bd50f22 0x1e7c2d08cb50b3e 0x1eac2a687970f1a)) (q (w 0x19f42fa85f6809b 0x111c1b785d3009a 0x1e5c3c685871a8a 0x1c6437d866f0f56) (w 0x14e40b384030112 0x15340468a8d0d76 0xdcc3d285170f46 0x1eb403c850d0f56))) (q (q (w 0x378c05a826e809b 0xc143ca8ca50d92 0x28e44cb404d809a 0x1343d34079884a) (w 0x2b605686c8809b 0xdbe17382df1209 0x1e21b9cd251949 0x2e414d84870106)) (q (w 0x335203ccd7d1aa2 0x1094173836f119a 0xdcc03c8971132e 0x265a03cc6c91afa) (w 0x12543b489711606 0x1eac24680790f36 0x2f0433e85fa86df 0x1e5c3c68795120a)))) (q (q (q (w 0x1343d687ab12d2 0xa6c3f38c5886e7 0xdcc45d89ff0336 0x22433787290e56) (w 0x1e9c1b7823d0156 0x1da424784910f5a 0x123403c879b092a 0x2c0c3ca423d8f56)) (q (w 0x12543b4823d060a 0x1eac24680790f36 0x2e2c2f640798d92 0x8bc22288fb0f26) (w 0x13d42fd82270466 0x1eb44b48905147e 0x1e340568487081a 0x1ca438c848d0f2e))) (q (q (w 0x1eac046870b0112 0x1e9c02687a90f2a 0xe2434686fc815b 0x53c156822f0b16) (w 0xdcc5e087350bf6 0x123c3d68969120a 0x1e9c056879b0922 0x19bc38c87290e16)) (q (w 0x1e343cf8089011a 0x1ea43ca87ab0f2e 0x9941b940ad809a 0x224239866f0e52) (w 0x1344b487a90f2a 0x12643d389050f56 0x25843b484970186 0x2b603c87ab015a))))) (q (q (q (q (w 0x1da424a845f00e1 0x1b2203cc0790f56 0x2b605680791606 0x30e190859b0bf5) (w 0x1e40a7c26b1939 0x1e605683050f2a 0xb92056c0b50d91 0x378c12388bb11c6)) (q (w 0x2b42b88aa70d92 0xc143ca87a1194a 0x53e1828795029e 0x316412381c305c9) (w 0x15c415c86c91bc6 0x1ef211dc0ad0476 0x91c4ff88bb12f2 0x1e8411d86c901d6))) (q (q (w 0xf6c3d6423b815a 0x1343d487ab047b 0x8ec4b0814f00f2 0x47c4cb423b8f56) (w 0x8ec056814f022e 0x1e9a11dc7ab12c2 0x26cc132c7a30b0e 0x1eac4b0823b0102)) (q (w 0x2b4364814f00f2 0x26cc14d82648477 0x1e43d5808117b6 0x2dbc36480ad029e) (w 0x1e9a11dc0ad0476 0x2582132c14f0e7a 0x45c08f82650266 0x1b22132c0ad0f56)))) (q (q (q (w 0x1e44132829b17b6 0x1ea43d5823d0476 0x8ee0a78079009a 0x1ea411d89710479) (w 0x53c03c87ab009a 0x1e612b86fc809b 0x53e4b08ab30ed1 0xdec0b688b70b59)) (q (w 0x11cc5a5854d054e 0x8f605b86ca8477 0x2caa12bc0df0d95 0x9960a68433016e) (w 0x9ae4c2851d0d51 0x1240968cdd0235 0xdbe0c18c72854f 0x5321b9c1050651))) (q (q (w 0xdee0c185151a0a 0xdec28b843d105d 0xdee64e83050306 0x1ff428b826313e5) (w 0x98e184837b1286 0x1ff41248d25131d 0x31ca1bdc3091286 0x60c1c4c0fb0796)) (q (w 0x10f61388d5c8807 0xdec222c18318e6 0xf2c2568c9d04c6 0xf2c222426381f6) (w 0x3ac4ce437b81f6 0xe24222c28913e6 0x111e184837b1286 0x111c24bcb971231)))))) (q (q (q (q (w 0x111e184837b1286 0x250c2238271092d 0x2fd2223c30906f6 0x2ec6e18297161a) (w 0xc24222449984e2 0x1c643ff44459286 0xa6411385b5141e 0xa6c4ad876f088a)) (q (w 0x1fbc20a850d092e 0x169c22389430932 0x2e5c1318309095a 0x2acc41844458612) (w 0x105448a8a0f0e32 0xa6c18280710ee6 0x53224bc9a712b6 0x269c24b84999176))) (q (q (w 0x11140c1843d18c2 0x98e64e8263088e 0x52a1bdc51506f5 0x2b8221ec80d1bda) (w 0x10f41bd8ad91abe 0x100a21ec18301c2 0xa544a144038a2e 0x1ee2222c309172e)) (q (w 0x60c21e812f18da 0xc141318c9d088a 0x11160978d0084c7 0x111e49e83050f72) (w 0x24a45b84497852a 0x10541c786b512ea 0xd4436686a50722 0x269c62f8b91131e)))) (q (q (q (w 0xf2c24b809b016a 0x12b4223862301f6 0x8d611a82e4888f 0x111c0978d010d25) (w 0x251a223c263193a 0x195220dc41b149e 0x3ec17d84d906f2 0x14e609a8092892f)) (q (w 0x15722b8c1331a19 0x1b8c3748a8d073e 0xf5c34686990d36 0xeb401d8493092a) (w 0x135426b850f023a 0xe441a884150836 0x339414c43ad81f6 0x1a9420a84968837))) (w 0x317c5c8898f0d9a 0x3ec1e584ad134e 0x111c05680b50c46 0x927))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,1338782651207984607975840436797446),(5,73450656238788712510881960),(6,9799073808),(13,4464621029225822404656),(15,534855084113614949259534344336),(23,3568505813304937789164920678814227481449603078),(24,703177750965524787600633831443),(26,16241279009),(27,32040297801453765893636102),(28,1094496220117393614),(30,85772108693537),(31,981834202763419673),(32,11677450286),(38,1277980),(43,837755302798901281),(44,3121214),(45,133051444306034),(49,62126433886240),(54,52174511276858908223245567086349860904),(56,1753174),(58,481917599077490714),(59,133053390676117),(60,4505254168113135039341533031769144145050140706),(68,3383358),(70,3440702),(71,133603213525146),(72,1441220604195176480),(73,96218006110353),(75,4381525416582647063610353536647314),(78,68723436552224),(80,12765845015779298992207),(86,100615784161308),(94,7896026206651135754386),(97,7708107968795989421022639668297784),(98,102816686727347),(99,693282995252667918627511648273),(101,103908009967648),(102,7859263322892843270280),(115,1094495670428213395),(120,8634062628076712738963),(123,111838699131638170830815314),(125,639039),(126,113813212414094),(129,66497783078335928956305556),(130,102264782405689),(131,11806479219253095694365),(132,66524144861216),(133,1094503917571113162),(134,111229809129352856005836879),(135,2842686),(136,8486322008206566809616),(144,11437499272096421175318),(152,986406528444735633),(157,87971467567251),(158,1196067),(161,203417369329699),(163,1368210),(164,1400978),(165,1466514),(166,1859730),(167,930978063257944152151251673116),(168,14905419600110310195234),(169,1384594),(170,1417362),(171,1482898),(178,194621209362531),(181,96768768655505),(185,2089335797133173826439968242941962),(187,10846928735012546469894),(188,10847144907794660253702),(189,3367551376800435427685103380448792050972033058),(194,100067236446375),(195,1925266),(196,126456052383911),(197,1035927977369919527),(199,3367551376800435435113348226649338853659590690),(200,3948017612972643303450),(203,981870490875019297),(211,109963579097225),(213,1908873),(216,1914089222441812010),(222,247605539200129040543652315146),(223,777516413555760094553181634604),(224,10994736881380184383498),(226,1099011914439549075),(229,102266259734699),(230,8633923006042299809964),(231,12617998493),(238,8966158069548157690003),(239,1026919682966642856),(241,96722736381154319212675104),(242,8670987641972487307438),(244,129207784317098),(245,122407096840672632358789126),(247,1058466873409659027),(264,13577348635934796931113),(265,1094443435035156509),(267,279805581928444819058503049233),(269,8966176092744169758924),(277,414381199000584218),(280,93694961032858202682998803),(282,6899884020519520125078),(283,282280555164959807612756787240),(284,2312442301262406305528384630046738),(285,886401642303803698613202640937),(286,14429642872),(287,100616052613262),(289,73450656103665879947215002),(295,837769598330101906),(296,1089987120515678387),(297,133052584837180),(298,133054732345422),(299,10537361528),(305,127001982361663),(306,1094501718279512271),(309,80268308635680),(310,73450582456316567458594962),(311,1094477526070411414),(312,14429921343),(318,37782879745444551734984751),(326,12322888955985366491143),(327,828762946816860199),(328,4612194984015730008106),(330,12550643862),(339,118209245323409),(343,116009215434899),(346,1490998),(347,100615851237521),(350,12416630936),(351,30789479956497),(355,37783396492987540009615416),(358,1414163272303001642),(359,1414163272303001626),(360,1414163272302936090),(361,32438948806682),(362,8929260026116077764664),(376,11585118260682304167978),(377,599233709292125307270466224332),(382,68915745429563624255717533),(389,463901001343385614),(390,12618090910408166268998),(392,8929264588548503953565),(393,1540279456911474758),(394,1558296054712582170),(395,8634062628076712550547),(412,15053083660431359901748),(422,1728691),(423,37783396492986989851140125),(426,1053921485226065969),(428,100617260572735),(429,12027736550504451858438),(432,1558296054712647754),(435,11806735896395181842464),(436,103908010033184),(437,16308986039),(439,8523413693231168676015),(441,96720928442545886531551264),(444,309519165923766794971811274812),(445,8929278100994103042111),(446,127008761258150),(447,1094503364862263450),(448,1540279456911376406),(450,114910240563337),(451,1666464917665529957),(452,1040455773099180095),(455,1540278906820018198),(460,12175256455500821782538),(461,69823878784447326914224270),(463,109412398870107956041179215),(466,1540279456911474710),(467,128657693171867),(469,1630361895557537869),(470,1717361570478530721170360724664267818513457177),(473,13577348635934461648913),(474,8928737576121562161184),(475,846779544618819726),(476,1558295504352788506),(477,1090001416650145997),(479,3383355),(480,8744783628215493673102),(481,1504246261309063182),(482,1441184320109936669),(483,896331460222980056011221336171),(484,1504246261309030414),(486,8929264587446643253417),(487,981863889644036125),(488,1657386792259280913),(489,11806425148020893351983),(490,1504246261309063238),(491,1504245711217672206),(492,562984041503260701),(493,4612231017210124419128),(494,279253966913945622),(495,11806735945873339318304),(496,34088887386144),(498,109416162059945487457017935),(499,827014676889565655717609332750),(501,1053944570674798635),(509,8966135553199758000274),(511,170160127251569058743862295498633089663008),(513,73450914551752539801772095),(516,125358554357905),(517,8377236869248049215002203036278863),(520,15638143153),(523,465522895143708307142464802077541291606022),(525,842273747578871958),(526,12470404365078758055954),(527,282280555275775397087943393298),(528,12470512453668838203410),(530,34088887451680),(534,2940987),(539,7708172341677700124820318760296474),(542,8523238035801190408255),(543,6937420966373134866862590713282567),(544,819738699226382368),(546,12282208403),(547,788216254841970751),(549,11142297321521979711530),(552,133605831123122),(554,83572681875485),(555,85771570913305),(559,968376734692081697),(561,4464503913093844582425),(562,1393961290351289868872409633420785229786054690),(564,113260167282749),(565,37783396497502685851615294),(566,11053877419088275192193349978912437587221630205986),(567,91277847263391892178780174),(569,3539006),(570,3407934),(571,13651113095330943262770),(572,3506238),(573,3473470),(576,4464634531228745654297),(578,80274012774425),(581,1360149213027319846),(585,56524034363527847920492607),(588,1022419932032581782),(589,14020520895449146466411),(591,1026940026482163865),(594,129207784546474),(595,1089972275631767606),(596,940939013525403965817992208413),(597,1504253408134668358),(599,1031444723808862266),(600,103371275130819516299927622),(602,100616052621459),(603,7708226811039945284971416212938800),(604,309521584070553913464849694749),(605,100953792367898544210264078),(606,68723436568618),(607,3394610777814538248221),(608,4612194984016132833342),(610,522480785270915134),(611,32438814507037),(612,1892498),(613,4464634545523806371902),(623,8966176092744169619654),(625,563013732344234046),(628,1026942225773822109),(632,827013467521006130438660022286),(633,12483674158),(634,4612231017210392854588),(635,10847144907794660253719),(637,7600743172038122463310),(638,32989308665882),(639,37783101309046415067316241),(640,3473467),(642,481918149437308975),(644,4612194984014522073136),(648,194620672491619),(649,194621209395299),(650,16242262243),(652,15705358563),(653,16242229475),(654,563012079788089376),(668,11745312913),(674,279249568330498086),(681,463901001410535438),(683,96722699465110240505495584),(684,32989308600346),(685,297137347494716228791800496162),(687,15638003880),(689,133605428519059),(690,544997681010171936),(692,1094503917570711699),(695,481939041164967978),(696,12282183833),(699,517946946456313882),(703,129207784521874),(707,4464621029226359275576),(708,4612208498113751253054),(711,299615645461891783584133873686),(712,2515288693821595256373964144181282),(713,846820508149126327687409426454),(714,1035930178675212344),(715,15906472108),(726,544992735422562360),(729,1040455770481934478),(731,134706080940236),(733,4125806661722910743014263376384913609589063714),(740,188030850195478),(743,16617114724944771795730637837180223498),(748,921065172587917929112259747892),(749,931043344219167655751412285492),(750,10884029392041627942946),(751,846824135369716858559388114966),(752,16443654356),(753,1558330689328922698),(756,6863017558368784269427),(761,995415926857171116),(768,14161338519),(769,396364600662540310),(770,747675611052884017),(771,14351864145614343323654),(772,1035945575932575886),(773,14499438098204019736582),(774,14315123789751604543522),(775,963869287847886934),(776,14942159955973048975366),(777,15089733908562725388294),(778,15089887040847405711394),(779,100953829121806994521063503),(780,96722588789153246166351904),(781,102816619511962),(782,1089956880120168509),(783,3547451),(784,1089950282312196145),(785,118210050842687),(787,3514653),(788,3547421),(789,3318049),(790,14499591230488700059682),(791,52174349017582079009859655311515041832),(792,126034796609696959604080660),(793,14315123807345938333762),(794,14499591248083033849922),(795,10335928353),(796,3186983),(798,14905419602859089215513),(799,8523382168583599734931),(800,3186987),(801,8560329705972183711912),(802,57493532769263259651661411501174161434),(803,7383589410300383433029353218596896),(804,11585073225236054728730),(806,297137347494756763937762803746),(807,500915584819737903047570367344312033050658),(808,3547439),(809,130872972157180921396854798),(810,102816619552880),(811,3187043),(812,3187015),(813,3383607),(815,3449143),(818,71946493676244855658828510660783128590),(819,12349530272),(820,133051175854194),(821,511805285337479961771746383858466466177058),(822,1196099),(826,12765561280205473161227),(828,3547457),(829,3219795),(830,2535581007851665260734022372622370),(831,2629694),(832,12322888959833724805134),(833,34088887451696),(834,4237577169922119083631047376055497164075794466),(835,15052993570294320398402),(836,1040455772025577647),(837,522480784197009458),(838,14942313105852063088706),(839,11806479219253901197359),(840,127008090284239),(841,15436234854),(843,13577366650333038239821),(846,12215058489),(847,3514703),(849,118209782145136),(850,16241541234),(851,14429716543),(852,1196144),(853,4243165518152533000218),(855,12765664862997775466522),(856,2842967),(857,3449175),(859,32438814482449),(860,108211921663782136048042022),(861,13208413754460270772294),(862,3416411),(865,3514715),(867,1044962122311065775),(868,10470178844),(869,1196152),(870,15704670314),(871,846774597889949754),(872,122408203798455938494070850),(875,837732760126152755),(877,127008761372879),(878,1094503917571096746),(879,2941275),(882,12349530258),(883,1053962721878753454),(884,3416427),(886,3481963),(887,8929061901822569136274),(888,213862125977699),(889,1058448728514674830),(890,8486430116046624153744),(892,34088618950688),(896,10738647067),(897,103367400792108542871592982),(899,128649974456375),(900,6973639401789924311054),(901,3449203),(905,2434178864865653283477311055216692),(907,9003105606939157643476),(909,12215238702),(910,125359158403281),(911,2329668603827925542803029412029136331589442111276283396130),(912,508963937866727472),(913,544997681010049041),(914,3039294),(915,4243030392569445408790),(917,11806479223652149010464),(918,14315123789751940145186),(919,1932092074401251350),(922,4612208498113751007292),(923,1053944579131490446),(924,2809918),(925,1441220604195110944),(926,508940846511808544),(927,2744382),(928,1058466323049865370),(931,12148154542),(932,13577312602188029493265),(933,102266795671609),(934,2940990),(938,64473683330875471024555292341729280034),(940,842269899086971035),(950,10201743384),(956,7018293144695921571928420030791706),(967,68726725247035),(983,747786512751654489700100784142),(984,842272098311438490),(985,931000430673260010152024014902),(986,12215009334),(988,12483444794),(990,1053945129088696474),(991,123314603015258981840576578),(992,13825622094),(993,10335035415),(994,98967590600828),(995,133605160050835),(996,14630928474),(998,1058448728514576535),(1000,1058448728514699406),(1002,50031738830877),(1004,8929070911221921120426),(1006,8634112174271495790767),(1008,3800425643785434152982),(1010,87971266240659),(1012,113811735830679),(1014,13893189777),(1017,14020088505352482938909),(1019,10537353366),(1020,8486488680436113793171),(1021,563012079787966481),(1027,4612231017211466842174),(1028,1035891143730880611),(1029,986403780672512147),(1030,1058448728716075162),(1040,963872585039945786),(1061,7505090787060779112545627602010162),(1063,990912328974688403),(1071,7261682063566961941832633420562511),(1072,111230104682646323789176880),(1073,2214813719),(1074,3948044625223417815087),(1075,94016633266226),(1079,1094498966547349654),(1080,7505070978808051422927532427984912),(1116,517946396431958042),(1117,842273746773524627),(1118,196819561537571),(1119,199027308986435),(1120,648579924294492175),(1121,73148683038287243408384145),(1122,299615645461810701747874029590),(1123,3383655),(1124,118761685926041),(1125,13577366650333239574575),(1126,103366643605651),(1127,1441220604195176496),(1128,6937183316949163213664927292571670),(1129,3449209),(1130,1058448728581857422),(1131,3088753),(1132,1062978719843836079),(1133,102816485294234),(1134,1094503917638443206),(1135,3383599),(1136,12322933991431280402446),(1137,68915671633577930871070874),(1138,12617969311017995788313),(1139,113811198836883),(1140,1058470169796796570),(1141,120407060586646),(1142,8707921672962785788108),(1143,133605831114962),(1144,96721703286890912952025120),(1145,34155954825249060804501518),(1146,279256165937053721),(1147,83572548304929),(1148,12214730809),(1149,2535600816102142132265419658395682),(1150,3481959),(1151,1396182408629731366),(1152,8486344547653704138899),(1153,11806479223651947700256),(1154,12483526717),(1155,11585037196439035723823),(1156,111829881547431942942285874),(1157,1040455771153162409),(1158,129207314784410),(1159,1040456873416392902),(1160,1094495670428688586),(1161,8523422700980246069390),(1162,111834013960417611940257874),(1163,3023183),(1165,1058448728514584718),(1166,1360113478899384334),(1167,1026938926232289433),(1168,1089990967061004381),(1169,1035941171509780551),(1170,7627097172625338603273428251639856),(1171,309519165923712734181814820878),(1172,1504280895925338182),(1173,1441214006924009504),(1174,783705504160907296),(1175,8966171580347039801491),(1176,85769423659067),(1177,1022374296930533438),(1178,10738622606),(1179,2170465435547780508135207559380998),(1180,12322906976431257542670),(1181,113811266068646),(1182,12483739711),(1183,127008761110703),(1184,11142315338119512449038),(1185,12483674175),(1186,16308986035),(1188,10067517582),(1189,118209782169742),(1190,2028466290842674116885172300431366),(1191,819754099772031033),(1192,886401642377635721902182555727),(1193,481918149437284378),(1194,486447590205374526),(1195,1657386792527716369),(1196,916148777717380262761916661810),(1197,12416393279),(1198,116010826260627),(1199,599233709697994210938191503560),(1200,702645112874147868),(1201,8634112156672665083962),(1202,1035941725963935914),(1203,14429659278),(1205,113811198836890),(1206,14362493014),(1207,13651153631026661310546),(1208,100066027577372),(1209,1441184870067208224),(1210,3481935),(1211,91277847448039477437923375),(1213,11806461172968749006865),(1214,1094503914618085530),(1215,3416379),(1216,783705504160874528),(1217,129207314784443),(1218,1196156),(1219,102265118744634),(1220,1026942225773895887),(1221,1040449725382910154),(1222,61576610988074),(1223,8966135553199758074039),(1224,3481903),(1225,34348856766669273864434039286932209923561584230434),(1226,125358554357967),(1228,116561924391058),(1229,14832320662),(1231,36574286084318489246892064),(1232,2629943),(1233,8523364137141049614489),(1234,120409141239978),(1235,15235211415),(1236,133605831172243),(1237,127008761127078),(1241,1040432131183337622),(1242,3416445),(1243,113811266068650),(1244,102815075868819),(1246,16309330098),(1247,120409073827982),(1248,986407080079843475),(1249,12282151058),(1250,12550627418),(1254,113811198787734),(1255,1094504467595583658),(1257,120410952958099),(1258,3383631),(1259,34760011924706101771681818),(1260,14020088508102268911645),(1261,1896072624640409638),(1262,1040432130981970062),(1263,8486484121853924925523),(1267,1035930179346415677),(1268,1089973374874959933),(1270,128653330300989),(1271,13208413754460270542886),(1273,11678138414),(1275,118761685950611),(1277,34760417753075723381891134),(1278,102816686727315),(1280,3481969),(1281,129206173802669),(1282,15906513068),(1283,34155991687202664580775968),(1286,8634058125027579388046),(1290,1053962723422486682),(1298,103366643761203),(1299,87971467542675),(1300,1544801199621603384),(1301,102816753819802),(1305,2028448957264014187361744988487686),(1306,11806461176816637050897),(1307,1441182120080048145),(1309,3416435),(1311,13651153631026661179442),(1314,10201014327),(1315,1053944579064004651),(1317,120960977617083),(1320,13208332681418425950255),(1321,10738581531),(1324,120960977551507),(1325,13872496541113814548536),(1326,108202661326189092844003375),(1329,13651108582383788974135),(1330,116009215410323),(1332,990912328639144083),(1333,842269349196808334),(1334,96218677321870),(1335,8670811983992618975386),(1336,6641602578040591900730),(1339,927808051544481870),(1341,11678122033),(1342,14698340512),(1343,9664077871),(1344,14020088508102268911676),(1347,1035946125889749142),(1350,3449191),(1351,12282159128),(1352,120409074057386),(1354,129207314825421),(1355,8412710711340798935190),(1358,120410617782426),(1360,125358889951436),(1361,981900729727025307),(1362,14563885206),(1363,12416557208),(1366,8966176092744169717970),(1367,125359158419656),(1368,13872496542762007986201),(1369,113643639274792352479641625),(1370,1053941280395296874),(1371,14832320654),(1374,120407261913235),(1376,126456253759655),(1377,1035928531555958934),(1378,1035928531287408787),(1380,2028404386284037923462673126735878),(1388,1094477526070509718),(1393,1094498968963309715),(1401,1026919682631098536),(1404,133055739748507),(1405,10335953038),(1407,8412701699742960402574),(1409,12550611091),(1410,1058466322915647686),(1411,1044962122311000233),(1412,15369650290),(1414,133056142303399),(1417,3948017612972844769342),(1419,1099011915513651410),(1421,11806479191216153165853),(1422,120409141239986),(1424,7505387856700126030729720984199195),(1425,8670992143371883397274),(1426,13356005721448725102666),(1427,62871485144761566481203340),(1428,515043509127709532471063355532),(1432,96217536315537),(1433,113809722359953),(1436,1099011914909311159),(1437,113812004118673),(1439,3948013103325701980174),(1440,3357663246472329019406),(1441,1396146674501828630),(1445,3547447),(1447,544757697290793403921059741836),(1450,129207784399023),(1452,100065222270992),(1455,10335993889),(1456,3514711),(1457,10537353358),(1458,10469900349),(1460,8560329705974331457736),(1462,113809990828177),(1463,10336018582),(1464,12550643854),(1467,127008761389254),(1468,114363102445743),(1470,810743601982406719),(1471,15089999657227509891106),(1472,73148498570861901555875986),(1473,113810192154769),(1479,114852565094406983399596124),(1480,8670987648019868377263),(1483,100616992120878),(1485,10738647055),(1486,145657470096019569166547312004427082432546),(1488,133603012305043),(1489,100615380738099),(1490,1094478076094660755),(1491,69518843095631657204834336),(1493,8412701696994047139994),(1494,8929264565456276480169),(1495,1040428282691272873),(1497,1094504467595583690),(1498,972895730301067417),(1500,1040445877025063113),(1501,36574175471422335722242073),(1504,11806479223655571611689),(1506,1630361895557636173),(1508,120409073909910),(1509,16443408573),(1512,8929066404872709161106),(1514,15089945614031377539106),(1516,118209849516192),(1517,101167351947411),(1521,1094495119531794579),(1522,1058460275534569670),(1526,1094477525197996179),(1527,1499282),(1529,13355924648406880313355),(1531,1040450275608486035),(1534,12618090910408166268950),(1537,810742502202146832),(1538,103366643761299),(1540,69823878784448976383066262),(1541,16443408553),(1543,108202698242195238399959087),(1545,118761685827751),(1546,1466519),(1547,103915862720668),(1550,13208332681419566997542),(1552,8966135548799832473746),(1554,1094498968963571890),(1555,8966144560948835467414),(1557,1040432681274695830),(1558,1053955570891857998),(1559,11745247374),(1561,1040455772025569454),(1562,113261912113209),(1563,1441184319573041169),(1565,118210050654355),(1566,14429642776),(1567,8412566578558389280918),(1569,8523413693780991590574),(1570,69520097640890996886749299),(1573,837748699420827695),(1574,111829918476942290041921591),(1575,129206173646957),(1577,11437499272096421175334),(1579,29922832695026112912244742),(1580,810742502202245148),(1581,888878731603387024313650970672),(1582,120410684416142),(1584,12349530278),(1586,134156727279763),(1587,11142585555746422120490),(1588,102814606057614),(1589,119857036320858),(1590,100616455323795),(1591,120409141239968),(1592,986399381686542483),(1593,1040455773099507878),(1594,1094503917571063974),(1595,1094503917638443174),(1596,68613513974664914764382374),(1597,101716571013289),(1598,127008760971335),(1599,995415378779332754),(1602,10268885134),(1603,12282175630),(1605,940907577912458740395236229180),(1606,6457135138404014637200),(1608,12322906976431257542726),(1609,118208238690451),(1610,103366643630231),(1611,96217066496016),(1613,14429905042),(1614,1491007),(1615,119858981978175),(1616,2028466291749516073564784185065478),(1617,819754099772031039),(1619,1058470170803527855),(1620,1040457423172321486),(1621,12214829119),(1622,1053962723153674387),(1624,1053944579802652841),(1625,13577348635934797389872),(1627,12765628834750780792858),(1628,990912328639144093),(1629,111829881506892948957519927),(1630,8523413685532976595112),(1631,71032915316044996990574763),(1632,1040455770481959054),(1634,65288783422209257534333078),(1635,7969714099905612644415),(1636,8043618171438351753274),(1637,963870386016690230),(1638,15638077608),(1639,83572682334295),(1641,14698209435),(1642,972895727415115923),(1644,108203104088588605979025455),(1645,128104850071694),(1648,118210050842766),(1649,70730646931632093518160014),(1650,12550725787),(1651,102815545606286),(1652,13872987473606244515896),(1653,2434178864865948503441732438204450),(1655,133605830852786),(1656,1058466322848276625),(1659,13208386729564038815782),(1660,1053944575439527979),(1661,119860794867915),(1662,103916131229846),(1663,1035941172315086919),(1664,100616052646035),(1665,133605830647955),(1666,133602945056915),(1667,127008760987814),(1669,126452159619177),(1671,100617059229838),(1672,11745280145),(1674,1089997561312190569),(1675,1053968764226060393),(1676,8412526041763293757582),(1677,98967590600824),(1678,113811803005103),(1679,100615649910926),(1681,13355924648408021327914),(1688,16242221173),(1689,1089970077414260853),(1690,124806650757288),(1692,1026919682631073959),(1693,8929151952371149840465),(1694,133049028092016),(1695,981870489063325789),(1697,247606446115881703097323814922),(1698,13872496542763753201720),(1699,1058449279075877039),(1701,103367622207080622914215958),(1702,1657454966879428712),(1703,120410617364555),(1705,1040432681274720431),(1706,69823878640316744065187990),(1709,4192710258614144095408718211193115768867061794),(1710,1040449723772100783),(1711,12282323095),(1712,1053944574902657067),(1713,8486430115490425069607),(1715,1035926881885814886),(1716,101167352037529),(1718,1035927977906790439),(1719,8670987648569691291822),(1725,11806970107764993884208),(1727,12550865079),(1729,1053944575707963435),(1730,73148498539320759702372502),(1732,1040450275608486038),(1735,103366643679386),(1740,114359947468889),(1741,120408805474451),(1742,127005942538415),(1744,827013467077969007503118884911),(1745,10537345171),(1746,8486466127797655748697),(1749,100949475365900790123339790),(1751,8634040080387332194393),(1752,12550856883),(1754,684613671666475032),(1757,601709891971126388097375912136),(1758,8043618173639455850642),(1759,1414224295265525810),(1761,968376736571383955),(1762,118209782218815),(1763,102816619479187),(1766,8486470650642897944723),(1767,11677859903),(1769,102814606057617),(1770,842273746370928793),(1772,2535548813854562320350263904632866),(1773,4103501831972760588003893858323376422833782818),(1776,103366643867802),(1777,12550627356),(1779,12550627440),(1780,120410953146523),(1781,88520417738776),(1784,12550619282),(1785,932345739924947091),(1787,12550627448),(1789,100617059311767),(1790,1094496219580260499),(1791,10537320590),(1792,8670996655768945770638),(1796,11585257898659300130863),(1798,85771705131025),(1800,13892968594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4438786c306c1 0x1a943668909082a 0x89c123869312da 0xb7c0b18c3e892f) (w 0x2e4424b82e50f62 0xf2c256826f0a36 0x106a2aec62301f6 0x53456c8b91092e)) (q (w 0x12b42ae80eb19ca 0x111c13180fb0796 0x125e26c84930c46 0x1e7c1d685710ed1) (w 0x1ea45c887a50f2e 0xf2c256826f0a36 0x3ec3d186230f36 0x98c24984971bc6))) (q (q (w 0x1d3a1d6cc9d088e 0x35c3084493826a 0x163401782ab02a2 0xc414683290aa2) (w 0xfd410f874912ae 0x4d4099874f0ee6 0x19e431489d51402 0x3ec39987290e62)) (q (w 0xc1440e88250f6e 0x175c0a8402f823e 0x35e2a785510d0e 0x1c1433c863d0651) (w 0x184430980d707a2 0x19d206bc21f01f6 0xc414680d70726 0xfd4313869f0d86)))) (q (q (q (w 0x19dc1b9403181f6 0x1d3c3b9821f0062 0x20943db81350266 0x162c08f8305103a) (w 0xbc2fe85ff0b1a 0x33243ca82631052 0xeb42238905095a 0xc141d6882d060a)) (q (w 0xc60998820805f 0x59c08b8d0501e5 0x20b42c78bbb0136 0x208408282c7105e) (w 0x24142568cc91062 0x37140388351088e 0x98c414893d005e 0xeb4182877301f6))) (q (q (w 0xa3625a87b881af 0x2bc4ad8ba11b79 0x1dc1ac42ab927a 0x1c44eb848d198e) (w 0xc1441780af1b8a 0x35c05782ab0e02 0xbc6e2807106a2 0xeb4414893d1992)) (q (w 0x3ec18284ad088e 0x24044f9402f84c6 0x1de4a183090e36 0xbc1848b970e35) (w 0xbe017826300ee 0x176203bc9170e91 0x2f542d580d78e2a 0x160c178856b097a))))) (q (q (q (q (w 0x11cc30f85010dda 0x98e18282ef0e6a 0x35e1828bd501ad 0x98c2d587130b41) (w 0x2804178856b097a 0x11cc30f85010dda 0xc1417787350892 0xaae2c1878f075e)) (q (w 0xebc15583751739 0x233c28485a10542 0x11cc33c85011402 0xc1417787350892) (w 0x1c2155c5830f1e 0xf54189885b0db6 0x2d8434f85670b52 0xf240078380858f))) (q (q (w 0x1bc1cc841d0c22 0xb1c2da8b250966 0xdc41bb854f113e 0x224442387df0d0e) (w 0x1bb423c8b610d3e 0x112423a8a3b0a02 0x1e3c18282ef0e6a 0x1a5441881bb0b06)) (q (w 0x143c2ad406f8d5a 0x16740378337178a 0x2f543c785010dda 0x544418858301ae) (w 0x224410e87df0432 0x1efc4db885a80df 0x192428a806f0982 0x1040d685a70466)))) (q (q (q (w 0x8541318bd501ae 0x211c3ef82ab0416 0x1124239861f1122 0x1e3c18282ef0e6a) (w 0x1be41888a70b06 0x244141886309f9 0x19e4037829d0452 0xbbc18284731696)) (q (w 0x14e43b2406f9062 0x1e2206bca4701a6 0xf845af81270152 0x8a618281bb8d96) (w 0x8a4131c21f1159 0x20c416480d301ae 0x21ec490819081af 0xa9404883fe8323))) (q (q (w 0x1b1c2a1881702ce 0x8542a58d150ffa 0x22343ed85090982 0x19e445885610a2a) (w 0x1efc42c422988e6 0x1d8c23583c70ba2 0x87c2ce8bd50ffa 0x21143ed820b042a)) (q (w 0xaae1f68583111a 0x107a163cc930d49 0x2c4c2c480d50886 0xb1c3d489210322) (w 0xbc256888d08c2 0x2c4a06ac1351166 0x64601784d5081e 0x34c4688d99196d)))))) (q (q (q (q (q (w 0xec08d81190136 0x594298835107ae 0x21ac0c8868d0da6 0xfc469d813501aa) (w 0xf2c1c8839f07de 0x12b41f6888d108a 0x11e43618b610d3e 0x22cc017847b0dda)) (q (w 0x64600c817881ab 0xb1e0e48c050299 0xf82164c0eb0d49 0xe2c63882e7006a) (w 0x1a7c49c83c310f6 0x216401d88a508f2 0x1a9402780491a76 0xca41738de0866f))) (q (q (w 0x1e1c35081270cf2 0x21ac14d895b0d02 0xdec31189fd113a 0x3ac19b8307102e) (w 0x216435287631a76 0xca601d804f0092 0xcde15984950b1d 0x47402486210651)) (q (w 0xc1c40688171abe 0xb7c17382e504a6 0x1a92129c305105e 0x20bc1838817048e) (w 0x20ba129c253060a 0x22ac12983050592 0xb2615988b084a7 0xd43fe82530769)))) (q (q (q (w 0xb263c382c90653 0xd663fe82151155 0x20bc3d481371ba9 0xf84459873b05f6) (w 0x22c4152881706b2 0x94c044866f0592 0x19aa09bc0350652 0xb2644687db0632)) (q (w 0xac4194c3b10b21 0xb2419385a10b4a 0x22343ed82eb05d2 0x353446c42c984a6) (w 0x1534164882f1a8e 0xb261738561026e 0x2d43c388f5102d 0xb9c01a82530cd2))) (q (q (w 0xd66352807b192a 0xa121b8c20b0139 0x13c09b4373854a 0xdde154828486eb) (w 0x19a46878787102e 0x26c129820702ce 0xd41ba8371026e 0x11cc5a588b31162)) (q (w 0xdc61298359105e 0x22cc1bac0350139 0xdca1bdc359105e 0x2421b9c09b04a6) (w 0x205c05587870566 0x81c0b386a506e6 0x22cc01a837b0416 0x11cc5a580890cde))))) (q (q (q (q (w 0x4dc1298359105e 0x108433d863a8157 0xe942e881791942 0xd2c1a98285018e) (w 0xaa424a8dab1562 0x21ac47083c3102e 0x34ec03280b50f0e 0x1a9433480b70ec6)) (q (w 0x2164055803b0092 0x1c645b08b4b06e2 0x11e423989750c4a 0x1f6c45985010112) (w 0x4dc0f88253111a 0xd64417809b006a 0x367440b40ab9162 0x94c212829b054a))) (q (q (w 0x20bc45982ef026e 0xd2e24a88e4818f 0x10921a9c2671365 0x2f545bf873504be) (w 0x78c048882e86e3 0xa9401a813704a6 0xdce0c188ba83c7 0xacc40b89a30f0d)) (q (w 0xdee14d8137054a 0xdd21ccc3fd17c9 0xdd641788b30416 0xbe41bd83f10c9d) (w 0x14242c186fb05ee 0x229404483e10df2 0x14c401a82530fb6 0x2d5406582c6875b)))) (q (q (q (w 0x4dc1298859075a 0x22cc455820b006a 0x151a065c86b06ea 0x244c6c481ff0822) (w 0xdd41ac80cb06c6 0x32e4358137111e 0x80a1bac73f1921 0x12245aa81c9161a)) (q (w 0x22c405580c7075b 0x4dc01a84f9076b 0xf1e45580cb10d6 0x26d454083110c39) (w 0x134c1e388a508ea 0x22cc4358253111e 0xd41da43119156 0x22ac065886b026e))) (q (q (w 0x136c12f8338876b 0x1cd41bd821d06e2 0xbec21283e113b2 0xed44528475136a) (w 0x94c44687db0f52 0x22ac459886b006a 0x34ec09c850a8673 0x145436d822907da)) (q (w 0x21ac01a82530ac2 0xce418888ab1166 0x4dc1ac83ac8673 0xeb606388b086e3) (w 0xd419c88a506e2 0xeb219cc0cb10d6 0x213c3524371806a 0x17c447d8c8b06e2))))))) (q (q (q (q (q (q (w 0x26d446985d10ba6 0xbec3388673133e 0x21143ed87a91636 0x22ac459803504a6) (w 0x22c41bd848d0622 0x257a1bdc86b0672 0x12840748cb9121a 0x8a406a8858875b)) (q (w 0x94c28a88a50db6 0x21ac45588b3006a 0x351c5d782fc81ab 0xeb443d80d50392) (w 0x2a8418880cb026e 0xdec447886b0672 0x31e01a88b1018e 0xa9401a82530849))) (q (q (w 0x32e17388b1102e 0x32c0c18c791855 0xdc45aa81c906b2 0xdc45aa82c7026e) (w 0xa9445840cb826e 0x2c0c02d89e881ab 0xa1421280a30f0e 0x59c35284731696)) (q (w 0x354063803504a6 0xb1e0278c7280b7 0x118409b805b040e 0x16e0658515018e) (w 0x205c0c1893b06dd 0x31c230813700b6 0x129a02dc0cb0a2a 0x94c37c829b01aa)))) (q (q (q (w 0x31e02d820b006a 0x3541ac8c2b102d 0xf8437c89e90536 0x4dc12980c7025e) (w 0x16e02d820b006a 0xd412982291155 0x35142e982aa818f 0x1bb411482a50212)) (q (w 0x22ac45988b10e32 0xd4129808908f6 0x32e452805b113a 0x1c640f182c90849) (w 0x94c044866f0df6 0x16c28d889d006a 0x22c415288ab0196 0x31e15580c68197))) (q (q (w 0xa4c3208227037e 0x2f0410c829b0c1a 0x1f6c177809d0122 0x187c09b81f1111a) (w 0x2ac23d86ed08e6 0xd445988b10e56 0x205c45580890cde 0x2182055c2530196)) (q (w 0x20bc5aa88a5018e 0x4dc458872b0156 0x19bc459851b006a 0x11ec37680890df6) (w 0xd6129805b1156 0x250202dc07711c1 0x126c170407794fe 0x15ac1c581ad099e))))) (q (q (q (q (w 0x132a055c583164a 0x32e3c480c79b6a 0x32c01a893311dd 0xd2423e87810a9a) (w 0x12341ce8be51316 0x1e2424e877f1542 0x1db2065c77701f6 0x12342c3869d125e)) (q (w 0x1e143bb878901f6 0x123406340d58f02 0x1e1401a878901f6 0x1b6a063c78101aa) (w 0x1ddc06385a70a2a 0xd8c1328b7681ab 0x35401a8777018e 0x31c0658784818f))) (q (q (w 0x12743bf8777132a 0x1dcc4c1877a818f 0x171c2658305005e 0x32e3c480350f16) (w 0x161c14d8bd90d39 0x1dec283878b005e 0x128424680cb1b76 0x31c1e5877f1542)) (q (w 0x32e3c287890f02 0x1834209865701ed 0x3562e381db11f6 0x35440384d51bb1) (w 0x1df43ba876b04ba 0x15540ca808d0e16 0x23ec346807881ab 0x17f42fd84d50b1a)))) (q (q (q (w 0x1df43ba876b01aa 0x1c2c04487290b8e 0x1e62aa8195011a 0x11f42d7850d16ed) (w 0x1e43bd8a95081a 0x23438c870b0bd6 0xd42e383db0112 0x1dfc55083a9091a)) (q (w 0x1e2406585310ac2 0x11f455640798f0a 0x12843bf807909be 0x1e63c580cb093a) (w 0x1e4065c5070d4d 0xd244ba8c9080f3 0x3561fa890f08f6 0xf9207bc2f509e9))) (q (q (w 0x35623d80d50dda 0x2ddc1a48929164d 0x25d4376839f0a1a 0x1e14019847b0722) (w 0x102c01a41378f16 0xde44038729081a 0x160c26c82fb13b2 0x4dc06a8742832b)) (q (w 0x2a8425081950ed2 0x31c3c4849d0efe 0x1e1428385030196 0x35603c87830f16) (w 0x4de65c842f0759 0x1cd2073c0e70ed9 0x39c01a81958b8e 0x2a8409b877305de)))))) (q (q (q (q (q (w 0x13e406587890efe 0x1e43c1878b0f0a 0x2552073c0d50ef6 0x10bc1c588ef0a1a) (w 0xbec0ca80351222 0x3543bd80e7009a 0x13e43c587850b06 0x1e0c3c4849d0196)) (q (w 0x17446ed40d580f2 0x132c1f886fb04be 0x160c26080890b5a 0x12343be87750ed6) (w 0x1e0c3bf8aa10752 0x1e242a68079018e 0x1e143c580d50f02 0x188c3b840798196))) (q (q (w 0x31e18283070ee6 0x1dda065c3730ed9 0x153401d804f00b6 0x32c3c0878919c2) (w 0x34441a48743043e 0x1e43b880bb0912 0xfdc232405b8f0a 0x2d543c185830a12)) (q (w 0x14ec35d816d0a1a 0x122468883490e86 0x1e43be87750ed6 0x16c52280c718b6) (w 0x1e143c587890a9a 0x13fc406878280b7 0x1db43bb808501d6 0x87c02d87811b12)))) (q (q (q (w 0x30f42438d110e86 0x31c3c280790f16 0x32e075876c80b7 0x270c0288bf71b99) (w 0x2fdc2a9878081ab 0x1e143b7821500a2 0x47406a87710076 0x16c61e80530196)) (q (w 0x1db2029c76d00f2 0x14c3a181351876 0x1994032876c80a7 0x1df43ba876b08e6) (w 0x32e09a805080b7 0x121c6c281170d22 0x31c03c805b0ee2 0xec61e80530ee6))) (q (q (w 0x1f1c3b6405b83e2 0x4bc35b876881ab 0x14e408b874301cf 0x1e406a805b0082) (w 0x30f40298773018e 0x16c073811480b7 0x30f43b98785043e 0x85402d405380a6)) (q (w 0x344409a876f022a 0x30f43c280530e86 0x30f466a876c80a7 0x1d0a029c05300f2) (w 0x1c8c3a1405b843e 0x35663a8034818f 0x1db2073c0df0291 0xc742a2413781be))))) (q (q (q (q (w 0x7cc166416d8ab2 0xd20dfc23318a6 0x28c40a41e3984a 0xfc3bd41f38f0a) (w 0xfe1c0838f082a 0x16ea114c5c30069 0xfd410b42538e16 0x9960278a6c842f)) (q (w 0xb94155cc151399 0x55468d42c981d6 0x37dc164826511b6 0x229c59f887c84cb) (w 0xc4660286ca8593 0x24244368265150d 0x227c3658085182a 0x234385808f006a))) (q (q (w 0x285443e4339844e 0x1b2c04288a70672 0x17fc45a433984ca 0xd44436884f09a6) (w 0x346c3e8803b07ae 0x23641c5858103da 0x1ca419c8ca71722 0x216c23c80890d3e)) (q (w 0x23c28d8265113e 0xc4417386cb0482 0x1b2c1238819060e 0x34fc2fe408f85ca) (w 0xb8468d82e705fe 0x1a32188c8b511b6 0xf5c1e183a906da 0xd41c583a30b9a)))) (q (q (q (w 0x7b60f689cf1406 0x11c41b6801706b5 0xb241c88b1307ae 0x54432c81ed114e) (w 0xc4412f82a10c1a 0x2d2c39482870502 0x11e423980890d3e 0x216c3ef8891108e)) (q (w 0xbc0e8853104ca 0xec172822710fa 0x59c17f8d3f14d6 0x79c10181831032) (w 0x5e0478d1b05c2 0xfd423c869f0c2d 0x230c3b281d1915a 0x216c43e8017005e))) (q (q (w 0x72404788db04ca 0x74442d4017916a 0x7460e4808f04ca 0x3054128899b1495) (w 0x346c0f382030306 0x5c46d82e505c2 0x5e0e4808f0a2e 0x305c183843d1031)) (q (w 0x1d9400b815903a2 0x72404782e505c2 0x1f445358d1a802f 0x5a0e8c1c911b6) (w 0x37dc0e888e90092 0x23c10088ba802f 0x206412380b51366 0x23e6fb86cb060e)))))))) (q (q (q (q (q (q (q (w 0x285416483f51159 0x74642d82df010a 0x74417382630375 0x13c6fb808f0076) (w 0x1243b286cb002e 0x23e5f68034802f 0xfc42d2831f0b59 0x6ee04486fb0aaa)) (q (w 0xab4158867d096d 0x7463438bd50642 0x20ca000c001087d 0x345c45141ed805e) (w 0x97e2e384c48407 0x162c2714263882a 0xa7431742c989ae 0x215a188c1930466))) (q (q (w 0x273c01a43399182 0xd6e217803486b3 0xd2122c2450069 0x16fc01a436d8b7a) (w 0xde62e0803486e3 0x17821bdc5170069 0x251401a43818b4e 0xea62d38514873f)) (q (w 0x10ea1d6c5b90069 0x10a401a43b58b4e 0xf1e2d384388787 0xd21e4c4350069) (w 0x92401a43e58866 0x93612680348493 0x146a125c24b0069 0x23bc01a43f18b4e)))) (q (q (q (w 0xffe56c803487fb 0xd2205caad0069 0x2e8401a441191ba 0x107622880348827) (w 0xbca20fcbb30069 0x1c5c01a42f38b4e 0x10a65f180348843 0x1bba136c26d0069)) (q (w 0x42c01a442f8b4e 0x10ce2d38af88217 0xd221acba50069 0x169c698443999de) (w 0x10f62d38d3c8877 0xd221fc5a71a65 0x308401a44439672 0x11466138034888f))) (q (q (w 0xd2230cc650069 0x1b7401a43fb87f6 0x11f6437803488e3 0xb5224bc5a70fb1) (w 0x2c5c01a42d58b4e 0x12762d38d848937 0xd2253c5a71759 0x169c2ef44b39bfa)) (q (w 0x136e57180348983 0x2e021ddc5a70775 0x169c1e644df8b4e 0x138e6818034879b) (w 0xd201cc0390069 0x1f1c01a42438486 0x84e109803489f3 0x9521bfc37f0069))))) (q (q (q (q (w 0x158c01a42558b4e 0x2e005803489ff 0xd2281cc770069 0x169c425436b86d6) (w 0x9be13780348a0f 0xd228ac5a717a1 0x77401a4517937a 0x146e2d3895883bb)) (q (w 0xd20e2c1c50069 0x15a401a44038806 0x86e10d80348a77 0xd21c3c5a7070d) (w 0x169c128454f92fa 0x15464c7803484a3 0xd22aac9a90069 0x24c441640359a0a))) (q (q (w 0x21dc0db848a8ab7 0x32aa2aec82310f2 0xb822b1cc9f005e 0xc0a2b4c4350292) (w 0x3ac0aa815701c2 0x3ac0a4814b05ba 0x2622c4cdf10ad7 0x32422c80ff04ea)) (q (w 0x12e2064c487010e 0x171c2f640ff854a 0x1094152801688b3 0xc1c04282df05ce) (w 0x12e455284868973 0x2dc08e8c3b023e 0x32225cc56b0b12 0x30ec126843507ca)))) (q (q (q (w 0x326c3da40c9816e 0x8041b482da849b 0x188c12388bb0536 0x47408f82b51b86) (w 0x12e412680b71876 0x10dc16843698ad6 0xb4606c84d905ea 0x14c21bc1230099)) (q (w 0xa9c00644b98162 0x2dc25c8c3d024e 0x5540a98c8c854f 0x12408f8c9301ce) (w 0x20c7068c968973 0x115c02984a3090e 0x45c08d80490972 0x6c2153c11f054e))) (q (q (w 0x11ca0d8c47b0a1e 0x59c2a244578ca2 0x10401787f08973 0x7b441145459002) (w 0x98434541ed860a 0x11cc30f822f120e 0x16262a68cf68ad7 0x59c0c1855d09e5)) (q (w 0x168c32685a08abb 0x205415187268b23 0x8cc03a459b8f0a 0x169e06c86aa8b3b) (w 0x1a722d4c1ad0add 0x8840b545ad8266 0x2041b8416b82fe 0x96c00442218106)))))) (q (q (q (q (q (w 0x96e1bd8b548013 0x3206bc0d70599 0x105434545b9824a 0x16fe18383dc8b7b) (w 0xbb42bb45c18466 0x1eac06c887c8b87 0xa0c27b82808b9b 0x174618e81be89ef)) (q (w 0x175e3bf81230f41 0x31622ecc16f126d 0x1eaa2efcc03024a 0x11422f0c765024a) (w 0x9b40f184e300fa 0x9b666d8d1883c7 0xea22f2c0a30241 0xbac2dd45eb8de6))) (q (q (w 0x17de2948ca88b77 0xeda163c2c70b65 0x17e60758c050402 0x1abc36683910f81) (w 0x17fe06980eb138a 0xa94191410f821e 0x239c09a82248c2f 0x81c2a18c2f034a)) (q (w 0x2c7230ec3a9009e 0x19bc01f832305ce 0xa14331865b16c2 0x31a404d811f0d3a) (w 0x52408e81190482 0x20641328df71a36 0x9961e580fb009e 0x992310c72f08f1)))) (q (q (q (w 0x18740bf81670692 0x31742708a6884cb 0xe0c1a38c2f141a 0x15045bc80fd0a56) (w 0x3f602783a904ca 0x30bc69a80eb11b5 0x72446a87d103d2 0x52207ec04f01fa)) (q (w 0x13c4ee8d5f06e6 0xea402785b284cb 0x196c337861686e7 0xad41db828505ce) (w 0xf2c07d837302ce 0x239c08f8c690d3a 0x3ac08e87cd0136 0x99403880fd009e))) (q (q (w 0x30543fb40fd9c22 0x534075880d14de 0x99607e8c730752 0x51a1b9c2a50d05) (w 0x351c08782db0482 0x7fc10089a50ac6 0x236a16dc18300e2 0x2a442b18071021e)) (q (w 0x1d64537426984d2 0x34e416d82fd04d2 0x60c10081ff0bee 0x7fe07e826502fe) (w 0x99634e8c6902ad 0x285408f8563084a 0x339c16b86010232 0xb9c10388d5040a))))) (q (q (q (q (w 0x82c132868284d3 0x3f464e82e704d2 0x9a45b8830284d3 0x336c1d4854284d3) (w 0x34620bfc7d102fe 0x3f40bf8d351952 0x43c31b842482ff 0x51a16bcc9d04ca)) (q (w 0x5fa16dc6f30bf2 0xb6c03880fd05ae 0xa1440c417f84d2 0x234469865f0bda) (w 0xe0419e8b690a96 0x1cc15e82790b8a 0x26c0a38c690482 0xea464e8ce704ca))) (q (q (w 0x180a039c16705b6 0x31f401f426598fa 0x332c1ee8227163a 0x234359869d04ca) (w 0x43c08c426580e2 0x327403882650266 0x21f2087c2db0752 0x42432284690722)) (q (w 0x38408f87790aae 0x47408d80d301de 0x11cc33c84750d7a 0x99404d810e84cb) (w 0x82c16d8c9d00e2 0x1e82039c073040e 0x1f1468c82fb16e2 0xea40bf80731982)))) (q (q (q (w 0x7fc07e826905b6 0x60c2f5836e80e7 0x3f607e81ff00e6 0x2df40c084991215) (w 0x1045cb8d551456 0x1514077871b0fea 0x3b43dc40fd81fa 0x5fe02c8a80821f)) (q (w 0x123c248829f0e3d 0x1f2c28f84cb1a8a 0x26d4469854d107a 0x8ec23d8a0108ea) (w 0x1020c0c08d151a 0x378211dc82706d2 0x6c2132c2f30be6 0x3bc13241b18b06))) (q (q (w 0x3ec1e583450686 0x2364311852f0886 0xc14413852d0a52 0x58c0ae8ca316fa) (w 0xbc44b426582c2 0x1312132c26510e6 0x359c28784150876 0xda436388870c1e)) (q (w 0x5840ae816311b2 0x110c439852d0a56 0xa62134c5290a5e 0x15e46af81ad0972) (w 0x65213cc52d0a52 0x9e444381cd05ce 0x222c10a868b044e 0x183c20a8893087e))))))) (q (q (q (q (q (q (w 0x14a4297844310e6 0x1f1413282690082 0x7360b1816102ba 0xb9c17d81cf0099) (w 0x47c14d8bd884f3 0x9e414fc3e107a6 0x222c10a80890cde 0x85414f427984ca)) (q (w 0x1f1413c81cc853f 0x1040b0816302ba 0x225a0e6c26504d2 0x14a4210426985de) (w 0x17ea13cc3450a5e 0x19bc26a822f1326 0x13d434588d3136a 0x1f2c04684750112))) (q (q (w 0x222c20a8265107a 0x224c13c87c5087e 0x209c13488730c1e 0x5840b1815d039a) (w 0xa7e33f829e845f 0xa6c08f8d010dc9 0x1adc34183e10f42 0x104688875b043e)) (q (w 0x2ec1348265053e 0x8bc14fc8271116 0x85444541cd839a 0x5740b1894e845f) (w 0x218c21242bd82c2 0xaf413485770242 0x73440784731696 0x29c44cc42d784ca)))) (q (q (q (w 0xcfc0b18ab30efe 0xd141a1816102ba 0x234c15e88970586 0x9940e68893011a) (w 0x58c0b0860f04f2 0x74c62b42db82ba 0x63416680a70b96 0x32ec34180db01ba)) (q (w 0x314c1198121189a 0xb6c41382690aee 0xaf4439860f04f2 0x2d2c0b0816302ba) (w 0x23438584730c3e 0x9940e6880f1126 0x37616b882681b7 0x26620e9c4a31191))) (q (q (w 0x8bc084811f1876 0xcfc06e83690082 0x203c13283450686 0x37606d81cd1126) (w 0x9e614a8c150a2d 0x12429c80e70409 0x1a0c105822f0082 0x99413c882704d2)) (q (w 0x39e06e81cd057a 0x57419f84a3003d 0x1be410f888a803f 0x1d6c00f877f024e) (w 0xaf4132812f01ce 0x7340b1815d0576 0xf1411d401f81b6 0x5743ad85df12f6))))) (q (q (q (q (w 0x1e84132816102c6 0xaf458d889681cf 0x9940e684730cf2 0x25a11dc01f0f42) (w 0x175c25180b109f2 0x7c07381350476 0x11cc33c80db01ba 0xaec15e8265068a)) (q (w 0x203c449816302ba 0x9a4212401f839a 0x224c1528265104e 0x1041178108812f) (w 0x224c132809706d2 0x1ec416080c481b7 0x58c07782950ae2 0xa7c05d801f02ba))) (q (q (w 0x1092062c0db101e 0x73c3d040db84ca 0x1f1406d82e705f6 0x58413d82bd012e) (w 0x2aa04bc15d02c6 0x1ba43d0888b01d2 0x109423a872905f6 0x359c443850f0112)) (q (w 0x14b429586c711b2 0x110c00f87c504ca 0x25c40785290a5e 0x2ae0b0815d02c6) (w 0x2ac020822f0df1 0x25741e340ab84ca 0x139465c40db868a 0x110c06d8a4a81bb)))) (q (q (q (w 0xf62073c5290a5e 0x5743e28265045e 0x3743d0816302c2 0x110c055829b01b6) (w 0x25c40785290a5e 0x222a074c01f018a 0x10446c888702fe 0xbec07384d301d2)) (q (w 0xa6c06d80dd0f42 0x14a422187c50156 0x7c132852d0a5e 0x5740b18161018a) (w 0x2142055c097101e 0x27bc443835119e2 0x87c60188930b12 0x2a342f4888b02ce))) (q (q (w 0x109404683e10536 0x14ac29486c71ace 0x25c407801f04ca 0x314307882704d2) (w 0x2ac0ae816302c2 0x10411783e0812f 0x209c1348265012e 0x9941f040978156)) (q (w 0x316055882704d2 0x300c27e80d30a71 0x8bc020888b043e 0x25c28b8227018a) (w 0x574055882704d2 0x25e132816102c6 0x14a426d814b0a2d 0x123c6ad40ab803e)))))) (q (q (q (q (q (w 0x132c23582b1055a 0x234c41e87cb0bda 0x3162a68265011a 0x224c062843b0155) (w 0x58430787c51116 0x2f22055c15d02c6 0x89c12783dd0136 0x58c28b8b090792)) (q (w 0x60444540c5901e 0xaf444980c5087e 0x47c13280ab101e 0x183c00f87c5012e) (w 0x2ae0ae816302c2 0x59c6298073104d 0x203c15e8543018a 0x14a405588830d8e))) (q (q (w 0x47c00f81610a56 0x994046865f012e 0x2ac15380968157 0x3161f6850a8157) (w 0x1a0c1738269095d 0x7c04b811f057a 0x9940558041045e 0xcfc6cd89988157)) (q (w 0x47c00f83450686 0xc9200fc0ab012e 0x1b0c1dc409794f6 0x153462d8cd88157) (w 0x8544a784391ace 0x53436584c90082 0x54c60a81570d9a 0x38444c281550d52)))) (q (q (q (w 0x61c03f83cb01f6 0x2fba06dc07f056a 0x28fa06dc0db00fe 0xe3c03840e78466) (w 0x103404d83490906 0x5761da803881d3 0x127a0b0c01f068d 0x7c4ca4163803e)) (q (w 0x73600f8aa08303 0x102a117c01f121d 0x7c38e423b803e 0x99600f84e8849f) (w 0x244a134c01f123d 0x7c57f4279803e 0xa9e00f8c08853f 0x262215ec01f0811))) (q (q (w 0x7c54b42d7803e 0xbce00f845085b7 0x2eaa17dc01f15e5 0x7c121433f803e) (w 0xd0e00f8aae8487 0x2a1a2c01f1a31 0x7c17e400b803e 0x77e00f81de85fb)) (q (w 0x238a1a3c01f1a71 0x7c1e04381803e 0xe6e00f839a8707 0x86a1dac01f1c01) (w 0x7c0f1421b803e 0x7e00f826c83c7 0xdc2136c0a306ed 0x112467543778b8a))))) (q (q (q (q (w 0x1cd40bf842507c2 0xcbc198896e8783 0xcb443284f2878f 0xf6640e83050662) (w 0x28c08d81330ee9 0xbbc30b43dd8136 0x244188873a8813 0xcc4531440b85de)) (q (w 0x97a21dc725065e 0x14f212fc32f0662 0xcc419581710e9a 0xcac528443f907e) (w 0x289447f44438662 0x120e592884888a3 0xcb424cc47b0dda 0x127e421830f0662))) (q (q (w 0xc3c423825f1091 0x6b422844af8fd6 0x2d2c1e9844b05ce 0x1aec37086790ca2) (w 0xc3c198832b02e2 0x12e61528843042a 0x9842d088d70bd9 0x5a4281860d0a96)) (q (w 0x210c3dd883b02ce 0x6640ce806084c3 0x152c3a885030c86 0x168c2d083ed00aa) (w 0x7ec330803b1402 0x854187827b08a2 0x160408f837b1086 0x1fac25c883f06b2)))) (q (q (q (w 0xa0410882388333 0x192c46f865f0df6 0x160432082610332 0x6b40ea83590382) (w 0x1c00287bb1076 0x210c10a82c3061e 0x210425c883f054a 0x3312003c2e70fd6)) (q (w 0x140c32187750336 0x17bc2a5848d0182 0x89c1b685c50bda 0x9ec14282810136) (w 0x47c1bd87eb061e 0x21220ccc65f11a6 0x59c281854b124a 0x237c46986fb0332))) (q (q (w 0x1dd20cec8430c96 0x89c06882830182 0x123424d836d01d2 0x1acc2f685f10b8a) (w 0x47c1bd88d30cbe 0x15403087508183 0x30437f85a507da 0x26ac2a581ab034a)) (q (w 0xec06a85031a0e 0x6740fb81f902ce 0x210c10a830f000e 0x12e441f837b054a) (w 0x47c42087eb108e 0x152c0d580c0800f 0x59c06a85031356 0x1c19086730332))))))))) (q (q (q (q (q (q (q (q (w 0xa944218215061e 0x211c25c883f06f6 0x210c2b288410fd6 0x127c25788470fd6) (w 0xdcc42340078fd6 0x34c57d875080ab 0xf5c1dc803b0086 0x11ec23c89750d86)) (q (w 0xcbc196832b1072 0x20fc216844280c3 0x9ec03081e306f6 0x210440e87eb061e) (w 0xc3c21d800707b2 0x186003881d0fd6 0xec02189490ea1 0x18844ba809b07ae))) (q (q (w 0xcbc196832b08f6 0x18441b87eb061e 0x3061bd8d6e80c3 0x2d843f5830f08f1) (w 0x10fc1bd8c4281d3 0x20d43f5830f04f6 0xf6442084af00c2 0x1c041dc4199800e)) (q (w 0x20fc1bd8d6f1072 0x11e447e86c30886 0x28c3ba81330a02 0x66441b85c90136) (w 0xf6425780e91082 0x1fac187832f065a 0x18441a8007103a 0x2a3435d8846800f)))) (q (q (q (w 0x186198832b011a 0x20fc1e580fb1086 0x666182843a81d3 0x210c41f830500c1) (w 0x1bcc45f4061903a 0xf540b3803b0b32 0x1bb429b853d07ae 0x23423d8a8d12ea)) (q (w 0x1c198832d0656 0x3a441a8843107e 0x11e2030c30700c2 0x126442040e9860e) (w 0x3b41dc8838833b 0x172404d89cd01a6 0x2d84003832f065a 0x9e20d2c0e90d86))) (q (q (w 0x69603081a5016e 0x6920d5c3990399 0x6963368007009e 0x1bb419884831081) (w 0xcb4421830708f6 0x82c17380548383 0x7040e488d505ba 0x1c2c40e85b5044e)) (q (w 0xf5c04681990076 0xcb419581a5106a 0x1c183832f0662 0x1e5a02ac0e90d3e) (w 0xee406980d916c6 0x17220ccc32f065a 0x20e40f1883707ba 0x3a43618b610332))))) (q (q (q (q (w 0x15412d881d06f6 0xec13d800700c2 0xcac0d2883507ae 0x674074869f065a) (w 0xc1c4218331065a 0x7346f48a9c800f 0x156003880506b6 0x201402a89c10cd9)) (q (w 0x136c3364055800e 0x186003880506f6 0x1b9a074c2c307b1 0x2014074881d0492) (w 0x1860308841000e 0x172440e809b07fd 0x1bac37686b30a02 0x24fc1bd8841164a))) (q (q (w 0x1840c188431092 0x2014198832d00aa 0x1ba42414055800e 0xcb419586bb0db2) (w 0x210442388430662 0x2a42030c055107e 0x140440e81c90492 0x18442386bb11fa)) (q (w 0x2014198832b1086 0x18602a883f000e 0xcc4195874d0d75 0x211c3f5883f0612) (w 0x156421805500c2 0x26c35e85e304dd 0xcb4195862108ea 0xbc0038805065e)))) (q (q (q (w 0x2102030c0551072 0x1aec592883f06f6 0xee436088fd0dda 0xcac137847d01a6) (w 0x210c1978331065a 0x211c00388050492 0x2ec02a88391092 0x20144248061106e)) (q (w 0x1ce420b4061800e 0x1eec41d83350656 0xc1419980050006 0x15441c8061103a) (w 0x1af42f185708007 0xc24a877508ea 0x1c402832f065a 0x20e4030881d060a))) (q (q (w 0xe41b884700aa 0x19b412581dd1585 0x1c40280bb009e 0x1aea002c003106a) (w 0x34c41f83b90dbe 0xcac05d894b04f2 0x20141978331065a 0x15441c8843000e)) (q (w 0x144238003106a 0x87c33c8c368007 0xee43cb87510d8a 0x46c069812f026a) (w 0xcbc19680bb1296 0x20e4030881d1086 0x16003880500aa 0x26c35e85e30239)))))) (q (q (q (q (q (w 0x1441b862108ea 0xc14197832d0656 0x15441c8061103a 0xf5c182873e800b) (w 0xcac00180050076 0xe030881d065a 0x16348824f1315 0x15c418984950ee9)) (q (w 0x20e438780ef16c2 0xcbc195802f078e 0x207431188370006 0x97c0038805060a) (w 0xe00188471092 0xdec06a8b771825 0x15e410083e8800f 0x42c21083a30b6e))) (q (q (w 0x157c666833b067a 0x30cc06a8411033e 0x42a003c00706f6 0x57c21c402f8676) (w 0x15440a381cb0496 0x60c1bd8b771826 0x51a02ac0d5000e 0x1082030c41d0496)) (q (w 0xe8c10d86910b6e 0x1541ac8471094a 0xdec06a800700c2 0x5841af83a2800f) (w 0x1c1bd84a508e2 0x5640a38d0680ab 0x12941ac837b0b2e 0x56465e406186f6)))) (q (q (q (w 0xf8c2cb81e9040a 0xd64030824b0746 0xcf400384a508e2 0x1561bd8055083a) (w 0x1861af839d02c1 0xd9421c83e502ad 0x23b419d823b069a 0x107c003837b00c2)) (q (w 0xbec00f8b0680c3 0x92c1228cbf0396 0x23b41f1839f030e 0x18419e8341083a) (w 0x154003837b083e 0x15cc1a0810a803f 0x522030c055003e 0x1c11d836507ca))) (q (q (w 0xba06ac06100aa 0xbe02a801f0ae6 0x7942a88c0b0309 0xd8c21081610402) (w 0xbc06a838306f6 0x15400f8573000e 0x302c683401f80c2 0x3541b1801f0842)) (q (w 0xdec0038061005e 0x2ca40f38222800f 0xc040728152803f 0x7c400f815b02b2) (w 0x7e09c80330676 0x2d3c0ad87471651 0xcec0f88139003e 0x20b200fc0330682))))) (q (q (q (q (w 0x2dc4c2402f8caa 0x1bcc3e881888067 0x29ac46d834480ab 0x18fa030c1c90fa2) (w 0xf1205ccc430172 0x102441640d58246 0x3964578815115a 0xc24044866f06cd)) (q (w 0x215c61a873c81d3 0x35b408482b48217 0x85423d899103f6 0x20c45b889708273) (w 0x159445a851d020e 0x1cf409c803b056a 0x181a09cc0890cde 0x1160018047008a))) (q (q (w 0x7f40d682c50d9d 0x1a412c872d008a 0xa141408109044e 0x20540c588ad11f2) (w 0x42c09c88890fae 0x11ec4c8808d0cbe 0x2522022c0e905ce 0xbc6e740478096)) (q (w 0x43c1464069860a 0x7b418383051006 0x256c13382c08217 0x17c446b83d08273) (w 0xc1441881050a9a 0xc14018418581f6 0xc40c2882c8063 0x4d43a7882904e2)))) (q (q (q (w 0x626182810b0266 0x2ec03883371059 0x20a40c482970136 0x4cc3b983071006) (w 0x62618288310216 0x231c244834913dd 0x123401886fb0176 0x59c2a6818507a2)) (q (w 0x20a407d88310312 0x42c09a874f0266 0xc1c182880300d2 0x318409c89b28063) (w 0xc40c1810b1bf6 0x250c18383051006 0x62620683708273 0x200c0be8cb118c1))) (q (q (w 0xc1409c8943060e 0x26cc40588228333 0x1c42ba841517de 0x9c463d837b134e) (w 0x5f40cc8c611216 0xc1440189430272 0x163c034419d860e 0x2ec08280711042)) (q (w 0x5f414b809b015e 0x250c18388030272 0x67e41483051062 0x61424941a5860a) (w 0x2084034810b060a 0x20a40d282b904e2 0xc144018139033a 0x140c2ca410b860e))))))) (q (q (q (q (q (q (w 0x20840d4829b006a 0x5f465882710572 0xc1c18288030272 0x25d4470419d9286) (w 0x151c48a83490e1a 0x1d3c0c28829058e 0xec024819d1abe 0x6a44108c7b040e)) (q (w 0x3ec15c82710342 0x1a44a1813902fa 0x1a618383051006 0x357425384030331) (w 0xc1c18288030272 0xc14034819f1286 0xeb41c4410b8216 0xc46a98d5d094e))) (q (q (w 0x5f4085840d00d2 0xc1440189430272 0x1a66bf8031860e 0x154438186b10bfd) (w 0x44c4d389c50de6 0x3ec1e5809b0516 0xc4077806904e2 0x9404f80088217)) (q (w 0xe3c48485af001e 0x1acc38583d71a46 0x1b0435f89750dda 0x17fc20a83910a1e) (w 0x271409e876d0d9a 0x3ac18383cb060a 0xc07d83510062 0x256c1e583f11722)))) (q (q (q (w 0x14c401880ef00d2 0x92420d400981f6 0x1514018810b0012 0x2601880ef0612) (w 0xc407783090a89 0x5341b78692801f 0x1a413880fb0796 0x24007803101d6)) (q (w 0x26034827100e2 0x3e0188dc70291 0x186a012c2e50061 0x3e0048031001e) (w 0x3c14582890469 0x27e004803100d2 0x151458e81e10701 0x3c144809f004a))) (q (q (w 0xc418480690012 0x12ac5194009993a 0x2d041b083b90046 0x1054248848f129a) (w 0x1f3a007c0090006 0x8e09f8145183a 0x11ca012c00908f1 0x2404440318012)) (q (w 0x27e00185ce80d3 0x125a07dc13303e5 0x7e2085c2ff038e 0x24020833914f6) (w 0x242ad84248227 0xc8c0c9806c8273 0x2433c861f12e6 0x4f632a87bc80db))))) (q (q (q (q (w 0x1662e280590bf9 0x1e9c0918abd0f09 0xf2426684e5023e 0x22bc177842501da) (w 0x2413d882d11f2 0xdc4177805882fb 0x2445783c90496 0x5f60be881480b3)) (q (w 0x133426980591059 0x1661e4817d01da 0x1641cf8b230451 0x5f607683c909a2) (w 0x2428685a905c5 0x228c1b8845b1796 0x1641cf822902fa 0x3b426884cd0716))) (q (q (w 0x3dc45640598792 0x134c27287a7115e 0x3b4004882d099a 0x1fe207bc059010a) (w 0xb6c266417d854e 0x2140768c15153a 0x66617788ae830b 0x17620cec0ed0555)) (q (w 0x28dc0fc81fb053a 0x12c3b08a7f057e 0x19bc44489bf0076 0xc23d89910112) (w 0x6740208b5f0012 0x305403287411146 0x21407b8247102a 0x22b20cec00901da)))) (q (q (q (w 0x205426987a701fe 0x7fa07fc009115e 0x2d541f880ff0216 0x45a07fcb5f00c2) (w 0x25c21282a31bd6 0x164076849705ce 0x24044866f102a 0x904534805901fe)) (q (w 0x6145af8a15048e 0x305404280f7033a 0x4d408b40ff81da 0x72423d89910226) (w 0x285460a80ff035a 0x3dc0768085033a 0x60458240f78012 0x36fa085c35f01ff))) (q (q (w 0x1c442bd82f50c3e 0x16d43d383bb115e 0x42c286833f02c2 0x103402c882d1ade) (w 0x42e07684c30856 0x44e2b685f5115d 0x5a40b78c570056 0x250423785b503b2)) (q (w 0x15ac4c886ed1476 0x141423d84750d16 0x42c4518d610b3a 0x1034261829f0076) (w 0x20b411980ed00ca 0x616004804100b2 0x1643a083a91865 0x67e07684d107c6)))))) (q (q (q (q (q (w 0x20b409ec2470279 0x67c2a4816708de 0x1344020803b07c6 0x11ec4c883a91146) (w 0x2402c80ed0e82 0x38242d585fc833f 0x134c27388af120a 0x29ec63341a5905a)) (q (w 0x6940b0839b06fa 0x15bc394899112fe 0x3584044847b08ea 0x133454e8041033e) (w 0xea445184d10716 0x3b43a0813d00b2 0x37cc02041a58012 0x226c287856f1ac2))) (q (q (w 0x16407687411146 0xf8c39b41a98012 0x6a40d286890306 0xea4268838b027a) (w 0x69602c80ed0e82 0xfa20d4c2651261 0x6a419e835f0302 0x20b407684cd033e)) (q (w 0x133c1c581128303 0x60420681850d16 0x141405c847b0dda 0x3b445183a91ac2) (w 0x10402c882d0466 0x1408540b98012 0x2e40f783a10e82 0x164416823301da)))) (q (q (q (w 0x1fc07689cc800b 0x2c74173892d0173 0x26fa085c009010a 0x42a089c07f0096) (w 0x1fc076811316be 0x142a9889a8217 0x2408580b90082 0x60601d8c5c8227)) (q (w 0x10445184571281 0x14fc07f41858012 0x44c1f888150532 0x1fc53f81851ade) (w 0x2e402080850856 0x60402c810b105a 0xec23740ff8012 0xa6424e81670736))) (q (q (w 0x104042842b00fe 0x20b445180ff0012 0x42c05c847b1322 0x16d2042c00900b2) (w 0x205411980051012 0x228c23a8a3b010a 0x42c41680b9081a 0xed2002c00900b2)) (q (w 0x3b407f80050096 0x2632042c1a5000b 0x358404288150466 0x143a080590082) (w 0x216004882d01da 0x6b4102820b0649 0x664004811f059a 0x197432d897f0cde))))) (q (q (q (q (w 0x26c39b8167050e 0x1d044b589cd009e 0x8cc04280ed000a 0x2160048059105a) (w 0x205205cc00908e9 0x2160028085034a 0x24212811f11cd 0x4f416f82e711f2)) (q (w 0x21407680050e82 0x3dc3de40ff833a 0x143a080ff010a 0x3dc16f400581da) (w 0x374c04c408581da 0x9d422e810100a2 0x21e5258087137e 0x1e1404cc00911e9))) (q (q (w 0x21c6af80a9102a 0x1404282e71522 0x1e9a043c1f101da 0x26e43c2812301ba) (w 0x2852043c087023e 0x140438041101a 0x1882043c00901da 0x19540ff892301f6)) (q (w 0x21a4206805900a2 0x3b408b80050862 0x7840438c5d00fe 0x4d400480851522) (w 0x3b4043807f022e 0x1a8c0be408581ee 0x21e218800501da 0x2dba06ec31f0ba1)))) (q (q (q (w 0x3ee07680f78152 0x3b408e80050195 0x1342065cd9b016a 0x367425d838b12ba) (w 0x1a7c00281390536 0x366c08f808508f2 0x21c434811d0076 0x2405a80ed0196)) (q (w 0x274a002cd9b025e 0x35443487a7025e 0x20542cd82a303e6 0x19bc07d8785000a) (w 0x164042882d077e 0x37c09c40058012 0x204149829b1bce 0x169c0038d6080b3))) (q (q (w 0x2cc40208ac102da 0x21a402c81250ec2 0xa4c14c81d302ce 0x2043d3882d10f2) (w 0x34c0418de701be 0x24054800501ee 0x21626c88ae80b3 0x1e9c002887900b2)) (q (w 0x21e202cc0f701be 0x37c3d38005010a 0x17141bc408581ee 0x297417a85fd0a1a) (w 0x245988041115e 0x195c0ba86b8810f 0x1a041f986331942 0x226c04387611736)))))))) (q (q (q (q (q (q (w 0xe34451809f0a76 0x23f418a8cb70726 0x103c394869f0d86 0x8ac044847908f6) (w 0x215c0e988690b4e 0x21e444487d700ca 0x20c04080d30152 0x1e9c0028de7105a)) (q (w 0x16440a80f701be 0x240018133010a 0xe2c62787f280b3 0x12fc0d68d610e52) (w 0x34c43c85590112 0x2441682f5000a 0x239c45780090082 0x1e9c6f3813300b2))) (q (q (w 0x16604280f701be 0x24a042c0090d55 0x10f42404087825a 0x2e8c27e409f915a) (w 0x1e9c2ad80d901aa 0x24044866f0586 0x1e9c15180d48197 0x22433780590f0a)) (q (w 0x352c1bb8ab081ef 0x1fc03e88ad0552 0x1c6406f8785022e 0x21e423c8b610112) (w 0x324c43481f3000a 0x4bc004827b00b2 0x1f4222881480fb 0x1e1405a80ca80fb)))) (q (q (q (w 0x1443c807d00b2 0x205403e80f680ff 0x25a03ec00900fe 0x205401784b5026a) (w 0x2d9404480990cde 0x20b407580590f0a 0x1e14091800900fa 0x27a017c7a700b2)) (q (w 0x1643c28879082a 0x2dc43480b5102a 0x1f4416802f052a 0x1c0c5407f800a) (w 0x23dc29c804106fe 0xb9c1518099050a 0x11cc5a5807f086a 0xa5404d80b5102a))) (q (q (w 0x1f441680eb005e 0x2400280590f0a 0xbe00481f8800b 0x7f202cc00903ed) (w 0x24193407d8012 0x226004832480ff 0xc8a04bc0090509 0x24140409f8012)) (q (w 0x3de00482868197 0xf6a07dc0091635 0x2423140ff8012 0x42e004846a8203) (w 0x11ea046c0090119 0xc36841138012 0x4f60018610825b 0x1a320bec0030c25))))) (q (q (q (q (w 0xc31a41818006 0x6660018606830b 0x1a120cec0030c15 0x27ea0cfc0090006) (w 0x2402041a58012 0x6a6004872a8083 0x132a0b9c00302e5 0x2427a41c18012)) (q (w 0x72e0048508838f 0x2b220ecc00907c1 0xc0f541dd8006 0x79600482d483c3) (w 0x5ea0f3c0090b0d 0x24503417b8012 0x6e004801a83d3 0x63a0f5c00907bd))) (q (q (w 0x2430c418f8012 0x7de00486f883db 0x1eba0fcc0030cc9 0x2451a41fb8012) (w 0x7fe00487e083fb 0x15ba102c0090e69 0x24478421b8012 0x8ae00488f28447)) (q (w 0x109211ac0091259 0x2411842398012 0x8ee00487548463 0x2602120c0090e79) (w 0x2439042458012 0x30e00480c2848f 0x926001800908c9 0x1812127c00904f9)))) (q (q (q (w 0x2423642598012 0x97e00482c884b7 0x7420b6c00902d9 0x1102001c0030012) (w 0x241ba41d18012 0x98e004826284c3 0xf4a0cac0090329 0x240dd42658012)) (q (w 0x9be00486168377 0x18820d8c0090361 0x240bf42718012 0x9d6004868282ff) (w 0x9b213cc00909ed 0x241e0426d8012 0x39600480e484fb 0x16f2022c0090089))) (q (q (w 0x2d2c04b40098012 0x2054020818b0062 0xa06034866e8317 0x81a141c0050d51) (w 0x102142c0410416 0x57463f428786d2 0xa2648d806082bb 0x2d62039c36900e5)) (q (w 0xa2e0ec809f043e 0x33a146c0310cf2 0x113422980cd034e 0x20ac48188a6834f) (w 0x15fa149c8a91026 0x7be52c814d03de 0x183214bc39110b9 0x7640fb82f90562)))))) (q (q (w 0xa66034866f0352 0x18c214fc39517e5 0xab42ea808b045a 0x6740c2862d05d2) (w 0xb3a045c1770c76 0x18320bbc2cd0052 0xc6c16641858332 0xc432f861f0242)) (q (w 0xd2a0cec233011a 0x2052116c7851246 0x14cc2d842a78dae 0xae61a98c2a8557) (w 0x99e139826706e1 0x139c2a903cd 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,34714767659307675242682296609783011436340995063842),(2,1204336),(3,129208120197234),(4,522480784801194034),(5,8043744285425212391538),(6,9799073808),(7,31608697296444705490859237808514012121835503763462),(11,102816082419832),(13,544997684231667760),(15,544756488992059502257465597999),(17,1612415116274950179),(18,428),(23,1360113478899417102),(24,432),(25,14429642876),(26,100616455217266),(27,32040297801453765893636102),(28,995415378846400626),(30,85772108693537),(31,103371201042077302919839766),(32,1425454),(34,1035941176207073312),(35,13892763793),(38,1277980),(41,14429650968),(42,8671005645374336917646),(43,837755302798901281),(44,1360113478899417126),(45,684626315781218328),(48,1058448728514576526),(49,62126433886240),(52,413),(54,8782565638935489725668479102959648),(55,8633913964754291793975),(56,1753174),(57,8523238035251434717299),(58,481917599077490714),(59,11142481997694742421518),(60,119311441264664),(62,1360112928808026126),(63,175925618933792),(66,517964540790104090),(67,96217804783761),(68,175925887369248),(69,312047499297970129331802322202770304161591971738107910),(70,420),(71,842266599142613106),(72,1441220604195176480),(73,96218006110353),(75,1396146674501730326),(76,32989040082969),(78,68723436552224),(79,175925887434784),(80,12765845015779298992207),(85,1932094273424539674),(86,100615784161308),(92,416),(94,7896026206651135754386),(96,71032915284523648158122098),(97,940931148534666677370927677496),(98,120960775880785),(99,45944494352646817999749144),(100,968376734557823090),(101,1396146674501828646),(102,7859263322892843270280),(106,1441184320109912089),(107,777497073694395528807916650523),(109,14161666199),(110,777520040665255825968759955489),(114,1441254147554672672),(115,111830250545370408382062647),(116,100059585044512),(120,8634062628076712738963),(123,1396146124410372118),(125,1441220603993653277),(126,8523359635189950996526),(127,563016481593032760),(128,544983387359035417),(129,66497783078335928956305556),(130,102264782405689),(131,11806479219253095694365),(132,66524144861216),(133,4612231017761558331496),(134,111229809129352856005836879),(135,120409006759994),(136,8486322008206566809616),(137,424),(144,11437499272096421175318),(150,14942407690241203429452),(152,986406528444735633),(155,86322065899544),(156,837755300114530336),(157,87971467567251),(158,1823976541990764550),(161,203417369329699),(163,1368210),(164,1400978),(165,1466514),(166,1859730),(167,930978063257944152151251673116),(168,14905419600110310195234),(169,1384594),(170,1417362),(171,1482898),(174,8154442781860782784658),(176,14228750536),(177,119311441690777),(178,194621209362531),(181,127005338443921),(182,2176927492972508094490),(185,255045873156951779398740230154),(187,1414163272303001611),(188,10847144907794660253702),(189,411078048925814595148352666896638757109794),(190,1841990940500246534),(191,563012083009683516),(192,1824012830304206920),(194,247603725516224686323537100806),(195,1925266),(196,134152364900435),(197,8486322024703603441686),(199,411078048925822023393198867443441444667426),(200,10847144921538958262311),(202,4612231017211802509372),(203,981870490875019297),(204,1751918947952836614),(206,4243016879570600337430),(207,63144820480378256494269480944506732578),(210,4243215057748501389391),(211,64383085321286005657092240),(212,1441220608355901472),(213,1058465223873781958),(216,4612203994514123972650),(221,4464621020979418177569),(222,247605539200129040543652315146),(223,6369444173129812637842476311650351),(224,544999334170386520),(226,1098998718152204402),(227,563016481593065532),(229,563012083009585200),(230,14564384972),(231,12617998493),(232,100065759166496),(233,14430126233),(236,4026925088),(238,247605841542286926641138581510),(239,98967926169768),(240,14942272559708702466054),(241,8338914727845095194738),(242,1035894442466934840),(243,544997684231733304),(244,4169432579003828797472),(245,1441251946517626912),(246,11806956639300933353504),(247,1058466873409659082),(249,819738702582046743),(251,3758489632),(252,8782530964222715566986650928168974),(253,91282533294879697443012622),(254,1441218403963764753),(255,463919145969901590),(257,128658296356969),(258,563013732679901244),(264,13577348635934796931113),(265,563012631691485213),(267,34155954825249060334985233),(269,58830449360938),(272,134150821666930),(273,11806848545763050848288),(276,124258908258418),(277,4169428079254035374094),(278,846820507706571121248212541495),(279,127008761249990),(280,11437373171306787553299),(282,95667175784480),(283,282280555164959807612756787240),(284,4026990624),(285,7870322672225898957079418149060642),(286,14429642872),(287,100616052613262),(288,62126165450784),(289,6936818041063652671602),(290,95667175751712),(291,62129386946608),(292,20771641885508445931559939152342745122),(293,100617327632498),(294,14429601846),(295,4612167936026800947247),(296,950359589014364275),(297,4694475664285441633123424192337446827991564322),(298,113257550340174),(299,10537361528),(300,91268995489841),(301,1349350270884799217797039792347705817379946530),(303,563013732679770189),(304,481935193277063238),(305,4612231017210795745367),(306,1441214007192518703),(307,115461137539186),(308,118211191816345),(309,80268308635680),(310,11437526309087280939033),(311,1441218405239021600),(312,47834259308566),(313,4464621029226359218201),(314,4026990640),(316,767611684168065468537604784168),(318,2535598340524442599377111775199264),(320,321),(321,112),(322,91268994965550),(323,14429937710),(324,129205167054990),(325,11806735941478715457568),(326,819734304602423328),(327,828762946816860199),(328,4612194984015730008106),(329,11806970151753713795104),(330,12550643862),(331,927809700140638283),(332,117270416733627991049125920),(335,13355924648407215857675),(339,837769593967476787),(341,111829918476949987696984103),(343,116009215434899),(346,1490998),(347,100615851237521),(348,1040432131384664214),(350,14228791441),(358,1414163272303001642),(359,1414163272303001626),(360,940939013525403961419945697309),(361,32438948806682),(363,121510733422799),(376,11585118260682304167978),(377,986406526230118514),(381,98967590625448),(382,6973711529761297465501),(389,463901001343385614),(390,12618090910408166268998),(392,52174531574135881641439197620817240110),(395,8634062628076712550547),(404,2515288693821595278891962281033762),(417,14832853192),(419,98967590600871),(421,12618117929805699014681),(423,37783396492986989851140125),(426,1053921485226065969),(429,120410953375858),(436,14429937839),(437,12550856818),(440,134154512908402),(445,129208120270962),(450,114910240563337),(451,1666451723256750181),(466,1540279456911474710),(467,128657693171867),(468,15705333875),(469,1630361895557537869),(473,13577348635934461648913),(474,1058466322848104590),(475,846779544618819726),(476,1558295504352788506),(479,3383355),(481,120410819158130),(484,120410684416114),(486,8523413677836462268531),(487,981863889644036125),(499,827014676889565655717609332750),(501,1053944570674798635),(504,15436898419),(509,8338910223695174844530),(510,124259042738290),(517,53175488817531951890484527190117826592),(521,101167351881842),(532,986399381619105906),(535,6863013045421294633075),(537,121510196109427),(539,10469253145),(540,124256894992498),(546,12282208403),(547,8338874179505261527154),(549,11142297321521979711530),(554,83572681875485),(556,13872514559911175979064),(559,968376734692081697),(560,134150553231474),(564,113260167282749),(571,13651113095330943262770),(578,80274012774425),(581,1360149213027319846),(590,69521019991610430659412083),(596,940939013525403965817992208413),(600,103371275130819516299927622),(601,995410978651922546),(603,7708226811039945284971416212938800),(606,68723436568618),(608,846820507706404471567714803734),(611,32438814507037),(612,1892498),(623,69521278376644494559953011),(625,124255217016946),(632,827013467521006130438660022286),(637,7600743172038122463310),(638,32989308665882),(639,120960977100914),(642,481918149437308975),(643,7505070978810781986970028349177906),(648,194620672491619),(649,194621209395299),(650,6899902032168378056819),(652,15705358563),(653,916146359718113035512695357490),(654,563012079788089376),(668,11745312913),(679,1058448728514576498),(681,463901001410535438),(682,124259511984242),(684,32989308600346),(685,102265051283517),(686,747786514412194790885234630746),(690,544997681010171936),(692,103366643630194),(696,12282183833),(699,517946946456313882),(708,108203325485551235583762470),(712,61146921975065661993044060364001869858),(713,846820508149126327687409426454),(714,1035930178675212344),(718,4243233054552609906714),(726,12215132217),(732,80274012774429),(733,33798608172834084806772845579677294219875745857570),(735,30790016974870),(736,517946396499173398),(737,517946396431851546),(742,981870488727281691),(749,931043344219167655751412285492),(750,10884029392041627942946),(752,85771571626017),(754,93695994163116321169399833),(772,1035945575932575886),(774,14315123789751604543522),(778,15089887040847405711394),(783,3547451),(789,3318049),(796,3186983),(803,7383589410300383433029353218596896),(804,11585073225236054728730),(808,3547439),(809,130872972157180921396854798),(811,3187043),(815,3449143),(819,12349530272),(828,3547457),(839,11806479219253901197359),(840,127008090284239),(841,15436234854),(843,13577366650333038239821),(846,12215058489),(847,3514703),(852,1196144),(855,12765664862997775466522),(859,32438814482449),(861,13208413754460270772294),(865,3514715),(868,10470178844),(869,1196152),(870,15704670314),(877,127008761372879),(882,12349530258),(884,3416427),(886,3481963),(888,213862125977699),(890,8486430116046624153744),(897,103367400792108542871592982),(899,128649974456375),(900,6973639401789924311054),(901,3449203),(918,14315123789751940145186),(923,1053944579131490446),(933,102266795671609),(950,10201743384),(984,842272098311438490),(985,931000430673260010152024014902),(988,12483444794),(992,13825622094),(993,10335035415),(996,14630928474),(1002,50031738830877),(1006,8634112174271495790767),(1010,87971266240659),(1012,113811735830679),(1014,13893189777),(1020,8486488680436113793171),(1021,563012079787966481),(1030,1058448728716075162),(1040,963872585039945786),(1071,7261682063566961941832633420562511),(1073,2214813719),(1075,94016633266226),(1080,7505070978808051422927532427984912),(1116,517946396431958042),(1117,842273746773524627),(1118,196819561537571),(1122,299615645461810701747874029590),(1124,118761685926041),(1125,13577366650333239574575),(1126,103366643605651),(1127,1441220604195176496),(1133,102816485294234),(1139,113811198836883),(1141,120407060586646),(1148,12214730809),(1150,3481959),(1151,1396182408629731366),(1154,12483526717),(1166,1360113478899384334),(1169,1035941171509780551),(1171,309519165923712734181814820878),(1173,1441214006924009504),(1178,10738622606),(1184,11142315338119512449038),(1189,118209782169742),(1192,886401642377635721902182555727),(1193,481918149437284378),(1195,1657386792527716369),(1198,116010826260627),(1200,702645112874147868),(1201,8634112156672665083962),(1202,1035941725963935914),(1203,14429659278),(1205,113811198836890),(1209,1441184870067208224),(1210,3481935),(1211,91277847448039477437923375),(1215,3416379),(1218,1196156),(1219,102265118744634),(1224,3481903),(1232,2629943),(1242,3416445),(1249,12282151058),(1250,12550627418),(1254,113811198787734),(1257,120410952958099),(1261,1896072624640409638),(1262,1040432130981970062),(1263,8486484121853924925523),(1267,1035930179346415677),(1270,128653330300989),(1271,13208413754460270542886),(1275,118761685950611),(1280,3481969),(1282,15906513068),(1286,8634058125027579388046),(1290,1053962723422486682),(1299,87971467542675),(1300,1544801199621603384),(1309,3416435),(1311,13651153631026661179442),(1314,10201014327),(1320,13208332681418425950255),(1321,10738581531),(1325,13872496541113814548536),(1326,108202661326189092844003375),(1330,116009215410323),(1339,927808051544481870),(1342,14698340512),(1343,9664077871),(1347,1035946125889749142),(1350,3449191),(1351,12282159128),(1352,120409074057386),(1361,981900729727025307),(1362,14563885206),(1363,12416557208),(1368,13872496542762007986201),(1370,1053941280395296874),(1371,14832320654),(1374,120407261913235),(1377,1035928531555958934),(1378,1035928531287408787),(1409,12550611091),(1424,7505387856700126030729720984199195),(1426,13356005721448725102666),(1432,96217536315537),(1433,113809722359953),(1437,113812004118673),(1441,1396146674501828630),(1445,3547447),(1450,129207784399023),(1455,10335993889),(1456,3514711),(1457,10537353358),(1458,10469900349),(1462,113809990828177),(1464,12550643854),(1473,113810192154769),(1479,114852565094406983399596124),(1480,8670987648019868377263),(1491,69518843095631657204834336),(1498,972895730301067417),(1500,1040445877025063113),(1504,11806479223655571611689),(1509,16443408573),(1514,15089945614031377539106),(1517,101167351947411),(1527,1499282),(1534,12618090910408166268950),(1543,108202698242195238399959087),(1546,1466519),(1557,1040432681274695830),(1558,1053955570891857998),(1559,11745247374),(1565,118210050654355),(1566,14429642776),(1570,69520097640890996886749299),(1573,837748699420827695),(1577,11437499272096421175334),(1589,119857036320858),(1590,100616455323795),(1591,120409141239968),(1593,1040455773099507878),(1602,10268885134),(1603,12282175630),(1609,118208238690451),(1611,96217066496016),(1613,14429905042),(1619,1058470170803527855),(1622,1053962723153674387),(1625,13577348635934797389872),(1629,111829881506892948957519927),(1636,8043618171438351753274),(1639,83572682334295),(1641,14698209435),(1649,70730646931632093518160014),(1652,13872987473606244515896),(1656,1058466322848276625),(1660,1053944575439527979),(1661,119860794867915),(1662,103916131229846),(1663,1035941172315086919),(1664,100616052646035),(1667,127008760987814),(1669,126452159619177),(1671,100617059229838),(1672,11745280145),(1678,113811803005103),(1679,100615649910926),(1695,981870489063325789),(1697,247606446115881703097323814922),(1698,13872496542763753201720),(1703,120410617364555),(1711,12282323095),(1712,1053944574902657067),(1713,8486430115490425069607),(1716,101167352037529),(1718,1035927977906790439),(1719,8670987648569691291822),(1725,11806970107764993884208),(1729,1053944575707963435),(1735,103366643679386),(1741,120408805474451),(1744,827013467077969007503118884911),(1745,10537345171),(1746,8486466127797655748697),(1751,8634040080387332194393),(1752,12550856883),(1776,103366643867802),(1777,12550627356),(1780,120410953146523),(1791,10537320590),(1800,13892968594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2567496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15640d781b503b9 0xafe018861f059e 0xb060e384d90099 0xb0e0a6814b0871) (w 0x102163c433022d 0x6840ef42c98e6e 0x13320d0c2070412 0x2c4029843709ca)) (q (w 0x78a0efc11f022e 0x53436482b50b86 0x34c0718de9021e 0x77e08f89d303be) (w 0x43c36485c30569 0x274c06980e31bd2 0x78e0ef835b023e 0x1b240918c3d022d))) (q (q (w 0x40a104c11f13a6 0x23aa04ac4e5012a 0x8240ab80950162 0x274c0ef842303c6) (w 0x24142bb4095823e 0x17c0d180208207 0x340464d402180ba 0x69c0b0405d823e)) (q (w 0x47c134848706ba 0xf202fc1630162 0x586277844f03a6 0x58e08f8c930909) (w 0x14c0e9805f02b9 0x58464984eb02c6 0x17e08f81cd0a16 0x142c251848500f1)))) (q (q (q (w 0x1e608f84ed1926 0x2c40e98aa3022d 0x58608f815d807a 0x17e0b0807900bd) (w 0x259c1c282bb01a1 0x49c0298c3d0946 0x174006815702a6 0x57402f811f1926)) (q (w 0xaea02ec095023e 0x33c00e8c9b02ae 0x232422980cd084e 0x2c4251811f057a) (w 0xe416381d2803b 0x128c00e850b1666 0x121a00ec11f0162 0xbbc0e3405f858e))) (q (q (w 0x2dc019823d0f72 0x142c269803900be 0x3fc223405f823e 0x11fc0a6869d0066) (w 0x123405b80bb047a 0x2a9400f84368067 0x1040298039039a 0x7402f80331a22)) (q (w 0x47c6498436803f 0x1a7407f89848067 0x7c0198c9b0d96 0x74029805f091a) (w 0x7341de8020803f 0x2ada010c11f0942 0x142c49a8187074e 0x7c02587ed0042))))) (q (q (q (q (w 0x72a00fc01d023e 0x28142be86cd04b2 0x51c0aa89850d52 0x861f6814d0292) (w 0x47c01080b70235 0x249c2be8ab48043 0x26143548215140a 0x1ee40ab815502a6)) (q (w 0x1044fb814d0292 0xaf4010803b0092 0x101c67d81cd07da 0x17404a801f080a) (w 0x8603788b4803f 0xce2bb831b0b81 0x7201cc0c30bd9 0x132200ec01f0262))) (q (q (w 0x1a4c08f801f1876 0xda402082150aa6 0x2dc401d824d0d52 0x17608f801f1876) (w 0x117c364801d0b71 0x47c00f8c3b00ba 0x7e60a8a90803b 0x25a02ec1570585)) (q (w 0xe44055405f8546 0x96c4ed808c80df 0xa4015821a80f3 0xae0e180408053) (w 0x10204ac2eb031d 0x1a742df406180c2 0x2c60b380968157 0xc4205bcca70081)))) (q (q (q (w 0x16ec04440c38632 0x28ec153851a8113 0x19bc20540cd8172 0x33e05c897f00d2) (w 0x18ac09440d18a3a 0x4c620a834e8253 0x9f20aec1a11855 0x177413c416185de)) (q (w 0x1b6106806c82c7 0x5f6289817d0da9 0x1f603e83eb1239 0x5760c182b902b9) (w 0x19220c7c2b301a9 0x68640c88b505de 0x20c43a580ff1065 0x1a441b181aa8347))) (q (q (w 0x148c29285a0834f 0x22b406888b48357 0x58a0e1c8911032 0x73617582e9043a) (w 0x7bc1a182d71771 0x73413741d38742 0x41328178839b 0x2f5430686ad0c72)) (q (w 0x19bc13a8219043a 0x60128b6100d2 0x5e609f848b0fad 0x12da0efc51d10b9) (w 0x8441f782490636 0x20cc2c182151196 0x207c418882b105a 0x1a439486fb104a)))))) (q (q (q (q (q (w 0x274177806c83c7 0x20b444488af1ac2 0x654419406d8062 0x7be418882b105a) (w 0x82647c82a50041 0x42415285650399 0x22043e788110466 0x197c034866f1136)) (q (w 0x76c19441cd811a 0xac418c8cb30b4a 0x1e0411ec54d055a 0xacc3c2877d0ed6) (w 0x1e343cf823c849b 0x16142cf425b8ab6 0xa3c51f42698756 0x121c1a4840d13de))) (q (q (w 0x4b403880b3176a 0xac42c5858d02a2 0x6a414d874b020a 0x2a3438585ed0216) (w 0x1534246866f0e32 0x20b40e08069011a 0x171c41287b71052 0x18c11e82408167)) (q (w 0x185438a85da8353 0x149c29285fa8383 0x99e133834684f3 0x9f644f870310f9) (w 0x7403884910375 0xab42e980388377 0x1fe10e807e8073 0x1fa0f6c28103d9)))) (q (q (q (w 0x33c454407f8542 0x12f44504281910a 0x1f4c14887e2851f 0x216a148c141028a) (w 0x171c43e42a389f6 0x5f2153c5b110fe 0xa8c52d417d828a 0x215c429885b148a)) (q (w 0x208c381881e8573 0x9cc41842bb9052 0x9ce414882d0ee6 0xde05380371975) (w 0x1e215ec8e71c21 0x1e6659844b03ae 0x75e1198cbb054d 0x214c42d8a7708ed))) (q (q (w 0x1dec15485e4854f 0x53c3d542a990fa 0x10346a7821a829f 0xb0e046870b0b6a) (w 0x1d9c3a282d10ead 0x314c15585ec858f 0x9ca155c2330b8e 0x153460742739042)) (q (w 0x20b44148831103e 0xb4655e8186859f 0x20c4625854d00f1 0x194441287b7105a) (w 0x5c403486fb0062 0x22d4254887c80f3 0x29c00742d59062 0xaec0d28351014a))))) (q (q (q (q (w 0x2d8434f8823103e 0x228215dc0250d86 0x20a444f89df01ce 0xb5e2a6822c81cf) (w 0x33fc43f83f504c1 0x986457876710ba 0x4b407f827f17f9 0x97c00485110da6)) (q (w 0x20c441185c704c6 0x945b0882d1066 0x3fe0e480408013 0x102028c1f100a1) (w 0x60c020412d840e 0x12602480408307 0x1020e4c2010081 0x7c4622404f809e))) (q (q (w 0x81e0f88ac28403 0x10212fcc2f0081 0x325c020427f9722 0xb8e4e6804085b7) (w 0x10217acd0f0081 0x277402043019a3a 0xc1e6888040860b 0x102184c7dd0081)) (q (w 0x7c424e430f99e2 0xc4e0f88ac48623 0x10218ac1f11add 0x24c02042438486) (w 0xc7e40680408127 0x1bd2190ca0d0081 0xbf4020432383e2 0xc964b5804085fb)))) (q (q (q (w 0x102078c1f101e1 0x1fa402043279662 0x8d60f882348653 0x912144c2890081) (w 0x2594020424583e2 0xcb62a780408657 0x102197cb550081 0x5c02043318a72)) (q (w 0x5ae0b58040802f 0x102039c0730081 0x21c020405580aa 0x62e0f8818a810f) (w 0x102060c1f10181 0xaf4020415d82ba 0x7c600e80708083 0x2f600e811f0179))) (q (q (w 0x89c2e281890749 0x36bc0808ab10146 0x2d84034871900e2 0xa120c4c783004a) (w 0x2d2c62981f702ce 0xba40e042858062 0x8e438c821d0432 0x70615280690212)) (q (w 0x2a34118817d14b9 0x5f6018808d1696 0xed210ec5d30005 0xc2a15ec04f01c6) (w 0x34c16581150076 0x26c05382bf022b 0x2d2c0b888ff012e 0xa9413a820f0062))))))) (q (q (q (q (q (q (w 0x7a61fa81e8857f 0xcc2165c13305a1 0xa12185c74f130e 0x342c3b381c10092) (w 0xc2c04887e3112a 0x42411c821f120a 0x19bc13d80e5054a 0x19bc072856500d2)) (q (w 0x28a2142c27b00d2 0x7a2199c34b092a 0x207c3a7854d043e 0xcca0f4c829105a) (w 0xaac3c5433386a2 0x1c645a5870b1b4a 0xc404681e50202 0x1a741398233077e))) (q (q (w 0x7408f827b05a2 0x102080c28503e2 0xcde1428335823e 0x21fa15dc7b70575) (w 0x294053885d001e 0x314c15581450a6a 0x1c6415d81d70242 0x1a7c0188b4b00d2)) (q (w 0x23438580250d86 0x794385838701ce 0x740808337011a 0x39e152828503e2) (w 0x40615e830f0079 0x1e2c17786970439 0x3514199848f0a4e 0x19bc15282d703ce)))) (q (q (q (w 0x1a439487190df6 0x8c0128b61045a 0x20a2c08d151a 0xbbc051826d0072) (w 0x51444088a10f02 0xae411681bb0046 0x1ca45a58b61151a 0x94046866f0e32)) (q (w 0x9cc08080690062 0x7408f84ad05a2 0x39c152828503e2 0x45c2e282208003) (w 0x61c00280a91a8a 0x8b40dd81448047 0x47c01182730572 0xa9414281f1003a))) (q (q (w 0x2d84034871901ce 0x602011c337004a 0x67c0a884d509ae 0x233c01c81bb0432) (w 0x21d442982ef1782 0x1f3c440889b1142 0x1c6439480231052 0x419b80690cde)) (q (w 0x33a2000c2a5050a 0x2282011c8330b8e 0x4840b88467147e 0x7940118c530466) (w 0xc45a580690e32 0x162073c08d0e16 0x29fc03c8275058a 0x2d2c0b880cb0ca2))))) (q (q (q (q (w 0x99442b40598062 0x5b40da82c502fa 0x16402382cf022a 0x32c04b809b014e) (w 0x1a4337811f02e2 0x23454680311696 0x42b082a501ce 0x2282023c28503e2)) (q (w 0x11c414889b0d1e 0x4034866f054a 0xc1c05486ca8003 0x22b413d828b03a2) (w 0x11e17780690cde 0xc1c198807b0d95 0x178202cc21f0eca 0x2a4183811701be))) (q (q (w 0x1644678a450d96 0x19bc4568047023e 0x8cc289404780d2 0x29c00980f714a2) (w 0x8ec11886570332 0x99448e81b503e2 0x35b410a848b0a3a 0x2a3445a82ef008e)) (q (w 0x23433786511696 0x158413d80690062 0x227c44887df1062 0x1dca000c001115a) (w 0x25c04d80a3064e 0x87c096874f02ce 0xc45a581f70416 0x149c29085b08027)))) (q (q (q (w 0x87c024874e808f 0x662009c1f70026 0x3dc11880a702ee 0x4ec34940798476) (w 0x241404c407b8256 0x266099812f0f16 0x7da065cc930991 0xc2c48240e7843e)) (q (w 0x20b40848239043e 0x40613d88310e96 0x70a065c12f0195 0x241413d8239054a) (w 0x42b081010196 0x42400980708213 0x4e416827b0e96 0x38c26682af030d))) (q (q (w 0x58a084c12f09ca 0xbac174818d027e 0x2d2c11c81f718a6 0x23438580470062) (w 0x1f7c04441158466 0xa94150829d0186 0x1c2c02380cf022a 0xc4046866f0c3e)) (q (w 0x15840098233077e 0x22009c0010a62 0x14c42b080898212 0x4009882503e2) (w 0xcc408780088187 0x30c3ca81250e9e 0x7c42988561104a 0x1322004c0010026)))))) (q (q (q (q (q (w 0xa942df87c301be 0x95c3e140c38466 0x9c400c81e0819f 0x1b4c067803301ee) (w 0x21f420a8cbb0a22 0x158408480c30fbe 0xc45a581f10a62 0x66119808d0e16)) (q (w 0x1f0c069890509f9 0x30e11982a50b7e 0x17840d080d30661 0xc430f80190186) (w 0x24009800104f6 0x4ac09d89848013 0x95c3f286ca8027 0x4dc08b40198256))) (q (q (w 0x1d9a061c09b0146 0x1e72067c7ad024a 0x159441640df879e 0x94a087c0091062) (w 0x234150829d05d6 0x22b4120851d00c6 0x392095c7df1122 0x9ec2b283bf0cde)) (q (w 0x8cc095810f0012 0x42988561021e 0x7d40fc410f8012 0x34c27e88b9063a) (w 0x314c023813f16be 0x2d2c385809b014a 0x7c4018808d0b7e 0x224482412b8466)))) (q (q (q (w 0x4298856104ea 0x2094152810f03e2 0x226004882d042a 0x2d2c30f81bf119d) (w 0x222096c2ef0cf2 0x43c00482a50256 0x4f420c85b48113 0x3dc32b816f0a22)) (q (w 0x6bc3e181510c1a 0x13f4166817701a6 0xa745a5861f0e16 0xc4046831b0542) (w 0x1f7c44882330256 0x43c0f880891062 0x2400085310ac2 0x13242aa80068013))) (q (q (w 0x24000808986f6 0x2610a85a08003 0xb8a07bc1df10ad 0x73444f40ed81da) (w 0x8641748184821f 0x8e409f817500d6 0x2d2c629812103ee 0x1c2c11980470062)) (q (w 0x1a4337807f011a 0x38c081406b853e 0x26c019410381a6 0x47c08d811901a6) (w 0x4de17b8d428257 0x76414e82190379 0x2c9401681370472 0x20b403f88330362))))) (q (q (q (q (w 0x209441489631056 0x2e437480690cde 0x1fec3ae41378002 0x824035413b9142) (w 0x2e4374827b054e 0x234385850f0b6a 0x262035c2330002 0x9ec020832b10ce)) (q (w 0x15da04cc1370466 0x1a4337826f01ae 0x8cc00080310c3e 0x9ec035810e81af) (w 0x4dc00080990502 0x1a4337827b01ca 0x13c41fa887080d7 0x4ac01d804907ce))) (q (q (w 0x1d2c01140998a0e 0x1a438c827b1062 0x48408187c28047 0x2d2c13d82090207) (w 0x403580230062 0x2264115875e821f 0x264066412190aa 0x8c1198335021e)) (q (w 0x9ec035801d03e2 0x23438580250d3e 0xc64629406b8002 0x8cc282817112ee) (w 0x1674431819c8133 0x9ec14940cd836e 0x43e00080690cde 0x8cc0db8099051d)))) (q (q (q (w 0x5c403c81f08133 0x2264087812d05de 0x11c04c87d31152 0x1c2c03580230466) (w 0x2343288b4b0c3e 0x1eaa011c0010062 0x35c52282ed0032 0x662988115054a)) (q (w 0x37c6358a270f91 0x1ae0f8811f0552 0x2a42df82a50d95 0x8cc08f81170f86) (w 0x2942b3803680f3 0x22e401986af005a 0x50c65d80250d86 0x23438581f1082a))) (q (q (w 0x1f0c03c80aa805b 0x9ec035802d01a6 0xb611980311696 0x6601180190201) (w 0x123426980c50395 0x7bc0d18b8f063a 0x1ca408f827b1062 0x4415801900d2)) (q (w 0xb2019c833105a 0x14c413d82090206 0x1240188b4b0046 0xcc00080190256) (w 0xb60a081788033 0x20cc2c182f90b21 0x24ac0318565053a 0x1edc415882d042a)))))))) (q (q (q (q (q (q (q (w 0x1bec33780230a62 0x8e000801900d2 0x11c45180d11151 0xce046870b0466) (w 0x12f445782091255 0x8c1198033036e 0x64034866f04f6 0xebc12440238002)) (q (w 0x20c43a58b8f0422 0x20cc10a88cb0b06 0x9ec412882b105a 0xb403487290df6) (w 0x6400080310ca2 0x9ec1048d7a8067 0xcc00080690cde 0x640198023019a))) (q (q (w 0x187c011803301ba 0x6600c80311696 0x20b408085651061 0x26c05882c88047) (w 0xde18380490067 0x10440f89570e9e 0x20cc2c1827b0e96 0x1bec5a580011056)) (q (w 0x47c41680690062 0x2db43a740478046 0x924482898707ee 0x1d2c0f1821104ea) (w 0x160c0e586fb1062 0x11c10a883300d2 0x2094415882d0046 0x8e000827b0f6e)))) (q (q (q (w 0x24444a8d0b0381 0xa4400c82090042 0x9ec034866f01ca 0x902023c0230002) (w 0x1a433780e50412 0x1e60b7809680d7 0x9b41a586390321 0x1fc3c580710c1a)) (q (w 0x225400988b50196 0xbac48280e50fc6 0x2d2c5b082ef05d2 0xc401282390cde) (w 0x824023853100d2 0x11e000802304f6 0x13c00080331909 0x11c13d806a8067))) (q (q (w 0x147445440478002 0x4943d2406b9146 0x2a4366407f8ebe 0x19bc6bd8355060e) (w 0x2d2c01b409180d2 0x54201bc0010062 0xe410c821f0252 0xbbc13c88cf1782)) (q (w 0x1c6433780f50026 0xa04cc0bf0e52 0x1d4c3a281bb09ba 0x9d413c8449043e) (w 0x33c0bf82050072 0xdc0198099120a 0xa4413d82090122 0x1bec33780210046))))) (q (q (q (q (w 0x2d2c03487290e32 0xe00080470062 0xce3b381270f15 0x17141b882af05b5) (w 0x233c102821f04b2 0x89c0b3803305de 0xf406185bf012e 0x640018189006e)) (q (w 0x9ec104801d023e 0x1a433780210046 0x11c0f880311696 0x33a001c2830002) (w 0x48c3d340138026 0x19c16940218f0a 0x9c0ee81990b7e 0x183436a81650436))) (q (q (w 0x122c00881690c2a 0x22546c189771282 0x233c6bd82e905d6 0x8c00c821504ca) (w 0x194401680690cde 0x4600180010062 0xa40ee80a700f1 0x83c396865702ca)) (q (w 0x12f415f8953041a 0x22b4177824f05e2 0x222445788a31ac2 0x6413d82090022) (w 0x187c5a5811f0046 0x7c40188651005a 0x60018001008e 0x8a2001c0130065)))) (q (q (q (w 0x7408f83fb14ca 0x4e66481c68023 0x663af81270f05 0xad200ec32902b9) (w 0x2c8435740238002 0x23438580250d86 0x9e20a80b90dd2 0xa645483550139)) (q (w 0x13c17a80ed04bd 0xe6194811a806f 0x20b43a7810501cd 0x1340c782d4808f) (w 0x63c3ce406780a6 0xe2c357887d0ef6 0x1ca403380710c12 0x1a433c861f0d86))) (q (q (w 0x37fc01b8031004a 0xc1c02382e301a6 0x8c0278329190a 0x2a9c0cd8266806f) (w 0x17418080350106 0xca41718c85006e 0xe201ac023009e 0xd408f82b5009e)) (q (w 0x338c19040358002 0xd4027801c806f 0x14740d4401d8046 0x81c0408200806b) (w 0x18a01cc0bb1296 0x1aa4111851d047a 0x19bc0a487b90d26 0x194401680690df6)))))) (q (q (q (q (q (w 0x932033c01d0062 0x18c1208961020e 0x2d40028dff190a 0x1a437d866f00ce) (w 0x34c68f4067803a 0x19c43e86cb0d5e 0x1c41c386090716 0x1b0c1f883150072)) (q (w 0x8c046870b004a 0x194a033c01d0ac2 0x5ca03cc2b3151e 0x1b2c0da808180ca) (w 0x1e44188891113e 0x2474017825d03aa 0x12c53f8245046a 0xc432880670076))) (q (q (w 0x81a033c01d0046 0x745f780b50496 0x2fba033c0670046 0x19c08f80798626) (w 0x2262033c01d0046 0x221441588a3006a 0x194401680690df6 0x131c4b040358062)) (q (w 0x4d40238a7f048a 0x24608d8dff190a 0x1e2a04ccccf174d 0x296120851d0566) (w 0x24405a80af0131 0x74011803900e2 0x1eac12b8b628073 0x20c44568215098e)))) (q (q (q (w 0x1ee201cc01d0072 0x6e441288290102 0xd412e81d51282 0xbc67c8245046a) (w 0xec02581fb14fe 0xc432880670072 0x89c03a4039803a 0x1d608e820701a6)) (q (w 0x1de01d804b00ed 0x41201ac035114d 0x20c41208091015e 0x2940364081905a) (w 0x20403a80af0002 0x7401c8067006a 0x58445a40758046 0x20403a8891115a))) (q (q (w 0xb403380350072 0x7401180310ca2 0x1d605786528073 0x12c03b8a7f008e) (w 0xc432880390076 0x740338023006a 0x46c05a86cc806b 0x34043664039823e)) (q (w 0x47c01c804b00fe 0x1fe4c380568073 0x46412b84950b29 0xc6c1768a8f015a) (w 0x2d4069807f12a6 0x47c08d823f0232 0xd400e803903e2 0x1e5203fc0670046))))) (q (q (q (q (w 0x1d3c3dc81251a02 0xe403f804b00ee 0xd40188651023e 0xd600e80670046) (w 0x2412383b10c8d 0x1bdc28885b10bce 0x5ec30a82c50daa 0x19bc37d86510e16)) (q (w 0x23417482eb0562 0x18c12080690062 0xba404a4009842a 0xc403182410ca2) (w 0x12c0fd4067842a 0x334c68f86510076 0x341c264803102ce 0xd41d483cd003a))) (q (q (w 0xf2425984fe80ff 0x98c37882988103 0x20b44198823042a 0x22048c7b7104a) (w 0xa0c28e87e3112a 0x69c0e980710122 0x1584298801d0002 0x4c43b44009806a)) (q (w 0x1a048c78b0ef6 0xd400e80090182 0xec64381048013 0x1944416807d0482) (w 0x19c14140958062 0xfa204ccdaf036e 0x262052c22f0802 0x2941a4830d190e)))) (q (q (q (w 0x50c04a807d0076 0x1c2c2ae8387082a 0x1c40b38b610ca2 0x341c0128031011a) (w 0x74000807f0db6 0x241d483cd0a62 0x41203ec023006a 0x9040b3829b1ad2)) (q (w 0x19a03fc82d012a 0x1ac28e81b7112a 0x194403f806d005a 0x14c400e80010062) (w 0x8c01a807d0012 0x22d428e88ac8013 0x260048831003a 0x7418a8d9b0299))) (q (q (w 0x400482b5023e 0x1ae68084c880cf 0x4e48280131065 0x9d4079829b17b5) (w 0xa0c04882150ae2 0x7c400e80130246 0x24140338007009a 0x2415a811f00d6)) (q (w 0x212036c0350002 0x21f445a85cd1a7e 0x47c035806d1062 0xad4033800703e2) (w 0x19e01a80090002 0x8541328583096d 0x1b6415882d1066 0xe403b8a5312a5))))))) (q (q (q (q (q (q (w 0x1ca4328890500da 0x1a4018866f0df6 0xad40358067003a 0xd4004811f0002) (w 0x12c11f8788803b 0x743d585e10246 0x2415a811f00d6 0x51a004c0350002)) (q (w 0x2bc193401d8ff2 0x60c00e84de806b 0x7600480bb085e 0x2740ec823d03ed) (w 0x243fc801c8073 0x20c40598832803b 0x1d9435b87aa8097 0x63c02d405980b2))) (q (q (w 0xb2c482804d03b2 0x42402c83bf0cde 0x30b408540598096 0x15344a8825510ba) (w 0x22d202dc11311fa 0xa402d87650ff6 0x2402580590276 0x166011801d00e2)) (q (w 0x1a4c3e08ccf03fd 0xc1c01a809b016a 0x2400e807100b2 0x87c3a2401d8046) (w 0x14c02381f701aa 0x20c222829b0ae2 0x2a1c18384df12ba 0xc433c80230176)))) (q (q (q (w 0x1d3a023c009003a 0x20c440f88290766 0x280401c40538012 0x44c47e854d117a) (w 0x3c032800c8073 0x1c0c0d289ef002a 0x87c3a9875706a2 0x2d844ba85610072)) (q (w 0x153445e80250d86 0x22a006c11311fa 0x76c1fc839706ae 0x169401386bb04d2) (w 0x143c2c48cb303b2 0x2154426821f03fa 0x2e400480010ea6 0xc433c86ed1402))) (q (q (w 0x44c47e854d117a 0x3c4a8810c801f 0x2804004854d001a 0x1eaa006c11311fa) (w 0x8ac35b803b1bfe 0x3442d8765043e 0x1e02006c3070012 0x76415989e700f6)) (q (w 0x227c3ae821f03ee 0x28041838053001a 0xa8c260400d8226 0x36942c9400f909a) (w 0xfc007835104fa 0xe1c006809b015e 0x2d84385804700e2 0x2400e8025011a))))) (q (q (q (q (w 0x2a1a006c2830046 0x17200ac35b0176 0x34011801d8102 0x4e414d86e4804f) (w 0x11e22281868073 0x8e414d84130dc9 0x2fba023c047120a 0x4142f84059888a)) (q (w 0xc1c01a80bb1042 0x20c441480530a9a 0x25cc10f82c6806b 0x187c33c89050052) (w 0x1b0c03487290062 0x12417a4029804a 0xd40148049860e 0x1a438c81131402))) (q (q (w 0x3402c8027008e 0x6cc11b40298046 0x1f5415683b909fa 0x25cc0c9839101b2) (w 0x215c43c88ad1146 0x1e9c09c8889105a 0x402c80290ab6 0x9436180310cf2)) (q (w 0x9c0118009008e 0x9ac3dc400d801a 0x3401181351b36 0x2ec1888a86804f) (w 0xa600680230012 0x12c00480f70019 0x139407184b0806b 0x254412d4047825e)))) (q (q (q (w 0x4ec1a880470f56 0xefc37d809d006a 0x945b0811311fa 0x8d4176802900e2) (w 0x12c0068a7f03ee 0x248c023855a806b 0x2d840148071006a 0x240138025046a)) (q (w 0x4d453e4027801a 0x41402180748053 0x14c0f4874f0e0a 0x244168831103e) (w 0xd60068a7f0046 0xa401a800901ed 0x6a025c00d0046 0x11c3d5874507ea))) (q (q (w 0x9411a8b6105da 0x4ec0068a7f06a2 0x5403880350096 0x2401180270052) (w 0x29fc01a809d115e 0x56011800d0052 0x6e011813500f1 0x98411e4027801a)) (q (w 0x11e0898a010276 0x3400483231935 0x11c6d0404b8046 0x26444ba81ab005a) (w 0x44c03182411402 0xd428e8a7f0012 0xb60258071001a 0xb4416809d115d)))))) (q (q (q (q (q (w 0x54006802714fe 0x16448281ec801b 0xe2006c023001a 0x8c02c800d000a) (w 0x560998666801b 0x6c00080490569 0x1e0c1598d7a8037 0xb042f04023914e)) (q (w 0xbbc165805901be 0x16401e40278006 0x28040298027005b 0x3415a801b0226) (w 0x84c3a740278002 0x13400180df024a 0xad4013801d00b2 0x7600d800d0002))) (q (q (w 0x4840ca82570bc1 0x47c2b8823f0076 0x1114365402783e2 0x9c00c803d032a) (w 0x2804029800305de 0x3415a80090226 0x138c5f740038002 0xc02c803d0ae2)) (q (w 0x415a801d0a32 0x8fa001c01b001a 0x2608f800900a2 0x5200cc2b717dd) (w 0x99400980910536 0x134482812305aa 0x1b0c4bf89b50cde 0x1c01280b900d2)))) (q (q (q (w 0x124014801903e2 0x400682b50006 0xa6c48282748027 0x6dc3ea4015802a) (w 0x15c0cb8023009a 0x1a43378215002a 0xa400980490032 0x4e000800d056a)) (q (w 0x31b401e80af1385 0x2408f818300b2 0x3400082b50006 0xb415a40038026) (w 0xc009800d0002 0xd446d240018506 0xe007803f0b26 0xe84214814d016d))) (q (q (w 0xe8405b83f10002 0x6c445a40098002 0x1c1c22c400d913e 0x204c45388a90406) (w 0x22b2007c0690e32 0x9bc40d400d801a 0x94450a4013832a 0x5600088db05ca)) (q (w 0x200cc50f1141 0x3bc000401b81fe 0x8e16c8000803b 0x2013c0e10001) (w 0xb74000402981d6 0xd61708000805b 0x201cc2df0001 0xac000403f85ca))))) (q (q (q (q (w 0x11e17f80008057 0x2024c9c50001 0x2dc4000404b9606 0x15e047800080a7) (w 0x202cc8bb0001 0x9fc000405b9b1e 0x196466800080c7 0x2033cde10001)) (q (w 0x73c000406b9bc6 0x1d6121800080db 0x203bc7b10001 0xc5c0004079863e) (w 0x1f6637800080f7 0x203fc2fd0001 0xdac000408181e2 0x22e1db80008107))) (q (q (w 0x2047c5150001 0xa240004091838a 0x2661968000812b 0x204ec32f0001) (w 0x2a440004017802e 0x29e2b48000814b 0x2055cb3b0001 0xa1c00040ad8192)) (q (w 0x1ce0398000815f 0x2058c0fd0001 0x36c400040b3852a 0x15602a8000816f) (w 0x2030c0610001 0x15540a44001803e 0x4c1378814803f 0x2e617380348027)))) (q (q (q (w 0x2ee02b814b007d 0x2fe426885f10f1 0x152060c3f100c5 0xfea02ac0c1009e) (w 0x2dc03c40238046 0x13c03080368183 0x28fc00c4037815e 0xb9c01c82270586)) (q (w 0x19bc007800d0026 0x36046870b00d2 0x4e27083c30999 0x2405d8519003d) (w 0x661f8809c8013 0xb8c55b80db0999 0x3200fc01d009e 0x5450a81ad081a))) (q (q (w 0x3600e8019003e 0xc2200ac2e703a1 0x5a00cc0af00aa 0x9841738283032a) (w 0x1c4198805b0232 0x7e0578055001e 0x1abc02684d9052d 0x1860698027010a)) (q (w 0x4bc2d680fb029d 0xcc400f82610266 0x23f400c80bf00c2 0x44c33787190d86) (w 0x1540078069004a 0x360578071001a 0x1f04349822b0d51 0x32b4007c03b05b6))))))))) (q (q (q (q (q (q (w 0x1e2200cc01d0232 0x1ecc0f980a3018e 0x1a438c807103e6 0x156051876c803f) (w 0x9c433c80fb19fd 0x103402a804d0062 0xff4099812f0b5a 0x146415a85550032)) (q (w 0x7400480990026 0x2600680af00e2 0xcaa00cc04f0129 0xa400c85190046) (w 0x2400680af006e 0x12c00781188033 0x1ecc40a400f8266 0xe4173809e8047))) (q (q (w 0x7c0118b43044e 0x2d2c38c800f0d3a 0x1c401880690cf2 0x6600c8331015e) (w 0x5540ab81530015 0x34005c029015e 0x1c2004c0190012 0x47c19280af001e)) (q (w 0x1ec0018010801b 0x945b0800d017a 0x5c60a80790a32 0xc9408b81190136) (w 0x2408f80af00e2 0x360a680628007 0x1f04012841500dd 0x1c400580490d9a)))) (q (q (q (w 0xa400680d3015e 0x47c001801d0082 0x11c11240038012 0x72402c400980fe) (w 0xc6af8149023a 0x2e00180b7007e 0xc005802917dd 0x205413788ac8007)) (q (w 0x29c6d180148017 0xc01580730292 0x17141028032801b 0x2cc00b84610312) (w 0x346d1869d00a6 0x52400282b5015e 0x1cc05382e70036 0x29c18180030056))) (q (q (w 0xac03982fb02d6 0x2401a400d8006 0x2a004c159010e 0x1a4337800b851a) (w 0x3e00683310172 0x24c0aa804b0079 0x2c4004800f023e 0x26001800d015e)) (q (w 0x3400480570991 0x11840ab40098006 0x19bc005811f022e 0xb9c13b833100d2) (w 0x56c0af807300ea 0x552004c0030012 0xa4264400b8052 0x31ca004c0030012))))) (q (q (q (q (w 0xc14060804f0752 0x2bc058802b0016 0x20c00180090306 0x264401740038012) (w 0x2e01d80098226 0xe2006c149011d 0x2a007c0a50e12 0xb9c01a808b035a)) (q (w 0x17c3bb400b83b2 0x5403240119ac6 0x4d408b80158152 0x5408e4017801a) (w 0xc006801700a2 0x2dc6af803e802b 0xfa00bc135022e 0x47200cc0b70292))) (q (q (w 0x5c00c80b500a2 0x2e0a00ac003002a 0x29fc0054017826a 0x5400680170006) (w 0x2d467e80768017 0x2dc0338019088a 0x854004400b8016 0xc01f81ad0506)) (q (w 0x45c08c8c150076 0xb2004c00b023e 0x5540a481570606 0x2401480270296) (w 0xa422a806a8013 0x333c5d386ca8017 0xbcc0a48000801b 0x3a000c01d015a)))) (q (q (q (w 0x25c11381110086 0x740018b430022 0x1e0410b8742801f 0x460f980a30eee) (w 0x3a00ac0090111 0x29fc00881eb1342 0x242007c0030d3a 0x1f400680119796)) (q (w 0x4c001800f026a 0x240008071003a 0x1c0224001802a 0x600080090006) (w 0x1f400980110179 0x3608f8009003a 0x1e8c3cc83511189 0x1b40f881230146))) (q (q (w 0x99404b82e71ada 0xc40c5866f1696 0xc0f880a300d2 0x15345468c0e801f) (w 0x1e243c28781011a 0x7c434e800f0eee 0x400680070006 0xa0a000c2b50012)) (q (w 0x20405e80078482 0x1a7400e80030002 0x27b4050805a801b 0xa007c2e708d2) (w 0x2f2003c69d000e 0x160028021004e 0x65c02680f9001d 0x1413282e700da)))))) (q (q (w 0x1a4012866f0d86 0xc0008007023e 0x20a000c69d001a 0x2d92000c0010012) (w 0x3a412282410156 0xc00480830d3a 0x2c02d40018002 0x12003c001023e)) (w 0x19bc00382e704ca 0x20c000869d00d2 0x172000c0090006 0x804b0012))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h55 h59 h61 h67 h69 h79 h95 h96 h97 h111 h112 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2567496 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4033 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1167,(R u112 Z2042 112),(R Z3203 u64 64)⟩,⟨⟨(R u65 Z449 65),Z4141,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1363 u59 59),Z2205,Z3635⟩,⟨Z716,(R (R Z1548 u96 96) u126 126),(R u128 (R u112 Z2477 112) 128),Z3829⟩,⟨Z952,(R u98 Z1836 98),Z2753,Z3934⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4054,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1214,Z2089,Z3341⟩,⟨⟨Z520,(R Z4157 u126 126),Z520,Z520⟩,(R u32 Z1399 32),(R u112 Z2254 112),Z3688⟩,⟨Z788,(R (R u32 Z1628 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3862⟩,⟨(R u82 Z1007 82),Z1892,(R (R Z2881 u55 55) u64 64),Z3954⟩⟩,⟨⟨⟨Z307,Z4093,Z307,Z307⟩,Z1267,(R u34 Z2122 34),Z3517⟩,⟨Z572,(R (R Z1446 u96 96) u124 124),(R Z2302 u61 61),Z3738⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123),Z3886⟩,⟨Z1048,(R u98 Z1943 98),(R Z2963 u125 125),Z3994⟩⟩,⟨⟨⟨Z404,Z4116,Z404,Z404⟩,(R u18 Z1306 18),Z2170,Z3577⟩,⟨(R u79 Z647 79),(R (R Z1497 u95 95) u125 125),(R u112 Z2356 112),Z3792⟩,⟨(R u82 Z912 82),Z1780,Z2700,(R Z3914 u120 120)⟩,⟨(R u82 Z1107 82),Z1991,(R (R Z3012 u124 124) u126 126),(R Z4014 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4039,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1181 u95 95) u119 119),(R u112 Z2055 112),Z3318⟩,⟨⟨Z460,(R Z4145 u120 120),Z460,Z460⟩,Z1369,(R (R Z2221 u111 111) u123 123),Z3642⟩,⟨Z722,(R u63 (R u32 Z1562 32) 63),(R u128 (R u112 Z2481 112) 128),Z3835⟩,⟨(R Z967 u67 67),(R u98 Z1841 98),Z2761,(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4059,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,Z2096,Z3458⟩,⟨⟨(R u79 Z539 79),(R Z4161 u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1404,(R u112 Z2267 112),Z3699⟩,⟨(R (R Z799 u15 15) u48 48),(R (R u32 Z1632 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨(R u82 Z1011 82),Z1905,Z2920,Z3958⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4101 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1274,(R u34 Z2134 34),Z3538⟩,⟨Z604,Z1455,(R (R Z2323 u111 111) u125 125),Z3750⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R (R Z2646 u119 119) u123 123),Z3899⟩,⟨Z1064,Z1955,Z2968,Z3998⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z4120 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1319 82),Z2175,Z3591⟩,⟨Z654,(R u32 Z1501 32),Z2364,Z3803⟩,⟨Z922,(R (R Z1796 u67 67) u97 97),(R (R Z2721 u55 55) u61 61),Z3918⟩,⟨(R u82 Z1115 82),(R (R Z2009 u111 111) u119 119),Z3087,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1189,Z2067,Z3325⟩,⟨⟨Z492,(R Z4149 u124 124),Z492,Z492⟩,(R (R Z1389 u95 95) u123 123),Z2231,Z3665⟩,⟨(R u79 Z755 79),(R u32 Z1607 32),Z2511,Z3841⟩,⟨(R u18 Z974 18),Z1866,Z2778,Z3943⟩⟩,⟨⟨⟨Z261,(R Z4063 u124 124),Z261,Z261⟩,Z1247,Z2103,Z3491⟩,⟨⟨(R u79 Z545 79),(R Z4165 u124 124),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u32 Z1412 32),Z2278,Z3718⟩,⟨(R u79 Z808 79),(R u34 (R u1 Z1669 1) 34),Z2594,Z3877⟩,⟨Z1027,(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4107,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1285,(R u98 Z2151 98),Z3543⟩,⟨Z616,(R Z1471 u61 61),(R (R Z2328 u111 111) u125 125),Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),Z1763,Z2654,Z3904⟩,⟨Z1076,Z1963,Z2977,Z4006⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4125,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1328 82),Z2185,Z3615⟩,⟨Z663,Z1507,(R u63 Z2394 63),Z3809⟩,⟨Z935,(R u34 Z1802 34),Z2732,Z3923⟩,⟨Z1129,Z2017,(R (R Z3096 u59 59) u64 64),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4048 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1197 32),Z2080,Z3333⟩,⟨⟨(R Z511 u66 66),Z4153,(R Z511 u66 66),(R Z511 u66 66)⟩,(R (R Z1393 u95 95) u123 123),Z2243,Z3682⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u32 Z1617 32),(R Z2537 u97 97),Z3858⟩,⟨(R u82 Z997 82),Z1874,Z2871,Z3949⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4083,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1260,(R Z2114 u97 97),Z3498⟩,⟨Z554,Z1428,Z2294,Z3732⟩,⟨(R u112 Z818 112),(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3882⟩,⟨Z1039,(R u98 Z1936 98),Z2958,Z3986⟩⟩,⟨⟨⟨Z382,Z4111,Z382,Z382⟩,(R u18 Z1293 18),(R u98 Z2158 98),Z3570⟩,⟨Z628,Z1490,Z2339,Z3786⟩,⟨(R u82 Z906 82),Z1768,Z2670,Z3910⟩,⟨(R u18 Z1087 18),(R Z1983 u55 55),Z2989,(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4129 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1337,(R Z2195 u59 59),Z3619⟩,⟨Z687,(R u32 Z1515 32),(R u128 (R u112 Z2473 112) 128),Z3823⟩,⟨Z940,(R u98 Z1826 98),(R (R Z2748 u119 119) u125 125),Z3929⟩,⟨(R Z1153 u55 55),Z2030,(R (R Z3198 u61 61) u64 64),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4034,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1177 u95 95) u119 119),Z2044,(R u63 Z3246 63)⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1364 u59 59),Z2211,Z3637⟩,⟨Z719,(R (R Z1552 u96 96) u126 126),(R u128 (R u112 Z2478 112) 128),Z3830⟩,⟨Z961,(R u98 Z1837 98),Z2755,Z3935⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4055,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1230 u96 96) u120 120),Z2091,Z3399⟩,⟨⟨Z522,(R Z4158 u120 120),Z522,Z522⟩,(R u32 Z1400 32),(R u112 Z2256 112),Z3691⟩,⟨(R u32 Z789 32),(R (R u32 Z1629 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨(R u82 Z1008 82),(R (R Z1900 u69 69) u97 97),(R (R Z2883 u55 55) u64 64),Z3955⟩⟩,⟨⟨⟨Z310,(R Z4095 u120 120),Z310,Z310⟩,Z1268,(R u34 Z2125 34),Z3521⟩,⟨Z578,Z1447,Z2307,Z3739⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),(R (R Z2642 u119 119) u123 123),Z3895⟩,⟨Z1051,(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨Z405,Z4117,Z405,Z405⟩,(R u18 Z1308 18),Z2171,Z3578⟩,⟨(R u79 Z648 79),(R Z1498 u125 125),(R u112 Z2357 112),Z3799⟩,⟨(R u82 Z914 82),Z1789,Z2707,Z3915⟩,⟨(R u82 Z1108 82),Z1997,(R (R Z3017 u124 124) u126 126),(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,(R Z2060 u120 120),Z3319⟩,⟨⟨Z469,(R Z4146 u120 120),Z469,Z469⟩,Z1375,(R (R Z2222 u111 111) u123 123),Z3644⟩,⟨Z723,(R u63 Z1566 63),(R u112 (R Z2483 u111 111) 112),Z3837⟩,⟨Z970,Z1852,Z2767,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4060,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1239,Z2097,Z3473⟩,⟨⟨Z541,(R Z4162 u120 120),Z541,Z541⟩,(R u32 Z1406 32),(R Z2273 u124 124),Z3703⟩,⟨(R u79 Z804 79),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),Z2921,(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4103,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1277,(R u34 Z2137 34),Z3539⟩,⟨Z611,Z1464,(R Z2324 u111 111),Z3752⟩,⟨(R u82 (R u65 Z864 65) 82),Z1751,Z2647,Z3900⟩,⟨(R Z1070 u69 69),Z1958,Z2969,Z4002⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4121,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1322 82),Z2177,Z3596⟩,⟨(R u79 Z656 79),(R u32 Z1502 32),(R u112 Z2368 112),Z3805⟩,⟨Z924,Z1799,(R (R Z2722 u55 55) u61 61),Z3920⟩,⟨(R u82 Z1119 82),(R (R Z2010 u111 111) u119 119),(R (R Z3092 u59 59) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4045,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1190 32),Z2070,Z3327⟩,⟨⟨Z498,(R Z4150 u124 124),Z498,Z498⟩,(R (R Z1390 u95 95) u123 123),Z2232,Z3666⟩,⟨(R u79 Z761 79),(R u32 Z1608 32),Z2512,Z3848⟩,⟨(R u18 Z981 18),Z1867,Z2789,Z3944⟩⟩,⟨⟨⟨Z288,(R Z4064 u126 126),Z288,Z288⟩,Z1248,Z2106,Z3493⟩,⟨⟨Z548,(R Z4166 u126 126),Z548,Z548⟩,(R u32 Z1413 32),Z2281,Z3719⟩,⟨(R u112 (R u79 Z810 79) 112),(R u34 Z1714 34),Z2598,Z3879⟩,⟨Z1032,(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨Z353,Z4108,Z353,Z353⟩,Z1286,(R u98 Z2152 98),Z3553⟩,⟨Z618,(R Z1473 u61 61),Z2329,Z3773⟩,⟨(R u82 Z901 82),Z1764,Z2656,Z3906⟩,⟨(R u18 Z1077 18),Z1973,Z2978,Z4007⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1329 82),(R Z2191 u59 59),Z3616⟩,⟨(R Z669 u69 69),Z1509,(R u63 Z2396 63),Z3813⟩,⟨Z936,(R u34 Z1810 34),Z2736,Z3924⟩,⟨Z1130,Z2018,Z3194,Z4026⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4049 u126 126),Z158,Z158⟩,(R u32 Z1199 32),Z2083,Z3335⟩,⟨⟨Z512,(R Z4154 u120 120),Z512,Z512⟩,Z1394,(R Z2245 u48 48),Z3683⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u32 Z1618 32),(R Z2538 u97 97),Z3859⟩,⟨(R u82 Z998 82),Z1880,Z2872,Z3950⟩⟩,⟨⟨⟨Z300,Z4087,Z300,Z300⟩,Z1262,(R Z2115 u97 97),Z3500⟩,⟨(R u79 Z557 79),(R (R Z1442 u96 96) u124 124),(R Z2297 u61 61),Z3733⟩,⟨(R u112 Z821 112),(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3883⟩,⟨Z1043,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),Z3989⟩⟩,⟨⟨⟨Z386,(R Z4112 u124 124),Z386,Z386⟩,(R u18 Z1297 18),(R u98 Z2160 98),Z3572⟩,⟨Z637,(R Z1494 u95 95),Z2348,Z3787⟩,⟨(R u82 Z907 82),Z1770,Z2671,Z3911⟩,⟨(R u18 Z1094 18),(R Z1984 u55 55),Z2990,Z4011⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,(R Z2196 u59 59),Z3620⟩,⟨Z694,(R u32 Z1516 32),(R u112 Z2474 112),Z3826⟩,⟨Z941,(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125),Z3930⟩,⟨(R Z1154 u55 55),(R Z2033 u48 48),(R (R Z3199 u61 61) u64 64),(R Z4030 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4036,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1179 u95 95) u119 119),(R u112 Z2046 112),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4143,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1366 u59 59),(R (R Z2217 u111 111) u123 123),Z3639⟩,⟨Z720,(R u63 (R u32 Z1557 32) 63),(R u112 Z2479 112),Z3832⟩,⟨(R Z964 u67 67),(R u98 Z1838 98),Z2756,(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4057,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1234 u96 96) u120 120),Z2093,Z3432⟩,⟨⟨Z528,Z4159,Z528,Z528⟩,(R u32 Z1401 32),Z2258,Z3694⟩,⟨(R u32 Z791 32),(R (R u32 Z1630 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨(R u82 Z1009 82),(R (R Z1901 u69 69) u97 97),(R (R Z2884 u55 55) u64 64),Z3956⟩⟩,⟨⟨⟨Z316,Z4097,Z316,Z316⟩,Z1271,(R u34 Z2128 34),Z3525⟩,⟨Z585,Z1452,Z2309,Z3741⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),(R Z2644 u123 123),Z3896⟩,⟨Z1053,(R u98 Z1948 98),Z2965,Z3996⟩⟩,⟨⟨⟨Z406,Z4118,Z406,Z406⟩,Z1311,Z2172,Z3579⟩,⟨Z650,(R (R Z1499 u95 95) u125 125),(R u112 Z2359 112),Z3800⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1794 u67 67) u97 97),Z2710,(R Z3916 u124 124)⟩,⟨(R u82 Z1109 82),(R (R Z2005 u111 111) u119 119),Z3085,(R Z4016 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z4042,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R u32 Z1184 32),Z2064,Z3323⟩,⟨⟨Z471,Z4147,Z471,Z471⟩,Z1381,Z2223,Z3649⟩,⟨(R u79 Z751 79),(R u63 Z1568 63),Z2488,Z3839⟩,⟨(R u18 Z971 18),Z1854,Z2768,Z3941⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4061 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1241,Z2100,Z3488⟩,⟨⟨Z542,(R (R Z4163 u120 120) u124 124),Z542,Z542⟩,(R u32 Z1407 32),Z2276,Z3706⟩,⟨(R u79 Z805 79),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z1023,(R u34 Z1910 34),Z2922,(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z336,Z4104,Z336,Z336⟩,Z1280,(R u98 Z2145 98),Z3540⟩,⟨Z613,(R Z1469 u61 61),(R (R Z2325 u111 111) u125 125),Z3756⟩,⟨(R u82 (R u65 Z866 65) 82),Z1752,Z2652,Z3901⟩,⟨(R Z1072 u69 69),Z1959,Z2971,Z4004⟩⟩,⟨⟨⟨(R u1 Z423 1),(R Z4122 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1323 82),Z2179,Z3613⟩,⟨(R u79 Z657 79),(R u32 Z1503 32),(R u112 Z2370 112),Z3806⟩,⟨Z926,(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3921⟩,⟨(R u82 Z1120 82),Z2011,(R (R Z3093 u59 59) u64 64),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4046 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1191 32),Z2076,Z3328⟩,⟨⟨(R Z509 u66 66),(R Z4151 u126 126),(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1391 u123 123),Z2233,Z3670⟩,⟨(R (R u79 Z772 79) u111 111),(R u32 Z1611 32),Z2513,Z3849⟩,⟨(R u18 Z985 18),Z1868,(R (R Z2800 u120 120) u126 126),Z3945⟩⟩,⟨⟨⟨Z289,Z4079,Z289,Z289⟩,Z1256,Z2109,Z3495⟩,⟨⟨(R u79 Z550 79),(R (R Z4167 u124 124) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1414,Z2283,Z3721⟩,⟨(R u112 (R u79 Z812 79) 112),(R u34 Z1715 34),Z2610,Z3880⟩,⟨Z1037,(R u34 Z1924 34),(R (R Z2938 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨Z362,Z4109,Z362,Z362⟩,Z1288,(R u98 Z2154 98),Z3559⟩,⟨Z625,Z1478,Z2335,Z3774⟩,⟨(R u82 Z902 82),Z1765,Z2664,Z3907⟩,⟨(R u18 Z1081 18),(R Z1979 u55 55),Z2981,Z4008⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4127,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1331 82),(R Z2193 u59 59),Z3617⟩,⟨Z671,Z1510,(R u63 Z2399 63),Z3816⟩,⟨Z937,(R u34 Z1811 34),Z2745,Z3926⟩,⟨Z1141,Z2021,Z3195,Z4027⟩⟩⟩,⟨⟨⟨⟨Z184,Z4051,Z184,Z184⟩,(R u32 Z1200 32),Z2086,Z3337⟩,⟨⟨Z515,Z4155,Z515,Z515⟩,(R u32 Z1395 32),(R u112 Z2250 112),Z3684⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u32 Z1620 32),(R Z2539 u97 97),Z3860⟩,⟨(R u82 Z999 82),Z1881,Z2878,Z3951⟩⟩,⟨⟨⟨Z303,Z4088,Z303,Z303⟩,Z1264,Z2117,Z3505⟩,⟨(R Z562 u67 67),(R (R Z1443 u96 96) u124 124),(R Z2299 u61 61),Z3735⟩,⟨Z830,(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3884⟩,⟨Z1044,(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125),Z3991⟩⟩,⟨⟨⟨Z401,(R Z4113 u126 126),Z401,Z401⟩,(R u18 Z1299 18),(R u98 Z2161 98),Z3574⟩,⟨Z638,(R (R Z1495 u95 95) u125 125),Z2349,Z3789⟩,⟨(R u82 Z909 82),Z1777,Z2673,Z3912⟩,⟨(R u18 Z1095 18),Z1985,Z2991,Z4012⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z4131 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1343,Z2198,Z3632⟩,⟨Z695,Z1532,(R u128 (R u112 Z2475 112) 128),Z3827⟩,⟨Z948,(R u98 Z1828 98),(R Z2751 u125 125),Z3932⟩,⟨(R Z1155 u55 55),(R u112 Z2039 112),(R (R Z3200 u61 61) u64 64),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4038,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1180 u95 95) u119 119),(R u112 Z2052 112),Z3317⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,(R Z1367 u59 59),(R (R Z2219 u111 111) u123 123),Z3641⟩,⟨Z721,(R u63 (R u32 Z1560 32) 63),(R u128 (R u112 Z2480 112) 128),Z3833⟩,⟨(R Z966 u67 67),(R u98 Z1839 98),Z2757,Z3937⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4058,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,Z2094,Z3456⟩,⟨⟨Z532,(R Z4160 u124 124),Z532,Z532⟩,Z1403,(R u112 Z2262 112),Z3697⟩,⟨(R u32 Z794 32),(R (R u32 Z1631 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨(R u82 Z1010 82),(R (R Z1903 u69 69) u97 97),Z2912,(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z319,(R Z4099 u124 124),Z319,Z319⟩,Z1273,(R u34 Z2131 34),Z3536⟩,⟨Z590,Z1453,Z2311,Z3745⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2645 u119 119) u123 123),Z3898⟩,⟨Z1058,(R u98 Z1950 98),Z2966,Z3997⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4119,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1316 82),Z2174,Z3589⟩,⟨Z651,Z1500,Z2362,Z3801⟩,⟨Z917,(R (R Z1795 u67 67) u97 97),Z2719,(R Z3917 u126 126)⟩,⟨(R u82 Z1113 82),(R (R Z2008 u111 111) u119 119),Z3086,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4043,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1187 32),Z2065,Z3324⟩,⟨⟨Z486,Z4148,Z486,Z486⟩,(R Z1388 u95 95),Z2226,Z3661⟩,⟨(R u79 Z752 79),(R u63 Z1571 63),Z2499,Z3840⟩,⟨(R u18 Z972 18),Z1860,Z2776,Z3942⟩⟩,⟨⟨⟨Z249,Z4062,Z249,Z249⟩,Z1242,Z2102,Z3489⟩,⟨⟨(R u79 Z544 79),(R (R Z4164 u120 120) u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u32 Z1411 32),Z2277,Z3716⟩,⟨(R u112 (R u79 Z807 79) 112),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3876⟩,⟨Z1025,(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4106,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1282,(R u98 Z2148 98),Z3542⟩,⟨Z614,(R Z1470 u61 61),(R (R Z2326 u111 111) u125 125),Z3763⟩,⟨(R u18 Z894 18),Z1754,Z2653,Z3902⟩,⟨(R Z1074 u69 69),Z1960,Z2972,Z4005⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z4123 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1325 82),Z2183,Z3614⟩,⟨(R u79 Z660 79),(R u32 Z1504 32),(R Z2380 u126 126),Z3808⟩,⟨Z934,(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z3922⟩,⟨(R u82 Z1121 82),Z2014,(R (R Z3094 u59 59) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4047,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1192,Z2077,Z3331⟩,⟨⟨(R Z510 u66 66),(R Z4152 u126 126),(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1392 u95 95) u123 123),Z2239,Z3680⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u32 Z1614 32),Z2525,Z3854⟩,⟨Z995,Z1872,(R (R Z2805 u120 120) u126 126),Z3947⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4081,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1259,(R Z2112 u97 97),Z3496⟩,⟨(R u79 Z551 79),Z1423,Z2287,Z3722⟩,⟨(R u112 Z816 112),(R u34 Z1719 34),(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨Z1038,(R u98 Z1932 98),Z2948,Z3985⟩⟩,⟨⟨⟨Z378,(R Z4110 u120 120),Z378,Z378⟩,(R u18 Z1290 18),(R u98 Z2157 98),Z3564⟩,⟨Z627,Z1481,Z2337,Z3784⟩,⟨(R u82 Z903 82),Z1766,Z2665,Z3908⟩,⟨(R u18 Z1083 18),(R Z1982 u55 55),Z2984,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4128,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1332 82),(R Z2194 u59 59),Z3618⟩,⟨Z675,(R u32 Z1513 32),(R (R Z2404 u15 15) u48 48),Z3817⟩,⟨Z938,(R u34 Z1813 34),(R (R Z2747 u119 119) u125 125),Z3928⟩,⟨(R Z1151 u55 55),Z2027,Z3196,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4053,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1202 32),Z2088,Z3339⟩,⟨⟨Z516,(R Z4156 u124 124),Z516,Z516⟩,Z1398,Z2253,Z3686⟩,⟨Z777,(R u32 Z1623 32),Z2541,Z3861⟩,⟨(R u82 Z1000 82),Z1886,(R (R Z2880 u55 55) u64 64),Z3953⟩⟩,⟨⟨⟨Z306,Z4091,Z306,Z306⟩,Z1265,(R u34 Z2119 34),Z3510⟩,⟨Z565,(R (R Z1445 u96 96) u124 124),(R Z2300 u61 61),Z3737⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),Z2636,Z3885⟩,⟨Z1046,(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨Z403,Z4114,Z403,Z403⟩,(R u18 Z1303 18),(R u98 Z2163 98),Z3575⟩,⟨(R u79 Z645 79),(R (R Z1496 u95 95) u125 125),(R Z2351 u48 48),Z3791⟩,⟨(R u82 Z910 82),Z1778,(R (R Z2699 u120 120) u124 124),Z3913⟩,⟨(R u82 Z1103 82),Z1988,Z3001,(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z4132 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1344,Z2200,Z3633⟩,⟨Z709,Z1534,(R u112 Z2476 112),Z3828⟩,⟨Z950,(R u98 Z1829 98),(R (R Z2752 u119 119) u125 125),Z3933⟩,⟨Z1161,Z2041,(R (R Z3201 u61 61) u64 64),(R Z4032 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
