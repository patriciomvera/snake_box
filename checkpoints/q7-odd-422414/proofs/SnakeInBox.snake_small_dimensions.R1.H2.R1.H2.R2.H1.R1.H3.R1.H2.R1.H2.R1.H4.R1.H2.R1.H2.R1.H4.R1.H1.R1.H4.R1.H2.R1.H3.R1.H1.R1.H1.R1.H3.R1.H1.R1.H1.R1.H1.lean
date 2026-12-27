import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2456834 : Store4 := (node (node (node (node (node (node (lf 17314234374) (lf 100066161770526) (lf 17314234374) (lf 17314234374)) (lf 15906250925) (lf 50033483997203) (lf 134706483585203)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101167352135830) (lf 53332287332377) (lf 3162371)) (node (lf 10404369013426366930962) (lf 1745097) (lf 9298167940976811344076) (lf 3359055)) (node (lf 123705863954585) (lf 14832738507) (lf 136905372803303) (lf 3178869))) (node (node (node (lf 1400973) (lf 117659958689846) (lf 1400973) (lf 1400973)) (lf 11879686289) (lf 5973385299) (lf 13724936101522781667380)) (node (node (lf 17044108140551) (lf 138555109113976) (lf 17044108140551) (lf 17044108140551)) (lf 136901614280857) (lf 136903762026649) (lf 3522841)) (node (lf 51131384602653) (lf 127008023109831) (lf 1843297) (lf 3359067)) (node (lf 56628540153895) (lf 12322848423038629232654) (lf 1062978719843958954) (lf 3473789))) (node (node (node (lf 1171471) (lf 136351925076026) (lf 1171471) (lf 1171471)) (lf 133602945179827) (lf 16443416725) (lf 1693419988130267192)) (node (lf 117658348617879) (lf 103916399648939) (lf 120410617757850) (lf 3326247)) (node (lf 18144022421519) (lf 15638077641) (lf 1013430876934635680) (lf 3162467)) (node (lf 11342766217) (lf 62128917192783) (lf 132507057873101) (lf 119856431841296))) (node (node (node (lf 26940249612303) (lf 128656685744206) (lf 26940249612303) (lf 26940249612303)) (lf 12416622741) (lf 118761685926086) (lf 16980549821)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 105180088500219139439820828) (lf 3506491)) (node (lf 87421510402190) (lf 15772262603) (lf 128108608643239) (lf 3539307)) (node (lf 1532075) (lf 123709085573265) (lf 16175177905) (lf 131951596797976)))) (node (node (node (node (lf 2617434119) (lf 117658348077086) (lf 2617434119) (lf 2617434119)) (lf 11879669903) (lf 63228026183699) (lf 134156727763122)) (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 66524279136309) (lf 66526963769369) (lf 3326211)) (node (lf 12550643867) (lf 47834058006599) (lf 9298154428528259072156) (lf 3490127)) (node (lf 123705863938193) (lf 15906611405) (lf 1080992019110232232) (lf 3252619))) (node (node (node (lf 1663119) (lf 128655075131446) (lf 1663119) (lf 1663119)) (lf 16174686353) (lf 7852466261) (lf 136905641320629)) (node (lf 30238650327059) (lf 1116994424494424216) (lf 1794139) (lf 3408159)) (node (lf 121508719730843) (lf 1646665) (lf 53332287299617) (lf 3490139)) (node (lf 15503532199) (lf 114363102478534) (lf 1941613) (lf 3408255))) (node (node (node (lf 1216014781417381894) (lf 1785946) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 133053122248883) (lf 48934106587159) (lf 16712114361)) (node (lf 48932092846103) (lf 103366643826858) (lf 68725987057755) (lf 3326251)) (node (lf 34636696838159) (lf 15638012041) (lf 194621209362531) (lf 3342691)) (node (lf 15637815465) (lf 53331750395921) (lf 1135039063399416012) (lf 136349106503696))) (node (node (node (lf 82209907429036952849072140) (lf 138552290541646) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 9002857885867424759956) (lf 118211594469526) (lf 139104664395965)) (node (lf 7969822190145161576584) (lf 139100905971869) (lf 139103322218715) (lf 3547567)) (node (lf 53328528793629) (lf 15772377291) (lf 127558852821158) (lf 3375473)) (node (lf 1417261) (lf 123709085524113) (lf 16174948529) (lf 100066027552796)))) (node (node (node (node (lf 40133852274697) (lf 128653464518686) (lf 40133852274697) (lf 40133852274697)) (lf 11812552870) (lf 133605092925651) (lf 68727597867123)) (node (node (lf 46731190542357) (lf 136354877866086) (lf 46731190542357) (lf 46731190542357)) (lf 66524279021593) (lf 136903762043093) (lf 3514795)) (node (lf 14698143899) (lf 47834057990151) (lf 6510338127) (lf 3342675)) (node (lf 1008894837821472912) (lf 1695823) (lf 59930565173323) (lf 3449251))) (node (node (node (lf 909820593553129612) (lf 1523770) (lf 909820593553129612) (lf 909820593553129612)) (lf 1466419) (lf 14832804051) (lf 1117027414004367540)) (node (lf 47830836371463) (lf 33539064422427) (lf 12765570287955625000986) (lf 3522847)) (node (lf 6936696433977169445004) (lf 5973352521) (lf 12986944728738332016672) (lf 3318163)) (node (lf 1384489) (lf 113813011087502) (lf 68726792478797) (lf 3539327))) (node (node (node (lf 10671497359) (lf 1966192) (lf 10671497359) (lf 10671497359)) (lf 4094107701) (lf 103366625961301253300994070) (lf 68727329366109)) (node (lf 84122774184073) (lf 1548349) (lf 68725718605901) (lf 3408183)) (node (lf 86441664369572614550765582) (lf 58829979639883) (lf 16242229475) (lf 3457383)) (node (lf 58827831877675) (lf 101553310987325458780586000) (lf 1135039063399170220) (lf 100065759117336))) (node (node (node (lf 114910844559501) (lf 136353804124246) (lf 114910844559501) (lf 114910844559501)) (lf 11437260579666835947542) (lf 48934106603545) (lf 25636356158)) (node (lf 32437673631771) (lf 1135011022429847708) (lf 139103053766861) (lf 3260741)) (node (lf 18143888220177) (lf 6241755211) (lf 66528037642343) (lf 3482023)) (node (lf 4094042157) (lf 8855378520966094717072) (lf 64329148424243) (lf 119857237147676)))) (node (node (node (node (lf 109962438246537) (lf 138549069316126) (lf 109962438246537) (lf 109962438246537)) (lf 1450033) (lf 133055269994707) (lf 68727329415221)) (node (node (lf 116560313385109) (lf 138554169589866) (lf 116560313385109) (lf 116560313385109)) (lf 136901614297269) (lf 136903762043081) (lf 3244303)) (node (lf 1286173) (lf 12027736546106405347334) (lf 6376087583) (lf 3473751)) (node (lf 1482921) (lf 43435743043599) (lf 1630362445917274154) (lf 3219847))) (node (node (node (lf 13758603405) (lf 126456320278586) (lf 13758603405) (lf 13758603405)) (lf 32439284424723) (lf 16443449557) (lf 66528306077753)) (node (lf 118208171548823) (lf 11584834534455804051482) (lf 120960977617098) (lf 3309861)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 15101304993) (lf 3473761)) (node (lf 7046832169) (lf 44535523155985) (lf 68726792233005) (lf 100065222246416))) (node (node (node (lf 13892837519) (lf 117661569302606) (lf 13892837519) (lf 13892837519)) (lf 12685058227) (lf 119311441748167) (lf 1711436585663037500)) (node (lf 101715094462601) (lf 68723570860061) (lf 68725987057741) (lf 3211577)) (node (lf 720663361889681550) (lf 129206509478091) (lf 1612345848116297766) (lf 3359083)) (node (lf 1417387) (lf 123709085573321) (lf 1657386792527724592) (lf 117657945423896))) (node (node (node (lf 7674566190327676371080) (lf 128657491050586) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101717107957911) (lf 66526426882121) (lf 2040049)) (node (lf 50031738724379) (lf 4228309023) (lf 123709890863261) (lf 3211591)) (node (lf 88521357631641) (lf 5436448781) (lf 66527500754985) (lf 3424627)) (node (lf 12684992683) (lf 1728595) (lf 1666395641519685682) (lf 131951865233436))))) (node (node (node (node (node (lf 1543626759) (lf 102265185058846) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 63228026216531) (lf 133605898215603)) (node (node (lf 1543675923) (lf 128657893703776) (lf 1543675923) (lf 1543675923)) (lf 101167352037526) (lf 66526426865689) (lf 3187075)) (node (lf 10671595675) (lf 1745101) (lf 8265136760400524181660) (lf 3408207)) (node (lf 123705863954577) (lf 15906480331) (lf 132506789404873) (lf 3277173))) (node (node (node (lf 1663117) (lf 119858981978166) (lf 1663117) (lf 1663117)) (lf 16174686381) (lf 6241820755) (lf 13724936103172250435636)) (node (lf 30238650343447) (lf 136901614182553) (lf 123709622395033) (lf 3244315)) (node (lf 85837127663781805736280084) (lf 117661570236615) (lf 53332555800657) (lf 3391835)) (node (lf 56628540137479) (lf 114912858300615) (lf 129758144315562) (lf 3506557))) (node (node (node (lf 43431850270727) (lf 138550948364346) (lf 43431850270727) (lf 43431850270727)) (lf 133603213615283) (lf 9003002018649834406036) (lf 1693419988130136120)) (node (lf 117659959230615) (lf 103916399583387) (lf 1810525) (lf 3162411)) (node (lf 17044242358287) (lf 14027399305) (lf 1859683) (lf 3228003)) (node (lf 15637749927) (lf 53331750412305) (lf 132507057873069) (lf 123154966773776))) (node (node (node (lf 44532435656719) (lf 131955220676686) (lf 44532435656719) (lf 44532435656719)) (lf 16443187381) (lf 118761685926038) (lf 16980484317)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 105181121517887267174711324) (lf 3522875)) (node (lf 1318945) (lf 129207314800843) (lf 128108608413863) (lf 3244397)) (node (lf 15772115115) (lf 132505178595473) (lf 132507057660081) (lf 136349643374616)))) (node (node (node (node (lf 4764917767) (lf 119857371365406) (lf 4764917767) (lf 4764917767)) (lf 11879637135) (lf 12470512451469814947858) (lf 1099011914909499570)) (node (node (lf 5570256915) (lf 138553498501216) (lf 5570256915) (lf 5570256915)) (lf 66524279136297) (lf 66526426767385) (lf 3350935)) (node (lf 14698127515) (lf 56630151028807) (lf 9298167940976408625308) (lf 3539279)) (node (lf 123705863905425) (lf 14832738445) (lf 1117020816129196200) (lf 3375481))) (node (node (node (lf 1400987) (lf 131953610063926) (lf 1400987) (lf 1400987)) (lf 132503030833297) (lf 7852499029) (lf 139104664576213)) (node (lf 47830836371475) (lf 1531963) (lf 51133398278219) (lf 3440927)) (node (lf 121506840682637) (lf 5436416071) (lf 12986944728738600517712) (lf 3539291)) (node (lf 127005875314855) (lf 936862535504150670) (lf 68727060930667) (lf 3441023))) (node (node (node (lf 10671497359) (lf 1835104) (lf 10671497359) (lf 10671497359)) (lf 133053390684339) (lf 48934106488855) (lf 16712016057)) (node (lf 48932092911641) (lf 103366643826842) (lf 53332555816989) (lf 3211569)) (node (lf 86441664234464075638292494) (lf 1663051) (lf 194621209395299) (lf 3359079)) (node (lf 12416524425) (lf 62128917192777) (lf 1135039063399415980) (lf 138548129792016))) (node (node (node (lf 82209907429036952849072136) (lf 119861129461846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1499191) (lf 1777753) (lf 139104127525053)) (node (lf 7969822190145161560200) (lf 139100905906333) (lf 123709890977949) (lf 3178821)) (node (lf 18144022437905) (lf 1053962173398221003) (lf 127558852591782) (lf 3408241)) (node (lf 3288703019) (lf 132505178546321) (lf 1085497268139327664) (lf 102265050841116)))) (node (node (node (node (lf 92919001391241) (lf 131951999451166) (lf 92919001391241) (lf 92919001391241)) (lf 11812552846) (lf 133605361361107) (lf 66528306159701)) (node (node (lf 99516339658901) (lf 138553901154406) (lf 99516339658901) (lf 99516339658901)) (lf 11511025036863824265240) (lf 119311441764505) (lf 3547567)) (node (lf 120409073901723) (lf 56630151012359) (lf 6510338079) (lf 3359063)) (node (lf 1008894837687255184) (lf 44535523139655) (lf 59930564976683) (lf 3506553))) (node (node (node (lf 10537279629) (lf 113262180548666) (lf 10537279629) (lf 10537279629)) (lf 32439284441139) (lf 16443416787) (lf 1135041812513849524)) (node (lf 47832447049751) (lf 34638576115755) (lf 12765570287955624935450) (lf 3178789)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 15101305049) (lf 3375457)) (node (lf 3825541159) (lf 1712209) (lf 68726792478765) (lf 83572547584016))) (node (node (node (lf 113810124972175) (lf 1982578) (lf 113810124972175) (lf 113810124972175)) (lf 7852204085) (lf 12617996333166656897046) (lf 68727329366077)) (node (lf 119307280507029) (lf 68723570860085) (lf 68725718605853) (lf 3424567)) (node (lf 86441664369572064459407374) (lf 1486246156383649867) (lf 16242262243) (lf 3506535)) (node (lf 163831125213227) (lf 123709085573325) (lf 1974385) (lf 102264782405656))) (node (node (node (lf 114910844559497) (lf 138552827412566) (lf 114910844559497) (lf 114910844559497)) (lf 11437260579666835849238) (lf 53332287348809) (lf 2072825)) (node (lf 50029859676187) (lf 1135011022027194524) (lf 121510733389981) (lf 3293509)) (node (lf 53328528777241) (lf 7315497035) (lf 62129454243913) (lf 3506545)) (node (lf 7315267629) (lf 8855446076609906966672) (lf 63228563054643) (lf 123155772080156)))) (node (node (node (node (lf 109962438312073) (lf 102266795671606) (lf 109962438312073) (lf 109962438312073)) (lf 62125695672337) (lf 133055538430163) (lf 68727597867093)) (node (node (lf 116560313417877) (lf 136355548954736) (lf 116560313417877) (lf 116560313417877)) (lf 101717107875993) (lf 119311441666201) (lf 3375377)) (node (lf 33537319477275) (lf 118211393167559) (lf 6376054863) (lf 3490135)) (node (lf 1482925) (lf 12322848423588720623686) (lf 1630361895557480490) (lf 3375485))) (node (node (node (lf 95118293082253) (lf 128655343566906) (lf 95118293082253) (lf 95118293082253)) (lf 63225878470707) (lf 14564368533) (lf 66528305946681)) (node (lf 118209782161559) (lf 11584834534455803985946) (lf 120960977617050) (lf 3326245)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 15101272273) (lf 3490145)) (node (lf 7046897705) (lf 53331750412361) (lf 13429734148749316948012) (lf 102264245534736))) (node (node (node (lf 1695887) (lf 119860592590926) (lf 1695887) (lf 1695887)) (lf 12148170901) (lf 119311441748119) (lf 1711436585662906428)) (node (lf 119307280507017) (lf 68723570810909) (lf 53332555702301) (lf 3277113)) (node (lf 87971601793174) (lf 13893214411) (lf 1612345848116068390) (lf 3391851)) (node (lf 15772000427) (lf 132505178595529) (lf 1657386792259289136) (lf 119856968712216))) (node (node (node (lf 7674638247921714299016) (lf 131956025983066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107859607) (lf 48934106505241) (lf 2040033)) (node (lf 32437673615379) (lf 1432179320012849182) (lf 139103322218653) (lf 3342663)) (node (lf 88521357631633) (lf 7315628109) (lf 66528037642313) (lf 3473779)) (node (lf 15906218155) (lf 50033618231379) (lf 1666395090623021106) (lf 133051376877596))))) (node (node (node (node (node (lf 2617368583) (lf 1294366) (lf 2617368583) (lf 2617368583)) (lf 15906218125) (lf 50033618214931) (lf 134156727894226)) (node (node (lf 1812111379) (lf 131956428636256) (lf 1812111379) (lf 1812111379)) (lf 100617260679318) (lf 66526963769417) (lf 3227907)) (node (lf 102815008792731) (lf 14228750536) (lf 9298167940976811344028) (lf 3440975)) (node (lf 88521223381137) (lf 14832771277) (lf 136904835915977) (lf 3309941))) (node (node (node (lf 1269903) (lf 123157516910646) (lf 1269903) (lf 1269903)) (lf 11879653521) (lf 7852433491) (lf 139104933028083)) (node (lf 47830836387863) (lf 833265998702641304) (lf 136903761928345) (lf 3490077)) (node (lf 85837127663781805736280076) (lf 126457663258823) (lf 53332555800609) (lf 3440987)) (node (lf 1324114368224616454) (lf 114912858267791) (lf 1062978719843958954) (lf 3359103))) (node (node (node (lf 43432789811215) (lf 1687630) (lf 43432789811215) (lf 43432789811215)) (lf 133603213631667) (lf 1761367) (lf 1693419987324829752)) (node (lf 117659959279767) (lf 102816351084699) (lf 53332555817045) (lf 3244331)) (node (lf 34636696870935) (lf 15638143177) (lf 63229100089443) (lf 3260771)) (node (lf 12416589993) (lf 62127843434513) (lf 139104127639757) (lf 128652524994576))) (node (node (node (lf 44533509398543) (lf 133054732320846) (lf 44533509398543) (lf 44533509398543)) (lf 12685058197) (lf 972895731106496662) (lf 16980484285)) (node (lf 7969822190145161576596) (lf 139100906021037) (lf 123709890978005) (lf 3162431)) (node (lf 18144022470681) (lf 14698537163) (lf 127008828350631) (lf 3309933)) (node (lf 1925291) (lf 123709085556881) (lf 16175145137) (lf 138548666662936)))) (node (node (node (node (lf 4765048839) (lf 123155906297886) (lf 4765048839) (lf 4765048839)) (lf 11476983951) (lf 12470512453668838203410) (lf 133605831098546)) (node (node (lf 5570453523) (lf 128658296356966) (lf 5570453523) (lf 5570453523)) (lf 66524279136281) (lf 103972048106303450790821912) (lf 3449251)) (node (lf 120409073885339) (lf 56630687899719) (lf 6510338139) (lf 3244369)) (node (lf 1008894837821505688) (lf 15906480269) (lf 1117024664621220008) (lf 3408249))) (node (node (node (lf 1663131) (lf 136351656640566) (lf 1663131) (lf 1663131)) (lf 132503030800529) (lf 7852433429) (lf 139104664576181)) (node (lf 47832446984211) (lf 33539064487979) (lf 51133398212635) (lf 3473695)) (node (lf 121508719763613) (lf 5973286983) (lf 12986944728738600517664) (lf 3244381)) (node (lf 15503646887) (lf 114363102478478) (lf 62129722712141) (lf 3473791))) (node (node (node (lf 1187983) (lf 1884262) (lf 1187983) (lf 1187983)) (lf 1482805) (lf 47834326425623) (lf 1121530463204868280)) (node (lf 84628054252200188107210772) (lf 103366643761306) (lf 68725718605909) (lf 3244337)) (node (lf 86441664369572614550798358) (lf 50033081294923) (lf 133606435250403) (lf 3408231)) (node (lf 15637881001) (lf 53331750363153) (lf 1080994218401956012) (lf 85772107743256))) (node (node (node (lf 114908697043081) (lf 123159664394326) (lf 114908697043081) (lf 114908697043081)) (lf 31339772796951) (lf 53332287348821) (lf 1139544861982818492)) (node (lf 1269787) (lf 1135011022429913260) (lf 139103053766869) (lf 3195205)) (node (lf 53328528793625) (lf 1679437) (lf 127008761233574) (lf 3441009)) (node (lf 4094009387) (lf 132506252353681) (lf 1990771) (lf 1277980)))) (node (node (node (node (lf 110511187435657) (lf 133051511095326) (lf 110511187435657) (lf 110511187435657)) (lf 11812520078) (lf 133605361377491) (lf 66528306159669)) (node (node (lf 117108525703317) (lf 131957099724906) (lf 117108525703317) (lf 117108525703317)) (lf 11511308765289616048152) (lf 123709622509769) (lf 3383707)) (node (lf 14698373275) (lf 56630687883271) (lf 6376087639) (lf 3408215)) (node (lf 160532187676712) (lf 44535523139599) (lf 1630362445917470794) (lf 3539321))) (node (node (node (lf 11611021453) (lf 119859250413626) (lf 11611021453) (lf 11611021453)) (lf 63225610018867) (lf 14295916693) (lf 1135043461982617780)) (node (lf 47832446984199) (lf 32439015923739) (lf 12765570287405265141786) (lf 3195173)) (node (lf 8117414157133615939732) (lf 7047159881) (lf 15101305041) (lf 3408225)) (node (lf 7046766631) (lf 53331750412365) (lf 68727060930637) (lf 85771570872336))) (node (node (node (lf 13892722831) (lf 2031736) (lf 13892722831) (lf 13892722831)) (lf 7852236853) (lf 12617996333166656798742) (lf 68727329235005)) (node (lf 101715631349911) (lf 33539064438813) (lf 68725987057749) (lf 3506487)) (node (lf 88521357615255) (lf 1486246157188956235) (lf 1892455) (lf 3309929)) (node (lf 163834346438699) (lf 132505178595533) (lf 1657386792527921232) (lf 1245208))) (node (node (node (lf 114910844690577) (lf 123159932829786) (lf 114910844690577) (lf 114910844690577)) (lf 11437260579116744491030) (lf 66526963769431) (lf 2072817)) (node (lf 32437539397651) (lf 4228341815) (lf 139103053766813) (lf 3342661)) (node (lf 53328528777233) (lf 6241787981) (lf 62129454243881) (lf 3359091)) (node (lf 7315365933) (lf 8855446076609906933904) (lf 1666395641519816786) (lf 126454307012636)))) (node (node (node (node (lf 1171597) (lf 1490998) (lf 1171597) (lf 1171597)) (lf 62125695639569) (lf 133055538446547) (lf 68727597867061)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 136901614297257) (lf 136903762043033) (lf 3490065)) (node (lf 51129505521691) (lf 127007486189767) (lf 6376054815) (lf 3539287)) (node (lf 12081004712) (lf 12322848423588720623630) (lf 129758144512202) (lf 3391869))) (node (node (node (lf 112710479126669) (lf 131953878499386) (lf 112710479126669) (lf 112710479126669)) (lf 63225878437907) (lf 16443482325) (lf 66527500640313)) (node (lf 118209782210711) (lf 11584825526706189451290) (lf 120960977551514) (lf 3162407)) (node (lf 1302559) (lf 13490512009) (lf 15101272225) (lf 3514795)) (node (lf 11879653543) (lf 62127843434569) (lf 13429788191944845393964) (lf 1179664))) (node (node (node (lf 13892837519) (lf 123159127523406) (lf 13892837519) (lf 13892837519)) (lf 16443154611) (lf 119311441649815) (lf 1711436585126035516)) (node (lf 119307280490633) (lf 68723570745373) (lf 68725987057693) (lf 3359035)) (node (lf 87971601793166) (lf 129207314784459) (lf 1612345298024710182) (lf 3441003)) (node (lf 12550774955) (lf 114912858284177) (lf 132507057856689) (lf 123155503644696))) (node (node (node (lf 7674638256168252850316) (lf 136354072559706) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 100617327796375) (lf 66526426882073) (lf 1974497)) (node (lf 50029859659795) (lf 178126521466952) (lf 139103053717661) (lf 3162443)) (node (lf 123705863954589) (lf 7315496973) (lf 66528037642281) (lf 3506547)) (node (lf 12685025453) (lf 63227757764691) (lf 134706483716307) (lf 136349911810076))))) (node (node (node (node (node (lf 4764852231) (lf 113260301500446) (lf 4764852231) (lf 4764852231)) (lf 11879669927) (lf 63227757748243) (lf 134156727894194)) (node (node (lf 3422740499) (lf 133055940280416) (lf 3422740499) (lf 3422740499)) (lf 1515577) (lf 53332287234073) (lf 3293443)) (node (lf 120407194837147) (lf 1630279) (lf 9298167940976811278492) (lf 3457359)) (node (lf 123705863938201) (lf 15906513101) (lf 136904835915945) (lf 3342709))) (node (node (node (lf 1400975) (lf 126456051843126) (lf 1400975) (lf 1400975)) (lf 16174686377) (lf 6241853525) (lf 136905641320661)) (node (lf 47832447000599) (lf 1116994424628740264) (lf 9150593986187708924056) (lf 3359007)) (node (lf 121506840682651) (lf 126458200129735) (lf 53332555735073) (lf 3473755)) (node (lf 12282306727) (lf 113813078204559) (lf 129207784521898) (lf 3383707))) (node (node (node (lf 43432789794823) (lf 1753174) (lf 43432789794823) (lf 43432789794823)) (lf 102266796671155) (lf 48934106587207) (lf 16712114393)) (node (lf 1253401) (lf 846779546229620890) (lf 53332555817037) (lf 3309867)) (node (lf 34636696870927) (lf 14564270217) (lf 194620672491619) (lf 3309923)) (node (lf 11879653513) (lf 62128917192781) (lf 139104127639725) (lf 131951059927056))) (node (node (node (lf 44533509529617) (lf 136353267253326) (lf 44533509529617) (lf 44533509529617)) (lf 16443220149) (lf 118761685827734) (lf 16980353213)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 123709890977997) (lf 3350935)) (node (lf 18144022470673) (lf 15772278987) (lf 127558852821190) (lf 3285391)) (node (lf 15772115115) (lf 132505178579089) (lf 132506789224625) (lf 86871887822876)))) (node (node (node (node (lf 13745036271623) (lf 126454441230366) (lf 13745036271623) (lf 13745036271623)) (lf 96768433111182) (lf 120410953392339) (lf 2007157)) (node (node (lf 15944596496403) (lf 133056342933606) (lf 15944596496403) (lf 15944596496403)) (lf 66524279119897) (lf 123709622509781) (lf 3482023)) (node (lf 12550660251) (lf 56630687948871) (lf 6510338135) (lf 3162451)) (node (lf 1008894837821505680) (lf 8707854109071898132620) (lf 1925227) (lf 3424633))) (node (node (node (lf 1663147) (lf 138550679928886) (lf 1663147) (lf 1663147)) (lf 1080961228892078224) (lf 14564368595) (lf 134706483601589)) (node (lf 30238650327047) (lf 33539064487963) (lf 12765570287955625001034) (lf 3490079)) (node (lf 121508719730837) (lf 7047028807) (lf 12986944728738600452128) (lf 3342685)) (node (lf 126456052383911) (lf 114363102445710) (lf 62129722712109) (lf 3506559))) (node (node (node (lf 13892722831) (lf 1917034) (lf 13892722831) (lf 13892722831)) (lf 7852171315) (lf 12617996333166656897094) (lf 2072701)) (node (lf 84628054252200188107210760) (lf 102816283967642) (lf 51133398294557) (lf 3359031)) (node (lf 86441664369572614550798350) (lf 58829979623499) (lf 15705358563) (lf 3424615)) (node (lf 1400875) (lf 62128917192721) (lf 1135037413930401964) (lf 86871619387416))) (node (node (node (lf 97317584773261) (lf 128657222615126) (lf 97317584773261) (lf 97317584773261)) (lf 11437260579666835947558) (lf 66526426882133) (lf 778303)) (node (lf 17044376608787) (lf 1135011022429913244) (lf 121510733455517) (lf 3227973)) (node (lf 53328528793617) (lf 5436448843) (lf 1908841) (lf 3457393)) (node (lf 7315234859) (lf 8855446076609906966728) (lf 64329148555347) (lf 113260167282716)))) (node (node (node (node (lf 110512261243017) (lf 136350046027806) (lf 110512261243017) (lf 110512261243017)) (lf 11409866894) (lf 119861130461395) (lf 68727329415253)) (node (node (lf 98966516727957) (lf 136355146301546) (lf 98966516727957) (lf 98966516727957)) (lf 101717107974297) (lf 123709622509721) (lf 3162383)) (node (lf 981886983952629915) (lf 12027664488512367419398) (lf 6376087631) (lf 3424599)) (node (lf 1417385) (lf 44535523106831) (lf 1630362445917470762) (lf 3187075))) (node (node (node (lf 13758505101) (lf 123157785346106) (lf 13758505101) (lf 13758505101)) (lf 63225878454323) (lf 14832836821) (lf 2039929)) (node (lf 100615985504407) (lf 11584834534455804051498) (lf 121510733439179) (lf 3227941)) (node (lf 8117414157133615939724) (lf 14027399367) (lf 123709890896033) (lf 3440993)) (node (lf 3825606697) (lf 62127843434573) (lf 68727060930605) (lf 86871082516496))) (node (node (node (lf 1302671) (lf 2064508) (lf 1302671) (lf 1302671)) (lf 12416622771) (lf 12617996332616565440534) (lf 1711436585663037532)) (node (lf 119307817394327) (lf 68723570860077) (lf 53332555767837) (lf 3522871)) (node (lf 88521357582479) (lf 120410416455883) (lf 1612345848116297798) (lf 3342697)) (node (lf 12550774955) (lf 114912858316945) (lf 1657386792527921200) (lf 113259898847256))) (node (node (node (lf 6493974569610265067656) (lf 126458467762266) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101717107957927) (lf 53332287348761) (lf 2072801)) (node (lf 50029725442067) (lf 4228341791) (lf 123709890928797) (lf 3162439)) (node (lf 53328528744465) (lf 7315529805) (lf 66527500755017) (lf 3391859)) (node (lf 11879686315) (lf 8855446076609772716176) (lf 1666395641519816754) (lf 128653330300956)))) (node (node (node (node (lf 1269901) (lf 113261912113206) (lf 1269901) (lf 1269901)) (lf 1369121227708629008) (lf 1744981) (lf 13724918087124272185396)) (node (node (lf 17044108140563) (lf 138554706460786) (lf 17044108140563) (lf 17044108140563)) (lf 136901614297241) (lf 123709622493337) (lf 3522833)) (node (lf 51129237069837) (lf 127008023060679) (lf 6375989279) (lf 3211609)) (node (lf 1368103) (lf 12322848423588720590862) (lf 129758144512170) (lf 3416479))) (node (node (node (lf 918828892453732493) (lf 133053390143546) (lf 918828892453732493) (lf 918828892453732493)) (lf 102816619602099) (lf 14832803989) (lf 1693419988130267224)) (node (lf 100066162573463) (lf 11584834533905444192282) (lf 990912328639266970) (lf 3309863)) (node (lf 18144022454287) (lf 14564335817) (lf 15101206689) (lf 3539297)) (node (lf 12416524455) (lf 44535523123217) (lf 139104396091627) (lf 113259361976336))) (node (node (node (lf 1187857) (lf 126457662455886) (lf 1187857) (lf 1187857)) (lf 12685090997) (lf 118211661586583) (lf 16980549853)) (node (lf 119309428072601) (lf 103916399665309) (lf 68725718556701) (lf 3391803)) (node (lf 87971601760398) (lf 14698520779) (lf 128108608643271) (lf 3457387)) (node (lf 129205167038635) (lf 132506252353743) (lf 16175177937) (lf 128653061865496))) (node (node (node (lf 7674638256168252850312) (lf 138553095848026) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101167352135846) (lf 66526963769429) (lf 138555110064352)) (node (lf 50031738740763) (lf 1679561) (lf 139103053652125) (lf 3342667)) (node (lf 88521357598865) (lf 14027432139) (lf 13282196222757367775272) (lf 3539315)) (node (lf 11879686285) (lf 63228026200147) (lf 134706483716275) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe6a451c41508c1 0xc12452c3c10a22 0xcdc1d648a7867e 0xc1c2ab48a98762) (w 0x22b63d3874a9157 0x2222353c7a70d4d 0x1f82457c8810ae2 0x22c644d88850912)) (q (w 0x1db2459c7910f1d 0x176c45ac78f0f22 0x22e607f8836916f 0xc1245dc54d0acd) (w 0x1e4439b48bd8936 0x14c4460c78f117f 0x23162b8863e9187 0x19c2463c6a70e65))) (q (q (w 0x232e34888c98f5e 0x233e0a888cd8d5e 0x234634a87a50ce1 0x1e9c3c548d38f16) (w 0x235e3d3873291ab 0x236639987a70f49 0x237629888db8ce2 0x1ae236ec7a70db9)) (q (w 0xbf40ca86f30e62 0x2386469864291bf 0x15743a8c68f0ea1 0x234e46988c491c7) (w 0x1a5634a878b0c81 0x163246ac8d50d9d 0x105425c48e58386 0x23a61bf88a691cf)))) (q (q (q (w 0x1e9c3b448eb875e 0xc12477c7a511db 0xc9a478c3d707ba 0x1ac2479c3b11152) (w 0x1e243b146b18d26 0x16f617e85bd0dde 0x85a34ec73d0d39 0x22dc46248f583c6)) (q (w 0x23de1228280916f 0x1fe247cc2450591 0xeba47dc87b0996 0x5dc29848fd87ba) (w 0xbe440248ff879e 0x2e4481c81d1203 0x211c3ea84630176 0x241623584750912))) (q (q (w 0xec2483c0ff029d 0xf841d748eb91d6 0x242e0c1815e9213 0x162a486c0bd02c1) (w 0x18d2487c33b0ac6 0xb4c32c426384c6 0xcfc23349118c3a 0x23b43a54913866e)) (q (w 0x84c01485a28e97 0x76c11185c3122b 0x5b40518150922f 0x95c123491985f2) (w 0x24760c3884a9237 0x212442584e910ad 0x23a621788e8923f 0x15a2490c7890ddd))))) (q (q (q (q (w 0x21342c08923835a 0x160642a8851103a 0x249642b82e71061 0x249e3ce879f0e69) (w 0x56a494c0b902bd 0x1740ae492b8172 0x24be39e873a925b 0x1c22383c7710e0d)) (q (w 0x1a3436947098e7a 0x24c6463852e8da7 0x1ccc390c7a70e41 0x24d634886e09267) (w 0x1aa449bc79f0dbd 0x24d649a87289273 0xea249dc7210f35 0x1eac338493d8642))) (q (q (w 0x24fe1b288448f57 0x250627883570979 0x211a45ec4931179 0xc124a1c84b0a1e) (w 0x251e422894587a6 0x2526402851d108d 0xae24a5c7a70d9d 0x1e4438b494d8462)) (q (w 0x11544a8c6ab129f 0x25563d3871292a7 0x20124abc6d30d55 0x253c382495985ee) (w 0x25760ec821292b7 0xc124afc1ad0509 0x11d441644f189e2 0x1cca4b0c8251042)))) (q (q (q (w 0x1e7c3ce496392aa 0x1a4634886ae92cb 0x12c4357c1111091 0x1e6435a496787f2) (w 0x84a4b4c1950db2 0x1bac17e496b80ba 0x65434586ba92db 0x1aee01282168d17)) (q (w 0x75c16682c904ee 0x25c6389845492df 0x5724b9c3650979 0x25de087897580ae) (w 0x117c1d849799062 0xb2c01582c892f7 0x25fe0f1821092fb 0x43c4c0c05702c1))) (q (q (w 0x261602c88449307 0x5824c3c1e30b45 0x24dc368498980ba 0x181a4c5c2750572) (w 0x15342cf46258c4a 0x263e27484ba931b 0x1c024c8c50f0a5d 0x265639989938f4e)) (q (w 0x1e7c3914997873e 0x12c44cdc7151333 0x267e38386ac933b 0x1d4438c49a1873e) (w 0x269622a855b1347 0x26a4d3c05b075d 0x26a6132843f025e 0xe0427381170061)))))) (q (q (q (q (q (w 0x26b61b284b89357 0x85a4d7c1ad0ad5 0xc9c01789b1835a 0x26ce02d83af075a) (w 0x21424dac1e1042d 0x19ec33e88550ae2 0x21242018852936f 0x26ee2b8855a9373)) (q (w 0x20544dec5451021 0x27062a28882937f 0x84a4e1c25b0135 0x271e02d89c583c2) (w 0x1dba3d7c73d0f5d 0x168c2a9468f8d1e 0x134c43a476f805a 0x168a4e4c7f31116))) (q (q (w 0x17424e5c1f90406 0xc0c1fb49cd870e 0x1e9c3ac49cf8602 0x22d645a86448eb3) (w 0x1de24e8c3f90981 0x9c03b47798f22 0x1e9c3ba49d38042 0x27560bc815a8eeb)) (q (w 0x275e0cb819b054d 0x19124ecc7590f35 0xecc1d749db8f16 0x95c12f82ca93bb) (w 0x1e364b2878c93bf 0x1acc4f0c7970d01 0x205a4f1c1950002 0x1e7c3bb49e58c22)))) (q (q (q (w 0x27a60cf855c93cf 0x1dde3bb879f0e99 0x624f5c43b0135 0x279440c49ed868e) (w 0x1a0c340800093cb 0x1a0e4b2876a8d03 0x19124f7c6110bf1 0x142a4f8c27311aa)) (q (w 0xf6c18249f38862 0x1a4e34986e293eb 0x169a371c09d02c1 0x27e601589f7805a) (w 0x27ee01380290b4d 0x1c022dfc5bf0b3d 0x22d42ed48ed91da 0x12e427684f0916b))) (q (q (w 0x13c608884c089db 0x84a3afc7710ebd 0x84a3b8c1f903fa 0x27fe0d789fd837a) (w 0x1c3a3adc79f0eb5 0x1bf2387c6eb0f2e 0x1644a446fd8f2e 0x280e0cf82729403)) (q (w 0x12f2502c5ab0cb9 0x26144544a078222 0x282627284e7060a 0x25244a18111097a) (w 0x1454424851b108a 0x146c4228365108e 0x282e42385151092 0xc12506c28d10a9))))) (q (q (q (q (w 0x11a4231831b091e 0x28461b28848941f 0x2f4509c8050a32 0x285e19c8324942b) (w 0x58250cc46908c6 0x212405e81110052 0x211428f8517100a 0x24fc4244a1b9416)) (q (w 0x119a50ec50d0a22 0x56a50fc4950636 0xe9c4864a21805a 0x288429e8467005a) (w 0x212c50d8a151426 0x13021d3ca0b143a 0x16ac2ec4a13882a 0x2f40888980942b))) (q (q (w 0x145c40288491437 0x1d3a510ca0b0a3e 0x4444c4474f8f22 0x282c05e8a21108a) (w 0xe9c29f83ac8f23 0x28844c2815f108a 0x14344258a0b017a 0xec23c8c7911092)) (q (w 0xf644a34a238642 0x139c25e4947908a 0xea4207831b060a 0x289e01283ac944b) (w 0x21142078947144a 0x28a618d8304944b 0x26b401284e70756 0x139c18249ad8982)))) (q (q (q (w 0x28b627284b89457 0x26b2517c4e70971 0x28b44a349ad945a 0x212c4248a25135a) (w 0x1e4440285130a32 0x282c1d38a21108a 0x1e4616c87ec874f 0x84c4d6c02b02b9)) (q (w 0x6bc0de853f1443 0x123c4c284610642 0x282c1d38391128e 0x28b44248519100a) (w 0xc12518c391128e 0x13c44024a33886e 0x143428984f19092 0x28c65188a359096))) (q (q (w 0xc1251bc05d0759 0x14644248a2d145e 0x28dc1d488050636 0x28b65058a31146a) (w 0x13c2518c54511c5 0x28b4422851f0a2e 0x28b650f884489e3 0x21144a3831b0751)) (q (w 0x28e629f815e946b 0x26141d683b108be 0x145c28c8845100a 0x13c4505840f1092) (w 0x28dc28c88049477 0x21144a38a251092 0x289651d84f11416 0x44451dc53912e9))))))) (q (q (q (q (q (q (w 0x212428f8805140e 0x215a512ca250a2e 0x117c0b04a3d8cee 0x20144c281110762) (w 0x14442898849108a 0x13c4512884b0a1a 0xbc10944f19416 0x6bc0de84f1144b)) (q (w 0x28fe1d38a0b0642 0x12ea520c11102c1 0x27fc18f830509ca 0x290422f802f06be) (w 0x201442588490222 0x211428f85110a2e 0x13c41d38a0b147e 0x290e19c8462947f))) (q (q (w 0x28fa522c3810975 0x13c251fc4f10052 0x251c1d74a478052 0x144c28f884b108a) (w 0x1a52524ca47147e 0x9cc42b86cf0c22 0x161442a828d0cee 0x19bc4ff85670ade)) (q (w 0x1f5404e881d033e 0x214c01681610172 0x201423084150aa6 0x291c01783011492) (w 0x212c24a8a3f074e 0x21241b48a0b0a22 0x212a34ac4f10a2e 0xd941ec88490a1a)))) (q (q (q (w 0x13c434a8845075e 0x8ba34aca47147e 0x19ec2c64a498336 0x10442a985670386) (w 0xf7c24789ff08c2 0xe441d78367128e 0x291c51f83a71416 0x28744258695005e)) (q (w 0x123c23043a789e2 0x21241af8305081e 0x1a5451f8a0b0a2e 0x13c62788a1d1096) (w 0xe9e27883a71089 0xc12278c8e908cd 0x207234ac48f092a 0x23a6143828d0506))) (q (q (w 0x147c4ffc1611009 0x27fa505c93f005a 0xb450588490a32 0x282e118828493ff) (w 0x28fe28989851009 0x27fa523c1970551 0x1a5423349ff8052 0x29362d1884e9497)) (q (w 0x211428f8a071009 0x27fc233853b0752 0x293e4c283b08a77 0x252428d8a51908a) (w 0x14ee4ff853b108e 0x144c4228a4f1009 0x27fc29d884b0a22 0x293e02c83b08a77))))) (q (q (q (q (w 0x201428b884513fe 0x14ee29d88490a32 0x244c529c4310609 0xea429d838508d2) (w 0x292a52ac9ff108a 0x145c425884909ce 0x292e29d8a550a22 0x13944a38a010755)) (q (w 0x146c28a88451092 0x14ec52588471286 0x147c516453b93fe 0x289a500c8051292) (w 0x13945154a2d93fe 0x147c08888049457 0x28b64248a2d108a 0x292e308867b10a9))) (q (q (w 0xc14500853902b5 0x28b442484e509ce 0x27fc4248a2d097a 0x211451b88049403) (w 0x27fc50085170a32 0x2806165883093ff 0x27fc42283a51471 0x145c35743a58a76)) (q (w 0x283a1d2c981074a 0x21144a383d3081e 0x252428c851f1092 0xe964ff83a5100a) (w 0x20140888a3f02c1 0x144428688490a26 0x25ea1d2c3a51096 0x144c4028a1d00b2)))) (q (q (q (w 0xe944258511108a 0x201450e81110982 0x28d229dc84b0a26 0xe4418d8461096e) (w 0x139c34a84e5060a 0x151442744e78a76 0x28ec29d497b909a 0x211428f88050222)) (q (w 0x27fe25d84e789ce 0x27fc50ec02d0971 0x251c1d549ff89ce 0x94402851f108a) (w 0x85a516c02d0222 0x28b425e802f0052 0x117c273853b074e 0x139e4ff840f074a))) (q (q (w 0x85a29dc94b0ed1 0x27fe1d6894b805e 0x14644028985074e 0x139c4248517108a) (w 0xec41d3894a945b 0x211428c8805130a 0x252e27388490a2e 0x143451ac67b1095)) (q (w 0x1e3c30786409477 0x5f404b868d0886 0x5740cc876d0a6e 0x864015822f0bb6) (w 0x15c410a821703b2 0xe9c51d8855051a 0x1f5428c8805130a 0x21441f089470766)))))) (q (q (q (q (q (w 0x212c28b884507be 0x79410b40978a1a 0xc8404b884c874f 0x251c247894b08be) (w 0x2f405c881d145a 0x1464422884b100a 0x139c42485170a1a 0x1d7c2cc4097874a)) (q (w 0x212428d893e874b 0x139e04b88470a2a 0x14542738a071091 0x14de04b8949108e) (w 0x250c28a8a091091 0x211c28d88451292 0x25e29b84e7012e 0x1baa273c3d91289))) (q (q (w 0x14de17e800113c2 0x2440478011001e 0x23e0b880cd019e 0x246119823913c5) (w 0x572067c2670c69 0x91414242338096 0x1a3612282ce8473 0x1bae025818302b9)) (q (w 0x141a3b6c3390645 0x14c2282c5050606 0x1cf43b94507879e 0x24fe20a84628f1f) (w 0xea24a1c43d0c09 0x290c234494586c6 0x252652284c0928f 0x15424a5c2450c19)))) (q (q (q (w 0x1e7c35449e18aca 0x282630888e0940f 0x1ea2516c8db0a59 0x19c42578a3b9332) (w 0x290e28684c9147f 0x15aa522c34d0a6d 0x12ea52ac341066e 0x18043184a1d943a)) (q (w 0xe242e74a5784ba 0x166c15a85fa94b3 0x117c22e844294b7 0x297e2d5859494bb) (w 0x72c530c33d0035 0x11544b1853094c7 0x3fc17b814c94cb 0x1c8e503872294cf))) (q (q (w 0x281e07f84b314ce 0xf4417e89210e19 0x10141fd853687a3 0x128c24f83048e1b) (w 0xd4407984b29243 0x97413382c894d3 0x53c463853094d7 0x532536c0450786)) (q (w 0x1912537c2f701e2 0x230e2b884891186 0x12ca538c32108d1 0x27f410b4a738992) (w 0x29d633b82f293fb 0x14b2513c02d144d 0x1df253bc4b11266 0x29e639485f50e7a))))) (q (q (q (q (w 0x62465c8cb0e51 0x72e07180e50396 0xd4c34486e70dfd 0x14c1d74a7b8002) (w 0x29fe0bf815e94fb 0x181a3c7c78f0e75 0xf2c2ea4a81848a 0x41c0ae4a838ae6)) (q (w 0x1c5c45f852c950b 0x22fe1e085d48e2f 0xc24a9c9530299 0x79c3464a878066) (w 0x2a2e1dd85309513 0x155a546c4890a59 0x1c6a547c7470a96 0x11543d7c6710f5e))) (q (q (w 0x2a4e4668a669523 0x28b254ac7a90ce1 0x1e9c4b84a9789ba 0x2a662648a2c92e3) (w 0x1e763ce879f0f51 0x2a6e32b87a98ce2 0x196237ac6f505f9 0x235c3674a9d8f36)) (q (w 0x1eb63d686708d9f 0x1e963d288d70a55 0x2a4238dc73d0e35 0x197246bc0b305f2) (w 0x30a3cec6710f3a 0x1a4c3d84a918302 0x195a15fc671057e 0x58c0ae4a9f8f36)))) (q (q (q (w 0x1b5e37486d69543 0x2a8e33882710f62 0x2a8a552c02902b9 0x1502553c0a7051a) (w 0x1e8c32e4aa98316 0xae23d1c73b0e7a 0xc942304aab85b2 0x2abe19383a8955b)) (q (w 0x532558c9330a5d 0x23bc3384ab38166 0x2ad6192846691df 0xa0a55bc5710aad) (w 0x253c2294ab9838a 0xd2c2d34abb8e6e 0x2afe0d58568957b 0x2b0631482410c0d))) (q (q (w 0x15b2377c6ef05f9 0x2a52472c56711ca 0xaec36fc6df0f3e 0x2b0e13382ca8f3f) (w 0x2aba562c34b0b45 0x2b1e18284e706b2 0x2a3a517c35d145d 0x1c3434385730e62)) (q (w 0x115420280030002 0x1c04389839f089e 0x1ccc39e87a70ea6 0xc3c287852b0e76) (w 0x70c2c445738782 0x1c4e2a185568e03 0x129a39dc0ff0965 0x2ec25347a78172)))))))) (q (q (q (q (q (q (q (w 0xbf2547c46108d2 0x146433846f38de6 0x2b2e2a186049593 0x1814306825d0c69) (w 0x2b3e0f985bc959b 0x19c2568c8c10c7d 0x265429747a58f4a 0xbf24cac045073a)) (q (w 0x265c298470f8e1e 0x1ca639e8728932f 0x9c2569c1150981 0x2542214ad58166) (w 0x2b5e2478aac8887 0x2b662cf802f0b39 0x14ba36fc6df0571 0x23662648ac911b2))) (q (q (w 0x12c2564c0ed0961 0xe6a51dc6711476 0xc3c4524adb861e 0x2b7e190846095bb) (w 0x53a570c19f0ab1 0xc1c1cf4ae3808a 0x1144d0814e95cb 0x2b9e0e0801a9343)) (q (w 0x299a48cc5131231 0x15c1d34a678a32 0x29ce2868a7295d3 0x240a559c2f91565) (w 0x13e44d5497992f2 0x262e17a898a9357 0x29b2532c50f14c9 0x143454c4a6d8a3e)))) (q (q (q (w 0x29de2868a769533 0x259a4d0c51f1341 0x144c46c4967812e 0x1a1e343800091b3) (w 0x2344c6890001 0x1acc0ca40018d0a 0x1ace35a81948d0b 0x65235ac6b70329)) (q (w 0x1b9417d41958d72 0x1ade37682fc85f7 0x19c217ec6f105f9 0x1cf435246718f62) (w 0x1a7e374869e8d4b 0x1d02350c6e90d41 0x1e5c37b46b98f2e 0x1a5e3cb86968dcb))) (q (q (w 0x1b0a35ec7970d79 0x1e5c17d46c38f2e 0x1ace3cc86b285f7 0x1d0a35bc7990d6d) (w 0x1e2400046e98f12 0x1ad63c486b48003 0x1d12376c7890ddd 0x1d9c17e46ef8ece)) (q (w 0x1a1e398868685fb 0x1b02378c7310de5 0x1b9c36446c18dce 0x1a2637386888d93) (w 0x295a373c1c3121d 0x147455946f38866 0x1cc628c8a068def 0x1dba39ec38b1355))))) (q (q (q (q (w 0x5bc53647418056 0x1d1628e88d68e87 0x17523b3c0ed12cd 0x11bc37846518ca2) (w 0x50c1d0476f88f2 0x253c38384b508ae 0x2a543d587ad1332 0x1e5e1a88ada8f13)) (q (w 0x2aaa3ccc9990e05 0x9e448d47b181f2 0x243e19888de91af 0x15de2bb857911bd) (w 0x166248dc8ef0bb1 0x1641d749678562 0x250e21889429357 0x281e30384330c19))) (q (q (w 0xe8452bc99f029d 0x2c4055868894db 0x12ca559c1511557 0x3e432e893b9276) (w 0x14da56dc2d909a6 0x29a2575c3110612 0xfe45654aed89a6 0x4dc13280989597)) (q (w 0x2bc6344874895df 0x1822579c6890e21 0x295c1ce4af587f2 0x1e7252bc045078a) (w 0x5ac52b479d8b56 0x246e2d5891a94af 0x53257bc3f90975 0xe7a57cc8c90d22)))) (q (q (q (w 0x291257dc0430626 0x1e642574afd8812 0x1df439484b095ff 0x2c0e39487529603) (w 0x196c3d885f10961 0x17c62f8865a960b 0x169c583c1fb0ba1 0x114a585c59d1613)) (q (w 0x16a42ea4b0d814e 0xc441848a44961f 0x1d5637887549623 0x7d42dd86f10ec9) (w 0x2bc657885468ecb 0x24a2589c24b04fd 0x16d446f49298302 0x8c42fb4b158b6e))) (q (q (w 0x23be47785d4962f 0xc6258cc5ab0ba9 0x2c2a37dc6890df6 0xfe42314b0b86c6) (w 0x134c07c8b049637 0x3cc26984b0960b 0x2c7e3bc8724963b 0x102a53cca79095d)) (q (w 0xd442574b218e1e 0x28fe1a88a3e9647 0x118a3d2c3c10f49 0x13fc1824b258172) (w 0xfe42574b2789fa 0x18ac20884429653 0x176c0db86409657 0x16ac32b4b2d8afa)))))) (q (q (q (q (q (w 0xc1c1fc8460965f 0x1182598c8a5095e 0x160c2b34b338836 0xc7c2b34b35863e) (w 0x2cd62a68b34966f 0x2b3259cc0b908cd 0x15342ce4b3b8a9a 0x2cfe18f8466967b)) (q (w 0x188632282530c41 0x2d0631584110c09 0x119a310c6210c7d 0x18b43034b438176) (w 0xe6a5a3c241168b 0x1a225a4c37506e2 0x10325a5c39f0006 0x2d3622784550112))) (q (q (w 0x2242068b4b0e21 0x12f25a7c44f08aa 0x2d4e0858b5186d2 0x138e376872d09c5) (w 0x1bb62e0835d0b39 0x2b3a396c3550735 0x15c42ea85db06f6 0x2d5e183846696ab)) (q (w 0x2d661bd83710b29 0x11823abc68b0ead 0x249c2964b5b863e 0x2cba5afc65b16bb) (w 0x270c0734b2f8c22 0x15b419d856896c3 0x2aee55d852c96c7 0x2b625b2c10d0595)))) (q (q (q (w 0x2742344b678a9a 0xb3412c824896d3 0x24c40a64249859e 0x18b412186069263) (w 0x2db608482cc96d7 0x2dbe1818419145d 0x25325b8c7a90cb5 0x253625d860901da)) (q (w 0x2912594c34b1651 0xc3c2274b738162 0x2dde2da85d496eb 0xc7c5994b79876e) (w 0x9144be4b7b8602 0x2dfe04e8b1a96fb 0x3aa5c0c24504fd 0x267c1ce4b838136))) (q (q (w 0x13cc2778304970b 0x169c1c48b0689e7 0x1b140ea4b078b3a 0x236c29746c58d6a) (w 0x1cb437e896c970f 0x1d563aa857e8e5b 0x137416c87a30a5d 0xa0c12b824a8f47)) (q (w 0x1045724b89850a 0x12e2572c16108ce 0x2ac22b4b8b87f2 0x12441824b8d880e) (w 0x161459b4b8f8932 0x1354236852a8b0b 0x12942508304966f 0x10dc1c288a6894b))))) (q (q (q (q (w 0x1a1436181d2914f 0x1eac3bc85f49723 0x2e562b785669727 0x2bf25cbc01301d1) (w 0x24cc2594afd87fe 0x100c5ba4b998a5a 0x2e6e076815a96eb 0x14da3d7c7af16e9)) (q (w 0x1c8459844cf899e 0xe141824b319326 0x2e7e1e08b18973b 0x2e8631482430c11) (w 0x16125d1c4170c09 0xb645824ba58a9a 0x14c0bd815c960b 0x2e9e190856680a7))) (q (q (w 0x2ea618385450aad 0xd4a365c6b30d95 0x188a1a9c96d0dfa 0x93e2fa85fb049e) (w 0x1762311c4771619 0x13cc25e46fd8f1e 0x113c0058318961b 0xc6c599400b88a6)) (q (w 0x9c1d643198602 0x2eb6308865a9757 0x1be2460c8c10a59 0xc0428146f98d6e) (w 0x15e40d08558975f 0x2ece05981509763 0x187a5dac34b0759 0x28ca30fc6f10f0a)))) (q (q (q (w 0x15bc2b54bb78702 0x2eee1fc8a429773 0x187a5dec6b114cd 0xeb25dfc2550852) (w 0x189c3024bc186ce 0x19745df86569787 0x27d61ea89f4977f 0x2f1649e8029075d)) (q (w 0xb40ae4bc78642 0x299a5e5c3b11793 0xc6c4d34bcd8166 0x2f4612c8246979f) (w 0x294a5e9c34b0761 0xc1c22a4a538702 0x1e16378878497ab 0x2f5e2ea878f0a61))) (q (q (w 0x23925ecc42f0835 0x14c25edc567068a 0x1c6c3be4ad195a2 0x2f7e201845297bb) (w 0x113a59cc8bd1671 0x15c42ed4be18806 0x12bc4cd845697c7 0xd4457f879697cb)) (q (w 0x2fa61e787a297cf 0x1bf61e786fd0a0d 0x22da5f5c4dd16bd 0x150c2ac48b78ae2) (w 0x186c58a4bed833e 0x3e42584bef8c3a 0x2fce2a688e497e3 0x2fd62d185e10425))))))) (q (q (q (q (q (q (w 0x119a5fbc1e50b45 0xc1c4cb4bf9892e 0x1444231846908d6 0x2fee0f182ce932f) (w 0x169a5fec4891531 0xb6432e4bff8a9a 0x15ec2be8b149803 0x300e02d83ac8afb)) (q (w 0xb8c602c2df0339 0x302607d8688980f 0xc12605c2530cb5 0xb3a606c4f909ee) (w 0x17d2607c2cd04b2 0x4341664c118c22 0x30562658a769827 0x181260bc5431729))) (q (q (w 0x84a21cc439085e 0x78c1664c198452 0x30762f182129837 0x84a60fc54d0871) (w 0x16c1d84c218446 0x309621784169847 0x85a613c5e90425 0x30ae4fe8c29835e)) (q (w 0x100c4ce4c2d83ca 0x17b44f0499d97c2 0x30c61148214985f 0x572619c1a90ad1) (w 0x276a61ac10502fa 0x24cc2574c3792aa 0x266c22749338a5a 0xb40b0499b896a)))) (q (q (q (w 0x1e163c286209873 0x1e403e81c714c1 0x30ee0e181ae94c3 0x2c2659e854d1611) (w 0x30f612186290c0d 0x842565cacb14bd 0x14640a74c3f8352 0xc741824c4181e6)) (q (w 0x310e0cf8216863b 0xeb2622c1750fcd 0x67c2b64c47809e 0x312e3a785589893) (w 0x17d2626cc430ab9 0x27c23bbc55d0eee 0x159c2b6856f033e 0x313e21b84ba93e3))) (q (q (w 0xc12628c5e70425 0x118c19c8949189e 0x9641794c4f88d2 0xb3a62ac1fd18a7) (w 0x316610b8c5784fa 0x2e7262dc1e10599 0xcdc26084bd0862 0x4445278a37173b)) (q (w 0x17a44e74c5d86ca 0x181412e824698bf 0xac6154c618c1a 0x3196015821698c7) (w 0x1962278c4f1075d 0x4440ae4c678b66 0x31ae20a860c98d3 0x1054302825d0c19))))) (q (q (q (q (w 0x31b4123860c98db 0x7841244c6f882a 0x31ce095803e98e3 0xa0a63ac0571219) (w 0xbc6154c77835a 0x31e61d783ad0642 0x2f2a63dc679045d 0xe242854bcb80b2)) (q (w 0x31fe1c485d098fb 0xeb2640c3210ad9 0x166a5cec3b1173a 0xc7c1824c838ebe) (w 0x321e1fc85fa990b 0x168a644c23b0bf1 0xc5a645c34b0b52 0xe141fb43178df2))) (q (q (w 0x32364f385f88df3 0x29c2647c23b04dd 0x13c61908a2309e2 0x3246217845911d5) (w 0x1932649c12b0061 0x8140184c958b12 0x80c2e84c9783f6 0x2d5e2358b569933)) (q (w 0x12f25e7c913179d 0x326e56984190862 0x19625dac3b31769 0x10c420c478d8f1a) (w 0xf6e1ed83268833 0x17da505c19f1415 0xe0c2d34c9d8a8a 0xc3c1cf4c9f8b3e)))) (q (q (q (w 0x328e1e285da9943 0x114a5ebc3c117ad 0x5bc3de4ca58166 0x56a653c84b100a) (w 0x13742964ca9820a 0x170e2e1859e9957 0x327c2cf8c990599 0xcfc1a0864c9933)) (q (w 0x132c55884b2995b 0x1a1c3634ab18cde 0x941094caf83a6 0xb3a659c2cd1963) (w 0x32d610882771962 0x152a65bc1fd12dd 0x24ec5024cb98d72 0x190249dc66f06a2))) (q (q (w 0x88c658478d8f1a 0x25644b788309977 0x240c14b829b033a 0x16ac2b8878c92df) (w 0x181c50382628f1b 0x32d265ec85304c7 0x7840ce896f03fa 0x240c14b829b1062)) (q (w 0x6bc108496f92b2 0x78402b8216996b 0x207417a8831197f 0xd441e18ab09983) (w 0x3306660896e9987 0xa12662c67d1095 0x7641084cc7816e 0x2dc4c04cc98446)))))) (q (q (q (q (q (w 0x17e42698b009997 0x41442988490fda 0x3b433782390226 0x1c842d58a9e8227) (w 0x332426484b110a2 0x44c5c484151092 0x11d44238b2507f2 0x3b405b866f08d6)) (q (w 0x1e340bc87908227 0x332402b885102be 0x8e464e88528f1b 0x1e2c3ba878d1062) (w 0x332c05b81130c86 0x1fb45f487bc8227 0x16ac0b1817902fe 0x332402b885102be))) (q (q (w 0x184442982391062 0x44e05b866f0226 0x44c0af81811095 0x2154663823100ae) (w 0xa7c14d80b7033a 0x25bc1438cc1052e 0x15c0af4113909a 0x193c13b82628473)) (q (w 0x1e3630888530c6e 0x1e34153825704c5 0x153c327861110a6 0x18dc08981bf0b1e) (w 0x44c0df81ae8f1b 0xc3c2018776953f 0x19f452f88508eef 0x13243bd884b0ebe)))) (q (q (q (w 0x29e63378a790bea 0xfe42348a171649 0x15143bb884714f2 0xd441c8819f109a) (w 0x25bc05b8637197a 0x1e340898a9f04ee 0x1dde327858f0a9e 0x11d4460c8c10c85)) (q (w 0x212c59284d3108e 0x5e40c080df0fda 0x25bc143866f02c6 0x29e602e815e942f) (w 0x15e41e482db11bd 0x1e6c320852f0cb6 0x121423f88b30e66 0x12c453b87250e42))) (q (q (w 0x134c02e816101da 0x1fb43de884b07f2 0x5e40bf8181142e 0x1ddc4228a7902c6) (w 0x25bc05b82870cde 0x6fc14b819d03d2 0x21343c68113153e 0x15c05b8a408793)) (q (w 0x25bc54f83c91092 0x15e614f81ae8793 0x44c0df83c910aa 0x95c12f8a008227) (w 0xf2640e82a705ea 0x6fc12b8277054d 0x207417a89788eef 0x25e608788308f1b))))) (q (q (q (q (w 0x28060d6881d05ea 0x28043c680d51301 0x44c0d6896f0226 0xa1411882bc8227) (w 0xb643d1881d0b26 0xecc087883105ea 0x1c84539834b075a 0x19bc39f87330d26)) (q (w 0x21144c2816101da 0x289c1d9852f0d5e 0x19bc422898502c2 0x330c35742bd89ba) (w 0x1ef415e816101da 0x5e43f6816302fe 0x35402b81811096 0xc8a06ac11312de))) (q (q (w 0x15c4b742bd96c6 0x1abe0f088308647 0x2dc40e821705ea 0x44c06a832302be) (w 0xc3c42340d592de 0xb344184113909a 0x67417a81db0ee2 0xa7c15082a3103a)) (q (w 0x285e2a685688f1b 0xc8e4b7832302c1 0x67417a82971039 0x76c0e28a419062) (w 0x29e610b821503c6 0x674100802d0b45 0x6fc06a884f052e 0x20c254fc2070646)))) (q (q (q (w 0xa9c17a825f0592 0x6fc1038a9f103a 0x76c5204a9f8eee 0x15e454f4a4183c6) (w 0x84c4b783231402 0x213c53c81bf1482 0xc8e4b7805701aa 0x43c2bcc78d0791)) (q (w 0xbd453c8831037e 0xc8c05b881d00ae 0x3564b780d5109e 0x2dc0d78a010af1) (w 0xc8e53c81bf12de 0xa9c2bcc25f0591 0xbd441886730eee 0x290406a8857103a))) (q (q (w 0x168a3bbca79037e 0x674100878d9872 0x84c1918777052e 0x25bc53c81bf1482) (w 0x1dde33a88508647 0x28060e281bf0421 0xc8e4b780570645 0x29064b78277197d)) (q (w 0x25bc520810f0595 0x67406a885705ca 0x15b2520c2970536 0x22b42ac4a79860e) (w 0x1bc410e8194953f 0x166c1e783730bb6 0x5fc15987bd0b2e 0x18541fc82390bf6))))))))) (q (q (q (q (q (q (q (q (w 0x1904482848508fe 0x279c3b4878b0c8a 0x15643a688ad0eb6 0x211a10ec5710a8a) (w 0x14c4183847508ce 0x22b449783cf0ab6 0x37c3c587930f7a 0x8e4320816302fe)) (q (w 0x87442986070c1e 0x6b4426854f0ae2 0xa1c3378285033e 0x25bc05b8323109e) (w 0x6740f4829f10aa 0x19dc42582970536 0x35442b867510a2 0x15c632898081bf))) (q (q (w 0x25bc05b80df04ee 0xf2206fca411062 0x8760cc82a1021e 0x26d40df8673054d) (w 0xc8e21884168567 0x25bc02b821d0565 0x37c40e82f51062 0x167a06ac0d510ae)) (q (w 0x8760ed80df8b8e 0xace0eb87710599 0x83a1e4c2570af1 0x218a2bcc1c5037e) (w 0x1ffa2e3c3c3079e 0x57a3c9c4c90996 0x14f442547ff8302 0xfe40b1846b182a)))) (q (q (q (w 0x156a29ec8490fda 0x134c51e496f936e 0x1d4c3948767136b 0x6723a9c84912de) (w 0x122411088550532 0x212c0c98c1500f6 0x298c19283370ea6 0x213429e8467060e)) (q (w 0x3543ea87ed1092 0x44400f810301da 0x67c012815f02c6 0x6b450c83f9037e) (w 0x14fc0c9453d817a 0x14f45138cb100ea 0x57c081802b01aa 0x1f3229ec0bd004a))) (q (q (w 0x1f6a3a9c7fd0912 0x85a4b7c87d0912 0x14f6012802b0a7a 0x31d251ec67310ad) (w 0xbd440e453d8a7a 0xe6a531c8311483 0x14f45314b0186a2 0x95c12f82c697d3)) (q (w 0x2fa261cc579054a 0x243461c4c9d83c2 0x2fa464e810f00ae 0x132453b4be981aa) (w 0x19bc57f83a09873 0x1fc426e887e95ff 0x9c16647938f26 0x207a64ec10f02ba))))) (q (q (q (q (w 0x1c5c5ef4cbd861e 0x32fe2a288268e2f 0x284a55dc66f1575 0xcbc2ed4cc18052) (w 0x1a744c98773073e 0x19bc008806b0d36 0x27ac0704011878a 0xd34386469b81d2)) (q (w 0x330e33b884a93d7 0x183c57a4cc790ae 0xbfc180850895eb 0x27263c989c89993) (w 0x118a665c9771205 0x1341094ccd817e 0xfa41824ccf83c2 0x88c0ce4cd187ca))) (q (q (w 0x32c266ac22719a7 0x335e16482cf03fa 0x6dc1288375121d 0x196432b85d503e2) (w 0x42c25e490f8bae 0xfcc17f83f499b3 0xfd61e0852e87e7 0xe6a66dc5710bad)) (q (w 0x304a4adc44f12b6 0xd442594c1385ce 0xfae1f5830499bb 0x2cca66fc10d0975) (w 0x16ac4774ce1864a 0x338e264880a91df 0xd161a283391175 0x169a672c5870ad1)))) (q (q (q (w 0xeb2673c36703ca 0xf846234ce986c6 0xbbc0cd82f0988f 0x151447187ac85df) (w 0x33ae1a0858c85e3 0x33b623a847d0fb9 0x33b43f184771111 0x21b424487d88fc7)) (q (w 0x33b620b860c90db 0x92a677c0bd0471 0x1622678c25d0c02 0x21c22c4c34118a2) (w 0x2262436c7e310da 0x33c4140487186a2 0x9c1084c5188c6 0x193419d870099e3))) (q (q (w 0x119c1418c51035a 0x211c5f48679017a 0x212c244847710aa 0x12c2628c46b0faa) (w 0x21242ad84d31606 0x1fb44268111136e 0xc1c1fc819f035a 0x118c141817d01da)) (q (w 0x14f46778c7508ce 0x215423e8847017a 0x19dc33d88570faa 0xaac235880518a2) (w 0x14f652082f70cde 0x32ec42a87010c99 0x11040b0802b120a 0x67402b8301086a)))))) (q (q (q (q (q (w 0x1106235825b1386 0xf3c32d89271321 0x214430784dd05b2 0x19cc33c864d10ae) (w 0x2ce4423847510aa 0x6417f8349067a 0x1ef43f6844101ce 0x58c0bf81791096)) (q (w 0xa040d381ad0472 0x11ac40e80b70506 0xbd617a853d01aa 0x298c05b80570ffd) (w 0x201429e82ab05ea 0x16c63c42f585ee 0x14f60f289148883 0x852482ccf10429))) (q (q (w 0x243248ac1c90386 0xac6134927821e 0x22f40c94991944e 0x17451c4b0380ea) (w 0x271602b89c49473 0x115a613c30f14c9 0x1514201855d1346 0xc243aa49a38cde)) (q (w 0x314619e80188eab 0x309263cc09301d5 0x146439d4cf188b6 0x329628e8ca48e77) (w 0x29a25efc51517bd 0x124c5954a698a2e 0x1e5e28b87969657 0x2b8a58ec5191639)))) (q (q (q (w 0x145c5764ae38a3e 0x2cde2878b3695db 0x2dd228cc519120d 0x14745c649078a2e) (w 0x2e3628e8bb296eb 0x1eba5d9c51117ad 0xc3c3aa47af8a2e 0x266e28a899a8eab)) (q (w 0x256a5ebc51517c9 0x1474559495b8a36 0x1e2628f87888a3b 0x2caa559c0571205) (w 0x143c3114b2b89fa 0xbde17b85188a1f 0xc6228cc51517c1 0xbe45c643198932))) (q (q (w 0xfd628883f48933 0x28fa311c5110f49 0x147c52b47a58a2e 0x145628a899c947f) (w 0x17324cec51b17cd 0x1a6402445cd83f6 0x18d43034a578002 0x100c60a4b8d940e)) (q (w 0x2f9626184ba97c3 0x2e725f3c5450ab1 0x158c61d4cf386c6 0x21a41e187ca99eb) (w 0x1ed41e187ee99ef 0x1745128a3699f3 0x2b6e1a88ada99f7 0x1f417f817f15cd))))) (q (q (q (q (w 0x7ec01085cf00f6 0x7ee48280510426 0x1ef2177c2ef04d1 0x7ec573c8450786) (w 0x1ea0fdc3b319f6 0x84c2c583490042 0x21141e187bd00a2 0x6b40d386e71356)) (q (w 0x144573407b8766 0x17ac03d821500ba 0x19f433c884b03f6 0x25641d98a410cea) (w 0x7ee0f2821280f7 0x256403d834980ae 0x1040cf821480f7 0x1b9e3a4854a8b17))) (q (q (w 0x212a573c16112b1 0x58c33e8cfb94ca 0xc3c573809d02ba 0x6b4426807b05ea) (w 0x854015890d108e 0x256402b8a410426 0x28dc1ed8a4e80f7 0xf6c03d884487b7)) (q (w 0x6b4015802f121a 0x256402b82150426 0xc3c449407b9482 0x19bc5f54ae790d2) (w 0x15ce1b9857297d7 0x153a67ec0570429 0x33f40d686070692 0x34060ec819c99ff)))) (q (q (q (w 0x18a46804d038482 0x69c1098d0319fe 0x29044ac805719fa 0x33fe47f8a3499fb) (w 0x26b2680c05712b1 0xbd404e8a6502c6 0x5824d6c84712b2 0x213a682c9590056)) (q (w 0x11541a487191462 0x19bc1878d05013a 0x33f4429895905ea 0x6b4426819f0426) (w 0x28c65208d01042a 0x28c4423802b1219 0x2904680821312b2 0x33f601788f29463))) (q (q (w 0x28c44228d05017a 0x8540d6821312b2 0x2562518ca411a02 0x14fc4254d018222) (w 0x341e0b987ec9a0b 0x2692684c02b1961 0xc3c52849a58cde 0x21342b889a5060e)) (q (w 0x84c0cf81ad005e 0x2f44238057042a 0x256452082f5013a 0x28c403d885110aa) (w 0x15c4ac8d0902c2 0x2d8c2c6407b92b2 0xc1c4d7458d8ad2 0xf046134a318ade))))))) (q (q (q (q (q (q (w 0x1acc36c829294a3 0x15c081815c8527 0x1b6602b8a208d67 0xc9a510c4cb0f81) (w 0xac1d888a9121a 0x4444864327805e 0x119c21780570836 0x342e0d680bd1432)) (q (w 0x56a686c6030aa1 0x1d5c2bf4d0f816e 0x1d5e2658b988aff 0x1fb41b2884901f2) (w 0x19bc5e4816302f6 0x2564422805105ea 0x9ec10b4b998696 0x21145cc8a369a23))) (q (q (w 0xf3c1e089590f7a 0x19dc6644b998766 0x1e400d83470a82 0x21141e287bd044a) (w 0x40c00f80b7146e 0x5740af802d0222 0x2692689c0570766 0x211c426819f136e)) (q (w 0x24344d88217013a 0x289c183802f1312 0xf1442289ab146e 0x212c68981830f7a) (w 0xecc03d8a4105ea 0x242a4d2c0571732 0x26944ac490b80a2 0x2e661208552934b)))) (q (q (q (w 0x344e2cf8c9f0ba1 0x1ec10c82f5116d 0xbd445a48b7934a 0x22d64d2807b0432) (w 0x19bc3b9892f19fd 0x1ef406a87d505ea 0x290414c819d0442 0x213a67fc07b038a)) (q (w 0x19cc42b8a150f1a 0x15c10089a50432 0x290414c819d03ee 0x33fc4ac807b038a) (w 0x7dc4ac80571a22 0x7145208299033a 0xaf42b6478d80f6 0xd2c1a88a4c857b))) (q (q (w 0x1e363c6885499ff 0x273268ac36711e5 0x168c51b82010ce6 0x345e02e832706ce) (w 0x273c00c849d16c1 0x40c51c80750326 0x24345e7815f144e 0xc9c4fe80bd0502)) (q (w 0x197c42b4a3980ba 0x26465685ab0272 0x64c4e783f70dfa 0x86417a866f1096) (w 0x58405b81630ba6 0x1ef44ac8a4100ba 0x7f433d807b00ea 0x1ec03a822f0336))))) (q (q (q (q (w 0xd6c01680230ba6 0xc1c5328a348cbf 0x58c04e865f134e 0x23cc0168bc902c2) (w 0x345c4278a39108e 0x211402e832713fa 0x174c03d8a4105ea 0x28f232fc959134a)) (q (w 0x1e5c4c98769142a 0x28e64d2807b0432 0xfe43f68c151469 0x286407681630206) (w 0xa0c105890d02be 0x1ec52082f5017a 0x15cc2ec4a3d92b2 0x25543478add0a32))) (q (q (w 0x14ac39987391326 0x19cc42588570992 0x86417a866f0cf6 0x28e418789a500f6) (w 0x197c1c88a3d108e 0x26ba2b9c8490aaa 0x1d740e4894f17aa 0x150c2a9859b1a06)) (q (w 0x19bc1c88351057a 0x29040d6807b05ea 0x197e0e7884f108e 0xec418389ad1469) (w 0x26c4017865f108a 0x27405e805715d2 0x21340d68c7704fe 0x269452088490ae6)))) (q (q (q (w 0xd945ce457392b2 0x1ce662e88448cbf 0x1d762a986030981 0xaf44268c271469) (w 0x27442381630eba 0xa0c13f890d02ba 0x824103802f0056 0x1ce41c889a505ea)) (q (w 0x290403d89590ae6 0xe6c2c8855c8413 0x1a3c38387510bb2 0x67c04e84550e32) (w 0x15c088821702c2 0x1ec10c82f50cde 0x21341878959134a 0x211c39c82091362))) (q (q (w 0x15cc02b8111121a 0x82642789591482 0x7fc037838b18e5 0xda40f28031097a) (w 0x15c088815d0412 0x256403d88550ae6 0xd4425a406f8f1a 0x11a442783f90413)) (q (w 0xc3c10088470b46 0x293c0c18845045e 0x2124298802d1096 0x57c0768d0102c6) (w 0x24bc4dd830702c2 0x1da43b98721115a 0x69c10385710bb6 0xa0c426819f0416)))))) (q (q (q (q (q (w 0x290417a866f18ee 0x26942e9807b0432 0x2132103c06f12b2 0x95c2b88285035a) (w 0x3540e282a9116a 0x1ec5208207050e 0x1fb2103c06f0c6e 0x29940b181730262)) (q (w 0x1bac4d7884b060e 0x8bc0158021109a 0x98410b856f0ae2 0x9ec45a819b04be) (w 0xbd414381c50552 0x2744d285d300f6 0x2dc3ea806f0c6e 0x81c05e884700ae))) (q (q (w 0x1632154c9591482 0x331a2b9cd030aa6 0x1a3c3998a1511fe 0xc1c22a871912aa) (w 0x8940e487bd135e 0x86417a866f0ae6 0x2744d285d300f6 0x2f442380b70faa)) (q (w 0x18dc10b82a904fe 0x2ba4427805700de 0xaa65208959040e 0x176c18789710ed1) (w 0x21341938571108a 0xbd433782170552 0x2744d2807b0432 0x2f4423805700de)))) (q (q (q (w 0xaa64ac8a41040e 0x17bc2a1860b10a5 0x22b4229855907f2 0x183c2ed876912aa) (w 0x9f442688b70ae2 0x211c154819f035a 0x1ec10c82f50cde 0x2f404e806f134a)) (q (w 0x1be4ac8a41040e 0x15a415e85e7146d 0xc1c4d6884a840f 0x28dc1d883b307be) (w 0xac486802f10a2 0x6b40378057042e 0x58c55d42a99482 0x2a141fc84c31096))) (q (q (w 0x1fb426084bd0cfa 0xdcc1a8808f1092 0x1a843af859b0b2e 0xc1c22a871d0e32) (w 0x8a43de82f50cde 0x211c03d806f10a2 0x23e4228a41121a 0x26ba193c3510b35)) (q (w 0x2ba4427808f0bca 0xbc1038543039e 0x27406a87d5050e 0x67412b82850552) (w 0xac48682270446 0x21440d68057042e 0x9fc520807b00de 0x243410385530482))))) (q (q (q (q (w 0x2ba410b802f0056 0x88c113819d00ae 0x1ec52081ad10a2 0xf0c613408f80de) (w 0x19f40ae884b02c6 0x214411487bd05ea 0x2434423807b00de 0x23c42682079482)) (q (w 0xf6c42282a98dc6 0x2434047806f10a2 0x81c42243739482 0x21340b0809d06ce) (w 0xf7c67d4207811e 0x1bc42882f50766 0x26cc1808cec8ae7 0x29044d188530ae6))) (q (q (w 0x182a2b9c849108e 0x2f7c1fc88530c5e 0x14c4399895508a6 0xecc1ef89f51096) (w 0x58c2b983071356 0x21141b2815d1092 0x85c0cf827d0552 0x81c017884f0a9e)) (q (w 0x211c1b98161013a 0x290417a866f121a 0x88c0ce808f109a 0x1ec0378851044e) (w 0x81c0168a4e840f 0x64c58180e68553 0xa040af825b0206 0xf6c00c8be9017a)))) (q (q (q (w 0xf7c1d1833707aa 0x674114808f1482 0x1bc42882270446 0x39e154820700f6) (w 0x289a154c66f0ead 0x39e103884501ce 0x134c1b9c67510ad 0x1bc42882f50a2a)) (q (w 0x57c33e81928747 0x2904120828101aa 0x89c111819d0452 0xf6e03d806f10a2) (w 0x106c68583010649 0xe8a28aca41083a 0x28644234573861e 0x214c28a85730bcb))) (q (q (w 0x85c42487ed07b6 0x213401581110206 0xe4410380ed011e 0x183c30543db81ce) (w 0xb64269865b0ece 0x15742a18b4510ae 0x214c3a8899912ca 0x1c6438a819f04fa)) (q (w 0x85c42487ed0746 0x444081830f08aa 0x27405e88470056 0x81c07680e707b6) (w 0x213452082f50cde 0x89c111819d011e 0x15c03d806f10a2 0x1ee264885680df)))))))) (q (q (q (q (q (q (q (w 0x173a037c06f12b1 0xd445c2408f8706 0xa4446f40e78296 0xa4605d8280840f) (w 0x1a52131c24504c5 0x8fc0ce42f589f2 0xe8e21986328707 0x19021edc02d0599)) (q (w 0x1b2c10f45158ae2 0x173e20a86048ae7 0x1a22077c0ef0d11 0x289c16745ef8142) (w 0x18be1b48ad28c17 0x2852319cc7f0b45 0x1542341ca050d06 0xb8c1c146cb9362))) (q (q (w 0xb1a371c2cf059a 0x85a38ec2df047e 0x94166473980b6 0x19be3378a8c8eaf) (w 0x118c23483391465 0x1dce269893a8ecf 0x6723c6c025059d 0x2f742fc48b585ca)) (q (w 0x1c76084871c8bf3 0x23d245ac2e11169 0x8fc17948b793f6 0x256633e880c9277) (w 0x167a4b8c9e70bed 0x269668989a38402 0x9fa4d6c9f70599 0xfe45f249f7835a)))) (q (q (q (w 0x28e60d582bc9467 0x196a51ec7a91759 0x1e6c520c4b115ea 0x2a1646488d10e52) (w 0x2d3a546c30f100d 0x11e431f4abb861e 0x9c256ecb150afa 0x28040ce4af58476)) (q (w 0xa740ce4b038792 0xb841654b458532 0x2b0e5618a80969f 0x2d86015802f1425) (w 0x1fc25c2c4b708c1 0x1de435547f181e2 0xd4443a46ab8bee 0xf9c1824bcf90ba))) (q (q (w 0x1fc607f87f097ab 0x17ea5eec1af1209 0x28c3ec4be5963e 0x27423147d98166) (w 0x1f4c2448a2c97d3 0x323a613c097106e 0x3fc3f34c7380de 0x2944104c8f81f2)) (q (w 0x29a23e8c7d90fa2 0x5b43e147d99332 0x1224295482182d6 0x313e20a8c4e998f) (w 0x33b619b833f1145 0x1eb2536c51f14d9 0x1bc36f4d0180de 0x169c68682ce8dbf))))) (q (q (q (q (w 0x342e569811503ce 0x2a0206fc1df01bd 0x26920efc2630c92 0x1742131c59f0bc2) (w 0x94c0ca438d871a 0xa6405f49a58366 0x100c6444d0d8542 0x345e12286089913)) (q (w 0x291a68cc0511831 0xf1448d4a478336 0x814100807c9a37 0x347e26181369a3b) (w 0x1972690c4d50de1 0xf1c5bb45b98b72 0x98c1018cb296ef 0x344e0f1859f1a26))) (q (q (w 0x1bd2691c02b14d5 0x169a692c4d909aa 0x12145454d2786d2 0x348626c8d209517) (w 0x692694c1ad1209 0x24542c640098012 0xa2434549158ad2 0x78466b4d2b8516)) (q (w 0x34b6019813099af 0xeba697c6530bad 0x13c5e04d318082 0x34d64fd81fa9a67) (w 0x257269bc4cb170d 0x1d7c2cb495d809a 0x34ee264852e9a73 0x79469ec05b0425)))) (q (q (q (w 0x11fc24283169a7f 0x342e1b48d0a9a83 0x2c0a6a1c1030465 0x33926a2ca4703c2) (w 0x34e46804ce58352 0x281c20b4d478b56 0xf0c5c3460d8c1a 0x19742c984b29a93)) (q (w 0x25944cc8a408b27 0x352e0cf820e9483 0x1a0269dc3cf1a75 0xcc429b4d4d815e) (w 0xde421680830006 0x534296852f0cb6 0x1e6c0928123029e 0x1b743528691125e))) (q (q (w 0x3c426e82b90dc2 0x20e289806f05b2 0x1bc07f84c91261 0x1c8c53441238a26) (w 0xde603788d0824b 0xeb2216c4cb17e1 0x230a352c8a90df2 0x233457146dd8782)) (q (w 0x1be60378d368dc3 0x1a02466c3590759 0x2a46a64d3781f6 0x353e242852a9a9b) (w 0x2e72404c7d11011 0x35462d389fb0056 0x12326a9c3510e75 0x168a246c6b70e3e)))))) (q (q (q (q (q (w 0xfaa35bc1f70402 0xeec1cd43eb87ce 0x1bfc37a83550616 0x355601d807c8e3f) (w 0x2afa6abc5450bf5 0xd2c1d54abf839a 0x96412f827e9ab3 0x357618585569ab7)) (q (w 0xbb26afc1a71625 0xa435b4d618126 0x215c54c88489ac7 0x2284264887c9acb) (w 0x2db60f08b6c9acf 0x40600086a30201 0x27f2351c2190b15 0x132432d4d6980b6))) (q (q (w 0x35b60cf88f49ad7 0x171c3df83c10f8d 0x1efe2c3856a8b8f 0x1f526b7c045119d) (w 0xf0c42d4d7188ee 0x35ce29685310992 0x84a5b8c4c916e1 0x35de0eb8d758442)) (q (w 0x1f3a506ca0d0fa9 0x35e622287d1014e 0x35ee11281a70429 0x35f639484490961) (w 0x2be254fca9f0e65 0x35f651688c91afa 0x1f026bfc3690b45 0x20623e0c7cb0992)))) (q (q (q (w 0xf0c46c47cb99c6 0x4960928c4091b3 0x135e26d84d70de9 0x1b7a26dc0ff1af9) (w 0x6ac5894ce38462 0x35f61a887c49627 0x360643580b31045 0x195c32d83770ec9)) (q (w 0x8ae1158d548ecb 0x2e1c4cc836f0965 0x4da6aac4c7152a 0xe0c5a7403b8076) (w 0x3fc40d4b4f833a 0x361601e81329b07 0x4ca01dc2eb0075 0xe3a6b0c1371ac2))) (q (q (w 0x2540994d87805a 0xa6c5cb4d8989de 0xa5c1208290972f 0x3841a38b269b17) (w 0xcc03c4d8d81ca 0x361e6c381369b1f 0x353a6c8c23b0dbd 0x2bf42584d4f8776)) (q (w 0x16ac4314afd8966 0x254072486390c2 0x11cc1dd88dc9b27 0x8ec20185fa9b2b) (w 0x131c26286f49b2f 0x226426488789b33 0xc1c5ca88be9b37 0x367649287ec972b))))) (q (q (q (q (w 0x12fa4b4c9690529 0xff429b44bf8986 0x36860b487ec9b3f 0x29a26d1c4cb0fd9) (w 0x4541674a698996 0x369e19e80e89b4b 0x225a6d4c1f70339 0x36ae44688950a2a)) (q (w 0x20e441e85151081 0x5a40b787b49b5b 0x26861e189a09b5f 0x31166d78c450f6d) (w 0x1fca6d7c16914dd 0x5b43ea4db182ce 0x1f5c24488669b67 0x36de24488409b6b))) (q (q (w 0xf0c3e484890f65 0x36e6296852f1b6a 0x22863f284891141 0x33da6dbcdb70fa5) (w 0x36ee298852d0992 0x36ec6dc84c91141 0x36d41e088b09b7b 0x36d6290852d0a5e)) (q (w 0x36fe0b781770f9d 0x36fc3db816d0f65 0x370643188689b7f 0x218e43488630cb9) (w 0x2372215c42b0f09 0x25bc6b94dc38782 0x36e46de87c110fe 0x36f61c080309b73)))) (q (q (q (w 0x371642180ff10fd 0x1d4e6db8daf0ea5 0x33ac5bd83651279 0xc845d38bdb11ca) (w 0x2c4e0cc8b1299d7 0x119a6e3c9cd0b45 0x23444ed4dc98642 0x92a6e5c57113b7)) (q (w 0xf2c2154dcd84ba 0x28b4469878b078e 0x10ae2b888d111ba 0x118c07284351385) (w 0x2a6a4e1c0bb0522 0x7242b44dcf8b56 0xd9451b4dd18356 0x33dc26e8cf89ba7))) (q (q (w 0x1fe267bca2d11ba 0x21ea3dac7b5079e 0x40c4964cf9940a 0x375e0258c689bab) (w 0x172c2e483871a39 0x2f260258bc88b93 0x347602580bd02bd 0x21026ecc05909e1)) (q (w 0x4446274ddb984e 0x1f41a1801a9bbb 0x1ccc6dc434380ee 0x816102838c9bbf) (w 0x35e21c6c22112b9 0x1bc15c495d84d6 0xaee03782ba8573 0xbea15bc06f056d))))))) (q (q (q (q (q (q (w 0x1bc3d842fb80de 0x328628d8ca08f63 0x10b2580c5171601 0x144c6d7442d8a1a) (w 0x350e0bd8d429af3 0x2a2a561c23f1585 0x143469d4a8b8a22 0xafe03782be9a77)) (q (w 0x20a289c5131261 0x1bc3cf408382d2 0x1c5e28687168f3f 0x2f72498c06f1609) (w 0x147c3704b05832e 0x1b86037894c8a3f 0x26424a6c54d0c09 0x1bc57a499180b6))) (q (q (w 0x2f762888d4e95eb 0x337256ac2f915a9 0x14345b84cdd8a2e 0x145e28b8afc8a1b) (w 0x2aea288c5110e3d 0xa464d451b8a36 0x1f1659787c48e3f 0x23ec3da83cf1441)) (q (w 0x203a3daca2d11ba 0x272451e48fb951a 0x288644488871116 0x3282546c3f919bd) (w 0x69c4bf4abb878a 0x224c57382f092ff 0x21ce44f88731132 0x31143e18db11019)))) (q (q (q (w 0x2b9e02d8d14913f 0xc5e2ac800d062d 0x1572493c057124d 0xecc1838a150e96) (w 0x39a3a5c3ad0762 0x1a5455640e781e6 0x357a57ec415145e 0x70c6754b718332)) (q (w 0xae20e1cba71902 0x147a622c2d901e2 0x2d6c182451f81fe 0x2c6e2358b1a96b7) (w 0x105450e89431599 0xc1c0cf89ba99d7 0x17ec505855c9a9f 0x118c23383f9060e))) (q (q (w 0x357e0b785069417 0x6726d7c307156d 0x371c5e04db183ae 0x15145054dc786ce) (w 0x378e0d389049bc3 0x2d841098cb11981 0x7ee02681fa9bcb 0x20126f3c3c11941)) (q (w 0x5dc3de4de99b66 0x37b617182c69bd7 0x25de6f4816312ed 0x153c6f7cac31719) (w 0x27326f8c2451512 0x84c2d183ad0402 0x37ce0f2836700b6 0x8e26fac0b71305))))) (q (q (q (q (w 0x37826fbc163016e 0x14453f4de18176 0x2ec22a884694ff 0x2d746b54df9813a) (w 0x13c68a4b5d8992 0x37f6290867e9bf7 0x2a0430686690979 0xb2c167854f005e)) (q (w 0x357437a46699512 0x94c309868b115a 0x2b442d685af0e66 0xf045d985311186) (w 0x35a442788450a8a 0x9f41c188b70362 0x15c462d82cf05ca 0x2b8410b41b183c2))) (q (q (w 0x19bc2a28733115a 0x21242d384cb109e 0x454012802d0fda 0x15c40f081b10212) (w 0x23a436e88448363 0x2d3a129c1a71ad2 0x22aa36ec2cd05ca 0x15143998469115a)) (q (w 0x213c337884707f2 0x169c2658be1182a 0x45401687ed1092 0x94c36e80ed0212) (w 0x1f540d8857103c2 0xb436e41b192ee 0x211402d8d6911e6 0x6c60d8884c84a7)))) (q (q (q (w 0x211c52881e104a5 0x94e426809d0176 0x213c2968545153d 0x1fb442485a70996) (w 0x1b740848115005a 0xa0c0f0819f034e 0x94e06a884d04a6 0x6c2337c2e716d9)) (q (w 0x94e426857104a6 0x63c455c38d0339 0xa0c4e1823f034e 0x37d405d80d50502) (w 0x11d424488470faa 0x22b6337852108d6 0x94c6fb81691009 0x19bc3f688ad0362))) (q (q (w 0x2e020d8c55110a6 0x940ce81a70af2 0x23e416782e105ca 0xa42129c24503c2) (w 0x122442387d501aa 0x94c0d8429188ea 0x214403788311bfa 0x94e12286688363)) (q (w 0x19a636e81dd169d 0x20140b481090fd9 0x2114261897282d3 0x22b6593803a8dbb) (w 0x1b765168dc30db9 0x8cc461cdeb0fa9 0x213a474c1631a1e 0x211469983ab1752)))))) (q (q (q (q (q (w 0x23742158dc30766 0x29463d5874f0ae2 0x148c2ea859116a9 0x11fc2b884b50962) (w 0x118c4234a9f890a 0x2b86235847515a3 0x1fb405b81730fa9 0x940b1810302be)) (q (w 0x2d3e6d0880482e7 0xc1c21589ab10bd 0x1c6c1d9845517be 0x2ea646488dd1b86) (w 0x130c4248af708a5 0x23245168ba90e36 0x2dc43688470c9e 0x15c0b0890d013a))) (q (q (w 0x2ea60d88dfd0a42 0x279c4248af70bf5 0x2e1c54a84c30996 0x211442783c10a8a) (w 0x214c0d38d69116e 0x8c442687ed033a 0x78416782450aa2 0x2bde10c8904916f)) (q (w 0xb9c17082e5116d 0x25b245bc1e1059a 0x1241e584c50d2e 0x370c46e8a2d0a0e) (w 0x36ba34bc8d10e66 0x211c1fc8467153e 0x1a5c235847515c2 0x3fc04e80031aaa)))) (q (q (q (w 0x1da44188a9305ee 0x2324394869111a2 0x2e2234bc7ab0e9e 0x313c54fc4671a9e) (w 0x122442387d50176 0x212436e846b08ea 0x20143d5874f0d2e 0x1f3a36ec64f109a)) (q (w 0x1d4e04e80bb0ea6 0x1f3c6db8a6712dd 0x1b724b7c09d0176 0x79469346dd916e) (w 0x37f45d486dc916f 0x29443da46dd8362 0x232c21647b5909a 0xfe441887ed1092))) (q (q (w 0x11d442380bd15c2 0x43c08181110f6a 0x21123dac025005a 0x2e1c1d983c1144e) (w 0x4243f688490996 0x141c3de4ba9822a 0x2946468873314a2 0x2b844238415153d)) (q (w 0x274528846b08ea 0x1eac57c88490e9e 0x2ea442688050d2e 0x6c46fe864f0f6a) (w 0x1b74012802d01da 0x1b760c281308d2f 0x2d3a3dacda31091 0x29464bb8df70cde))))) (q (q (q (q (w 0x58c1198d2d169d 0x2a7e125825904b6 0x2ea623a89b908a5 0xfe45d9c4f50975) (w 0xa0404e84531752 0x2d3c2908ca7153e 0x2d5260ac84708ea 0xf1c2a1852b16b2)) (q (w 0xfe421287850c0a 0x2746fc8453061a 0x17b430784750ae2 0x2e8c6128d929a4f) (w 0xec0ce4c258c0a 0x150c6128b4709ea 0xa0c0cf81a70ab2 0x37a43278c151a4e))) (q (q (w 0x58c4ba8b4f194e 0x23443c587690e66 0x2a543ad88c90e36 0x15c429087ab0e9e) (w 0x234c3078dcb050e 0x372a5a3c84708ea 0x67c143855b16ae 0x15c454f8b890502)) (q (w 0x67254fc7ab0e9e 0xc1c233849b115a 0x58c0cf81a70ab6 0x2ec5a78521194e) (w 0x2bdc2ed48ad9bd2 0xa0c1438dcb0a52 0x2ec54f8d8b115a 0x1eac3b4874f168e)))) (q (q (q (w 0x37a4528857111a2 0x14840b18975194e 0x1a5c0d88dfd109a 0x25dc6fb8168915b) (w 0x2746938ba882d3 0x1da43998de90c9e 0x232438d88d10f16 0x11d44698a950eb6)) (q (w 0x363409d4977908e 0xa04125825904b6 0x29465a78de902c6 0x29441418bed1849) (w 0x234c143860f12ee 0x58c42384751b96 0x1d3c2b88b4f1bd2 0x82442249778f56))) (q (q (w 0xfe4104c84f1092 0x150c23483b10b4e 0x67c2ad8559060e 0x37a405d82870506) (w 0x8646a5855a94a3 0x14a423385db060e 0x2ec5288dcb08d6 0x1da4394874f12ee)) (q (w 0x15c446888c90f56 0x2d3c085884d1bd2 0x94015816902e6 0x5a6076802d003e) (w 0x25de07289ed01c1 0x6c46fe81691159 0xf3402441698d2e 0x437a86991b2a)))))))))) (q (q (q (q (w 0x6c600180ab0d12 0x21421e6c01500f1 0x224590416982d2 0x28b458d84b08d2f) (w 0x37c2456c8c90e52 0x274456425384a6 0x5a442a49ed95f2 0x346405b819282d3)) (q (w 0x14840f0898312ea 0x2a7e0bc8d0e94a3 0x2bde0b0802f18b1 0x27144fe871d19a5) (w 0x5a452881e100ae 0x10bc55a49c5900a 0x294650c841b0602 0x2ad62cf85e11a69))) (q (q (w 0xb3c16685c31275 0x2f8249dc1e70b7e 0x211c3f6847501e6 0x366258dc25310a6) (w 0x14642968689061a 0x11d45ef80b10156 0x1c6c4268853108e 0xc3429b4b47925e)) (q (w 0x2f7c28c80b10156 0x215c3be8c1096af 0x19bc5a384030a8a 0x21344298847109e) (w 0x89c109477d84a6 0x27ec2e1871d033a 0x5a458d877d03ce 0x21241298551138a)))) (q (q (q (w 0x88c1ea803e84a7 0x271c1d680311832 0xd2c1a8884500b6 0x2ec3ea403f83c2) (w 0x1d443bc8a0b07ab 0x1c9c392846b0912 0x3cc01f84b30552 0x1fb442785450996)) (q (w 0x154449d884d10a6 0x1fec6f087f6807f 0x122407987cd0fea 0x368c51689ed08d6) (w 0xfc3d5874f0ef2 0x27140b485511276 0xbc5d5403f84a6 0x1dd458b82c68553))) (q (q (w 0x14b45ae873305a2 0x67c47145c38992 0x119c141877b060e 0x8c406a80bb0bee) (w 0x11ac24482910faa 0x151442b86110b86 0x2134429884f0cde 0x1df60268c188b87)) (q (w 0x1f523e6ca9906e5 0x2134429884f1bc2 0x84c0d38cd28ff7 0x2744678041042e) (w 0x11c7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26642366470),(4,1324114368224616471),(5,6937391252185562137352696987500616),(8,2292107901804066561900119276527630),(29,76472675437228434505547921),(31,22655974081894020260969495163884570428905532121120),(41,932332544577454225),(55,516155),(61,138544975421531),(65,4612122900030191558685),(71,1135037413930393772),(72,2176963526717732093958),(75,95),(103,1135043461982617789),(106,12416393279),(111,1139539913509134509),(115,17780331215455261638169468966566805518),(119,1841989291971141638),(128,3320675157441081655302),(137,126458199138375),(145,309514329630138465305336471574),(146,2170445636063934506370168323809294),(180,9150666050926625431646),(185,824246153385877537),(202,222104838832168),(216,132045178559052230513143269722294078070799),(225,74962330121229603585056975),(229,65289373677479522341126288),(239,9298253512116429856951),(253,15772024977),(258,138554573168781),(259,299606879753503323454850826265),(260,104580717454789894455574554),(270,139103993348269),(277,72845455256526777952116878),(281,87971601793169),(284,10738720918),(292,1089973926376063130),(295,921139219441970303187357958226),(297,337598327712544960543926159139215923462176),(305,1135036313881682090),(328,6752310038238331609151),(329,2103172047373022330904),(340,13960339627),(345,102815948292238),(347,1414163272303001642),(348,1414163272303001626),(349,1414163272302936090),(350,1040455773099507878),(351,423370803921633306),(375,623995531137845708197954027668),(376,34760565381074805980643366),(378,1013431426757615773),(379,10551947470165694996494),(381,213859239903262),(382,220457719136328),(395,59485062437019035034756677438475403335),(396,9187568539678377894089),(398,1040448076048335047),(401,121510666354899),(403,13355924648408021327914),(417,53198934889711963091353740),(418,1094503917571219657),(420,15772024991),(425,3911088088881178435656),(441,1974396),(444,27716730939),(449,842273747646120104),(454,1417361),(465,1135041812513841332),(466,1914089222441615402),(467,15771943054),(484,102816753819818),(486,62871558931738411075223692),(488,29017319088589939268976656),(490,118209782145048),(493,111613048217770),(501,132505379938449),(505,1080987069898670224),(506,12987016787981905813536),(524,133055739773139),(533,20605488388512722794067303033911885856),(534,12765583798204147130397),(540,133605831155925),(544,118211460325558),(545,73752592536779443454320793),(582,36271058496239748084465688),(588,10551929453568162258958),(594,136903761952921),(607,986403780672307293),(615,28110882955774699495374854),(619,1837521980522823709),(621,1967626492090249233019706968113183),(625,37480131907821365445066780),(627,123709286916303),(630,1139531116342493384),(632,1040449725315334286),(633,121510733349021),(642,1135030266232520860),(643,106389641527148872540094481),(646,4612208489316584243260),(647,12618009843415447429145),(648,8276050094276458852959615953002572),(649,240188175866973202366140203030),(650,13872496542763753201720),(651,856689267197407851383156326406),(652,12618090910408166268998),(653,56831271426894235342291427456484769871),(654,123623216985053249566662670),(655,27505977261052074471448593),(667,378344154972962822),(669,3023159),(670,15839617200),(697,234214121611264016),(699,36573880323514957748928556),(700,101716235460750),(702,37783396483989687744757812),(703,36271648864101102147436584),(704,1017879494000427062),(706,1121523315976626377),(708,8597218681173321253006),(709,11811479567),(710,9150666051479267508390),(713,63145347823023719496319548222385512474),(732,14020088496555383291949),(734,37480722275689318188646444),(735,1139543212648317098),(737,1483630804157829377009895556183564884614903067381284200480),(739,1080977169931051089),(740,76171182140358783877128334),(742,1080994218401956011),(743,1099011914909573335),(754,1035943376841785430),(759,1841989291702673426),(760,114852565067372739238002739),(764,1544798451580682290),(773,936862534497353898),(774,1094498968896454834),(783,36272091640008665385730100),(784,931043344219167655751412547668),(785,4169401060405654708286),(786,1139547611231699122),(791,129207314825403),(793,76171182131344440615600298),(808,111225787617547597250273360),(815,120410416038030),(820,1139513522344231066),(823,16980074653),(824,28991799358),(832,26105495558),(833,37783101309053563100954672),(834,213308745809960),(835,27179237382),(836,27447672838),(837,224853617901608),(838,1094477526070542490),(839,3481969),(840,3514655),(841,3547451),(842,123709622509772),(843,34457559077345613054541847),(845,55617229250801190030196872),(846,3514641),(847,3547409),(848,3547417),(849,3288653839),(850,72543814313632103021019278),(851,3383583),(853,1292596872448065586),(855,1400890),(856,3547423),(857,10738720925),(858,218256548134952),(859,129206173704365),(860,3187043),(861,11409866907),(862,3186983),(864,3350823),(865,3186987),(866,477410150756737064),(868,3350827),(869,1089995916675727502),(871,2892087),(873,3449143),(875,3547447),(876,11812470943),(878,56825306493165181198278796),(879,423371354281492506),(880,777500098112323837167787278395),(881,6899906535768945041562),(882,3187015),(883,224308023345251),(884,3252579),(885,123705729695889),(886,1085496717980950733),(887,3285347),(888,222656742391880),(889,136355885244595),(890,224306009833544),(891,10551929453568162258970),(892,29319919523412165397839901),(893,3763487111394866905094),(894,279807093454717274161278091281),(896,1080992019110232231),(899,3481935),(900,3514703),(902,3357699280217553043462),(903,186372858675272),(905,1612413468148555846),(907,284755528881373903497283764246),(909,3514711),(910,842273747780321437),(911,8929210537654111912079),(912,3383643),(913,2842911),(916,3514715),(918,55497418992198156086805039802011418694),(920,27808651491856696322809878),(924,13892927654),(925,12765561280205473407007),(926,68010231737543660301172878),(928,133056746512539),(929,29319698108430187871027217),(930,396364600662482975),(933,34397871789287390107168702712487739430),(935,3449191),(936,3481959),(937,3189344159224640048235069379976163282410741784),(938,297137346941367964621597106216),(939,103366643761295),(940,3383659),(941,3416427),(942,8634098664021563957402),(943,3481963),(946,7707625169460437423097580949741640),(947,995413729243398294),(950,119311374598343),(951,1824024375511933004),(952,12684992654),(953,2535581007247460636867288379924506),(954,3383667),(955,2072688),(956,3449203),(958,16174629009),(962,7626493056676983223126425174900808),(964,225331384312137681361747558431),(966,102816283967631),(967,3023201),(968,85770296074299),(969,1135026963334570077),(971,100949254004974105169363023),(972,2842959),(974,37783101309054663417905212),(975,423371354281426970),(977,309517654397566396361548759069),(978,3948017612972844769342),(979,614085967338302354055234838679),(980,25569247294),(981,28186492990),(982,28454928446),(983,34760417753075723381891134),(984,11585118278274758623261),(986,119857237205085),(991,1121523314097201318),(992,9298140877039728304144),(994,7707895048851962056212470370631696),(997,9298140884736309698590),(998,8891767542725543968800),(1000,963870386016215063),(1004,126034464712438064106168349),(1009,1117015863091470423),(1016,981870484633411611),(1021,7505377991567892587995547869569048),(1023,1013397337601654926),(1028,7896026205551489368087),(1040,1008885483583037465),(1073,940910601039015841510602686524),(1078,1117015867252736089),(1080,9298212923638247186507),(1081,41875590789774393217032600710933889062),(1103,1008893188419747873),(1104,9298275989428407902297),(1105,1094495120471548102),(1106,12322934001327489499206),(1107,14832836817),(1108,113813011112078),(1109,12080971921),(1110,4361089476116814283152941304250394),(1111,9150621011627119288416),(1112,9150666047626010296409),(1113,3449209),(1114,139100906021032),(1115,15772434651),(1116,8264979067335235330075),(1117,1094503917638443206),(1118,119311441690777),(1119,13577312604388730871887),(1120,299616551934922590019721297952),(1121,83572548182049),(1122,13872496542763753201752),(1123,2892063),(1124,28723363902),(1125,23287545918),(1126,1058460275534569614),(1127,3468267126628559273998),(1128,27716730942),(1129,36574286196931022201487422),(1130,3088695),(1131,102266997989527),(1132,309514329630133963354976542737),(1133,23690199102),(1134,3579091737048506679328),(1135,3099395317540793450536),(1136,4464634535077439062072),(1137,4888513854942365477090499689185311),(1138,9150666051479267770566),(1139,1094495670428688586),(1140,824246153318768673),(1141,977397681265098894),(1142,3023183),(1143,37783101309060161110409278),(1144,116562259992721),(1145,1035945575932575886),(1146,129205166981262),(1147,1094477526137757846),(1148,1094478076094898346),(1149,8486430102296889712670),(1150,932355637073027214),(1151,106389641527148872540037137),(1152,10603716663),(1153,12215107647),(1154,1441958),(1155,103367400792108542938767439),(1156,1013423728900579470),(1157,123705729663121),(1158,968374535870169230),(1159,63145794036037720617211347521329856569),(1160,14020088512500382261301),(1161,118211527385238),(1162,9150666051479267491982),(1163,16175161517),(1164,10551974489564368805902),(1165,37783101309054662612598832),(1166,88521223381088),(1167,121504357154906),(1168,123709622419609),(1169,127558852821175),(1170,103914385932346),(1171,118210050842783),(1172,1013428124329910414),(1173,968361891486449817),(1174,113810192195738),(1175,3514721),(1176,7708172398800109287982643586490397),(1177,240188780772735502628699062304),(1178,2842939),(1179,3416379),(1180,2580767),(1182,1040449725382910154),(1183,1094495120471548054),(1184,1139531116141191322),(1185,133605831188693),(1186,1058466322915647686),(1187,118211594494102),(1188,120410617782426),(1189,1094498968359362743),(1190,1099011915513651410),(1191,3449175),(1192,2810143),(1193,1906764406486890646808698917437462),(1194,3383639),(1195,2547999),(1196,132501755133982),(1197,26599578134329822517215302),(1198,711652309847171095),(1199,127005875388566),(1200,9150593984536427307062),(1201,2892119),(1202,3416445),(1203,109411771653769707727052827),(1204,4427475311459307946008),(1205,113811266027679),(1206,213310893555784),(1207,3189344159723688743968114826629234776542019608),(1208,1878064824006230066),(1209,120960977592474),(1210,10738720922),(1211,55616786528941771532173456),(1212,10671579194),(1213,128658296430691),(1214,12617998514),(1215,1058448729051627689),(1216,10671571094),(1217,12550660246),(1218,10671480910),(1219,129758144315579),(1220,113810125045910),(1221,18136064257745605194104854),(1222,1094504467595583658),(1223,1139534415481421978),(1224,16174932123),(1225,3383631),(1226,1967626492089843368627883596832785),(1227,532377691032703401500782886926),(1228,3416411),(1229,27506309415048039130251290),(1230,264950301641537240492568870991),(1231,2744607),(1232,240184246489124573347131375633),(1233,1058470169125691562),(1234,1819518574713471015),(1235,13960339654),(1236,14832607381),(1237,114363102445727),(1238,1058470169864003754),(1239,127558852591799),(1240,127005875323022),(1241,963884683359748279),(1242,123701299994653),(1243,15100354663),(1244,133055537406035),(1245,13208413754460270542886),(1246,8633787858466026315806),(1247,8929278060856559296542),(1248,8634085096041432768608),(1249,65289927187904618030137497),(1250,614087779620082984495597994014),(1251,13893066928),(1252,1135030266030686301),(1253,129206173802669),(1254,1135039063399211180),(1255,1080987070167130256),(1256,120410080493651),(1257,792727553399988360),(1258,716158662750707862),(1259,136351858475181),(1260,3121515),(1261,4464580491881910616120),(1262,113812742193233),(1263,102816753819802),(1264,133056142303399),(1265,234211372563578886),(1266,9298275992726473170974),(1267,3416435),(1268,1612380482732572742),(1269,27506272503543844001349638),(1270,4360958253565881876636990718599194),(1271,13651153631026661179442),(1272,4685796227187585439156907138277398),(1273,9298167940976341516444),(1274,132505379938511),(1275,127005942538418),(1276,15772434587),(1277,15772434575),(1278,11409891470),(1279,114363102183566),(1280,12416532649),(1281,11437733460926311882774),(1282,14020088508102268911676),(1283,133605831123122),(1284,37783396492988639521259576),(1286,136349642858551),(1287,8302003222551797006486),(1288,13893197914),(1289,1094495120404332698),(1290,13577366650333239574576),(1291,1094503917638443174),(1292,1035946125889749142),(1293,120410953146527),(1294,14765744338),(1295,1013428127551529110),(1296,41875712504037242514240564064210632764),(1297,1040449725315760270),(1298,13624541326),(1299,13960339611),(1300,968390482010407111),(1301,123709890977992),(1302,3579091739248066805792),(1303,1058469622188753101),(1304,127005874790471),(1305,120406858768467),(1306,2039904),(1307,114363102478495),(1308,8523413693231168676009),(1309,3468402267056396288026),(1310,37783396492988639789695036),(1311,279798327893830694183488397329),(1312,8458366497383650343857979038072858),(1313,4612122917624525439038),(1314,27506161805062804009533446),(1315,136351858401432),(1316,1080963428250878096),(1317,123703447691379),(1318,129755929460842),(1319,113813011087519),(1320,8929260079450915717270),(1321,121510196502728),(1322,127007620407462),(1323,351290667613413382),(1324,1135037413930541228),(1325,7505387856700126030729720984199195),(1326,73752592532275843088703636),(1327,13356005721448725102666),(1328,62871485144761566481203340),(1329,12483739711),(1330,29319698144468883111936022),(1331,10551947470165694996502),(1332,104576031436796394391986205),(1333,134702725243050),(1334,195616893917576365164294520846),(1335,86441664356061815668711446),(1336,1040449725517127830),(1337,12765709902292852490266),(1338,1013413832088191132),(1339,29319845736440270149648410),(1340,127008760971335),(1341,3911061066183835009030),(1342,936862535235395729),(1343,87421443293329),(1344,1099011914909311159),(1345,13577312604388663763017),(1346,4929066278123741773621262914387994),(1347,7453250304037310570638),(1348,1094503914618151066),(1349,12987052816778052313120),(1350,990912327095394387),(1351,614085967264501865862003212471),(1352,8301998703555919470743),(1353,28413114347620815381717014),(1354,27918057534),(1355,37782510954694209008042013),(1356,4612122917624927993888),(1357,4612208495364099768382),(1358,1855551773738893372),(1359,824246153520562329),(1360,87421510336545),(1361,3468267139824309649430),(1362,111611168940186),(1363,36573474423075646063656985),(1364,8302025743848535433361),(1365,224855966605335),(1366,8486475169637500305608),(1367,8486466158589753508040),(1368,240187873635572358946872336410),(1369,12214984767),(1370,132506923581610),(1371,13208413754460270772294),(1372,824256049930616982),(1373,100949475365900790123339790),(1374,129207784259659),(1375,1040455771153162409),(1376,1121529913046130869),(1377,8966135536155247419546),(1378,129758144053323),(1379,71032878418060948539039944),(1380,12765845008632473411666),(1381,896342341883292443312474710090),(1382,9298276039463033012434),(1383,37480722275689318188646449),(1384,118761349890134),(1385,120410617757883),(1386,11437373169657520209951),(1387,69521536631065378811396296),(1388,15839617250),(1389,309517654766501283884396142621),(1390,62476251402708055010567876863376916520),(1391,1040450275608510671),(1392,945838393240854617),(1393,86441110967250403264249873),(1394,6774859662702258768415708425093199),(1395,129208053055695),(1396,15771943071),(1397,3210111814629971255314),(1398,104576695564619044209549341),(1399,544757696257672149703024877708),(1400,477437642238214150),(1401,22750052358),(1402,11437499272096421175318),(1403,7490220367672381751438),(1404,3468267126628559306774),(1405,100949106390483070995275783),(1406,601709891971112877298493800648),(1407,227808473316528056540720521230),(1408,12322906976431257542726),(1409,102816753746090),(1410,126456052449453),(1411,9298240006267967611082),(1412,76171292834334579537576138),(1413,76171182131347190535807180),(1414,986399382491603098),(1415,1657454962584387664),(1416,27506272508047443628711954),(1417,8929264565456276480169),(1418,37783101318056363772248104),(1420,13577366650333239771216),(1422,12765709898993713274909),(1423,3039579),(1424,34457559077345613054541842),(1425,104576031423286146071412815),(1426,972895731106177177),(1427,139103053611165),(1428,12766097270135124099163),(1429,9335146994218279608473),(1430,113652604392412726822567977),(1431,114852565094406983399596124),(1432,68625776815219043325679982822327705674),(1433,8929206035155875692742),(1434,8966203116541158547657),(1435,12987070831177098764368),(1436,968386083359547545),(1437,76171477315286115515269330),(1438,1094504467595583690),(1439,1040450275608436886),(1440,1139544311555875029),(1441,972895730301067417),(1442,136901614297260),(1444,12322848430735546228806),(1445,1012735900909727103666564030482),(1446,6937420966373282454330931436748870),(1447,86871888371745),(1448,129207382007962),(1449,129207382007965),(1450,61147003124512628533347499552801423432),(1451,6936868841791104481315904727646239),(1452,1630361895557636173),(1453,8523368657785053659340),(1455,309520072249205632218914324512),(1456,133605361377451),(1457,127008761258150),(1458,986391685037965469),(1459,133606502392039),(1460,118211594469399),(1461,1139544311555645621),(1462,12617998493),(1463,8929282601297611768013),(1464,1089973376754573481),(1465,1845914700889494800027447644577810),(1466,12618090908207934595091),(1467,13577366650333038387277),(1468,13577366650333038239821),(1469,8929264583050610270409),(1470,133603280773303),(1471,118761684885527),(1472,1094477526137757862),(1473,534854176828936409132123234440),(1474,8154447287659701821638),(1475,3579091739247529934880),(1476,1089973376687325334),(1477,120960977551443),(1478,9298276039463032750258),(1479,136903762043084),(1480,261237368642953256),(1481,4280162592940142247998),(1482,911193692718559914615343013959),(1483,65288746528717261354746001),(1484,1053967119656853683),(1485,87971601760283),(1486,986402131404865678),(1487,111225787599529900205940815),(1488,1121529911972421813),(1489,9003105606939157643476),(1490,9187573052624927908041),(1491,1044962122311327951),(1494,14020088512500852293692),(1495,8265136760399987286172),(1496,13208413748962376736809),(1497,1139531116342124698),(1498,113808983597131),(1499,121510599155912),(1500,127006881923177),(1501,7785089002391273553982),(1502,15975290227836303171606),(1503,7707625170669437038695704552898632),(1504,129206576603278),(1505,1121529913046376658),(1506,1040449725382910150),(1507,127008023118031),(1508,111611168940177),(1509,113812742340767),(1510,86441553801713007995387935),(1511,8265123242997524987979),(1512,103916332564659),(1513,113812742193227),(1514,1085484072456224913),(1515,27808651550416138681237526),(1516,133055538471123),(1517,9150666051479267909830),(1518,12987052816778924777545),(1519,12618090910408166268950),(1521,13577348635934461657136),(1522,1562812299193499698),(1523,13208386729564038815782),(1524,118761685925911),(1525,309520072249178594676352221213),(1527,37783396502006285545832488),(1528,104575551798932480008347677),(1529,74962367014719950362837190),(1530,1085496716369936526),(1531,15839617226),(1532,1013428126947156118),(1533,129205167079578),(1534,37783396411922195216072729),(1535,1094503917571096746),(1536,14020088505352482938909),(1537,13960339658),(1538,851283145454321821),(1539,103916399558813),(1540,1842004685268148230),(1541,14020088496554242416693),(1542,123709890822301),(1543,102816485294234),(1545,1139531114798727325),(1547,127006881423459),(1549,129205234262170),(1550,1085497816351326350),(1551,1094503917571219669),(1552,132502762373262),(1553,13893189830),(1555,554653358258817627955743113248),(1556,1035927981263224974),(1557,126456052400270),(1558,129208052793486),(1559,124807925784691),(1560,132502292406414),(1561,127558852821161),(1562,1013412731167154318),(1563,1544801199621603384),(1564,37782510941183411468107802),(1565,128108541165735),(1566,1121529913046163637),(1567,127005405561001),(1568,86441553689108172293513230),(1569,11409670183),(1570,11585118260681968443421),(1571,123708951314577),(1572,127008761233447),(1573,1896072624640639014),(1574,13208634446784930529350),(1575,1094495120403939478),(1576,109412682432649),(1577,1135011021960085660),(1578,1135011021960126620),(1579,6899906535768877908119),(1581,12617998490),(1582,14698537119),(1583,1008923428546551952),(1584,1094498968359354550),(1585,126456052277390),(1586,11141341326),(1587,14020088509751536091181),(1588,120407261962382),(1589,1094498968963571890),(1590,1094498968963571893),(1591,8966135553749580988598),(1592,133053457809562),(1593,11437499272096421175334),(1594,118209782210714),(1595,127005942538390),(1596,65288783476248604570755208),(1597,1121493625538412688),(1598,9298226489421435928732),(1599,1135039063399309484),(1600,1040455773166624934),(1601,1914088672081821738),(1602,1040449725651321031),(1603,1666447868322136114),(1604,111829918476942290041921591),(1605,129204025663563),(1606,1878064824006098994),(1607,711654509138894875),(1608,977399330801049742),(1609,66800604784014498437742734),(1610,616567892894588971334980010152),(1611,1067464173972308110),(1612,76171182131347188388020378),(1613,8929210537655118815386),(1614,103366643679391),(1615,129207784546474),(1616,12322888959833724805134),(1617,13577312602188029493265),(1618,12617969311018801094687),(1619,123155906691105),(1620,842261101920100502),(1621,106390084249006641569333277),(1622,1121530461661241528),(1623,261232970529128454),(1624,11812552859),(1625,103366643810474),(1626,1035927981665894568),(1627,842274847426224301),(1628,213862662881379),(1629,132502762373275),(1630,7600878270131204579382),(1631,8486321992267675230262),(1632,1094495120403939471),(1633,2072672),(1634,1974368),(1635,106389936675054052161749017),(1636,1135028616763613340),(1637,102816552321087),(1638,7969961829223346978968),(1639,12550799505),(1640,123709286916241),(1641,132503232192680),(1642,16174710961),(1643,12550815917),(1644,120960977551517),(1645,13577348635934797389872),(1646,12765628834750780792858),(1647,990912328639144093),(1648,599232500292505206097327014088),(1649,806196014372839450),(1650,136904701657257),(1651,15772434639),(1652,1058466322915647630),(1653,9298276039463033069783),(1654,1094495120404390089),(1655,118209782218911),(1656,119861331779735),(1657,1058466322848104590),(1658,128106460790951),(1659,5111677298569826587672578735194144),(1660,940906973449409311594649436220),(1661,67703092917233359408857110),(1662,1035945575932321934),(1663,1062942976655351883),(1664,28454928443),(1665,1094475326778859688),(1666,14027071584),(1667,85768416796697),(1668,1441947),(1669,129208053096635),(1670,1121498024188821655),(1672,833266547787227278),(1673,1135039063265132731),(1674,1058472370632253582),(1675,1099011913835569335),(1676,132502560956561),(1677,309519165923775795572653817873),(1678,968374535937319057),(1679,6936696433977169379421),(1680,1824026575072108616),(1681,134702725243035),(1682,1837537373954220104),(1684,15503646896),(1685,1842038771873669164),(1687,111225787617547597250011184),(1688,114363102445583),(1689,129206576603281),(1690,15772434608),(1691,1751932692720738310),(1692,1914089222441812010),(1693,106390084321065885076029457),(1694,13892976810),(1695,15772278960),(1696,299610809242095478857383075846),(1697,10671595665),(1698,136351992717464),(1699,37783101309056862575353898),(1700,29319919527915215470723089),(1701,96768432914471),(1702,213858702843927),(1704,1058470171944542410),(1705,104576031414278396255363103),(1706,29319919523410516331724826),(1707,13651108587333000773682),(1708,936862535235256395),(1709,103916131229862),(1711,106389641527148872540086289),(1712,5111711969958903526859538026406028),(1713,129204495949967),(1714,9298140851200600817696),(1715,9298276025712023183453),(1716,13892927657),(1717,14020088509750865256508),(1718,129205166784551),(1719,28412671625748202878320657),(1720,83569393999959),(1721,7139947984606808248101965163397137),(1722,95119165497486),(1723,102815948218510),(1724,10551974491763392094230),(1725,100616656527502),(1726,8633724794875492786192),(1727,129758144454826),(1728,8043744286519219970071),(1729,6863008500583537827867),(1730,66498483964537087903039633),(1731,584374197137547170308611612812),(1732,66196547657538609962229900),(1733,1094492919233421465),(1735,7674566196924947480712),(1736,4243174508307478405146),(1739,111829881506892948957519927),(1741,9298212975316300472413),(1742,103912170799132),(1743,34759827421229969580376070),(1746,120409074057386),(1747,65289410746625098329038998),(1748,98967926169768),(1749,931005871798913197877985361976),(1750,931005871798895159290219675704),(1752,102816418193576),(1753,83569393541151),(1754,7140022271288023457882377219178528),(1756,58491143595840572172175143682689450016),(1757,7140032164530180630235459468591136),(1758,8154384211972057055372),(1759,711652313672720417),(1760,9298240005716868702286),(1761,34155733495850322625019936),(1762,9298140900131283918875),(1763,76171182131336742020923534),(1764,1040450275608486038),(1765,36574175471425635465281592),(1766,134706416271539),(1767,37783212016547850399481918),(1768,1040455771018895529),(1769,120410483581087),(1770,113810192195741),(1771,120407261962385),(1772,1040449725315408022),(1773,614085966194320428728758779936),(1774,1094495120403980438),(1775,68460353564227441218953696634792034336),(1777,12282364073),(1778,133605361377456),(1779,100949475365906288218857486),(1780,86871619936289),(1782,6899884019420209848474),(1783,623996742166783301713237786778),(1784,76171477315283363783172250),(1785,138554573152463),(1789,1058472370632253585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456834,get4 s2456834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc944e38d6919a5 0x118c233841b0602 0x170c3e6846b11c6 0x1c7412989c502d2) (w 0x84a01fc03f03c2 0x2ad2129c9fb04c6 0x5a42a8803f03ce 0x170e0f082ce807f)) (q (w 0x212401f87cd848a 0x238e2018d56807f 0x213442982f1109d 0x153c33a8dee9277) (w 0x271612282cf03c6 0x1f5a505c06f1061 0x1f5e3f78807153e 0x241e4838b57100d))) (q (q (w 0x2ad64188a931009 0x1c324b7c0bd12dd 0x115422983150656 0x269a18acbdf111e) (w 0x20541788907060e 0x6c417b488f9022 0x1a445ab883f0363 0x131c26288c90e36)) (q (w 0x16c4ff483f945a 0x20544478907033e 0x1314464871b107e 0x20fe1d98a2d098e) (w 0x20fc40781b11071 0x131c18a809d1302 0x2374348871b098a 0x6c623a88c9145a)))) (q (q (q (w 0xc564088a9f0fbd 0x2ad20d8c1b1108d 0xc1c49d47df813a 0x2e2402d819f075e) (w 0x23741d987df14a2 0x1fea3efc1b118ea 0x1de43ef846b0912 0x282c0d887ab0e9e)) (q (w 0x236c6dd41b1807e 0x211c23a8ae70fbf 0x223e54c8856907f 0x16c1d68c1d0b41) (w 0x1f5246dc1e506ce 0x294405d888f0912 0x16fc3be883f11b6 0x154450581b103ca))) (q (q (w 0x1fda0d8c03f02d2 0x3fc3eb87a5062a 0x2324394842d115a 0x215c0378a98862b) (w 0x300a3ebc4750b7f 0xfe452183150696 0x1a441d9896f15c2 0x122403788c9170e)) (q (w 0x211c2df88570992 0x5a433a88310fae 0x178c2d14315807e 0x7941b38d3f1806) (w 0x178e03787de8b7f 0x94a3ebc2271bc5 0x13244f6425383ca 0x362c3e788a101fe))))) (q (q (q (q (w 0x11d4244884718ea 0x1df4418806f0bc6 0x19d40ce85bf03ca 0x6c418a87d7122e) (w 0x5a201fc03f02d2 0x69c10841b18cea 0xfc4244315844e 0x178e0178c9a807f)) (q (w 0xc543bd81cf1905 0xfe40ce834b0bea 0x337c17182df097a 0x2fac5af87ed0986) (w 0x213c2a28c5b05a2 0x130c54647cf90a6 0x2a5c5168b930fda 0x5a442785450f9e))) (q (q (w 0xfc6858853109a 0xa0a3e7c8530c22 0x1dec06a875113d2 0x213c2a285f51726) (w 0xfe468585f5909a 0x2ec2338463060e 0x11d424488470faa 0x215c30887cf08d6)) (q (w 0x2bda3e7c03f10a6 0xb3241fcc9b0052 0x18445af45e38bc6 0x241e1838b3891b7) (w 0x213a3e7c1b10f9d 0xfe45c9854506d2 0x28b426184bb097a 0xda426049178c22)))) (q (q (q (w 0x1bc48b884c93d3 0x17d248bc8571062 0x119c1fc830704a6 0x211c3ea80bb15c2) (w 0x245c23584750912 0x154442988570c22 0x5a433a803f0f9e 0x1f3e08988448beb)) (q (w 0x232438d844f06ca 0x11d46f888471416 0x12f41fc8415108e 0x245e01f85f50976) (w 0x1d4c2a784ef1599 0x105423189e9017a 0x11d42448691108e 0x37c451688c908d6))) (q (q (w 0x245c261803f0bea 0xfc6f88a0a807f 0xfe0b486750bea 0xb741ff834f0aed) (w 0x29dc259824d0c7e 0x6743f68611175a 0x214c4248857109e 0x25943998721109a)) (q (w 0x14b439b88b30e6a 0x4243eb8cbb0f26 0x5a401f80ed0056 0x1cde23a88468beb) (w 0x11ac39b83d508c5 0x21221eac5f50912 0xe0c402829113da 0x4243eb8cbb0f26)))))) (q (q (q (q (q (w 0xf5420e802b021e 0x5a401f80ed0bea 0x282c54c88728523 0xb4148884911e6) (w 0xac0128217033e 0x223c40543d5807e 0x1cfc3588a0b029a 0x27405e80bb1b72)) (q (w 0x3b41ea899114a2 0xfc015877d0522 0x1a9c6ef43d582d2 0x2644528896f0176) (w 0xf5423a8489108e 0x5a401f802b0efa 0x13743f642918522 0xecc51343d590ae))) (q (q (w 0x282c3be88dd19ee 0x4542fac02b0216 0x1d3c3bc87fa8e6f 0x211c244846b0f56) (w 0x45439b8a0b08ea 0x27e401f81690522 0x23ca148c03f0aa2 0xa4239bc02d004a)) (q (w 0x2e32148c1690cea 0x2a040158a6b0cea 0xa4401f8169048a 0x1cdc3ef47538a9e) (w 0x19d4505802b0efa 0x5a4424884708ea 0x21fa3c9c753007e 0x1f044478a271ae6)))) (q (q (q (w 0x237451687330766 0x362c45047df91a2 0x132445647fb833a 0x19c4358896f1092) (w 0x282c3ef84890ff6 0xac3eb877d1976 0x19d43c9803f01da 0x1d4e3a981690522)) (q (w 0x45442384750be9 0x5a43a98675007e 0x153c3a9867519d6 0x2fd2148c29102d2) (w 0x17d601680250056 0xfe0b4803f0522 0xa464088cdd100d 0x23a23a9c3e31a65))) (q (q (w 0x1514193479382e6 0x212442788450fbf 0x250c28047fb90a6 0x1fec33a8d6110e7) (w 0xf9c1f18a950eb6 0x78403e854f1416 0x1340fd81cf03b2 0x37a40b1877d0066)) (q (w 0x329c114884d169e 0x5a401f88e90a42 0x1fb40ba87bc83f7 0x329c1148d088ff7) (w 0xfc29081fb02e6 0x545ea417382d2 0x1344e98d8900fa 0x7ee114877d0066))))) (q (q (q (q (w 0x329c6f4816302d2 0x5cc3c98b4f0a42 0x1e4c5a7810b007e 0x367a01fc03f02e6) (w 0xfc42a4173880e 0x85c0e28db08f27 0x9f410b488f842a 0x139c2088a0e9143)) (q (w 0x45464d48ad87a6 0x245e088897291d3 0x25be1af81150979 0x25d24b9caa50979) (w 0xd9c61149e98222 0x27fe55f8b1293db 0x27b2507c3f913dd 0x25744044a438642))) (q (q (w 0x257604e8a709013 0x2d42535c4131439 0x32144514a8d8222 0x24a4012815a952f) (w 0x78461549298172 0x2ad619b8460954b 0x3182570ca2b14d5 0x239a57bcaad0a9a)) (q (w 0x27ec0ae48e786d2 0x2c5e10285a29627 0x38c07482610135 0x2c6e506881c8137) (w 0x22644348cdd10fd 0x2d461c0836a968f 0x21e25abc8cb19b9 0x26645a384b119f2)))) (q (q (q (w 0x2b6a5aec09712ca 0x213c42288570b56 0x25c42887ed1092 0x2d7e07f884895b7) (w 0x202c40387a51021 0x25c07f84b09753 0x2f5653387231757 0x21543ea8bfd1095)) (q (w 0x212c24489da97c3 0x25c58d88550faa 0x1f74410880c97d7 0x59440248219b7e) (w 0x28120b2c7ed0faa 0x1e6c2cc8cdd0562 0x2324468875f0e52 0x25c2d5806f1a02))) (q (q (w 0x21ec6a9881297db 0xd444b38cdc97eb 0x2a124b3c7590e42 0x2a1604b806f19c6) (w 0x15341c489430a11 0xc042804bfd96ce 0x2eec5924c1185fe 0x56a5ddc84b17c2)) (q (w 0x5e428280b90206 0x1bc5dd4be18a0a 0x1f525ddc84906a2 0x2f86425817717c2) (w 0x2f8460acd430f79 0x211433c884f1776 0xc925ddc67d0a0a 0x10c4280838916ce))))))) (q (q (q (q (q (q (w 0x304405e846308ce 0x2b9405c87d497c3 0x3052572c097198e 0x12c40768ae50786) (w 0x23244cc8709125e 0x215457b83f9152a 0x2114425867917c2 0x1bc2618bbb1092)) (q (w 0x19f460885050556 0x1ef257bc857012e 0x25c422884b1a92 0x15341c488729777) (w 0x3fc5ab487396ce 0x130c4228805109e 0x2eaa5abc09700de 0x2ab41fc88051196))) (q (q (w 0x1bc2618b5710e6 0x25c33e8af71822 0x33744274af79092 0x25c0378a951332) (w 0x2f861a88bec96af 0x2bdc4228851109e 0x2d5c4224bed8986 0x30665f6884896af)) (q (w 0x307616c80f91509 0x21425d4cbab1751 0x30743f64c2595ee 0x32e45d84c598986) (w 0xca45f7896d1907 0x2d9c40e884d181a 0x196c2d485b50c36 0x163c2f684c30cba)))) (q (q (q (w 0x1eac3a78a9512ca 0x2c22642c09700de 0x2c2604b8b3b1652 0x2c6c05c8da71671) (w 0x320c3454b29850e 0x190421486f512da 0x15c45bc8b291b96 0x30341948b09109a)) (q (w 0x321416982d7103a 0x21142c785ed0986 0x1da454a89991832 0x1eac3a788d10f16) (w 0x13dc612806f15ee 0x25c62c817d09f2 0x10a662c817d19de 0x2ada594c0ff1009))) (q (q (w 0x118456683070a86 0x2c245d5884d07f2 0x13dc27c8429100a 0x30642618c2518b2) (w 0x1eac3a78a951332 0x215404b806f15ee 0x20141e08ae48853 0x3fc42888451096)) (q (w 0x24bc3848a8501da 0x2a1604b806f1192 0x11fc58a86531659 0xf043118bdd117e) (w 0x2144426884b0ae2 0x1e2c54282d3108a 0x2324468892f0ed2 0xfd2542c09700de))))) (q (q (q (q (w 0x2a1442a4ae58e6a 0x2bdc261842910e6 0x21ca214c8491832 0x2fb45d28bfd181a) (w 0x9c0ae4a858852 0x2ce669d87bc9613 0x58c0bd88511096 0x232449785a31612)) (q (w 0x12c407684af0696 0x2a544cc8aad07f2 0x14041c4809700de 0x2fb42618aad0862) (w 0x2a1433d8c110a0a 0x201257bcaf70852 0x2ab426183f91756 0x266433d8c1115ee))) (q (q (w 0x10a40378a85152a 0xcd42bf4429812e 0x28542958b9f0372 0x259c1e087330ed2) (w 0x2144427884b0b56 0x25c16982d7108a 0x2e7c1838c1692cf 0x1d643478b010b2a)) (q (w 0xf043cd87a11326 0x1d661a88a050b56 0x2cc2214c4291091 0x10a442b47a1812e) (w 0x2a164658bf08853 0x2d5a57bc5330851 0x5e405c815b01da 0x2cc65948b569613)))) (q (q (q (w 0x21cc28284c31612 0x2bdc6088437094e 0x2142584c8490852 0x259c425884f0eb2) (w 0x18dc33c88451092 0x130c2aa88731612 0x5e45cd475995ee 0x33c44248b3116ae)) (q (w 0x129e253854f159a 0x129c1c0838917ed 0x140460885050986 0x1d6457b8429086e) (w 0x1d665918810894f 0x10a4235806f1ac9 0x259c0bb8c1492cf 0x1274282884b0faa))) (q (q (w 0x259e2148af7094e 0x259c4258de91459 0x1bc26184a7093a 0x25c2148af708d6) (w 0x216c1e0887a8853 0x1f840b68812894f 0x5b604b8a2d0c46 0x297a3f0cbf51129)) (q (w 0x10a442b496786a2 0x1e945f887f68853 0x318257bc09700de 0x2bda584c463017a) (w 0x25c0378a951332 0x2c8e33b842895ef 0x25c58d8aa31039 0x2cee3d2884e9663)))))) (q (q (q (q (q (w 0x2cea5abc4c31092 0x19d42144b9b8986 0x1fe445287f2974b 0x337423080f9060e) (w 0x2bdc4cc870907f2 0xd440378a951192 0x2114424884f012e 0x216c21687ee95ef)) (q (w 0x130c57b4bed90ba 0x1cca57bcba51646 0x2e6a5fac3f50f42 0x13fc27e8b5b07f2) (w 0x2bdc424806f108a 0x2d5c4224b9b8852 0x153c58483f900de 0x212a584c2ab1736))) (q (q (w 0x1cec4064b57969e 0x31825cdc883179e 0x2fde1fc84630176 0x31825d4c06f1751) (w 0x118c5ad80bb0a9e 0x2e6c6da8ba907f2 0x2a544648999125e 0x305604b82ab00de)) (q (w 0x1d6604b8bab0eb1 0x13f427f84c31829 0x232c3ac4c158852 0x1bc2618b5b07f2) (w 0x13f604b84fd09fe 0x2e6c5d48bf71bd1 0xaac0378a951332 0x211427e854f012e)))) (q (q (q (w 0x2c8c21484c3182a 0x21245d28af71612 0x1d663318b6689fb 0x140a27dc4fb1095) (w 0x2d9c2a683891682 0x2bde17f8bae9197 0x204a0d8c0970361 0x1fca584c8070782)) (q (w 0x19dc04b806f150a 0x1fce2618aad07f2 0x1d643f9867715ed 0x10a427d84fd0852) (w 0x13ec33b887489f7 0x2b3c2ed44fb8852 0x188c2b8847f117e 0x1fe43fa8bdd0782))) (q (q (w 0x1ca45f88bed0ffa 0x234446487330ed2 0x212404b852100de 0xfe4218850306da) (w 0x19d43ac8af7155a 0x13f42c7864f0986 0xdb627d85210852 0x15c455b890717d5)) (q (w 0x150c426885510a2 0x1eac3a7866315b2 0x13fc290806f0362 0x13ec1b686750eb2) (w 0x6c604b842909fa 0x1cec0f9834d0b79 0x1ca423f88bf0bb6 0xf0431185710ed2))))) (q (q (q (q (w 0x215442888d11192 0x213404b806f100a 0x193c26181b1108a 0x2c9c3ac83290b1e) (w 0x13f427d836d0cea 0x212a0d8c8490852 0x19cc0d8436d9186 0x188c42841b18852)) (q (w 0x130c4258429908a 0x14cc5d2846b00de 0x1f6454a41b18362 0x211442787ed100a) (w 0x19f428244fb812e 0x21443ce884e89fb 0x327227fc09710ae 0x33bc66584ff05a2))) (q (q (w 0x130c66584fa8b7b 0x335c6ad8a748eb3 0x1d64122897d035a 0x6c427e88310b7a) (w 0x1e7628285390986 0x37c45408d231719 0x153c2de8759048a 0x6c427e88310f3a)) (q (w 0x13f628285390986 0x16f604b87a910c5 0x1e943ad860f1595 0x1d661a88a951b9e) (w 0x2b5a3cec1b11061 0x261c3ce47a98862 0x1ea428483890702 0x332428284fd17fa)))) (q (q (q (w 0xe044c344fd9092 0x25c3ac45098712 0x1fbc58e88068eb3 0x141433d84fc8f53) (w 0x141602b803089fb 0x31d44208a63184d 0x5e433c850503c2 0x58c5a881b10986)) (q (w 0x13f433e812b024e 0x1eec46c8836824f 0x36c2095c8331006 0xf0c4ca47d98486) (w 0x2db4505812a8fdf 0x282c6ed412b82c6 0x130c095818516da 0x19f409681630362))) (q (q (w 0x20d2093c12709fa 0x4b40d8812716da 0x210a093c4fd0cf2 0x6c4096812716da) (w 0x25c3f7412789fa 0x1fbe08289748257 0xb2a3f9c9031775 0x1fca3ecc2cd0fb2)) (q (w 0x49c3ce87ef0986 0x35123f9c4fd0cfa 0x6b41428b810176 0x1e743f987f9848a) (w 0x6a448247f38cf2 0x2db417182df033a 0x1e743f987fd8452 0x1ff465347f389fa)))))))) (q (q (q (q (q (q (q (w 0x49c3ce87ef0fe6 0x2c82093c4fd0cfa 0x4b45b647f388fe 0x4244e247fd8fde) (w 0x201e4818b3a9007 0x20c43fe8803108a 0xfe427e81b10986 0x49c2a78943159a)) (q (w 0x2b22093c8490cf2 0xb4454a82cb1332 0x259a2dec0970b7a 0x16f2393c7270ebe) (w 0xfe426186031676 0x6a46038b6c8b7b 0x2d6c2de8c0d16c6 0x1fe429c85331996))) (q (q (w 0x20c433f84f909ee 0x14ce0d884fd024e 0x22144b389d91409 0x333a2dec88b1106) (w 0x204c09587c7044a 0x223c32647c797ea 0x5446b580410c1e 0x1cfc39a86b112ca)) (q (w 0x2264408889507ea 0x1f1e04b87c706a2 0x37a4151801301d5 0x6742de87c7194e) (w 0xb4409782e3025a 0x2745b685650abe 0x130c5d0846308c2 0x157e3fe85430cf6)))) (q (q (q (w 0x2db43e3c1290b85 0x240c2af47f98c06 0x20c43fc87fd108a 0x141608285048abf) (w 0x89402085c7132d 0x30fc05f8de90062 0x1414094819d0b7a 0x2db416882e30582)) (q (w 0x191c1c58609108a 0x150c2af849d171e 0x19ec41887f91742 0x19245c042c18986) (w 0x1fe41608d17035a 0x6a43df42c19062 0xb8c672819c8abf 0x20c41608c3d16da))) (q (q (w 0x14cc0938b510362 0x4aa160c84909fa 0x332c27f412b82de 0xb44094812d1be2) (w 0x49c41884c316da 0x13fe16081b109fa 0x1d6442845338cf6 0x14160f085048b7b)) (q (w 0x220a2dec9030b79 0x188c445416d82da 0x12740b685bd113a 0x201a0b6c90308d6) (w 0x14140b68aad07f2 0x21141c58c1116a2 0x14cc2a789430a02 0xb0427f81b11062))))) (q (q (q (q (w 0x49e26184fd024e 0x5b612287c716f9 0x6c427e8831024e 0x25c01f41279092) (w 0x333400b80ea807f 0x674581816d0c06 0x4bc1718c99059e 0x1fbc5b6812905be)) (q (w 0x19f434a83050a72 0x78c27e84f709f2 0x10dc5564017824e 0x142428081298862) (w 0x49c00b8c1110e6 0x49e33b80178f3a 0x4963f68125109d 0x1f52097c675002d))) (q (q (w 0x188c2358489164a 0x212c42887a507f2 0x130c424884f10aa 0x4be0978127108a) (w 0x130c09784fb1091 0x58421b87a6825f 0x2ac439980ed0f42 0x21441a883c107ea)) (q (w 0x130c33a8ab3108a 0x332c0b189031096 0x4bc3f6884f1092 0x1e7400b812715ee) (w 0x5c33b88ca825f 0x6c6374876282db 0x1e7409485090a05 0x49c57b812f02da)))) (q (q (q (w 0x1e743378016824f 0x25c51d4127824e 0x5c3398126825f 0x914333897c824f) (w 0x5e09380170f3a 0x49e00b812919c1 0x5b660682f516f5 0x532160c0971181)) (q (w 0x25c0a8414d812e 0xe2e04b844e82a3 0x14b221bc0970a61 0x25c0a7444f812e) (w 0x52e04b814a829f 0x23fa0a9c09702a5 0x25c25944fb812e 0x12c604b84b08967))) (q (q (w 0x14ba257c097095d 0x25c29544fd812e 0x115604b845489ff 0x114a22bc09708ad) (w 0x25c25a4453812e 0x114604b8450896b 0xe7a1cec0970739 0x25c1cd439f812e)) (q (w 0xe8604b83a08737 0x28b2281c097119d 0x25c2834505812e 0x142604b8a088a0f) (w 0x2a8a295c09714dd 0x25c553452d812e 0x14c604b88d08a5f 0x19c2299c09711c1)))))) (q (q (q (q (q (w 0x25c3d545bd812e 0x19c604b8a948b8f 0x1eb2374c0971191 0x25c5a54759812e) (w 0xafe04b82be8ec7 0x2be23cec0971699 0x25c49847a1812e 0x1eae04b8afa8f4f)) (q (w 0x1e8a3d6c0971691 0x25c39647a3812e 0xde604b83788e5b 0x2a37ec0970df9) (w 0x25c46e400b812e 0x1f1e04b8bf08f7f 0xbc23f7c09711dd 0x25c5c942f1812e))) (q (q (w 0x1ff604b8b868ff3 0x2a6a401c09711a5 0x25c51e4807812e 0x1b7e04b86de9023) (w 0x3402419c0971a35 0x25c6a34873812e 0x164e04b8592913b 0x2902460c0971235)) (q (w 0x25c37c48c3812e 0x136e04b84da8df3 0x1e7a464c0971aa9 0x25c6b7479f812e) (w 0x233e04b8db49197 0x10aa468c0971b21 0x25c6e5442b812e 0x236604b8dce91a7)))) (q (q (q (w 0x2882073c09701cd 0x25c65548dd812e 0x23be04b89da91c3 0x24ea46dc09711b5) (w 0x25c10448ff812e 0x5a604b81688413 0x254a483c0971b85 0x25c549491b812e)) (q (w 0x24ee04b8d5e9263 0x1e4a499c0971265 0x1ca43744097812e 0x254e51581268f27) (w 0x20024cac71b08a9 0x1fb2404c7d11012 0xb644c5499782fa 0x27160b587bc9317))) (q (q (w 0x115a4a8c95108ad 0x24d43e349d9861e 0x24d661d82108f8f 0x21a442d84030f51) (w 0x1140a847a990b2 0x26b60f189ac93b7 0x4ca504c3571279 0x13ac0b64a0b8066)) (q (w 0x120424386f482db 0x121e183839e8903 0x71455f897f0aa5 0x31dc1428a470706) (w 0x131c27e4a21835a 0x9741d14a2d876a 0x1934339828108c6 0x45462b820e84bb))))) (q (q (q (q (w 0x130c50243a383c2 0x28f6078814e9477 0x2dc2520c10d0dc5 0x1ccc21b4a6f838a) (w 0x22c29b46a78d4e 0x5ec0ad4a858846 0x2140a64105820a 0x13fa042c09f019a)) (q (w 0x33623a86e9125e 0x2a4e09988a701d5 0x54c54ac6910dd1 0x1c6038813a9537) (w 0x168a551c10f17f5 0x13c6c74aa7870e 0x2afe4b286709563 0x174410282030275))) (q (q (w 0xcc0818132840b 0x2b2e0f189fc9593 0x212a567c4b7160d 0x60c56bc7ed0996) (w 0xe82082c15b020a 0x5140a482090f32 0x51c10441458722 0x1c5438389990742)) (q (w 0xe440a284570e32 0x60c0bd8ad6828b 0x2f5c0a2880502ba 0x1c6438383a10082) (w 0x266410480ed06a2 0x12a418784570e2a 0x133a0a3c58f0722 0x212c61a87ed01ee)))) (q (q (q (w 0x1ef41e183bf0086 0x1eb41048041028e 0x1c1c4cc8b010742 0x115c5eb87190e2a) (w 0x20141c8806f1062 0x12a42c78351028a 0xbec4b64043861e 0x1f544cd80a708f6)) (q (w 0x2740b087ff01da 0x5f465440f7900a 0x1bc41889b50fda 0x2742548145100a) (w 0x11d43398854828f 0x13241e1885712b6 0x163c1a881471096 0x4120a3c043061e))) (q (q (w 0x20c40a387bd021e 0xd440a2880500de 0x27418784a90b1e 0x35c442541058086) (w 0x20140af818302fe 0x274254858f028a 0xe2c57f80410086 0x4142578725129e)) (q (w 0x1f520a3c30f06a2 0x212c3ff80f708e2 0x51c3de83b90786 0x1c94020894f0716) (w 0x4142578aff133a 0x5144028043013a 0x12a4187858f06a2 0x11dc51a88548087))))))) (q (q (q (q (q (q (w 0x9f457440f788fa 0x2f7c42441059546 0xc1c4d78112828f 0x60e0b587d48293) (w 0x89442883c50f79 0x213c0f1897f062a 0x20c41d0839f06a2 0xa0a17dc90300de)) (q (w 0x1c144a78457013a 0x2e04429840305f6 0x1bc4188903034e 0x5240e48d2885f7) (w 0xd440a241498226 0xbec02088f5109e 0x100c25488050292 0x69c5c08853108e))) (q (q (w 0x51603788311206 0x35a40a4c06f0d5d 0x85a0a2c145108a 0x69c5c081150e3e) (w 0x1bc41881451092 0xe7a0a2c9030292 0xf1418385d911da 0x261c3de89af0b52)) (q (w 0x13410c81c90aa2 0x25fc4fd80410052 0x35a442281a711ea 0x20c40f0831510a2) (w 0x14da0a4c90300de 0xdf4007808b084a 0x1ac2fd85f70bb2 0x279c3b4814b00d2)))) (q (q (q (w 0x1c0c4c986b10d3e 0x215a007c16b0e16 0x130c33382d10d06 0xd4442484bd18b6) (w 0x1514008800f073a 0x1ef442683c502d6 0x374402080250052 0x84410b8219044a)) (q (w 0x35a442281a7100a 0x20c40f0831510a2 0x213c2a9890300de 0x27405d87d50292) (w 0x51413f82830462 0x20c40d38b8110a6 0x842007c90300de 0x1b8c62d827d18aa))) (q (q (w 0x78448182cf0cd2 0x1ef2008c06f1062 0x1ac43be814b008a 0x2bb43b9872b10a2) (w 0x1bc41881e1100a 0x1ac45a885680d7 0x1ae037883105a2 0x1ef402283c501cd)) (q (w 0x83c65d822110a2 0x1ac164827d0706 0x9408487ed02ca 0x240c402801101da) (w 0x274037883103c2 0x39e62a890480d7 0xb3c3348c5b04fa 0x1ac42481151482))))) (q (q (q (q (w 0x78400789030176 0xe8a0a2c06f1062 0xb3c334871f18aa 0x78408a85e31482) (w 0x944d8884c8293 0x212420180110086 0x240c0a288470292 0x1bc41881e1001e)) (q (w 0x37b40ce401190a6 0x1bc418871d0212 0x20c445a82c8828b 0x358c10b414980de) (w 0x78413e83830422 0x9436589f88297 0x44427814b059e 0x20c40f0800f1206))) (q (q (w 0x1c9c576401180de 0xfe420185e485f7 0x17ec58f84b486fb 0x213c2a2835106fa) (w 0x45401688490b4e 0x1544426839101da 0x44140823118ee 0x1bc41881e110a6)) (q (w 0x2f9457643a39206 0x15141c8880506fa 0xdf64818c77109a 0x21441dcc67910a9) (w 0x12f42618a05175a 0x14f442782d110ae 0x316c62a83830406 0x78437188530502)))) (q (q (q (w 0x20c400789030cd2 0x308442843bf80de 0xefc1a5802914be 0x1dec3ba875f0f36) (w 0x14f4427854510ae 0x316c62a83830406 0x19a40f086e30502 0x21340378831001e)) (q (w 0xefe429890318ee 0xfe450c871f0ee1 0xdf442483bf0bf6 0x80c29e884f0a8a) (w 0x316c42b87ed18aa 0xe441d186690dc6 0xe0c1188c77109a 0x78442980110502))) (q (q (w 0x1bc418800f1206 0x153c05d860c8023 0x454424858f00d6 0x7844818245059e) (w 0x212a035c06f1062 0x15642ec89b70782 0x150c2d4821910a2 0x169c4c38d090bea)) (q (w 0x1d343b5806b109e 0x213442484d31186 0x45401687ed10ae 0x5240cf81ad01da) (w 0xb3c1688281028a 0x445be82451702 0x240c037883103c2 0x100c0214011801e)))))) (q (q (q (q (q (w 0x212a035c8470087 0xfc662437d886e 0xb4451d43a38c6e 0x10962df8df2877f) (w 0xecc42884d30d05 0x289c16889911092 0x78416782c9022a 0x20c442289c70432)) (q (w 0x1fb4212884f00de 0x9f40a4814510ae 0x20c40f0805b042e 0x2114007890300de) (w 0x5a442544258022 0x215c339867708e3 0xb442785450e96 0x80415988510b3e))) (q (q (w 0x214c2a883831842 0x85c0cf88f70502 0x7844e3805b0432 0x2114007806f1062) (w 0x109463b884d0022 0x184442b400f9206 0x13a427582f28023 0xbce25e89df18b6)) (q (w 0xbcc4248a5100d5 0x2884426803f1096 0x94481806f1062 0x215402d88450052) (w 0x214c00780d5148e 0x213c2a889fa80d7 0x3c06a806b1442 0x1ae03788311206)))) (q (q (q (w 0x316c371827701cd 0x1ac14e8669059e 0x240c00781e10d1a 0x1ae0378831004a) (w 0x151417d874b1089 0x23e41638853005a 0x2014610877110a2 0x8640cf89b1109a)) (q (w 0x215c0a287ed0426 0x240c10b82770292 0x784007806b0af2 0x67206ac06f1062) (w 0x212406a80e78792 0x784007806b0af2 0x9dc6d2806f1062 0x7840078903042e))) (q (q (w 0x356035806f1062 0x9dc0a2ccd70339 0x35442788f50792 0x20c40f0806b0af2) (w 0x1ae007890300de 0x9e4037878d1061 0x85c007890300d6 0x3c481806b04f6)) (q (w 0x3e037883103c2 0x132442584d3132d 0x356159819c80d7 0xb3c121814993fa) (w 0x31c4037883103c2 0x332c0aa82779566 0x9e6007806f1062 0x1f320a4c1e10291))))) (q (q (q (q (w 0x9e40378831021e 0x3dc3ea42f3801e 0xbee0078279016e 0x111402188e91091) (w 0x20c413c8105109e 0x10e429800f00de 0xd4438a8999095d 0x2745ef806b0806)) (q (w 0x20c413c8105109e 0x19a2212c00f00de 0x109442688571472 0x214c08788450086) (w 0x212417d81050aa6 0x3c13c82f311d2 0x10960378831088a 0xc1c1d98a651a09))) (q (q (w 0xbec21283b1075a 0x3c0ab8163013a 0x215c4fe866885f7 0x1c544cc84af00d6) (w 0x20c4087809d17be 0xbc1a5815700de 0x100c007827905f6 0x1f5407b82f310a6)) (q (w 0x3de0078279016e 0xbcc07b883f1091 0x20c413c810f088a 0x213207bc00f00de) (w 0x154c021827d057a 0x2614013868d059e 0x11140ae80590052 0x1bc418810f020a)))) (q (q (q (w 0x10e07b800f04f2 0x25e207bc1ad0ad9 0x3a082c00f00de 0x3c082816100ae) (w 0x1d41fb40438086 0x10c493884682af 0x9dc007806f1062 0x3e0378831020a)) (q (w 0x54a021c403025d 0x3cc6ce410592a2 0xecc1cd416181fe 0x9e6022839c84ef) (w 0x12d2179c4030969 0x16c67e42fb8e46 0x109617282cc87ef 0x289c154805b0061))) (q (q (w 0x29c40e447b86ca 0x7bc15d44cf8faa 0x100c25841f583ea 0x15b620184568963) (w 0x15e62fb87790b8d 0x114a2f1c68f0eb1 0x30722f2c47d014a 0x5ac281466789a6)) (q (w 0x1a7e26988c28d07 0xe82357c1db1ae9 0x1b2e3848153089a 0x115a385cc8d0ce1) (w 0x1c5625a81530732 0x1d6238cc3630981 0x13e46c243a5874a 0x1c7e264844e89f3))))))))) (q (q (q (q (q (q (q (q (w 0x202095c3510255 0x1d621f3c03d07ce 0x14c454e47238ebe 0x121c2b547278b56) (w 0x30fc10b81c90082 0xd5c18e44878352 0xc7647883ad075e 0x10da1abc3cf09f9)) (q (w 0x17cc25a474b8782 0x1d3638486e88be7 0xe923b5c20b075d 0x2bc07743a586a2) (w 0x1ff2077c14f02a2 0x26e410447738992 0x1dee1a884b48eeb 0x208c40f88290806))) (q (q (w 0x2bd431d8c888f1b 0x1cac36b80b3194a 0x100c3928779129e 0x1cae55b884c8e4b) (w 0x1bd23ccc1d113c5 0x1e5a3e6c46d08e6 0xedc37a47978e9a 0x11dc21b43b7877a)) (q (w 0x1ffe26e87fc877b 0xc3c41fc9950dd1 0x23a603787be9187 0x2eda47bc611100d) (w 0xce61d683af0672 0x240e16d82dd0d09 0x241410b804d045d 0x254613e86ba924f)))) (q (q (q (w 0x2ac24adc00f0ce1 0x24842a08c0d002a 0xf840ce809309f2 0x25fe1b28cc892f3) (w 0x312177c2cf05dd 0x394177827d0882 0x100c3c984ae85df 0x182442388531092)) (q (w 0xbbc14b82570882 0x10fc0ce802f042e 0x28ac5298305087a 0x130c1c0833912fe) (w 0x154623834b0cee 0x25e4496800f07c2 0xce638d86e885df 0xbbc2a0835b1241))) (q (q (w 0x1fda177c3e1188e 0x166a1c0c89909a6 0x24842a0443f8e46 0xbbc1f08a268b37) (w 0x212a177c2250442 0x19ac52c47239b66 0x18442fb466b8406 0x25fe11d82be92f3)) (q (w 0x54a4c9c227187d 0x24e662280f11272 0x115422b84210819 0x266e1b18d50932f) (w 0x10da0eac6c703a9 0x1c2363c45312c6 0x27cc260407180ea 0x312c2e3499d897a))))) (q (q (q (q (w 0x3c2818804936b 0x1346538041013a 0x334c10849b980ae 0x26e211fc23f062a) (w 0x15142bc43158cf6 0x26e61e088c08af3 0x21622fcc5f908a5 0x2194430885f11c6)) (q (w 0x1c8c406486590b6 0x270444049df9bd2 0x1ece23b87b29383 0x253c2828a3308a5) (w 0xc3c2b649f38b8e 0x51e0a388468adb 0x106a510c37f154d 0xd842d14a338866))) (q (q (w 0x28e63e5880c946b 0x2d5c65381091415 0xc5410b4a3b82c6 0x329a18ac27d03c2) (w 0x2722523c16300ee 0x154a529c1150212 0x29666408a2306ce 0x203c4df897112b5)) (q (w 0xd41a14815902a 0xd0e54a82f6806b 0x211442584c90255 0x136e26484da8257) (w 0x297a4b8c3c5073d 0xcbc2ea49bf8696 0x240454d432f8656 0x29c22a4901827a)))) (q (q (q (w 0x26c254ac47714cb 0x17405e8ae703ca 0xac4d88736953b 0x342403a8a269547) (w 0x2a9e6f1819c80eb 0x2ace1d8837f075d 0xa0a2b1c5630e01 0xfe41c54315862a)) (q (w 0x182e154860a95af 0x91430585e9138d 0x18b444745e9908a 0x77e122860703be) (w 0x11444aa873306f9 0x19fc3308d1707f2 0x30d453a437d8fc6 0x288c42380c106fa))) (q (q (w 0x356c04e81df0a9e 0xdf65c08b4516fa 0x30214dc29b0339 0x153c511837d1542) (w 0xec4183829b03be 0x7e40f38027005e 0x91430583b30586 0x77e5be8d5b1702)) (q (w 0x19dc42584cb0a25 0x534354869f10ae 0xa6e40288490fda 0x9140ef86bb059d) (w 0x2d5c1f087bc83bf 0x20143f6829b02ce 0x3b4084810f022a 0x182c1d98b7d05a2)))))) (q (q (q (q (q (w 0x252a14dc09d048a 0xec4479854f08be 0x1594561819c8587 0xbc1d882c30356) (w 0x1a3454481f9004e 0x6ae5be81df0536 0xa040df825f0289 0x9145be81ab050a)) (q (w 0x5162f4800f108a 0x211c42988e31091 0x214a0d5c84f109a 0x77e427884d0af2) (w 0x9fa0fcc475089d 0xc3c56b4285862a 0x18ac20986088537 0xc565d98b568587))) (q (q (w 0x1ef21bec2e716c9 0x59e3f6880502ce 0x2b222bcc0c70e45 0x62427c45e982f6) (w 0x182e0378a3c89f3 0xd20c5c18b05dd 0x3c47f4035832e 0x18b6037893085df)) (q (w 0x24e2094c3010251 0xb144a8406f80de 0x19860128aa2858b 0x3ba0a4c10f0291) (w 0x3c0ef40ef85f2 0x7ee0c281fa83bf 0xfa092c00f0249 0x15c0a4403f8c6e)))) (q (q (q (w 0x7ee08581fa8293 0x275217cc00f1661 0x11d416046a9820e 0x170e08a85c28583) (w 0x319a35dc0b313b1 0xd2c13b472385ae 0x12bc0768d1e84ef 0xcec2b1488f896a)) (q (w 0x158e2d587a28677 0xdaa3d1c74d1575 0x9401a436b86fe 0x221c4e089b491c7) (w 0x235c30448879102 0x23fe1de87d491af 0x212c42287b50249 0x4d40b241259092))) (q (q (w 0x28c411493182c6 0x37145a347db8fb6 0x7c09d49399032 0x72461f4117822e) (w 0x3fc3bd49519866 0x76e0ed8cb48ef7 0x24c24dac1bd1571 0x21fa498c163022e)) (q (w 0xf0c3fe487190e2 0x276626488d893ab 0x20144188a671091 0x28f600786e90d22) (w 0x2a860b1813716ad 0x1d82551c9071135 0x1a9c0a74761977a 0x1ef428f88308d4f))))) (q (q (q (q (w 0x3c4028849108a 0x1a6e0c7869a8a3f 0x4e255cc4c910d1 0x4d2564c01d004a) (w 0x2ae442d4117822e 0x2ae6187838a826b 0x106625e84190981 0x2b5e0d681e50e71)) (q (w 0x120c245828f040d 0xa3e1ef82a8840f 0x169a241c3071329 0xac5748c2b0aca) (w 0x57454e8bcb005a 0x3752245c05d02be 0x5d43f68ca702c6 0x203a4cac84b0f7a))) (q (q (w 0x212a413c8270166 0x2b3c30247fb8ff6 0x21441e08844959f 0xe6c1b8872c95db) (w 0x329465e88268e5b 0xe2c47d84530716 0x23ee0f28926904f 0x113c21b83bb1a49)) (q (w 0x884112819c924f 0x2be633b8b5695ef 0x2f1255fcabf1409 0xc8456f843109ce) (w 0x261e1a5898695f7 0x21444268be310a9 0x2c7e3c98cdc95ff 0x2c863ac87070741)))) (q (q (q (w 0x2ada591c3510739 0x38a592c30f0a8a 0x1faa598c0e904c2 0x1fc441a80f3191e) (w 0x1dd63c987748fd7 0xe3a365c6910d95 0x360c41147938052 0x21ac59288768fe3)) (q (w 0x155a435c87d10f2 0x2a8c4444317862e 0x284c00b4aa390ce 0xdbc1bb8594964b) (w 0x6ec0d9855886ef 0xd5c08f80688377 0x1a61e7869d125e 0x47e208849308c5))) (q (q (w 0x1a763ea8d071095 0x20e641d85451071 0x1efa59dccbf1051 0x1746154b4188ea) (w 0x1046b68830968b 0x246453382731693 0x16f400786b10dae 0x14842bc8b1b001e)) (q (w 0x2d2e3ea881d0146 0x9cc57a80050201 0x1b5c48c814d010a 0x190c3ca86b10d42) (w 0x19d442b861111c2 0x14842bc8489001e 0x2bd45a440858146 0x1ac436b891904e6))))))) (q (q (q (q (q (q (w 0x1ef2080c0a3001e 0x13ec674864380aa 0xecc042885115da 0x2124080873f086e) (w 0x207442a84891696 0x1f5429085791636 0x4065138988810b 0x13ee119802b1a31)) (q (w 0x2c822bcc7090741 0x115a089c00f0226 0x128c04d46a18672 0x13942758a2b02ca) (w 0xa5c0ce409b82c6 0x211402081128f2b 0x94260834b0e32 0x14a428e87cc8e33))) (q (q (w 0x1c6c6508ab9076a 0x16f437486b10e12 0x20140078041108a 0x2d4c275805b1096) (w 0x111402b871907f2 0xdbc650451d8aaa 0x29b435683550e0e 0x28aa1aac0f10c16)) (q (w 0x59c5ab809b002a 0x1f5434486ff06aa 0x27405280ab0162 0x12a400780f1020a) (w 0x20c204dc7ed100a 0x21143e7809b1a16 0x130425e83f900b6 0x15c2c780410052)))) (q (q (q (w 0x9428e8555088a 0x21342a689fa8137 0x3304423409b8136 0x155a04dc0250136) (w 0x140c3a88ca7136e 0x150c50c809d0eb2 0x2fec2d388050c06 0x10402b805b009a)) (q (w 0x21340148027001e 0x34c0998c5286ab 0x118433280bf01ae 0xc1c30189cb1432) (w 0x2a241aa8bfb1836 0x27ec02b8025003a 0x5c01480270b46 0x2a6a06bc09b00b6))) (q (q (w 0x20c407f800f013a 0x2fe40c1851e86ab 0x119c23587431096 0x3fc3de8845001e) (w 0x60e40288491062 0x14762a081630a3d 0x14744258ca71341 0xc1c22c8325066e)) (q (w 0x3fc1aa8a190306 0x20143de80d71062 0x15c0268845002e 0x2124007804100b6) (w 0xd4408940d78136 0x14da089c849109e 0xcac20483ff0626 0x1e942a283a106ee))))) (q (q (q (q (w 0x1d7c38383511646 0xf642a041838eb2 0x33cc42443558946 0x534533804101da) (w 0x1166059800f0932 0xd1660f83450609 0x20c2251c4c90199 0x12243df445988b2)) (q (w 0x215400780b90faa 0x182e13281368a3b 0x1efa37fc03315dd 0x12d238cc3c302ee) (w 0x38a3a1c40301fe 0x192c14240e3885e 0x1ef42838850885f 0x10d407145079096))) (q (q (w 0x192e211840a81c7 0x17aa470c05b1549 0x22aa48cc3850712 0x270c14b8167172e) (w 0x2d5c24b81630176 0xaa401848ab82ca 0x13c513835b006e 0x1f401183ac8063)) (q (w 0x58c1f0804f0316 0xde0b3816516ae 0x5224d0c1991491 0x5260f0810f181e) (w 0x16324e1c6030491 0x5620e6c569039a 0x15a608181598096 0x2e9c64085e70ed5)))) (q (q (q (w 0x2acc182476b8642 0x292655a8aac9397 0x15a2536c0a314cd 0xc844e5456982f6) (w 0x2a2656f84111397 0x1aca46bc8d70c99 0x11dc4994a9b82fa 0x2a96120860c9267)) (q (w 0x328a55ac54d13f1 0x2c7c42e48ed91da 0x22425a4aef9106 0x1ba439480fd0f42) (w 0xc3c23a84549643 0x2d2e14682729693 0x29925a6c3c10ffd 0xa841344a6588fa))) (q (q (w 0x2ac38a42698126 0xbc1d842a1880a 0x2d460d6803e8e2b 0x2d6e10a8cf5075d) (w 0x278652789e10b4d 0x6f60e481bd0ad5 0xaf25b1c1fd1605 0x1c444cb4b6580ba)) (q (w 0x88c07389f6932f 0x6b4108823f1326 0x27dc5b182c881cf 0x28fa11fc1ad0422) (w 0x306c1a587bd01da 0x1f540fe86b70442 0x2154142829f1606 0x19c44f385f70c22)))))) (q (q (q (q (q (w 0x1ce402b8845100a 0x344c2a1823f0462 0x84447a800f0c9e 0x78c0738851035a) (w 0x71465b8382947f 0x2d8e0f181ad0422 0xf144ed899f090d 0x215c17387bd02ce)) (q (w 0x28fc60d804d0296 0x2d8c63b809d058a 0x15c4298845100a 0x23d400782450e72) (w 0x78c0738851035a 0x8ba073c1e3047e 0x8442d186b70bc2 0x1344fb8a01035a))) (q (q (w 0x52e0f289b10052 0x6b409e80c11711 0x25c211fc0c701ce 0x2ba440242c58e9a) (w 0x276a11fc1ad047e 0x1dfc09886b102c6 0x184403785f70fda 0x1ef442a88570a86)) (q (w 0xaf40208025003a 0x8a433c8675108a 0x23ec56b88051362 0x96c04e80b703ca) (w 0x92c5c4819b04b2 0x20c40d6800f14de 0x1f54429814b0462 0x1be69480e7047e)))) (q (q (q (w 0x36a40ce82011319 0x285c1208d290392 0x168211fc14b035a 0x268c47d80290bba) (w 0x8fc53781ad1246 0x1aaa12cc9b101ce 0x215442b81510c22 0x19e433a87bd02d6)) (q (w 0x2ec47d804d0faa 0x15c5c48805013a 0x52c11881ad001e 0x104073823f10a6) (w 0x96c0cd824a84b7 0x52c4d882590a86 0x794073823f14de 0x1be11f806f1a52))) (q (q (w 0x13041e081231091 0x19ec42b884b13be 0x2ec22f8673100a 0x6b442282bd121a) (w 0x300a073c09d01ee 0x14c43b485db0766 0x9ac31b858101ce 0x248c2b78555001e)) (q (w 0x85410c806f0aa6 0x5ac4ed40e7835a 0x2ec35888050faa 0x211415e85bd121a) (w 0x8a42f387bd075a 0x2e2404e80e70b1a 0x9c10a802b005e 0x6b4007883113fe))))) (q (q (q (q (w 0x78403785531246 0x2ec33e882081cf 0x211415e88051196 0x26c4007805b00ae) (w 0x163411487bd013a 0x844037855312a2 0x25c20a5c1ad01ce 0x21143de823f91da)) (q (w 0x18dc2c0805b009a 0x15bc2aa826b0296 0x154c07b83071246 0x8644d8804100de) (w 0x52e0d680e70422 0x201442380a50d05 0x8fc422805d1902 0x7343de829f0faa))) (q (q (w 0x67466a822110a2 0x52c63b895f04ae 0x8444a880410432 0x15bc18380e71362) (w 0x3c2a9892301ee 0x1152052c06f035a 0x19f409240e79462 0x5ac5928a131592)) (q (w 0xa5c4af87d50182 0x6741208d5b04c2 0x241401480250446 0x15c402806f0fae) (w 0x1ef402d81ad014a 0x34a41208cd481ef 0x29407b814b93ee 0x15bc2f18ca281ef)))) (q (q (q (w 0x8fe3de8851001e 0x8fc4d783070589 0x3dc428800f0432 0x34a43de805b108a) (w 0xc1c00782c481ef 0x11ac2d586fc847f 0x2154339864d10ae 0x212c1e789951682)) (q (w 0x215a125c7bd001e 0xaa433b83b31182 0x211419088470496 0x26bc4fb85ff047e) (w 0x8bc6e881c9038a 0x1bc427800f10a2 0x26c40fb87bd014a 0x6b407b82150432))) (q (q (w 0xecc1838cfa847f 0x28dc527828f02c6 0x211c060847d12ea 0xac04e87d51446) (w 0x5444024257805e 0x1cfc42386b1121a 0x12240bb84371682 0x2114662800f0786)) (q (w 0x21543de802b04ae 0x52c14b87d50cf2 0x674120895f013a 0x26c40fb823f044e) (w 0x2940d680f7042a 0x52e022884481ef 0x2d7a0bbc1c50f29 0x27dc11882bf173a)))))))) (q (q (q (q (q (q (w 0x304022884502ee 0x8540fb81cf100a 0x784418802f0056 0x1044d881ad0f7a) (w 0x120c374423f81ee 0x27dc68181c9135e 0x8544d880a5001e 0xe6422a4259835a)) (q (w 0x1ba42a1871b087e 0x8bc12b8845057a 0x1f5423e8259038a 0x3c04e823f016e) (w 0x8540fb81cf109e 0x3dc02089b1035a 0x340a11fc84700de 0x26c4052895f136a))) (q (q (w 0x1db212cc1ad042a 0x180c33d88d70496 0x157c42889f70bfe 0x37443eb81c9038a) (w 0x96411f885518f6 0x1bc427884703c2 0x8644d881f7014a 0x6b407b8041042a)) (q (w 0x2014190814a847f 0x26d40e480bd135e 0x52e0d68041042a 0x2f442280451009) (w 0x362c42a895f04ae 0x6741178c7b0482 0x8540fb823f0296 0x1ef407b80411362)))) (q (q (q (w 0xc9a07bc0a5035a 0x212442289310ec2 0xbc5b08a23164a 0x20c44d881cf0056) (w 0x2f45be8805009a 0x2746ad806f109e 0x150c130817712be 0x27dc14c81ad039a)) (q (w 0x8940ce80a50482 0x52e07b82290442 0x1ba4477871b01cd 0x21540a5884708fa) (w 0xa1c0bb82990faa 0x9044af89f7013a 0x3c1108225033a 0x6b448280f7014a))) (q (q (w 0x3de07c87ec81cf 0xb320a5c34b14b5 0xd2c0e784bd077e 0x5de2d58a5f0b2e) (w 0x72608e811b1759 0x1b820e6c00f1005 0x1c9a0fbc853082a 0x1d34580423f8c22)) (q (w 0x5c2728a968497 0x15144b3425795f6 0x14a44f5839a84b7 0xc3c461845708e6) (w 0x986374871b0e12 0xa3e26284c712d9 0x40c2f4843b0dfd 0x131c1da84fe852f))))) (q (q (q (q (w 0xc1418d8a7c8553 0x31ac42942c591e2 0x1ee4022881e877f 0x1f2402288668877) (w 0x121e05187d48907 0x308a2c0c0451575 0x2b2c06a458d805a 0x214206ac1e3181e)) (q (w 0x168642b884f047e 0x2134020873d04ad 0xc1c55b8153143a 0x228c20a8543013a) (w 0x73c4248c6b127e 0x199c3a786910462 0x171c37486df0f3e 0x19ec33e885510a2))) (q (q (w 0x3c4155800f092e 0x19dc42b82d9100a 0x95e3f68b5702ca 0x213c2d184b70c11) (w 0x196c50285a90c1e 0x12de16c84c31802 0x177666883e915c1 0x28bc3078727109d)) (q (w 0x39c3e745e18c12 0xe2c652881d006e 0x11ac49085e107f2 0x171c4a78257108e) (w 0x3c436f8231001e 0x19dc42b82d9100a 0x2d5c42887ed02ca 0x177425b8540806f)))) (q (q (q (w 0x14c43cd8163006e 0x73c36f8231001e 0x19dc42b82d90f3e 0x1fb440280f102ce) (w 0x212201bcb5710a2 0x19dc42b80370cce 0x2d5c33e87ed16ae 0x4bc3cd85f0806f)) (q (w 0x2d5a12bc5310dbe 0xecc596438b8cfa 0x248456e84b78a82 0x2dbc32c84c309be) (w 0x21542d08611175a 0x22ac42488470cf6 0x266411b881d0f4e 0x22cc3b4879b126e))) (q (q (w 0x14c433886df11a2 0x214c1c588510b8e 0x20140788163001e 0x59433b885705b2) (w 0xde01b87ed16ae 0x1c321c5c67b16ad 0x1d14480832f000e 0x194c68b881d0166)) (q (w 0x18fa26fc3f90c1e 0xfec26f88070afa 0x14c43b485c71166 0x15ec697863e89bf) (w 0x240c34084010dea 0x34ac14580050d46 0x25f4118827104ea 0x118c40e809d1202)))))) (q (q (q (q (q (w 0x137c42384971156 0x22cc01b883102ca 0x14c43b485c70da6 0xb7408d82db05a2) (w 0x19c44cc8b1d07f2 0x19dc42b87ed001e 0x253442642dd96ae 0x1754427860f136e)) (q (w 0xdbc2da834f100e 0x2c7425983f905ba 0x1da45ab867710ae 0x3c33889990a62) (w 0x329216ec7ed0236 0xb3440e802f13a2 0x171c4a7811516fa 0x2d841ed436f85a2))) (q (q (w 0x211c200c41515a6 0x3c16e884906de 0xdc418838b10aa 0x207216ec2d110a2) (w 0x181c540823115aa 0x165c307863b0a86 0x171c36985ab11b2 0x33a21b7c7590ebe)) (q (w 0x78c42744df87c2 0x3c1b7c1cf06de 0x243c1458b148af7 0x207456a863d0c76) (w 0x177616488f90462 0x211c23c846f0af6 0x2d5c33b88570802 0x171c36980371062)))) (q (q (q (w 0x3c298879b0ed2 0xdbc23c85dc8803 0x1e6c3b485c70da6 0xdbe210800f0a62) (w 0x1a8c58a83310bb5 0x18f431d890f0516 0x25f4118827104ea 0x118c40e809d02a6)) (q (w 0x10841b788471156 0x10044248b1d07f2 0xb6c08d82dd08d6 0x215c1c5885505a2) (w 0xdc4188b570cee 0x1e6c3b485c70da6 0x1a4433889990a62 0x3c3f688510dd2))) (q (q (w 0xb6e20a862e8237 0xb7607989870965 0xdc41882db1092 0x281442786711332) (w 0x1e6c08d865d0b52 0x3c3f688510a62 0xb6e5ab867710ae 0x1c4a16ec99905b9)) (q (w 0x2534302884d0f9e 0x2b3c1ae859a8663 0x3344685854d167a 0x26c26f83310826) (w 0x15f416d82dd1092 0x186c30e884f0b52 0x196c502865d0c1e 0x5940b381630236))))) (q (q (q (q (w 0x19dc42b838b10aa 0x19c401b883116ae 0x14c43cd85c70e9e 0x26e00787ed10a2) (w 0x33442a0896f1241 0x12ea08dc1630826 0x134c424811b022a 0x5940b3809b0986)) (q (w 0x20c45ab867710ae 0x19f440287ed006e 0xdc418409b96ae 0x46e56d8830806f) (w 0x1fe216dc5e30bb5 0xa8216ec4030c22 0x1cac42842a181fa 0xd76588839c8663))) (q (q (w 0x214a1b7c04d150d 0x10544294401931a 0x9061208852882b 0x214a121c24310a5) (w 0x181c42944df8c52 0x15f630288528af7 0x214a2eec60910a5 0x17b4318454d8a9a)) (q (w 0x154e2f685528bc3 0x214a2f1c5ff10a5 0x17f442945e78c06 0x106e2f6841a8bd3) (w 0x214a2f8c62b10a5 0x104c42944118822 0x10762f6841c8827 0x214a2fec60110a5)))) (q (q (q (w 0x189c4294245848a 0x18062f687408bff 0x1542301ca1310a5 0x252c42945518bda) (w 0x181e56688528c0b 0x214a304c5ed1665 0x22ec429461d966a 0x18a659588528c4f)) (q (w 0x214a315c94310a5 0x2cf44294631940e 0x18f62f68b7a8c77 0x214a329c8a310a5) (w 0x2fcc429465b9746 0x10e621c88528ccf 0x214a18cc5ed0631 0x31b4429468398de))) (q (q (w 0x1b862f68b888d57 0x31c237ecc3d10a5 0x189442947138bda 0x1cae5c688528c4b) (w 0x214a2e7c5cf10a5 0x2e84429473d91f2 0x1d3663088528e83 0x214a3b0cb6110a5)) (w 0x24fc429477f9586 0x1ee667688528f2b 0x214a3e4cc4f10a5 0x80396d6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26642366470),(4,1324114368224616471),(5,846849518089030855946956030024),(7,63),(8,138546586230899),(11,1094496220117393614),(24,114363102503057),(26,6494033124652429222030),(27,102265185861665),(29,76472675437228434505547921),(31,126456119107681),(33,4243165518152533000218),(41,932332544577454225),(52,8701433523733667265032464413892622),(53,725166959570427995),(55,15772475575),(56,66498631664601462463430801),(58,113810259271825),(61,138544975421531),(65,4612122900030191558685),(66,74962071605560355104497695),(71,1135037413930393772),(72,2176963526717732093958),(75,136354878382177),(77,133601267253281),(82,16242237623),(102,4464548965584940433470),(103,1135043461982617789),(106,129205166882958),(107,1094503917504094351),(111,1139539913509134509),(113,7859263322892843270280),(115,1892535),(119,123623216840921568749264910),(123,85768014356507),(128,114363102126230),(130,215426352397781678270938529806),(137,8634112174271494742030),(139,544759510679549847462653173908),(141,76171182126839191989338268),(143,1094492921246458006),(145,309514329630138465305336471574),(146,579423646275164631311231213582),(147,69521389070625237620080840),(148,1035949424760234190),(149,67707446519986385519370257),(151,414381199000584218),(154,9298140911124588765262),(162,133603213631566),(163,12618554848791562485782),(164,1532063),(165,7505387883296789250697935456788507),(166,10551816850933027127318),(167,10551816850933027127310),(168,10551816850933027094542),(169,10551816850382935736334),(171,72543814259587258091184289),(172,720663361889681553),(176,851248505401106459),(178,86871888822305),(179,86871888756769),(180,1117024664419754081),(182,8929264586899236511901),(185,4243142995755611521030),(187,7708211984171665776226566818062434),(193,284758551601755814940188852238),(197,1013423727491358865),(202,222104838832168),(213,111834567592453645356679218),(216,2990435),(221,1612345298024603689),(222,127006882013353),(225,74962330121229603585056975),(228,114852565094406978030247963),(229,65289373677479522341126288),(230,544999334170386520),(234,222108462710827),(237,8671005642625155178664),(239,1089999768120098866),(250,1414190210337841178),(251,777500097263769103972054827067),(252,12987052816778924843040),(253,1085487917256876177),(258,623994324093756131316914692244),(259,4464512927989814886425),(260,12766200861180406939674),(270,139103993348269),(277,72845455256526777952116878),(281,87971601793169),(284,10738720918),(287,37783396492999086156791868),(288,100617462112370),(289,102816485367922),(290,102816619585650),(292,1089973926376063130),(293,3948013103325702045758),(295,921139219441970303187357958226),(297,16913359074),(299,309519769833269760531089547290),(300,127005875159182),(301,896306371617738378730550288463),(302,616567288136468207895427080342),(304,2089328377050015902959994136608774),(305,1135036313881682090),(308,75264635128894884081279129),(315,1504317188130594886),(316,12322785372643845726225),(322,1121499123901980838),(327,1747449987975569480),(328,856725236946700783730016108570),(329,2103172047373022330904),(331,66498926686395956645265553),(333,12618523262569463603279),(336,7018560560291902968517783527350291),(340,12986944727089064566861),(345,102815948292238),(347,1414163272303001642),(348,1414163272303001626),(349,1414163272302936090),(350,1040455773099507878),(351,32438948806682),(352,36574286124867380379582496),(353,1139544311086096562),(354,7933054828629254725777),(365,508963937866727472),(366,37783396492990838746046526),(375,1089999768119722022),(376,4243233078742872473638),(377,12765664862997775466522),(378,1013431426757615773),(379,10551947470165694996494),(380,1116992773346967574),(381,1292583126337929242),(382,220457719136328),(394,76472823218374094898806817),(395,7261360160768925175141195976376392),(396,9187460451637516640371),(398,8523382166934332252302),(401,121510666354899),(403,13355924648408021327914),(407,1657386792527667271),(408,13208949747138566045766),(412,2809918),(413,131957033328807),(417,3357586677029776121870),(418,1094503917571219660),(420,15772024991),(425,3911088088881178435656),(426,8302025738900263403673),(427,12987016787981905428497),(430,6774550139004043850762386988482574),(437,1053962173599563979),(438,123155504037921),(439,909820593754554513),(441,1974396),(443,1630361895557537869),(444,3383355),(446,1139531114798792861),(448,9298212941231439978587),(449,842273747646120104),(453,136899802136609),(454,1417361),(461,1504246261309063238),(462,1504246261309063182),(463,1504246261309030414),(464,1504245711217672206),(465,132506587684985),(466,3984978655114472964138),(467,15771943054),(475,1837530776011939919),(476,1974392),(478,12986944724889504055321),(479,1017933926738837618),(484,102816753819818),(486,62871558931738411075223692),(488,29017319088589939268976656),(490,138548934877277),(493,111613048217770),(499,72845344589573134576918664),(501,132505379938449),(505,1080987069898670224),(506,12987016787981905813536),(507,126458200187051),(512,1062978720179241074),(520,118211795902578),(521,120410819158130),(522,120410953375858),(524,1089991520709853338),(525,119860996235379),(526,119861130453107),(530,1139513521673158810),(532,8855364950236311781438),(533,2515318406800869481697668424515616),(534,12765583798204147130397),(535,1121524412870746278),(539,1585320401054597152),(540,124259378307186),(541,7600878292668978028559),(543,481939041164967978),(544,118211460325558),(545,73752592536779443454320793),(551,1585320401323098144),(552,12617969311018801217558),(553,1540279456911474710),(554,1540279456911376406),(555,1540278906820018198),(556,708172734500929640585205383199),(568,1117024664420090039),(573,120410483581068),(576,1837521980254421017),(577,9150512881256066441231),(579,83566574952471),(581,129206509109407),(582,36271058496239748084465688),(588,10551929453568162258958),(593,37783396411922196894187582),(594,136903761952921),(595,8855419053355559501905),(599,1558296054712647754),(600,12765664863547799822362),(601,1558296054712582170),(602,1558295504352788506),(603,62481180285764706409408955042008801321),(607,986403780672307293),(615,100065759387671),(619,1837521980522823709),(621,309514329630169992153807454239),(623,136905640812658),(625,37480131907821365445066780),(627,123709286916303),(630,1139531116342493384),(632,1040449725315334286),(633,121510733349021),(636,8301958157414907936913),(637,132501889867921),(638,1585320401323032608),(639,1585320401323098192),(641,279240771163570190),(642,436899747295903776),(643,12987588814957059964960),(644,4612231017210124419128),(646,4612208489316584243260),(647,12618009843415447429145),(648,8276050094276458852959615953002572),(649,240188175866973202366140203030),(650,13872496542763753201720),(651,856689267197407851383156326406),(652,12618090910408166268998),(653,56831271426894235342291427456484769871),(654,74961333632214064328998944),(655,8043708259925788590112),(661,10551803340134145040406),(662,279253966913945622),(663,4464503913093844582425),(664,3383358),(665,544999332492329016),(667,378344154972962822),(669,3023159),(670,15839617200),(678,129208120270962),(680,15436898419),(681,15705333875),(687,136904701427881),(689,309519165923789306921090285597),(692,87421711728785),(694,103367400792108542871592982),(697,234214121611264016),(699,36573880323514957748928556),(700,1932087675817869326),(701,134155586650226),(702,134155586912370),(703,36271648864101102147436584),(704,100949475365900790123454481),(706,1121523315976626377),(708,8597218681173321253006),(709,11811479567),(710,13893157019),(713,7708172341677700124820318760296474),(717,8302025739450220544153),(720,76171182126785859567468604),(732,14020088496555383291949),(734,3539006),(735,16175161551),(737,14698373298),(739,3440702),(740,76171182140358783877128334),(742,1080994218401956011),(743,1099002568590942322),(750,134154512908402),(752,1117027411990839411),(753,134705409581170),(754,12618117929806504124441),(755,124808731189362),(756,134705409843314),(759,1841989291702673426),(760,139104664330354),(761,104576326593708772664172570),(762,16175161499),(764,35063091916325800731099158),(766,134704335839346),(767,136905641074802),(768,129757607059571),(769,986406529451376754),(770,1017928977057505394),(771,9298276030116244635762),(772,8043753311868605218931),(773,66497598520821549844570252),(774,1094498968896454834),(782,8892389116448459006066),(783,36272091640008665385730100),(784,931043344219167655751412547668),(785,4169401060405654708286),(786,1139547610090455154),(787,1058473471284658290),(788,9335020892325443477618),(789,124259646742642),(790,409860003831472150),(791,129207314825403),(792,124259109585010),(793,76171182131344440615600298),(797,1062978720179503218),(798,8523377665534265466995),(801,13892706320),(805,12470512455318239862802),(808,111225787617547597250273360),(809,986407080079966322),(813,9003029041347177382002),(815,120410416038030),(816,117661637206171),(819,74962256311735308865028210),(820,1139513522344231066),(821,130307833176253),(823,16980074653),(824,3407934),(832,26105495558),(833,8338914727845095194738),(834,213308745809960),(835,27179237382),(836,27447672838),(837,224853617901608),(838,1094477526070542490),(839,3481969),(840,3514655),(841,3547451),(842,123709622509772),(843,34457559077345613054541847),(845,4543715367559922951336616822702216),(846,123155772538913),(847,1032515441575152628214060523546),(848,391858252256100374),(849,3288653839),(850,72543814313632103021019278),(851,240186966941153587736965496846),(852,986375740105891990),(853,1017933926738862194),(855,129204227285134),(856,3547423),(857,10738720925),(858,218256548134952),(859,129206173704365),(860,3187043),(861,103366957998188231465033759),(862,3186983),(864,3350823),(865,3186987),(866,477410150756737064),(867,29319698144469983294652438),(868,3350827),(869,8701369146621527943908864100089870),(871,2892087),(873,3449143),(875,3547447),(876,11812470943),(878,56825306493165181198278796),(879,32989308665882),(880,837770147146154099),(881,6899906535768945041562),(882,3187015),(883,224308023345251),(884,3506238),(885,123705729695889),(886,1085496717980950733),(887,3285347),(888,222656742391880),(889,136355885244595),(890,224306009833544),(891,10551929453568162258970),(892,3579078221850168524829),(893,3763487111394866905094),(894,1121520564580032626),(895,544757696257672149703024877713),(896,1080992019110232231),(899,3481935),(900,3514703),(901,522480784197009458),(902,3357699280217553043462),(903,186372858675272),(905,102816552271987),(906,113812742430862),(907,284755528881373903497283764246),(908,3579064710501731868689),(909,3514711),(910,842273747780321437),(911,12987070831177367224352),(912,3383643),(913,14020088509751536082989),(914,859166961513258265664530341919),(915,4612208498113751007292),(916,3514715),(917,9298276030114096889970),(918,6774587279018832520536411041497158),(920,27808651491856696322809878),(923,126458200187035),(924,13892927654),(925,12765561280205473407007),(926,846779546565165170),(928,1121511768487010418),(929,104576326557677776622018591),(930,396364600662482975),(933,12987016787981637378080),(934,1017928976990388338),(935,3449191),(936,3481959),(937,132506923425937),(938,297137346941367964621597106216),(939,103366643761295),(940,3473470),(941,3416427),(942,8634098664021563957402),(943,3481963),(944,120410953048178),(945,123624987840968476690931730),(946,7707625169460437423097580949741640),(947,995413729243398294),(949,8892371099301170503857),(950,119311374598343),(951,1824024375511933004),(952,12684992654),(953,4612122917624391122976),(954,73148646144809535443288090),(955,2072688),(956,3449203),(957,104576031409769848825667615),(958,16174629009),(959,8338770595064497520754),(962,7626493056676983223126425174900808),(964,225331384312137681361747558431),(966,7018293144695921571928420030791706),(967,3023201),(968,85770296074299),(969,8707854109071897649292),(970,986407080079573106),(971,32342566113845914806902846),(972,32340942624702850958245894),(974,846853145309220565352855535686),(975,32989308600346),(976,279240771163602966),(977,34155954825249060804501518),(978,3948017612972844769342),(979,940939013525403965817992208413),(980,7018337710537631101633530939990094),(981,12322888955985366491143),(982,1504253408134668358),(983,34760417753075723381891134),(984,11585118278274758623261),(985,5608458770086332391440),(986,119857237205085),(988,986406529921523826),(991,436897547735777312),(992,9298140877039728304144),(994,7707895048851962056212470370631696),(995,11621863147636018077725),(996,986406526230118514),(997,9298140884736309698590),(998,1837521980254511180),(999,126458200178759),(1000,963870386016215063),(1003,16174735529),(1004,1094478076094775450),(1005,8043600154838469697559),(1007,109412029908202684592807978),(1008,7018308004812538888719964559761467),(1009,1117015863091470423),(1013,8043618172539943247899),(1015,4612194984016132833342),(1016,8043618185727237677083),(1017,2454453841690544221455374980022290),(1020,522480785270915134),(1021,123155772473377),(1022,436899746759032864),(1023,4612122911575868964893),(1025,1139534963089514610),(1027,563013732344234046),(1028,963870386419859479),(1032,4612231017210392854588),(1034,73148646198826344638726174),(1043,846820507706706249576388157522),(1049,37783101309046415067316241),(1052,8634112156672665083962),(1055,396364600662540310),(1073,940910601039015841510602686524),(1074,7505090787060779112545627602010162),(1077,59487983428382150590640564383324520527),(1078,1117015867252736089),(1080,9298212975317508284491),(1081,3473467),(1091,599233709661082646261868773414),(1095,856711332602670283501880361034),(1102,4612194984015730008106),(1103,1008893188419747873),(1104,824257149509230734),(1106,12322934001327489499206),(1107,14832836817),(1108,113813011112078),(1109,968374535803076641),(1110,8966131047950527881366),(1111,9150621011627119288416),(1112,9150666047626010296409),(1114,139100906021032),(1115,15772434651),(1116,8264979067335235330075),(1118,119311441690777),(1119,13577312604388730871887),(1120,4612194984014522073136),(1121,3800425643785434152982),(1122,13872496542763753201752),(1123,2892063),(1124,3579078220201102409754),(1126,1058460275534569614),(1127,871584749913088801011032358944),(1128,517946946456313882),(1129,4464621029226359275576),(1130,3088695),(1132,4612208498113751253054),(1133,309521584070576447957808676896),(1134,5111781311527983705351631355232316),(1135,3099395317540793450536),(1136,126457730261174),(1137,6494033124652630605969),(1138,9150666051479267770566),(1139,1094503916833038551),(1140,436897547735752736),(1141,977397681265098894),(1143,544992735422562360),(1144,116562259992721),(1145,1035945575932575886),(1147,4612231017211466842174),(1149,1080993114729283750),(1150,932355637073027214),(1151,12987192428367037726752),(1152,247715023680618510),(1155,4169401058206027333664),(1156,1013423728900579470),(1157,123705729663121),(1158,968374535870169230),(1160,14020088512500382261301),(1161,118211527385238),(1162,9150666051479267491982),(1163,120960977592479),(1164,1085495068377850032),(1165,217903743633626957657296551958),(1166,88521223381088),(1167,121504357154906),(1169,127558852821175),(1170,103914385932346),(1171,123323420671523352985853984),(1172,1013428124397068441),(1173,968361891486449817),(1174,113810192195738),(1175,3514721),(1177,240188176272914189469111025689),(1178,1049465169229775018),(1179,3416379),(1180,7018337715373481954060030612308060),(1181,12987016787981636984849),(1182,1040449725382910154),(1184,1139531116141191322),(1186,1058466322915647686),(1187,118211594494102),(1188,120410617782426),(1191,3449175),(1192,127008761004201),(1193,69521536658088626178605256),(1194,3383639),(1195,2547999),(1196,132501755133982),(1197,416),(1198,1040449725517127703),(1200,9150593984536427307062),(1201,2892119),(1202,3416445),(1203,109412398870107956041179215),(1204,4427475311459307946008),(1205,113811266027679),(1206,213310893555784),(1207,120960977576123),(1208,12322933991431280402446),(1209,990912325283471514),(1210,10738720922),(1211,55616786528941771532173456),(1212,13651153631026661310514),(1213,128658296430691),(1215,517946396431958042),(1216,10671571094),(1217,12550660246),(1218,10671480910),(1220,113810125045910),(1221,309502843506551433487194472470),(1223,1139534415481421978),(1224,16174932123),(1225,132506654687401),(1227,1010262439420710375717817466898),(1228,3416411),(1229,129207784661199),(1230,76170591763467142023053466),(1232,131953543487632),(1234,1819518574713471015),(1235,13960339654),(1236,14832607381),(1237,114363102445727),(1238,129207784407227),(1240,127005875323022),(1241,963884683359748279),(1243,15100354663),(1244,37783101309056311812931632),(1245,13208413754460270542886),(1246,8633787858466026315806),(1247,13356357008817132494946),(1248,8634112177563386011744),(1249,68614325631402508985647258),(1250,79167052046361),(1251,13893066928),(1252,1135030266030686301),(1253,8523364152535823220878),(1254,1135039063399211180),(1255,1080987070167130256),(1257,792727553399988360),(1258,3579082724900241408017),(1259,136351858475181),(1260,37783212016547850600800318),(1262,113812742193233),(1263,123155906756641),(1264,73148682988755893508956319),(1265,234211372563578886),(1266,9298275992726473170974),(1267,3416435),(1268,14698152095),(1269,27506272503543844001349638),(1270,15772278982),(1271,13651153631026661179442),(1272,4685796227187585439156907138277398),(1273,542264284430116438528821035030),(1274,132505379938511),(1275,127005942538418),(1276,15772434587),(1277,15772434575),(1278,11409891470),(1280,12416532649),(1281,11437733460926311882774),(1284,8523382168583667310797),(1285,8117288054694580748433),(1286,136349642858551),(1287,13651540942794041221170),(1288,13893197914),(1290,13577366650333239574576),(1292,1035946125889749142),(1293,120410953146527),(1294,14765744338),(1295,1013428127551529110),(1296,129206643695786),(1297,1040449725315760270),(1298,13624541326),(1299,13960339611),(1300,968390482010407111),(1301,123709890977992),(1302,12986944727088460570656),(1305,134706416533715),(1306,129758144340138),(1307,114363102478495),(1308,9298167939323516395550),(1309,8265132239754842243105),(1310,981886983951613974),(1312,8080516178031825715357),(1313,129208120172751),(1314,27506161805062804009533446),(1315,67706339863979995392180257),(1316,8486475169637500330190),(1317,123703447691379),(1318,129755929460842),(1319,113813011087519),(1320,8929260079450915717270),(1321,1135030263950303325),(1322,127007620407462),(1323,351290667613413382),(1324,8929264581400738447502),(1325,7505387856700126030729720984199195),(1326,73752592532275843088703636),(1327,13356005721448725102666),(1328,62871485144761566481203340),(1329,12483739711),(1330,12618117929805699014681),(1331,10551947470165694996502),(1332,104576031436796394391986205),(1333,133605428519125),(1334,86441553675610017862246425),(1336,1040449725517127830),(1337,12765709902292852490266),(1338,1013413832088191132),(1339,29319845736440270149648410),(1340,127008760971335),(1341,3911061066183835009030),(1343,87421443293329),(1345,13577312604388663763017),(1346,3431468238265322266630),(1348,73450766910246507081433230),(1349,12987052816778052313120),(1350,129207382007967),(1351,614085967264501865862003212471),(1352,8301998703555919470743),(1353,4239479217460481894408915371786376),(1354,12618009843414642122777),(1356,4612122917624927993888),(1357,15100797085),(1358,1058459724167766167),(1359,824246153520562329),(1360,67707963312575267686416417),(1361,614090803299794646622169186336),(1362,8966135553199758041269),(1363,100617394978988),(1364,8302025743848535433361),(1365,224855966605335),(1366,8486475169637500305608),(1367,8486466158589753508040),(1368,7674777867757506666632),(1369,113813212414094),(1370,133606435250331),(1371,13208413754460270772294),(1372,12618036865563303231567),(1374,129207784259659),(1375,4612194984015327379516),(1376,1121529913046130869),(1378,129758144053323),(1379,71032878418060948539039944),(1381,129205167005838),(1384,118761349890134),(1385,120410617757883),(1386,11437373169657520209951),(1388,15839617250),(1389,76171182126839191989092411),(1391,1040450275608510671),(1393,86441110967250403264249873),(1394,15348200029416728420384),(1395,129208053055695),(1396,15771943071),(1397,3210111814629971255314),(1398,131955220553809),(1399,579423645831947342402778808346),(1400,477437642238214150),(1401,22750052358),(1402,11437499272096421175318),(1403,12081045649),(1404,139098825392161),(1406,601709891971112877298493800648),(1407,13577920662914648899632),(1409,102816753746090),(1410,126456052449453),(1411,9298240006267967611082),(1412,8855364983771751915550),(1413,76171182131347190535807180),(1414,986399382491603098),(1415,1657454962584387664),(1417,1058470167984726170),(1419,9298240006266356580493),(1420,13577366650333239771216),(1421,136351656902713),(1423,3948017612972643303450),(1424,3357640721874572009491),(1425,12322906976431257542670),(1426,8966113033551817031834),(1427,139103053611165),(1428,86867525984283),(1431,114852565094406983399596124),(1432,7969808679346279465096),(1435,12987070831177098764368),(1436,106390785351392678063595552),(1437,8634112154473641828406),(1439,1040450275608436886),(1440,4464548962835691454496),(1441,972895730301067417),(1442,1035941725963894943),(1443,856730678146176996341057290266),(1444,103367622153040725921095702),(1445,93696215411453014768295958),(1446,37783101264010418793480221),(1447,86871888371745),(1448,100616522113121),(1449,129207382007965),(1450,61147003124512628533347499552801423432),(1451,123155906789409),(1452,1630361895557636173),(1453,8597119600882812846222),(1454,69291121041790809157195973726378098714),(1458,8523413693228484124815),(1460,118211594469399),(1462,12617998493),(1465,1845914700889494800027447644577810),(1466,12618090908207934595091),(1467,13577366650333038387277),(1468,13577366650333038239821),(1471,118761684885527),(1473,534854176828936409132123234440),(1474,8154447287659701821638),(1477,120960977551443),(1479,136903762043084),(1480,261237368642953256),(1482,911193692718559914615343013959),(1483,65288746528717261354746001),(1484,1053967119656853683),(1486,986402131404865678),(1487,111225787599529900205940815),(1491,1044962122311327951),(1493,12765561280206010277919),(1494,14020088512500852293692),(1496,13208413748962376736809),(1497,1139531116342124698),(1498,113808983597131),(1499,121510599155912),(1500,127006881923177),(1503,7707625170669437038695704552898632),(1504,129206576603278),(1505,1121529913046376658),(1506,1040449725382910150),(1507,127008023118031),(1508,111611168940177),(1509,113812742340767),(1510,86441553801713007995387935),(1511,8265123242997524987979),(1512,103916332564659),(1513,113812742193227),(1514,27808651527885493341773846),(1516,133055538471123),(1517,9150666051479267909830),(1518,12987052816778924777545),(1519,12618090910408166268950),(1520,37783101309053563839307835),(1523,13208386729564038815782),(1524,118761685925911),(1527,37783396502006285545832488),(1532,1013428126947156118),(1533,129205167079578),(1535,1094503917571096746),(1536,14020088505352482938909),(1538,851283145454321821),(1539,103916399558813),(1540,1842004685268148230),(1541,14020088496554242416693),(1542,123709890822301),(1543,102816485294234),(1544,1135030266232520905),(1545,1139531114798727325),(1549,129205234262170),(1553,13893189830),(1556,1035927981263224974),(1557,126456052400270),(1558,129208052793486),(1559,124807925784691),(1560,132502292406414),(1563,1544801199621603384),(1564,37782510941183411468107802),(1567,127005405561001),(1568,86441553689108172293513230),(1569,11409670183),(1570,11585118260681968443421),(1572,127008761233447),(1574,13208634446784930529350),(1576,109412682432649),(1578,1135011021960126620),(1581,12617998490),(1582,14698537119),(1583,1008923428546551952),(1585,126456052277390),(1586,11141341326),(1588,120407261962382),(1593,11437499272096421175334),(1596,65288783476248604570755208),(1598,9298226489421435928732),(1599,1135039063399309484),(1600,1040455773166624934),(1603,1666447868322136114),(1605,129204025663563),(1608,977399330801049742),(1609,66800604784014498437742734),(1610,616567892894588971334980010152),(1611,1067464173972308110),(1615,129207784546474),(1616,12322888959833724805134),(1618,12617969311018801094687),(1619,123155906691105),(1622,1121530461661241528),(1623,261232970529128454),(1624,11812552859),(1625,103366643810474),(1626,1035927981665894568),(1633,2072672),(1634,1974368),(1636,1135028616763613340),(1638,7969961829223346978968),(1639,12550799505),(1640,123709286916241),(1642,16174710961),(1644,120960977551517),(1645,13577348635934797389872),(1646,12765628834750780792858),(1647,990912328639144093),(1650,136904701657257),(1651,15772434639),(1652,1058466322915647630),(1657,1058466322848104590),(1662,1035945575932321934),(1663,1062942976655351883),(1668,1441947),(1669,129208053096635),(1670,1121498024188821655),(1672,833266547787227278),(1673,1135039063265132731),(1674,1058472370632253582),(1678,968374535937319057),(1680,1824026575072108616),(1682,1837537373954220104),(1684,15503646896),(1685,1842038771873669164),(1688,114363102445583),(1689,129206576603281),(1690,15772434608),(1691,1751932692720738310),(1692,1914089222441812010),(1693,106390084321065885076029457),(1694,13892976810),(1696,299610809242095478857383075846),(1697,10671595665),(1701,96768432914471),(1702,213858702843927),(1708,936862535235256395),(1709,103916131229862),(1714,9298140851200600817696),(1715,9298276025712023183453),(1716,13892927657),(1723,102815948218510),(1724,10551974491763392094230),(1725,100616656527502),(1726,8633724794875492786192),(1727,129758144454826),(1728,8043744286519219970071),(1731,584374197137547170308611612812),(1732,66196547657538609962229900),(1733,1094492919233421465),(1735,7674566196924947480712),(1739,111829881506892948957519927),(1741,9298212975316300472413),(1748,98967926169768),(1749,931005871798913197877985361976),(1750,931005871798895159290219675704),(1753,83569393541151),(1758,8154384211972057055372),(1760,9298240005716868702286),(1762,9298140900131283918875),(1763,76171182131336742020923534),(1764,1040450275608486038),(1766,134706416271539),(1769,120410483581087),(1770,113810192195741),(1771,120407261962385),(1772,1040449725315408022),(1774,1094495120403980438),(1778,133605361377456),(1779,100949475365906288218857486),(1785,138554573152463),(1789,1058472370632253585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214a410cac110a5 0x2ffc429460d8c1a 0x22ce6c588529147 0x23720e1c5ed0385) (w 0x2bf442948bb8bda 0xbbe2f682ee9197 0x2942456c8ad10a5 0x379442948d78bda)) (q (w 0x5e00b885291bb 0x214a476ca6b10a5 0x1a3442947d98fb2 0x9762f6825c8d1b) (w 0x6aa0a2c14510a5 0x17b443241ab8bda 0x77e2f681de90cb 0x92234fc69f10a5))) (q (q (w 0x17b45ec42498bda 0x221e2f6888691eb 0x205247ccddd10a5 0xb0c42948158bda) (w 0x240e2f68a588587 0x214a482c5ed1465 0x17b420c490f9786 0x1dd62f687748833)) (q (w 0x214a473c8e710a5 0x2a944294921964a 0xd161a288529263 0x214a49fcab510a5) (w 0x47c42949439512 0x252e2f68dcc823f 0x278206bc0d710a5 0x17b40b6494d8bda)))) (q (q (q (w 0x2962f680a482db 0x2c7a04dc09b10a5 0x19322f6c00f09a6 0x2f1c56d485388d6) (w 0x8bc4608d430766 0x524418885710a2 0x66c0cc8219109e 0xb642c982ba92bf)) (q (w 0x211215dc0f909a6 0x13f41d983c30882 0x1acc0be806b1096 0x1ca449b82bb0fda) (w 0x1ba433887330f36 0x5244188a630a62 0x8a44bec7bd0b27 0x524531884912be))) (q (q (w 0xbe24afc84f10ae 0x261e04e823b0cf2 0x19e410b8b1b1405 0x15c41889870ec2) (w 0x171c36980b9013a 0x212a3b0c14914c6 0x214411789b90dd6 0x44462e88450ec2)) (q (w 0x298c0cc819b12be 0x864427814910ae 0x20cc3b088508333 0x5245318c5d108a) (w 0x21220cdc219109e 0x2bdc3de819b0b26 0x66642788570332 0x212442885ab0749))))) (q (q (q (q (w 0x8ec58d86030cf2 0x171c369827504e6 0xbc0cf8a23108a 0x34241098215039e) (w 0x298c04e80b90332 0x213c0a4883110ae 0x17b43f6419980ae 0x44408188451092)) (q (w 0x6644c08dd901da 0x1ec20ccc84f10ae 0xb64468419b8f8e 0x260407681030fda) (w 0x31f23b0c1491062 0x13042d184310a72 0x1ec44248369097a 0x52441888570fda))) (q (q (w 0x324c25e453983ca 0x290c42247b186d2 0x212403584fd0786 0x5f43de884b0f62) (w 0x215c0aa85391a86 0x1fb2035c1e500ae 0x25d435980ed1316 0x1b44497893700d6)) (q (w 0x1d8404e82750daa 0x52441888570476 0x94a035cae9033e 0x66403581558a9a) (w 0x30b2035c14914c6 0x2754422419980ae 0x1b463d387ec8a73 0x25f236ac06b0331)))) (q (q (q (w 0x212415d87ed1a86 0x14c43cd884f18ba 0x19c449b86e90e52 0x1d860a48a631062) (w 0x19542fd808b11a1 0x8ec0ef85450d12 0x13643d586830902 0x14e41e187191092)) (q (w 0x5f43de884b0b26 0x153c427884d1a86 0x19c44f386e90e12 0x20c43b0884514c6) (w 0x120605c87d50292 0x6ec07a81a30f31 0x234413a82b70c32 0x8ec0ef854515ea))) (q (q (w 0xb6415d88490d06 0x1e6c2a7884f109a 0x1d4437487290a62 0x1b4c33889370eb2) (w 0x3d64188a630b8e 0x3d43f684810d65 0x2602240c149013a 0x234434145938206)) (q (w 0xaec424898101da 0x12042c987ed05b2 0x19c43cd8729126e 0x213c2a785310dd2) (w 0x215c531806b0daa 0x1fb2240c1491062 0x8e404e86b301ea 0x8e207ac1990292)))))) (q (q (q (q (q (w 0x234449f423982c6 0xb643de822915b6 0x1fb40768a2302e2 0xb468481110faa) (w 0x2e402b86b312ea 0x12040b180f50472 0x3d60a488571062 0x174511802f12d5)) (q (w 0x12063398b1a8473 0x34e230cc23b0a59 0x2184338c7590a8a 0x2f9a36ac00f10be) (w 0x1044ee47198ae2 0x207411d81de8ec3 0x1eae02381528f33 0x1ca44978bdd0a2d))) (q (q (w 0x3e402145178dd2 0xce619c8bde81f3 0x1e23d8c681051d 0x33442a047c781ba) (w 0x257e0fe82ec927f 0x24fa4bec25f054d 0x54606809501ba 0xf4036859a927f)) (q (w 0x1772036c015181a 0xfe42be459b8462 0x261e27580168afb 0x344a4c5c00f0dd1) (w 0x23c2f5498d8a9a 0x1541f183ad16b6 0x7660ec8d3c811f 0x26560cb81d71969)))) (q (q (q (w 0x9ba07bc0f71091 0x1182004c2710012 0x9be03c8a61068e 0x166a18ac98f0629) (w 0x2f4433643478c1e 0xccc18685568b37 0x2e201800a8667 0x22223d9c7b30f85)) (q (w 0x2d9448a47c39ace 0x267e2d08854922b 0x6c62a381b10b75 0x12c22a3c79110ad) (w 0x195438545bb89a6 0x8ec20188d10086 0x1e462d586708cab 0x329a4d1c4eb19bd))) (q (q (w 0x30dc22949af809e 0x27465128c22936b 0xeae02788f10755 0x1f5217dc0ff05f5) (w 0x29544a149c5938a 0xbec53349039206 0x27564cc895a85f7 0x4e40c8843509cd)) (q (w 0x12bc3f584c3111e 0x21244ea83f9096a 0x28f20c8c2d1058e 0x19f445d488f938a) (w 0x67411780970e3a 0x19a448287710c9a 0x6444478145058e 0xebc6b485890046))))) (q (q (q (q (w 0x84c10b827d04f6 0xd94017802d1362 0xd2c05d800f08b6 0xe4404e88051846) (w 0x34420c8cc230052 0x308c0178191009e 0x22042b8888684f7 0x193404b8889110a)) (q (w 0x85c4d8819f0e02 0x1044219845b001e 0xf8447883e307ba 0x644027827b075e) (w 0x646611802f06ce 0x9ee011802d0265 0x85c2a7827d0c19 0xd9c0c8841d1362))) (q (q (w 0x9ea0c8c029005e 0x6446114433830e 0x6441b28c228323 0x16260c28a0a8323) (w 0x1a82334c3e11551 0x1c761838701801e 0x27442383f90e01 0x6460c8845f060e)) (q (w 0x221e4258b4110a9 0x3122a3c5471061 0x117c4f6488f8322 0x21440248bb911e) (w 0x223c22f8c22810b 0xbec40d490586ca 0x16c4e842fb9046 0x30aa3b5c5530ed6)))) (q (q (q (w 0x1dac02d87158e2a 0x2d5c3f587a08ed7 0xec401685890e26 0x269c3b589cf009e) (w 0x64404e800f017e 0x10c421a88bb100a 0x223c22d845f0c12 0x9ec5ab476b920a)) (q (w 0x179c16747eb82c6 0x250c0178341174e 0x163402d8bc50762 0x117c3b5845b11c2) (w 0x140a2c6c191111e 0x206e04e800f1a62 0x3c28180410e29 0x213c15a843e8e2b))) (q (q (w 0x16f436b82751062 0xbec5d385430f42 0x240c1a58341033e 0x3c02d8c231396) (w 0x206c208871507f2 0x241422d809d0b1a 0x117c3b588051176 0x329a17dc191111e)) (q (w 0x223c3b5841111e2 0xf34182458d85f6 0x13c1d5835b0046 0x10442c68ca7009f) (w 0x2fc447845f0ed6 0xbee0c882fb02c6 0x30aa027c8f1009d 0x10442a9867b0386))))))) (q (q (q (q (q (q (w 0xebc01784e707be 0xbec4f6805b1846 0x6460c8888f08be 0x64422f853f1795) (w 0xbec48b841c85f7 0xbee0c884e70862 0x85c12385650e55 0x1b6401587371342)) (q (w 0x14fc496810f1796 0xf7c1f086770cf6 0xbec208819100ba 0x117c54842fb89ce) (w 0x16451383af02ba 0x26ca17dc2fb0322 0x2f46e984170602 0x5721d5c19105f6))) (q (q (w 0xf3629f80590cc2 0x10760c880bd108d 0xfde10a81ad07ed 0xbec05e83cd0755) (w 0xfdc4b542fb8322 0x197c20b43ab80ba 0xc0c0ab89b2879b 0x5741d583cd0602)) (q (w 0x2f417d805d0cc2 0x158c42b405d8322 0x212c42788511062 0x10dc4b184508757) (w 0xdb43d986c6879b 0xfde1fc83b307c6 0x113c4e480530f81 0x1f8c22889550e66)))) (q (q (q (w 0xc1c33a81630cf2 0x374c51383af02ba 0xbec1fc809d07ee 0x16402e841d016e) (w 0x1ec49940538322 0xd2c1b288490cea 0xc1c1e6407b87f2 0x1ec1d683b10766)) (q (w 0x17c1b687d508ee 0xfe404e805900a6 0x10740c880b705f6 0x14e17d884b00ba) (w 0x147202ec2fb1095 0x117c1d783b30cf2 0x6441c8898500ba 0x30aa03dc0530186))) (q (q (w 0xf360c8805900a6 0xd0411c815712e9 0x1b3c27e4157974e 0x4e450684c304e6) (w 0xa9404c8771195a 0x26841178193103a 0x3c11c89fd12ea 0xb1420883b300b2)) (q (w 0x154c2f484111286 0x2f1c481819f02ae 0x14c17d809d079a 0x55e0c8805908b6) (w 0x8e650a878f1a75 0xd6c011802f02ad 0x1ec02e8367005a 0x25aa02ec0530186))))) (q (q (q (q (w 0x1a8418389a718be 0x5740bf83f9001e 0x105c42382fb013a 0x2e4017802d00b2) (w 0x293c1b2819100ba 0x1a84423405d8322 0x3c02e830708be 0x1aca02ec3f9013a)) (q (w 0x117c5e5407b82f2 0x1740b180530186 0x58c5e540538322 0x211c1fc809d0e3a) (w 0x1740c880530172 0x1761e7823880a7 0x55e22e849311d5 0x5a0c8c021162d))) (q (q (w 0x36f409b42398836 0x24c09840398072 0x29e0538b4a854b 0x10840458af30819) (w 0x11c18788c30d42 0xe7a045c5030f42 0x14c6e442c586ba 0xd6e5c782fb95be)) (q (w 0x173c182843d11cd 0xd762a6861d0dda 0x200c06f89510339 0x37e2a6898d03c6) (w 0x8ca0f1c413121d 0x229c49e43cd82f6 0x123c47543f785f6 0x94a206c32105f6)))) (q (q (q (w 0x10762a684178cee 0x1b72210c50b1439 0x17ba227c02b0042 0x30143ec4451813e) (w 0x3c4bd843e88bb 0x1dd4423451d8b1e 0xc1c1fc84648a7f 0x1502232c5570bf6)) (q (w 0x10c43b3456389d6 0x65c0ed44318a02 0x1ef40b5880483b7 0x18444ec416b8faa) (w 0x21544248857109e 0xc843a288468a03 0xd1459f458d860e 0x104423145e9860a))) (q (q (w 0x327a1a2c3450bd2 0xd162a6834503ca 0x17a64258c391091 0x17be25983b31ab1) (w 0x11cc07e80070df5 0xce428187a10d42 0x1eb429b461d8806 0x11e42378a45095e)) (q (w 0xb6446d44af8806 0x3c3df42d989ba 0x1b1e6a6828e8d43 0x3c3df85050776) (w 0xa3c196824a8d9f 0x352291c00f0a46 0x126437b804101da 0x9c44ab814c8db3)))))) (q (q (q (q (q (w 0x23c46994271801e 0xbec24e81c28ddb 0x1c5646381f88df7 0x9d44d281a30d0d) (w 0x1c7600780b315aa 0x3c37487090589 0x14160078504858b 0x1f2021c00f0085)) (q (w 0xf840c5807f00da 0x1fe007853280db 0x5420a6c00f0299 0x3c0a74151801e) (w 0x54e0078152829f 0x9d2139c00f04e5 0x3c2814275801e 0x142600785088a07))) (q (q (w 0x14b2299c00f1531 0x3c297452d801e 0x1ba600787888a5f 0x188a298c00f0a61) (w 0x3c2de4623801e 0x171e00785c68b7b 0x1e923acc00f0eb1 0x3c3d0476b801e)) (q (w 0x1e260078ae28eeb 0x31023c7c00f0f5d 0x3c4f847a1801e 0x1ebe00787ee8f4b) (w 0x1fe2178c00f05e1 0x3c3fe47b3801e 0x144e00785128f7f 0x20423e0c00f100d)))) (q (q (q (w 0x3c41947ef801e 0x1ff600788c08ff3 0x2322286c00f0a19 0x3c2154803801e) (w 0x201e00788d28857 0x23ba408c00f11b1 0x3c483481b801e 0x223e007891a9067)) (q (w 0x10a245dc00f1ac9 0x3c0974429801e 0x4160078104825f 0x23da066c00f0199) (w 0x3c46148c1801e 0x1c9e00787269187 0xe9221fc00f087d 0x3c3ff43a5801e))) (q (q (w 0x1e5e00787968fff 0x20fa463c00f13e5 0x3c26d483f801e 0x1c2e007870a89b7) (w 0x1a9a3d1c00f0f45 0x3c55146a7801e 0xd0e00783429193 0x2bba365c00f0d95)) (q (w 0x3c0c148d3801e 0x128e00784a28307 0x2d3246cc00f1641 0x3c12b48db801e) (w 0x986007826084af 0xb6a475c00f1371 0x3c12542db801e 0xb7600782dc8497))))) (q (q (q (q (w 0xa82477c00f1681 0x3c2d042a1801e 0x8fe007823e8b43 0x14e2443c00f110d) (w 0x3c3c84539801e 0x186600786188f23 0x1eaa3b9c00f0ee5 0x3c28b47ab801e)) (q (w 0x3e600780f88a2f 0x19c247bc00f157d 0x3c4cf4671801e 0x2600780089207) (w 0x29a32ac00f0ca9 0x3c04540a7801e 0x14fe007853e8117 0xce2280c00f0a01))) (q (q (w 0x3c30e4339801e 0x1876084868c801f 0x1fe03f83470a59 0xc8a1a3c13d1155) (w 0x5d403442398472 0x1ae135806a80d3 0x5d617d88f514e1 0x197a191c4150cc1)) (q (w 0xd94454465f80b6 0x11ea455c65f004a 0xc8c50e801f070a 0x1adc47143858cbe) (w 0x6342ef8dc70d4a 0x33a42d187670176 0xc14315854f1a2a 0x13b4012802b070a)))) (q (q (q (w 0x28744558a2b06ca 0x317432f83230216 0x197c01580251362 0xc8e33e8ca6831b) (w 0x15440cf899b05dd 0xc1c01589b1042e 0x63402d8c23173a 0x234440e418d86ca)) (q (w 0x288c63143859062 0x2e740c6805b06ca 0x1fb223dc05b06ca 0x223a2efc89f0756) (w 0x201434d87d10fc6 0x26842ef8673054e 0x22a4478889f0032 0x211c1d683b3060e))) (q (q (w 0x31408a810b01da 0x26444fe818d0222 0x85c2b2899b1a12 0x11ec4798c230056) (w 0x20fa00cc36500b6 0x13b407188090fc6 0xeaa071c8470cfe 0x1cc5ab80e30ce6)) (q (w 0x22a400c89cf00ea 0x4541d683b3060e 0x26440c68111018a 0x266c684810b0fda) (w 0x308c01582170aca 0xd9402d847b11e6 0x151c48184128033 0x28ac27386770972)))))))) (q (q (q (q (q (q (q (w 0x15944cd80190cf6 0x22a461182171322 0xd9402d88f3075a 0x11ec08a810b0056) (w 0x661b2805b173a 0x20343f387ff1031 0x6361cb845481c7 0x12ea153c5310e65)) (q (w 0x7bc6574365882a 0x7be1a883270b2a 0xc9e19583751509 0xdd60d680551861) (w 0x214440285810f79 0x1c6c4c543ab909a 0x94c2a18c4c88f7 0x183c2be44ed83ca))) (q (q (w 0x1b722bec8c51572 0x211a2c0caf70126 0x7d432e45df89e2 0x15343a6465f85ae) (w 0x2bdc17480708d37 0x12940754071969e 0xcc03e40eb8546 0x1345a781630d6f)) (q (w 0x329c1f58521194e 0x16ac1d246dd8a42 0x1f4604e856c8ecf 0x3123f1c0c501d1) (w 0x24c63c80e1092e 0xc3c2bc898a81c3 0x1ffe0f28d7e8af3 0x15c64b866318fd)))) (q (q (q (w 0x2a343ff83690222 0xa3405182708cc7 0x2a2c36342718476 0x3f4344428d925e) (w 0x27e04f86868d8f 0x1ffe02383130741 0x223e42480ff1061 0xe74003832d0f61)) (q (w 0xcb607e84ad0736 0x25b21cec4c91181 0x12b66a686cf08fe 0x1b723d8c221194d) (w 0x67c13a46dd8452 0x13c40ab82fa913f 0x22a61af8b0c82af 0x29fa455cd210329))) (q (q (w 0xe6425a48e38172 0x1ef40b887ec920b 0xf430584f8920f 0x85c0e28da889f3) (w 0x33645ab460b842a 0xadc1688580922f 0x1a4c1b781cf13a6 0x20c40b1823b0b7a)) (q (w 0x277c00a8b570066 0x13403c4581994e 0x160440e80bb1226 0x13cc00a803302c6) (w 0x644908ca713be 0x16065ab810b122e 0xc1400a8af700ed 0xa41af8093012a))))) (q (q (q (q (w 0x215c27a80330fd6 0x329c5ab89df02c6 0x24c4af49178b02 0x246e0198589026e) (w 0x1e403b8337170a 0x362445e8305002a 0x58c019802906be 0x193c6538b5713be)) (q (w 0x2d5c2c089170216 0x159c05d8b0486bf 0xcdc489895f05da 0x24c1f881370682) (w 0x10cc1bf802319a2 0x19dc50e84bd081e 0xd942a984970a82 0x2d4c0b1867d0216))) (q (q (w 0x8e1af801909d6 0x4cc37f84351439 0x42c011816b0066 0xdc1af816309d6) (w 0x5c46eb87bc8047 0x58c3f6892b0faa 0x42c27589728217 0x1aca085c1630222)) (q (w 0xd06011817182c6 0x1a743fd80b902b1 0x8c08581630682 0x2342011c0230222) (w 0x238c3fd410b8a8e 0x11ac17d41598d3a 0x5660b881588683 0x1e403e81c70035)))) (q (q (q (w 0xd7e4a383048037 0x5c449489070fa9 0x20721f8c15902c6 0x58c68e867701ea) (w 0x240a07ac15907e2 0x4cc168860115b2 0x104421a8117040a 0x5940118163199a)) (q (w 0x1694481415981ea 0x45c10282d10c02 0x5940b18411086a 0xac07a8023005a) (w 0xfc44d88aac87e3 0x257c01a43f18056 0x4dc099826505da 0x594019816307e2))) (q (q (w 0xcc0ac804d01ea 0x59433b84f70cf6 0x33441f483ed01ea 0xc9201ac3e50d2a) (w 0x56605d84671362 0xbb4039825f01c1 0x162433b838d1a12 0x56466884f7012a)) (q (w 0x45c2c480250056 0x8c0b184f7012a 0x1a5466883e901ea 0x3d401b803507ca) (w 0x25c41838bf8806b 0x262c4808709013a 0x201444787bd008a 0x5ac33e88510046)))))) (q (q (q (q (q (w 0x38607a8035108a 0x244c23380e70649 0x125c070881d0176 0xd607a803502d6) (w 0x38617582e90339 0x11820acc24b109d 0x343463c42658822 0x213a039caf700e6)) (q (w 0x83c1a881af0802 0xe1c076802b096a 0x5406883ef0266 0x13403980770026) (w 0xcc42289df02c6 0x1782039cca716ae 0xb4408b866d0126 0x2a3c264838510ae))) (q (q (w 0x2d5c0b188f50c46 0x8c447884b1092 0x127424d846b100a 0x291a0d7c0f513be) (w 0x24c06e802515ee 0x277c0b181171542 0xbae6538b570066 0xbb633389d50411)) (q (w 0x1a440f587ab0121 0x1e7c16d81b704da 0x201c40e898b0dbe 0x215442681690ae2) (w 0x215c0388a468123 0x188c48084c90082 0x207404e80db01a6 0xbb41fc8a8f08d2)))) (q (q (q (w 0x6bc17582d10122 0x212c42488310766 0x21444028023111e 0x2d5c019884507d6) (w 0x229c24d846b194e 0x277c45e8387093a 0x562038c0f5006a 0x79451040918c76)) (q (w 0x1c4183824b109e 0x21244ef83b3117a 0x3d401a88450046 0x1b140d9827480e3) (w 0x16f412582510dae 0x8ec4bf861903da 0x27405d881d070a 0x8c447841b08c6))) (q (q (w 0xe1c04880f5100a 0xcdc192830506fe 0x20c44ef83b3060e 0xd401188451092) (w 0x2af2048c07101ea 0x82425a854d03ca 0x223c424898b0e52 0xfe407a88050046)) (q (w 0x34e048807108c2 0x169c42a85430661 0x7941a5839900e6 0x1ca43a78209096a) (w 0x34c4c585c71202 0x119c230809d07f2 0x8c4478849002e 0x211465383eb100a))))) (q (q (q (q (w 0x1c40488b43103a 0x182407a803513be 0x1c601180710122 0x102424287ab1489) (w 0x12cc27f8855013a 0x19d433c84311756 0x24bc34888490986 0x118c05d838480e7)) (q (w 0x20c44ef8bab07f2 0x8b45234091900a 0x132442b80e10026 0x4cc16880250122) (w 0x21244ef8163022e 0x2014011888f1096 0x3d46538b570066 0x244039898a8123))) (q (q (w 0x8c447884b1062 0x21144ea80f5100a 0x254249841f0606 0x1ce07a8b5713be) (w 0x110c168860f0a19 0x18a4208811710ae 0x2541f78073002e 0x1c418083030926)) (q (w 0x277c5ab88491096 0x3d40118163006a 0x2ddc1a940358766 0x1c62b884850f5e) (w 0x9d412681b312d1 0x177411882470a5a 0x197c03888550bfe 0x1da436b8a7309fe)))) (q (q (q (w 0x1ca4497893712ca 0x262c4ad85310b7a 0x27405d84c9103a 0x18a4208811f10ae) (w 0x20c45ab83910766 0x23c420f80c71092 0x8c447884b109a 0x22f417d8851100a)) (q (w 0x329c1f189df07ae 0x295a038c03501ea 0x54c40e82ef0346 0x27405d83070b4e) (w 0x1024227846308c2 0x4bc1a582d107f2 0x215c2648a7304ae 0x17c42488310ce6))) (q (q (w 0x2d5c4ef8095194e 0x2014011888f1096 0x262c39486910aa2 0x29ca039c0f5109a) (w 0x212442b8501158a 0x2c9c08b40919096 0xb442d481cf0122 0x20741c285d512fe)) (q (w 0x1cc42a81690ae2 0x14c44c587690e52 0x212c447885100e2 0xecc0118163100a) (w 0xf741f188310722 0x21345ab88f1012a 0x329c1eb88bd05f6 0x1c607a803513be))))))) (q (q (q (q (q (q (w 0x26dc0e787af1499 0x223c42688570f3e 0x9ec16888051062 0x303404a8117040a) (w 0x125c17d84e70cee 0xf640b5816710a2 0x1c41f083df07a6 0x8c0b183b3006a)) (q (w 0x14c230403581ea 0x3034038ca1f0636 0x59c24b80738a82 0x2460b1816b194e) (w 0x15040388c0d006d 0x34e07a803502c6 0x1cec1a589af0759 0x20140acc98b0e52))) (q (q (w 0x212441880350986 0x6be07a80d30046 0xb443c388d10c41 0x16a40f9866d0d16) (w 0x175430782890516 0x2bfc2b888c5100e 0x149442b867510a2 0x1e2c29384c9098a)) (q (w 0x207429881590ed2 0x2014425888f012e 0x8c4248831006a 0x3d4069884d10aa) (w 0xc418240d3835e 0xd4048849b0926 0x1ca069c0f501a6 0x277c0b280310d2a)))) (q (q (q (w 0x3d40b1809101a6 0x26dc4264073806a 0x1f82069c6110c7e 0x36ac261884917c2) (w 0x11ac06585411b5a 0x14c4394878b01a6 0x19f40b186111316 0x4cc27c80988197)) (q (w 0x1a5401e801b004a 0x5c2a0848f092a 0x211401180cb02b3 0xd433b87d510ae) (w 0x277c0b5816502c6 0x32e07a885500e6 0x940d7c6ff0265 0x5620dbc03d0036))) (q (q (w 0x58c01a80730046 0x3d44ef816b02ca 0x8162d488c082b3 0x11ac2a08ad90986) (w 0x1544298878b01a6 0x215c42a80cb02b2 0x3d40b189df0cee 0x1346c740cb806a)) (q (w 0x25c46be83a081a7 0x120c02287c482b3 0x2014129893902b2 0x34c424884510a2) (w 0xcf4384872912ca 0x18244c5895b060e 0x130c4a981291992 0x125c2a0867d0cee))))) (q (q (q (q (w 0xd407a802302c6 0x34e2a880cb00e6 0x2b62094c39d1095 0x215c09485a90aa2) (w 0x34c011884910aa 0xab4286884a82b3 0x213c2a287df0bee 0x18444ad89e70eb6)) (q (w 0x213442b815910aa 0x8c4248073108a 0x237a0acc0d31062 0x2ec42fb86150c26) (w 0xc2c5a1881d0476 0x16b42d78ab7060e 0x16542e3874f0a8a 0x212a123c54506a2))) (q (q (w 0x213c56c85a9117e 0x21242a88571048e 0x1d6c298876910aa 0x2114426895b13ce) (w 0x1cc06580d31062 0x1f2123c8510046 0xe3c174802915ee 0xd442ca85a91b0e)) (q (w 0x21240b1884f0a8a 0x2d5c653803d108a 0xf42e28ad8807b 0x91c24d88bd164e) (w 0x256c3ad81590cea 0x15440698b57109a 0x1cc01a80f50046 0x170433f403d8196)))) (q (q (q (w 0x34e1b0838f0b8a 0x34c427877b1009 0xcc4c58729117a 0xec48d40d3994e) (w 0x2cc40e28025033a 0xcf4074808100f2 0xfe40698467064a 0x5c01a81631432)) (q (w 0x211401188491062 0x26c03980cb0066 0xee07a8ca7007a 0x34e0688af70101) (w 0x17520acc0330126 0x170444288af072a 0xe3c26489010b52 0xd4442783051472))) (q (q (w 0xfe420884b5025e 0x1da44c587291092 0x2ab2123c8570a62 0x54070824701b6) (w 0x3b401280790026 0x564099813b04f6 0xec04e80bb103a 0x58c65388450066)) (q (w 0x5c07a809b006a 0x1cc065803d0046 0xec24b85408077 0x1cc065803d002e) (w 0xee01a802302c6 0x16244af802500f9 0x56201ec033022e 0x9448d407382c6)))))) (q (q (q (q (q (w 0x32e019808100f2 0xc94099807308cd 0xcc24e89af004a 0x2d5c33980cb002a) (w 0xec33d8ca713be 0x1ce07a8163006a 0xac1928b431851 0x1cc03e891b144e)) (q (w 0x12740658013002a 0x2d5c019867313be 0xd401d867b194e 0x3252039c0f502c6) (w 0x10c4009843d01b2 0x49c0188ab1060a 0x2d5c01180731822 0x19ec4ef849d194e))) (q (q (w 0x19e407a8163006a 0x1e2a018c03b0ce6 0x17ac2b7863f0a62 0x184433f822908d6) (w 0xda01dc85510ae 0x58c2a0801702da 0xbec01a80f50046 0xcec37040738062)) (q (w 0x2ec5a1829f04ba 0x16a419a85d481b3 0x12cc1a68cff091a 0x73c394876907fe) (w 0x262c298812f0c46 0x18dc06c881d12fe 0x31c33f885115da 0x130c42288491062)))) (q (q (q (w 0x111400b863d164e 0x2014011888f16ae 0xbec039884b01ea 0x2fa40a940d98062) (w 0x4bc023869107f2 0x201442a85171316 0x19e406c41279096 0x5c402888f024e)) (q (w 0x211401188490986 0x3d401882fb00e6 0x97c070803c81b3 0x106c04a80e5022e) (w 0x58c05d8b9708c6 0x329c5ab80350046 0xf606c80f500e6 0x941c78665026d))) (q (q (w 0x34403c80cb0052 0x25420d830508c6 0x2d5c019803502c6 0x36407a8073194e) (w 0x32e01880230c7a 0x45c07682d111a1 0xf440e80cb0266 0xcc418802302c6)) (q (w 0x3d40398ca716ae 0x2974132403d81b2 0xe3c11485c88197 0x97c07280cb060a) (w 0x7f4070819d04ce 0x1f44518013002a 0x45c012802b00f2 0xd40b181330fd6))))) (q (q (q (q (w 0x2d5c01980310046 0x36407a8073194e 0x58c069403d807a 0x24c6538033006a) (w 0x3d40398b57007a 0x2040e280e88197 0x1e4c03e40818026 0x3840ce895f0406)) (q (w 0x119c18f83050102 0xc401a81630196 0x24c06c8ca70066 0x1cc5ab803d012a) (w 0x8046c3408181ea 0x4c00a819d060a 0x2a84012807900fa 0xf404980950102))) (q (q (w 0x2d5c653803301b2 0xd407a816300e6 0x4ec01287c6807b 0x329c5ab81631542) (w 0xe2401d8ca68103 0x126c5938493060a 0x5c24b849d16ae 0xd40408bb707ee)) (q (w 0xcc011849b0062 0xf424b8ca716ae 0x134653408181ea 0x32e07a803d092e) (w 0x1fac1c782290b95 0x2d5c0198017068a 0x16a409440d1994e 0x215c068803b01a7)))) (q (q (q (w 0x36c06e81fd01c2 0x272c03c807d0026 0x215401980810196 0x2d5c6538849060a) (w 0x125c249849b093a 0x3d40118163007a 0x6da011c031006a 0x1a54247849505ea)) (q (w 0x277c0b2816b00e6 0x58c07a80350046 0x1ee40148d8e8047 0xd9430184f3002a) (w 0x2d5c4ef8163021a 0x4da018c023194e 0x4243768033002e 0x2d5a01ac02302c6))) (q (q (w 0x2b2a01dcca706de 0xb7c0ce803b0052 0x329c018803505c6 0x8c5ab810903ce) (w 0xd9c3a98632806b 0x28ec098801705c6 0x79c01a80950c52 0x42401889df02c6)) (q (w 0x329c5ab80330046 0x329c084836e806b 0x4c201dcb570046 0x8a01ec09305be) (w 0x254549407383c2 0x1dc1b581c511e2 0x13a03bc01300f2 0xe400b80951452))))))))) (q (q (q (q (q (q (q (q (w 0x67417181370262 0x1cc01d802900ee 0x4240198035007a 0x277c01181630062) (w 0xb32018cca716ae 0x8c171810903ba 0xb34011403596ae 0xee11683e68073)) (q (w 0x22a451a80d31091 0xec428823f109e 0x126c24e88bd10aa 0x4c084803102c6) (w 0x329c4ef8035033a 0x8c173885705a2 0x924018403b96ae 0xc60118b570212))) (q (q (w 0x67401880bb172d 0x58c4ef8ca7006a 0x42401e80390076 0x58c01189df16ae) (w 0x329c019802303c2 0x130c3f7403196ae 0x123c17a81ae806b 0x10d466840398066)) (q (w 0x8e201dc5410266 0x303427584f700e2 0x60c427403b8076 0x5c2a8884d0b4e) (w 0x1040148027108a 0x30345308071063e 0x212423084c30a6a 0xcc01c803b1346)))) (q (q (q (w 0x5ac01181630212 0xf601880c702ca 0x15041f080e71491 0xe401d8ccd007a) (w 0x5940b581090066 0xc40118163018e 0x150404a8cd08073 0x9c124403d8b12)) (q (w 0x540388079002e 0x2ec01e8535181a 0xcc01d89a308c6 0x125c01181630212) (w 0x81430040158062 0x213c0f38d130492 0x215442886111022 0x215c011867b0cfa))) (q (q (w 0x26c40283470cee 0xc401c87d5002a 0x16a467f40278986 0x212426984b31182) (w 0x204201dc249022a 0x79c42789030242 0x1ca44b281c90076 0x2154308898b12b6)) (q (w 0x19a433d8851108a 0xd1c3f680270cfa 0x19dc42b80150136 0x1f5424b88050046) (w 0x2c8a00ac0310072 0xd94424898b0e12 0x11442785a1130e 0x215442887bd078a))))) (q (q (q (q (w 0x78416682d10cf6 0x201433e8677108a 0x540b381090062 0x270c23040278046) (w 0x263201dc2cf1686 0x279c3a7833112f2 0xc1c1cf87030e0a 0x9c68985430076)) (q (w 0x19ec42a82cf0462 0xf140228109092e 0x21140f088510f7a 0xe43ea867710ae) (w 0x59c01888050cfa 0x213a013c023002a 0x9ec09987af0322 0x14d44268095136e))) (q (q (w 0x24417d84e70766 0x19dc4288857004e 0x540b3867d0212 0x58c01c87d5092e) (w 0x8c0a480310046 0x8e137801a802b 0x8c0bd88a7052d 0xcc025817b08b6)) (q (w 0x11a2011c5690172 0x1972013c4671922 0x175c0ca852703e2 0x2ddc5f786f10baa) (w 0x194406640318c36 0xa2431f80310796 0x25943b4878b0516 0x11d44ad85311036)))) (q (q (q (w 0x1dd45bf812e8063 0xb5434381d48073 0x2bc054897f11a2 0x12b201dcd7901e2) (w 0x14c4399862d145a 0x12e2568774807b 0x1b6c16b85b905f9 0x302a027c29512d2)) (q (w 0x17e2027c04f04a2 0x1c61fe861708da 0x231a039c00504e9 0x11c604407781da) (w 0x1400382f080f3 0x20611d827480fb 0x246055844b0ec5 0x24e44780431091))) (q (q (w 0x632042c0851095 0x1a844c585030e36 0x117417187d88177 0x2114461884c8197) (w 0x1a24373833281a3 0xc9c35040d393d6 0x1dd428180070a0a 0x20fc4c5871b08a6)) (q (w 0x100c2648bd481b3 0x3760cf827281b7 0xcac00586e5051d 0x1414350871b0a32) (w 0x1c3c3ce400b9316 0x1c1c3d684d50776 0x1d6428286a1129e 0x5cc55c40e18b8e)))))) (q (q (q (q (q (w 0x253c38387ad0776 0x1d6428286a10162 0x3d618788c30b8e 0x1afa093c5330fc9) (w 0x21d2098c1a50d0e 0xa2c09841339172 0x1b5c11d8af504ea 0x253c0a341378b7a)) (q (w 0x191446a8c728277 0x2cc04041478ade 0x200c55587cc8103 0x26520acc00b001e) (w 0x11c29b416d8446 0xf043d68b751942 0x1a820b9c3f5061e 0x1ac40a841838796))) (q (q (w 0x20943f88158831b 0x1bdc007813282b3 0x262c34881590166 0x1bdc3c6400f908e) (w 0x64623a842a82b3 0x13240d7c7151799 0x7161e08796836f 0x1dd20e4c18f12ed)) (q (w 0x2c2407141d58166 0x776059881c81c7 0x79e448808b10cd 0x7c63df83950965) (w 0x53c04e804104b1 0x8164c586910eea 0x20ba116cd4d0a45 0x7c43e184c9051a)))) (q (q (q (w 0x262c348814f0eea 0x19d444782399096 0x2124052895b1332 0xb740fa81b0847f) (w 0xd3433a88570252 0x100c07f877b096a 0x211c424883110aa 0x174c2aa823f002a)) (q (w 0x4a64ad8999126e 0x6c6094867502a9 0x7e45ee87f30ed5 0x132438f88411076) (w 0x3fc07e8dc5145a 0x81411c40fd8266 0x266409481b101fa 0x19d44c5892f12b6))) (q (q (w 0x29cc1ca84a281fb 0x207405989011096 0x21544ad899901fe 0x1e7a094c015108e) (w 0x39c0944133839e 0x3f4418867510ae 0x211a07ec67d1092 0x4a604e80b3068a)) (q (w 0x21120d8c341108d 0x257428941f581fa 0x2f1c26483f90766 0xbec235884b0bd2) (w 0x20c433e885701fe 0x212a0fac1f50cea 0x207442b8855036e 0x39c42386750cfa))))) (q (q (q (q (w 0x51a0dbc1f51062 0x32045d3846b033e 0x6dc424414785f6 0x4f41ba8322836f) (w 0x7d607e81b7108a 0xea402083070209 0x1c94179834b075a 0x100c447883110aa)) (q (w 0x3f442283e31092 0x2074059813d0646 0x6dc00a884703ea 0x8a4115808e820b) (w 0x58c3a9808f80aa 0x7d404d867507c6 0xc8c07e8845020a 0x23a07ec1b7027a))) (q (q (w 0x3fc102408f87c6 0x6de6a68684820b 0xf601e84850d9d 0x118c20d8435022d) (w 0xbec4234117830a 0x45a0c2c46b08ea 0x125c31e8547181a 0x1f54423884b0cee)) (q (w 0x29b4059803d05a2 0x1ac404e881d070a 0x16f431682050a3e 0x223c424813d108a) (w 0x1040ab403d9062 0xe442aa800f0686 0x41440e82710faa 0xf4418888f1092)))) (q (q (q (w 0x2cc2068846801f 0x20741a1862d0082 0x212401e800f014a 0x11d419c400f9062) (w 0xf600a88471096 0xf433b865510ad 0x211c052881d0166 0x20c442a800f002a)) (q (w 0x177a007c849111e 0x18b4020809d0166 0x1c44325403d8686 0x213c344820919ba) (w 0x11c09480a90166 0x262c1a1862d0e52 0x3c42280e7103a 0x416418888f1092))) (q (q (w 0x414073803d1039 0xa9201ec8491062 0xac01980c11ab6 0x8544d8825915ee) (w 0x58c6538055035a 0x15346734033802a 0x2bac22a40c1801e 0x13fc26282c50282)) (q (w 0x1ccc1e084750552 0x1c6c39482a10a62 0x211c2de86b11316 0x15244b34105802a) (w 0x1a2433b874910ae 0x8241a886cb008e 0x414425841d109e 0x1c6c394875b0542))))))) (q (q (q (q (q (q (w 0x16f44c5895b0d62 0x21240078555108a 0x215407e8851111e 0x41601e8015108e) (w 0x163402088fd11c9 0x30408241179202 0x254261827a8183 0xec41d988f109fe)) (q (w 0x24042c68041075e 0x11d4073881d0166 0x58c4ef8ca71096 0x4f429887330136) (w 0x215a094c015108e 0x19dc03180610ffa 0x29943ea40638f7a 0x18c484806d060e))) (q (q (w 0x207405989010082 0x262c38d812901ce 0x214408280c1109e 0x211c04d888f10aa) (w 0x3c01e8163002a 0x13f2007c13d01fa 0x1c2a01ec3b509b2 0x126c18f846107f2)) (q (w 0x184404187ed09e6 0x207411d867510ae 0x2d4c3f640639062 0x19d442b808300db) (w 0x8ec42a800f00c6 0x362031c831103a 0x18c42384750166 0x4f4052881d010a)))) (q (q (q (w 0x2ea031c84b10aa 0x211c23a80e703ba 0x2154007806306ba 0x1b2031c8451096) (w 0x1a44052881d0076 0x3c3df898b0986 0x212c57688310b1e 0x221c423403b80c6)) (q (w 0xec2a680e70d06 0x212c007806315da 0x2eb201dc00f0032 0x13ac274891f0a8e) (w 0x18e29084a90986 0x215c4f783f91439 0x1e6c3bc80630cee 0x3c01d83790b8e))) (q (q (w 0x20c440e823b10aa 0x153445b403b814a 0xee007803b00db 0x2d4a036c06d001d) (w 0x101c09b408389d6 0x2cc3a28ca50622 0x1c6c052881d010b 0x20c42aa88451316)) (q (w 0x54423884b08ea 0x3c00c803b10aa 0x20c01b406d80da 0x1b4007803b027a) (w 0xdec5ca87ac8077 0x1bd423f892680db 0x22041c03d1516 0x34ac3208c73036a))))) (q (q (q (q (w 0x184439180830d82 0x20741b980098476 0x1e6c2e386d3014a 0x211429887330f16) (w 0xec4188855109e 0x353429540c18aaa 0x1b406cc4e312da 0x214441983f508fe)) (q (w 0x29440e80090182 0x3c25485551516 0x213c42a88310aa6 0x1da439988451096) (w 0x1a44298879b0f16 0x171c369898b0e12 0x1c6c04240098076 0x1b600a88471316))) (q (q (w 0x11d403680a51039 0x21140048015108e 0x155441888551096 0xce0198b568013) (w 0x1a8445e83b31411 0xbec0a3846b1636 0xecc2c68d3080db 0x211c44384750932)) (q (w 0x3c2de86b100da 0x20c4004803b0aa6 0x29440e884b10aa 0x21633a808e80db) (w 0x58c5ab8ca7014a 0xec004813d00da 0x1634624808080db 0x11d436b80a5103a)))) (q (q (q (w 0x1b40e188470b7a 0x2441888551096 0xd92004c03b0aa6 0x14143ba84c301da) (w 0x10542358a71013a 0x2bc0a8406d85f6 0x11d403b8774811f 0x1dd2052c0b300ef)) (q (w 0x1a2203cc50300f2 0x30603c80af0152 0xfd423f8b5901b1 0x215c33a88511066) (w 0x1a0c2a180c10106 0x207442788310952 0x256c3ad898b0d22 0x14c439988451516))) (q (q (w 0x11d405980ba81fb 0x211440e80fd108e 0x67c15a82748177 0x15ac2a186cb087e) (w 0x160c3038393072e 0x130c27984ef09fe 0x171c36985310e66 0x1c6c65283f90166)) (q (w 0x3f63a283071316 0x19d407e88ed0db9 0x2d5c422884f1062 0x211c23a881d194e) (w 0x4f407380bb002a 0x212c007803b0012 0x130c50e40fd90aa 0x3f44288623020b)))))) (q (q (q (q (q (w 0x211c23a8ca507f2 0x262c38d80bb002a 0x21540078009108a 0x39c40e884b0076) (w 0x1b405288468177 0x207442588550012 0x29600780bb01ce 0x166a042c1630109)) (q (w 0x165416185f10b52 0xd2c0208543063a 0x3b425c8901022e 0x213c007831509ea) (w 0xfe44ad875b0166 0x2144c5871b194a 0x212c00a884708ea 0x2d5c653881d10aa))) (q (q (w 0x2407380bb014a 0x195a07ec13d0076 0xcbc31c87231156 0x3f442b85ab0062) (w 0xa2c144808510a2 0x1c6c65283f900fe 0x262c3a287690f36 0x213c41880090a62)) (q (w 0x329c5ab80bb0076 0x21544258475027a 0x29400a88470166 0x19f4004c0e7103a) (w 0x1fe24b87948063 0x21640e848705f1 0x17641b88279043d 0x1cbc1db86cd09c2)))) (q (q (q (w 0x2961458d2b0d6a 0x2b5404e846b15a1 0xfe40528af50a12 0x27bc16982d70846) (w 0x240c2d58b2f188a 0x12a411d867710ae 0x20c40048521001e 0x2074422884f10aa)) (q (w 0x1c24298879b0ed2 0x171c3bc86d31316 0x39c01d85bd0d26 0x211a052c03110a2) (w 0x1bdc261860f03ee 0x151c0788c010e4e 0x215c2d588310fda 0x1d242a4889c8177))) (q (q (w 0x2143ba8079056a 0x26fa042c81d090e 0x3b43a484bd0a92 0x211a07ec77500f2) (w 0x3f404e80b300fe 0x215c05d84eb010a 0xc442880a50cee 0x1e6c34886930eb6)) (q (w 0x14c44c585bd12b6 0x20c44278845103a 0x2401d800f0aaa 0x15418e403181ce) (w 0x3c00c803080ff 0x1415889008063 0x1af41b881a50b32 0x1cbc040868509c2))))) (q (q (q (q (w 0x34ac369828b0846 0x14b4408870b0ebe 0x16ac16982d70b8e 0x8ec08c861110e6) (w 0xdc42b88511206 0x19f44188855109e 0x12a42aa813d0cee 0x24290803b001e)) (q (w 0x207400a88470166 0x34da042c0e70062 0x25c434289010622 0x1ef40dc821b008a) (w 0xecc66887af142a 0x21cc383868f0166 0x12e42a189be808b 0x329418383f917b6))) (q (q (w 0x2112052c46b0e8a 0x6442788ed008a 0x1e6c48880a50a82 0x262c298875f0e36) (w 0x215c42885ab10e6 0x19dc4188855109e 0x21404d84eb0cfa 0x58c00a8847103a)) (q (w 0xec00480e70062 0x21d2004c13d001e 0xfe40a5400f91a6 0x2ac1b88a7a8063) (w 0x11600180430e86 0xfd4545847f16a9 0x295a042c3c11066 0xe441d8834b11b2)))) (q (q (q (w 0x12143b240a58082 0x13243b9853308fe 0x165a05dc5310f36 0x349207ec1d10b66) (w 0x16b42ea41179506 0x6dc149411986ee 0x19c415881ed0eea 0x9442e3874f0376)) (q (w 0x3b425e888e8253 0x654050809e826f 0x4a415881ed0eea 0x171c3a781bb0ce2) (w 0xd0c424409f84a2 0x2861d789450082 0x1a842ea837b1a81 0x2841d988870f7e))) (q (q (w 0xcc42ac8307001a 0x213442a88510ae2 0x171c3a785310ed2 0x33ca094c8451096) (w 0x51e076888f00aa 0x212444785f3057d 0x167c1a58363039e 0x262c39488310b3a)) (q (w 0x26ec351814e8297 0x2843de8307028e 0x336c2ea83b3079e 0x2114094814b0b52) (w 0x20c42a8884b010a 0x213442a88510ae2 0x1a4429887690e66 0xdcc2e3874f1316)))))))) (q (q (q (q (q (w 0x215c33b858f0012 0x2ecc01881368143 0x223c07887ed09ea 0x171c3bc883101da) (w 0x2072018c95b0eb6 0x2a2c2568137807e 0x51e2988733108a 0xa3c52b84851275)) (q (w 0x1ccc46c873b0d02 0x2f4c4c587290a62 0x46441881470722 0x1da44ad875b109e) (w 0x156400683070a62 0x1d3c426857112f6 0x2072006c0410b8e 0x2a2c01f847f01b2))) (q (q (w 0x20c4422883307ea 0x1ccc00688490032 0x1da44ad875b0232 0x21442b883310a62) (w 0x1dd42e3874f109a 0x25ec4278031029e 0x330c4c5869110ae 0x215442b83730142)) (q (w 0xd425d400d8012 0x1ecc2fb83f9055e 0x3b42e387790c22 0xabc50784ba8063) (w 0x184446086590986 0x25c40e403581da 0x36604180c10143 0xd42d4814b108a)))) (q (q (q (w 0x215441885510062 0x14c43cd8733001a 0xc600485c70ef2 0x20c42fb823b026d) (w 0x4662e387790c22 0x20742ad83071685 0x1f540ca8d2b0366 0x12244238d211a4a)) (q (w 0x18fc2358475090a 0x135416b85770c82 0x230432c891109b2 0x1e6c3c586111062) (w 0x4de2e3874f0a62 0xafc041823d0d11 0x167c0a581cf108a 0xc08c81370b52))) (q (q (w 0x21240188775029e 0x213441885510176 0x1ccc42a800d0c22 0x244c586910a62) (w 0xc666285d30b1e 0x1bd469581691039 0x2ddc23f84850b6e 0x14542b88769026e)) (q (w 0x21440e685310f16 0x343088009109a 0x12dc14940bb90aa 0x1f5411d8237123a) (w 0x16dc1fc820713de 0x1fb401a84bb0b6a 0x3b444780f100c6 0x1e2c3b486111062))))) (q (q (q (q (w 0x171c3bc85310f36 0x2b4201ac84b08d6 0x106c3de8789008a 0x3940748095127e) (w 0x21243d387ed123a 0x1ca4298879b1062 0x53c42585bd0d26 0x1dd404e898b0d22)) (q (w 0x1dd406487d5116e 0x11ac14380bb006a 0xc442881cd0a2a 0x184442685510b1e) (w 0x14c43c58855001a 0xe8c3cc40318012 0x215400686110062 0x27a01ac0091062))) (q (q (w 0x214448185150b56 0xc44bd884f006a 0x213441885310f16 0x34308864f0012) (w 0xcb41fa400d90aa 0x22a01ac3c10063 0x2412022c5790286 0x10450c84ed07f2)) (q (w 0x171c3a7898b0e52 0x27e579840a80c7 0x1dd404e84151431 0x3260598b488177) (w 0x3961fa84c311cd 0x171c3a7830f09d9 0x262c348814f0082 0x12d4266809e8233)))) (q (q (q (w 0x1ca41a88cdd11b2 0x262c348814f0006 0x11ac01c409f8eea 0xc1209bc4c90a66) (w 0x47c18d89f5119a 0x9040d3819c823f 0x7c20a1c2810506 0x21141a1898b0e52)) (q (w 0x48c5da8730828f 0x47c3ea41578992 0x55c04e80a3004e 0x6bc42340d781ae) (w 0x51c01f881d01ae 0x223c42488310992 0x2442a8373198a 0x1ae414740d7801a))) (q (q (w 0x11ac242854b0072 0x6442158129108e 0x2154418800d010a 0x163c4478849109a) (w 0x14c43b4873310a2 0xe6425800901ae 0xfd4242847f06a5 0xe4264853314e6)) (w 0x223c42a884b1006 0x1ccc42488510b1e 0x35c4c587290a62 0x73)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,26642366470),(4,136354945515551),(5,284757040223115862520848039968),(6,1116994969887047711),(7,70730425570698803507068954),(8,138546586230899),(10,1761313),(11,995415378846400626),(12,1794255),(13,62871522038249713900306572),(17,977399327310979217),(19,968387732626915470),(24,479173070185657849880731579897403242962971),(25,8523404682182079528993),(26,58492806419147686753018991133784793115),(27,102265185861665),(28,74962071794747828101971999),(29,1117021915707818015),(30,12987070831176561827872),(31,126456119107681),(33,517964540790104090),(34,2312449737668424247289652399300635),(37,20106541055307373028807192243696033818),(39,63140865398117378243453527212329074712),(41,14161666199),(46,309519165923789312967666040849),(49,343043676594168738396839261946002574360591),(52,1062186709440144928164131512334),(53,9298199462871707344928),(54,571994494771501847447356047391),(55,15772475575),(56,37783175050991113221849110),(57,11437229051168694591495),(58,113810259271825),(59,66193153172863779785138198),(60,15089792469102716248086),(61,10671595673),(62,517972787932028935),(63,1040451924674601105),(64,93695994163116321102151711),(65,123323420671536547729367072),(66,61151627521332319459823603763085172768),(69,282281462117727569246406565910),(71,10551785325735635435527),(72,1012735900725291188677219966999),(73,8043618148896148742175),(75,136354878382177),(77,86871888511009),(79,2535583483127539239161829783756826),(80,136354877677622),(82,512567021449669911599103729670),(83,11437526309087280939033),(93,569518614692926583293568344090),(96,15089792469104259760159),(100,846787560677709626745616261151),(101,842265499832369266),(102,544988887400505424),(103,1135043461982617789),(104,1035941169899167766),(105,3991988576910657747944928656694335169007599622),(106,129205166882958),(108,58491062421608205489719491622196215839),(109,2535585955985303265378411156332566),(110,1396207697464320022),(111,1080993118688862322),(112,2535583480105187805648709883576352),(113,5111761499046524597998770563842078),(114,7139990078500473355283763900833824),(115,1892535),(117,75263159303789047847223432),(119,123623216840921568749264910),(122,284757342454557254828966543391),(123,119857236893723),(124,4243165518152532975645),(126,13356005718149585920045),(128,114363102126230),(130,14698561629),(133,76169189527141825707958298),(137,8634112174271494742030),(139,1010270297844469834767580012637),(140,623992807992155153797778497562),(141,76171182126839191989338268),(145,309514329630138465305336471574),(146,579423646275164631311231213582),(147,76167934882819243250024472),(149,67707446519986385519370257),(151,50583642456090),(152,459389154841739270),(153,94012271190042),(154,9298140911124588765262),(155,64984374927203939310100506),(157,15533140412437671641110),(161,828762948294066290),(162,102816619053134),(163,510060616031313097582314774554),(164,1532063),(165,584378731273462517918283358239),(166,1288047087694594070),(167,1288047087694594062),(168,1288047087694561294),(169,1288046537603203086),(170,138554237575282),(171,4198810400709563766922617561538582),(172,470998320466051795553780915749505871372314),(176,851248505401106459),(178,86871888822305),(179,86871888756769),(181,86871620321313),(182,1085493966584332461),(184,10671595553),(185,32156849903345165088018794460717100769637703090207),(186,8523377664983972364403),(187,7708211984171665776226566818062434),(193,508960090112991264),(194,1040445321497026649),(197,1013423727491358865),(198,1950076232918024206),(200,307045703955184262902547406880),(204,129208052793503),(205,37782326473739374294351901),(213,111834272426527470155358258),(216,127007485272150),(222,127006882013353),(225,74962256293718162583183475),(226,34156102471269142070222927),(228,4543715363933145492492729298616464),(229,65289373677479522341126288),(230,544999334170386520),(234,391843406298734618),(236,13892976813),(237,1058472368484516013),(238,100061396852759),(239,1053968764427460658),(241,1121520566727778418),(243,41210733333608800110643659473311490070),(247,896300930824261719805153918982),(252,12987052816778924843040),(253,1085487917256876177),(270,139103993348269),(278,2170458016069233113461031004528663),(281,87971601793169),(289,102816485367922),(290,102816619585650),(292,842273197286178931),(293,481935193277063238),(295,921139219441970303187357958226),(297,16913359074),(301,896306371617738378730550288463),(304,255044967901613269402349912070),(305,1135036313881682090),(308,75264635128894884081279129),(313,1396146674501730326),(314,1396146124410372118),(315,1504317188130594886),(322,1121499123901980838),(328,856725236946700783730016108570),(333,12618523262569463603279),(336,856757880895007686586643243027),(339,353),(340,12986944727089064566861),(345,102815948292238),(347,1414163272303001642),(348,1414163272303001626),(349,940939013525403961419945697309),(350,1040455773099507878),(352,36574286124867380379582496),(364,309521584070576445756839034909),(366,4612231017210795745367),(375,1053968764359983142),(376,517972787932479526),(377,12765664862997775466522),(379,10551947470165694996494),(381,127008090284239),(395,7261360160768925175141195976376392),(396,9187460451637516640371),(408,13208949747138566045766),(417,409860003831472142),(418,1058472920454709362),(420,15772024991),(426,8302025738900263403673),(427,12987016787981905428497),(429,1121523315238363340),(431,968390482211733654),(434,990912328974418034),(438,123155504037921),(444,3383355),(446,1139531114798792861),(448,9298212941231439978587),(449,842273747646120104),(453,136899802136609),(454,1417361),(461,1504246261309063238),(462,4612231017211466883163),(466,486447589735653418),(467,15771943054),(469,100954161410891702050938959),(475,1837530776011939919),(476,1974392),(478,12986944724889504055321),(479,1017933926738837618),(484,102816753819818),(486,87421711761553),(488,29017319088589939268976656),(490,138548934877277),(493,111613048217770),(505,1080987069898670224),(506,12987016787981905813536),(512,1062978720179241074),(521,120410819158130),(522,120410953375858),(523,15772434657),(524,986405979695562867),(525,119860996235379),(528,76170591763471540606828700),(530,1139513521673158810),(532,1080977166776893528),(533,307045703955184262902547415072),(534,12765583798204147130397),(535,1121524412870746278),(539,1585320401054597152),(540,124259378307186),(541,7600878292668978028559),(543,58830449360938),(544,118211460325558),(545,73752592536779443454320793),(552,224852208459799),(554,1540279456911376406),(555,1540278906820018198),(556,708172734500929640585205383199),(562,61484056442545548688442607980019204146),(568,1117024664420090039),(573,343),(576,139100435972153),(581,129206509109407),(582,36271058496239748084465688),(588,10551929453568162258958),(594,136903761952921),(595,8855419053355559501905),(598,20106541055307373028807192243696033815),(599,471006293541859169428238257925715126272006),(600,12765664863547799822362),(601,1558296054712582170),(602,1558295504352788506),(607,986403780672307293),(615,100065759387671),(619,1837521980522823709),(621,37782510941182860168790047),(623,136905640812658),(630,13209003793084282888262),(632,1040449725315334286),(637,132501889867921),(638,1585320401323032608),(639,1585320401323098192),(641,17594266599438),(642,53332488683552),(643,12987588814957059964960),(647,12618009843415447429145),(648,8276050094276458852959615953002572),(649,29319845686869884500394006),(653,56831271426894235342291427456484769871),(654,1035891143395065898),(657,117269752542751101043810383),(662,30790016974870),(663,544983387359035417),(664,413),(665,563003285842886688),(668,927794855726546961),(669,3023159),(670,15839617200),(671,8634058128876406464538),(675,138550948626493),(678,129208120270962),(680,15436898419),(681,15705333875),(687,136904701427881),(689,8302021240248908120221),(694,103367400792108542871592982),(697,234214121611264016),(700,463918595677175822),(701,134155586650226),(702,62480652945560966867165760774480781391),(703,36271648864101102147436584),(706,1121523315976626377),(709,11811479567),(710,8523328116583991533599),(713,10671595670),(733,104576695600647841765367834),(734,432),(735,16175161551),(737,14698373298),(739,420),(742,1080994218401956011),(743,1099002568590942322),(750,134154512908402),(753,134705409581170),(754,12618117929806504124441),(755,124808731189362),(758,4612167953620597448730),(759,856717076402198422209696505882),(760,139104664330354),(762,16175161499),(766,134704335839346),(767,136905641074802),(768,129757607059571),(769,986406529451376754),(770,1017928977057505394),(771,9298276030116244635762),(772,8043753311868605218931),(773,101716906524814),(774,1017933376915914866),(782,842273747042017394),(783,36272091640008665385730100),(784,931043344219167655751412547668),(786,1139547610090455154),(787,1058473471284658290),(789,124259646742642),(790,409860003831472150),(791,129207314825403),(792,124259109585010),(801,13892706320),(809,986407080079966322),(810,37783175023969513712836634),(813,9003029041347177382002),(816,117661637206171),(817,131957167710367),(821,130307833176253),(823,16980074653),(824,517973337956999210),(832,26105495558),(833,8338914727845095194738),(834,213308745809960),(836,27447672838),(838,842273747041992818),(839,3481969),(840,3514655),(841,3547451),(843,34457559077345613054541847),(845,8671010161618616500338),(846,123155772538913),(847,1032495794575179479080858001434),(848,53332220182560),(849,3288653839),(850,72543814313632103021019278),(851,29319698112917294823981070),(852,986375740105891990),(853,1017933926738862194),(855,129204227285134),(856,3547423),(857,10738720925),(859,7674638256169058181262),(861,103366957998188231465033759),(864,3350823),(865,3186987),(867,1842022277454192646),(868,3350827),(872,940939013525543582905609707579),(873,3449143),(874,70730646877534465519370282),(875,3547447),(876,86446866914381592246091807),(879,32989308665882),(880,837770147146154099),(881,6899906535768945041562),(884,27506272499040244306853919),(885,123705729695889),(887,3285347),(889,136355885244595),(890,224306009833544),(891,10551929453568162258970),(892,3579078221850168524829),(893,72544072590571531473723507),(894,1121520564580032626),(896,47834259308566),(899,3481935),(900,3514703),(902,3357699280217553043462),(905,102816552271987),(907,284755528881373903497283764246),(908,108203325485551235583762470),(909,3514711),(910,6287836686234260446678971253514258),(912,3383643),(915,563013732679901244),(916,3514715),(917,9298276030114096889970),(918,6774587279018832520536411041497158),(923,126458200187035),(924,13892927654),(926,846779546565165170),(928,1121511768487010418),(930,396364600662482975),(933,12987016787981637378080),(934,1017928976990388338),(935,3449191),(936,3481959),(938,297137346941367964621597106216),(939,103366643761295),(940,424),(941,3416427),(942,8634098664021563957402),(943,3481963),(944,113812741693455),(945,123624987840968476690931730),(947,4612194984015260409898),(950,119311374598343),(951,1824024375511933004),(952,12684992654),(953,563003285842821152),(954,17594266632214),(955,2072688),(956,3449203),(958,16174629009),(959,8338770595064497520754),(962,7626493056676983223126425174900808),(967,4243215057748501389391),(968,4612203994514123972650),(970,986407080079573106),(971,3948067152569081397327),(972,8634112154473709068347),(976,10551947455322220896270),(977,4169428079254035374094),(978,571996609764109550677930729494),(980,7018337710537631101633530939990094),(981,10551893411576601034759),(982,1504253408134668358),(983,563012083009781840),(984,1008903634921177121),(986,119857237205085),(991,53332488618016),(992,68727262249052),(993,9298276029017134923869),(996,986406526230118514),(997,9298140884736309698590),(998,1837521980254511180),(999,126458200178759),(1000,103368729011731642826022991),(1003,16174735529),(1005,8043600154838469697559),(1009,534854781291855223646099546248),(1020,4612194984014454849553),(1021,123155772473377),(1022,563012083009585200),(1023,12322888955435275247623),(1025,436899196801646618),(1027,544997684231733304),(1028,963870386419859479),(1032,563013732679901276),(1034,70730646661362233630933022),(1037,66527433523256),(1040,1121520564311597170),(1043,846820507706706249576388157522),(1049,508960090113040416),(1052,8634112156672665083962),(1065,1121530463204606041),(1073,940910601039015841510602686524),(1074,7505070978810781986970028349177906),(1077,59487983428382150590640564383324520527),(1078,1117015867252736089),(1080,9298212975317508284491),(1081,3473467),(1091,1117015858729320480),(1095,119859249930267),(1103,1396207697397170198),(1104,824257149509230734),(1106,12322934001327489499206),(1110,8302003222002040750194),(1112,9150666047626010296409),(1113,968374537346556018),(1114,139100906021032),(1115,15772434651),(1117,1135026959375073312),(1119,13577312604388730871887),(1120,563016481593196636),(1121,463919145969901590),(1123,66194370657973198062354454),(1124,74962256262181963698995232),(1125,581901340000777810079152406642),(1127,871584749913088801011032358944),(1128,517946946456313882),(1131,8486484176836486152307),(1132,409868250168680467),(1133,4612194978516896579613),(1134,120410953089138),(1135,3099395317540793450536),(1136,126457730261174),(1139,1058466873409724530),(1140,436897547735752736),(1141,4612194984015663063088),(1143,544988887064903712),(1144,116562259992721),(1145,1035945575932575886),(1146,119861331779699),(1147,563012083009683516),(1148,986406526565662834),(1149,1080993114729283750),(1151,12987192428367037726752),(1152,247715023680618510),(1153,9298276037814301646908),(1157,123705729663121),(1158,968374535870169230),(1159,1121520566325100658),(1162,74962256293718162515738783),(1164,1085495068377850032),(1168,8154429267762761384050),(1169,127558852821175),(1170,103914385932346),(1174,113810192195738),(1175,3514721),(1176,8338910223695510675570),(1178,1049465169229775018),(1182,1040449725382910154),(1184,1139531116141191322),(1187,118211594494102),(1188,120410617782426),(1189,134702658117747),(1190,71032029764226574194040947),(1192,127008761004201),(1196,132501755133982),(1197,416),(1200,9150593984536427307062),(1203,109412398870107956041179215),(1206,213310893555784),(1207,120960977576123),(1210,10738720922),(1212,13651153631026661310514),(1213,128658296430691),(1214,1116996623853338792),(1215,517946396431958042),(1216,10671571094),(1217,12550660246),(1220,113810125045910),(1221,428),(1223,1139534415481421978),(1224,16174932123),(1225,132506654687401),(1227,1010262439420710375717817466898),(1228,3416411),(1230,76170591763467142023053466),(1232,131953543487632),(1236,14832607381),(1237,114363102445727),(1238,129207784407227),(1242,36573843362474465589395478),(1243,15100354663),(1245,13208413754460270542886),(1246,8633787858466026315806),(1248,8634112177563386011744),(1251,13893066928),(1252,1135030266030686301),(1253,8523364152535823220878),(1254,1135039063399211180),(1255,1080987070167130256),(1259,136351858475181),(1263,123155906756641),(1265,234211372563578886),(1266,9298275992726473170974),(1267,3416435),(1268,14698152095),(1275,127005942538418),(1276,15772434587),(1277,15772434575),(1278,11409891470),(1280,12416532649),(1288,13893197914),(1292,1035946125889749142),(1293,120410953146527),(1294,14765744338),(1297,1040449725315760270),(1299,13960339611),(1302,12986944727088460570656),(1307,114363102478495),(1308,9298167939323516395550),(1312,8080516178031825715357),(1313,129208120172751),(1316,8486475169637500330190),(1317,123703447691379),(1321,1135030263950303325),(1323,351290667613413382),(1325,7505387856700126030729720984199195),(1327,13356005721448725102666),(1330,12618117929805699014681),(1332,104576031436796394391986205),(1337,12765709902292852490266),(1338,1013413832088191132),(1339,29319845736440270149648410),(1340,127008760971335),(1343,87421443293329),(1345,13577312604388663763017),(1349,12987052816778052313120),(1354,12618009843414642122777),(1357,15100797085),(1358,1058459724167766167),(1359,824246153520562329),(1363,100617394978988),(1367,8486466158589753508040),(1369,113813212414094),(1371,13208413754460270772294),(1372,12618036865563303231567),(1379,71032878418060948539039944),(1381,129205167005838),(1385,120410617757883),(1386,11437373169657520209951),(1388,15839617250),(1389,76171182126839191989092411),(1394,15348200029416728420384),(1395,129208053055695),(1396,15771943071),(1398,131955220553809),(1400,477437642238214150),(1402,11437499272096421175318),(1403,12081045649),(1404,139098825392161),(1407,13577920662914648899632),(1409,102816753746090),(1411,9298240006267967611082),(1412,8855364983771751915550),(1413,76171182131347190535807180),(1415,1657454962584387664),(1417,1058470167984726170),(1420,13577366650333239771216),(1421,136351656902713),(1425,12322906976431257542670),(1428,86867525984283),(1432,7969808679346279465096),(1435,12987070831177098764368),(1436,106390785351392678063595552),(1437,8634112154473641828406),(1442,1035941725963894943),(1443,856730678146176996341057290266),(1444,103367622153040725921095702),(1448,100616522113121),(1449,129207382007965),(1451,123155906789409),(1452,1630361895557636173),(1454,69291121041790809157195973726378098714),(1460,118211594469399),(1462,12617998493),(1465,1845914700889494800027447644577810),(1468,13577366650333038239821),(1473,534854176828936409132123234440),(1477,120960977551443),(1479,136903762043084),(1480,261237368642953256),(1484,1053967119656853683),(1487,111225787599529900205940815),(1493,12765561280206010277919),(1496,13208413748962376736809),(1497,1139531116342124698),(1498,113808983597131),(1500,127006881923177),(1503,7707625170669437038695704552898632),(1504,129206576603278),(1508,111611168940177),(1511,8265123242997524987979),(1533,129205167079578),(1536,14020088505352482938909),(1539,103916399558813),(1542,123709890822301),(1543,102816485294234),(1545,1139531114798727325),(1549,129205234262170),(1553,13893189830),(1557,126456052400270),(1559,124807925784691),(1567,127005405561001),(1569,11409670183),(1576,109412682432649),(1578,1135011021960126620),(1581,12617998490),(1582,14698537119),(1586,11141341326),(1588,120407261962382),(1603,1666447868322136114),(1605,129204025663563),(1616,12322888959833724805134),(1618,12617969311018801094687),(1619,123155906691105),(1623,261232970529128454),(1624,11812552859),(1625,103366643810474),(1626,1035927981665894568),(1639,12550799505),(1642,16174710961),(1644,120960977551517),(1645,13577348635934797389872),(1646,12765628834750780792858),(1650,136904701657257),(1662,1035945575932321934),(1668,1441947),(1669,129208053096635),(1674,1058472370632253582),(1682,1837537373954220104),(1684,15503646896),(1690,15772434608),(1693,106390084321065885076029457),(1701,96768432914471),(1702,213858702843927),(1723,102815948218510),(1725,100616656527502),(1728,8043744286519219970071),(1739,111829881506892948957519927),(1741,9298212975316300472413),(1748,98967926169768),(1753,83569393541151),(1760,9298240005716868702286),(1763,76171182131336742020923534),(1770,113810192195741),(1779,100949475365906288218857486),(1785,138554573152463),(1789,1058472370632253585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456834 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211408c8063108d 0x2741a1888f109a 0x19dc41888490c5a 0x2f02031c0090072) (w 0x27406bcd15115a 0xd0c020803900c6 0x24418800d0c5a 0x1a5c09740399092)) (q (w 0x132426d848508fe 0x200c31688571176 0x353440e40639092 0x121423f803f12da) (w 0x193c33a88510856 0x2154006880300c6 0x2124316888f109a 0x1ada031c0091062))) (q (q (w 0x86403287bd0312 0x1ebc3f68cdb0766 0x19dc42b82bb0b56 0x212c33e88510ae2) (w 0x1e6c394869300c6 0x262c2de80410ed2 0xe442783430a62 0x213442a88311092)) (q (w 0x30440e40398012 0x18e42b8083007e 0x14c439988310cea 0x2114425800910aa) (w 0x47e15380e480cb 0x211a094c47511d1 0x21445768129023e 0x20c4006884500ca)))) (q (q (q (w 0x64425803910aa 0xd2c02240658072 0x13ac47384bd108e 0x20c407680f10fda) (w 0x251c46540458952 0x464423411f882a 0x1143ba809d023e 0x213400688450cee)) (q (w 0x6403280390012 0x11d455c40458072 0x2ecc1b283f9108e 0x3c43f6806309ea) (w 0x1ccc426883101da 0x18e4c5871b0a62 0x11ac33a842b10a1 0x1dda032c64f0f2a))) (q (q (w 0x193c03288470322 0x19406c885680cb 0x20c40318775013a 0x3401c884d10aa) (w 0x18e00485310e66 0xe403180191089 0x12ec27587ec80c7 0x105405d80ed01e2)) (q (w 0x11bc1db40659062 0x215c4db8b190afa 0x19f4344867710a2 0x211c04580ab0162) (w 0x12a4426884500ca 0x1c6c298878b0ed2 0x18c42580191316 0xe4022854f109e))))) (q (q (q (q (w 0x36004800d10aa 0xa842b680b1095d 0x1c24348878f061e 0xe64c587290e36) (w 0x1162598c8b0cb9 0x11c46184790e19 0x211c25a85790282 0x11e45b94063802a)) (q (w 0x18c2558ab90e02 0x1c6c15084d1099a 0xc3c4c587290d22 0x1882032c015108e) (w 0x12cc1fd834d0ede 0x1ca4298878b025e 0x1bbc3c187471316 0x1dbc2558ab88157))) (q (q (w 0x1d1c05587ad00c6 0x262c394871b0e12 0x2ae00a8847061e 0x33741a887ad00c5) (w 0x2ee00a8847061e 0x11341d7804102a5 0x144dd40d9860e 0x11e422381530e1a)) (q (w 0x34c65040f18892 0x2ec46181410162 0x1d3c4c587290e12 0x5442384050b8e) (w 0x2ec055854a8163 0x2ae4c587290e12 0x211c5bc80f10161 0x1a442988769002a)))) (q (q (q (w 0x4bc2e3874f0ae2 0x34e4c587290966 0x115c0468689132d 0x23638d86910f56) (w 0xfe42b182770971 0x13ac22a845708d6 0x12e4235829a81e3 0x15e41d9834b0ac6)) (q (w 0xc3c07881411942 0x1c2400a884702c6 0x3c6275898b0e36 0xaa455c80b100c5) (w 0x5442384750072 0x1ca438d85310e66 0x25c42540639316 0x4662f780cc8163))) (q (q (w 0x215c3c285710eed 0xfec08c84c9098e 0x32940208307061a 0x2cc09d89010e8a) (w 0x18c42280b1103a 0x171c3c5871b0e52 0x212444785311316 0x212c23a8009109a)) (q (w 0x3400a884710aa 0x11d43a280a080c7 0x1f3c42388551096 0x3400480a1802a) (w 0x47c00c8062823f 0x2ac03280d280c7 0x1d3c42883310ae2 0x223c01c85c70cfa)))))) (q (q (q (q (q (w 0x213442a88471092 0x543e7884500c6 0xcc201cc009001a 0x3c4426406592f6) (w 0xdc00488450072 0xe6031813d001a 0xecc4bd8b0f0295 0x214442b8aaf05ba)) (q (w 0x19f433b89b706aa 0x130c1a585e50faa 0x154404982f30806 0x213442a884702c6) (w 0x223c424803900c6 0x1ca438d85310ed2 0x2400680151316 0xcc42a186068127))) (q (q (w 0x13dc09780d907f2 0x1a4442a84c30a6a 0x2ae2e3874f1316 0x1840a9809d0395) (w 0x2542a083b315fe 0x2ac1aa8ac7093e 0x58c0b587bd0cee 0xe409e8037108e)) (q (w 0x262c34885310ed2 0x223c049867d002a 0x24006884900c6 0x3400a80391bf6) (w 0x19c2eb40618012 0x19dc42b8b190b56 0xd3c1e840678f7a 0x4bc259832907f6)))) (q (q (q (w 0x1ca429084c3181a 0x183c32d40959316 0x15042358439039a 0xf8442b8b19012a) (w 0x213c033805f0cee 0x21442b880610a9e 0x14c43b480930cfa 0x211c0b18849111e)) (q (w 0x3401b8855002a 0x18c004884d027a 0xe400c80390722 0x3201bc679001b) (w 0x1dcc42140398ce6 0x11c0474061906a 0x2bdc1c68aa680c7 0x23e3e680f480cf))) (q (q (w 0x24e20a810507e9 0x256246845100f1 0x1f72055c1b30261 0x11ac24e87db024e) (w 0x3ec055827481a7 0x16002823b15ea 0x163428187610d41 0x1f6c17b87d28157)) (q (w 0xbec278849d0082 0x27405980a3108e 0xbec24889ca81b3 0x67c5dc881a81e3) (w 0x1cfc3ed818c81eb 0x3fe353843701fe 0x12fa082c4d30335 0x15d44f1411f87f2))))) (q (q (q (q (w 0x17dc232808904aa 0x1de43a782b90bf6 0x2742de86930b8e 0x1efc1e38bbe824f) (w 0x16641a584bd0986 0x256c3ad85310f36 0x1c7439341298b56 0x4a415a82b103a2)) (q (w 0x1dc07d85c70da6 0x3b405988c708e6 0x21dc09b8892825f 0x2ec43e185048263) (w 0x49c342846b01a6 0x7b42fb8d4d04aa 0x234411d897f0a8a 0x2bc2e387790e9e))) (q (q (w 0x122051c7750146 0x1a6469283f506ae 0x26ea000c0010d12 0x2bc0d18503000e) (w 0x60a024c5c70e9e 0x162c13a40d3890a 0x49e2e386d30a06 0x2d605a8af11b2d)) (q (w 0x24bc28281f90361 0xac5a2413b9316 0x34ec41e4141925a 0x52e41a87bb1086) (w 0x1edc4098d3b1031 0xc3c39641539016 0x11cc23683c107ea 0x60e23a883282d3)))) (q (q (q (w 0x10620c4c9f91625 0xb620c6c11106d2 0x28e43df419588ea 0x5a4423419b9612) (w 0x130c46740e581ca 0x105447c80b9143a 0x38629980e082d3 0x16745858387146d)) (q (w 0xc6407841a386c6 0x16ac26e8c00835f 0xef434188468363 0x6de00a8846836b) (w 0x476090811d0dbd 0x3d2090c4b1108d 0x3440240f5860e 0x5e60bc8dd48377))) (q (q (w 0x72e0dd826b0331 0x211c3e7847501c1 0x134c099804481c3 0x14c43cd884901ee) (w 0x1163f6898b0e52 0x2012099c16313d1 0x19cc0e541cd88b2 0x7c62a8825303a3)) (q (w 0x1dcc26a80c10a21 0x2114576803d07ea 0x2124594865483eb 0x2e2a0fbc857036e) (w 0x2cc1a58701160e 0x212c4288805114a 0x1b42102c98b0e12 0x68c245884902fa))))))) (q (q (q (q (q (q (w 0x72a0d1c8571062 0x4dc42342078cf6 0x640e68849111e 0x16f435888051096) (w 0x262c399870903ea 0x214442b88050a62 0x7442c7884d1096 0x7d60cd880c839b)) (q (w 0x66410381cd1061 0x1dcc42441cd84d6 0x215a103c85715da 0x545734045808a) (w 0x14b210dc1cd0413 0x157404681a1009e 0x150c09f852508e6 0x379c59b851b0166))) (q (q (w 0x21445768805040a 0x14c43cd87331096 0x1d3c4c5871b0e12 0x277c06388570b8e) (w 0x12a40db8845061e 0x982046c84d0c6e 0x20146f380b3008e 0x1c240db884b10a2)) (q (w 0x23442480479316 0x7444268831108a 0x86c0e581cd03e2 0x72c33d826b0332) (w 0x21244478136811b 0x212c06d88488333 0x1c5a06dc8050166 0x5e43ea84cf08ee)))) (q (q (q (w 0x19e404641a18fda 0x6cc027408d8396 0x2b54038852508e6 0x201405987450102) (w 0x277c06381b71096 0x16f436b85310f36 0x13240a340718476 0x2014424888f10ae)) (q (w 0x14e43de41479096 0x1aa453f81cb87aa 0x7460bf84fa839b 0x2012045c0b30115) (w 0x11d400541f198ba 0x81642a884b1092 0x211c1c8808d0aaa 0x86e0468a430032))) (q (q (w 0x87e046803b1009 0x1fb4115c07b0fa9 0x20cc37c8489046f 0x214457688451092) (w 0x198c11cc8551096 0x86e10d8831043e 0x212c42881831089 0x8f6423818390aa)) (q (w 0x23410f867700d5 0x2d4424423f8436 0x274056815b0222 0x67c57440ad8302) (w 0x1de43ea80ad04ea 0x16f42e3852f0dae 0x8ec42385550b1e 0x87c41880ad90aa))))) (q (q (q (q (w 0x2d611f821b011a 0x33408e86b30fd9 0x2154425848b15da 0x2ba2066c1b702c6) (w 0x56e01681e5129a 0x87c418823b0199 0x2b404640cd816a 0x33410f80b5002a)) (q (w 0x63442440ad9062 0x211c30882c10992 0x2d633a806b10ae 0x9ac05a807b1635) (w 0x65442340b590aa 0x1fb433a806b10ae 0x23442a884b016a 0x2d610f8831015a))) (q (q (w 0x5c43fd81d10d39 0x2d610f80ad016a 0x2b605a867d0159 0x1ed437c813b15d9) (w 0x175a05ac7ed1092 0x15bc45882730a76 0x1e940cf82190b52 0x2ba469a8ad90c4e)) (q (w 0x2e434d8b1b08be 0x15341358345013a 0x23401d80ad100a 0x26040bf80c2819b) (w 0xd244fc8189045e 0x19d410e89150352 0x33442a40c38a9a 0x201433b86750186)))) (q (q (q (w 0x2b4135808d0076 0xee056808d02aa 0x2cc44eb81bf0339 0x19cc01d40ad81d2) (w 0x33662182748187 0x212a06dc0db10ad 0xecc07f413b840e 0x212c235849d0082)) (q (w 0x9ac17d81af127a 0x4ea07fc03b011a 0x30c0fb41718186 0x3dc287822a82ff) (w 0x215c42486550806 0x262c38d80f79096 0x1ac07b88468313 0xd6407f8804831b))) (q (q (w 0xec046835b00d6 0x3fe41880190186 0x36c20181050341 0x8ec26480ff108e) (w 0x20c442588571092 0x36e00c80c304d6 0x1efc3f684c316a5 0x21444228aed11b6)) (q (w 0x30c06d884b10ae 0xec33c80db02e2 0x13c3608d2481b7 0xc4418481b3034a) (w 0x1c4063808115aa 0x6dc09989df100a 0x1e6c11d88571096 0x2cdc2de86d70a62)))))) (q (q (q (q (q (w 0x211457685310e66 0x1554418884b10ae 0x6dc061803b0c6e 0x19e400c808d01b6) (w 0x154109404f8076 0x20c40c4817e818f 0x13c06d81b70186 0x190a027c03b0cf6)) (q (w 0x21240918157079e 0x30e425885710a2 0x23401d867302a9 0x19cc0dd403b809e) (w 0x30408b83f4809f 0x2114402884f0b56 0x2134425885710a2 0x23629887690e66))) (q (q (w 0xec00c8831009e 0x297c02a8bb481b7 0x210c0a5806101ff 0x20ec41e88370ce6) (w 0x1d6c29887331072 0x36c0dd803b12b6 0x213c05181aa80c3 0x21344258851111e)) (q (w 0xec2e3877904d6 0x13c03080db0476 0x13c0a34061900a 0x18606d80611062) (w 0x6dc2de86d70e39 0x1d6c07e88050476 0x17ec20385f712b6 0x8ec2e387790a8a)))) (q (q (q (w 0x13c42b40a3836e 0x213c42688310146 0x1202030c03b00c2 0x27457a8cfd0172) (w 0x73c4bf80ed1312 0x1b5c1358059168a 0x44425d40a38b7a 0x1efc2fd84c307f2)) (q (w 0x1de44258aed12f6 0x21444640db8b8e 0x220c44a889710c2 0x21629887690e66) (w 0x20c411d80a301b5 0x8e206dc03b00c2 0x18405180db0ce6 0x41c08540a39062))) (q (q (w 0xd2c08f40db81da 0x25ec52f83f50bf6 0x215c4288845109e 0x1de429887331096) (w 0x3f64ad875b0b8e 0x18401d80db0032 0x41605188310476 0x1a9409c89a10131)) (q (w 0xbc0108215139e 0x9d467e819f0882 0x26240bc83cd013a 0xadc07682d10a8e) (w 0x1645a281cf12fe 0x16f434986d704d6 0x28c418823b00c2 0x8605181050276))))) (q (q (q (q (w 0x542e387790355 0x8441881330476 0x19dc010c03b00c2 0x215c525879880c3) (w 0x8401d826b00c2 0x96c42740219062 0x215c42888451092 0x8144234061909a)) (q (w 0x15541c881f10386 0x44405c89808133 0x1d2c42384890faa 0x26442281830472) (w 0x14c439988511096 0x2433b880510aa 0xec41880210aa6 0x11ac02a85068133))) (q (q (w 0x1bda051c2fb01e2 0x2040598499000a 0x2663398098800b 0x47407c81331091) (w 0x14bc3ea807b0fda 0x8ec0048855100a 0x26433981b71062 0xcd469240998042)) (q (w 0x22fc3a583f50182 0x1ccc42580a3108a 0x19ec42885310ed2 0x3400288470b0a) (w 0x214442788050b56 0x842aa855310ae 0x16f436b86b10132 0x23fa002c03b1062)))) (q (q (q (w 0x7c43f68aed00f6 0x212c0c688470362 0x215c428806b109e 0x1ccc04c8021027a) (w 0x262c38d85310f36 0x28e41880050076 0x240c297822b0a8d 0x19ec04c803b10aa)) (q (w 0x8403588470173 0x20c411d80050132 0x29e403840058146 0x340408637033e) (w 0x1b5c0db8553100a 0x8442b803b0b7a 0x1c600288310132 0x19ec01080091009))) (q (q (w 0x36c07b400980e2 0x58c418805702ba 0x864c5871b036e 0x6dc418823b0171) (w 0x26400280090042 0xc84559835a800b 0x27406e8c648013 0x1ec21687ec8043)) (q (w 0x1d343ea884907f2 0x10ac42384890d06 0x213442588550322 0x20c413588050c9e) (w 0x262c394854f000a 0x1c6428803b001a 0x57c422809d1691 0x215440280570282)))))))) (q (q (q (q (q (q (q (w 0x34135884d1096 0x262c38d81b702c6 0x141a038c0710103 0x61417d80b50046) (w 0x14c4399884b03e2 0x8c0b482388047 0x212c00280711062 0x34298873310aa)) (q (w 0x1ec54a87d48047 0x7c44d580b5060e 0x211c47781830766 0x21544c5871b0046) (w 0x1c400688311096 0x46421440238376 0x183426584750aca 0x8c43f688551092))) (q (q (w 0x31a413a81031096 0x2740768c65033e 0x201402b815f02ba 0x540b1800500e2) (w 0x1ca42de86d7036e 0x19cc00680231316 0x57c010815c8047 0x8c33f402180ae)) (q (w 0x860b1802080e3 0x30a04cc6830331 0x211c05986f7025e 0x9ac09e808d0132) (w 0x213c42880051062 0x21342a7884b10ae 0xec01185bd0d62 0x21240bd8b38811b)))) (q (q (q (w 0x201413581f10282 0x4ec57681b48133 0x201403d87d50132 0x1e6c0d887ed011a) (w 0x9ac2a785310e66 0x213c4288831000a 0x212c01188570076 0x9ac06c80c2811b)) (q (w 0x23403880231062 0x415a80728133 0x3b407d84730252 0x2cc37b84990156) (w 0x1404c806d108e 0x214403886371062 0x2344258857109e 0x1b5c35885310e66))) (q (q (w 0x601d80230b7a 0x30426a83350de9 0x20cc1fa8b9f007a 0x21444188001108a) (w 0x1ccc4258857109e 0xec01185310ed2 0x22ec0f88aec8003 0x1f544238477077a)) (q (w 0x4402807b00d6 0x1ccc3cd81b10fda 0x213c42888310a62 0x212c01188570076) (w 0xb5c2b94001811a 0x1ff447b857505a6 0x1b629485250f5e 0x1541d7890f11e1))))) (q (q (q (q (w 0x1f3c653803b0a9e 0x1d14652830707f2 0x1409e816f00da 0x213c42880711062) (w 0x1c6c0db884b10ae 0x8c00080151316 0x342036c84d0076 0x5043ea84cf08ee)) (q (w 0x58c036880500f6 0x1e6c0d887ed036e 0x20c413580010a62 0x215c425803b109e) (w 0x110a036c8510046 0x17fc27784a10826 0x11cc2c6407380fe 0xd3c16983b10c3e))) (q (q (w 0x23dc40883fb0696 0x223c2648bab14e6 0x1402a80731092 0x1ca40db80710c6e) (w 0x1e6c0d887ed1316 0xec42788310a62 0x1b4428802310ae 0x4f4653884b1b66)) (q (w 0xb5c2bf40738002 0x149423988f705a6 0x13643aa407f836e 0x6e403f874509fe) (w 0x2bb44758b9f166e 0x18dc4188073108a 0x215c427885100e2 0x1da439981b71096)))) (q (q (q (w 0xec01180010a62 0x2012036c06d0aaa 0x6c43f6806d0d66 0x40b185310f36) (w 0xec42788511062 0x6425802310ae 0x27a456d40238cee 0x9ac0c0807b0282)) (q (w 0x1b600088310076 0x212415d8a9b0fd9 0x201c23e88470d06 0x213403687d51636) (w 0x441880050a9e 0x215442b884f10a2 0x14c43cd800d100a 0x262c39485bd0d26))) (q (q (w 0x2122002c03b04d6 0x1ec3f682bb13d2 0x1b6402884f0302 0x29c23e80f514c9) (w 0x1b603687d51636 0x1ca4002806b108e 0x1e6c36b86930e36 0x201429885bd1316)) (q (w 0x20c4135800d10aa 0x8c42b803b0002 0x3752038c0010cf6 0x19ec0dd407382fa) (w 0x1b2046c00100ff 0x1ca43cd86d70d26 0x262c29885bd0e36 0x9ac42b800510aa)))))) (q (q (q (q (q (w 0x1c40db80011062 0x23409e803b0046 0x2622000c0010cf6 0x1fea002c05918ca) (w 0x19d4000402383a2 0x215400881de80e3 0x1c4418823b0023 0x23600086790076)) (q (w 0x201204cc67d0001 0x8da01bc001006e 0x22ec42484890576 0x38442240a390ae) (w 0x9ac0518c5d0d06 0x14c43cd808d0a9e 0x262c39485bd0d26 0xec42780371062))) (q (q (w 0x212c1dc807110ae 0x204000867d0002 0xdc33c8000806f 0xf343de40378132) (w 0xf5442281070786 0x221c05181f918ba 0x14c43cd87331096 0x262c39485bd0d26)) (q (w 0x1ac423806d10aa 0x20c442b880510aa 0x1b5c3cd800d006e 0x1ca438d85bd0d26) (w 0x1c4298884f1316 0x8a035c26b0076 0x9ac0108b1b00f6 0x1b400688050002)))) (q (q (q (w 0x9ac418885710aa 0x14c43cd800d006e 0x1c6c2de86930dae 0xec038898b0e52) (w 0x433c806b036e 0x2032010c81d0003 0x44008817007e 0x11c40104023801a)) (q (w 0xee0738020806f 0x136c423406b806e 0x215c424888f026e 0x19cc6f9406d9062) (w 0x19cc035407180d6 0x1ca452d82f280f7 0x1d6c2e387791316 0x212a040c40312b6))) (q (q (w 0x1ec00c806d80da 0x215c4bd8a5e80f7 0x1ec402408d909e 0x67c18382ee80f7) (w 0x16405e8005004e 0xd2c0468850800b 0x256c3ad800511e6 0x1ec038867300b2)) (q (w 0x2a9a002c02100d6 0x174424402783b2 0x214442b884f0f7a 0x9c10c8af71096) (w 0x153c00c88210ce6 0x84035800500e2 0x17610480058076 0x8c035c73712e9))))) (q (q (q (q (w 0x8e002801502c6 0x23cc1a580811421 0x329c42680550a8a 0x1aa038c1b7002a) (w 0x762035c01502c6 0x1c4410819d0f62 0x153c65380551af6 0x174427802300d6)) (q (w 0x4002881d1062 0x4019881c8047 0x15c632892c8067 0x207401181ad0066) (w 0x16000800502c6 0xce0dd80238cf6 0xcc00286770345 0x1a4c394879b0aa2))) (q (q (w 0x35c2de898b0a62 0x840198059153a 0x19dc002405d800a 0x1ac2a3890280d7) (w 0x1401980730046 0x22b4080402380ba 0x1c9c42b406b817a 0x17743078851109e)) (q (w 0x262410b805304fa 0x1ac4798737005e 0xcc02c80730a8e 0x1401080230cee) (w 0x82002c03b00ba 0x25640068817007e 0x1433c8005001a 0x21d404088828047)))) (q (q (q (w 0xd2c04b88371382 0x2622017c84711e6 0x840118a9d02b6 0xbc4c8890c8067) (w 0x14019867d0032 0x19e401180590042 0x88c013402f800a 0x9e00287d7033a)) (q (w 0x57c2c980750325 0x16405e890d1166 0x19f400c80271262 0x8c00285bf0a9e) (w 0x840738021005e 0x154445b806c800b 0x84027806f100a 0x1c1c39980e48047))) (q (q (w 0x163c43985311066 0x211442888310952 0x1bc426884b000a 0x212c10380230042) (w 0x3492011c04f000a 0x16ac5418173012a 0x2d64213803910ae 0x1efc384871b0eb6)) (q (w 0x1a84399876912b6 0x21344bd83791316 0x213c422885101ce 0x3431b800515da) (w 0x20c4010884b100a 0x24403c40278046 0xcd40498d25108e 0x1b43d78709125e))))))) (q (q (q (q (q (q (w 0x20c44c588330f7e 0x2bb4427884510a2 0x1401188571096 0x20140068673004e) (w 0x8e50d88d6801b 0x8a013c0b714fd 0x1405e86e1035a 0x207405e85928047)) (q (w 0x286c40e402f8002 0x10b2019c00d0002 0xfd41fc87330e42 0xcc42487b51432) (w 0x3405e802f0fda 0x39c00288451062 0x4ea017c001103a 0x1f5433980b7039a))) (q (q (w 0x23a423a847710aa 0x2074576802f108e 0x3400280011062 0x156a006c84b10a2) (w 0x1da43a885db0d46 0x1d642b883c50f46 0x21543de87cf06f2 0x144188845109a)) (q (w 0x6ec011802f908e 0x44437540238042 0x6ec00680230067 0x8405e88d68047) (w 0xe600280230376 0xbc42487d11215 0x1c6c0028845109a 0x8c01c88471316)))) (q (q (q (w 0x19ec42881bb001a 0x1fc0064023801a 0x105405e8a188073 0xfe0028001103a) (w 0x17541cd8591156d 0x1d6434787070ea2 0x1ef41e28663109e 0x21543e785710066)) (q (w 0xfc0028845109a 0x21440118039001a 0x20c2011c00d0cf6 0x19dc54d8547008a) (w 0x19dc08d403f801a 0xfc022c0051536 0x39c00680390046 0x154420b400d8042))) (q (q (w 0x273417f801a8047 0x7c2d186770ba2 0x1bac3578bc903ca 0x11200dc051004e) (w 0x6ec01b801b0066 0x4006881d02c6 0x6c00a802e8037 0x40c34e401b801a)) (q (w 0x7e0b180270466 0x440e80e70035 0x134276401b90a2 0x6dc426830f004f) (w 0x1d643a888450ce6 0xbe006801b000a 0x2744a588531185 0x155c141827f0ade))))) (q (q (q (q (w 0x213c1788545033e 0xc3c4ef829f005e 0x21343ac8751108a 0x207400d8005036e) (w 0x9a017c001001a 0x208403340278ce6 0x1d643a880270a9e 0x21340db8845061e)) (q (w 0x34000881d000a 0x6c33d801b005e 0x6c33d8ca6804f 0x23ec5cc402f801a) (w 0xaf43d88225033a 0x140d68d2913ee 0xa7c0178027002a 0x4006881d13be))) (q (q (w 0x1600d867b0036 0x1fec1b68103153d 0x19ec000881d003e 0x6006801b000a) (w 0x433e80b10041 0x600086790076 0x154445b40058556 0x6e4708000801b)) (q (w 0x200fcd0b0001 0x3bc26b402183c2 0xcc454583f50732 0x25ec28e88450fda) (w 0x207442888051096 0x1ac4298873310aa 0x9e3ac87510b7a 0x8640a780690f79)))) (q (q (q (w 0x85c108804100aa 0x212c4268719033e 0x1fb44278851100a 0x1d643a8898b10aa) (w 0xbe2de86b116ae 0x135c0f986c903a5 0x15c41fa8aff0baa 0x2bb401387ed01a6)) (q (w 0x2144425884d108a 0x14c43b4873310aa 0xbc042800516ae 0x193c0108c1316ae) (w 0x9e33f8001003e 0x1e4442f88db0fe9 0x93c6a68780805f 0x12e407683f90eea))) (q (q (w 0x109c21f834b097a 0x20cc1fa85450986 0x1ccc41788691126 0xce2e387790a62) (w 0x924000402f805e 0xe61218000806f 0x201dc2e10001 0x454000403f85be)) (q (w 0x13e0868000808b 0x2028c10f0001 0xb2400040538212 0x176166800080b3) (w 0x2033c2cb0001 0xb3c000406985ce 0x1b6163800080d7 0x2037c00503a5)))))) (q (q (q (q (q (w 0x75c0004071848a 0x1d6172800080e7 0x249203cc2e30001 0x271c000407b800a) (w 0x206302800080ff 0x2046cad30001 0x1c4c00040918dfa 0x25e0028cae812b)) (q (w 0x204cccb30001 0x304c00040a38566 0x2ae1e48000814f 0x205ac3830001) (w 0x18bc00040b78dc6 0x2f61ed80008173 0x2060c0051721 0x1d0400040c38e7a))) (q (q (w 0x35e3bf800081a3 0x206ccb030001 0x35dc00040db999e 0x38662d800081bb) (w 0x2072c96f0001 0x2db400040ef9306 0x3d6346800081e3 0x207bc9ad0001)) (q (w 0x2fec00040f99836 0x406520800081f7 0x2081cc070001 0x51400041059596) (w 0x4262e18000820f 0x2085c37d0001 0xa14000410d916a 0x4465298000821f)))) (q (q (q (w 0x208ac7570001 0x10bc00041178292 0x46e0bb80008233 0x208ecc0f0001) (w 0x5b4000411f8cde 0x37e06f80008247 0x2065c0cb0001 0x35400041298c3a)) (q (w 0x4be212800081ab 0x7ba000c6d90001 0x130c66c4005800a 0x1b542cc83f50696) (w 0x1ccc01780330b56 0xbe3ac875f0a62 0x1762019c9fd0339 0x1da42d781eb15da))) (q (q (w 0x2cec2fd41338a62 0x21e05480870112 0xca044c133012d 0x2182051c11d0146) (w 0x4ce44c87f711b6 0x212c0998089005d 0xc02786730c6e 0x21c2de86b1029e)) (q (w 0x1de401b80ed0eea 0x38c406402f8b8e 0xdc0278851005e 0x9c01086730032) (w 0x151408d402f803e 0x2d5c4268857009e 0x19cc0178851109e 0x1d643cd875f004e))))) (q (q (q (q (w 0x19b2013c01f0a62 0x25045d985cd0bfa 0x13c034810b09ea 0x212c03b81e6805f) (w 0x12a440e88050166 0x24c4254077908e 0x21442988733108a 0x21c3398076810f)) (q (w 0x352a03bc019004e 0x18ac50e40878082 0x1aac2e784150c6a 0x67419e80ea8113) (w 0xc1403c812d0ca6 0x2fc4d48421171e 0x1743e483651292 0x2240f18045082a))) (q (q (w 0x9c00f854f0d56 0x9d2044c0770042 0x1ac40598499010e 0x23ac42240878dae) (w 0x315403d884f10a2 0x21c40e407b8432 0x1ac118807b100a 0x1bdc071407b80ba)) (q (w 0x1ec076804f103a 0x1ee2de86b1108e 0x2034440808b10b9 0x211c254807b104a) (w 0x8400c80770112 0x29a03bc027003e 0x9c33f809b005e 0x2012017c01f00ee)))) (q (q (q (w 0xbe03b802f0142 0x31407284a501d1 0x23dc15180130986 0x1741688079033a) (w 0x214402780a710ae 0x8404d89df194e 0x54427802f0122 0x153c013807702c6)) (q (w 0x1c40844013803e 0xbe2388012804f 0x1de14e81a7021d 0x8c400c812f01f9) (w 0x7c0228077016a 0x4c01781090042 0x402013c013004e 0x2d5c01780770042))) (q (q (w 0x219a009c013004e 0x11d440b88910d76 0x9e423882712c2 0xbe42582290395) (w 0x1ac440e86f71009 0x84022803680f7 0x211c03d85bc806f 0x153c03583bf01da)) (q (w 0xcfc05687dc80f7 0x17ac09685e5004e 0xc14285880508f6 0x104c33a89190cd6) (w 0x31404684bd07f2 0x6c46e8029108e 0x84c49a81c110aa 0x6741088cb10132))))))))) (q (q (q (q (q (q (q (w 0xdc03d803919aa 0x4c0918021003e 0x2d5c0fd8ca6803f 0x4c00f802793be) (w 0x7c33c8012803f 0x79400680f4803f 0x25e4445400d808a 0x8445a882311382)) (q (w 0x19d4010885500d6 0x3433c85c70ef2 0x1c406b872a806f 0xba03dc6790cea) (w 0x19c6d48675007e 0x88c11380b500d6 0x342a7807b006e 0x7c0098019004e))) (q (q (w 0x4e1688058801b 0x182006c0450019 0x17200cc7590ebe 0x2a452b401f85a2) (w 0x5841ab87a10eea 0x21343da87ed0092 0x1ac440e8849100a 0x1a429887330b7a)) (q (w 0xe4407080278c9e 0x2d5a017c85510a2 0xbc4254037823e 0xfd2017c037001a) (w 0x1ccc03480270f6a 0x28b402540278a62 0x2014426842b006a 0x1ccc40e88451092)))) (q (q (q (w 0x34c4c587090a62 0x214401380e0806f 0x8b43ba404b801a 0x219c43e803507ea) (w 0x226c40b882d1192 0x21439987090096 0x193c00685311316 0x214201ac1e5005e)) (q (w 0x21144268849038a 0x3401a81b7109e 0xbe42581e5005e 0x2d5c42a802710a1) (w 0xbc02e800d00d2 0x235a013c67f1096 0x5643ba8847013a 0x262c39485bd0d62))) (q (q (w 0x15444fc80ed100a 0x9e00680270036 0x19fc327803710a1 0x9c00d800d10aa) (w 0xc3c3a28804804f 0x2154426884508ea 0x21ac43d402f836e 0xbc40e403590b6)) (q (w 0x9e425801b004e 0x20ca017c1dd0a05 0x14c439983c10062 0x9a018c98b0e12) (w 0x236400240278ce6 0x25b4361806e806f 0x23ac26a8a8303d6 0xf41fa87910b56))))) (q (q (q (q (w 0x216c43d887710f2 0xf629887690e66 0xc5a025cdc10da9 0x95430b80c10aea) (w 0x218c3e0854503da 0xf1c42f8dc110c2 0x1e6c2a882530062 0x1dcc3ac87510a62)) (q (w 0x6c09d40618992 0x352013c00d004e 0x5340a880ed0082 0x11c00d884480cf) (w 0x9c40e884d1092 0x12b40334027801a 0x1dcc24286b1076a 0x19d445d88450b7a))) (q (q (w 0x19d442b884910aa 0x9c00d8805103a 0x9c33c884b001a 0x11c3be8ca6808f) (w 0x9a023c02703ca 0x16c446f40678cea 0x8d4242847f0b66 0x215c45d86711762)) (q (w 0x2134427897b0022 0x302034c7590ea2 0x2ec411a839d0b66 0x25ec008885700d2) (w 0x1d643a8884d109e 0x11c03388551092 0x2132034c81d001a 0x215440e88450192)))) (q (q (q (w 0x27c03186c680df 0x2124427806f0106 0x215c42a881d108a 0x14c439985bd0d62) (w 0x1a4402898b0e36 0x11c00d800d00ce 0x151401b40639096 0x1d7c449889910e2)) (q (w 0x19e403140378eb2 0x2ec4444063804e 0x1ca4294813f0cf2 0x262c3a285790e12) (w 0x1e5c402830f06a2 0x213c4268849108a 0x6c03181b7103a 0x9e0068027008e))) (q (q (w 0x15444fc89fb01a9 0x18e0588026808f 0x19e23388f508d1 0x1a64308d9b07e9) (w 0x213c037c67304a5 0x1f4052407b8aa2 0x2741788503060e 0xa640878281033e)) (q (w 0x15406e819d016a 0x215a02fc07700be 0x17c29887331672 0x1984035405f8ce6) (w 0x15406e80b50042 0x3b4036407d80ee 0x2122036c1cf05a2 0x213403d885100be)))))) (q (q (q (q (q (w 0x20e02a80dc80bf 0x1f2c40c80ff09f9 0x1d7c40789bd02a6 0x1d6403d805f0e66) (w 0x1bc42886730a62 0x1f4653405f8aa2 0x19e402f407b802a 0x34013806300f6)) (q (w 0x67414c810e80bf 0x1ce03b8073041a 0x1d8a02fc05f1095 0xc3c2b6808f0542) (w 0x218443783c1145a 0x16f4358888d10f2 0x1ca438d87090e66 0x21fa03dc5311316))) (q (q (w 0x2a0c030403d807a 0x21a46e0804b026e 0x1862988769088a 0x259c1258313006d) (w 0x1d7c2a280610782 0x1ccc034803d0eb2 0xc409840618a62 0x66c01e806110be)) (q (w 0x218c03684b08063 0x219409a804b0462 0x1c340404b90b2 0xfd4591852311b2) (w 0xf0441983510496 0x1c2439487790096 0x1ec01e87330f36 0x14c44c585c70062)))) (q (q (q (w 0x3442886730336 0x18c2a8806f00be 0x15143ff8004800f 0x19e4003400586a2) (w 0xd44374400780c6 0x2114402830f0806 0x6dc427884d1092 0x1c243af80048063)) (q (w 0x21744c588d90eb2 0x220443a8883179e 0x17c0188007101a 0x18c006855100de) (w 0x1cd434f8848800b 0x3b416889c907ea 0x30c09488570fda 0x41c0f2867301f6))) (q (q (w 0x1e33c885100e2 0xb444e48b5d15c9 0x3d4061812901da 0x189404083f90042) (w 0x1c400680070a9e 0x19e442881070722 0x212c0138063000a 0x2d5c02980ca800f)) (q (w 0x18c03b8005000e 0x12ea002c117004e 0x153a003c4e50826 0x10544c786070172) (w 0x32d2003c005000e 0x13ac53a8c55032e 0x4740518029097a 0x1c1c1d5400d80d6))))) (q (q (q (q (w 0xbe0178804804f 0x8433b800d01c1 0x33c2bd400d800a 0xf633b80048063) (w 0x8433b801f1205 0x1433e80050046 0x211c24c881c803f 0x49c5b4898b0d22)) (q (w 0x174417f8325100a 0x76c40e801b0a7a 0x179c06a80410462 0x84035867704a6) (w 0x1502011c01f000a 0x2fc24b81871492 0x2112025c0171432 0x201400086ad004e))) (q (q (w 0x2074112804b108e 0x82c62a819d0e72 0x94c2f3802303fa 0x3400280d50cee) (w 0x8402e806b023a 0x7ac04b401f803e 0xd441d28cdb11b2 0x213c42280490b56)) (q (w 0x1da4424884d10ae 0x6c40e88510a62 0x1400f8677100a 0x1433e8855001a) (w 0x71c0e08210803f 0x1a440a788048047 0x3b4615898b0082 0xcc200fc021003e)))) (q (q (q (w 0x79465840278f9e 0x12e0ee87748093 0x211a02fc6f71039 0xc402c404b8096) (w 0x1d643a880268063 0x27ec2a1867d002a 0x1442a80d50036 0x14c04d4027803e)) (q (w 0x9c023801f00c3 0x21543e78064804f 0x1d4433e8047802a 0x6c00f80050eb2) (w 0x1040894063804e 0x3442280210146 0x9c00d801f002a 0x8c401580cc801b))) (q (q (w 0x2cc48080410c1a 0x13c2de86d7100a 0x18c00680ed0136 0x6dc40e80270a9e) (w 0x83a006c01f002a 0x140c020843b113e 0x3200dc5bd0dae 0x3608b80050cf6)) (q (w 0x10c17983510701 0x1fb42f68856803f 0x9e42788451092 0x35407a855113f5) (w 0x2012015c1e5001a 0x3640a1809d0eea 0x30c04d804903fa 0x344fc855100a6))))))) (q (q (q (q (q (q (w 0xae01580ed03ca 0x240a024c02100d5 0xac07082d1007a 0x19ec0068391020e) (w 0x18e002867d000a 0x1ac11886770021 0x1e00280070042 0x3d420c80290145)) (q (w 0x3401580070042 0xf400c80f4800f 0xac03180070042 0x19f4002867b001a) (w 0xc3ba4007800a 0xe4c58691029e 0x86451383b315fd 0x4c48140119962))) (q (q (w 0x4e010802b007a 0x1da40108011000d 0x10410b40118a62 0x664c58691029e) (w 0x21ba031c9e51029 0x1ea401b801f0bda 0x14c3f688d7006a 0x1dd4001809d008a)) (q (w 0x1d444c5872901da 0x18c00880070eb2 0xac01e80130462 0x1d643a88011008e) (w 0x18c401840038056 0x3401e800300e2 0x19f4010802b0a9e 0x1fe43de4003800a)))) (q (q (q (w 0x1433d8002800f 0x3bc02b88a08007 0xc00680210092 0x2122001c00300a2) (w 0x213c42288570ece 0x360798848800b 0x46301802f108d 0x2a405780970009)) (q (w 0x201400d881d10a2 0x12406f82310022 0x36c03a81e90082 0xc03f80a30052) (w 0x254010805d03fa 0x460928804800b 0x1ce40208677023e 0x28c014875d0352))) (q (q (w 0x140ce895101be 0xc04a80490072 0x1c42b40138042 0x4c4278851108a) (w 0x30fc39c8219044a 0x37c002819d0352 0x2540248039000b 0x1f8a003c0030042)) (q (w 0x8940de816b0eda 0x30fc50080230e72 0x26c03c819d0352 0x1740038163002a) (w 0x12401080950072 0x3401340078006 0x17b2006c8050fda 0x207c41187e901e6))))) (q (q (q (q (w 0x4e4008829105e 0x215c3de812b1091 0x21b44da401b909e 0x7242b78b1b1012) (w 0x3141fc89a91232 0x130425e899d108e 0xa4008897d11ba 0x100404d877d00fe)) (q (w 0x10442a820300f2 0x474051819d19aa 0x19d4010899300ba 0xc00380950cfa) (w 0x20944b0800a8023 0x2e42381d51046 0x202c40c84d30085 0x19dc0058804803f))) (q (q (w 0x13c57c400b8aaa 0x5600a80ed0a7e 0xec2011c0250065 0x45405e8739185e) (w 0x946e3402b81ee 0x42017ccb103fa 0x940824031808a 0x279c6438468806b)) (q (w 0xde3ba895b013a 0xdc42380011039 0x30bc4c58691100a 0x16408a8231074e) (w 0x150c076810d0003 0x44010803513f2 0x11a424b80be806b 0x1744181841b0c12)))) (q (q (q (w 0x30bc65881fd0c02 0x2014076867f0032 0xc4008802113f2 0x3b4402804b006a) (w 0x8407680010022 0x600889f90a86 0x154c0e183910015 0x4407680010062)) (q (w 0x134c460400b8006 0x20a441788230b56 0x1fb400f81d51056 0x70c42380530016) (w 0x44076800310aa 0x2e01880010aa6 0x21144258a691091 0x14c3f6898b0e52))) (q (q (w 0x444028677109e 0x66000800b0062 0x9a01ac103004d 0x44076802780a6) (w 0x64000800b0062 0x42fa80108003 0x6668480108017 0xde00089910021)) (q (w 0xc401386750001 0x44076800b006e 0x59c0c580c68003 0x440298b5702ca) (w 0x2122005c0010042 0x150c16e8027808a 0x19dc129885710aa 0x6dc008805316ae)))))) (q (q (q (q (q (w 0x16ec01340318002 0x3b402987ed10ae 0x262c3948015036e 0x4008800b0062) (w 0x94511804a8003 0x4440280ed005a 0xec01a400b8006 0x8840ce803900b2)) (q (w 0x2c0108019044a 0x37c00880ed008a 0x118200ac0030002 0xc1405f831f0936) (w 0x19b437985f106be 0x8f41f98017071e 0x16410081ff0cee 0x6a40ce8771017a))) (q (q (w 0x9400c89a1042e 0xc022800b002a 0x3401080010022 0x37c0088053008a) (w 0x184000800b0006 0x32c2005c0010022 0x36001854d04c6 0x5600889910015)) (q (w 0xe440281090035 0x641148223033a 0x19d4006867d1326 0x8400080030016) (w 0xc07380150022 0x5d437d80be8003 0x17c00f87e68017 0x19cc017802a801b)))) (q (q (q (w 0x4604a80210002 0x211c4c586910019 0x11400885530016 0xc000867300a6) (w 0xa42005c09501da 0x206440587e709a6 0xe9c6178066801b 0x1a4404e814f0082)) (q (w 0x46076898b0eea 0x444cc81211b01 0x3b40fa895b0eea 0x19cc33d89c904a6) (w 0x1efc09b84a68023 0x1ca44e48b47001e 0x211c076867b1316 0x1a44394800d0dee))) (q (q (w 0x4407680131316 0x254005804500a6 0xca005c0010ce6 0xe2a006c08300aa) (w 0x4005809500a6 0x2e3c490838e8017 0x28042f1864d0eda 0x172c672855f0b0e)) (q (w 0x17433980790206 0x1341f9801d0052 0x28c035805b0cf6 0x84002400f8006) (w 0x3c2002c00b0006 0x94004401180f2 0x2024289884a8013 0x196c32386491706))))) (q (q (q (q (w 0xecc4e7856518a2 0x289c08888051846 0x2439c8045005a 0x8c0cb8011031e) (w 0x433d8673001a 0x1407680030016 0x6c40240098042 0x43398221008a)) (q (w 0x433d80231962 0x84002800301be 0x3392002c00b0012 0x73c0ce85970a86) (w 0x14c001800f0022 0x21442d587590ebe 0x1404d884f10ae 0x2c06f80010ce6))) (q (q (w 0x29dc42540058006 0x1584326846b1092 0x9408880ab042e 0x19ec3398021008a) (w 0xfe426f80910006 0x1400380d101da 0x9a2003c00b0002 0x1c04d89df007e)) (q (w 0x19ec002803909be 0x433c80010016 0x3e405b8c54800b 0x464491400781f6) (w 0x1dc10880070aa6 0x182c03980f50ce6 0x40d6810f0532 0x182c01280050006)))) (q (w 0x6b4000810f0532 0x8b8003000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h55 h59 h61 h67 h73 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u87 := (R (R (R Z4019 u23 23) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have good : Claims4 f s2456834 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3964,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,(R u82 Z1115 82),Z2071,Z2948⟩,⟨⟨Z405,Z4135,Z405,Z405⟩,(R (R Z1390 u95 95) u123 123),Z2236,Z3317⟩,⟨(R Z643 u5 5),(R u98 Z1736 98),Z2376,Z3680⟩,⟨Z810,(R u98 Z1936 98),Z2678,Z3842⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4039,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u87 Z1211 87),(R u34 Z2119 34),(R Z2990 u50 50)⟩,⟨⟨Z517,Z4167,Z517,Z517⟩,Z1436,Z2265,Z3439⟩,⟨Z687,Z1789,Z2435,Z3733⟩,⟨Z926,(R Z1984 u55 55),(R Z2749 u119 119),Z3877⟩⟩,⟨⟨⟨Z300,Z4063,Z300,Z300⟩,Z1265,(R u98 Z2163 98),(R (R Z3093 u59 59) u64 64)⟩,⟨(R (R Z560 u67 67) u73 73),Z1478,(R (R Z2328 u111 111) u125 125),Z3506⟩,⟨Z729,(R u98 Z1837 98),(R Z2483 u111 111),Z3765⟩,⟨(R u82 Z999 82),Z2019,Z2782,Z3908⟩⟩,⟨⟨⟨Z361,Z4109,Z361,Z361⟩,(R u82 Z1328 82),(R (R Z2217 u111 111) u123 123),(R u128 Z3216 128)⟩,⟨Z612,Z1533,Z2351,Z3595⟩,⟨(R (R Z776 u95 95) u111 111),(R u69 Z1888 69),Z2624,Z3809⟩,⟨(R u87 (R u69 Z1063 69) 87),Z2046,(R u128 Z2900 128),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3970,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u87 Z1158 87),Z2083,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1398,Z2242,Z3327⟩,⟨(R u69 Z652 69),Z1751,Z2380,Z3686⟩,⟨Z818,(R u98 Z1948 98),(R Z2696 u114 114),Z3854⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4045,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u87 Z1218 87),(R u34 Z2131 34),Z2995⟩,⟨Z524,(R Z1446 u96 96),Z2276,Z3462⟩,⟨Z707,Z1799,Z2453,Z3739⟩,⟨(R u87 Z950 87),(R (R Z2005 u111 111) u119 119),Z2753,Z3882⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u23 23),(R (R Z4069 u32 32) u96 96),(R (R Z323 u5 5) u23 23),(R (R Z323 u5 5) u23 23)⟩,(R (R Z1285 u73 73) u81 81),Z2174,(R u128 Z3110 128)⟩,⟨Z575,(R (R Z1495 u95 95) u125 125),Z2332,Z3525⟩,⟨Z741,(R u98 Z1841 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3774⟩,⟨(R u82 Z1009 82),Z2026,(R Z2800 u114 114),Z3916⟩⟩,⟨⟨⟨Z377,Z4113,Z377,Z377⟩,Z1337,(R (R Z2222 u111 111) u123 123),Z3222⟩,⟨Z616,Z1545,Z2358,Z3620⟩,⟨Z781,(R u69 Z1898 69),(R (R Z2642 u119 119) u123 123),Z3826⟩,⟨Z1076,Z2055,(R u128 Z2905 128),Z3944⟩⟩⟩,⟨⟨⟨⟨Z159,Z3976,Z159,Z159⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2093,Z2966⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,Z1414,Z2252,Z3337⟩,⟨(R u69 Z659 69),Z1764,(R u63 Z2390 63),Z3706⟩,⟨(R Z828 u96 96),Z1958,Z2706,Z3861⟩⟩,⟨⟨⟨(R u69 Z244 69),(R (R Z4050 u32 32) u96 96),(R u69 Z244 69),(R u69 Z244 69)⟩,Z1235,(R u98 Z2148 98),(R Z3015 u114 114)⟩,⟨Z530,Z1455,(R Z2299 u61 61),Z3467⟩,⟨Z718,(R u34 Z1810 34),(R Z2460 u64 64),Z3756⟩,⟨Z970,(R (R Z2010 u111 111) u119 119),Z2761,Z3886⟩⟩,⟨⟨⟨(R u87 Z334 87),(R (R Z4075 u32 32) u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u18 Z1299 18),Z2192,Z3194⟩,⟨Z593,Z1500,Z2337,Z3574⟩,⟨Z749,Z1866,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3789⟩,⟨Z1032,Z2033,(R Z2805 u114 114),Z3923⟩⟩,⟨⟨⟨Z395,Z4122,Z395,Z395⟩,(R Z1364 u59 59),Z2227,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z621,(R Z1550 u96 96),Z2363,Z3637⟩,⟨Z788,(R u34 Z1910 34),Z2652,Z3830⟩,⟨(R u18 Z1087 18),Z2060,Z2922,Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3980,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1182,(R (R Z2114 u73 73) u97 97),Z2972⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4161,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1424,Z2257,Z3385⟩,⟨Z671,(R Z1769 u33 33),(R u63 Z2398 63),Z3721⟩,⟨(R u82 Z907 82),Z1971,(R (R Z2724 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4059,(R u69 Z282 69),(R u69 Z282 69)⟩,Z1247,(R u98 Z2157 98),Z3086⟩,⟨Z545,(R Z1470 u61 61),(R (R Z2323 u111 111) u125 125),Z3495⟩,⟨Z722,(R u98 Z1827 98),(R u128 Z2477 128),Z3761⟩,⟨(R u18 Z983 18),Z2015,Z2773,Z3901⟩⟩,⟨⟨⟨(R u69 Z341 69),Z4103,(R u69 Z341 69),(R u69 Z341 69)⟩,(R u82 Z1319 82),Z2198,(R (R Z3199 u61 61) u64 64)⟩,⟨Z599,Z1510,Z2343,Z3582⟩,⟨(R Z772 u111 111),Z1881,(R (R Z2616 u55 55) u59 59),Z3801⟩,⟨(R u87 (R u69 Z1052 69) 87),Z2042,(R (R Z2883 u55 55) u64 64),Z3929⟩⟩,⟨⟨⟨Z401,Z4128,Z401,Z401⟩,Z1370,Z2231,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z628,(R u63 Z1572 63),Z2370,Z3644⟩,⟨Z804,(R u34 Z1918 34),Z2656,Z3837⟩,⟨(R u82 Z1107 82),Z2064,(R (R Z2935 u59 59) u61 61),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z3965,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1120 82),Z2076,Z2958⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1392 u95 95) u123 123),Z2239,Z3318⟩,⟨(R u69 Z646 69),(R u98 Z1739 98),Z2377,Z3682⟩,⟨Z812,(R u98 Z1937 98),Z2679,Z3847⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4040,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u87 Z1212 87),(R u34 Z2122 34),(R Z2991 u50 50)⟩,⟨Z518,Z1440,Z2267,Z3445⟩,⟨Z694,(R (R Z1794 u67 67) u97 97),Z2446,Z3735⟩,⟨Z937,Z1985,(R (R Z2750 u119 119) u125 125),Z3878⟩⟩,⟨⟨⟨Z307,Z4064,Z307,Z307⟩,Z1268,Z2166,(R (R Z3094 u59 59) u64 64)⟩,⟨(R (R Z562 u67 67) u73 73),Z1481,Z2329,Z3517⟩,⟨Z735,(R u98 Z1838 98),Z2488,Z3769⟩,⟨(R u82 Z1000 82),Z2020,Z2783,Z3909⟩⟩,⟨⟨⟨Z362,Z4110,Z362,Z362⟩,(R u82 Z1329 82),(R (R Z2219 u111 111) u123 123),(R u128 Z3217 128)⟩,⟨Z613,Z1534,Z2354,Z3596⟩,⟨Z777,Z1892,Z2630,Z3813⟩,⟨(R u87 Z1064 87),Z2047,Z2901,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3971,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u87 Z1161 87),(R Z2088 u33 33),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z424 1),Z4140,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1403,Z2243,Z3328⟩,⟨(R u69 Z653 69),Z1752,Z2381,Z3688⟩,⟨Z821,(R u98 Z1949 98),(R Z2697 u114 114),Z3858⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4046,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1224,(R u34 Z2134 34),Z2997⟩,⟨Z525,Z1447,Z2281,Z3463⟩,⟨Z712,(R u34 Z1800 34),(R Z2456 u64 64),Z3741⟩,⟨Z952,(R Z2006 u111 111),Z2755,Z3883⟩⟩,⟨⟨⟨(R u69 Z328 69),(R (R Z4070 u32 32) u96 96),(R u69 Z328 69),(R u69 Z328 69)⟩,(R (R Z1286 u73 73) u81 81),Z2179,(R u128 Z3115 128)⟩,⟨Z584,(R (R Z1496 u95 95) u125 125),Z2333,Z3546⟩,⟨Z746,Z1852,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3784⟩,⟨(R u82 Z1010 82),Z2028,(R Z2801 u114 114),Z3917⟩⟩,⟨⟨⟨Z378,Z4114,Z378,Z378⟩,Z1341,Z2223,Z3223⟩,⟨Z617,Z1546,Z2359,Z3632⟩,⟨Z782,(R Z1899 u97 97),(R (R Z2645 u119 119) u123 123),Z3827⟩,⟨(R u18 Z1077 18),Z2056,(R Z2908 u119 119),Z3945⟩⟩⟩,⟨⟨⟨⟨Z184,Z3977,Z184,Z184⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2096,Z2968⟩,⟨⟨Z497,Z4157,Z497,Z497⟩,(R Z1415 u32 32),Z2253,Z3339⟩,⟨Z660,Z1765,(R u63 Z2392 63),Z3716⟩,⟨(R Z829 u96 96),Z1959,Z2710,Z3863⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4053,(R u69 Z275 69),(R u69 Z275 69)⟩,Z1236,(R u98 Z2151 98),(R Z3016 u114 114)⟩,⟨Z531,Z1458,(R Z2300 u61 61),Z3488⟩,⟨Z719,(R u34 Z1811 34),(R u128 Z2473 128),Z3758⟩,⟨(R u18 Z972 18),Z2011,Z2762,Z3895⟩⟩,⟨⟨⟨Z335,(R (R Z4076 u32 32) u96 96),Z335,Z335⟩,(R u18 Z1303 18),(R Z2193 u59 59),Z3195⟩,⟨Z595,Z1507,Z2339,Z3575⟩,⟨Z750,(R (R Z1875 u5 5) u33 33),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3791⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),Z2039,Z2859,Z3924⟩⟩,⟨⟨⟨Z398,Z4123,Z398,Z398⟩,(R Z1366 u59 59),Z2228,(R u128 (R u127 Z3291 127) 128)⟩,⟨Z622,(R Z1552 u96 96),Z2364,Z3639⟩,⟨Z790,(R u34 Z1911 34),Z2653,Z3831⟩,⟨(R u18 Z1089 18),Z2061,Z2932,Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4034,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1198,(R (R Z2115 u73 73) u97 97),Z2977⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4163,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1428,Z2258,Z3392⟩,⟨Z674,Z1777,(R u63 Z2399 63),Z3722⟩,⟨(R u82 Z910 82),(R Z1979 u55 55),(R (R Z2726 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,Z1248,(R u98 Z2158 98),Z3087⟩,⟨Z548,(R Z1471 u61 61),(R (R Z2325 u111 111) u125 125),Z3496⟩,⟨Z723,(R u98 Z1828 98),(R u128 Z2478 128),Z3762⟩,⟨(R u18 Z985 18),Z2016,(R Z2776 u50 50),Z3902⟩⟩,⟨⟨⟨(R u87 (R u69 Z342 69) 87),Z4104,(R u87 (R u69 Z342 69) 87),(R u87 (R u69 Z342 69) 87)⟩,(R u82 Z1322 82),Z2200,(R (R Z3200 u61 61) u64 64)⟩,⟨Z600,Z1519,Z2344,Z3585⟩,⟨(R (R Z773 u95 95) u111 111),(R u69 Z1882 69),(R (R Z2619 u55 55) u59 59),Z3803⟩,⟨(R u87 Z1053 87),Z2043,(R (R Z2884 u55 55) u64 64),Z3930⟩⟩,⟨⟨⟨Z402,Z4129,Z402,Z402⟩,Z1375,Z2232,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z630,(R (R Z1574 u23 23) u32 32),Z2371,Z3651⟩,⟨Z805,(R u34 Z1922 34),Z2664,Z3839⟩,⟨(R u82 Z1109 82),Z2065,(R (R Z2938 u59 59) u61 61),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3966 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1121 82),Z2077,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z411 1),Z4137,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1393 u95 95) u123 123),Z2240,Z3321⟩,⟨Z647,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2378,Z3683⟩,⟨Z814,(R u98 Z1942 98),Z2681,Z3848⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4041,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u87 Z1214 87),(R u34 Z2125 34),Z2992⟩,⟨Z519,(R Z1441 u96 96),Z2269,Z3456⟩,⟨Z695,(R (R Z1795 u67 67) u97 97),Z2448,Z3737⟩,⟨(R (R Z940 u17 17) u23 23),Z1991,(R Z2751 u125 125),Z3880⟩⟩,⟨⟨⟨Z309,(R (R Z4067 u32 32) u96 96),Z309,Z309⟩,Z1274,Z2170,(R (R Z3096 u59 59) u64 64)⟩,⟨(R (R Z564 u67 67) u73 73),Z1490,Z2330,Z3521⟩,⟨Z736,(R u98 Z1839 98),Z2499,Z3771⟩,⟨(R u82 Z1007 82),Z2021,Z2787,Z3913⟩⟩,⟨⟨⟨Z363,Z4111,Z363,Z363⟩,(R u82 Z1331 82),(R Z2220 u123 123),(R u128 Z3218 128)⟩,⟨Z614,Z1535,Z2356,Z3606⟩,⟨Z778,(R u69 Z1893 69),Z2636,Z3816⟩,⟨(R u87 (R u69 Z1065 69) 87),Z2052,(R u128 Z2903 128),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3972,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u87 Z1167 87),(R Z2089 u33 33),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4153,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1404,Z2247,Z3333⟩,⟨Z654,Z1754,(R u63 Z2385 63),Z3691⟩,⟨(R Z826 u96 96),(R u98 Z1950 98),(R Z2699 u114 114),Z3859⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4048,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1227,(R u34 Z2137 34),Z2998⟩,⟨Z528,Z1452,Z2285,Z3464⟩,⟨Z713,(R u34 Z1801 34),(R Z2458 u64 64),Z3745⟩,⟨(R u87 Z961 87),(R (R Z2008 u111 111) u119 119),Z2756,Z3884⟩⟩,⟨⟨⟨(R u87 (R u69 Z329 69) 87),(R (R Z4073 u32 32) u96 96),(R u87 (R u69 Z329 69) 87),(R u87 (R u69 Z329 69) 87)⟩,Z1288,Z2185,(R Z3121 u123 123)⟩,⟨Z588,(R (R Z1497 u95 95) u125 125),Z2335,Z3547⟩,⟨Z747,Z1854,Z2525,Z3786⟩,⟨(R u82 Z1011 82),Z2029,(R Z2802 u114 114),Z3918⟩⟩,⟨⟨⟨Z392,Z4115,Z392,Z392⟩,Z1344,Z2224,(R Z3228 u125 125)⟩,⟨Z618,(R Z1548 u96 96),Z2361,Z3633⟩,⟨Z784,Z1905,(R (R Z2646 u119 119) u123 123),Z3828⟩,⟨(R u18 Z1081 18),Z2057,Z2912,(R (R Z3946 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z185,Z3978,Z185,Z185⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),Z2102,Z2969⟩,⟨⟨Z498,Z4158,Z498,Z498⟩,(R Z1420 u32 32),Z2254,Z3341⟩,⟨(R u69 Z664 69),Z1766,(R u63 Z2394 63),Z3718⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1962,(R (R Z2721 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4055,(R u69 Z276 69),(R u69 Z276 69)⟩,Z1239,(R u98 Z2152 98),(R Z3017 u114 114)⟩,⟨Z532,Z1464,(R Z2302 u61 61),Z3489⟩,⟨Z720,(R u34 Z1813 34),(R u128 Z2475 128),Z3759⟩,⟨(R u18 Z974 18),Z2013,Z2767,Z3896⟩⟩,⟨⟨⟨(R u87 Z336 87),(R (R Z4077 u32 32) u96 96),(R u87 Z336 87),(R u87 Z336 87)⟩,(R u18 Z1306 18),(R Z2195 u59 59),Z3196⟩,⟨Z597,Z1508,Z2341,Z3578⟩,⟨Z751,(R (R Z1877 u5 5) u33 33),Z2594,Z3799⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),Z2040,(R (R Z2880 u55 55) u64 64),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨Z399,Z4124,Z399,Z399⟩,(R Z1367 u59 59),Z2229,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z624,(R u63 Z1566 63),Z2365,Z3641⟩,⟨Z792,(R u34 Z1916 34),Z2654,Z3833⟩,⟨(R u18 Z1094 18),Z2062,(R (R Z2933 u59 59) u61 61),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z4035 u32 32) u96 96),(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1201,(R (R Z2116 u73 73) u97 97),Z2978⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,Z1429,Z2259,Z3397⟩,⟨Z675,Z1778,(R u63 Z2401 63),Z3724⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1982 u55 55),(R (R Z2747 u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨Z288,Z4061,Z288,Z288⟩,Z1254,(R u98 Z2160 98),Z3091⟩,⟨Z557,(R Z1472 u61 61),(R (R Z2326 u111 111) u125 125),Z3498⟩,⟨Z724,(R u98 Z1829 98),(R u128 Z2480 128),Z3763⟩,⟨(R u82 Z997 82),Z2017,(R Z2778 u50 50),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u87 Z346 87),Z4105,(R u87 Z346 87),(R u87 Z346 87)⟩,(R u82 Z1323 82),Z2205,(R (R Z3201 u61 61) u64 64)⟩,⟨Z606,Z1520,Z2345,Z3589⟩,⟨(R (R Z774 u95 95) u111 111),Z1886,(R (R Z2620 u55 55) u59 59),Z3805⟩,⟨(R u69 Z1057 69),Z2044,Z2898,Z3931⟩⟩,⟨⟨⟨Z403,Z4131,Z403,Z403⟩,Z1381,Z2233,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z631,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2374,Z3661⟩,⟨Z807,(R u34 Z1924 34),Z2665,Z3840⟩,⟨(R u82 Z1113 82),Z2067,Z2946,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),Z3969,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u87 Z1156 87),Z2080,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4138,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1394,Z2241,Z3325⟩,⟨Z648,Z1746,Z2379,Z3684⟩,⟨Z816,(R u98 Z1943 98),Z2682,Z3849⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4044,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u87 Z1215 87),(R u34 Z2128 34),Z2994⟩,⟨Z522,(R Z1442 u96 96),Z2275,Z3460⟩,⟨Z701,(R (R Z1796 u67 67) u97 97),Z2450,Z3738⟩,⟨(R u87 Z948 87),Z1997,(R (R Z2752 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨Z318,(R (R Z4068 u32 32) u96 96),Z318,Z318⟩,(R (R Z1282 u73 73) u81 81),Z2172,(R u128 Z3109 128)⟩,⟨Z565,(R Z1494 u95 95),Z2331,Z3524⟩,⟨Z738,(R u98 Z1840 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3773⟩,⟨(R u82 Z1008 82),Z2025,Z2788,Z3914⟩⟩,⟨⟨⟨Z373,Z4112,Z373,Z373⟩,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),(R u128 Z3219 128)⟩,⟨Z615,Z1536,Z2357,Z3613⟩,⟨Z779,(R u69 Z1894 69),(R (R Z2641 u119 119) u123 123),Z3823⟩,⟨(R u69 Z1069 69),Z2053,Z2904,Z3940⟩⟩⟩,⟨⟨⟨⟨Z146,Z3975,Z146,Z146⟩,(R (R u87 Z1176 87) u95 95),Z2091,Z2965⟩,⟨⟨Z460,Z4155,Z460,Z460⟩,Z1410,Z2250,Z3335⟩,⟨(R u69 Z658 69),Z1763,(R u63 Z2388 63),Z3697⟩,⟨(R Z827 u96 96),Z1955,Z2700,Z3860⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4049,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R Z1234 u96 96),(R u98 Z2145 98),Z3001⟩,⟨Z529,Z1453,(R Z2297 u61 61),Z3465⟩,⟨Z716,(R u34 Z1802 34),(R Z2459 u64 64),Z3749⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),Z2757,Z3885⟩⟩,⟨⟨⟨(R u69 Z330 69),(R (R Z4074 u32 32) u96 96),(R u69 Z330 69),(R u69 Z330 69)⟩,(R u18 Z1297 18),(R Z2191 u59 59),Z3177⟩,⟨Z590,(R (R Z1499 u95 95) u125 125),Z2336,Z3572⟩,⟨Z748,Z1860,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3787⟩,⟨Z1023,Z2031,(R Z2804 u114 114),Z3919⟩⟩,⟨⟨⟨Z393,Z4119,Z393,Z393⟩,(R Z1363 u59 59),Z2226,(R u63 Z3246 63)⟩,⟨Z619,(R Z1549 u96 96),Z2362,Z3635⟩,⟨Z786,(R u34 Z1906 34),Z2647,Z3829⟩,⟨(R u18 Z1083 18),Z2058,Z2920,Z3949⟩⟩⟩,⟨⟨⟨⟨Z187,Z3979,Z187,Z187⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2112 u73 73) u97 97),Z2971⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4160,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1423,Z2256,Z3382⟩,⟨(R Z667 u73 73),(R Z1768 u33 33),(R u63 Z2396 63),Z3719⟩,⟨(R u82 Z906 82),Z1965,(R (R Z2722 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4056,(R u69 Z277 69),(R u69 Z277 69)⟩,Z1242,(R u98 Z2154 98),Z3071⟩,⟨Z544,(R Z1469 u61 61),Z2307,Z3491⟩,⟨Z721,(R u98 Z1826 98),Z2476,Z3760⟩,⟨(R u18 Z981 18),Z2014,Z2768,Z3897⟩⟩,⟨⟨⟨(R u87 (R u69 Z340 69) 87),(R (R Z4078 u32 32) u96 96),(R u87 (R u69 Z340 69) 87),(R u87 (R u69 Z340 69) 87)⟩,(R u82 Z1316 82),(R Z2196 u59 59),(R (R Z3198 u61 61) u64 64)⟩,⟨Z598,Z1509,Z2342,Z3579⟩,⟨Z755,Z1880,(R (R Z2615 u55 55) u59 59),Z3800⟩,⟨(R u87 Z1051 87),Z2041,(R (R Z2881 u55 55) u64 64),Z3928⟩⟩,⟨⟨⟨Z400,Z4127,Z400,Z400⟩,Z1369,Z2230,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z625,(R u63 Z1569 63),Z2368,Z3642⟩,⟨Z795,(R u34 Z1917 34),Z2655,Z3835⟩,⟨(R u82 Z1103 82),Z2063,(R (R Z2934 u59 59) u61 61),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4038,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R (R Z1203 u23 23) u32 32),Z2117,(R Z2989 u50 50)⟩,⟨⟨Z513,Z4166,Z513,Z513⟩,Z1430,Z2262,Z3399⟩,⟨Z680,Z1780,(R u63 Z2402 63),Z3726⟩,⟨Z917,(R Z1983 u55 55),(R (R Z2748 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4062,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1262,(R u98 Z2161 98),(R (R Z3092 u59 59) u64 64)⟩,⟨(R (R Z559 u67 67) u73 73),(R Z1473 u61 61),(R Z2327 u125 125),Z3505⟩,⟨Z726,(R u98 Z1836 98),(R u128 Z2481 128),Z3764⟩,⟨(R u82 Z998 82),Z2018,Z2781,Z3906⟩⟩,⟨⟨⟨Z353,Z4108,Z353,Z353⟩,(R u82 Z1325 82),Z2211,(R u128 Z3215 128)⟩,⟨Z610,Z1532,Z2348,Z3591⟩,⟨(R (R Z775 u95 95) u111 111),(R u69 Z1887 69),Z2623,Z3806⟩,⟨Z1058,Z2045,(R u128 Z2899 128),Z3935⟩⟩,⟨⟨⟨Z404,Z4132,Z404,Z404⟩,(R (R Z1389 u95 95) u123 123),Z2235,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z634,(R u98 Z1735 98),Z2375,Z3670⟩,⟨Z808,(R u98 Z1932 98),(R Z2671 u50 50),Z3841⟩,⟨(R u82 Z1114 82),Z2070,Z2947,Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
