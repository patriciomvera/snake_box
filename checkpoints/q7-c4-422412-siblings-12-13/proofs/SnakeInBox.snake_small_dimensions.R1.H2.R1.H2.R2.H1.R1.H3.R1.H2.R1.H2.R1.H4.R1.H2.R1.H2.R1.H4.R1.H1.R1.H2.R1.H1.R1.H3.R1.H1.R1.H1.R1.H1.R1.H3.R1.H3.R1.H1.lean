import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2568496 : Store4 := (node (node (node (node (node (lf 155655) (lf 1071952929991475342) (lf 122609976631447) (lf 3260709)) (node (lf 79174434898054) (lf 12282388631) (lf 121510733455517) (lf 3211609)) (node (lf 3959644171) (lf 139100905971869) (lf 1071986469458493610) (lf 3506559)) (node (lf 10846892702916925472774) (lf 14027432139) (lf 8255332459) (lf 11677491246))) (node (node (lf 9597689991) (lf 105564995961000) (lf 14564384981) (lf 3522863)) (node (lf 5570256915) (lf 1581209) (lf 2883672) (lf 3162467)) (node (lf 981886983818403978) (lf 11953940565911115726914) (lf 24696946792) (lf 10200834072)) (node (lf 7046832169) (lf 63228026200147) (lf 139104664527069) (lf 133053121708086))) (node (node (lf 1812062219) (lf 102816619585683) (lf 12765696388745191374922) (lf 3350935)) (node (lf 954862087250813074) (lf 103916399648939) (lf 15638225063) (lf 3375473)) (node (lf 8117414157133615890572) (lf 117661167575174) (lf 134706483716275) (lf 102265050841116)) (node (lf 58827026554891) (lf 981902380739747986) (lf 3195139) (lf 128655746220096))) (node (node (lf 9887797121271134789642) (lf 12148170901) (lf 999919527894007962) (lf 3162443)) (node (lf 118209782145171) (lf 68723570860061) (lf 1925227) (lf 3449251)) (node (lf 1400995) (lf 7181393995) (lf 16980549845) (lf 12886237248)) (node (lf 7315267629) (lf 65426915254355) (lf 3178773) (lf 15369715802)))) (node (node (node (lf 1204359) (lf 35737416622121) (lf 8191327264458147414166) (lf 3211559)) (node (lf 6493974569610265067656) (lf 12282405017) (lf 139103053717661) (lf 3490139)) (node (lf 50031738707979) (lf 175926223011888) (lf 8389501035) (lf 9663963152)) (node (lf 11745435815) (lf 14832771277) (lf 8255266875) (lf 15369355310))) (node (node (lf 11208351879) (lf 63225610018867) (lf 14564384921) (lf 3408183)) (node (lf 14161191059) (lf 33539064487963) (lf 16309379299) (lf 3178857)) (node (lf 10478164998020038606860) (lf 1745101) (lf 65428794531939) (lf 102264782405656)) (node (lf 1450153) (lf 63228026183699) (lf 139104597410012) (lf 117660227125306))) (node (node (lf 5033385995) (lf 6863008549520194945170) (lf 122610379350227) (lf 3473729)) (node (lf 3691192343) (lf 103366643826858) (lf 15235342503) (lf 3506545)) (node (lf 19193315342) (lf 4899528713) (lf 134156727894194) (lf 10469810204)) (node (lf 102816082649227) (lf 7852433491) (lf 3326211) (lf 14630469699))) (node (node (lf 1171471) (lf 16443220149) (lf 8389369947) (lf 3408207)) (node (lf 1261021641035644936) (lf 68723839311901) (lf 58830516477995) (lf 3309947)) (node (lf 434211) (lf 99740291233316286277107722) (lf 7986896951) (lf 14631067738)) (node (lf 26941189316623) (lf 65426915254295) (lf 3522841) (lf 15704342629)))) (node (node (node (lf 1335443) (lf 3288719377) (lf 999917328870719638) (lf 3195179)) (node (lf 7674638256168252850312) (lf 12282306713) (lf 1135028616763703452) (lf 3318163)) (node (lf 102814874558603) (lf 21475369008) (lf 8389500973) (lf 105562780467216)) (node (lf 12282355879) (lf 15906480269) (lf 68727732019293) (lf 102266795671606))) (node (node (lf 13356032135) (lf 63225878437907) (lf 1794139) (lf 3359035)) (node (lf 12013756563) (lf 67624059232283) (lf 860261) (lf 3359083)) (node (lf 121508719730843) (lf 1630279) (lf 65428660183091) (lf 10201374744)) (node (lf 1908905) (lf 120410953392339) (lf 1139544861982818492) (lf 128655343566906))) (node (node (lf 10403045515) (lf 8929061901273685835922) (lf 121510733439131) (lf 3178821)) (node (lf 5838659603) (lf 102816283967642) (lf 127558517047462) (lf 3277173)) (node (lf 106113677893777) (lf 15638012103) (lf 68727329415221) (lf 138548935098396)) (node (lf 837765199679471754) (lf 16443416787) (lf 3514795) (lf 16912449603))) (node (node (lf 3154255887) (lf 65424633258007) (lf 68725718605853) (lf 3539279)) (node (lf 1269787) (lf 106115557187741) (lf 13355992207901063725098) (lf 3416479)) (node (lf 1482915) (lf 128657491853515) (lf 2007273) (lf 15704809578)) (node (lf 1360112928808026126) (lf 12617969311018801217558) (lf 3408159) (lf 16912449637)))) (node (node (node (lf 1543626759) (lf 106114751783081) (lf 5973401625) (lf 3359023)) (node (lf 1812127763) (lf 1581237) (lf 14967062742) (lf 3473761)) (node (lf 120409073868939) (lf 614467) (lf 138554371768524) (lf 128652524994576)) (node (lf 1384489) (lf 22414934030) (lf 14020088513050675347548) (lf 119858981978166))) (node (node (lf 900812294652502150) (lf 100617462112403) (lf 51133398212635) (lf 3522875)) (node (lf 29138736029715) (lf 11585104750433446281258) (lf 1908965) (lf 3539307)) (node (lf 8117288054694580748428) (lf 14430052551) (lf 111830139851395719213367346) (lf 138548666662936)) (node (lf 58827026571307) (lf 133605361377491) (lf 1958111) (lf 117660629778496))) (node (node (lf 13624369291) (lf 4094074901) (lf 999920078253867210) (lf 3342661)) (node (lf 118207768879251) (lf 35738222026781) (lf 1621353596925313064) (lf 3211639)) (node (lf 352291) (lf 15638012041) (lf 16443662549) (lf 12215148598)) (node (lf 4094009387) (lf 16443482325) (lf 3195149) (lf 128657222615126))) (node (node (lf 122887) (lf 1396180759362289686) (lf 6241755165) (lf 3424599)) (node (lf 6107144219) (lf 139100906021021) (lf 130307900334283) (lf 3383707)) (node (lf 125356406538402) (lf 6241755211) (lf 8389615731) (lf 16912769148)) (node (lf 1071953480082866342) (lf 122610110882003) (lf 3522847) (lf 138554706460786))))) (node (node (node (node (lf 548871) (lf 1450033) (lf 118211661586583) (lf 3309861)) (node (lf 1187857) (lf 12282290327) (lf 139103053766861) (lf 3359067)) (node (lf 6107127819) (lf 864795044787683484) (lf 1062978719843958954) (lf 3539327)) (node (lf 10846928731713944436742) (lf 14832738507) (lf 8255332443) (lf 117659421818926))) (node (node (lf 11208302727) (lf 105564995911824) (lf 119311441764505) (lf 3162419)) (node (lf 82814444134824463330082835) (lf 1384601) (lf 1859683) (lf 3195235)) (node (lf 981886983751221386) (lf 1679561) (lf 24696946736) (lf 10939990040)) (node (lf 11879653543) (lf 63228026216531) (lf 139104664527037) (lf 138550679928886))) (node (node (lf 2885804043) (lf 133603213631667) (lf 12765696388745191374874) (lf 3375425)) (node (lf 1237015) (lf 103916399648923) (lf 16040927431) (lf 3408241)) (node (lf 1812127759) (lf 1646665) (lf 134706483585203) (lf 105563585773596)) (node (lf 90067113590792198824411146) (lf 1089988771796639890) (lf 3227907) (lf 133053792796736))) (node (node (lf 112710479126669) (lf 16443154611) (lf 1810525) (lf 3195211)) (node (lf 118209782145159) (lf 35738221977629) (lf 59930565173323) (lf 3162491)) (node (lf 1466531) (lf 6107521035) (lf 16980549813) (lf 14362001443)) (node (lf 7315365933) (lf 48934106587159) (lf 3211543) (lf 128657491050586)))) (node (node (node (lf 1335431) (lf 3288719401) (lf 999917878962176150) (lf 3309863)) (node (lf 7674566190327676371080) (lf 1499317) (lf 139103053652125) (lf 3539291)) (node (lf 85232590957988797898440714) (lf 175926223011888) (lf 7315742765) (lf 95667175669776)) (node (lf 12282306727) (lf 15906513101) (lf 8255135803) (lf 128654538260526))) (node (node (lf 13355835527) (lf 32439284424723) (lf 14564368537) (lf 3424567)) (node (lf 10403111059) (lf 67624059232307) (lf 1089999767986790562) (lf 3211625)) (node (lf 121506840682651) (lf 1876173) (lf 65428794531923) (lf 105563317338136)) (node (lf 11879653513) (lf 102157552558725185994768402) (lf 139104597409980) (lf 119859250413626))) (node (node (lf 5033517067) (lf 8929061901273753084066) (lf 122610379350219) (lf 3506497)) (node (lf 5838675991) (lf 103366643826842) (lf 16040648871) (lf 3539313)) (node (lf 157231907782670) (lf 7047159881) (lf 134156727763122) (lf 15369207836)) (node (lf 129205167055019) (lf 6241853525) (lf 3350935) (lf 1876035))) (node (node (lf 1140973575) (lf 1499191) (lf 6241869853) (lf 3440975)) (node (lf 1261056275853262868) (lf 95509714816837451367415836) (lf 67627146371115) (lf 3342715)) (node (lf 368681) (lf 129207314784459) (lf 7986667575) (lf 1876003)) (node (lf 1360113478899417126) (lf 65426781003799) (lf 3244315) (lf 15705350250)))) (node (node (node (lf 89070240874630) (lf 4362477613) (lf 1777753) (lf 3244331)) (node (lf 7674638256168252833928) (lf 1499305) (lf 1135028616763637916) (lf 3375457)) (node (lf 120407060603019) (lf 12953460897) (lf 110016824868412175078228012) (lf 117657408552976)) (node (lf 11745419399) (lf 5033746447) (lf 68727329366109) (lf 105565330604086))) (node (node (lf 9740205152083120300038) (lf 92487031301390908245950482) (lf 51133398278219) (lf 3391803)) (node (lf 14161240211) (lf 67623924949019) (lf 893029) (lf 3391851)) (node (lf 121508719763613) (lf 5839069255) (lf 65428660052019) (lf 15369175064)) (node (lf 15637749897) (lf 133605092925651) (lf 1139544861982818492) (lf 133053390143546))) (node (node (lf 11476787339) (lf 1482805) (lf 122610245066955) (lf 3195205)) (node (lf 3691175943) (lf 1548349) (lf 130857454583974) (lf 3309941)) (node (lf 105563922071704) (lf 13490512009) (lf 13724904574675183108148) (lf 11677319203)) (node (lf 1053944579064422562) (lf 14295916693) (lf 3547567) (lf 119861129461846))) (node (node (lf 3154239499) (lf 65424633159703) (lf 8389369941) (lf 3277139)) (node (lf 1946378259) (lf 139101174472891) (lf 13355992207350703931434) (lf 3473789)) (node (lf 1482921) (lf 119860459298954) (lf 2007257) (lf 16241279011)) (node (lf 131403519221931) (lf 12618104419557713788950) (lf 3440927) (lf 16913309820)))) (node (node (node (lf 4764852231) (lf 97318524493969) (lf 5973385241) (lf 3408175)) (node (lf 3422740499) (lf 1482905) (lf 23623073880) (lf 3490145)) (node (lf 837755303000948874) (lf 680003) (lf 1958123) (lf 133050571571216)) (node (lf 3288670247) (lf 183623408467982) (lf 14020088513050675347516) (lf 12214640694))) (node (node (lf 1812045835) (lf 133602945179827) (lf 67626206978075) (lf 3178813)) (node (lf 10182981059645553156114) (lf 11585104750433446281242) (lf 1941733) (lf 3178861)) (node (lf 8117414157133615939732) (lf 118210990497927) (lf 111830139851395719213236274) (lf 10469269532)) (node (lf 58827831877675) (lf 120410953375891) (lf 1949918) (lf 119859653066816))) (node (node (lf 13624500363) (lf 7852236853) (lf 999920078253867162) (lf 3162439)) (node (lf 100615582834823) (lf 68723839311931) (lf 1908937) (lf 3252619)) (node (lf 417827) (lf 1663051) (lf 16443662517) (lf 12482723875)) (node (lf 3020251149) (lf 9003002018649834406036) (lf 3457297) (lf 133055269191766))) (node (node (lf 385039) (lf 1396180759362191382) (lf 8389369885) (lf 3490135)) (node (lf 50031738724379) (lf 106115557138589) (lf 131407411962027) (lf 3408255)) (node (lf 1368103) (lf 7315497035) (lf 8389615723) (lf 100067235512366)) (node (lf 8781442908838841073806) (lf 119311441748167) (lf 3178789) (lf 8781442908838841073806))))) (node (node (node (node (lf 9518817198302440800262) (lf 35737416622125) (lf 122609976533143) (lf 3326245)) (node (lf 1225005488064806924) (lf 100617260679318) (lf 121510733389981) (lf 3391835)) (node (lf 6107389979) (lf 1135012671898681500) (lf 1071985919098699946) (lf 83572547584016)) (node (lf 100617059377319) (lf 15906480331) (lf 8255332411) (lf 119858445107246))) (node (node (lf 13355786375) (lf 1466419) (lf 14564384969) (lf 3309875)) (node (lf 10403094675) (lf 864791196094234776) (lf 13060772240729089523746) (lf 3309923)) (node (lf 1286173) (lf 1745097) (lf 24696913968) (lf 95667712540696)) (node (lf 1384615) (lf 50033618214931) (lf 139104664395965) (lf 105565599039546))) (node (node (lf 5033287691) (lf 133602945163411) (lf 12765696388745191309338) (lf 3408193)) (node (lf 1677910035) (lf 103916399583387) (lf 15637995687) (lf 3457393)) (node (lf 19193348118) (lf 5973286983) (lf 133605898215603) (lf 117658213859356)) (node (lf 90068884478223274941366282) (lf 1089990970819895442) (lf 3260675) (lf 138551351017536))) (node (node (lf 112159850864778) (lf 1548469) (lf 6241869909) (lf 3342667)) (node (lf 819738705199775878) (lf 68723839311925) (lf 67627280851019) (lf 3187075)) (node (lf 1859747) (lf 7181262859) (lf 9298262528114529304756) (lf 14362632278)) (node (lf 1433647) (lf 65426915254343) (lf 3375385) (lf 133055537627226)))) (node (node (node (lf 1204363) (lf 35737416622097) (lf 972895731106496662) (lf 3326247)) (node (lf 7674638247921714299016) (lf 12953510057) (lf 1135028616763703500) (lf 3244381)) (node (lf 102814874558611) (lf 21475369020) (lf 68726792478765) (lf 100065222246416)) (node (lf 11342766215) (lf 15906611405) (lf 114248065300118170422165562) (lf 133052584837166))) (node (node (lf 11208417415) (lf 63225878470707) (lf 14564270233) (lf 3506487)) (node (lf 12013723795) (lf 33539064422427) (lf 1876069) (lf 3309929)) (node (lf 86322065875085) (lf 1876181) (lf 65428794531891) (lf 117657945423896)) (node (lf 15637815465) (lf 102158438002440724053245970) (lf 139104597278908) (lf 12483076154))) (node (node (lf 10403029131) (lf 8929043885775664726162) (lf 122610379350171) (lf 3522881)) (node (lf 47832447000599) (lf 103366643761306) (lf 130857454813382) (lf 3391859)) (node (lf 88521223381137) (lf 7047028745) (lf 133605831098546) (lf 128653330300956)) (node (lf 129204361715851) (lf 14564368595) (lf 3449251) (lf 15704342595))) (node (node (lf 3154255887) (lf 30239992635415) (lf 68725718605909) (lf 3457359)) (node (lf 1261056275853262856) (lf 95509714830349899516968988) (lf 13355992207901063921738) (lf 3375485)) (node (lf 10773348927599370633250) (lf 120410282221707) (lf 1684411689229533238) (lf 1335397)) (node (lf 1360113478899417102) (lf 65426780905495) (lf 3391773) (lf 16241279077)))) (node (node (node (lf 1105927) (lf 4362477609) (lf 5973401685) (lf 3309867)) (node (lf 1204243) (lf 1499289) (lf 1135028616360984732) (lf 3408225)) (node (lf 120409073885339) (lf 106115489988768) (lf 139104127639757) (lf 119856431841296)) (node (lf 12282290311) (lf 22414966854) (lf 68727329235005) (lf 12214362166))) (node (node (lf 84122371432583) (lf 92487031319405306755432466) (lf 67626206978131) (lf 3473723)) (node (lf 14161436819) (lf 67623924883483) (lf 958565) (lf 3457387)) (node (lf 121508719730837) (lf 5839052807) (lf 67627683307571) (lf 128653061865496)) (node (lf 1400875) (lf 118211795902611) (lf 1007735) (lf 138550948364346))) (node (node (lf 13624270987) (lf 4094074931) (lf 122610245066907) (lf 3227973)) (node (lf 5838921751) (lf 35738222026805) (lf 130857051930790) (lf 3342709)) (node (lf 105563922038928) (lf 14564335817) (lf 13724936101521842143284) (lf 11678277678)) (node (lf 1053937981793255562) (lf 14832836821) (lf 3383707) (lf 14362124374))) (node (node (lf 122891) (lf 1396146124410372118) (lf 6241820701) (lf 3342675)) (node (lf 1946378251) (lf 103916399665309) (lf 131407546245323) (lf 3539325)) (node (lf 1876137) (lf 128656552321162) (lf 1908953) (lf 16241680498)) (node (lf 97318524477583) (lf 12618104419557713690646) (lf 3473695) (lf 133056611369066)))) (node (node (node (lf 2617434119) (lf 106114751783057) (lf 5973286937) (lf 3457327)) (node (lf 5570224147) (lf 12953395353) (lf 23623073880) (lf 3514795)) (node (lf 981870491076804746) (lf 811075) (lf 16040943791) (lf 138548129792016)) (node (lf 7046766631) (lf 14027423944) (lf 14020088513050675216444) (lf 15369420854))) (node (node (lf 2885787659) (lf 133603213615283) (lf 67626072694811) (lf 3277117)) (node (lf 86321931657363) (lf 11585104750433446215706) (lf 2007269) (lf 3244397)) (node (lf 8117414157133615939724) (lf 13490512007) (lf 111830139851395168316571698) (lf 95667980976156)) (node (lf 32438747488267) (lf 133605092909203) (lf 3162371) (lf 12885729344))) (node (node (lf 7453250302387237781643) (lf 1482931) (lf 999920078253801626) (lf 3211591)) (node (lf 118207768879239) (lf 68723570860085) (lf 1908905) (lf 3277175)) (node (lf 811043) (lf 6107537483) (lf 139104664576213) (lf 12483584058)) (node (lf 7315234859) (lf 1761367) (lf 3522833) (lf 138552827412566))) (node (node (lf 96216999387275) (lf 11437512780695877238806) (lf 105181121517887267174711324) (lf 3539287)) (node (lf 3959644179) (lf 139101174472885) (lf 1071986469458690250) (lf 3441023)) (node (lf 30239724216359) (lf 7315628109) (lf 8389615707) (lf 102266258800686)) (node (lf 1071953480082866318) (lf 122610110881991) (lf 3195173) (lf 1071953480082866318))))) (node (node (node (node (lf 1138823) (lf 3288719405) (lf 999917878962176198) (lf 3162407)) (node (lf 1225005488064806920) (lf 12953510069) (lf 139103053766813) (lf 3473755)) (node (lf 50031738707987) (lf 1581121) (lf 1941613) (lf 85771570872336)) (node (lf 96218610196615) (lf 13758980237) (lf 8255266907) (lf 11677769774))) (node (node (lf 10134610055) (lf 32439284441139) (lf 119311441666201) (lf 3359031)) (node (lf 12013707411) (lf 1531963) (lf 13060808269526108487714) (lf 3342691)) (node (lf 51131384569877) (lf 1876169) (lf 1990771) (lf 100065759117336)) (node (lf 11342766217) (lf 63227757748243) (lf 139104127525053) (lf 12482797626))) (node (node (lf 2885902347) (lf 133603213598867) (lf 12765696388194831515674) (lf 3440961)) (node (lf 1677910023) (lf 102816351084699) (lf 16040878279) (lf 3482023)) (node (lf 19193348110) (lf 7047028807) (lf 134156727894226) (lf 119857237147676)) (node (lf 90068884532266470469812234) (lf 6241820755) (lf 3293443) (lf 14362001475))) (node (node (lf 112160656171146) (lf 2007221) (lf 6241869901) (lf 3359055)) (node (lf 1253401) (lf 68723839311917) (lf 59930564976683) (lf 3219847)) (node (lf 368675) (lf 58829979607051) (lf 7986896983) (lf 14630469667)) (node (lf 26941189349415) (lf 48934106488855) (lf 3424537) (lf 138553095848026)))) (node (node (node (lf 1335435) (lf 4362477615) (lf 999917878962077846) (lf 3162411)) (node (lf 7674638256168252850316) (lf 1581239) (lf 995415378645057692) (lf 3342685)) (node (lf 120407060603027) (lf 175926223011888) (lf 8389501005) (lf 102264245534736)) (node (lf 100617059360903) (lf 14832738445) (lf 2072701) (lf 138550143057966))) (node (node (lf 13355901063) (lf 63225610002451) (lf 977398781112287384) (lf 3522871)) (node (lf 14161207443) (lf 67624059232299) (lf 827491) (lf 3342697)) (node (lf 103914386186389) (lf 125358554317000) (lf 65428660183123) (lf 119856968712216)) (node (lf 1384585) (lf 102158438020455122562727954) (lf 139104060407996) (lf 15369453626))) (node (node (lf 11476770955) (lf 8929061900174174208146) (lf 121510733439179) (lf 3547567)) (node (lf 3691175955) (lf 846779546229620890) (lf 130857454813350) (lf 3424627)) (node (lf 106113677893785) (lf 14564270279) (lf 2007157) (lf 133051376877596)) (node (lf 129205167022219) (lf 14832804051) (lf 3482023) (lf 16241279043))) (node (node (lf 139279) (lf 65424633258023) (lf 68725718605901) (lf 3490127)) (node (lf 7969714099905612644488) (lf 106115557187765) (lf 13355992207901063921706) (lf 3391869)) (node (lf 1384611) (lf 129207314768011) (lf 16443580633) (lf 15704342563)) (node (lf 1360113478899384334) (lf 12618104419557713788998) (lf 3359007) (lf 16242221170)))) (node (node (node (lf 1006706695) (lf 4362477585) (lf 5973401673) (lf 3326251)) (node (lf 1812111379) (lf 12953493657) (lf 14967070935) (lf 3440993)) (node (lf 120409073868947) (lf 581699) (lf 130307833233612) (lf 9664503824)) (node (lf 6715398561535624495238) (lf 22414966798) (lf 68726792364093) (lf 117659958689846))) (node (node (lf 110512261177481) (lf 102816619602099) (lf 51133398278171) (lf 3506491)) (node (lf 7748434236364146507923) (lf 11584825526706189451290) (lf 1876195) (lf 3506539)) (node (lf 121508719730829) (lf 12027664485213765386246) (lf 111830139851395719213367378) (lf 133051108442136)) (node (lf 32438747504683) (lf 133605361361107) (lf 25636585590) (lf 12885450816))) (node (node (lf 11476885643) (lf 7852171315) (lf 122610245001371) (lf 3293509)) (node (lf 84023517546404981246148614) (lf 35738222026797) (lf 1908841) (lf 3162487)) (node (lf 319523) (lf 15638143177) (lf 16980549875) (lf 12214255651)) (node (lf 1053944578863022218) (lf 16443449557) (lf 3326217) (lf 15369683030))) (node (node (lf 3154239495) (lf 1396180759362289702) (lf 8389369933) (lf 3359063)) (node (lf 3959660571) (lf 139100906021045) (lf 131407546245291) (lf 3359103)) (node (lf 1876149) (lf 1679437) (lf 16376463576) (lf 16912449571)) (node (lf 792729753094504590) (lf 12618104419007622332438) (lf 3490079) (lf 138554169589866)))) (node (node (node (lf 4764917767) (lf 106114751733905) (lf 12691760790363645214744) (lf 3506479)) (node (lf 3422773267) (lf 1581225) (lf 2883676) (lf 3539297)) (node (lf 981886983818403986) (lf 696393) (lf 1958063) (lf 85772107743256)) (node (lf 3288670217) (lf 1728595) (lf 14020088513050138345532) (lf 128655075131446))) (node (node (lf 5033271307) (lf 133602810945683) (lf 67626072629275) (lf 3326269)) (node (lf 99516339626131) (lf 11585104749883086422042) (lf 15638225095) (lf 3285391)) (node (lf 8117414155484147122316) (lf 14430036103) (lf 134706483716307) (lf 100066027552796)) (node (lf 58827831894059) (lf 133605361344659) (lf 3187075) (lf 15369502784))) (node (node (lf 1155085) (lf 12685058227) (lf 990912328639266970) (lf 3342663)) (node (lf 118209782161559) (lf 68723570860077) (lf 15638012073) (lf 3342711)) (node (lf 1368227) (lf 7181279307) (lf 139104664576181) (lf 12885426211)) (node (lf 4094042157) (lf 48934106587207) (lf 3424531) (lf 14630559834))) (node (node (lf 96216999387271) (lf 12282388647) (lf 139103053766869) (lf 3178841)) (node (lf 6107127827) (lf 139101174472861) (lf 1071986469458690218) (lf 3473791)) (node (lf 30239724199943) (lf 6241755149) (lf 8389615675) (lf 105564793733166)) (node (lf 1071953480082833550) (lf 122609976631495) (lf 3227941) (lf 1071953480082833550))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dfa3fdc4b30a25 0x1c423fec211042e 0x1c2e3fe870b041e 0x7b21aac355065d) (w 0x1be42f747fd80da 0x514400c6430fff 0x201637c86429007 0xc44326c5d30c99)) (q (w 0xc442e8864a900f 0x12a426648098bee 0x109e213832e9017 0x1a5a406c6f90c31) (w 0x1ffc34946978dc2 0x16da408c149101f 0x1a4a409c5d50dee 0x1be437b48158df2))) (q (q (w 0x128440bc5b70d26 0x18c637c86309033 0x186240dc1a50509 0x1be4360481d900a) (w 0x17e2410c6f7103f 0x1b6c35e48238ba6 0x144e19085130caa 0xb3235ec1cb0401)) (q (w 0x7b40788825836a 0x17542f78619028e 0x20a640686c0904f 0x16da415c20f0621) (w 0x174c381482d8e02 0x17d2417c5f90b6e 0x103a418c61d0d8e 0x16243d5483381ba)))) (q (q (q (w 0x4140a348358b0e 0x20e60df81ec906f 0x20ee0b182470025 0x8cc2fd86e50c45) (w 0xb6c185423382da 0x8e01180388c47 0x52241ec831028d 0x974124483f8192)) (q (w 0x210e31886429083 0x211616d830d0572 0x152a423c191099d 0x20040a448498aae) (w 0xbc43da484b861e 0xbe43d2484d8f8a 0x1a52426c84d05fe 0x4a427c6ef0de2))) (q (q (w 0x1a7434d48518eca 0x127c42ac64b10a7 0x2166363866c90af 0x187c337c69d0cdd) (w 0x21762e6862a90b7 0x191242fc80f093d 0x4a430c6ef0de2 0x1a0a431c10f0226)) (q (w 0x219e34988658df2 0x21a63d5857d0f69 0x18ca435c5d10c6d 0x21b62f886338de2) (w 0x1eaa435c86b0d11 0x4a431c75d10c6 0x43408887698ed2 0x1bb2431c863022a))))) (q (q (q (q (w 0x215c187486f90ca 0x21ce3bc801290e3 0x4a3b0c7610025 0x172c32c475d8eba) (w 0x16da43ac6050642 0x108c21346fd8dfa 0x21de1dc8406884f 0x7bc30ec5cf0c39)) (q (w 0x18640f748798c92 0x3408f46198baa 0x1be4313411f8242 0xaea43dc6430243) (w 0x1744316487d844a 0x22062fb827b10ff 0x220e25d84bd0b51 0x17cc442c6e10cf1))) (q (q (w 0x19da444c3f5110f 0x207c2f746778df2 0x222e42e85f28bdf 0x22363dc856b0f25) (w 0x18823acc7590025 0x221433546218ba6 0x22462b587a2911f 0xcba449c1910509)) (q (w 0x19dc34948958906 0x226637886ee912f 0x5e22e8c5d10bed 0x1d943c182ef0432) (w 0x167244dc7a90fae 0x1d940bc489d8af2 0x194419047658fae 0x12ec25e85aa913f)))) (q (q (q (w 0x1fcc3bc81789143 0x5b42e586048ef3 0x181625e85488b97 0xbcc16548a3896e) (w 0xb2c02b82c8914b 0x22a642a830e914f 0x22ae0af81630509 0x1f0a456c1cb0a01)) (q (w 0x1522457c7b90ace 0x12a427f48b18aae 0x22d643c830e9167 0x199a45bc19103fd) (w 0x22ee34988b98df2 0x15da45ec6f10d09 0x21642fa48bf8aae 0x522461c3991183))) (q (q (w 0x162c3f148899112 0x134a41ac8350f62 0x802462c1910a3e 0xb643a848c78322) (w 0x201437b48c985b6 0x1eca465c5b7061e 0x1e3a466c74f05b2 0x522467c73d05d2)) (q (w 0x1d5400948d19012 0x22ae455801291a7 0x235625b84bd0a8d 0x52246bc1c903f9) (w 0x102a46cc1ef1062 0x1c021dac423076a 0x522211c5f70d3a 0x173c36245f7905e)))))) (q (q (q (q (q (w 0x16428084aa8e03 0x237637c86b091b7 0xc4246fc20d0621 0x1b8436748e190f2) (w 0x13c02980888d9f 0x22640286b0809f 0xc32358c2410595 0x109c204480590c2)) (q (w 0x1b3437886288813 0x238e11282c88c53 0x239612e82650595 0x239e18688430575) (w 0x17ec474c6e50b79 0x704475c16d000a 0x1bc436641b98372 0x23b60df81f08d9b))) (q (q (w 0x23be0f6881d061d 0x16f62df85bd0009 0x166a2dfc8990d85 0xb4c18646c38a9e) (w 0x23ce165864311e3 0x18e2421c8430579 0x18c437645d38ba6 0x15c02c85048c73)) (q (w 0x14c02a850491eb 0x199e40f866691ef 0x173c324481f8a4a 0x23e60da82008b9f) (w 0x16b22e7c5cf0d89 0x14f2362c54f05a6 0x11fc44a48fb845a 0x9e247ec459112b)))) (q (q (q (w 0xb3243dc30d10f6 0x45c22d48ff88a2 0x240e36386b49203 0x24162d782690b51) (w 0x1aca483c22d0575 0x141c2d746b38de2 0xae2485c2d31213 0x20a40f6490d8ba6)) (q (w 0x173431582769053 0x18ae37286608b9b 0x167a330c2f30b59 0xee4230490f8a12) (w 0x244e28485229223 0xcba48ac2e10e85 0x153c2bb491787aa 0x15dc13385649233))) (q (q (w 0x247612f83029237 0xa9248cc4d71231 0x240c278491f84ba 0x248e41485229243) (w 0x167a391c7230025 0x19422eac5d50dda 0x1946190800511d2 0x23a6113822b11d5)) (q (w 0xa120b7c16f0025 0x90c16849258486 0x21d643a816c924f 0x15da494c2d30b5d) (w 0xd3c1a0492b89be 0x24be454849c925b 0x124624883290925 0x102a249c69d0d91))))) (q (q (q (q (w 0x109c41949318772 0x20ce1ec8546884f 0x21ea499c3b708b6 0x106424e487b8b6a) (w 0x137c2128576926b 0x24e60d88576926f 0x24ee208834f0815 0x24f61c4838f0119)) (q (w 0xfca459c51b1165 0x24fe2da8145110e 0x2506230838308b5 0x15324a1c0cb0289) (w 0x1bc42f849458486 0x205e40b849c928f 0x11044a4c8bd0df5 0xd8c328494b8b6e))) (q (q (w 0x1641ba436386ba 0x5224a6c45b08b2 0xc324a7c2791116 0x1754341495185d2) (w 0x22ec24d45d58882 0x14242764683872e 0xd4c01c49538af6 0x225c2504353804a)) (q (w 0x5124abc3f512ab 0xb6c3d14959820a 0x1a164a3868492b7 0x161c1b080f90889) (w 0x1ad43638686928f 0x1a1e1b084f30882 0x1ad613182690591 0x51c4aec80f0941)))) (q (q (q (w 0x5124b0c06f12bf 0xec41b9496381ee 0x8401c4965865e 0x1112010c093011e) (w 0x12724b3c57d08d2 0x25ae221896990ce 0x1ec2db8423028d 0x25b628a84fc8847)) (q (w 0x1522249c4930d35 0x22ec1ca469b8486 0x21fc33d496f8942 0x222e445827890ff) (w 0x1a5c24e4971828a 0x25740a246798cf2 0x25ce34a849c8d2f 0x205a4bac6fb0b6d))) (q (q (w 0x15642a3497788f6 0x25ee17c873c92f3 0x1bea4bec469102d 0xc8237dc6ef0de2) (w 0x12a44bc46598cb2 0x25f62be897c92ff 0x9e424e88150c4d 0x3344ab46278192)) (q (w 0x2606349849e902b 0x1c0a33dc69d0cf5 0x16dc15f89838ba6 0x261e4078144930b) (w 0x262634f864d12a1 0x1c0c317c64f0c5d 0x102a4c5c5b704f2 0x166a4c6c407005e))))))) (q (q (q (q (q (q (w 0x126a37dc5b70df6 0x2646290898f8926 0xe544c9c6670a41 0x127c4078146932b) (w 0x265e433849e901f 0x16da4ccc0d50289 0x146c2dd48219042 0x13740d284ce9337)) (q (w 0x267e2ad8178933b 0x268626e818b099d 0x268e2ad823b0a91 0x267c2a4825d02f1) (w 0x12a43c48755133a 0x1bc44b947558a36 0x195419046ef8dde 0x25ce4b484408cab))) (q (q (w 0x1dec4cfc0d504f1 0x133c0188340934b 0x1df24d4c4cd134f 0x155c2d449ab820a) (w 0x26be08282be935b 0x16dc37b86f91301 0x1be6234857d0def 0xc824d8c1050889)) (q (w 0x78428946578cae 0x30c2fc814883c3 0x22ec24f45f98c9e 0x26d603789b3872e) (w 0x1df24dbc25d0a95 0x25ee08280f912f6 0x1182344c69d0d11 0x260c2db469d8232)))) (q (q (q (w 0x26264c4849c9307 0x13fc27e805b06e5 0x260e4c182ba9373 0x110a4ddc35b09f9) (w 0xb2a4a4c5b71292 0x1bc0a349bd85e2 0x27061988398937f 0x30c363840f0cda)) (q (w 0x19b62db85f70dfe 0x230e03788c3028d 0x93a011c1a70045 0x57c0cb41a782c6) (w 0x93e25e8564832f 0x932255c1650955 0x5840e8424d82c6 0x74e0b081d283a3))) (q (q (w 0x7520ebc16103ad 0x58c12841d582c2 0x92e0b1824a84a3 0x145a124c1630491) (w 0x12ec28c45178976 0x15960b188408a33 0x1c2a420c4971221 0x5640e24911860e)) (q (w 0xcde18b8336838b 0x71a1b4c31906d1 0x12c426c41c782b2 0x155625a855489b3) (w 0x8d22a9c4b50aa5 0xc6c1d7423582b6 0xeae18d83aa875f 0x70a1d6c31b0759))))) (q (q (q (q (w 0x55c0c141c382b2 0x6060ab81808307 0x1292253c15d094d 0x3641da44a582ba) (w 0x8ce0ad8232876b 0x6e246dc16511b5 0xc641b141b982b2 0x17562be85d486c7)) (q (w 0x1240ac4191029 0x172400245c78b8e 0x17062e080048b93 0x122e1c5c30009) (w 0x177c05140058b8a 0x17162fd816c8147 0x5b22efc5fd02d9 0x18040b645fb8bfe))) (q (q (w 0x5b6301816c8bfb 0x15b2190c6530641 0x1b642b645ff8dba 0x180e36f856c8c03) (w 0x16322b6c6d70ad9 0x1bac2c646538dd2 0x1636371858c8daf 0x16da36cc7030b6d)) (q (w 0x1bc42f645b78dfe 0x179e37085e68bdb 0x176a051c6e10145 0x193c2ee45db8d8e) (w 0x17a632785e88bbb 0x196a327c6e50d41 0x1b94303465b8dca 0x183e372860e8c0f)))) (q (q (q (w 0x16322b6c6e50ad9 0x1b9c351458d8dca 0x176637385d88d43 0x198a308c6e70c21) (w 0x1b9c2e046638dce 0x177e37385de8b83 0x170a190c6e70641 0x1b6c2fd45c38db6)) (q (w 0x195636d86548bf7 0x17f2002c6bf0009 0x1a442e345fd8d7e 0x195e34886568b8f) (w 0x18322ebc6410bad 0x190430b460d8c82 0x18fe320863e8c2f 0x4a2e4c6410b91))) (q (q (w 0x5c4009415f82be 0x5960b2801282e3 0x4a0b0c1610025 0x1db4009416382c6) (w 0x1a463ba80128c83 0x5e2009c7710025 0x3c0bc400b8016 0x460088178801f)) (q (w 0x12920bcc31d094d 0x12bc0bc44a5863a 0x129625784a482f3 0x2112253c4b70955) (w 0x15c46d44ab8afe 0x1afe2b588148d47 0x111c1fb81430735 0x16dc45e888510b2)))))) (q (q (q (q (q (w 0x19a2363c9750dfa 0x208c4ac46db917a 0x1b7e14085648dbb 0x1b86007800b02c5) (w 0x752371c2d90619 0x75416846e580ae 0x1ba600680b30dcf 0x148a375c8130c85)) (q (w 0xab427846f19042 0x1c0e2e785228dff 0x9e2312c5c70c49 0xf3c419476d8c5e) (w 0x15241e8854c8ee3 0x205646081468eeb 0x240c2db48338736 0x236e17385ca908b))) (q (q (w 0x270e19a83330ca1 0x271616d85cf061d 0xf024e3c7010a45 0x172435349c9816a) (w 0x1c0c18749cb82f2 0x273637583108e07 0x3c008800b11a5 0x27461cf854a939f)) (q (w 0x20541cb49d3844a 0x16ba4eac06f102b 0x142437849d785e6 0xb6c08a877c8de3) (w 0x27664a8830d0e7a 0x276e078839f08b5 0x5124eec33f0821 0xd8a4efc82d0ba2)))) (q (q (q (w 0x193418649e18752 0x14241b085d493c7 0xa6414f89ce8bab 0x1bac18649e58f12) (w 0x279e34284428dd7 0x25c24f4c3d10b59 0xbe42d64971845a 0x27b6061840e93d7)) (q (w 0x14824f7c0cd07e5 0x27ce2d489f18a0e 0x1ab24fac02902bd 0x2ac46949f78cae) (w 0x234a4fcc40b131a 0x116422d80ab00b2 0xec44fdc40b131a 0x27fe284852093fb))) (q (q (w 0x24e42d68265139d 0x16a2500c7890ac2 0x28162b08a038a2e 0xd6c503c0f108b9) (w 0x282e1ad84589413 0x1492506c39f0815 0x110a507c3110b9e 0x302508c0f908e2)) (q (w 0x2960a0813d014a 0x273a509c02b0821 0xd844a549cf8f12 0x2856429849a9297) (w 0xe5c1ca801b066d 0x6c2e4865e942f 0xe5c50b83a90082 0x160c2208445072a))))) (q (q (q (q (w 0x1224245832e9433 0x25ec39e85af1437 0x11144bdc78901f2 0x126c3498865143b) (w 0x28862848598943f 0x288e198839f080d 0x103c20380af0789 0x289e03c85c8944b)) (q (w 0x1332514c39f0885 0x146c4054a2b8672 0x6c05089ca9017 0x111422084ed0082) (w 0x219446e8395072e 0xd8424d86931172 0xeb418f8a169397 0x142e086730cba))) (q (q (w 0x1104020801b0142 0x21941ca8397088a 0xeb624d86931172 0x146c516c4a909f9) (w 0x15741d98546945f 0x28ce2af85489463 0x172251ac3790729 0xe641ca80450032)) (q (w 0x2741d78675146f 0x27619983ef07ea 0x11f21f7c301139d 0x234a32ac6550d1a) (w 0x116422e83bb0226 0x1141b4468d892e 0x277251cc399072a 0xeec4694a3b81c6)))) (q (q (q (w 0x14941be81e0947b 0xee44fd41e18a42 0x172c35749fb892e 0x2906377859c947f) (w 0xce41ca88951415 0x290e24b84070662 0x291608c836f08b9 0x602523c35b072d)) (q (w 0xd44267460b8c16 0xbcc1664a4989aa 0x182e2e3860a9497 0x1272526c2d9125d) (w 0xe0c4dc4a4f88f6 0x103a516c4a9145a 0x97c1264a51867e 0x1942529c2d1059a))) (q (q (w 0x29560a3807508f2 0xb3252bc85f0289 0x73e0e78a598222 0x296e22e80b30785) (w 0x297626b83310999 0x297252fc4d70999 0xb6c4654a5d8946 0x1ba605a86e894c3)) (q (w 0x2892531c50f0a41 0x2832532c3250672 0xd6c22e4a678186 0x29ae1ba845c94d3) (w 0xcba4f3c9e70289 0x1462536c4850902 0x227a537c4fd071a 0x29ce51c8a718c56)))))))) (q (q (q (q (q (q (q (w 0x136253ac33b081d 0x11cc23b89f793ee 0x127c25081a10696 0x1c0442985210a46) (w 0x167a53bc5b7105a 0x11ec170849f109e 0x13340188196909f 0x9740d34031899e)) (q (w 0x104c2504a79850a 0x213c536873c94f7 0xd9426c81c30686 0x254c27786af0c26) (w 0x154429485cb0bf6 0x16642cf81a103be 0x1e2428485210a46 0x1a4c46e87530f0e))) (q (q (w 0x1a5444c86990e02 0x103a1b2c463093e 0x127a2fdc339084a 0x20b4429861388c6) (w 0x1094210832e94fb 0x28e41ef853694ff 0x227c327862b094a 0x127c20a84170b26)) (q (w 0x2164429850f0942 0x16dc4168a770d9e 0x28aa1efc5670dfa 0x38c528459389b6) (w 0xce41dd84068c57 0xdac1b7832f11a6 0x105424d4a2b8f12 0x1e1c1ef4a8188e6)))) (q (q (q (w 0x1e0c3c784e10f02 0x1e343c2899b092e 0x13341a789a887bf 0x10b4215832e9507) (w 0x3c40658696950b 0xf34215845f0e4a 0x214c2504a878826 0xf541c483549513)) (q (w 0x296e52d845886ab 0xcfc26d802d09a5 0xdac515832f14a2 0x273a515c51b0f12) (w 0xa8c4e74a8b84ca 0x135c2bb8563151b 0x106420b872503c2 0x1e1c24f84a10796))) (q (q (w 0x1e0c0f0c58f0f02 0x1c04429899b092e 0x2a3e27085b7105a 0x1e0c548c4971335) (w 0x2a3c54ac5671527 0x104c40c4a8f8f1a 0x1e345478a95152f 0x29da1efc3df0f0a)) (q (w 0x101a547c7810f0e 0xcbc198836d147a 0xd6c26b84db132a 0x1e244fe868d1236) (w 0xb6c1864a3d892e 0x2a6635684d8952b 0xd2c54dc1a113ed 0x1cf254ec5210a46))))) (q (q (q (q (w 0x18ac24f847b147a 0x1e0c24b85690ef6 0x1e343c78a8f0ace 0x135c4fe891a947b) (w 0x28f434c87010a42 0x2a3c2b38783092e 0x28f63c6878f0f12 0xeec54fc10f08b5)) (q (w 0x125c346836d11a6 0x1e3c2848a3c8d1b 0xfec505896e947b 0xfee24b84130662) (w 0x167c467828f0efd 0x654346873d08f6 0x29fc26b83fb09a2 0x22643c1877b0a42))) (q (q (w 0x1a542b385690e02 0x1e242508a770d32 0x104c3c787810f0e 0x129c3c68a3d0a12) (w 0xf7c3c2878f0f16 0x16a42b189ce919f 0x1374505c5210a0e 0x24a41864a3d89ae)) (q (w 0x15dc1338a8c9253 0x1e0c20c8725147a 0x1a4c46784a10d82 0xa0c0cb4a779026) (w 0x103c268802d034a 0x3c41a58a54951b 0x1174290873d045e 0xd6c271868d0ef6)))) (q (q (q (w 0x100c1ca832f050a 0xcc419f83390996 0x14dc29d8225151a 0x28f42bb85bb0a9e) (w 0x19b45218079073e 0xf2c53b849713fa 0x1e1c3c484a1093e 0x1b0434987530f02)) (q (w 0x20b433785d11026 0x129c46786fd0d9e 0x1e343c283df0f16 0x116c1b689f88cdb) (w 0x16ea4fcc49708b2 0x258c061840f0986 0x464365877d1046 0x234c1b6845d1416))) (q (q (w 0x1a3439e89f90776 0x135c26d84dd065e 0x125c31589fd0f12 0x1a3614989ce8987) (w 0x1dec261857704ce 0x19b42b385690f06 0x130e3c288cf0f1a 0x19b626b856f13e5)) (q (w 0x62c4f9c28b139d 0xfec33684d113f3 0x159c2b487830ef6 0x1a4c34c88130e02) (w 0x1e3446784c314f6 0x130e1ef84a70f0a 0x1e341b28509151d 0x2a321b2c78f0f16)))))) (q (q (q (q (q (w 0x29fc26d88cf8672 0x29f42b38783092e 0x130c1b288950906 0x1e343c483df094e) (w 0xdac4b643658f0a 0x158c17b85ac87bf 0x117408b88d28987 0x125c515833f148a)) (q (w 0x134c19886bf0f06 0xa4c0d287250ef6 0x130c4e784dd0546 0x189a35fc51b1402) (w 0xa4c392877b0832 0xb2c11289cf0546 0x2a4c231899b089a 0x136c2bb82670b4a))) (q (q (w 0x189e3c486bf112a 0xb2416680b10499 0x16d431387848d7f 0x16043c585850efa) (w 0x1e341b285790f1e 0x25b60d284d28c4f 0x13e4543832f069e 0x137428d87890a2a)) (q (w 0x16a24fec4c3139e 0x137454189fd0ae6 0x1e0c26189cf0a36 0x282e065895693fb) (w 0x273a4feca9113f9 0x27e43bd4a2b8316 0x146c269817b04fa 0x18bc33b83f30a6a)))) (q (q (q (w 0x1e0c34f86930196 0xd5c212849b0e4a 0x118c44a834f085a 0x1e2c313841313fa) (w 0x16142c0878f0efa 0x1e241b285b50af2 0x70a1b2c7850f1a 0x14da307c5c50c1e)) (q (w 0x234a313c6fd0d9e 0x246429046b18d62 0x226434c87010b32 0xa2c34648d38d2a) (w 0xbd411b82ca9233 0x246648c877a93f3 0xd9437c89fd8ad2 0x93a51ec78d0f1e))) (q (q (w 0x13840f0424f84d2 0x159c40986930d82 0x28f43c683650b06 0x16b449c83ee83c3) (w 0x190c28a89289487 0x15a419c8813065e 0x6943bf877b09a6 0x273c26e89e50526)) (q (w 0x280439e8a430ac6 0x160c3c4846308d6 0x160c37b4a018a36 0x28f40f087831402) (w 0x1e344fe878d06ca 0x27164e2852483c3 0xa8c39280cd0ef5 0x234c24f49fd8526))))) (q (q (q (q (w 0x160c500c50911a7 0xd94234878b0f1a 0x16ba51ec1e10f1e 0x118c235873d07de) (w 0xe8c1a28a189487 0x141c521894b102e 0x1e0426e83950a42 0x135c51e83610ea6)) (q (w 0x1a2433788130d82 0x160c0f0878b105a 0x70a522c78d06ca 0xb344d54a55820a) (w 0x14bc0da844701e2 0x219446e84ed09e2 0x160c28385210d82 0x16bc3c6878b06c2))) (q (q (w 0x118c235873d07de 0x28624d5c4dd09ae 0x1b041a288b910ca 0xd844ca85211322) (w 0x141c4cb8a1c932b 0x159c26d89ab132a 0x1d4c3c084d7148a 0x1e2c1b0878d0b06)) (q (w 0x265651e836503c2 0x148c29083471535 0x1e043c38507072a 0x290c0d284d09357) (w 0x119c4d583950662 0x20b4360866f08ca 0x129c3c685831026 0xd940f0878b06c2)))) (q (q (q (w 0x164a521c995147a 0x1a32522ca650b72 0x15a42bb877b0ac6 0x265451e878d1486) (w 0xddc4d58a1c9487 0xe843c18a45065e 0x1b0433786890746 0x1e24409882d1296)) (q (w 0x129c3c685830862 0xd940f0878b06c2 0x26542bb85611486 0x1a343bd41e1947a) (w 0x15dc2b181e10ad2 0x7864ca8a3d0f1a 0x205a346c3a113c1 0x784209878d0b06))) (q (q (w 0x3b24cac36508d2 0x30c0a249ab8186 0x28f62ba81e093c3 0x104444f83491355) (w 0xe7c1d083a90b7a 0x1104198801b0082 0x21941ca839712ce 0x1a7c34985e91172)) (q (w 0x1d4c3c087870936 0x159c3c184690b06 0xb4c0e786b08693 0x14ac39e877d113a) (w 0x65407c810501e2 0x134c4b38441094e 0xd242dc83fd099a 0x1dec2b387830b06))))))) (q (q (q (q (q (q (w 0x1a4c432878d0ad2 0x11a424d86951132 0x41422141cf8826 0xd844cd878a8693) (w 0x1c9451e81cf0743 0x1e0c53f83770852 0x26543c4878d0ace 0x1dea358c36503c2)) (q (w 0x62c2b4889d93e6 0x146c35883fd09a6 0x28f40e783610f16 0x29fc21483770e4a) (w 0x159c2b487830ef6 0x1e341b28789132a 0x185452a41cf83c2 0xea429785c709e6))) (q (q (w 0x1114220801b0082 0x22e443288dd072a 0x264424d850b0d26 0x160c3a987810d06) (w 0x14be54486c88a17 0x16cc28386838a42 0x118c235873d07de 0x13744cd878b0a16)) (q (w 0x104c1b284d70ade 0x7843c681cf0f1e 0x10441cf84468d63 0x1a4c19880c310ca) (w 0x25ec250896f0d2e 0x104c1b285830a2a 0x1e2453f81cf0f1e 0x1e342b38783084a)))) (q (q (q (w 0xd1c50c46c983c2 0x1a4c45c8865072a 0x1d4c3c0849b0a16 0xcc44b7450b8ace) (w 0x25ee1f7818b09a2 0x1cf44bd85730b59 0x142c209846308d6 0x129c2b4877b0826)) (q (w 0xd9435886c90f16 0x7843c681cf0f1e 0x118c1c68a1e8a17 0x128434c87010cda) (w 0x10943c48a7f0826 0xa2c51584d28cdb 0x16e41fe866d0d63 0x1e3c1b285830a16))) (q (q (w 0x1e0c2b4877b039e 0x73e0f0878d0ace 0x1ac21d0c3650742 0x146c1d083fd0aea) (w 0x1dec0e783610f16 0x1e342b385690f06 0x2a5a0e7c1e106ca 0x7843c683650b06)) (q (w 0xd4420341cf839e 0xd463aa81ce83c3 0x15321b2c99d0061 0x22544d643a1877e) (w 0xd3c1ab880a8a17 0x1ac626d85768cdb 0xeb63a987810759 0xeb2364c5091321))))) (q (q (q (q (w 0xeb62da81cf0a4e 0x1e3c23485091395 0x73c29387530f02 0x104c1a8878b0b6a) (w 0x16b41f7873c92f7 0x12821f7c46308d6 0x26ae186899590aa 0x1cf416982ff0efe)) (q (w 0xeb4231846b0b5a 0x104c3c5836107ba 0x24621d6c1cf0aae 0xeb439ec7830ad6) (w 0x28021d6c35112f6 0x24663c585b508d2 0x14844bdc493093d 0x246648c878e9397))) (q (q (w 0x219438089f11439 0x127c2da86930d32 0x15dc26b836109b6 0x278a4f9c1cf0aae) (w 0x27cc3c54a1985a6 0x155c49c83ef1232 0xd440e783ad1232 0x154c18f84d8875b)) (q (w 0x17f42ef86d10d56 0x167c0d0825b03be 0x1c0444c85230b32 0x1b2424d86990d2a) (w 0x51212dc5270a12 0xe1422c431f8192 0x1e1c12d4553871a 0x104c3c585b50ea6)))) (q (q (q (w 0x120c4d6425b839e 0x154c12d878f0d93 0x1e241dc849714fe 0x1e141a8873d039e) (w 0x30c208425b875a 0x3c420983fb0d2e 0xfee1dc849708b6 0x1cf2368c2db1355)) (q (w 0x1e1412d846307f6 0x29fa12dc1cf075a 0xfee1dc84970aa6 0x14244fd846311a5) (w 0x1cf63c585b50f1e 0x1c94469c4190941 0x90c1654919852a 0xb4c16d877d1357))) (q (q (w 0x1a7c326830d13b2 0x73c14789190efe 0x1cf43c1856b0ef6 0x225239ec78f039e) (w 0x27ec1dc849703c2 0x15ac44e41e18f12 0x15dc49c81e10f06 0x1e1412d873d0aae)) (q (w 0x96e0e78351075a 0x20621d6c6930941 0x96c3aa878b0af6 0x27fa39ec1cf0826) (w 0x22762bd88130d82 0x24662ad823d0a95 0x148c23b809d1535 0x14244ff88171502)))))) (q (q (q (q (q (w 0x19bc40986c10d26 0x2762bd882d0cf6 0x205a39ec73d0f1d 0x1dfa4ecc41304b6) (w 0x16b414f82d3061a 0x155c4ec846307de 0x204c32181cf0e7a 0x96c1a8878b0b0e)) (q (w 0x29fc1fd86c887df 0x89412189a487f7 0x225426189ce8d93 0x32c39249a58f12) (w 0xfcc4fe89a5085a 0x19dc364854b073e 0x104c34f86930c5e 0x1e241fd87830aae))) (q (q (w 0x27642c4877d093a 0x73c39e841304b6 0xfbc3c283510f16 0x9e44e983f286a3) (w 0xc3432181210cee 0x1dfc4fe82930ef6 0xb4c13289e5139e 0x96c1a884630b5a)) (q (w 0xfec3c185570826 0x73c39e83ef0f0a 0x96c37b43518f12 0x1e3c234857d07df) (w 0x1cf6198880a8d93 0x2723bec7550f15 0x1d543c58509153a 0x149c3a987810f0e)))) (q (q (q (w 0x11cc12d88130d82 0x27ec3c1878f08ee 0x1b243c283ef08c6 0x1df204ec351039e) (w 0x73c04e878f0af6 0x16ac17c848e813b 0x1df21f7c557135a 0x16aa364c7850b0e)) (q (w 0x1d4e4c885071516 0x1d5616988570619 0x1d542d585071395 0x106439282a10efe) (w 0x1b240f087830ea6 0x24e412d89811026 0xd442ab857709ae 0x16b20f0c09d039e))) (q (q (w 0x24e40f084631516 0x73c1a8809d0aae 0x151c4e48548813b 0x12a428d8592839f) (w 0x14f412b855483c3 0x10644f742578a6e 0xd46502832e84b7 0x1172364c4930a45)) (q (w 0xc94247472594da 0x84c10a85ca8ea7 0x1df606a81488eab 0x10f61f9843d0289) (w 0x134a3c3c383122d 0xecc4bc478989ae 0xefc08b84608f17 0x2606403869e8f1f))))) (q (q (q (q (w 0x152a4c8c25f0491 0xefc54f423f847e 0x27261e683c4934b 0x65a4e7c54f0a75) (w 0x124c29241978346 0xfca4ecc4a10927 0x20ec16549e58746 0x27ce43582bc93df)) (q (w 0x253a4fdc5630b59 0x174c15e49fd8192 0x1b2636484a0940b 0x57a50ec1b509dd) (w 0x7fa50fc02d015e 0xbe439f4a2b8326 0x28f6234846b0f46 0xb32521c5870f3d))) (q (q (w 0x11ec4c44a458392 0xba423d892e9313 0x29de34f849e94ab 0x188a53ec1cb05a1) (w 0x1412540c46910ae 0x15fc3c84a878952 0x243e2bd890e9513 0x1e622e7c5cf1225)) (q (w 0x20740f64a8b86c2 0x3f408085c8903b 0x2a4e172830c951f 0x81610282090b89) (w 0x171a4d8c58b1361 0xc3254dc0ff0206 0x97c1684a9d85aa 0x3c3ac4a9f859a)))) (q (q (q (w 0xb32550c79d0022 0x7d40cb4aa3822a 0x11ac4b541978052 0x2a860058aa0954b) (w 0x2a9e22f80f112c1 0x2aa61eb83cd0a8d 0x7fa555c2f90b5d 0x72c1664aad80fe)) (q (w 0x2ac62548aa8955f 0x802559c25f0b59 0x2cc22c4ab583ae 0x32c4444ab788ba) (w 0x13fc1c283729113 0x22ec1cb4ab98a0a 0x29862bf8a609577 0xb2a550c79d1541))) (q (q (w 0x43409d4abd848e 0x23c0d58352957f 0xbec55043538116 0x2fe05f8abe9583) (w 0x24c0d983590041 0x2a0c1ab832e8043 0x6ce254851b1562 0xd663ac883b0741)) (q (w 0xe8611e855b0a91 0x2a82558c18903f1 0x2c41644abf85de 0x159c4f24ac3859a) (w 0x2b1607c814693cb 0x932563c89508b5 0x18a413d4ac984c6 0x18a62bb854f0a6e))))))))) (q (q (q (q (q (q (q (q (w 0x287e2038a1f081d 0x20a2565c62103d9 0x116a414c913037e 0xc3a566c32f07aa) (w 0x2b40b148439086 0x151c1318248959f 0x14342cd4ad18a9a 0x2b561dc854c95a7)) (q (w 0xee42a382630a99 0x2b5c124854c95af 0x7245294ad98772 0x2b364a08acc95b7) (w 0x85c2e7c5cf0c45 0x5840af820095bb 0x2b8619f84d495bf 0xb3416882ef0499))) (q (q (w 0x2b9619c832e95c7 0x123a4c7c98f1225 0x2b9e2d685ab071a 0x2ba62a784130aed) (w 0x93a575c22d04ed 0xac26a424f8b4a 0xce456645a58052 0x1172566c4110816)) (q (w 0x2bb634e83c3079e 0xc9423f89e9158d 0x89c16e82b888ff 0x2bbe28087e293d3) (w 0x922578c5570d35 0xe0c12f85030582 0x2bce28a85a90b56 0x16ac22782c10a05)))) (q (q (q (w 0x169c47f45038b52 0x14142dc845c8b4f 0x13d422985ba91ff 0x16b416188fe89eb) (w 0x11242d645a78b4e 0x169c27b82c10b76 0x73c2b2850309ea 0x151c05a8af314fe)) (q (w 0x13d655485570a92 0x12ec124850307dd 0x2bcc55484f502ee 0x155c2a48547016a) (w 0x97425c86e087df 0x2d41f789390aee 0xfbe2ab85490a8e 0x13d627f83850a09))) (q (q (w 0x17da27bc8c30e1d 0x2aec250450380f6 0x3542b583f28b4f 0x141c26b868291ff) (w 0x73c2298a2f1506 0x151c4cd851b07f2 0x2342554caa90826 0x15ac3e94abb8192)) (q (w 0x9743704af38f32 0x12e42a480b51272 0x2aa62a38aa90aee 0x1b6257ac0d5129d) (w 0x15fc16d890d921a 0x2be62e3861495ef 0x2bee38d821d0f85 0x1fbc007800b0d21))))) (q (q (q (q (w 0x2bfe10c800a95fb 0x1d72580c2190dc1 0x1d763d7800f0016 0x2c0b0815f03f1) (w 0x1444fa4b03801e 0x1d72028c1fd03f2 0x2b0c028475d8022 0x2c0e0088b0293eb)) (q (w 0xf124fac9f50599 0x1d82228c451079e 0x1efc005800f0022 0x2c1e5248340960b) (w 0x133a584c4a909a9 0x9941644b0b8952 0x2c3e0d48ab0961b 0x145a588c33109a9))) (q (q (w 0x16b42d58b13871a 0x2c3612e8b0c962b 0x1d46234846b0ea1 0x5e258bc46b0e81) (w 0xe5258cc5cb0d4e 0xd841cb4b1b86c2 0x11844a08374963b 0x2c7e0c7828486eb)) (q (w 0x2c8614c829f0015 0x134a55cc51d1571 0x11ec3f34b238a36 0x16aa3a8c7510e8e) (w 0x19e44f24b258aae 0x279617b82c88cf3 0x1af255cc1cb1571 0x153c4e846bd8a3a)))) (q (q (q (w 0x2c9e0e58b0e93a3 0x2ca655e80b30a95 0x2cae205898d01c9 0x2ab2596c5a51455) (w 0x1fc0fb4b2f830e 0x11720c3c21b030e 0x75a598c36f0226 0x2c3c599c1ff00a6)) (q (w 0xe5259ac1a9034a 0xbe4551488f911e 0x46e02c811a9547 0x2cde2b182f70b55) (w 0x116a59cc3610889 0xc042d64b3b822a 0x2cfe0df84ee967b 0x16da5a0c4dd099d))) (q (q (w 0x118c2d74b438afe 0x150c05a81a6968b 0xd843fb4b4784c6 0x2d2e20c87349693) (w 0x7e25a6c4190e6d 0x14742dd4b4f80a6 0x2d3e5a781fe96a3 0x4a032c39100c9)) (q (w 0x1fac590800f0022 0x2c0a5a9c29f0532 0x15da5aac4b70312 0x12f419684b9085e) (w 0x147c2dd4b57864e 0xc5c19989f696b3 0xc0c149f78962 0x1aa435586070642)))))) (q (q (q (q (q (w 0xe258819d09b2 0x1dea2afc55f1679 0x14542d746a980f6 0x2d6e1a784d2967b) (w 0x87c550435786ae 0xc8c194842e96bb 0x93e1ec824e96bf 0x21da228c0b308a1)) (q (w 0x14744564877892e 0x2fe17a80be915b 0x27a2370c0110dc1 0x147c55849e98afe) (w 0x2c7e0718b1e9563 0x96a351c4b70d45 0x162459f425b8ad6 0x282e20c8a0a967f))) (q (q (w 0x252a23fc32d08fd 0x15fc427494b8b0e 0x28ae28f8a2a909f 0x2842314c5690c51) (w 0x91c5944a118afa 0x2b6e0068ada9653 0x1d72516c51b1459 0x9c509475d8f5e)) (q (w 0x231e28f88c69427 0x269a5b0c46308b5 0x7e24d3c80b0952 0x5ec0ff4b339666) (w 0x26e625d89b896c7 0x1a545b2c899121d 0x2da611d8b0496cf 0x7425b5c50909dd)))) (q (q (q (w 0x2db627f84fd00b6 0x146251fca3f09b1 0x2b7a28cc4ff09ea 0x2bfc0078adf8022) (w 0x2c1c26a4aff8432 0x2dbe1b08446960f 0x2025b8c36109e5 0x2dce0ff8b4f004e)) (q (w 0xb2a5bac39100cd 0x1b941654b778156 0x14de1d1853696f3 0x5925bdc4970b75) (w 0x12dc005800f0022 0x2dfe11b86e096fb 0x18f25c0c01102bd 0x22b43cf45fd8bfa))) (q (q (w 0x27d231ec5070a12 0x1e7c5c1c1cb0a3a 0x2e1e1dc8546970b 0x17225c4c3b91319) (w 0x127a079c0f501e6 0x31c2e44b6796ce 0x2e3608a845c9717 0x2d9634a847b16c9)) (q (w 0x16fe48785bf1225 0x8025c7cb7f05a1 0x146c2804b9180fe 0xb225cac35b1727) (w 0xd3c48b4b978486 0x134a48bc40b0822 0x14825ccc51f067e 0x63c1004b9b8e02))))) (q (q (q (q (w 0x2e7e28e8504973b 0x23de35e851d11ed 0x2c1a5b0c39f16c1 0x27442ce4ba18316) (w 0x86455849d18886 0x14608b80509747 0x9e25d1c1cb1745 0x2c3c5be4ba5845a)) (q (w 0x2df25d4cb0d174f 0x2df25d5c29f0532 0xb2a5d6c28b0526 0x16c4204baf85ee) (w 0x443914bb180ae 0x1ccc0058733001e 0x2ece1f681488e47 0x14ec5dac6cd12e9))) (q (q (w 0x2cb62dc8b2c8a77 0x4a5dbc6430621 0x1fac008800f0016 0x4400581609773) (w 0x2ef607b87469777 0xaf25dfc147106e 0x4145de4bc18b12 0x2f0e17982c8977b)) (q (w 0x27f25e2c2f30b55 0x1f6c39687970ad2 0x2f2605a8374978f 0x2f2e2c285810f61) (w 0x2f3606a80c90e59 0x2f3e3c881bf0f3d 0x1ea25e8c0f90e81 0x1e5a5e9c7290196)))) (q (q (q (w 0x2f365e687270196 0x2bf25eacb1d0f3d 0x216c1cb4afd8022 0xee45664bd783da) (w 0x1ec4084acd892e 0x9ea5edc49f17b3 0x3dc18f4bdd81aa 0x2f86107830e97bf)) (q (w 0x3920cec19d09b1 0x34003829b0516 0x236603d88d897c7 0x28425f2c07b0291) (w 0x1ec0a34be78d0a 0x2fae03985c697d3 0x1f4c3a284870b59 0x15ac3ed4bed8fba))) (q (q (w 0x3dc4c14bef8ad2 0x12f425c857697e3 0x2fd60d4822097e7 0x8825fbc509167d) (w 0x6ae047808b0356 0x7525fcc21d0629 0x111227dc51f09f6 0x25c24f9c58b13e6)) (q (w 0x25c63cb8bcd0ad2 0x195a5fdc1cb13e9 0xb9446d4bfd88e6 0x2ffe0e58aa291b7) (w 0x300623b84730cb1 0x2ff2601c36f0a09 0x1a940bc4bfd88ee 0x30163aa86a68d4b))))))) (q (q (q (q (q (q (w 0x301e290834b0941 0x23ba0c0c01d0301 0x164424f4c0980f6 0x214c32487010a46) (w 0x12a45f745918c96 0x30361df89009817 0xd02289c37d0a25 0x169652484d50b4a)) (q (w 0x13ba46bc07d11ad 0x15ec3784c0f9206 0x172432f83368de3 0xaf450484f29823) (w 0x16f2504c63111ba 0x12a42a44c138202 0x6245a04c158fb2 0x305e28e84a91683))) (q (q (w 0x1f6460a855b0eca 0x1f6c11684aa982b 0x6d43dc8797182a 0x14246078b42982b) (w 0x281436c4b438afe 0x13bc4f186b8940b 0x152425181b50a12 0x30543dc82db0afe)) (q (w 0x30143114c0f8f52 0x23744f484ef02f2 0x1bd4376864d0ba6 0x303c2a785090b36) (w 0x15fc3cb87630faa 0x30540da87b905b6 0x2bda602c5270f52 0x2fbc11687a9036a)))) (q (q (q (w 0x1ee43cb8c050fb6 0x153c37d4c058f52 0x22cc25485071552 0x1f643dc82db0afe) (w 0x2016402859a8df7 0x2aa427f854f0a0e 0x15fc3cb86fb1816 0x1f6428e87b905b6)) (q (w 0xb6c2bf86ea8df7 0x1e5c5f787b9181f 0x2ba425046fb8df6 0x14244ff859b09ae) (w 0x2264380885315d3 0xc3432286490c96 0x1bec3dc82db0afe 0x149237dc7a9180a))) (q (q (w 0x1dd41e04c05842e 0xa643b243c18a9a 0x226445e89d0982b 0x306614e876493a3) (w 0x306260dc06903fd 0xa7c60a4c19852e 0x2f3237dc6fb182b 0x1bc5e34c1d8542)) (q (w 0xc5460c81510e26 0x1ea43cb87db045a 0x307e5e6898a978f 0xaf4436c86d0295) (w 0x308e23d86f69843 0x2ba43ec8c0b0a31 0x309636c851f0b1e 0x7ea613c0d30b79))))) (q (q (q (q (w 0xae4034817b036a 0x18c428f814904ea 0x9d632187ff0242 0x22643268c250f2d) (w 0x214c32487010c8a 0x18c415c81b50c96 0xb6c101830f0c86 0x1ea437d82250afe)) (q (w 0x1a45238504984b 0x6d43ec81fd1816 0x1c0442982b915d2 0x192c31888b91132) (w 0x15fc32186450c92 0x1e5c607830d05b6 0x1bec28f82db044a 0x291e3dc87a9184a))) (q (q (w 0x18dc574c853093d 0x2d42b246378576 0x4142348a56981f 0xa7c12e8764984b) (w 0x1d9237dca470df6 0x155c2d64a478602 0x1f740d48a469853 0x127c2838b449857)) (q (w 0x1c044298b458a46 0x30b618886490c96 0x291a617ca290a95 0x30a43ee4c318546) (w 0x17c445e8c2e9867 0x30d61518764985f 0x9941814c378536 0x30ee034880e9873)))) (q (q (q (w 0x1f4c2438c2b1851 0xc4432187ff12b2 0xc7a615c2030fba 0xc2461ec6430ffe) (w 0x30ac3a282d901ee 0x7fa615c7970406 0x1a428f8c3f834a 0xc3432187ff0292)) (q (w 0x1bec3ee82d3148e 0x30bc4ac4a478f72 0x121c3e9858b020a 0x291c2ab85ad08c6) (w 0x2f3437d87dd0f52 0x30dc3968bcd1856 0x291e3d486fb0f72 0x2f7c617c8010619))) (q (q (w 0x1cb4523874505b2 0x1ee43cb87a9186e 0x15561e48554948f 0x2ac25efc6070b89) (w 0x1bac3dc4c41836a 0x1e5c3ed858517de 0x158c61a4c438f52 0x1bec3ee82d30b5a)) (q (w 0x2fc2622ca471886 0x1f6c116858517de 0x2fc63dc82d90f2e 0x310c2ab8c310b59) (w 0x16b2618c6fb0fba 0x1d145f88557123a 0x1bec62287dd1862 0x534032491d8f52)))))) (q (q (q (q (q (w 0x4ec09f85b300cb 0x3405880a704c6 0x4fa125c2510496 0x2c4053813b00ca) (w 0x15045a38ad1001a 0x1d1412585ad0b5e 0x311448e82d305b2 0x1ee437d87dd0f52)) (q (w 0x8b452387da80cb 0x4fe3cb87a9044a 0x48413c8c2b17dd 0x2f3410183090c86) (w 0xc32125c7970e5a 0x1e5c5e6887b04ea 0xb4c619424b8496 0x4fc03287b90496))) (q (q (w 0x262a125c7a90df6 0x92c3ed8bef0b0a 0x1e5c3d48065179a 0x41431b4065827e) (w 0x118c24387d30b16 0x33c0698af88497 0x76c01e8963038a 0xaec15b81290b12)) (q (w 0x19143ff86310bda 0x1ee201ec0f70c86 0x92c3a2803d061a 0x7943cb87630f8e) (w 0x21ac4d8403d88c6 0x16f40218045057e 0x5140a380cf01a6 0x1712022c1050b16)))) (q (q (q (w 0x1f543e38045042a 0x215c188885f0ec6 0xb543a284870fa6 0x1e5c01e82d705b2) (w 0x4fc03284630f72 0xf637d87dd0f52 0x1f6a022c585120d 0x20bc4df40658b0a)) (q (w 0x4fe17e89fa8253 0x1d920edc2190eca 0x1f7417e824b853e 0x1d12128c03d0df6) (w 0x1f6c4b880f7178e 0x76c1288c290542 0xf437d87dd0f52 0x1f4c0828a5683b7))) (q (q (w 0x295a128c463090e 0x2f34128874501ee 0x118c01e87a90542 0xf637d87dd03b6) (w 0xae20edc20f0b9d 0x3022128c1eb04de 0x166c28388b3036a 0x1f646058aa90a9e)) (q (w 0x19145f7889903b6 0x1e5c107862314c2 0x1ee416d857f0f06 0x141c36142758fba) (w 0x1ea215bc8b31552 0x94213ac03d04ea 0xada128c80d0c62 0x154429c42b78952))))) (q (q (q (q (w 0x171c353816d094a 0x5fc0be80990b92 0x8b42bf8aeb174a 0x3f411589848613) (w 0x7c40a1827c8aa3 0x16f410385c48b67 0x7b40f8817f02fa 0x1f543e3810100f6)) (q (w 0x9b40a545cf8ec6 0x173c4c2807b03e2 0x17442a8803d0f06 0x174c4f48621105a) (w 0x1f743cb857f0db2 0x9c40a445518f52 0x187c31985d10572 0x1d922e7c57f0c36))) (q (q (w 0x7c40bd84cf09ba 0x1ec28d8c0b0b9e 0x1ea46058aa90ab6 0x15443ee803d0f06) (w 0x173c3ee45ed8f2e 0x240c0bc8bf68b9f 0xae454786350d4e 0x5fc139826f1842)) (q (w 0x1d8c3e385cf03e2 0x1ec29387dd0afe 0xf43c185ed0fb2 0x173e3cb85510f52) (w 0x174441f82a10e59 0x3f460945ed8c3e 0x186c43682be8c37 0x9cc137817d0b8a)))) (q (q (q (w 0x17b40f8462382fe 0x1d8c3ea87c70c46 0xb7c3cb857f0f06 0x15442e7807b05ba) (w 0x1ea43ee803d0f06 0x6d415b427584ea 0x204c37681bf0fb2 0xab45f442b78afe)) (q (w 0x20b42e882b70aa3 0x1ea413a87dd0afe 0xd9215bc03d0f06 0x156427a832f09b6) (w 0xadc6058aa90a36 0x9d40da81bf0fb2 0x1e0c3cb87a90fae 0x186c2e24275807a))) (q (q (w 0xb7c0bf817d056f 0x261415c89e90b66 0x1b642e9862f0c42 0xc2402243658afe) (w 0x1b3c36c85d30c5e 0x6dc0de857f0dfa 0x1d8c1168365037e 0xd942a887c70faa)) (q (w 0x2fbc116882d0ba2 0x1f543e382750fb6 0xf43c187970ec6 0x6de3d487dd0afe) (w 0x24320dec0cf184d 0x79c1854275837e 0x944321830a83cf 0x9463ec81bf041e)))))))) (q (q (q (q (q (q (q (w 0x9443cb8c0b07dd 0x1e0c3cb87a90dd6 0x14f2128c1b7007a 0x9da184c5390aaa) (w 0x193431782b903ce 0x8b44ba86d90c66 0x1ea412887db17de 0x79e01e87830f2e)) (q (w 0x1f6c128c4a907dd 0x79c2c485850fb2 0x79e3dc81b70f52 0x1f6459f8a150d6d) (w 0x15dc25184a90826 0x286c24384db039e 0x30a428384630912 0xc2e3eb8557164a))) (q (q (w 0x1f4c27884871211 0x2fb2084c1090092 0x171c08380a1139e 0x12940df89850212) (w 0x172c32786d50612 0x5fc0be816d0b8a 0x1acc366862f15d6 0x2fbc11689750db2)) (q (w 0x1f543e3830b0fb6 0xb5c169858f0ec6 0x28616c874505aa 0x16145f685570fb5) (w 0xb4c16c80a10b16 0x1e5c3d487b903ce 0x6dc2c7803d0f06 0x2865d588b0807b)))) (q (q (q (w 0x2faa083c8950b59 0x2d4124410980ee 0x2c945898c28836f 0x148a185c25103cf) (w 0xf20f1c1df03c6 0x129c268403d982a 0x20c40f644899646 0x11a408289d08aa3)) (q (w 0x15fc082887d0afe 0x16ce14987648aab 0x17b601e85cf8516 0x188e1908681083d) (w 0x28ca31ac1bf0571 0x10ba11dc4a90476 0x83c616463796b6 0x1a0603d88368c9f))) (q (q (w 0x1b0e2bd857d0fc5 0x8d2366c5790fc9 0x89447942358c4a 0x18963be8af50ffe) (w 0x128237dc2f51541 0x72452c48119022 0x3c0af828490d7 0x21b65bf80110016)) (q (w 0x42a182c3050595 0x7c2085c5c30bd6 0x2fa22e1c1491062 0x15f44e845eb9046) (w 0x23ce40081469063 0x241e18b831b07ed 0x5ec0f481ff0139 0x8d20f4c20300d2))))) (q (q (q (q (w 0x1b6211ac15b013e 0x222c4cc49099596 0xfac4c3488b81aa 0x24362da896b093a) (w 0x24341f083e913cd 0x17f62fe82ea87c3 0x167221ac435127d 0x1262486c4690afa)) (q (w 0x15f4366491d8232 0x15ec2bc87f48d9b 0x11ec42b895092d7 0x2724e7c73f12e3) (w 0x1ec4a749d180f6 0x1d403c810a93cf 0x28ce0e58b90942b 0x291e2a185451551))) (q (q (w 0x190c4a8874b0dc1 0x15ac06a82790242 0x296618289cf044a 0x279e06a856b13cd) (w 0x255e199841712ad 0x272565c06f0bed 0x190c4a84af58a06 0x2c8e034877c95f3)) (q (w 0x19bc5a3c3e70731 0x2d6e41688190bee 0x1b343f385830ff1 0xc9c25c89a89723) (w 0x13742694bc7896e 0x2fae2bd87a297d3 0x2f925f6c0cd10f5 0xeb43ff8bf18196)))) (q (q (q (w 0x6140d481fe875b 0x302e10788ca9813 0x110a5ddc00f1775 0x2df21f1c68907c6) (w 0x155c4588c139272 0x44007811c9843 0x160c2c387f4984f 0x30c623586f69857)) (q (w 0x30ce148828910d9 0x205c41683e313bd 0xf8c2da83e087c7 0x19ec21b83f287c3) (w 0xf8e416881713be 0x1df221bc8d50fdd 0x2de41644887910e 0x310e107870296f3))) (q (q (w 0x31162d7844d0595 0x160457ec7ef15f9 0x83403888ee988f 0x271e4e385f4841b) (w 0x220a624c20f0a45 0x312e195832d091e 0x3122626c5810fd5 0x1ec1cc497b92f6)) (q (w 0x124e249849e989f 0x1c524b3c36112cd 0x2b12628c71d08d2 0x25c43a2485f90be) (w 0x20aa4b8c7b90fba 0x1ffc0a34c538c86 0x20aa629c0f118a6 0x1aea42ac49f10aa)))))) (q (q (q (q (q (w 0x2eec16846bb8b7a 0x193446f4c558dc2 0x315e2bc87da91bf 0x190a57cc7ff15f1) (w 0xcc43c44827904e 0x7bc1cc852502f6 0x192440688b90e02 0x193c169830f0c86)) (q (w 0x16e43dc807b041e 0x2eec61382d098b3 0x209e4138310984f 0x127c1be84e506d1) (w 0x196262dcc49072e 0x2bba62ec47908ea 0xd6c21c850709ce 0x51c1cb8c49093e))) (q (q (w 0x1ffc45c870110a6 0x190c324864b036a 0x16e4107830f11de 0x162c1f04aef80f6) (w 0x162c4ef43e1820a 0xabc0f64c5f820a 0x318e2838c4298c3 0x35403d8af90291)) (q (w 0x2be63c887b50e82 0x1ec632c20f1095 0x31a64648c6781aa 0x2be463489cf0f45) (w 0xc34169864e939f 0x1ec3be87ff0c86 0xaac4f34af98f22 0x35403d850318ca)))) (q (q (q (w 0x190c5f042ab8ad6 0x3dc632c1470ffe 0xaac39f807b05b2 0x15fc3f342ab95f2) (w 0x1874630882c95f3 0x812630c5f50ba2 0x2422634c1470c36 0x31840a382b1055a)) (q (w 0xa6c49c875c9213 0x1b846104c618aae 0x1e62610c5571272 0x1942635c7d301aa) (w 0x2eec164465181fe 0x31be2ad877898db 0x10f221ac43b0869 0x1a7c34988230cee))) (q (q (w 0x10ec21a849c8877 0x10ee23386f6886b 0x30ac3f185810fc9 0x1c004811c887b) (w 0x3c5bf8bae98e3 0x309e3708c2698e7 0x189263ac20f104d 0x1d9403d8aa10ad6)) (q (w 0x45404e88e50546 0x3152312c2950932 0x163c52c4c7785ee 0x1e7463b87a294b3) (w 0xc3432187ff0efa 0x314c52c8c7505a6 0x27403d829b0546 0x31644b84a598c4a))))) (q (q (q (q (w 0xa54312809d14b2 0x25c608287908c4b 0x319a52cc0630271 0x118c42a4c5385b6) (w 0x1d746298aa098b3 0x27414d82a30ef2 0x1a42629c6250bda 0x3544a788b1045a)) (q (w 0x1b84007800b0ad6 0x1d745508b7d0022 0x121c441829b0546 0x27403d849918a6) (w 0x314e14a86250bda 0xaac2f689cf0139 0x314c31285ed013a 0x162c57c42ab852a))) (q (q (w 0x190c13986188c4b 0x186603d831111a2 0x2bbc03d82d3104d 0xe5a413c09d092e) (w 0x209a4e7c6f70872 0x209e04e82ab041e 0x35a570c4a915c1 0x34c63440d78bc6)) (q (w 0x20b428189090ba2 0x18622f1c2d500f6 0x2742f18909841e 0x1f243b387df0f56) (w 0x125c04e8aef092e 0x1f9412887e68bc7 0x178c41a85850afe 0xa5424b87ab0f32)))) (q (q (q (w 0x19bc4e781468bc7 0x273e03d882d0ba2 0x1e4257cc9090139 0x273c3278af912b6) (w 0x27415588270bc6 0x125c577464f85a6 0x193e155864f013a 0x1ecc3da842918c1)) (q (w 0x256e2c5857d0b06 0x178c4ad82950c9d 0x279a155c8270556 0x16e44ce45e3844a) (w 0x15a411689828c9f 0x256e2dc85a4904f 0x5924e7c4c30499 0x1a3422149e7832a))) (q (q (w 0x161c3fb468d888a 0x1f72361c6c30fce 0xc043ae48919122 0x1d9c3e4887495df) (w 0x11a43f148758fbe 0x303c2a44af98fee 0x6dc2a44c0f8a8e 0x297c2904c538a8e)) (q (w 0xa6c5824a5f8662 0xe5a155c2ab0546 0x19bc1cb46678cce 0x2c460bd8b1098c3) (w 0x26ba22bc45705a1 0x11ac4a349af837e 0x40c1b3844698cf 0x21bc2cc43678b0e))))))) (q (q (q (q (q (q (w 0x442b486908b33 0x31a6550800b001e 0x2ee263ac4c30d7d 0x1fd263cc75d0b12) (w 0x31ee5e587b30b12 0x31f63ed85810fb1 0xaaa63fc5810fed 0x3dc0a342ab8542)) (q (w 0x320e14f8bb89903 0x32164ba88bd18cd 0xf02643c07b1589 0x2df2644c6e10022) (w 0x11ac42f4c8b85fa 0xbf617e8b1490bf 0xf02636c8a118d9 0x15fc3d84c8d8dc2))) (q (q (w 0x16242bd87b4991f 0x1e442c4879e9923 0x309c24b87649927 0x325e03d81ec992b) (w 0x209a64cc35b08bd 0x189443448278b0a 0x1d742bf87788c4b 0x16142bf87f890d3)) (q (w 0x1ed42bc87b29937 0x141c4914c9b9936 0x229c08e4923836a 0x162c3d94c9d8596) (w 0x16143f24c9f8b06 0x1ca264fcc9f0f56 0x1cda650c72f0b16 0x1e42651c72f0b06)))) (q (q (q (w 0x10d2652c7990b16 0x106406583e30832 0x445be8c8c87c7 0x3c0058768886b) (w 0x161c59c4c8d8022 0x32363f08c8c9673 0xa4c653c28b1609 0x2eec5e14ca9851e)) (q (w 0x1a7c41186809957 0x1ce420c87dc995b 0x32c625487b0995f 0x3232647cc91191d) (w 0x1b8445842fb85f6 0x32d601389249967 0x31fe4b58c7f0ff1 0x323e6488c8f0fed))) (q (q (w 0x32463da81050fcd 0x32de07080e302c9 0x1fda65cc07b0b4d 0x204265dc7b5037e) (w 0x15d42684cbd80f6 0x3c0058b80997f 0x330607c87aa9703 0x8444ec4cc38e82)) (q (w 0x258c4ac8746998b 0x19603287a8998f 0x6b60c581ad099d 0x7b2664c5790ef1) (w 0x2d2c3ec483d907a 0x1ca420c87a89697 0x1c7c20c87448f53 0x3336038871a9997))))) (q (q (q (q (w 0x1c2a5c4c4971711 0x146c543470b83ca 0x2bbe17c8aee950f 0x2baa423c51f108d) (w 0x16e46044ccf8ad2 0x1a1e2c386869813 0x2dda4d3c51b134d 0x15ac5ee4b77815a)) (q (w 0x2e962b48ba497bb 0x267a5d4c51f1751 0x162431a499f8ad6 0x28fe2588a3e8c6b) (w 0x2d52307c1590c1d 0x162413a4b558a3e 0x144e259851284eb 0x23a24d7c587135d))) (q (q (w 0x160c34648e982b6 0x28262c48a088d1b 0x28ca668c4a90a8d 0x15ac4454a338a3a) (w 0xf3c1948a6a9117 0x32aa535c3750786 0x3ec5524cab8dc2 0x1c6c2c2870e954b)) (q (w 0x1cdc2c2872899a7 0x1cd42c4872899ab 0x3366065896299af 0x2c1a483c9070f8d) (w 0x2c007801102be 0x337628e84fe99b7 0x183a4f6c33113d9 0x6d415e460f8096)))) (q (q (q (w 0x337e1dc8458857b 0xb84670c0f70575 0x28362098a0c99c7 0x8cc30480010305) (w 0x2cfa000c15b0bbe 0x66c00084af0966 0x2f040f881df04aa 0x18740df8839135e)) (q (w 0x17c42fa86330d66 0x161457e4001820a 0x219c59c42338eba 0x3ec23585df893e) (w 0x1ec00086808c13 0x2f060b085188003 0x2432672c07b03e1 0x29e2486c4690dde))) (q (q (w 0x1eea673c285016a 0x141c2d84ce98b0e 0x6d416988ee99d7 0x582676c2d10596) (w 0x33be16682cb0482 0x300a626cc4d0fdd 0xecc2a54c03839a 0x1f042c087c28767)) (q (w 0x1e942c587ba99e3 0xd8e03c836299e7 0x33d60ad815d0a79 0x33de02d800d15d9) (w 0xb32522ca4519dd 0x2aca67bccef19ee 0x315c3ee4ab384c6 0x1cd42c0873698af)))))) (q (q (q (q (q (w 0x1f1423d874299f3 0x33f6231845899f7 0x33fe05880b30a99 0x2eea680c7710919) (w 0x7fc1008d038352 0xece2ae83b29a0b 0x2bb22aec2410dcd 0x1162576c00d0232)) (q (w 0xe1452d4d0786da 0x46422e4d098652 0x83c43c4d0b86da 0xeec48048799056) (w 0x341e683894c9203 0x13ca686c0c313b9 0x5945e04d0f837e 0x19e033808a9783))) (q (q (w 0x1522572cae510ed 0xa9248fc939123e 0x1c32688c17702ea 0x2a40604c05980a) (w 0x1fdc59c87e68183 0xdc61c183709a27 0x1c5268ac90f0fc5 0x345e62f85f700de)) (q (w 0x1cce3ce80c90e65 0x2ce268cc06f0e39 0xb844f94d1b90ca 0x142437f49f381f6) (w 0x219459c8361121e 0x1a5444c869311ba 0xb6c68a4d1d893a 0x1bbe3778d1f8f76)))) (q (q (q (w 0x193468e8a950f81 0x1bbe377849d0d3e 0x2ce268ec07117ad 0x237443283610dfe) (w 0x3486037883e8dff 0x54414787150f32 0xc32691c69f1046 0x12dc4dc4c3d987a)) (q (w 0x20c643e88309373 0x340243ec0711365 0x340651684a9071a 0x190c32286311061) (w 0x19161988b1a8c63 0xe7c37684071172 0x9222eac5d5121e 0xd2c51f4831877a))) (q (q (w 0x244c24d89ff0342 0x142437f86930d82 0xb7416f875f0f82 0x18c418641a185b6) (w 0xa9c31287c1020a 0x13b452e89fe85bb 0x22e446e87011636 0x243c28486ed0de6)) (q (w 0x17542dc84ed86c2 0x118c68081a105ba 0x1b7a0d0c2a70c4a 0x166459c42dd815a) (w 0x21bc59c45998a12 0x18cc2aa4631921e 0x12fc2a345558be2 0x3245ed46df8aee))))) (q (q (q (q (w 0x1a7c41188368de7 0x2df460746ff893e 0xa7c153828f0532 0x4142cc8bb890df) (w 0x3404437854f0ab6 0xa9c3128463053e 0xa6441841a18342 0x166614785470a92)) (q (w 0x1f8a418c6df080d 0x18942318d011402 0x344a0d0c1a1054e 0x1f9c0828d01132e) (w 0x1aaa0d0c4630342 0x2d6404e45d98bb2 0x263c101831490df 0x226468a8d2305a6))) (q (q (w 0x1cbc3f1849d0d2a 0xa9c31286ee931f 0x29761b089528ddf 0x21940828b3916a5) (w 0x263a24dc49b0d26 0x1bbc248849b08c6 0x68421484630826 0x25a44d8449b9a02)) (q (w 0x1f9c3fb836108c6 0x68424d8d010826 0x109e19d84268343 0x102c56880ad0a99) (w 0x23541ff84cc8937 0x1bbe2dc84b70972 0x12a41c68a31091d 0xc8c3a94969945a)))) (q (q (q (w 0x263e0718a748ea7 0x2b9a4d8c58b0691 0x155c41883cf1872 0x286a516c2a70342) (w 0x2fcc5168a3189b6 0x28b60d085570aee 0x100620082dd1091 0x1eea36fc6df0819)) (q (w 0x1934432830d0692 0xb4c24f869f0d26 0x1b7c1cf83cf15ce 0x20d4200855708c6) (w 0x15dc5f98a31054e 0xd2651681a10aae 0x15dc1a48a3112d1 0xd260d0855717e6))) (q (q (w 0x28b62c581050575 0x1032518c15117f1 0xcbc1e784070802 0x2c941c684db097e) (w 0x15dc49c85991916 0xa9c1a4855717e6 0x274c22143498342 0x1a7c2e98105145a)) (q (w 0x104c24e869310ca 0x2b9c16982a7106a 0x6841a4855707aa 0x278c34f440188c6) (w 0x1eec4e9c49d0b33 0x2b9c169841308c6 0x10040d0855707aa 0xa7c6464a2d8692)))))))))) (q (q (q (q (q (w 0x155c2008a2d05fa 0x278c34544018342 0xb4c17f84410f7e 0x1fac450839f06c2) (w 0x100450d87e111aa 0x6841538463106a 0x24ba200c349084a 0x25a40d048d5841e)) (q (w 0x23543df49e38802 0x147416982ff013a 0x122c50d89b91142 0x104c212840113c6) (w 0x68623181a10692 0x1f0438883611a39 0x21845f043498e16 0x21861b0887c8803))) (q (q (w 0x2ab243ec86b13dd 0x218438849b98326 0x20ec37348618f82 0x654071892493c7) (w 0x15c086816093df 0xb3a516cb971356 0x59253ac2d3036a 0x21ac43e8aad821a)) (q (w 0x1ade57486b697f3 0x244c0238d1b0d81 0x1a9c30b87550386 0x1adc4a984f102f2) (w 0x13b428482e705ca 0x1eb43da87a506c2 0x147c0f2875b0f62 0x185e26e8b7c8387)))) (q (q (q (w 0x147c19f819309a6 0x72405b816495d3 0x134c2a08b0f080a 0x2df40c484dd1272) (w 0x2ba45fc8131026a 0x110a05bc51f1232 0xb2c0788135932e 0x101417a8b7c880b)) (q (w 0xe7c2a2853f1272 0x2fa205bc463016e 0x2df4202c51f0312 0x2dc1fc83fd1232) (w 0x118c29381c316b2 0xcfc0c984d4816f 0x5841644ae98a3e 0x21f45f4c83b021a))) (q (q (w 0x147c5a0487d90d6 0x21f40988c551683 0xe84246832b15d2 0x118c0e180b70ee2) (w 0x124436181a10a4e 0x70e35b8a5c816f 0xb3a35bc7b10f6a 0x340868bf983aa)) (q (w 0x15045be82a31656 0x24644c68a2d1062 0x124405b84a30d6e 0x1f02418c4630342) (w 0x2374607cb711056 0x127434f86930c9a 0x59408882cd036a 0x2af262ac4130946))))) (q (q (q (q (w 0x2ab2645cc55021a 0x322c04e4aad8222 0x2f6424e4c8b88c6 0xcfc20880c3013a) (w 0x1b0c41884131916 0x124405b84a30d6e 0x103a418c4630342 0x24e425f8b7d17c6)) (q (w 0x1bcc39a4bd98aee 0x10a43438be38f3e 0xb3c04e81b517b2 0x128c5168aad02ca) (w 0x17ae2f5868a859f 0x1a1e23180f10886 0xb3c04e800717f2 0xe7c1de85450a7e))) (q (q (w 0x128c35b86c31062 0x118c0d08491016e 0x150462a86de859f 0x2af416580e50a8a) (w 0xa9229fca2d155a 0x103401684d309ba 0x27bc19f85b91232 0xaac0d084a30d6e)) (q (w 0x15145bc483188c6 0x68425186b71062 0x2ce45f1483188c6 0xb340da8c0e97b3) (w 0x219446e8bd901e2 0x127434f86930c9a 0x14fc4f788310826 0x1b0c16782ab013a)))) (w 0x124405b84a30d6e 0x167c4630342 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4206339583997645340719),(1,3874194599633979097127),(2,14794586003383372562438),(5,125356406538375),(7,125356406538379),(8,125356406538387),(9,1053922586415644778),(16,70427603630808318149271692),(17,109962371203209),(24,8781695138456325701800),(30,117660227911766),(34,11585073225236054728730),(39,6494024117452704669832),(40,71939166783244619765596315),(50,1089988770051088470),(51,515044717463179285298995609736),(68,2974017),(78,1425454),(80,139104529948850),(81,127242468005662085500534803),(82,544757697290793403921059741836),(91,5111768929709628531887623793664091),(95,8117409665079062012051),(96,954879131560116373),(107,118477903405421912725274630),(121,15089733908563463725062),(131,9335151504965135564988),(132,14942159963120948363279),(133,1825580289944514897476308764278790),(141,914332989407846546),(143,119859250954395),(144,3383607),(148,67078128353297),(154,549489738181656602),(159,139102986444981),(175,91819019944070),(176,94018043199622),(177,98416089710726),(178,124804368777350),(182,14905419600110310195234),(183,92918531571846),(184,99515601338502),(188,23757471843),(192,1324083581899038743),(193,1324087979945549830),(195,788223404620783751),(203,100067437764751),(206,197919140020263),(208,1094496220117393467),(211,1089973376486105234),(213,62871226953399327377178764),(214,1071980968410489001),(217,8966176091094164095180),(219,950361788171845811),(220,2170465435547780508135207559380998),(222,14351864157160289263626),(225,563008783870820443),(226,10994736874783114616842),(227,10994736881380184383498),(231,9003105606939157643476),(232,102266259726474),(233,128655344124075),(234,128654538793098),(235,128655344099466),(237,563008781655957551),(240,133606435119305),(241,24696561709),(243,139104530284732),(244,130845172359183),(258,117269494144196338226946082),(262,292766964282376209),(281,1089973376486015099),(282,282270278373146871828672757766),(285,1139544312159592629),(287,1099011913835520147),(292,837769598330101906),(293,117660697657430),(294,1089971177462849682),(295,134706416558269),(296,139104530292918),(299,7545972485668694524207276902482002),(301,1540278906819895321),(314,4353913519544891490351),(341,14966702233),(347,2028404386283927211470834052063238),(350,11585325460900115079194),(359,41875611072183090432646823948123078747),(366,12483715223),(381,8043649714780571410522),(382,1139544861848379573),(386,76169411027718040785748122),(388,7545972485668694524207276902219826),(389,139104529907894),(399,157233853972505),(400,14499591248083033849922),(411,1468220762355195910),(420,70729244645748489603899434),(424,9335106468968929001672),(425,62871485144761566481203340),(426,125359158403281),(427,130856447975590),(428,601707171482019217629267410998),(433,247615514018863101733507317775),(434,20771581006080498721295233621917253666),(435,1558304301049856011),(436,12175328519691929477130),(440,128657693294795),(442,8634076146023963771018),(464,133605830910133),(469,12470404365078758055954),(470,48384350478361),(471,12470512453668838203410),(473,1139544310817661106),(474,999917329071677587),(480,8966135553199758000274),(495,9335124487216131956941),(496,50583642497083),(497,64877293658137),(503,1139544312159944886),(509,9335147001365508333783),(512,209461327659055),(514,13288988841),(516,564567761230167837053526679702),(529,67078128525338),(531,68916963040788673559994503),(538,8966144560399012757672),(539,15369650290),(541,67078128885837),(542,133056612221051),(552,133055739748507),(555,8228234256805835194538),(575,9335052420825128337562),(580,133056477839526),(584,138553297944732),(585,6980075568),(589,601707171592830304607492587702),(594,23757406307),(595,16242262243),(597,562985691509047338),(609,139102986395829),(620,197919140020264),(630,71935698502586847868969020),(634,1071985919098724522),(635,837748700226207770),(637,131406874632330),(641,67078128525334),(645,9335147005764158841032),(649,307042076882487431396084695084),(651,15906717900),(652,1135037963753504938),(663,3022936),(667,916112505662633731795905634391),(669,4501537042520552914994),(680,1292559484488859662),(681,1067475172176052429),(682,10589525541744317792315),(686,70729060353993773749002378),(687,1139544311152943261),(690,102266796662930),(694,1751965683640090678),(710,117572611304058400652607546),(712,176480005873712),(713,130857052070089),(716,23689961532),(722,1071980970490773647),(723,5906186254),(729,117660026568790),(731,28455157878),(734,14351864145614343323654),(735,563008783467905072),(736,14499438098204019736582),(737,211692274780913678),(738,14315123789751604543522),(739,14942159955973048975366),(740,15089733908562725388294),(741,15089887040847405711394),(742,1896080318000414758),(743,14362796118),(744,3514655),(745,3547451),(746,549710667369630992509220642876),(747,3350793),(748,2957581),(749,3481873),(750,3547409),(751,58830046847002),(753,98412129607727),(755,3449113),(756,3547417),(757,23287160858),(758,14362820694),(759,3023135),(763,67078128320526),(764,29059375118),(765,122060220735638),(766,2515266397298923014271456770277404),(767,1801505279541166134),(768,1765476482522202166),(769,1837534076560130102),(770,133606032556210),(771,3186983),(772,58829979475997),(773,163421989308510949497330810886),(774,3350823),(775,247610677356250354299502420008),(776,3219755),(777,2883805),(779,15638225076),(780,535964093476372527),(781,14351864159359312551942),(782,3481903),(784,3547439),(785,247614909629780805311978291224),(786,138553096355963),(787,4501537042520553046098),(788,4706053855020639513415508895776790),(789,999917878961954951),(791,3547447),(792,4612167954171158822938),(793,3416379),(794,11585037196439035723823),(795,71939646533719418238976152),(796,3121467),(798,61057653792573688533327926),(799,3350845),(800,80273610948709),(802,183631797379163),(806,3547457),(807,15168430249),(808,16617195854582279560451134473835200518),(809,122106083127613260057755706),(810,2515266406971510306941989988876316),(811,14942313105852063088706),(812,15052993570294320398402),(813,3187015),(816,1139544860908855483),(817,3219787),(819,24763777038),(822,133606435135689),(823,3514703),(827,3383639),(828,4243165518152600313878),(829,3514711),(832,157236270161967),(833,7248609368),(834,2842911),(835,8154159005598181113903),(836,3514715),(838,7017998479299053705291418459914246),(840,1089951383434608754),(843,5905793046),(845,1099011914909311159),(846,8191340772507713495179),(848,3219811),(849,8929296118144344219787),(850,27112915043),(852,100067235512335),(856,16376332489),(857,3416427),(858,134702725243050),(859,76170960549671547012079674),(861,13466420430076284846086),(862,1058448728514674830),(863,8929070911221921120426),(865,138554170359931),(866,139102985822269),(867,36876591339722985632776262),(868,7248478256),(870,133055537717371),(871,3449203),(872,68725382848571),(875,123315008947227889232461882),(876,28992028790),(877,2842959),(878,238050374803478),(879,9003105601441398145174),(880,125356406628520),(881,175926223003677),(882,128654538793115),(883,8633918497494601515146),(884,1053958323832209555),(885,67078128672828),(887,133606032531671),(888,68727396458544),(889,50581226250265),(891,8188248156),(892,8389574747),(893,6973711533059362496566),(894,28186722422),(895,50583642267662),(896,3481969),(897,59377990467632),(901,105562780344367),(913,98967322034200),(914,68916963058801972490772634),(921,125906296438807),(926,133606435258439),(936,138553096110173),(937,121510666248348),(938,15089887047994768236578),(940,819735405792378934),(942,102266662355002),(944,864771402066083904),(946,117659825143894),(948,981864992377716826),(950,1950123513528860694),(952,133605831188693),(954,133605831123122),(956,138550546071676),(958,157236001693710),(963,1026942225639629000),(964,130855172620393),(965,133605831139541),(967,8966117539350199099539),(980,963872585039945786),(1021,13429788191944845393964),(1022,1360113478899417105),(1023,3383583),(1024,2629919),(1025,21542158358),(1026,4612235521360849805372),(1027,29058670640),(1028,19260776496),(1029,133606435258566),(1030,3383599),(1031,6174228494),(1032,5905760270),(1033,27716960374),(1034,4966268942),(1035,67078128894040),(1036,8188248152),(1037,100617260703894),(1038,1445681871819456526),(1039,22482321456),(1040,24764170358),(1041,3547423),(1042,103366643630123),(1043,517946946456313882),(1044,4612167936026331176974),(1045,21475369007),(1046,28723593334),(1047,19261243510),(1049,40686628061198),(1050,128657491705979),(1051,157236270161934),(1052,11142315338119512449038),(1053,1094477525801844870),(1054,216198623455821838),(1055,157233853964302),(1056,1094495120404332698),(1057,36874635845224188527067162),(1058,24361517174),(1059,127558516924591),(1060,139104530088114),(1061,292766964349321230),(1062,851266649557827642),(1063,68726724976669),(1064,963850593868234838),(1065,3514721),(1066,6174548015),(1067,2629724),(1068,3481935),(1069,2744623),(1070,3449143),(1071,6107144206),(1072,70729244645749041171791919),(1073,707150362641645626),(1074,3383643),(1075,2892123),(1076,1135009372759720059),(1077,846779546028187787),(1078,8412557571359268733078),(1079,1818670),(1080,50581897445424),(1081,1134987379708313724),(1082,539769061058762446553242501160),(1083,1094495120471548102),(1084,35737282330638),(1085,4538191809097369010198),(1086,8965964399368870273158),(1087,2810167),(1088,1292597967932669974),(1089,16980418780),(1090,3449175),(1091,188572083085326),(1092,4353827965996116418574),(1093,47832447205402),(1094,963875885588340800),(1095,23018946630),(1096,1135024766056366199),(1097,100617260753046),(1098,1139536064883155144),(1099,2892119),(1100,3416445),(1101,64684652643872754857623598),(1102,68727396458600),(1103,14315123807345938333762),(1104,16980418748),(1105,16309330098),(1106,1139516821147631770),(1107,103366643826827),(1108,194068164870192),(1109,824241204979908742),(1110,1062978718233223343),(1111,1089988770453708864),(1112,139104530219186),(1113,133606502391978),(1114,2398346971951317434382),(1115,1071957328440713358),(1116,3383631),(1117,2892111),(1118,3416411),(1119,139104530268376),(1120,2744607),(1121,4697833489),(1122,127556637876399),(1123,100617059385486),(1124,1134992872366907451),(1125,549504030087807024),(1126,8929061886975671803965),(1127,70126036465887687812391086),(1128,35737349308430),(1129,23623032857),(1130,414379548592275503),(1131,8781492448984833335435),(1132,26391433494550),(1133,123617277192009961460531234),(1134,3383659),(1135,238048629874705),(1136,292760367212576782),(1137,103366643761203),(1138,12550840474),(1139,4501298320950218342426),(1140,2028404386284037923462673126735878),(1141,2028404384168011861222355525255174),(1142,11142315338119445266446),(1143,2398346971951317467150),(1144,21476384833),(1145,21542158350),(1146,1071985919098314891),(1147,8670987630975357599883),(1148,1071952929722843179),(1149,916112505662629218849355423799),(1150,76472970805842434749710536),(1151,1540279456911474743),(1152,8191345281056015605907),(1153,3481963),(1154,139104060407989),(1155,1540348728224276502),(1156,65425304379439),(1157,139102985756733),(1158,563013731203350588),(1159,1711436585058926652),(1160,95667175825457),(1161,202318528995376),(1162,7084252354570109820987),(1163,68916963067816319242567830),(1164,133604757168309),(1165,9298249011818089087188),(1166,1004420377198420107),(1167,73753441132044478427087000),(1168,15680281961188467228714),(1169,1067447123152592910),(1170,1094477526070509718),(1171,1094477526070542490),(1172,1441290984818966593),(1173,134154915750057),(1174,119311374540934),(1175,414379548592275504),(1176,8966117539351138853014),(1177,8966135555399117086874),(1178,193520221216793),(1179,134154848641193),(1180,16376332457),(1181,999917328870744214),(1182,8154384215269987958920),(1183,4538295406734017249302),(1184,999919527894032538),(1185,157236001456153),(1186,1094498968359362743),(1187,1558304301117038621),(1188,4501537029324802768922),(1189,531483586076565586),(1190,8634076146574324023500),(1191,531454995955105806),(1192,175930249584669),(1193,1630371791766306890),(1194,2809944),(1195,64877025107990),(1196,157236270161942),(1197,1017936125694886031),(1198,2351192),(1199,5905793038),(1200,5905793041),(1201,157234122432534),(1202,68916704768357243251392650),(1203,1558314197728321562),(1204,76473524266712541240680604),(1205,133056611459195),(1206,130857454583977),(1207,5906186310),(1208,837769592356388891),(1209,4501419935184533995594),(1210,27918286966),(1211,563017031550173213),(1212,133605831123154),(1213,59379802447919),(1214,68727396327512),(1215,133606435102930),(1216,23689961520),(1217,4501537011730468978714),(1218,4501537011180109119514),(1219,23689642006),(1220,68725382848541),(1221,549504029416636438),(1222,999917878962176135),(1223,8191327264457543311495),(1224,851282596369686674),(1225,22482354280),(1226,2629720),(1227,2842716),(1228,157236001693722),(1229,1925342),(1230,15973761193),(1231,170430141227058),(1232,130857051807913),(1233,133605830877365),(1234,8966117539901095518355),(1235,1094503917638303944),(1236,1071984269831356616),(1237,1094478076094898330),(1238,139104530301148),(1239,11585037213481465954351),(1240,1558296054712647739),(1241,6174621710),(1242,6174621713),(1243,134156727763125),(1244,1071953480082661511),(1245,1071986469458690123),(1246,869297544366366874),(1247,19193348113),(1248,22415990798),(1249,2028456387322249135360833805762570),(1250,563007132388515888),(1251,19261128752),(1252,1089990971155439762),(1253,7248609372),(1254,67078128672816),(1255,76473487305651705297133714),(1256,1425423),(1257,50583440990268),(1258,4966268945),(1259,1139540462862344379),(1260,6980042800),(1261,999920078252826651),(1262,999917328870326407),(1263,67078128353302),(1264,19194372122),(1265,73450877460084016599351430),(1266,1139513522210095274),(1267,1022417731935420554),(1268,11585118260682304167978),(1269,1139544860908806301),(1270,999917878961037335),(1271,1094492919501873287),(1272,24698003560),(1273,37782326473734976247775261),(1274,8781496958631842013354),(1275,3874208114831176294440),(1276,842273747780214938),(1277,139102986404021),(1278,531454995955130382),(1279,202318528995432),(1280,972846247176921180),(1281,1139544861848600780),(1282,4501537011730468913178),(1283,999920078253801499),(1284,8377184878184582828580199610146858),(1285,64877025083417),(1286,999917324843294803),(1287,6979854384),(1288,1558314196654506013),(1289,999917328870269063),(1290,222849156487367541195838472207),(1291,1504381501709041736),(1292,29059686465),(1293,1139536064882999453),(1294,13356212891979453653090),(1295,8191327264457341853834),(1296,14020088513050675339356),(1297,999917878961135687),(1298,73148203422957272563351750),(1299,15089733908562725429258),(1300,12766097225604768948250),(1301,96768768458887),(1302,8965964399369407144070),(1303,133606502392010),(1304,869298093920854161),(1305,8670811983992216232071),(1306,183624683593798),(1307,123624987795925331175727122),(1308,12323911287395169435718),(1309,999917328870596743),(1310,6973711533054328791094),(1311,3874140543242431954978),(1312,4612235521359776251964),(1313,1053942376617959478),(1314,6936818045462168944774),(1315,133606435086515),(1316,130857051955366),(1317,1139516821147566234),(1318,3394597262067853819933),(1319,193522435817501),(1320,999917878961684615),(1321,8929066404872709161106),(1322,562998336295403549),(1323,6174228502),(1324,66498483964537087903039633),(1325,73148203431966121018425546),(1326,1630371791766306907),(1327,1657455519923535943),(1328,563014828969910320),(1329,202318528970829),(1330,8929224050653963935945),(1331,999917878961135639),(1332,999920078253408331),(1333,599233709365912283561411625098),(1334,1026942225773822109),(1335,9298230999068712870090),(1336,12212194982943049449538),(1337,6774587281134452704859812604198978),(1338,842270997188419627),(1339,3539036),(1340,8929061901822569136274),(1341,2883801),(1342,1058448728716075162),(1343,125358889951436),(1344,562999985562935344),(1345,1071984269831381206),(1346,125358889861273),(1347,133606435012778),(1348,837769594638655542),(1349,981884781506158646),(1350,70126036465887687812366510),(1351,15089733922307694616582),(1352,15772377303),(1353,175930249584693),(1354,175930249584699),(1355,14563623030),(1356,222108395831336),(1357,14942272563556993163270),(1358,175926223003701),(1359,102816485294234),(1360,100067639099446),(1361,1139531114798727325),(1362,4501415429935236341789),(1363,8117553796212874477585),(1364,134156727967970),(1365,1139540462862295197),(1366,1022419930287661190),(1367,1058449279075868826),(1368,96768768688297),(1369,139102986346675),(1370,71939720181062681064751242),(1371,999920078253801619),(1372,8670987648018593210506),(1373,292764215570276366),(1374,1094478076094660755),(1375,7121294495598012334134),(1376,7121294492848293650486),(1377,103366643761299),(1378,157236269916174),(1379,76472970805842434749694106),(1380,1103514961828012178),(1381,67078128320529),(1382,8966144560948835467414),(1383,98416425255046),(1384,8966135548799832473746),(1385,114852565098911132379742253),(1386,1094498968963571890),(1387,1094498968963571893),(1388,73450582456316567458594962),(1389,8929066404873044705419),(1390,563008781655957521),(1391,589328374113175133553677123718),(1392,8966189605741202292871),(1393,73147133372170714242826386),(1394,73450656243293413999018188),(1395,9335151499467107565724),(1396,124259243778183),(1397,11437512813681830191142),(1398,73148203427459771806474379),(1399,1139514620849135674),(1400,1139544311555645623),(1401,981902378725728346),(1402,95665699864598),(1403,4612217478921505357866),(1404,1135035763588415581),(1405,8929021365024385925136),(1406,133052987932786),(1407,71939498851661743459262606),(1408,68915892971992665942253714),(1409,8781677098768646135976),(1410,105565197238336),(1411,1071980970490773638),(1412,1094505567106941094),(1413,1094505567107219622),(1414,12550840490),(1415,130853629149353),(1416,130857050890279),(1417,15906717917),(1418,139104597393596),(1419,837755298839748666),(1420,34458075653716626754568226),(1421,183625623232582),(1422,183625623232526),(1423,968374537145409671),(1424,15302402183),(1425,157239760052279),(1426,139104530301116),(1427,1071985916481233065),(1428,1099011912359174291),(1429,67103352950441142543122578),(1430,1017936123144822919),(1431,8781442908838773792903),(1432,8670969634721742692491),(1433,8781704123664945242278),(1434,1071985366658310313),(1435,139104060137653),(1436,1558304301117038618),(1437,8191345281055680061597),(1438,1139539913106628796),(1439,13355929156955920621615),(1440,15168037033),(1441,4612217502013866860586),(1442,1657518193898913840),(1443,1504251209647841294),(1444,1135035757280059467),(1445,1053959970750283865),(1446,1089954680358510679),(1447,1071953480082833547),(1448,15772401839),(1449,15705055338),(1450,1022416083272196263),(1451,15369683096),(1452,1818799),(1453,67078128853006),(1454,7121262966551994310710),(1455,119311374590104),(1456,999919524135018579),(1457,1071953480082636839),(1458,1589839395119661085),(1459,68726658138172),(1460,8965982411568625025088),(1461,13356005726396527427626),(1462,8781713157805590397102),(1463,12765696396991528583194),(1464,13355992207350704070698),(1465,8781442908838572515472),(1466,130302598029450),(1467,103366643605651),(1468,1053945679448522926),(1469,15973703895),(1470,15235186856),(1471,1026923531660058792),(1472,125356406538407),(1473,1058449279075877039),(1474,56826413423923039533088822),(1475,1099011914909573335),(1476,1094495120471548039),(1477,123615100178949695544115210),(1478,8191345281055143190685),(1479,8412557571358597644442),(1480,138554707230843),(1481,129758144315562),(1482,129758144053323),(1483,1094478076094898346),(1484,1044953322795352199),(1485,28522152040),(1486,8781474434036232470663),(1487,1058470170803429546),(1488,8781668110261558780038),(1489,1058452027854938281),(1490,1396179110363324438),(1491,1071981517964959914),(1492,124807120543914),(1493,1859777),(1494,1859767),(1495,1139513522210095258),(1496,1094495120404078731),(1497,1288094920208867342),(1498,24898388086),(1499,27649384496),(1500,128654941421674),(1501,125356406562984),(1502,119857236893723),(1503,1288149350664855566),(1504,9298230999063343480966),(1505,1139516821147631786),(1506,1139544861982597307),(1507,15973785814),(1508,70730351788211268782022794),(1509,128655343706227),(1510,117659959230487),(1511,8633913996085943459883),(1512,837755298705260571),(1513,963872585039691799),(1514,12323478983612450652174),(1515,333292763858944014),(1516,856725236061230046594193547290),(1517,6174400534),(1518,170430141227046),(1519,10884029392041627942946),(1520,175926223011887),(1522,19193520150),(1523,1292601818639646749),(1524,73449180359619889538875526),(1525,1135007169910759478),(1526,37177678979385637403508761),(1527,133055269232695),(1528,157236001628185),(1529,1876184),(1530,12886352046),(1531,13356005718149585920047),(1533,8781708628364822446255),(1534,14942425704639981224002),(1535,9335110967618539217053),(1536,15053106169082238533698),(1537,8781708649257690849419),(1538,13577623372554228473910),(1539,202333762715721),(1540,1004403333962997902),(1541,549504030087807023),(1542,8966117539901095764115),(1544,212947450041573385342862573574),(1545,134155654070452),(1546,14362878038),(1547,133606434791593),(1548,117660697436246),(1549,1071953480082833423),(1550,117660697673751),(1551,64684246648839712612474930),(1552,1139544311690100916),(1553,68727664984093),(1554,68725584125974),(1555,8412697185146740474012),(1556,139104530170044),(1557,133056611442779),(1558,139100837912624),(1559,19260776508),(1560,67078128885789),(1561,1026923531659845782),(1562,117659825021014),(1563,14362550358),(1564,105565801365660),(1565,9597321242),(1566,292766964819116057),(1567,1071953480082858126),(1568,96768768679979),(1569,59377990467631),(1570,76473265958251212253388978),(1571,1089970077145456747),(1572,202317387800623),(1573,139103590629532),(1574,133056612311163),(1575,22414934063),(1576,1135026962529230864),(1577,9003105606937009897652),(1579,1135040161366630486),(1580,14831591471),(1581,61151628041330302702620986581171945482),(1582,15052993575241854238749),(1583,64877293428758),(1584,28790308878),(1585,130296490459183),(1586,292766964282245134),(1587,190222692999197),(1588,8929251052458102554743),(1589,981902378725490711),(1590,9334899280843397021864),(1591,1135041812580597884),(1592,119857237680263),(1593,76472970648196653763477643),(1594,76473487305652255388516522),(1595,9335079425928473149594),(1596,1053944579467051131),(1597,133056611958907),(1598,1089999767046414422),(1599,138554707361915),(1600,157234122432526),(1601,128655813935210),(1602,549504032906633245),(1603,157236270063645),(1604,73450656274819710834868392),(1606,119858848399450),(1607,138554170097787),(1608,1135026965348057115),(1609,1053944579600900150),(1610,68916999808162835058622550),(1611,166029477404714),(1612,990912328638873675),(1613,138554706968699),(1614,8043627195683594010770),(1615,133055538217083),(1616,981886983549706264),(1617,1089990966792642584),(1618,981886985562972214),(1619,105565398564928),(1620,1499200),(1621,9335079428127496503464),(1622,194069909692463),(1623,1135024764043100249),(1624,1094499516503900218),(1625,9335147001365977792680),(1626,8965959893569615552647),(1627,1022435325195247754),(1628,5906186287),(1629,9298212957725321977899),(1630,5905965078),(1631,124259378184358),(1632,981886977240703003),(1633,981886983817609243),(1634,57180510609425),(1635,1288149350664855574),(1636,1135006073419161715),(1637,963856092365529116),(1638,1089950282311655439),(1639,1396179110363324454),(1640,134156727967954),(1641,1089973374069727248),(1642,1089973374606598168),(1643,1053944577587634200),(1644,1288077326143430681),(1645,8781677124059963752616),(1646,1062978719843737770),(1647,8966117539901095993546),(1648,11585104750433446281245),(1649,11585118295317188853789),(1650,166029410254886),(1651,8929174493463661822102),(1652,981890280138301504),(1653,1139544860908814445),(1654,56523849801464234482458638),(1655,6936818045460759527558),(1656,1089999765570019392),(1657,981890284366291008),(1658,13651140118578511626275),(1659,4908892835657731628581331590660230),(1660,1089999762885664792),(1661,1135012669683376192),(1662,999919527894007901),(1663,133605830647955),(1664,1135040712532533466),(1665,125356406612139),(1666,8781677098768578953358),(1667,8634076146574324023435),(1668,73148756843296081651089613),(1669,8191345281055344517259),(1670,999917328870203415),(1671,109412288162616966606446639),(1672,125906967773336),(1674,114856586921469712085499964),(1675,8043429001561834479638),(1676,138548129792015),(1679,940905160060981640721525850171),(1680,157233853964305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568496,get4 s2568496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2c03d8ced10c1 0x6bc37382d1009e 0x27449c854117ea 0x118c0d084a30d6e) (w 0x2dc452087f68a7f 0xb442a581b50a9e 0x20c624e869311ba 0x17420880691381)) (q (w 0x91c41d82c101ca 0x1a4c45c82d31062 0x2f843e0405d893a 0x1741cf897306c2) (w 0x128c24e869f0c9a 0x2f843e2405d85a6 0x16e41fe896c848f 0x14fc209842900ba))) (q (q (w 0x4dc09883710d86 0x2eb404e84dd0266 0x1adc16782f516fa 0x118c0d084910946) (w 0x212c430405d816e 0x6ac061870b00f6 0x2634509841106aa 0x134c2dc86e70a8a)) (q (w 0x174003833f031a 0x4cc5be84dd013a 0xb4c09882f5026e 0x128c25b86b7059e) (w 0x2dc24881a108c6 0x4de284897a80bb 0x1ec43da87a5013a 0xb3e200890e8583)))) (q (q (q (w 0x2fa21b8c9ef1459 0x150c48f44018222 0x1ade1518b2b0a7f 0x2af416582cd1776) (w 0xb041d0832b0802 0x14fc165483188c6 0x29441cf80dd0d0e 0xb0404e8831131a)) (q (w 0x118c160837108c6 0x127c454886081bb 0x1c642ea871c8a7f 0x6d4029820d0356) (w 0x3435b82d0841b 0x6ac10683488bab 0x3c2ea81b500a6 0xb4c04e83a113c6))) (q (q (w 0x278c149800e80a7 0x1342029c3a100a6 0xcfc0058a1f09ba 0x4c40998053000e) (w 0xe3c1c4832b01ba 0x14e23182c10742 0x1b9a06ec40113c5 0x10341cf85430d0e)) (q (w 0x27bc26a891f005a 0x27423182c1067e 0x278c09880dc8357 0xaac327800f0356) (w 0xe8419580530b72 0x2f92029c4630582 0x19143e040dd8192 0x33940bd885509a2))))) (q (q (q (q (w 0x1a7c34986211172 0x6d45dd84dd093a 0x2741d08401059a 0x219c5ec41318826) (w 0x6ae20980f1093a 0x2f6c106c27317a9 0x2094672434980f6 0x1a4c31088b90692)) (q (w 0x6ac40b849d0d3e 0x118c09889ef013a 0x4c621484130656 0x91c5f0890f0f81) (w 0x1a7c34a864d1132 0xb4c209809d093a 0x123416080530262 0x118c05b805d0ee2))) (q (q (w 0x14e36184910342 0x64c26984d71395 0x17628f887d067e 0x23740fc84a31439) (w 0x1bb410181891682 0xbd468a85bf191a 0x142428f805d05a6 0x25ec3c2405d8fc6)) (q (w 0x1eec3f1850900ba 0x118c02987e70f56 0x14e36184910342 0xb4c51889b50e1d) (w 0x1761b0851f09da 0x1bcc05bc2a10e51 0x17404e828f0f22 0x2c8202ec7b10f6a)))) (q (q (q (w 0xbc45ac887d0dde 0x7c41068be48263 0x1a4c31088231172 0x1ec37b849f0d3e) (w 0xbc420082cd036a 0x17ac5ec41ab813a 0x3c40ea82cc841b 0x118c0d58007041a)) (q (w 0xdc404e82a105e2 0x118c02e82f10262 0x1e14379879880bb 0xa8409883710e5e) (w 0x14c02e87ab05e2 0x1b0c24881a108c6 0x80c16989f480a7 0xe0c456405d861a))) (q (q (w 0x24e41524131871a 0x6ae1e783d91232 0x32da106c20f192d 0x34040294247839a) (w 0x1d044cb8c6680a7 0x1ac2160c7ab08c6 0x122c50d832b94fe 0x1ebc02985570582)) (q (w 0x944160c1a10f62 0x85c468434980a6 0x25a4029437180de 0x17602e831087b3) (w 0x100639a85870e5d 0x6aa206ca430f31 0x14fc3dd41ab87aa 0x6bc049870b125e)))))) (q (q (q (q (q (w 0x155c49c841317ea 0x2c121eac153013a 0xf5417b848d90aa 0x123c1698389071e) (w 0xd2423181ab15ce 0x2d6404e80530aae 0x150e5be8cb28a7f 0x10a45f989390536)) (q (w 0x14fe02985570a7e 0x24e41fe840507a9 0xbdc1c4838f192a 0x6ac573848f05a6) (w 0x312c2ab846307ba 0xa6c49c8c268357 0x14fc62581ab0852 0xf6402985570692))) (q (q (w 0x1b7c63880e48357 0x292c5618ae7079e 0x24e414c82a11776 0x2f14450838d14fe) (w 0x155c1a481ab05e6 0x122c19541ab80a6 0xbe44508a1b0aae 0x6ae02983490356)) (q (w 0xcae4d58057172d 0xb0602989690581 0x286c49b828b0eb9 0x68416087af0aae) (w 0x2bc20d0c0530356 0x14c0d581a1175a 0x2c7c070816080a7 0x89447340e1850a)))) (q (q (q (w 0x21b20d0c191050a 0x6ae2dc8b0f161a 0x2bf2160c0271739 0x341404e43498352) (w 0xf660fe809c87ab 0x3222247c47113e5 0x2c0a29fc1cf0ab6 0x25645e845bf8532)) (q (w 0xa6435f45d5828a 0x22845dd45eb85e6 0xbcc14f85eb0532 0x191603781488bd7) (w 0x1a1e2358b7b0fc9 0xa8c3f7829b18d1 0x27b41cc46b184d6 0x1bc10b884a8d6f))) (q (q (w 0xcc05c80e88dbf 0x19642eb87550b92 0x1d403c841b083a 0x179c429883f0942) (w 0x190c323864b0ffe 0x1962385c2150192 0x23aa3c2c41b083a 0x1d403c8259012e)) (q (w 0x208c2f4883f01d6 0x32434b84a10d3e 0x72c253899c904b 0xb543d986bf18d2) (w 0x20943c2875504a6 0x854385830d05a6 0x1f3c3f687ef0426 0x147c35887370ee6))))) (q (q (q (q (w 0xddc1358909013a 0x163c07f86549063 0x1e1448d80f30b92 0x1284209841b083a) (w 0x1ffc4298145093e 0x1e4321864b09ae 0x23441888a0f00ea 0x1fbc19483771062)) (q (w 0x3243b987cf0fda 0x2a62418c6b10e6e 0x107415286570332 0x1284133837d0836) (w 0x214c2bb8523093e 0x192432584d70e02 0x20ee1838311141e 0x72c2538b4118d1))) (q (q (w 0x94c16a87b30d7e 0x1e14186875505a6 0x242404e87730e16 0x1fbc4188a7f1076) (w 0x9ac358873717de 0x1eca385c7ed0f9e 0x15843fc8b83152a 0x24e42538339065e)) (q (w 0x29fc28f899d080a 0x1482430cbef0fde 0x22e43808a1706f6 0x285a454c6930d32) (w 0x127c1bc837d1326 0x197c35784d91152 0xb4c4308c688d5f 0x80c484809d061a)))) (q (q (q (w 0x854357875504a6 0x29fc41d87730ad6 0x1ac439b8bef0fde 0x21863f687cf04d6) (w 0x1724019809701d1 0x20fc0a2807500f2 0x190c32387ff0bce 0x1c2c35785d710c2)) (q (w 0x3242b58773083a 0x20c453f883b042a 0x1ac439b8bef0fde 0xce3f687cf04d6) (w 0xcc25088250b31 0x29fc41d8213042a 0x1fb43f780831062 0x1cdc5f787730f9e))) (q (q (w 0x1c6a019c26b0d62 0x1cdc064803306e2 0xa6463440338d62 0x1f0c135829f0fde) (w 0x6fc5eb40338066 0x200454a437186c2 0x1ec06588d08baf 0xa4c57e4647841e)) (q (w 0x1ac635b81488d5f 0x127a385c8f30619 0x23041cb482588ce 0x20ee4c084a09063) (w 0x3142e44861842e 0x239e1458afc9153 0xce01987a10526 0x52248dc115171d))))))) (q (q (q (q (q (q (w 0x1b603685518aa2 0x300448fc8db0619 0x7402385c8926f 0x51c0f781ed0132) (w 0x1ec3ff880d17ca 0x165c2d787f8803b 0x25a623182d30a0e 0x31407580970289)) (q (w 0xa7414b8afc812f 0x26061c58b9292db 0x522144c28915f9 0xdac53f49939046) (w 0x27b640481469383 0x29fa4f7c20f00f6 0x6fc4c249f38a2a 0x10fc22e87e49427))) (q (q (w 0x2e4c0da883d01e2 0x141c1ad84e50fea 0x26435d87fa89cb 0x51c02581dd09ce) (w 0x7c30e85d103da 0x139428185b7105a 0xcc3b987cf06f6 0x10fc15a86d68097)) (q (w 0x740f6814709d6 0x1b0431088231026 0x1f3c02585230d96 0xe5c1cc80330ee6) (w 0x128445d83988097 0x31241698cea83bb 0x1a643268701061e 0xdee10784a10d3e)))) (q (q (q (w 0x29ba272c2e917c1 0x163444f444f889e 0x16360e587b289d7 0x2d3235dc2110ff9) (w 0xc044fd46d78536 0x118c343874f0ff7 0x16e436b87db14ae 0x1a446346878d2e)) (q (w 0x1ff634f88230292 0x1cdc5a680cb0942 0x125c3ed82950396 0x163c366896b1936) (w 0x11e423a86568d9b 0x32c3fe8957126a 0x1f6c3a782950e6e 0x10c424b8aa30ca6))) (q (q (w 0x1fe401987cf0fda 0x72c27082a70d9a 0x2bf45bf89e488eb 0x16e458786538fde) (w 0xb045d046cd8396 0x16e43f781ab0ca6 0x1b3421e8497094e 0x194e13283488357)) (q (w 0xb2c1a4844d13f5 0x6b45bf43498ca6 0x129c2dc87ef0692 0x5820d6c6cd087a) (w 0xd260e48241165a 0x125c2dc895b03fd 0x1a4408b8bae8ca7 0x194c0c2818f15fa))))) (q (q (q (q (w 0x10f40e481ad0692 0x6ae36681ab094e 0x6ac5c8847518fd 0xa341438afc8357) (w 0x121c3fd86ae835b 0xa1e0d58c9b193e 0x6140ff80690e15 0x1f0c46688e70b72)) (q (w 0xa1c3a780f7035a 0x2bea0c2c1ab0f66 0x1d3c07b8a4d12c2 0x6b61018463090e) (w 0x6b448285070d91 0x80c0d48afd0dae 0x326c24b87db030a 0x6160d587b3193e))) (q (q (w 0x31240d5c8070d95 0x19dc1f941ad8f1a 0x2ac1684287873e 0xb1c535428d8482) (w 0x2bc1ba42c78482 0x4cc22e4349822e 0x11d60c884d48267 0x16e4034807b07a9)) (q (w 0x8b407b888a87ab 0x9e443f83f48ca7 0x9942d646af8662 0x130c3b246cd8ac6) (w 0x1a14223470b8bda 0xdce1c183728d0b 0x1ff6007800b15bd 0x21fe13289391775)))) (q (q (q (w 0x222e151829b1775 0x2bb245dcb0d0d7d 0x272466c1d500b6 0x23340e948e7908e) (w 0x414342883683a7 0x331c2ea87aa919b 0xa8c6238bb88bab 0x214c250841919f2)) (q (w 0x33c463e830d0c96 0x1cc0de814492b7 0x25ae1078a0e80e7 0x27962dc8aff03fd) (w 0x19421f5c3eb0289 0x11bc236844706ce 0x252c19a8333117a 0xcce1b086c712ea))) (q (q (w 0xcd625a84af0c4d 0xd9e0ac815d09e5 0x1b1c19a83170665 0x25d435983670746) (w 0xfda199c57d06c2 0x52e223814b0726 0x1ff218fc0f9063d 0x1f5c0d181f5161a)) (q (w 0x2b120fac1cb0a3a 0x1a418786430ffe 0x147416981f50402 0x226c3dc82030396) (w 0x22b20fac2a703ca 0x24842db43358a0e 0x11b6234849c86cf 0x3ba237c469093d)))))) (q (q (q (q (q (w 0x24c048812d004e 0x215c1884027806a 0x26d2077c4690123 0x2f409c412d86c2) (w 0x189e10788068afb 0x19463ec856b0f3d 0x1e5a110c1730441 0xe843b246c78c32)) (q (w 0x244c3ec84a9182e 0x148c28389ad1122 0x1e5c5f7803d08c6 0x1b1c04e80910356) (w 0x1f7459b87648d8f 0xd0244dc5070a12 0xa7c3dc49218056 0x1b1c60a87b89297))) (q (q (w 0x26d617787648d8f 0x252a50bc2ab085d 0x252e363809d041e 0x13bc35c8bcd1325) (w 0x22fc15188910a12 0x7fc034802b125a 0x101432884a3036a 0x305c5a08ab116aa)) (q (w 0x5cc26e894b0a3e 0x80c3cb8bef0b6a 0x229c0b8492d8d8e 0x156c11e82651652) (w 0x85c38989b90eca 0x1ee428f86c70406 0x1e5c5f7892d182a 0x24b43b2494b807a)))) (q (q (q (w 0x83c14c87b8925b 0x1b1c4a5809d125a 0x15ec42284ee8d8f 0xb2458a81b50fba) (w 0x128c11e855b0d8e 0xe8425487d91136 0x226e132803d02e6 0x240c1018c4109dd)) (q (w 0x15ec28485b71196 0xd3c4908d04925b 0x24b43ee88bf1243 0x2d040c484050946) (w 0x1f5c3ec876509ba 0x92c3dc851f05a6 0x9440e585188497 0x1b1c28f824b0952))) (q (q (w 0x1d92125c89b007a 0x252e254899b0c9e 0x1ee43ee857b1815 0x264e26e829f117e) (w 0x141c4d68463125d 0x19243ee87011892 0x83c6058be10af6 0x264c209829f0f72)) (q (w 0x1e0c4a587d90eca 0x226c36382d30496 0x24be0f387dc8497 0x266a4a5c7d90af6) (w 0x27324c9c4a90c9e 0x264e10789931296 0xb9c4a9860f09dd 0x664284892d05ca))))) (q (q (q (q (w 0x24bc2db8903013a 0x2d043ec894b0946 0x1f544c9809d182e 0x1b1c01e87b9054e) (w 0x226c3b2829f0496 0x20ac03d881c8497 0x7a413d42e5841e 0x207603d85508c1f)) (q (w 0x316a44dc0b50499 0x2f345f2492d8cca 0x20ac32187ff186e 0xa645dd492f8f06) (w 0x92c45d87d7053e 0x24bc3dc82f31297 0x252c01e492f807a 0x252c14f89b49297))) (q (q (w 0x92c62b494b807a 0x83c3638993939a 0x24bc3c1894b0f72 0x72c28e805c8f07) (w 0x287612587da925f 0x287e28a836b1159 0x238a516cc7d1025 0x48451682770396)) (q (w 0x1bf412a85cc91c7 0x77c10a8c7d0bfa 0x190c1868311125e 0x1f5409282f911c6) (w 0x17362c782a70ec6 0x6f2521c46b0889 0x1f1c3b1814700ea 0x9ec11282cb01e2)))) (q (q (q (w 0x20b442e85d104ee 0x85463e85c50dfa 0x24bc16981df05c6 0x1f54321830d0622) (w 0x149c2e687450ec6 0x1b1c3c187b9143a 0x2ac2526c03d0f2e 0x149c51681cb03ea)) (q (w 0x51c03486bc83eb 0x7d43e980510346 0x8943b28a7d01e2 0x9dc0e5851d05ee) (w 0x1ffc0908a2d11c6 0x1e5c2e68745149a 0x1ee401e87830d8e 0x2f32028ca1d0a4e))) (q (q (w 0x1b64317827b186e 0x2874293805118ae 0x2f32028c6c70f2e 0x1443cb827b1832) (w 0x1f642c086fd10ba 0x26d20faca1d0d8e 0x3c409445cd9746 0x27d410e8713155e)) (q (w 0x1b1c62b851d0396 0x1e0c0fa824b0b9a 0x2d42094c051007a 0x1af40c98851123a) (w 0x1c4e0e58aaf1586 0x1c4c23180f11875 0x1afc0948ab3155e 0x72c12585cd0592)))))))) (q (q (q (q (q (q (q (w 0xf43c1805103ea 0x4a614f8bba80a3 0x1ee20facb1504c6 0x17364a5864311e2) (w 0x30d4389c5631629 0x1074250474589c2 0x172c24f8c5d0fa7 0xc3410a821305c6)) (q (w 0x1f543a2872d139a 0x1ee436387c70ec6 0x173434986431296 0x17f412a8c1e8b97) (w 0x273418682150426 0x1d8c3ea85cb186e 0xf436382a70f2e 0x163c321894b0f72))) (q (q (w 0x172e10b891284ab 0x85424f87d3126d 0x1f7461b872d139a 0x1f1c3b187d504aa) (w 0x190c4a587b90d8e 0x92c63e42558d26 0x28b212ac4e104aa 0x1b1c27082550496)) (q (w 0x7e40d4870a8497 0x1440bd803d0396 0x1e0c12587d90a3a 0x7e4101899284ab) (w 0x1f640bd851d0396 0x1444a587b90496 0x1736363803d0f06 0x92c3ec81cb1751)))) (q (q (q (w 0xdca2fec03d0f06 0x17f428288f70896 0x92c3ec851d0396 0x1440bd8783007a) (w 0x1e0c5a885cd04aa 0x16aa01ec24b0fb2 0x20b2028c2f70d6a 0xd841b3424b8cde)) (q (w 0x34c07942558b0e 0x1e4a1b3c1470292 0x160c3dd45ab980a 0x105c32c45cd8f86) (w 0x340c18a45fd882a 0x1b1e07d8a428d6b 0x23aa385c5851025 0x67c00b81df04b2))) (q (q (w 0x3b4188809701d6 0x46c22d40178292 0x5c18640ed88b2 0x46e401830c802f) (w 0x261212cc84509e5 0x7aa279c569045a 0x16d45b541eb841e 0x1d8e5f3831e8e8b)) (q (w 0x6f415d82d50b89 0x174c474898b0286 0x3dc3a747838db2 0x20f415888ee8f2f) (w 0xad4479830e8fa7 0x83c03d87d3055e 0xe641a28c5c855f 0x199e3338522856b))))) (q (q (q (q (w 0x3408b86e906e9 0x1f664cd8c7a8fa7 0x200e57e85831919 0xe5a422c1b517ad) (w 0x208c45c8147087e 0x1ec24f869f0d26 0x148c1ad8334887f 0x201c338804a866b)) (q (w 0x68c35e404b80f6 0x68e0e5851d03fa 0x1474428cb0f15f9 0x130c64f843d0396) (w 0x148a471cc9f1722 0x11ac21f48e98a0e 0x23ae471809d0fca 0x83c2d785070359))) (q (q (w 0x1d3c17c88e3013a 0x6b664f8b9111d6 0x99c471c29f15f9 0x327c0d685cd0cc2) (w 0x2ac457e41ad9722 0x14740e58bfb05ee 0x4ac18f874e91d7 0x80c179831511ca)) (q (w 0x1e844b68ca311c6 0x27410785cd051e 0x127c34f882311d6 0x10f45c88c9f0406) (w 0x4ae0d684630fca 0x127c34c870111d1 0x4ac0d6831f88c6 0x118c21f87e491d3)))) (q (q (q (w 0x23ac21fc1ad013a 0x23ae21e8c9f1722 0xbcc35f88e900a1 0xa3c64f85cd1722) (w 0x33340f648ef8b9a 0x87c24f869f0c42 0x6b423187ef1776 0x2740da88eb0256)) (q (w 0x327c21e88ef0396 0x2cdc5c8421f8b9a 0x87e474821f193e 0x118c10f812b10e1) (w 0x1a8c1b9412b835a 0x72c28e8cdd115a 0x4ac1698aaf11d2 0x6b421e8c9f087e))) (q (q (w 0x2acc18f80508257 0x2fec56182031602 0x14743f082f31786 0x30b42e640518396) (w 0x2fec1018b9100a2 0x160c64f843d0a3a 0x72c55841ad8256 0x6b417b8803043f)) (q (w 0xc7e64f843d1722 0x22e43808335072d 0x80c18786430c92 0x200c0d18069063e) (w 0x17340d682d305ee 0x10f4095858300a2 0x22ea028cc9f1722 0x2e4464f82f3051e)))))) (q (q (q (q (q (w 0x160c3f08128835b 0x20f218fc2990256 0x33b416480f1036a 0x3c41698c64866b) (w 0xcd61078ced066a 0xe6a0d6c31f0359 0x3cc039431f80f6 0xd9c23c8077113e)) (q (w 0xd2c3ff874718ba 0x30b4507864305f2 0x1d9c3e487df1056 0x2e4464f83cb041e) (w 0x6b42e68051013a 0x83c048812b0b06 0x6b4028809d0b9a 0x6b42e6820f1076))) (q (q (w 0x160c3cc8051013a 0xb92039c2950256 0x24b2023c9ef008e 0x1a7c33880470b92) (w 0x31c3e488070d96 0x83c03d88d1018a 0x14404e81ad0b9a 0x160c0398ca30ece)) (q (w 0x191c3ed40478256 0x2d841f940518e6e 0x1ce37e8885102e 0x1cda03bc20f1225) (w 0xca079c7390af2 0xe044c0412b8ace 0xb961e883c4835b 0xc7a1b9c20f0f89)))) (q (q (q (w 0x33721cdcbe51182 0x2dec02943d18396 0x11240e7443f8b72 0xe622c1c7710a8e) (w 0x20bc41b43e587ca 0x4b6234812c8b9b 0x1ffc07c83eb1421 0x191e32183eb90ca)) (q (w 0xd6c34d848f0f49 0x22cc51784a9036a 0x123c28487c0891f 0x167c2ce85070a9e) (w 0x28843e0448f88e2 0x33fc2a584a90a9e 0x26ac195811d0166 0xb4c17087a50486))) (q (q (w 0x1e4c1f586ed091e 0x494238864712a2 0x10c4095856b0b6a 0xf8623483e0823b) (w 0x1efc149828b0869 0x4ac2b583dd0f26 0x11a453b43eb8862 0x2ecc1f481dc886b)) (q (w 0x10d621a88230292 0x86c238c06f0e19 0x1a428f818903fe 0x123e2b586a90ad6) (w 0x80c18880890e89 0x21f416481b51456 0x128c254879f0d52 0x2a8437d823d0742))))) (q (q (q (q (w 0x1cfc21a8069091e 0x14fa044c12b0ad6 0x1dd425e80af1036 0x90c34d89450782) (w 0x2be1ee812b175a 0xf060d288e51775 0x47421880af0111 0x10c277408987d6)) (q (w 0x17a446e8149002e 0x1a7c349864d1046 0x16d423487a9093a 0x1ca43d687a70eb6) (w 0x1e4414a8bd30a12 0x4ac25487b10ad6 0xf741f580890946 0x27410780ee8087))) (q (q (w 0x2be2b58791108e 0x268c05784dd0eb9 0x15ac04487910086 0x1482021c3eb0256) (w 0xa465a4089868e 0x2be5be86048053 0x69412189270782 0x2ddc0b040ef84ca)) (q (w 0x3bc4d5411d972e 0xa12077c243050a 0x31cc455412b832a 0xcbc53f898f0526) (w 0xe142d741618b72 0x16e4241828588ba 0x90414081608783 0x33dc00382c682c3)))) (q (q (q (w 0x313423f83c102c2 0x26ac165843d18fe 0x1420b0c5b9059a 0x136c423809d052a) (w 0x146253828f19e2 0x9062da88810291 0x1b9c140cab30499 0x116c22e86e900b6)) (q (w 0x2de413186be858f 0x2c4446c43c18b5a 0x33e403d80cb1112 0x125c1558c7d169a) (w 0x27421e84a70b6a 0x10d608c869087d7 0x35439b84270079 0x109e13583230192))) (q (q (w 0xcf425384db09a1 0x3134213824102f6 0x64c524424180f6 0x274253833d8a3e) (w 0x1443d042418482 0x29fc4c740518482 0x313412087a100a2 0x22541a840518646)) (q (w 0x31fc21e8c4d00a2 0xb140c38afc8483 0x273c19a41878b5e 0x109e63d8c7f19e2) (w 0x75421382f30781 0x2254004800700f6 0x31ec04e8c4d00a2 0x7565ac843d18fe))))))) (q (q (q (q (q (q (w 0x16c21e0c4a715d1 0x1c6c0c382f704ce 0x296c078835b13aa 0xca41e08a6b1a12) (w 0x14444a8009000e 0x31ec63f843d189a 0xa3c0ea41878482 0x65419f8cbe8483)) (q (w 0x1ec19a42678c56 0x34242d782c3066b 0x1c253826714d6 0x313402888950012) (w 0x31ec0ea8c7f087a 0x9046788187013a 0x10f4028889506a2 0x1572028cc4d18fe))) (q (q (w 0x7563488187822e 0x75408c829318e5 0x31ec6268c7f087a 0x24aa0eac1e500a2) (w 0x93457e8b79049e 0x225428b8a7f166e 0x294c0e982c70906 0x1f4c34841d3801a)) (q (w 0x31ec626843d03a6 0x31fc0ea81e500a2 0x74c08b843483a7 0x14621e8c7b00a2) (w 0x1440e9c51f0139 0x7d416540518b76 0x31b20eac2f31496 0x45c3438ac9053e)))) (q (q (q (w 0x313458a81d501e2 0x1e8406a8c7f05e6 0x125c63e8c7b051e 0x32f20eac43d00a2) (w 0x83c1f541f5969a 0x33c402885b9013a 0x7a45ee424183aa 0x1a7c411862f0efa)) (q (w 0x2d0457e42678942 0x1e8413386d7094e 0x31f42dc8241030a 0x90621e8051092e) (w 0x33c2133c21b16c5 0xb0e12081d5100e 0x148c36b896912b5 0x1a7c365849f0942))) (q (q (w 0x31f40ea82410586 0x14621e8051092e 0x11e420b89f714e5 0x127c25085250796) (w 0x1d34365869f0ce2 0x31ec6158c7f05f2 0x1442c087cd0fd2 0x1b2c34f8c7f168a)) (q (w 0x1442c08bb90332 0xc942b0810683ab 0x75417b87128483 0x7564038c7b18fe) (w 0x1f0417987131905 0x1442c08c7b03aa 0xa8c5a541d598fe 0xb0e3ff86930942))))) (q (q (q (q (w 0x1442c083dd0efa 0x2ee41ee82c2858f 0x31fc38980510b02 0x1714171887a8587) (w 0x93404a8a150b7a 0x266407882cb044a 0xb1c03a80790586 0x33c410a82131772)) (q (w 0x31ec1538c2b0bd6 0x7543e6876f0fd2 0x1e7c06a8c7f0e26 0x2912161c0510b02) (w 0x1a5c07881611372 0x31ec1ee82951696 0x85c38c820f013a 0x80c161828f19e2))) (q (q (w 0x586028858103aa 0x58406582950e69 0x58602885810586 0x2ee20c3c00d030d) (w 0x1442c081d58526 0x31ec63f82f70587 0xc941d88ac6858f 0x14d45a583f285c7)) (q (w 0x16d463e8bed019a 0xc34321867701ce 0x1442c082c70f3e 0x31fc1798cf105a6) (w 0x125c5ac43c198f6 0xf0621e83c107d7 0x1ffc1e080dd0139 0xb1c3cf830d0c86)))) (q (q (q (w 0x31ec1798cf105a6 0xb1e028858118fe 0x31ec17b82a31771 0x1604163873518fe) (w 0x4ac00942c780a2 0xb1c1658119022e 0x10f463d80510b02 0x3ac093830c8257)) (q (w 0x190c3498b4b126a 0x31f42f987ff0bce 0x4ac06180e3028a 0x4c3a6829519f2) (w 0x3c408b81150232 0x1442c0843d0596 0xb0a075cc7b058e 0x33c463d80eb046e))) (q (q (w 0x145c2d740eb851e 0x54a093cc7f058e 0xd6047808d006a 0x23e10b89c7137d) (w 0x1fc01a81f30b75 0xb245bc808f0e32 0x2dd456481270716 0x31fc2d785ad0a0e)) (q (w 0x3c418380eb058e 0x45408b81190026 0x10f463d80510b02 0xf419d8408806b) (w 0x30c06480d50e6a 0x22542288a570f3e 0x45c08c80130906 0x31ec0788c4d01d6)))))) (q (q (q (q (q (w 0x31fc21e803508c6 0x2c5201ac0510b02 0xd400482cb1592 0x31fc63d82c701d6) (w 0xb2c5e4801280ff 0x316404e408f95b6 0x3ac01a807f011e 0x31ec0288581058e)) (q (w 0x2d4140407f887a 0xd403f845b0596 0xb1c63d8c7f087a 0x17ac3e0403581d6) (w 0x31fc63d80eb006a 0x58201ac0510b02 0xd424b8c7d058e 0xa2c0ea4035887a))) (q (q (w 0x1fe195811c80a3 0x1b0c179811b0f75 0x46c3b0408f85a6 0x23c08c887305e6) (w 0x2c12047c0f105a6 0x190c18680b58526 0xb4c17981450ffe 0xc3414787c481d7)) (q (w 0x1ce44a187ff0c86 0x1442bd80eb0fba 0x23c07180db05a6 0x249c586828d01e2) (w 0x15ec2c38035172e 0x1de2047c0c300a2 0x1442bd828b0526 0x6a40578d0481b7)))) (q (q (q (w 0x12ec5dd40e383e6 0xa2c1498b2501d7 0x23c01a82c501b6 0x1b9c0718a2a81b7) (w 0x1c01480db11ca 0x36e0478283006a 0xa4c057c0af1775 0x23c06d807f04ca)) (q (w 0x6540af407f806a 0x24943618119022e 0x23e01a807f01de 0x46408b89e71161) (w 0xd403f892501de 0x2c34646408f811e 0x3bc49281a50dca 0x1442c3803500fe))) (q (q (w 0x6444924051811e 0x146028803500fe 0x1fe3d285890f81 0x2252047c3b91091) (w 0x2eb445840db89b6 0x1460288c8f006a 0x1d32071c4630939 0x21ca08ec7410b12)) (q (w 0x300a009c0130af6 0x125c66f41278a3a 0x57e2ab85468257 0x24020b0c51b1615) (w 0x10fc2c141d5892e 0xa062bf8ce283e7 0x1b1a141c51f1371 0xcb4120428d8b16))))) (q (q (q (q (w 0xb0e2c38b708483 0x1572162c00d0691 0x162c46642c7801a 0xb8e19682e28657) (w 0x9a19dc58b1549 0x161c2764027829a 0xb8e24b82e28693 0xcca1c5cbf310fd)) (q (w 0x11a41a443338ace 0x125c1dc89dc8693 0x26640a2803d0186 0x2e221e0c051006a) (w 0xa0c38c44098852 0x80c1078217013a 0xf043ff8643061e 0x1fdc3a6879f05d2))) (q (q (w 0x45407880510f82 0x323c08c81170026 0x85c38e44278d86 0x27221ac2030506) (w 0x45c009843506e6 0x1f143618c8f0232 0x1f121b9c4270af6 0xf041b9857b1012)) (q (w 0x144213857b0f46 0x323c08c81170026 0x2c821b9c6c301e2 0x46408b80130fe6) (w 0x109e1b986c3191e 0xdcc1508b4b149d 0xf043ff869307ba 0x3c408c81170026)))) (q (q (q (w 0x454213857b0e9a 0x1e7a1b9c6c3191e 0xa8465743c197d6 0xfca213c7c507ba) (w 0xc34213843d92aa 0xe7c2bd80d50b6a 0xf041b982cb05a6 0x4a213cc8f00a2)) (q (w 0x11e664786e70506 0x11e402d8133009d 0x323c16882cb0d86 0x13c01b8724809f) (w 0xb4423c805b0d86 0xa7c1824037991e 0x323c3f98779006e 0xbbc19a87c4806f))) (q (q (w 0x11e40e4809d006e 0xf041b982d10596 0x278a01bcc8f00a2 0x13e004800d16b2) (w 0xf041b98035006e 0xd201bcc8f00a2 0x7fa027cc8f009e 0x2d5420280130056)) (q (w 0x323c0e4851f1682 0x274108806c8057 0x1b60da87790056 0x1b417786df0f89) (w 0x35401b871d009e 0xdcc16882cb05a6 0xde64780510782 0x323c1778b590441))))))))) (q (q (q (q (q (q (q (q (w 0x1f1436f871c809f 0x272036c2190436 0xb440da80d5103a 0x323c02883c106e6) (w 0x1de2099c0370406 0xb4c06a804f00da 0xdcc16580370266 0xde64780510782)) (q (w 0xe2a027c64d084d 0xcc4209840518de 0x4ce06a83f711fe 0x24645be806d0055) (w 0xae64780350a9a 0xe7c027867d0265 0x1c00486e70056 0x1fdc06a80350b6a))) (q (q (w 0xdcc16882cb05a6 0xae64780510782 0x1ce42f9888504b5 0x72404e82ab17ca) (w 0xd41cf83bf0026 0x13e36180d5191e 0x1ffc22f869301c5 0xaac5f2805b195e)) (q (w 0x3541ee809d0dce 0xdc015804f0d86 0xf04647837305a2 0xf540ee406d80a2) (w 0x101419882a3195e 0x24645be806d0312 0xdc015804f0a9a 0xdcc1ee8c8f05a2)))) (q (q (q (w 0xd43f980510782 0x212c53a85508057 0x3541b98c8f00f6 0x1f0410780510782) (w 0x3a01bc02b0af6 0xb2c37382ef053e 0xf041b98c8f006e 0xac2bd87eb00a2)) (q (w 0x35436f403783ca 0xf041b982cb05a6 0x15ec3e08c8f00a2 0x8d443d404f8056) (w 0x190c3ff89990082 0x54101884b061e 0x152c1df801308f2 0x1b0c293825304d2))) (q (q (w 0xb4c3e680d5054e 0xdcc16881c90596 0x27464780510782 0x13c38c87c1006e) (w 0x1b601a802b0af6 0x7fc0348c2f0291 0x1b45dd81890436 0xb4c3f580d50a3e)) (q (w 0xf041b982d10596 0xdc04e8c8f00a2 0x15ec02787190f82 0xbbc09440378056) (w 0x1fac16582d1006e 0x323c1b9802b0af6 0x1b0a015c0510782 0x16c373403787d6))))) (q (q (q (q (w 0x1b0c01a884105a2 0x2b92027c037191e 0x30c65e406d94fe 0x2e2419f84130822) (w 0x27408c81170026 0x125c1dc8037009e 0x323c01a802b007a 0x16ea009c0510d86)) (q (w 0x1f02015c8b109f6 0x16243d3403799d2 0x28401a404f8f9a 0x16d421e40a18026) (w 0x99463c40e381aa 0x22fc49c84db020e 0x152c1cf80e30826 0x324c41a85571146))) (q (q (w 0x38e0098051006a 0x2c9208bc2f716f9 0x24e408b85ad1626 0x4c01a88b10aae) (w 0x4ce209812981c6 0x1e4c03d888711fd 0x88628f809d066a 0xcbc2d6838d1649)) (q (w 0x155c26e84db022e 0xd40f38012846b 0x694151863683cf 0x88411a81e7022e) (w 0x22c409488a3079a 0x14401a839f0266 0x38c05083dd0026 0x38e41881488143)))) (q (q (q (w 0x4c01a80a11091 0x45e08b85ac8143 0x306a094c0eb0b5d 0x161c3a341338406) (w 0x53c35a41e78e9a 0x23c0094221852e 0xd402880a1007a 0xbcc61e8036811f)) (q (w 0x2b9a134c83505a6 0x10041348c290916 0x8d445f8a7f0852 0x20d420688b10aae) (w 0x228c00983b3011e 0xd402880a1007a 0x4c0298c28846b 0xd402880a1007a))) (q (q (w 0x14c63189ac84d3 0x274179803705a6 0xd402880a1007a 0xbbe41a82690026) (w 0x22e425082b5093d 0xd9c32588530c86 0x1f7c3e48767081a 0xbe40f3805101f2)) (q (w 0x8d4009883504d2 0x1c5215ac6430ffe 0x50c037827b04ce 0x10342da82b500d2) (w 0x3c417782d1015e 0x3e42dc803505ee 0x9a417c81e700a2 0x48411a8013106a)))))) (q (q (q (q (q (w 0xdc169830d0c86 0x4c41a826905e6 0xbbc16881c90056 0x3c401a8013106a) (w 0x2b4a009c08f046a 0x14c2d4402b85be 0x14625e84bb0fde 0x23e17988a11955)) (q (w 0x213a057cbbd1981 0x135c4ff41218a12 0x79e16e854a8393 0x30a211ac41912dd) (w 0x155441b426791e2 0x3243cc426985b6 0x1340a042b58e5e 0x1b82026c123023e))) (q (q (w 0x133208fc6ef0c9e 0x15342a483ff0ae2 0x1c5208fc5b9023e 0x1c3c388871d1502) (w 0x5060828b6e8247 0xb465df8cc3028d 0xcaa177c80d1071 0x1f9c3da87f706c2)) (q (w 0x1ec413487c08657 0x3404042698fc6 0x2d243f3400d8012 0x1e8a1b3c3970103) (w 0x17321b9c7990df2 0x1ec4fe438b8b16 0x47a1d9c7930e56 0x7242bb43ff8952)))) (q (q (q (w 0x193454a442795f2 0x1a5444c8d1e887b 0x11a40e1445f893e 0x1ae20e1c7ab0f62) (w 0x1ce416180c90dba 0x1f9c3d187b50fee 0x27223fccbb08f3 0x20a40e1448f83b6)) (q (w 0x70e03d8269041e 0x2cba134cb7d023d 0x9a2276c21b0b72 0x43c844fb8526) (w 0x11fa29ac7990f3e 0x134c1fe88bf0386 0x13ec13485b909ba 0x125c08f84a307fe))) (q (q (w 0x38a0e1c269034a 0x11fe39580c906c2 0x70c3dd87c100f6 0xffc24b85270a6a) (w 0x2cd404e41c389f6 0xffc13485b90386 0x70c59a82aa8387 0x70e1ff82690b72)) (q (w 0x1d4418280f1101d 0x1a426e88bf092e 0x12dc2dc81891a0a 0xff449c85410386) (w 0xc1608f8269080a 0x14d632188b90731 0x1eec3e083491099 0x21f41698535061a))))) (q (q (q (q (w 0x1a419882a7060a 0x16e46828405092e 0x13745cc81c3096e 0x47c1ff82690312) (w 0x1eec23f87c0823f 0x10044e641c38f26 0xc161078abb1212 0x1e645ea88070ce1)) (q (w 0x125c0e1820f060a 0x47c155809d07fe 0x47c04e807b09f6 0x27403481a2823f) (w 0xa7c08f41c38292 0x155c330411f84d2 0x47c21f86cc84d3 0xd2614c811e860b))) (q (q (w 0x8fa1ffc29b023d 0x110a11fc11f077a 0x175416882b50286 0x327432187ff10ca) (w 0x152c1cf8265061a 0x47c2ad823f07fe 0x97424b83050ea2 0xba43da42d1823e)) (q (w 0x327223fc8c90e82 0xb44169847f047a 0x156c11f8305092e 0xe7c4db42d1823e) (w 0x1cac3a187c50ec6 0x13ee2ad87930f76 0x189411e82651939 0xc1411f84fb05a2)))) (q (q (q (w 0x47c24b83ff0ab6 0x5ec570423f8692 0x51c2fa861d03e2 0x72c0b8809d00f6) (w 0xb24078810d036a 0x189417a88a70596 0x8fc08f84970b72 0x125c312823d0026)) (q (w 0x10fc08f823f0abe 0x5c612e811e821b 0x295a026c04d0275 0x24641cf8135056a) (w 0x2de421a8a0e826b 0xb2626b87c50952 0x30f42fa85971735 0x1eec15a872f028a))) (q (q (w 0x4d416484690f32 0xa6c1d082cb01e2 0xfe42ad857709ae 0xb2c1d08919155a) (w 0x157c086817105ea 0x47c1a4823f087e 0x2a543d54135892e 0x10fc2af87bb0fce)) (q (w 0x125c08f8349047e 0xd8465842c9826a 0xe7c4cb89b10882 0x4340b885490a96) (w 0x43608f855b026a 0x43608688570591 0x1c0425483f9084d 0x156c32485490a96))))))) (q (q (q (q (q (q (w 0x4340b887e70592 0x10fc08f823f0abe 0x23e423c42c9892e 0x1ec14d84c1013a) (w 0xfe4195857700d2 0x152c25184a9073e 0xb24234855b0a92 0x125c2dc8135021a)) (q (w 0x10fc08f823f0abe 0xa2c08f410d82e2 0x161c3f5410d821a 0x26b4361411f8fc2) (w 0x168c49c4135808e 0x8f436186e1026a 0x47c41a80470026 0x14c02386c31852))) (q (q (w 0x99c361411f808e 0x1a7c326804700a6 0x47e08f84130942 0x1b0c08f8269006d) (w 0xde0238053106a 0x158c2bb80db0d99 0x3ac28240db82ee 0x16143d0411f89fa)) (q (w 0x5d411941358f22 0x1014119417182ee 0x14542418a17120a 0xd464d83230652) (w 0x18bc4cf423f808e 0x128434b869f0566 0x1ecc209826781aa 0x614157809c84d3)))) (q (q (q (w 0x266c14787c30f66 0x2a4403282690f42 0x272134c035008e 0x27cc5c942af97e2) (w 0x11741e6805714b6 0x2e4a164c36f08b2 0xb241b5851503a2 0x5c3d242c98906)) (q (w 0x1a403a87fd0532 0x193441185e90292 0x32f434f809d080a 0x2f4c50583310942) (w 0x5c42da8a8519aa 0x1eb43d3875b0826 0x19413485850b72 0x9a602387d9092e))) (q (q (w 0x13b41e18aa719a5 0x8cc11f83410012 0x14542418a17120a 0x9a4191832906d6) (w 0xd402387d9092e 0x1012004c4131936 0x106403488890662 0x6940d48cd503fe)) (q (w 0x5c42da82331116 0x11c24b80650b72 0x8fe20c83ac82e3 0x19404e82ab19aa) (w 0xe5a032c047092e 0x2c3c11942698ce2 0x326c36680650b72 0x326c366806502e2))))) (q (q (q (q (w 0x5c45d38b9e8467 0x112c2dc803500ca 0x11c06d80470466 0x263ec80091936) (w 0x2e1a032ca890f45 0xc0a06dc895096e 0x5dc5ab88a10542 0x155c243889501b6)) (q (w 0x1f842c587ae81b7 0x20d4147825082e3 0x942119c00901b6 0x8cc181423b8476) (w 0x20d411d81711436 0x3342119c00901b6 0x286c1198ae7079e 0x155c06d883502e2))) (q (q (w 0xb463a982338012 0x24182c4db117d 0xcae11980090cda 0x1a4c33b80cb07e5) (w 0xd062da8419126a 0xd042f683b9122d 0x4c193846305ba 0xcac16882330646)) (q (w 0x2d6415742d18012 0x17b449a869f1046 0xb74168839f122e 0xc8c193846319ae) (w 0xabe19580130466 0xabc168c42d0609 0x20d2119c0090466 0x8ce11984871336)))) (q (q (q (w 0x1ca2157c44f0a8d 0x323a16ec7390afe 0x1cf400443058952 0x146c6474341991e) (w 0x8ce11983498b76 0x29ba1d0c0790291 0x323c2dc8009060a 0xeb611986250896)) (q (w 0x1a7c5e9876d0f21 0x134c24f842d04fe 0x36c11284db117e 0x16d425488350026) (w 0x7cc08685b908c6 0x2411983ad0aae 0x12a441a427f8662 0xeb41e7c55703e6))) (q (q (w 0x1ca21f9c0090466 0xfcc06d8a0b05a2 0x4342f685b504fe 0x9fe00483ad0466) (w 0xb4600483cf0465 0x295c54280cb19ad 0x47426d80f7117e 0x121c24180db0656)) (q (w 0x155c0f984b705a2 0x8cc08685ed08c6 0x2206dc27f0012 0x18942248c8f19a2) (w 0x47a08ec0db0466 0x16e40f9c4a9133a 0x8cc312844b191e 0x2408e855b01b6)))))) (q (q (q (q (q (w 0x5dc0ba886881b7 0x2460b8a16823b 0x323c214842b085a 0x305c004423390d2) (w 0x2a1a13fc869191e 0x323c1b5800703a2 0x15c54341d18c4a 0x2adc00481d102de)) (q (w 0x36c647836b08ba 0x21a4119827f0c4a 0x2aa202bc11d150a 0x156c64780090952) (w 0x2aa202bc0570012 0xf745af416f8ab6 0x323c00481b300ae 0x4aa02bc3dd023a))) (q (q (w 0x2402b85ed1382 0x474647862501b6 0x2ac0b2854c80af 0xdbc205845b159e) (w 0x43409583b9131a 0x74611a82dc8367 0x22119c35b0729 0x74211acc8f0952)) (q (w 0x15c0d985ed06b6 0x1894647800901b6 0x9fe26d834083a3 0xcbc14a81d183a2) (w 0x47411a897915a2 0x1894647836b0012 0xb462548cfe846b 0x2406d845b046a)))) (q (q (q (w 0xfda11ac625191e 0x8cc33588850196 0x15c0d985ed0b6a 0xcbc13f839f01b6) (w 0xdac0048235076e 0xb743128c8f023a 0xa5406a806485bb 0x8cc335888507ee)) (q (w 0xedc197827f05ba 0x4742da8235073e 0x36c02b81b30bda 0x1894647836b0012) (w 0x74415188688367 0x15c00485770ab6 0xc140b7886880af 0x323c004805709be))) (q (q (w 0x15c4bf832e80af 0x4741b581b308a6 0x15e0048625191e 0x16e4254816f03e5) (w 0x5be0b7811e823b 0x323c02b811d0691 0x8ec00940578012 0x13742a1411d9566)) (q (w 0x15c06d8883023a 0x6940b041b38012 0x220c08e85430366 0x6ce004805701b6) (w 0x314c5f68bab00fd 0x30a416985571926 0x36c08e810d0bda 0x4c112800900ae))))) (q (q (q (q (w 0x150c66b82930366 0x15c06d8883023a 0x150c15181b30012 0x2402b8883023a) (w 0x2694181407f81b6 0x1b8414f82930aca 0x30a441a80131566 0x15c06d88830012)) (q (w 0xe7c49f411d80fe 0x117422c8bcd01e2 0x190c14388488367 0x3345f6830d044a) (w 0x6cc6508ca519e6 0xa7c14983ef09f2 0x1fc61482d30b6a 0x29fc2f68a850826))) (q (q (w 0x26b408e85151272 0x36c44180090aae 0x8ec2a1407f80ae 0x15c441811d00fe) (w 0x2f82004c00901b6 0x300202bc69f0c9a 0x2ef4661407f8696 0x4762ab893881b7)) (q (w 0xf620d9cbf10385 0x70e2dc806900f6 0x1f0a0e8c331189d 0x25c43cc4233861a) (w 0xc442c889cc846b 0x9fe42080528477 0x8f601a823d0025 0x1744143c0091059)))) (q (q (q (w 0x2fcc132854285bb 0x2c22132cc29023a 0x43402343058a36 0xea4608432b892e) (w 0x110400d80410746 0x219458e83951672 0x14121a0c3611172 0xe621a4c4fd1246)) (q (w 0x414223436f80de 0x1f521d1c3a3075b 0x12bc3ef87ed0a6e 0x25621e7c047096a) (w 0x5c21ecca951002 0x27321f7c0470d36 0x5cc11143f3841e 0xfde4ca882a82e7))) (q (q (w 0x42641c81090d49 0x424103820b1631 0x6740f7410997ee 0x1f020cec2110a4a) (w 0x2642103c719042e 0x155c0af8549077a 0x4342dd43f99852 0xee408680ec87ff)) (q (w 0x109e28f847481db 0x5640ae82c30edd 0x514035861a8587 0xcc642406b8292) (w 0xada21ac7e5008e 0x147428c42b7953a 0x2d3440c443f8396 0x112606a87da8883)))))))) (q (q (q (q (q (q (w 0x266c19581f50fb5 0x1cdc14787a10192 0xcc06485f7006a 0xa8439b828f0f42) (w 0x7d63c6807b0f1a 0x1e32225c1151379 0x19340fa87c31056 0x25a4624444f94ee)) (q (w 0x1e342db87010f86 0xcc605803303ea 0x113c0fa87c30f1a 0x106c20e84ea88a7) (w 0x3124250823b06fa 0x138401987ed0f9e 0x7d43e1820f006a 0x192c38088530f1a))) (q (q (w 0x24153882b0c92 0x1e34218844f08a6 0x8ee0fa87c30e6e 0x8ee11d804708a5) (w 0x214c41287851031 0x11ec025444f905a 0x8ec155885508c6 0x1e340fa87c3041e)) (q (w 0x118c53483968097 0x1ec40388550ce2 0x12c3a787d9022a 0x83c11d82ab008e) (w 0x27343c681f50f86 0x1f0c3c68033041e 0xf1c1d7404b83ea 0xd6c23189b283eb)))) (q (q (q (w 0x116211dc46108b6 0x1ffc1ad86930c26 0x8ec0788147102a 0x148c231890a8477) (w 0x2abc3d943af8d82 0x7f40da8a04878f 0xb8402580330a3e 0x1d3c3fc8c9b01ee)) (q (w 0xc4c3e144538f66 0x114c101803314c2 0x3202189c7b30ff2 0xcc3a78069105e) (w 0xc4e3d98c9b0626 0x15fc01982db1409 0x5444df871a88a7 0xcc50243138626))) (q (q (w 0x20bc18944758afe 0x15fc1538033062a 0x165c29143138b1e 0x80c40986f70d82) (w 0x1f0c23a82d30626 0xc4e2bf803308a6 0x1bda229c2a70011 0x210c0198813075e)) (q (w 0x1f0c18987f908a6 0x4fc57e43af8406 0xebc18987f90432 0x214c143413f8096) (w 0xcc09f8463093e 0xd2c4f8413f854e 0xcac22487a08433 0x52a143c04b030a))))) (q (q (q (q (w 0x1e820a5c3a501a2 0x51c4cc8069116e 0xcc16e813f0096 0x196209fc7b30b72) (w 0x118c2e485af0432 0x1bdc1e5801900ea 0x26c169843b0716 0x28143f288190d82)) (q (w 0x125c40989df130a 0x1fe409f87db0656 0x1f3c3b987b30626 0x1fe209fc0330fda) (w 0x118c23485071556 0x10d459c82550e9e 0x86601984970fca 0x35439b8c330f41))) (q (q (w 0x30c10c87db0196 0x1fd44ba89df117a 0x6d409f81cb006a 0x4fe02580330fde) (w 0x16e40258b0d10a1 0xc4457d4219827e 0xe2c4df81c30406 0x20b43f286430ba2)) (q (w 0xcc19584971026 0x8643d9813f0096 0x28dc51a85fc827f 0x277c42c80d107ce) (w 0x128424f80090b6e 0xcc3f687cf0ee6 0x204c143814485bb 0xcc34f86931046)))) (q (q (q (w 0x86409f87db05ba 0x2e0c58e87f4827f 0x125c3f2838b0f66 0x50c02580d50fb6) (w 0xa1c2db8859027e 0xa4414442198066 0xb4c10c87a10513 0x1f0c01982870dd6)) (q (w 0xacc2c6421992da 0x1a42fb894f006a 0x2bf40d28b0f03fe 0x86414487a10536) (w 0x4fc2dc804b0066 0xda420a8a708433 0x127c250803b06fe 0x21643498085072e))) (q (q (w 0x19142fa87ff0bb6 0x1b5c3ed403b80de 0x97c55742898656 0xa2413387b314fa) (w 0xec38d821b15fa 0x10c43d087db12ae 0x614195828709c2 0x1fb43e78035008e)) (q (w 0x4fc078804b0066 0x27343e1403b8406 0xec10180330542 0x34843d042198432) (w 0x174439b87c3051e 0x1bda143c033105a 0x273414342898066 0xec10182190066)))))) (q (q (q (w 0xa1c4e68afa850f 0x12c01982030076 0xb4c30989fa8077 0xa1e01988130d26) (w 0x12c01a82b1078d 0xa1c148c2d301e2 0x11043ed4287827e 0xa2423487e5092e)) (q (w 0x4fc14882898066 0xa1e10c82870ff2 0x326c53e825f1705 0x12c3fc8289006a) (w 0xec10c813f01e2 0xc043cb87b28077 0x99c3d9425f85ee 0x1e843ed8b4d155e))) (q (q (w 0x12c01a81850656 0x8ca0c2c13f01e2 0x61440986430532 0xcc143803b04be) (w 0x279201dc219027e 0x1e840d2883f00d2 0x97e02587ef051e 0x20b432185d10466)) (w 0x1cdc01981851026 0x61601d8afd0432 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4206339583997645340719),(1,3874194599633979097127),(2,14794586003383372562438),(4,1523835),(5,125356406538375),(6,9866182799),(7,125356406538379),(8,125356406538387),(9,15704932475),(11,435608955238972847604703897867519176917002),(14,15238852613418789494818),(16,70427603630808318149271692),(17,109962371203209),(19,534852967607865303783185719431),(20,1094477526070321287),(21,114852565098911132379734061),(24,8781695138456325701800),(25,16241320050),(26,16242262139),(27,128657491943547),(29,133055873720434),(30,14362787926),(33,7084112739684938604602),(34,11585073225236054728730),(35,16242131067),(37,16241770610),(38,544759510679549847462585991314),(39,128655343706179),(40,1139536614437609586),(41,133605495619799),(43,194068164870191),(46,11806988166701509853249),(50,1135009372893569078),(51,515044717463179285298995609736),(53,117578587792402862385053713),(54,8966144560948835942604),(57,549711571813479421736699748374),(59,1657393389530259503),(63,123315045759643545905078338),(64,1135035763588563019),(68,202317387866183),(71,1139516821147648168),(72,6174548016),(75,1288183430961635347),(78,1425454),(80,128654806835287),(81,127242468005662085500534803),(82,544757697290793403921059741836),(87,981886983817371675),(90,105565398663232),(91,106115354804248),(95,8117409665079062012051),(96,954879131560116373),(107,118477903405421912725274630),(109,119859250954267),(110,157233854144537),(112,64986515114354248252702858),(113,4966236174),(117,130304208887976),(118,73450361095387682943762578),(119,1094477526070411414),(121,1135040157205880856),(131,9335151504965135564988),(132,4036845962804783176065349556223149568021512210),(133,1825580289944514897476308764278790),(134,16309280983),(139,9335151504415446753448),(141,35738154647574),(142,139104530137257),(143,8781708649256550039720),(144,68726657867805),(145,76170370280931168071581712),(147,1058470171944280203),(148,9335043396581228634280),(149,1094495670428688586),(150,68726658129937),(152,1058467422225785007),(153,1071952929722081295),(154,1089973376619864118),(155,563008783467946031),(159,133055873171482),(160,12765696396991528583227),(165,7018560560293046806268540715483155),(175,139104530219218),(176,133606435258534),(177,98416089710726),(178,124804368777350),(182,14905419600110310195234),(183,8966189605741940785320),(184,125908712636539),(185,105565264421008),(188,23757471843),(192,1324083581899038743),(193,1324087979945549830),(194,1089993717987557436),(195,8634062617631083839635),(203,100067437764751),(206,111234458420405627988877326),(208,453138950417630017645032464410),(209,1058448728514699406),(211,1089973376486105234),(213,24763703344),(214,129206643695786),(217,86446866914426674370256918),(219,950361788171845811),(220,2170465435547780508135207559380998),(222,14351864157160289263626),(225,122607359049743),(226,10994736874783114616842),(227,10994736881380184383498),(228,202325776900203),(231,9003105606939157643476),(232,22415990831),(233,1957934),(234,990912328974688403),(235,128655344099466),(237,563008781655957551),(238,5906153486),(240,133606435119305),(241,24696561709),(243,1099011913835561111),(244,130845172359183),(245,1360122824748253222),(249,1094505567106973876),(250,12470512455318508298258),(258,117269494144196338226946082),(259,1053947875585507377),(262,166030618255402),(268,133055873491058),(271,1058448728581857449),(272,8412584595705207955609),(282,981886985562406939),(285,122060489244686),(286,128655411290235),(287,5838856217),(288,139102919499964),(291,71032767692543465094471831),(292,837769598330101906),(293,22482468982),(294,1089971177462849682),(295,134706416558269),(296,139104530292918),(298,531484136839012394),(299,7545972485668694524207276902482002),(300,4501537037571609673770),(301,1540278906819895321),(303,708174850711441352877300138009),(306,139104530170072),(308,28991635470),(314,4353913519544891490351),(319,1094496219915960474),(320,1414199006430904349),(321,96768768483463),(322,76472749435906350644691098),(326,1558295503815794717),(328,1089938737439678491),(341,14966702233),(343,623995533241017756670756626651),(346,981884784526180375),(347,53171148235784732490347592220961628166),(350,11585325460900115079194),(352,8781474434036232544391),(353,199027308847139),(354,8634076146022420242579),(355,8633918500243380584595),(356,42041744291722783612013032937929261230),(359,4612167954169413992495),(360,133606434627731),(369,1139531116678127770),(370,1103514964244193426),(375,15237492522483032907790),(381,8043649714780571410522),(382,1139544861848379573),(386,133606434980006),(388,7545972485668694524207276902219826),(389,139104529907894),(399,183623408468015),(400,14499591248083033849922),(405,14967038075),(409,563013182521303127),(410,102816283107375),(411,1468220762355195910),(413,409875950105747485),(414,124258304254087),(416,8376937258438290849410851113812002),(420,71939757254709649066024974),(424,9335106468968929001672),(425,62871485144761566481203340),(426,125359158403281),(427,130856447975590),(428,601707171482019217629267410998),(433,247615514018863101733507317775),(434,20771581006080498721295233621917253666),(435,12323560077001569042446),(436,12175328519691929477130),(439,22414934033),(440,3948013091778749390862),(441,1135026965079572534),(442,8634076146023963771018),(445,9335151500558296686639),(453,64877293428750),(461,40686628233238),(464,19193315335),(465,104576584920183399508426811),(469,12470404365078758055954),(470,12765696388194831515707),(473,58035154640957049504415791),(474,999917329071677587),(480,1135035761172635702),(487,13651680605516021547109),(488,1062978719843836079),(490,1026943322667925519),(492,562999985562935318),(495,9335124487216131956941),(496,68725584355387),(497,64877293658137),(498,1504267702456999950),(501,14698602671),(503,9003042556544374202491),(505,67078128672815),(507,5906112559),(508,76473524226179594636968118),(509,9335147001365508333783),(511,16309403863),(512,1053962169773678616),(514,13288988841),(516,1094495120403931271),(518,1053962171786944566),(529,67078128525338),(531,124258102993071),(539,15369650290),(542,238052656554043),(543,1135036313881764015),(549,986394433817034909),(551,123314935137725898669178905),(552,133055739748507),(555,8228234256805835194538),(559,70730204092631798191439931),(566,193522435842136),(567,23623344219),(568,100065222246415),(575,1135009371148263485),(580,133056477839526),(582,864790095776677935),(583,783695061820383291),(584,138553297944732),(585,6980075568),(589,601707171592830304607492587702),(594,23757406307),(595,16242262243),(597,562985691509047338),(609,139102986395829),(620,197919140020264),(626,1441220604597755933),(633,4501523500381562552346),(634,1071985919098724522),(635,837748700226207770),(641,67078128525334),(645,9335147005764158841032),(649,307042076882487431396084695084),(651,15906717900),(652,1135037963753504938),(663,3022936),(669,4501537042520552914994),(673,1139544311689805992),(681,1067475172176052429),(694,1751965683640090678),(702,66496823744058005826723980),(713,130857052070089),(716,23689961532),(722,1071980970490773647),(723,5906186254),(725,13577668429443907780662),(729,117660026568790),(731,28455157878),(734,14351864145614343323654),(735,8781677105915471716520),(736,14499438098204019736582),(737,211692274780913678),(738,14315123789751604543522),(739,14942159955973048975366),(740,15089733908562725388294),(741,1657393389530259473),(743,14362796118),(744,3514655),(745,3547451),(746,1288149352678916118),(747,157788307726395),(748,2957581),(750,3547409),(751,58830046847002),(753,98412129607727),(756,3547417),(758,14362820694),(759,3023135),(763,67078128320526),(764,29059375118),(765,122060220735638),(766,15052993573043837698114),(767,1801505279541166134),(768,1765476482522202166),(769,1837534076560130102),(771,3186983),(772,58829979475997),(773,163421989308510949497330810886),(774,3350823),(775,93700532201767842674294799),(776,3219755),(777,2883805),(779,15638225076),(780,535964093476372527),(781,14351864159359312551942),(782,3481903),(784,3547439),(785,247614909629780805311978291224),(786,138553096355963),(787,29058670639),(788,4706053855020639513415508895776790),(789,999917878961954951),(791,3547447),(792,4612167954171158822938),(793,3416379),(794,11585037196439035723823),(796,3121467),(798,61057653792573688533327926),(799,3350845),(800,80273610948709),(802,19193315345),(806,3547457),(807,15168430249),(808,1053959972763656298),(809,517961789863288861),(810,2515266406971510306941989988876316),(811,14942313105852063088706),(812,15052993570294320398402),(813,3187015),(817,3219787),(819,59378594349070),(823,3514703),(828,4243165518152600313878),(829,3514711),(832,157236270161967),(833,7248609368),(834,10588980587497104424986),(836,3514715),(838,7017998479299053705291418459914246),(843,5905793046),(845,1099011914909311159),(846,8191340772507713495179),(848,3219811),(855,60148413353793796551622678),(856,12323713192791696400398),(857,3416427),(859,12323424959116941123598),(861,166029410254865),(862,1058448728514674830),(863,8929070911221921120426),(865,138554170359931),(866,139102985822269),(868,7248478256),(870,16980345013),(871,3449203),(872,68725382848571),(876,28992028790),(877,2842959),(880,125356406628520),(881,175926223003677),(885,67078128672828),(888,68727396458544),(889,50581226250265),(891,8188248156),(892,8389574747),(894,28186722422),(895,50583642267662),(896,3481969),(897,59377990467632),(901,227057070923835),(905,139103925928117),(913,98967322034200),(914,68916963058801972490772634),(921,125906296438807),(930,13356005724747259985962),(938,15089887047994768236578),(940,819735405792378934),(942,102266662355002),(944,864771402066083904),(946,117659825143894),(948,981864992377716826),(952,133605831188693),(956,138550546071676),(958,157236001693710),(961,11145265864738762275911776184488809430484758118406),(962,15052993573043099418649),(963,1026942225639629000),(964,130855172620393),(965,133605831139541),(967,8966117539350199099539),(980,963872585039945786),(1001,8634076146022420430995),(1004,133055806652539),(1021,139102986346653),(1022,8781677098768578969742),(1023,3383583),(1026,4612235521360849805372),(1027,29058670640),(1028,19260776496),(1029,133606435258566),(1030,3383599),(1032,5905760270),(1033,27716960374),(1034,4966268942),(1035,67078128894040),(1036,8188248152),(1039,22482321456),(1040,24764170358),(1041,3547423),(1042,23623065677),(1043,517946946456313882),(1045,21475369007),(1046,28723593334),(1049,40686628061198),(1051,157236270161934),(1053,5906112560),(1055,157233853964302),(1058,770156221432193038),(1059,127558516924591),(1065,3514721),(1066,6174548015),(1067,2629724),(1068,3481935),(1069,2744623),(1070,3449143),(1071,6107144206),(1072,5906112529),(1073,707150362641645626),(1074,3383643),(1075,2892123),(1076,1135009372759720059),(1077,846779546028187787),(1078,8412557571359268733078),(1079,1818670),(1081,1134987379708313724),(1082,539769061058762446553242501160),(1083,1094495120471548102),(1084,35737282330638),(1085,4538191809097369010198),(1089,16980418780),(1093,15302221977),(1094,963875885588340800),(1095,23018946630),(1096,1135024766056366199),(1097,100617260753046),(1098,1139536064883155144),(1099,2892119),(1100,3416445),(1101,1089987120515678387),(1102,68727396458600),(1103,14315123807345938333762),(1104,16980418748),(1105,16309330098),(1106,1139516821147631770),(1108,123615100178949695544049670),(1110,1062978718233223343),(1111,1089988770453708864),(1113,133606502391978),(1114,2398346971951317434382),(1115,1071957328440713358),(1116,3383631),(1117,1089974476467519658),(1118,3416411),(1119,139104530268376),(1120,2744607),(1121,4697833489),(1122,127556637876399),(1123,100617059385486),(1125,549504030087807024),(1127,70126036465887687812391086),(1128,35737349308430),(1129,23623032857),(1130,414379548592275503),(1131,8781492448984833335435),(1133,123617277192009961460531234),(1134,3383659),(1135,238048629874705),(1136,292760367212576782),(1137,133053860446322),(1138,12550840474),(1139,127558516924462),(1142,11142315338119445266446),(1144,21476384833),(1146,1071985919098314891),(1149,916112505662629218849355423799),(1150,76472970805842434749710536),(1153,3481963),(1154,139104060407989),(1155,1540348728224276502),(1156,65425304379439),(1157,139102985756733),(1158,563013731203350588),(1159,1711436585058926652),(1160,95667175825457),(1161,202318528995376),(1162,7084252354570109820987),(1164,133604757168309),(1165,68916852234211894783967389),(1167,123624471534807940591845410),(1168,589328375478409852438632063142),(1172,1441290984818966593),(1175,1441281085925613633),(1176,8966117539351138853014),(1177,8966135555399117086874),(1180,16376332457),(1181,999917328870744214),(1182,8154384215269987958920),(1184,999919527894032538),(1185,157236001456153),(1187,1558304301117038621),(1188,4501537029324802768922),(1190,8634076146574324023500),(1191,531454995955105806),(1193,1630371791766306890),(1196,157236270161942),(1198,2351192),(1199,5905793038),(1200,5905793041),(1201,157234122432534),(1202,68916704768357243251392650),(1203,1558314197728321562),(1205,6979854383),(1207,5906186310),(1209,4501419935184533995594),(1210,27918286966),(1211,563017031550173213),(1213,59379802447919),(1214,68727396327512),(1217,4501537011730468978714),(1219,23689642006),(1220,68725382848541),(1221,549504029416636438),(1226,2629720),(1228,157236001693722),(1229,1925342),(1230,15973761193),(1231,170430141227058),(1232,130857051807913),(1233,133605830877365),(1234,8966117539901095518355),(1235,1094503917638303944),(1236,1071984269831356616),(1238,139104530301148),(1239,11585037213481465954351),(1240,1558296054712647739),(1245,1071986469458690123),(1247,19193348113),(1249,2028456387322249135360833805762570),(1250,563007132388515888),(1252,1089990971155439762),(1253,7248609372),(1254,67078128672816),(1256,1425423),(1257,50583440990268),(1259,1139540462862344379),(1260,6980042800),(1261,999920078252826651),(1262,999917328870326407),(1263,67078128353302),(1264,19194372122),(1268,11585118260682304167978),(1269,1139544860908806301),(1270,35737349341198),(1276,842273747780214938),(1278,531454995955130382),(1279,202318528995432),(1280,972846247176921180),(1281,1139544861848600780),(1283,999920078253801499),(1284,8377184878184582828580199610146858),(1285,64877025083417),(1286,999917324843294803),(1287,6979854384),(1288,1558314196654506013),(1289,36876591411765184360210458),(1290,222849156487367541195838472207),(1291,8228225255655572308142),(1292,29059686465),(1295,9335110967619747274927),(1296,14020088513050675339356),(1297,999917878961135687),(1298,73148203422957272563351750),(1299,15089733908562725429258),(1300,12766097225604768948250),(1304,869298093920854161),(1305,8670811983992216232071),(1306,183624683593798),(1307,123624987795925331175727122),(1308,12323911287395169435718),(1309,999917328870596743),(1310,6973711533054328791094),(1311,3874140543242431954978),(1312,4612235521359776251964),(1314,6936818045462168944774),(1315,133606435086515),(1319,193522435817501),(1320,999917878961684615),(1322,562998336295403549),(1323,6174228502),(1324,66498483964537087903039633),(1326,1630371791766306907),(1327,1657455519923535943),(1329,202318528970829),(1330,8929224050653963935945),(1331,999917878961135639),(1332,999920078253408331),(1334,1026942225773822109),(1340,8929061901822569136274),(1341,2883801),(1342,1058448728716075162),(1343,125358889951436),(1345,1071984269831381206),(1346,125358889861273),(1349,981884781506158646),(1350,70126036465887687812366510),(1351,15089733922307694616582),(1353,175930249584693),(1354,175930249584699),(1355,14563623030),(1357,14942272563556993163270),(1358,175926223003701),(1359,102816485294234),(1360,100067639099446),(1364,134156727967970),(1366,1022419930287661190),(1367,1058449279075868826),(1368,96768768688297),(1370,71939720181062681064751242),(1372,8670987648018593210506),(1375,7121294495598012334134),(1376,7121294492848293650486),(1378,157236269916174),(1381,67078128320529),(1382,8966144560948835467414),(1384,8966135548799832473746),(1386,1094498968963571890),(1387,1094498968963571893),(1388,73450582456316567458594962),(1390,563008781655957521),(1393,73147133372170714242826386),(1394,73450656243293413999018188),(1396,124259243778183),(1397,11437512813681830191142),(1399,1139514620849135674),(1401,981902378725728346),(1402,95665699864598),(1403,4612217478921505357866),(1406,133052987932786),(1407,71939498851661743459262606),(1410,105565197238336),(1411,1071980970490773638),(1415,130853629149353),(1419,837755298839748666),(1421,183625623232582),(1422,183625623232526),(1423,968374537145409671),(1425,157239760052279),(1426,139104530301116),(1427,1071985916481233065),(1432,8670969634721742692491),(1433,8781704123664945242278),(1435,139104060137653),(1436,1558304301117038618),(1437,8191345281055680061597),(1438,1139539913106628796),(1439,13355929156955920621615),(1440,15168037033),(1441,4612217502013866860586),(1443,1504251209647841294),(1447,1071953480082833547),(1448,15772401839),(1449,15705055338),(1452,1818799),(1453,67078128853006),(1454,7121262966551994310710),(1455,119311374590104),(1458,1589839395119661085),(1459,68726658138172),(1460,8965982411568625025088),(1462,8781713157805590397102),(1463,12765696396991528583194),(1465,8781442908838572515472),(1468,1053945679448522926),(1469,15973703895),(1470,15235186856),(1471,1026923531660058792),(1472,125356406538407),(1473,1058449279075877039),(1474,56826413423923039533088822),(1475,1099011914909573335),(1476,1094495120471548039),(1477,123615100178949695544115210),(1478,8191345281055143190685),(1481,129758144315562),(1482,129758144053323),(1490,1396179110363324438),(1492,124807120543914),(1493,1859777),(1494,1859767),(1496,1094495120404078731),(1498,24898388086),(1499,27649384496),(1501,125356406562984),(1502,119857236893723),(1504,9298230999063343480966),(1507,15973785814),(1509,128655343706227),(1510,117659959230487),(1511,8633913996085943459883),(1513,963872585039691799),(1517,6174400534),(1518,170430141227046),(1519,10884029392041627942946),(1520,175926223011887),(1522,19193520150),(1528,157236001628185),(1529,1876184),(1534,14942425704639981224002),(1535,9335110967618539217053),(1536,15053106169082238533698),(1539,202333762715721),(1540,1004403333962997902),(1542,8966117539901095764115),(1544,212947450041573385342862573574),(1545,134155654070452),(1550,117660697673751),(1552,1139544311690100916),(1553,68727664984093),(1554,68725584125974),(1555,8412697185146740474012),(1556,139104530170044),(1560,67078128885789),(1564,105565801365660),(1567,1071953480082858126),(1569,59377990467631),(1570,76473265958251212253388978),(1572,202317387800623),(1575,22414934063),(1576,1135026962529230864),(1580,14831591471),(1583,64877293428758),(1584,28790308878),(1587,190222692999197),(1588,8929251052458102554743),(1589,981902378725490711),(1593,76472970648196653763477643),(1594,76473487305652255388516522),(1595,9335079425928473149594),(1600,157234122432526),(1603,157236270063645),(1606,119858848399450),(1607,138554170097787),(1608,1135026965348057115),(1609,1053944579600900150),(1612,990912328638873675),(1618,981886985562972214),(1619,105565398564928),(1620,1499200),(1622,194069909692463),(1623,1135024764043100249),(1625,9335147001365977792680),(1628,5906186287),(1630,5905965078),(1634,57180510609425),(1636,1135006073419161715),(1637,963856092365529116),(1639,1396179110363324454),(1644,1288077326143430681),(1645,8781677124059963752616),(1648,11585104750433446281245),(1651,8929174493463661822102),(1655,6936818045460759527558),(1658,13651140118578511626275),(1661,1135012669683376192),(1662,999919527894007901),(1663,133605830647955),(1667,8634076146574324023435),(1669,8191345281055344517259),(1670,999917328870203415),(1671,109412288162616966606446639),(1672,125906967773336),(1675,8043429001561834479638),(1676,138548129792015),(1680,157233853964305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32441f860f1399 0x97c3e182930f42 0x1bf4416885d0ba2 0x16e401981850522) (w 0x2bf410c8737027e 0x89453e41858076 0x1bac43d80350012 0xcc14987a10192)) (q (w 0x1cdc09f80f10096 0xb4c01d8afd0432 0xec4714033830a 0xec01987c28077) (w 0xee5a388188067 0x1e1209fc25d1125 0x2d6402541859152 0x236c37540338066))) (q (q (w 0x64e0c98a328097 0x277c37582a91315 0x1efc0d48b7e8433 0x72c0c8851f03f2) (w 0x23d43b04233851e 0x29f45d480ab0582 0xa3c0e582331126 0x2c3c65342338a3e)) (q (w 0x2c1a12fc28f0a3e 0x38428f8267975a 0x97e12f81cd0322 0x97c0178bad09a9) (w 0x97e28f81911126 0xa3c12f82390169 0x2d414581a6816b 0xa3c3bf823304be)))) (q (q (q (w 0xa3c0d88b68816b 0x2d412f819102c2 0x2eea05ac28f0efe 0x147c3df89a10516) (w 0xa3c3bf80b5094e 0x135c40f839882c3 0x129c2138331108e 0x80c4638069016a)) (q (w 0x147c0c8816103f2 0x88a0b0c28f0efe 0x88e14781a78352 0x2d3c3b0802903ad) (w 0x2d428f822303f2 0x1dfc0c88161001a 0x69c0ff4029851e 0x1dfc28f81910052))) (q (q (w 0x86c6534029851e 0x2d6014828f0efe 0x1d8412280e104cd 0x6440fc8b4f02c2) (w 0xa405a82830a3e 0x32f2014c28f0efe 0x92c58d40b58832 0x1bc35b864481c3)) (q (w 0x69e182803282c3 0x75e2328467113d 0x422111c1bf06c9 0x240c11682270456) (w 0x1b642db82230c42 0x1214240806c8213 0x88e56a803280db 0x8b427989db0a75))))) (q (q (q (q (w 0xbcc147830a844f 0xa6414f808e8457 0x8e62a680328467 0x2112122c2f316f1) (w 0x97e27e84ff06b6 0xca133c82312c5 0x32a4446425184a2 0xa2665e809c850f)) (q (w 0x2a0c25c84dd0dc1 0x1b8400942918b72 0x15ec39c42a9847a 0x267415442b18e6a) (w 0x4342dc829117e6 0xa460098009047a 0xcc426981a516f9 0x267c316867b07ea))) (q (q (w 0x16d42dc83c101aa 0xf40098225047a 0x41c50c867c8553 0x134c198834f07ea) (w 0x2f3415281a50766 0xf42dc809d0556 0x248420241078826 0x8ac0838b7d0312)) (q (w 0x16d408685b90552 0x241218225047a 0x4c1488541096e 0x2411e86170826) (w 0x2411e8c130522 0x41e00982910a82 0x100426980cd0d5d 0x13741518413034a)))) (q (q (q (w 0x10343618b7d023a 0x16d42dc8291020e 0x90c01e8225047a 0x33608680130012) (w 0x1a7c0ff88231645 0x16e465e84a1013a 0x86c3fe410781aa 0x2084292411d8b72)) (q (w 0x52e07f814a8313 0x1e8a115c8b30065 0xca11ec73f12ee 0x152401942438772) (w 0xaa62a380328523 0xca159c54b0065 0x149c25342c18952 0xc062a2803285bb))) (q (q (w 0xf12126c5270499 0x155c01943058a4e 0xc4e1db80328617 0xca1b2c5270785) (w 0xef4019437f877e 0xebe2ac8032874b 0xca1d9c527115d 0x26b401943b79266)) (q (w 0xef62938a248773 0xca1dfc80b0065 0x1e2c01943c38ee2 0x7860f08032878b) (w 0xca1e3c52714c9 0xfec01943f590ee 0x73e0e7803287f7 0xca200c78f0065)))))) (q (q (q (q (q (w 0x2b64019440d934a 0x10d656b8032884f 0xca21dc52714f1 0x149c57144419552) (w 0xd661ac80328893 0x1142127c527049d 0x269c01944518a4e 0x11965c4803288a7)) (q (w 0xca23acb870065 0x2c9401944798d36 0x129e48c80328903 0xca254cad10065) (w 0x142c01944c19762 0x13ae566803289bf 0xca276cc290065 0x303401944f99346))) (q (q (w 0x13fe29386be89f7 0x339a282c52718d1 0x33fc019450b8a4e 0x14e02980328a6b) (w 0xca24dc49b0065 0x2b94019412b8256 0x14fe52380328a6f 0x22ea244c5270911)) (q (w 0x57c01945418a4e 0x151645f803282bf 0xca2a3c52718e9 0x149c4e440ef81de) (w 0x11e29380468a93 0xca01ac5270069 0x149c07944098812 0x152e451803281e7)))) (q (q (q (w 0xca172c52705c9 0x308401945438a86 0x9fe13f80328a9b 0xca0f9c1f30065) (w 0x149c09a45519966 0x4360868032826b 0xca2aac5270fb1 0x149c16442af855e)) (q (w 0x5be0b780328593 0xca1fcc3f90065 0xb4401940ed81da 0xffe1ff803285a3) (w 0xca1e7c527079d 0x99401941e783ce 0x155e498803284cb 0xca293c5271135))) (q (q (w 0x334019406d80da 0x1e944d787c08067 0xd1c58d40cd8f76 0x1a4c4e588b90682) (w 0x1e7c3d1849f0a12 0x15a43ca87570f32 0x18e42cd4341806a 0x95612a879e8ab3)) (q (w 0x20622adc39f0281 0x157e3c8855d8ad2 0x284a2b2cb1b0f3d 0x6d42a04571845a) (w 0xb4c294c5290e8a 0x266c3cf890f1442 0x1e8c24b857912ee 0x226434988dd0922))))) (q (q (q (q (w 0x118c39f849d0d2a 0x251c3cf44918826 0x104c24e869310ca 0x215414f87928b03) (w 0x1604098809d0a0a 0x2cdc3cc8047102e 0x29fc1c684910906 0x1cfc3ce841308c6)) (q (w 0xff42028aa08263 0x124628f84c30b76 0x28443ac81d50f31 0x14ac43288d70506) (w 0x85c52086930e1a 0x295423d8a4f0406 0x147c24887a305d2 0x4c439f8413152e))) (q (q (w 0xa7c07584fe8507 0x3ae17989d70986 0x13fe14f82991541 0x1e8a141c2830f26) (w 0x11c2bc8035143e 0xa0e3ce8a7f0506 0x2de22c1c99b0069 0x266c26181d5049a)) (q (w 0x168c1bd4587892e 0xcfc0c6848886f7 0x2a841bd85a90ade 0x1d6412287930b0e) (w 0x754685899b049a 0x130c04e8413092e 0x1e4a0c6c79d14fe 0x193416982f317c2)))) (q (q (q (w 0x1602179c49d0d3e 0x11ac17985af0a2a 0x4c4209818d0f32 0x1e7453f8283013a) (w 0x321c04e41318e7e 0x1e7c2948a20831b 0x6343cc84971336 0xa7c55f418d8af2)) (q (w 0x2264272818d0f26 0x1a54326882311ba 0x11ec527869f0d26 0x4c43d1857912ee) (w 0xa0c04e873f0826 0x104c4ca8be08263 0x4c43c8873f05b2 0xfac3cc418d813a))) (q (q (w 0x104c4e9873f08d6 0x4c43c8873f05b2 0x4d454b418d831a 0x242c59f42838262) (w 0xa12179c8dd1412 0xae415f82d301e2 0x1a4c2e982f30a62 0x2745e784a10d3e)) (q (w 0x104c3ce889516b2 0x125c3cf81350f22 0xb845b28a4e850b 0x1e4420982850f46) (w 0x1e7453f873f0262 0xa163cf8283084a 0x1e7c14286090f31 0xa1639f81310f22))))))) (q (q (q (q (q (q (w 0x2584386821d0b7d 0x125c1fe8bbd080a 0x146c209879d16b2 0xa340da8b948573) (w 0x1a4c2e98865057e 0x11ac299849d0d3e 0xb2207dc0fb0676 0xae407d8799092e)) (q (w 0x4d43c884130a2a 0x1cfc0c687930262 0xa14141879d14fe 0x174c296828081f7) (w 0x293c23d869f1482 0xa0c07d87a305c2 0x4d43c8873f0826 0x87c04e40fb8262))) (q (q (w 0x148a098c203041e 0x2a84098830f1216 0xd411987930986 0x1c2c40987010f22) (w 0x1a7c34986990c9a 0x3ec01e856714f6 0x1e74542413188c6 0x4c42c18816831b)) (q (w 0x104c07d803d0ace 0x3c463b8aae843f 0x1c9c5e689430366 0xd43ce8a1f031a) (w 0xf42b38817026a 0x127434f882301f6 0x1c9a0c6c1310826 0x63404e82ab17e2)))) (q (q (q (w 0x127434f8823043e 0x4c407d803d0826 0x6340238816831b 0xf42b384130262) (w 0x104c4bb413181f6 0x4c43d185790e7e 0x3ee07d803d0ace 0x2e3403d835b0b4d)) (q (w 0x1e8c5ff8487013a 0x15540238579006a 0xd92098c0fb0826 0x4ec1c380a914fe) (w 0x3ec08a879d027a 0x159c03940a9879a 0x29fa0c6c03d179a 0xbd40608139070e))) (q (q (w 0x2e3459d83cd0152 0x2a607d81150f3a 0x634054842514d9 0x45409884130f3a) (w 0x30621480a981f6 0x1c941b283870af9 0x10b42158941090a 0x45405480c1150a)) (q (w 0x2a5a054c0fb0f3a 0x10a4060c03d0ace 0x6362b383e28273 0x16bc26183910149) (w 0xbe453f84210916 0xf407d879d0367 0x2a43cc8727031a 0x5cc2e58b84843f))))) (q (q (q (q (w 0x1e8c38688df013a 0x1d620b9c2990f26 0x3c408881451a1a 0x15240b98063027a) (w 0x1a7c41180fb017e 0x29fc23686990e02 0x104c05487990f46 0x24443c940bf8f3a)) (q (w 0x11c414f8085115a 0x18c3868aa10682 0x29402f83870722 0x177423480fb017e) (w 0x1e7453f846d0d3e 0x87c3d1897d0842 0x1c9c0c6803d0826 0x27202fc0a90f32))) (q (q (w 0x25cc1ad8be10c7a 0x24342cf87930a56 0x193423482d305e2 0x11b434a88990d3e) (w 0x5ec0108488814b 0x7c419882030e1a 0x1ec62781ed0d76 0x22b45c9809d036a)) (q (w 0xe341c1838f0682 0x29fc052805f06aa 0x1a7c34986211172 0x1e8c234846d12fa) (w 0x1c9c0c6803d043e 0x1e7405487990272 0x8609880fb0826 0x309a02fc3710f3d)))) (q (q (q (w 0x199a054c29d052e 0xaca05fc50906c2 0x22e40b04111844a 0x135c2d541318ffe) (w 0x4f6160843e8273 0x9da0b9c497080d 0x13aa0c0c2790302 0x109c1118535015a)) (q (w 0x636121815e815b 0x6343d18987149d 0x2cec22d873f01e2 0x90c08684110186) (w 0x1e7405683f50826 0x250453f8536831b 0x7b63ce8243021a 0x22c0468b5d02a5))) (q (q (w 0x1a4208802508e2 0x1ffc0a281470186 0x1024209849d0d26 0xd641c4838f08ca) (w 0x3c408a8119092a 0x10d4121810d03da 0xf0c231879d015a 0x25ba012c24302be)) (q (w 0xcc41ac84650826 0x116c0c6835b0232 0x1e7405680250256 0x2772012c243021a) (w 0x1a5a046c243021a 0x1194209808d0186 0x434121845b01e2 0xee42ff823c811b)))))) (q (q (q (q (q (w 0x1d403c800507ba 0x154c1b58c931066 0xd3c20983d7065e 0x10442ab82b30662) (w 0x13ec055840d0162 0x1640468759012a 0x4ac22d835b01e2 0x4343ce87950eae)) (q (w 0x153c088408d8486 0x1941708a410576 0x295a032c7a30f22 0x100408c81651a1a) (w 0x1cfc13f80f100ca 0x43453688950f0e 0x174c23180250486 0x1e7404684a10d3e))) (q (q (w 0x1672032c4250826 0xb0401241119132 0x167413386f482bf 0x4342ab80c308c6) (w 0x29b439f82e10782 0xfd419c88950f46 0x236046879d00ca 0x1e44046854f03cd)) (q (w 0x19408685570486 0x8043bd408d82be 0x13041ad80550736 0x23416287590d3a) (w 0x94121815f0992 0x30c1fa833108ca 0x131c08680650aae 0x96012806507ea)))) (q (q (q (w 0x1e742b38a7f0079 0x8cc3c94055952e 0x1e8c5ff877b07ee 0x4d401a8579008e) (w 0x15607d841300aa 0x1c945ff832b142d 0x11c08a836b0f46 0x1e7409a80350af2)) (q (w 0x154194832301f6 0x2a5a046c0c100cb 0x3c44af40c180ca 0x57e3ce872500f6) (w 0xbfc25080570f25 0x122c1c285af05a6 0xc8c07d841302be 0x125c3d1877b00aa))) (q (q (w 0x32b42504057811a 0x104c3c880570f32 0x15cc4f540578ef6 0x1e8c07d848b00ae) (w 0x6d40d6405780aa 0x1ec269817b03e2 0x1a7c310851b0ef6 0x1542ba81d10942)) (q (w 0x128434988b90ef6 0x8c269415f8826 0x24a045c3530116 0xcc426981970046) (w 0x8e045806903ba 0x8c0a886270f25 0x1a7c19180630aea 0x672011c4130942))))) (q (q (q (q (w 0x144401f80610bb2 0x2140438397069a 0x331410886c900e2 0x1c040af80230e1a) (w 0x1a6431085dd1172 0x104c250869f0d26 0x1541bb80fb024a 0xf421480570ef6)) (q (w 0x8e060851b0ace 0xa7c56081510629 0x80c10887930e1a 0x1e7c380891300ee) (w 0x104c25080230d32 0x8e02b877b01f6 0x1e7a01fc48b01d5 0x4b402bc0f1155e))) (q (q (w 0x2d6424b879912c2 0xbc4386803f0f46 0x64c556403f82a2 0x1332030cab9155e) (w 0x1843cf82dd0392 0x29434c886b0e02 0x1e642dc897d08da 0x1e8c245849080c3)) (q (w 0x104c24b83fd00c2 0x8c032805501f6 0xfc0aa8b5900c3 0xc8c07d8413085e) (w 0xfe01180550652 0xf4031c5671031 0x194209803f0852 0x4b40528056807f)))) (q (q (q (w 0x1e641b9870d12c2 0x6cc24b80610f46 0x1e74209808d0852 0x84011806501f6) (w 0x44c3ac4021807e 0x1d41c5403f821e 0x15c2e4844e80af 0x1e6c62f80c7018a)) (q (w 0xaea02bc7950eae 0x25bc29980891216 0x219434f85d3088e 0x128434c87010d26) (w 0x140416982bc80c3 0xd843cf85150b5e 0x75c3d1806106b6 0x1e543cd846308d2))) (q (q (w 0x128434f85d30f22 0xafc0ec81c480c3 0x26c459c85330576 0x16f42e3861500c2) (w 0x1a4c06285d310ca 0x1d425086970d3e 0x4143ca875700f2 0x10a439380570a3e)) (q (w 0x7940108791011a 0x8c209805500ca 0x1e44209810512be 0xfac04640218042) (w 0x8601087990046 0x4ec13080a70499 0x72c16e40238596 0x1560d4864f1562)))))))) (q (q (q (q (q (q (q (w 0x273202bc7a90abd 0x106440c4061842e 0x2eb466d40658e4e 0x1c65e382930516) (w 0x21623f89150f89 0x21e25e84b707dd 0x12dc664847508a5 0x5d425c84bd064e)) (q (w 0x146c018408b82ee 0xc625c8175096e 0x27428d807b04bd 0x23625d84b707a2) (w 0xf4404e8c591105 0x5d458284bb096e 0x22e004808b02ee 0x5c404383d10061))) (q (q (w 0xc625d84b70116 0x2d6423188d50139 0xee401982d30826 0x12ec25c84810a8a) (w 0x5dc01a8175160a 0xc43f5857b0fe6 0x21e24383028063 0x5dc2a581b7086d)) (q (w 0x5d44658b048117 0x73a049c03102ee 0x2284181848700a2 0x12f425b81770b52) (w 0x211a028c4bb065a 0x220a052c4b9096e 0x21e0bb88a1010e 0x29e5f984291a21)))) (q (q (q (w 0x211c3ce40c184d6 0x12dc3eb80c101d7 0x35433c40c18972 0x2fcc441841308c6) (w 0x1f8402880a50f3a 0x2c6a028c0c1010e 0x5ec19881eb10b6 0x12dc3f084cf099a)) (q (w 0x5dc0ba8b050972 0x1fac043809d037e 0x12ec25b805116da 0x5d424640518f5e) (w 0x220c04e846302ee 0x3aa028c0510a3e 0x5ec57540878ad2 0x147c42384cf0f3a))) (q (q (w 0x1b6431784b9096e 0x24a052c0310f5e 0xb6c052809d041e 0x5d458280510ef2) (w 0x239a049c7af02ee 0x22c2a5822504ea 0x1de416d84b9096e 0x5dc0ba8b0500a2)) (q (w 0x8aa052c0930f5e 0x152c1128af7036a 0x12ec04980a50fd6 0x5d458280510ef2) (w 0x2db2049c7af02ee 0x29625d84b70a36 0x21e25c84b7010d 0x30604388470115))))) (q (q (q (q (w 0x24c25c84b7014a 0x12e425b80c0814b 0x2943f5848f0126 0x2c143d780510ef2) (w 0x1fca028c17702ea 0x2f8403b82d31142 0x1a7c34c864d0e02 0x1fac5f984130942)) (q (w 0x2c141078051011a 0x23604e817702ea 0x1e742b580a70fad 0x12dc046808708f2) (w 0x1fa043c051097a 0x127c4ff82150096 0x1dac25686f11032 0x5dc0ba8b050f96))) (q (q (w 0xc404388130d82 0xf443f5882d10a6 0x21c02884bb096e 0x104c40b404b8062) (w 0x1fcc4418bf308c6 0x12e04380310096 0x5dc0ba83f31609 0xc4043804b013a)) (q (w 0x22c07b88268063 0x23c3d7828f0f3a 0x1d2c169817502ee 0x12e01888a105fe) (w 0x12c3bc84690ded 0x1d92028c17702ea 0x53c0118475133e 0xa3c3ce84bd096e)))) (q (q (q (w 0xbc42258225022a 0x8e0bb81750062 0x89401187331315 0x118c23d874b0896) (w 0x18bc02887e10dee 0xc4147879d0db2 0x5dc0ba804b0ef2 0x10dc29f87ea8047)) (q (w 0x1de4664857b0a96 0x8c0bb81750096 0x104c1b089728047 0x1f845f987eb08d2) (w 0x1f5c1cf84750882 0x16d42b4856b086e 0xa3c3ce84bd096e 0x5d402587790062))) (q (q (w 0x8e011803182ee 0x5dc43480311031 0x104c01181750096 0x414342402397e6) (w 0x11fc3d2403192b2 0x1ac44f404b810a 0x1f243b387df0f56 0x1744648846908ee)) (q (w 0x277c40c83cb18a2 0x14631286f7105a 0xc63f380310f69 0x1f043d281210f89) (w 0x225c1f8406b8e86 0x30943d1407f8942 0xcba042c7990f22 0x8c44a40878046)))))) (q (q (q (q (q (w 0x23601189648117 0x3a008c0230021 0x8c005400f8046 0x23e0118a7e8017) (w 0xfea049c02306a1 0x8c53640a58046 0x3060118a84814f 0x23f2075c0230dc1)) (q (w 0x8c57f40fb8046 0x45601184de821f 0x21b2096c02309d5 0x8c5dd413b8046) (w 0x5460118504829f 0x31ca0aac0230e49 0x8c29b415f8046 0x5d601183d482e3))) (q (q (w 0x1ff20bbc0231115 0x8c48d418d8046 0x65e0118b808327 0x150a0cec0230441) (w 0x8c2a641ad8046 0x6de01185508367 0x472036c02300d9 0x8c054411d8046)) (q (w 0x8e01180ac8153 0x2b6209846304c9 0x241a0e2c2731399 0x9620e4c7c701aa) (w 0xc7418c809d037e 0x13e3d384e1009e 0x15a42b5810d0f8d 0xc742c288fa839f)))) (q (q (q (w 0x92c18f41eb8636 0xc6c18c83ac83db 0xc6418b81ec8423 0x8462c5821083db) (w 0xc6418b8859063d 0x87e10783110c92 0x88618c8317063d 0x88e3db821f0f01)) (q (w 0x1acc4a9851b0f99 0x88418e83190cd2 0x88411987d08443 0xaac5e6839a8443) (w 0x8ae3c08319062e 0x88c11582210b75 0x7b2115c26b0f02 0x8845bd83ff008e))) (q (q (w 0x73e0e785ba847b 0x88c110822b047a 0x343c3e642218f02 0x8443e480230582) (w 0xc7c33488bd0d66 0x1e9c18e8319062e 0x1e0411085b50ad2 0x162c0f6421184d6)) (q (w 0xb0401142238f92 0x1e9c3c0826b0446 0x884108804f0f9a 0x7ac2c28bb4809f) (w 0x8843d38211009e 0x15ac0f68780809f 0x884004804f0f8e 0xc5c44781c8809f))))) (q (q (q (q (w 0xcac4cd41c98632 0x4f20e4c0350392 0x13c135800904a2 0x4f401985ba827b) (w 0x20b4027851f0392 0xc6418b8394827b 0x73a09ec13d0cde 0x13e027813d0a3e)) (q (w 0x116a09ec2d919c1 0x19c2046c36b011a 0x87c3db41c98c4e 0x73e0278795051e) (w 0x208c18881330291 0x1a446841338c9a 0x19c41ca41eb8406 0xc420f6c319062e))) (q (q (w 0x1edc03481ff0406 0x64428f81ed0c9a 0x1e5414781cf0f02 0xa4c0754211809e) (w 0x524061889304ba 0x1e0402787950422 0x13e0f68823039e 0x73e2b4810d050d)) (q (w 0x73e0e78ca90f25 0x40e03a8103028d 0x7b602780c51715 0x5142fb80ff144d) (w 0x1cac227810303da 0x1b64411875f0f7a 0x2a7c08e4211809e 0x304210fc0690386)))) (q (q (q (w 0x26400f83470092 0x32e465e81dd12be 0x1262110c04f00f6 0x80c4f64223821a) (w 0x72c35e81f900d2 0x14740c881e50052 0x8f61d880868457 0x632033c15300cd)) (q (w 0x14740e581a3153e 0x206420b805082a7 0x6363178bdc80a3 0x26720d1c5b9164d) (w 0x3ec64742598582 0xcfc0b1811900b2 0x4b449d84110162 0x43401b80130486))) (q (q (w 0xefc2b7844080b3 0xb040868a51067e 0x4b6086899a81f7 0x68c0e58b7d0a31) (w 0x12820b1c1b30b72 0x6ce33886d907ca 0x8fc0148101002d 0x1cec39f80cb0d2e)) (q (w 0x125c2f687490e82 0x1a7c2f488230c9a 0x32a2014c04f0942 0x3d400b425d8dc6) (w 0x2f4c3c886971952 0xa466c87ad0eb6 0x17b42b585e90c9a 0x128434f8823092e))))))) (q (q (q (q (q (q (w 0x9743934029809e 0x15ac01487290e3e 0x128434f864d1032 0xa600484970bda) (w 0x38207ac56b1031 0x97602781d7068a 0x270a12fcc611059 0x3c40a94261809e)) (q (w 0x1df44cc815380d2 0xb419f81a684cf 0x6742a0402d81f6 0x3ee178828f021a) (w 0x5c20cec24b189d 0x3545f241a7884a 0x182a125c82d0ba2 0x277c2fb810100f2))) (q (q (w 0x2e9213fc04f0a06 0x215c54a428181aa 0x6e2142c4690507 0x13c00241b9809e) (w 0xa1e02785c6800b 0x1952146c04f0b91 0x13c32b4297809e 0xace027889e853b)) (q (w 0xc8215cc04f0cb1 0x13c2de42bd809e 0xb2602785c0858b 0x2a6a16cc04f146d) (w 0x13c54742e1809e 0xbce0278bfc85e3 0x6f217ac04f1801 0x13c30d41bd809e)))) (q (q (q (w 0xbfe027851285f3 0x2852085c04f0215 0x13c3c24303809e 0x76027801c861f) (w 0x5a18ac04f0f05 0x13c3114017809e 0xc6602785fc862f 0xada18dc04f089d)) (q (w 0x13c08442b7809e 0x75e02781d68213 0x30c2027c04f0309 0xa3c56041858b16) (w 0x2be09280ae863b 0x1122092c4970aad 0x15a42b84321851e 0xca6086849a864f))) (q (q (w 0x128424f8467061d 0x1cfc09087a2865b 0xa5a197c79f0f22 0x128451a8417082a) (w 0x1a4c2db88590dee 0x8643e2433b9026 0x1e8c06a87b50542 0xd3644880090fba)) (q (w 0x96c24e806303e9 0x19d41a68739195e 0x19ec42980fd05e2 0x17dc41689df00f2) (w 0x1e8c06a88910eee 0x10c400487b50fba 0x32bc65e4063892e 0x1e8c06a809d0556))))) (q (q (q (q (w 0x63434f41f58fba 0x1e24292418d8942 0x282c10187010662 0x16e425081070d32) (w 0x1ce4657818d02f6 0xd401941078fba 0x87e0bb821e831b 0x277c2fb80f11a32)) (q (w 0xa8449787c484b7 0x41c13387ff0c86 0x22443ee87a303ea 0x1f7406a825b031a) (w 0x1e8c44881f5020e 0x1282031c49700c6 0x1f140c881330d3e 0x1f7406585b9051e))) (q (q (w 0x1ce465780cb0512 0x125c3ee8063052a 0x41e121845a80c7 0x1ce41cf80c90061) (w 0x294419f84290822 0xc0451d41f58f46 0x96e58f8ae9021a 0x1044121808103e9)) (q (w 0x434647825b067e 0x90c040803083eb 0xdd4648425b873e 0x101c209869701e2) (w 0x7d4061802f04b6 0xb408685b5000e 0xb616084a8800f 0xc6a017c4690dfd)))) (q (q (q (w 0x1d5c3cd810d851a 0x140c06e80c7018a 0x7d641685d10206 0x277c03c80ff0519) (w 0x1e6c18d81ed0bee 0x20b42e881030eae 0x1c5c384810c84b7 0x43410e8210821b)) (q (w 0x5ec11781ff0266 0x9ec4c5806900f2 0x2740648d21107e 0x39c08181f504b6) (w 0x1b64317882d0ba2 0x4cc10e87ba821b 0x1a438a817b03fe 0x17dc322827b013a))) (q (q (w 0x43415a87990a06 0x20b42e880e70b72 0x3a2086c6d90c5e 0xadc2f0819f0176) (w 0x2bc54e80fd05f2 0x77c0c78a450f56 0xc34099841b05a6 0x1d9c3ef80170622)) (q (w 0x1e4078828f0f76 0x17dc4ef809d00ea 0x190c36c85b90a06 0x20b42e888130bca) (w 0x125c111832b021a 0xe5c1bc86f6802f 0xe5a05dc82d0cde 0x1f7c02780e98092)))))) (q (q (q (q (q (w 0x12840a180c70ece 0x204c34981430176 0x125c195882d0cde 0xa2c094418f802e) (w 0x118c23b81c30fce 0xc3437b820305a6 0x3024250804f0622 0x108c0348075013a)) (q (w 0x5c063818f028e 0x190c3ef87670f76 0x20b42e888130d26 0x88c195810d051e) (w 0x3fc1624017892e 0x7b42fb89df00f2 0x43641685d10206 0x5740b4846f0611))) (q (q (w 0xacc369810d02b6 0x1bf4367831b053a 0x106c4098693104a 0x12cc290410d883a) (w 0x1b0408681298962 0x1a4c00b84a11026 0xcac24b82231026 0x4fc08e81fe802f)) (q (w 0x1ec061809d0322 0x16e44af814500d2 0x436250869f1046 0x274115813d09ed) (w 0x1ec38c85330726 0x319c0868443088a 0x208c23580f9158a 0x1a4c432869f0ba6)))) (q (q (q (w 0xa4c0a740f98942 0xb2c1668237027b 0x43416980f101b6 0x1a7c3268707061a) (w 0xb4c67740db8942 0xc344fc800f032a 0xb743d8829309aa 0x6c4244418f8b72)) (q (w 0x4ee4fc813b0316 0x2242838bad09f9 0x1d6c0f6865f066e 0xd6c198818f0276) (w 0xe6458e80c3018e 0x16e41ee81490b4e 0xa3c0e784970446 0x1a4c45c864d002e))) (q (q (w 0x208c08186990e02 0x41407884a10d3e 0x2740c881328113 0x434044807b0286) (w 0x5c14781cf0b72 0xb32044c4a10d3e 0x41438789f9027a 0x22418682d301e2)) (q (w 0x88c19580f901b6 0x5c14781cf092e 0x226250869f0c9a 0x4fc604814f118d) (w 0x1a403d80c3013a 0x208c044895f028a 0x73c43084a10d3e 0xbaa044c017051e))))) (q (q (q (q (w 0xc3c027863f02d2 0x36e063846908ce 0xcdc1ae865b0565 0x1a4c45c8399072e) (w 0xc3410980db093e 0x20dc0a480c70622 0x106c32688230206 0x148206dc85f083a)) (q (w 0x85410984d905fe 0x1aac0a387ff176e 0x127c15e84690872 0x1b2c1cb8b1d104a) (w 0x106c06d86710d3e 0xbfc29140db883a 0x201c33886cb1636 0x14942f7814481f3))) (q (q (w 0x7b414684d901fe 0xcdc07c816702d6 0xc3c15e865b0d56 0x106c234846703ae) (w 0x36c03c8075083a 0x1a32048c09101f3 0x17ca086c49f10ce 0x22da051c0b90146)) (q (w 0x1ec04e80910406 0x2462dc80db00d2 0x2e608181ed0289 0xa3c0e780910111) (w 0x1e42044c01707ba 0x163c54a83411706 0xb4c18882030ad2 0x1c4c0a84091861a)))) (q (q (q (w 0xa1a02acb8300aa 0x25640b68079018a 0x1543c88a9d106e 0x84c16980910f46) (w 0xc3404e8203042a 0x15a43ab882b0622 0x1a7c32688230206 0x2e41964055893e)) (q (w 0x192c08287ff10a6 0x28f418687910c86 0x21c28a85af05a6 0xb742b084d30672) (w 0x13744ce8939034a 0x1d5c23186cd054a 0x15a40448021060e 0x39c24b8223002e))) (q (q (w 0x15423487a30b72 0x88c00b85690112 0x13fc0e74055892e 0x5c2b4808900aa) (w 0x323202ac4970446 0x1e6424b828b0526 0x88c00b856900aa 0x2c3204055892e)) (q (w 0x3e1498011001e 0x15a402a828b0f35 0x4624b8223002e 0x3a044c203141d) (w 0x5c2b4879b0022 0x3e24b822300aa 0x4614582930e45 0x1e9200bc00f052a))))))))) (q (q (q (q (q (q (q (q (w 0x30fa02ac7bb020a 0x1c143668723023a 0x51c4df809d00d2 0x20b42e885b90846) (w 0xb140eb409188c6 0xe541cb801b068a 0x24400dc0ff0872 0x1be437b88190e72)) (q (w 0x20b42e8866f0206 0x1cbc39887210ad2 0x40c00d40918e4e 0xf2c33f841e8037) (w 0xb141178278818b 0x1d403c8143018a 0x18bc1ee8223001e 0x31624b832b0db2))) (q (q (w 0x33c15c80490519 0x17dc05d839701a6 0x20b433783cb018a 0x12619586f71032) (w 0x8b44e681e904f9 0x1eaa062c6d90c5e 0xa843dd80c5043e 0xe6403781430e2a)) (q (w 0x3c400d8049068a 0x5c04882ab0b72 0x1bdc24b8223001e 0x20b433785d11032) (w 0x5dc02e40498656 0x5c04885b90556 0x204c3218223001e 0x2a202ec4970656)))) (q (q (q (w 0x24402e87bb01f6 0x88c195800f002e 0x16b43f3405d892e 0x14ec16985950a9e) (w 0x1743d5822d008a 0x125c11183dd0756 0xf2c23186d90ba6 0x277c06788190dee)) (q (w 0x95a022c6750656 0xd141ca8433094a 0x11437c81d704ba 0xa3416286a70daa) (w 0x51c06980cf00ea 0x125c111804913be 0x1b3c416866f0ba2 0x206437b83cb0dfa))) (q (q (w 0x141c12a40458656 0x151c2d781b50396 0x35a024c463147a 0x1b1429d405d8592) (w 0x17404d83a91306 0x51c03c80490f22 0x40c00d87a313be 0xaac02287990df2)) (q (w 0x88c00780170122 0x174440c83dd092e 0x1bdc231882d0cde 0x9dc3ab40458656) (w 0x112024c15b02ae 0x1b0431780490252 0xcac00b88130db2 0xa8c14d8aa0808b))))) (q (q (q (q (w 0x24402285690093 0x125c111832b001e 0xa6c0a8400f802e 0x11619c8086802f) (w 0x162048c36d02a9 0x6a40a74059825a 0x313a04dc1ff0402 0x22f40a040a99182)) (q (w 0x992062cb1b0cd2 0x2cc52c40d78852 0x2f41da840b010e 0x252205ec00f01b2) (w 0x3ee00789df14ce 0x27208ec28d0631 0x1e4178413397ca 0x4f62318d068277))) (q (q (w 0xb6207fc0ff13bd 0x12620b3c0d107ce 0x8944a74169801e 0x194c3d48c4502ea) (w 0x121c5e68ccb034a 0x158c2d0824f02d2 0x1c9c396830b0ace 0x9f20b5c00f0526)) (q (w 0x14ec31783a704fe 0x6642b387210db2 0x5de394822d0012 0x27403481a50135) (w 0x62e2dc85030bee 0x149c12680b11931 0x27403d833501c6 0x1cac0c5818d0346)))) (q (q (q (w 0x5a45e681770466 0x1c8c149872702d6 0x153c18585630ace 0x2c60078caf0e5a) (w 0x5ae49c86cd0e45 0x5a40bbc4db0115 0x32bc058816b0aee 0x1caa058c413001e)) (q (w 0x204c321828f152a 0x1cb42b3858f01e6 0x2f345d2416b801e 0x1b64317816b0e4e) (w 0x1cb42b3858f01e6 0x62c391416b801e 0x2f344cc80f111ca 0x5ac3d480110e4e))) (q (q (w 0x1cb42b3882d0ba2 0x2c42c780f3001e 0x52409d814481e7 0xbd418686430ffe) (w 0x1c8439883e90506 0xb6c007872d082e 0x1bac058828f0e56 0x2c4147872b05b6)) (q (w 0x1bda0b5c7290012 0x17dc03c82f105ea 0x1c9c5e6856b13be 0x1cc4004872902d6) (w 0x2c439684170e42 0x115447240b1801e 0x2c4391816b894e 0x7ca0c7c16901e6)))))) (q (q (q (q (q (w 0x17d442c839706b6 0x58c04e8be500f6 0x5ac0c7818b0066 0x443938bcd0ad6) (w 0x1cb420985b90162 0x46079800f02d2 0x2c6007828b0079 0x16ca079c11902bd)) (q (w 0x4420c803d0162 0x11344724011801e 0x173c01e40b18d9a 0x9940bb85448233) (w 0x5de2dc825882c7 0xb6c375418b8066 0x6661018b32831f 0x462099c2670265))) (q (q (w 0x4620cfc00f0ace 0x2440c4119801e 0x6a6008819f0347 0x1c600785b900e1) (w 0x5245f881530139 0x12820a9c0cb1286 0x54c3ff86930022 0x4640d48819031a)) (q (w 0xc0a0a9c011033e 0x2a540a480970eb6 0x1a7c32688230bd2 0x262406588d30d2e) (w 0x121c50140978022 0x94418580110052 0xd5c28b81148053 0xa40588aa1034a)))) (q (q (q (w 0x58c5af82510b72 0x15ac038800f0446 0x2232014c1530232 0xa40318431012e) (w 0x3c0a981190446 0x54c111816b00e2 0x134c19881dc8053 0x16e426e81a502ea)) (q (w 0x1c401482a50022 0x18e0a982228053 0x53c0198457023d 0x16e440c8b7d01d6) (w 0x206204bc16b0022 0x54c04b818b0022 0x4401480630346 0x18e14f8aa08053))) (q (q (w 0x3c01e856b09fd 0x4440c8029051e 0x240bb80968053 0x54c01485b50066) (w 0x2f34099402982d2 0x1a7c03888230e4e 0x2064250818d0012 0x3c39685670022)) (q (w 0x25f439c40978052 0x32e04b82228163 0x4403880f50e4d 0xa4008c00f0e5a) (w 0x1c8a038c16b0012 0x44014803302ee 0x25c065802900e2 0x1e7c19987988023))))) (q (q (q (q (w 0x5640ab81f08053 0x2c0cb8b068067 0x42005c00f0b72 0x2df4005400f8536) (w 0x1cfc090879e8017 0x3c00540718f22 0x6ca005c0110546 0x3e3ff88230d26)) (q (w 0x602008c64500de 0x44386409797be 0xfa41f681dc8023 0x3ae0b383188197) (w 0x2ec40c80f58cde 0x1e6c23880cb105a 0x26a08ac0d50eae 0x1e6208cc191027e))) (q (q (w 0x47e3c8873f030a 0x51c06180690231 0x48641685d113be 0x843cf855b0815) (w 0x259c3d841338016 0x54e06181a0827f 0xf62006c00d0875 0x54e08282db02a6)) (q (w 0x5a606a812d0bd9 0x231a090c51f0241 0x2720b5c119048e 0x132090c4230242) (w 0xf1c05e830507a6 0x136005814d0816 0x2edc3aa83190c05 0x119c321830d05aa)))) (q (q (q (w 0x256452b86970ffe 0x46205ec10504d6 0x27403481198a3e 0x9ac1b08001102a) (w 0x30c08c414d820a 0x3408c417580d2 0x11dc24f400d8322 0x5de18784a08233)) (q (w 0x208c337841302c1 0x2c36c882d1032 0x2cc404681548303 0xd6c134408d8016) (w 0x1ec1078349100e 0xbc408c831882ab 0x204c4ef80790d26 0x6162bf85f71032))) (q (q (w 0x85403a80790629 0x62e4e685f70426 0xedc18982d10059 0x8f2016c00b0582) (w 0x2c089845b0122 0x44e201850a8123 0x636463805b1569 0x67e1be8a5f1469)) (q (w 0x56e0ad8af70eed 0x68e40986430dc5 0x2720d2c5d70289 0x2c5ac41a98c4e) (w 0x70e06981488363 0x153c27784a30521 0x16240dd802b0a1a 0x277c07880728057))))))) (q (q (q (q (q (q (w 0x4ec4ef40738016 0x33c146413b8bee 0x2b2a09dc13b01a6 0x19bc387806f168e) (w 0x1f7c2e241bb905a 0x127a0e5c10505f2 0x85c50741cf8036 0x854109831483bf)) (q (w 0x1e7a0f4c9cd00ea 0x8ea0f9c79916de 0x104c07d41f58016 0xc0a07dc46912fa) (w 0x27e4c585f7013e 0x1a4c2218a0d08d9 0x11a42f887ff117a 0x2c4cd41ff8016))) (q (q (w 0x1a6438081388403 0x84637b849f0ad2 0x1c3410ec1310d81 0x1c5209cc00b0272) (w 0x149410b820701c2 0x345a10fc8130d82 0x206410f81bb07ce 0x26a10fc0090ace)) (q (w 0x88e28f828b0322 0x88c09c85690629 0x2054034807500f2 0x1c5c3848361020a) (w 0x84c103870f0e2a 0x283c0ef8911042a 0x2426b821f0bda 0x30c089840a83bf)))) (q (q (q (w 0x1ec43c88d102f6 0x2c423809d1222 0x1c3411a88c28427 0x81c58d87148447) (w 0x20b44e680610cde 0xcc410982230ad2 0x2c16e8009077a 0x25640b382b8840f)) (q (w 0x6ec38a8709104a 0x17443378415082e 0x206403084b10d26 0x159c10f8813105a) (w 0x15dc2b082070bda 0x186004820103be 0x2d640ddc91113b1 0x2c030841309ae))) (q (q (w 0x81e488883a83bf 0x81a109c55d0041 0x2c030841316a2 0xb744238206843f) (w 0x20642b48021043e 0x24030841303be 0x340448b7280c3 0x87429240898322)) (q (w 0x48e00589110246 0x8442b4818118a1 0x2409180890272 0xdba09cc4d700c2) (w 0x1443378c5107ce 0x159c41688190dee 0x4e428f812280a3 0x18402885ed09ae))))) (q (q (q (q (w 0x7ac0b541398012 0x3442380c316e6 0x1e42006c51b0322 0x1e8c2388799005e) (w 0x19bc0b08c5083bf 0x2c41686f70ba2 0xf2c00188e082c3 0x128424f837d0696)) (q (w 0x201c34f86cb1892 0x274488812300f6 0xb7442341238bda 0x77c091800d801a) (w 0x17b409c81610ad2 0x48e004806100a2 0x840dd851f0111 0x2420988190ad2))) (q (q (w 0x244440340898246 0x8404484d7001a 0x206425085690d3e 0x1442f681230826) (w 0x7a2006c00900c2 0x26a00cc38b0032 0x2d440c882dd0b4a 0x146145800b0a3e)) (q (w 0x102c061819911a1 0x26c26a811300d2 0x147c5a8819105ba 0x72462740618016) (w 0x15dc2b083bd0662 0x274005896b09ae 0xfda030c28b00c2 0x6c404e80898826)))) (q (q (q (w 0x313a030c0610137 0x2f94337881907ce 0x17b42b3882d0ba2 0x2c004806110de) (w 0x324026872880c3 0x6c0a28aef0186 0x17443378463162e 0x157c2b4882d0dee)) (q (w 0x1eb43ad87ab0f22 0x1a3c05d847c8247 0x4ec1e581430273 0x1f7c40c86f70316) (w 0x40408285690ece 0x28a057c0af046a 0x2e43aa83a90462 0x75c15c804f058a))) (q (q (w 0x1e408680f908ce 0x107406d841b00ea 0x28c00b87268147 0x13741ee85690eae) (w 0x7ec482814e802f 0x14842078507098a 0x118c03480c30406 0xe2c62f81890d82)) (q (w 0x147c00b88130dee 0x5e00584dd09ae 0x1e6c36085690e15 0x26ec22340db8252) (w 0x103c099839f097e 0x30c28388650816 0x1a5c34185690d26 0x147c00b88190942)))))) (q (q (q (q (q (w 0x5e00580db09ae 0x118c061804d0569 0x1bdc0c5874705a6 0x1e642b481a3104e) (w 0x2bc06d80170ece 0x163c00484dd0246 0xb4c59e401780c2 0x1bdc37582dd08c6)) (q (w 0x1e4409185691682 0xb92026c0610012 0x30c02e840b012a 0x54202ec00b07ba) (w 0x24a204ac5770ac6 0x1a7c034864d127a 0x28c28a84a112be 0x86c0d7872705ba))) (q (q (w 0x1d5c04a82a31682 0x21c1ee85690f32 0x36c1e385770ac2 0x13c02e40958016) (w 0x1e41cf8cf503d2 0x30c0a3840b00ea 0x20644ef85d10d9e 0x36c04a882d0dfa)) (q (w 0x21c1bb804d015e 0x2400b85770ac2 0x3403083c70b1e 0x17c3c8400d8016) (w 0x1ec4e685690f32 0x3404e820f1336 0x3600580610012 0x2400684130425)))) (q (q (q (w 0x73c4cc400d80c2 0x5e3ad87ab0f22 0x52c1d183630715 0x19ec2e887990eae) (w 0x1362b3882d0d12 0x5c02680af1331 0x19bc2e888130d26 0x206420b8415105a)) (q (w 0x1bf436783cf0ace 0x18400685ed0ace 0x1ca2006c0090b1e 0x298c3aa8295061e) (w 0x5e3ad87ad0a4a 0x28fc026c2150621 0xb9c3ad80170696 0xa2c0a74017861a))) (q (q (w 0x1374292820303f2 0x13e0c8851f09ae 0xcc40b5806903b9 0x13c42388c505ba) (w 0x2a4c0d4851f002e 0x1a7c34c864d0e02 0x1eac3da8469093e 0xbc0a989d0802f)) (q (w 0x1a5c0ba895e805f 0x28c14a8738809f 0x54c3f88777009e 0x17608283dd0012) (w 0x27410788090d01 0x7b41d0405d80ba 0x68202fc10105e2 0x1cbc187805f13c2))))) (q (q (q (q (w 0x1f7c3b38009052a 0x27141a382f480bf 0x274107801d189e 0x128424f811900be) (w 0x192c3ff88b910a6 0x1f9c16d830d0c86 0x5c02e87670fbe 0x1be416d87aa802f)) (q (w 0x4843218c91061a 0x5c2f685671026 0x15a437c40178012 0x763d587b50f22) (w 0x32442b4801913bd 0x663f387770f46 0x1a4c20588651451 0x17b424f80c30042))) (q (q (w 0xf842348c25104e 0x1baa02ec00b020a 0xb6c02e87990ad2 0x5c00e80db0032) (w 0x992006c009001a 0x2f9200bc0530112 0x1ec3ff88130196 0x83c00b85ed176e)) (q (w 0x5e00481b1013a 0x62a00cc05301ad 0x211a00ecaf318d6 0xb04249809d09ae) (w 0x71c3d88755041a 0x40c52e8a9305ce 0x188441188dd061a 0x1a7c34981790c9a)))) (q (q (q (w 0x180c24f86a10c22 0x1be423480430c02 0x9ac3d6875b0f6a 0x1fc420e81d680bb) (w 0x309434b8a570e72 0x17e08280c301be 0x4b40a6802f0fed 0x9ac090856d00be)) (q (w 0x274202fc3dd020a 0x17b41f480cb009e 0x1ddc090805f017a 0x174082802f0fe2) (w 0x27fc51c402f8012 0x198c15e83450696 0xacc17c8144809f 0x6cc20b83e900f2))) (q (q (w 0x464239804f0c02 0x1c0442984a1093e 0x19343ff88b91026 0xc3432186490c96) (w 0x1d9c3ef87e705b6 0x24135802f0f56 0xc32017c00d002e 0x2a4c170816d03c6)) (q (w 0x17e03c81c280bb 0x17409f816914ad 0x2194380804d00be 0x1a4c34c864d1046) (w 0x1e44234849f0d3e 0x1763d6875b0f6a 0x18c42f6812d0f3d 0x1e8c16d83e108d2)))))))) (q (q (q (q (q (q (w 0x7344394061820a 0xca404383a509ea 0x147c16081e1078a 0xc451183948113) (w 0x27400380890102 0x17d4209890910b2 0x244ac869718be 0xc60058285020a)) (q (w 0x103c1cf83310189 0x1fdc39c84290816 0xc406181690192 0xc600582850012) (w 0x17b444880d50315 0x1ddc3f880090062 0x5c02e8061050a 0x301c17882b88063))) (q (q (w 0x19243ff870100be 0x1a7a02eca950c86 0x11cc0d2805d087a 0x1f8c284845f08ee) (w 0x1eac3ef8767025a 0x7dc262857680bb 0x1da42a781b500fa 0xe9410188050956)) (q (w 0x1c0c04e871504e2 0x63c528840b081e 0x10a428481db15ba 0x30c0b482b50fc6) (w 0xb6c3cc800900ba 0x1e6400e800b0f56 0x1eac3b387df0fce 0x3400b80090062)))) (q (q (q (w 0x2c5a8400d805e 0x1a7c41186b0802f 0x7600586931172 0x5c04e8bad02a9) (w 0x135c546402f8a36 0x128429283310826 0x19c434f86cb189e 0x2d6404e820f100e)) (q (w 0x6ac03b40318016 0xb74018405d841e 0xa543d4402f805e 0xbc2f685671032) (w 0x13e43ae402f8012 0x58a018c2c10526 0x17404e40618136 0x1ec403087b50362))) (q (q (w 0xbe006802f0062 0x2c5ac896b0139 0x2c2dd403189ae 0x2c21288ce80bb) (w 0x1f6265811280c3 0x17403e819709a1 0xa4c018828b0476 0x27403d820105ba)) (q (w 0xc6005800d16b2 0x29c24f804b0b31 0x6c404e404b88c6 0x19c42fc840a80bb) (w 0x2c0ee83990826 0x1ec01d850280fb 0x20b43378017013a 0xc400485ed0ace))))) (q (q (q (q (w 0xf9c0288af4802f 0x163c40c81290676 0x159c40986c10862 0x13c201dc0090bda) (w 0xa5c3fb835f06fa 0x105420b82db055a 0x2064186849f0252 0x1a4c32184310076)) (q (w 0x48407b88130d82 0x5c00485ed0ace 0x17b42b389750d66 0xbc00680090062) (w 0xbe0528162802f 0xc940d340318096 0x6440c6403b8646 0x1a403d809d0a3e))) (q (q (w 0x90c018812b03ea 0x6ca018c03b025a 0x1ec10788070d3e 0x17b400481b1013a) (w 0x5e00680170062 0x3e065800f0291 0x153c07885590575 0x8e4154845b044a)) (q (w 0xc6403f40318016 0x3f40a182f104c2 0x21ba01dc07500f2 0x27c4ef404b87e6) (w 0x1bf442e828080a3 0x5ec1cf862880ff 0x17ec24481730186 0x20600584db0672)))) (q (q (q (w 0x1e442b483f300b9 0x2eda044c0170012 0x25600582170262 0xec41ed812f1871) (w 0x21c2b0824105c6 0x266c16e409b8116 0x164c04d409f8016 0x54204dc51b07be)) (q (w 0x2d042c9808b0d9a 0x2eda051c09f0a3e 0x274107807b05de 0x27c04d879f0146) (w 0x2402585690042 0xbc40a3404b8016 0x20b42e8805f03d2 0x5c02580888137))) (q (q (w 0x124032404b801a 0x12600485ed0ace 0x15c151829b0eb9 0x159c024807f0012) (w 0x5c004804b0bda 0x26c1e581388093 0x36c40c849f03d2 0x17c0d188130d26)) (q (w 0xa025c82d0ba2 0x143c24f834b08e6 0x310c00e8221116a 0xf7403d896b041e) (w 0xe74033400385b6 0x116c4a08039014e 0x102c03480ab01b2 0x49c5e083bb03ea)))))) (q (q (q (w 0xeec3ac40398016 0x29c01f809108b6 0x2d045748039065e 0x27428f809f0b26) (w 0x1e8c04a870d0006 0x343c887570042 0xe00580170092 0x218c4ef80c314a1)) (q (w 0x118c040808d01e2 0x308c209849f0e82 0x1a4c21887b50abe 0x2416e84a31026) (w 0x86202bc00b0ad2 0x196005840b0186 0x23c24e836b19f9 0x14f41cf80650826))) (q (q (w 0x1b3c4098693045a 0xb7425185690dfa 0x15e00480570016 0x1ec444e834b09b1) (w 0x13c2c986ab0072 0x11cc28f8b4115d2 0x104c026849f013a 0x157c1f9870f0232)) (q (w 0x190c21887ad0f6a 0x19bc40986c10d26 0x5c0248057105a 0x15a40048181001a) (w 0x398006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4206339583997645340719),(1,7932964745085861765174),(2,1805962143481282566),(3,623986766425612944447399452786),(4,1523835),(5,223),(6,119859653853249),(7,67078195961870),(8,6715263428252666347542),(9,15704932475),(11,105565600014401),(12,1139530566921822322),(13,827030388128504169159614283803),(14,194078299578382),(16,119309226369078),(17,8338914727845095194738),(18,986406528108871734),(19,534852967607865303783185719431),(20,70730204047595803461214262),(21,940943844211168035737010921517),(22,8670956120072355496050),(23,139102919516274),(24,37555153553317887201787666547029278779),(25,166029410197518),(26,15704481907),(27,128657491943547),(28,7932964745085861765178),(29,2028456387322470518803868166610959),(30,14362787926),(31,8080493645739030790198),(33,7084112739684938604602),(34,118211728736455),(35,14630740083),(36,1139516271324192833),(37,30242452224990726056162095374325440546),(40,302093036217986590920998617110),(41,121510666362994),(42,981890284365807643),(44,118207567323250),(46,46),(47,19193585671),(48,1044959372793946286),(49,106115087368246),(53,9298212961028018503744),(54,995415928601813106),(56,8633913996092789202998),(57,8080223408316415139862),(59,1657393389530259503),(62,118211593420814),(63,4501537041968917864503),(66,9298140900135176421398),(67,14228750536),(69,139103053766856),(71,14564384972),(73,1139539363350806728),(75,51509978408603353477914894431374606370),(78,1425454),(80,128654806835287),(84,19260817455),(86,139095872086105),(88,9297843625170267996184),(90,47831910129686),(91,106115354804248),(92,15090724731817902161945),(93,67078128771086),(95,563008783400697870),(96,14564294809),(102,777497074875311477968066723887),(109,100063276474427),(110,157233854144537),(112,549504032906633286),(113,4966236174),(116,183620253892619),(117,100948995687504478690623511),(118,66499000721085074328666226),(119,842273745968218226),(121,9335038892432046751883),(122,129660983903351921589895191),(125,7932662968726657392666),(127,549504031832326163),(129,19193880587),(131,8191345281056015335538),(132,2535603293493304168036218316382242),(133,222846737750257574251306500102),(135,8781519472781755277454),(136,15385147574505182036028),(138,819734305206624279),(139,9335151504415446753448),(140,23623344205),(141,35738154647574),(142,247614909666638241569009909766),(143,8043618185734083493942),(146,986407080079573106),(147,1058470171944280203),(148,3014757),(150,15772344434),(154,837769594504372278),(155,563008783467946031),(157,123617166592607013558304778),(158,8634076146023963648093),(160,12765696396991528583227),(167,12080996520),(173,9297690473643731402787),(175,9334894775043940892811),(177,139102919524466),(178,124804368777350),(179,15090940903504061153303),(180,1058448174664310807),(183,8781708649256549941362),(184,8080646800016024371314),(185,986407080080064710),(187,1837662168725159961),(193,1324087979945549830),(194,37783285744966352616308758),(195,8634062617631083839635),(199,563017031549984827),(201,8080516178031825715357),(206,67078128713775),(207,13578307971382822805581),(214,139100301885554),(216,175),(219,1139534962619646066),(220,264949393471234821048244518918),(222,1751930493898776586),(226,4501298318200700985367),(229,539759690702924679678257225734),(231,871610743514833555223424024603),(232,22415990831),(233,1957934),(234,990912328974688403),(243,1098993770282803314),(244,2474746155720318974304369326022662),(246,1841990940970115082),(249,856725237389530744382172872730),(250,14698561550),(255,86748360332910010162700314),(256,235),(258,117269494144196338226946082),(272,472926345157271586),(275,36890539555398832639022803091815063594),(281,16980123835),(282,981886985562406939),(287,5838856217),(289,120410953375858),(290,9335106449725260710062),(292,837769598330101906),(293,549504031564161071),(296,139103992987762),(301,6715164346862109376537),(303,67078128746510),(306,139102986633330),(314,4353913519544891490351),(326,1841990940500246534),(343,623995533056536800186641113202),(344,1135035759159369752),(346,981884784526180375),(348,1837523629186318408),(350,1769969634775760968),(352,15772442738),(353,199027308847139),(355,8633918500243380584595),(359,4612167954169413992495),(360,129203019341938),(366,15705333875),(376,1842004685469474822),(377,1824026575273435208),(378,1837537374155546696),(381,8043649714780571410522),(382,1139544861848379573),(389,16980549746),(395,30226429398166602210934808),(397,15053092668179430989849),(398,869298643206905910),(399,183623408468015),(400,7121285479051029528691),(403,36876480731300742438445082),(411,1468220762355195910),(414,124258304254087),(435,12323560077001569042446),(436,12175328519691929477130),(447,120410684416114),(453,64877293428750),(466,118211661160562),(469,12470404365078758055954),(471,16443416690),(473,963875881360449600),(476,139104060407922),(480,1135035761172635702),(505,67078128672815),(506,986407080079966322),(508,76472897009856740022730866),(529,67078128525338),(552,121510196109427),(562,986407080079450226),(566,193522435842136),(567,23623344219),(568,100065222246415),(576,139104060145778),(580,127556637737075),(596,8338874179505261527154),(620,197919140020264),(630,139102986403954),(633,4501523500381562552346),(641,67078128525334),(659,950359589014364275),(663,3022936),(690,12323478983612450783286),(731,28455157878),(737,211692274780913678),(744,3514655),(745,3547451),(746,1288149352678916118),(751,58830046847002),(753,98412129607727),(758,14362820694),(763,67078128320526),(769,1837534076560130102),(771,3186983),(774,3350823),(777,2883805),(780,535964093476372527),(782,3481903),(784,3547439),(789,999917878961954951),(791,3547447),(793,3416379),(794,11585037196439035723823),(806,3547457),(808,1053959972763656298),(823,3514703),(832,157236270161967),(833,7248609368),(836,3514715),(843,5905793046),(857,3416427),(865,138554170359931),(871,3449203),(872,68725382848571),(876,28992028790),(877,2842959),(881,175926223003677),(885,67078128672828),(889,50581226250265),(891,8188248156),(892,8389574747),(894,28186722422),(896,3481969),(897,59377990467632),(905,139103925928117),(940,819735405792378934),(944,864771402066083904),(958,157236001693710),(1001,8634076146022420430995),(1021,139102986346653),(1023,3383583),(1027,29058670640),(1030,3383599),(1032,5905760270),(1033,27716960374),(1036,8188248152),(1041,3547423),(1042,23623065677),(1043,517946946456313882),(1045,21475369007),(1046,28723593334),(1065,3514721),(1068,3481935),(1073,707150362641645626),(1075,2892123),(1079,1818670),(1082,539769061058762446553242501160),(1094,963875885588340800),(1096,1135024766056366199),(1100,3416445),(1106,1139516821147631770),(1116,3383631),(1128,35737349308430),(1142,11142315338119445266446),(1144,21476384833),(1153,3481963),(1156,65425304379439),(1167,123624471534807940591845410),(1184,999919527894032538),(1190,8634076146574324023500),(1191,531454995955105806),(1196,157236270161942),(1198,2351192),(1205,6979854383),(1213,59379802447919),(1229,1925342),(1236,1071984269831356616),(1254,67078128672816),(1263,67078128353302),(1268,11585118260682304167978),(1278,531454995955130382),(1279,202318528995432),(1280,972846247176921180),(1283,999920078253801499),(1304,869298093920854161),(1306,183624683593798),(1320,999917878961684615),(1323,6174228502),(1332,999920078253408331),(1349,981884781506158646),(1353,175930249584693),(1355,14563623030),(1360,100067639099446),(1401,981902378725728346),(1422,183625623232526),(1436,1558304301117038618),(1440,15168037033),(1441,4612217502013866860586),(1448,15772401839),(1449,15705055338),(1452,1818799),(1453,67078128853006),(1459,68726658138172),(1478,8191345281055143190685),(1493,1859777),(1504,9298230999063343480966),(1509,128655343706227),(1510,117659959230487),(1517,6174400534),(1520,175926223011887),(1522,19193520150),(1539,202333762715721),(1550,117660697673751),(1553,68727664984093),(1560,67078128885789),(1569,59377990467631),(1575,22414934063),(1600,157234122432526),(1607,138554170097787),(1618,981886985562972214),(1620,1499200),(1639,1396179110363324454),(1661,1135012669683376192),(1669,8191345281055344517259),(1675,8043429001561834479638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x10c40c787770095 0x2d0c3bb404b8ad2 0x1360ac815d0ede 0xc004804b0071) (w 0xe00680170092 0x20640c2811901d5 0x1e6c3c887570f46 0x20b433788130d26)) (q (w 0x1ed461180508073 0x1fc025c0d50eb6 0x17b42b380390ace 0x3421880090006) (w 0x3b2001c049002e 0x218c0558a5708c6 0xebc0b8894101e2 0x49423280c303ce))) (q (q (w 0x12600582430862 0x250406480f10d2d 0x10a40478729009f 0x9412180490826) (w 0x4f40b240498016 0x250407880ab14ae 0x30c0f383af02e2 0x2c1608243024a)) (q (w 0x23c027873880a3 0x1c02884130852 0x1e005802f0486 0x1b42027c46500a1) (w 0x1c02780518826 0x7a2003c909013a 0x17c0fa804d0252 0x204c41686c10ba2)))) (q (q (q (w 0xbc1218009000e 0x9401180490582 0x1e0018017001a 0x1cfa008c1150021) (w 0x13b2024c4870dc6 0x1a7c326804911e2 0x1260b184130942 0xe0408d80271799)) (q (w 0x11644a680f1007e 0x9e005820308b6 0xec08d83e90da1 0x11cc23b8027073e) (w 0x14245b3870308c6 0x1e6c160865100e2 0x1e8c16d80110eae 0x17b400787910092))) (q (q (w 0x44434a40118012 0x118c157849f0a9e 0x12a4168845a804f 0xdac0b7403f8016) (w 0xdfc5e0833d010e 0x49c0168027007e 0x1e443d182db0012 0x26a2013cb410a3e)) (q (w 0x1a0c17a84d70686 0x46c06883e9051a 0x11dc018839f0076 0x14245b3846308e6) (w 0x1d5c3cd80270ca2 0x1e4402487a305b6 0x27428f807500f2 0x242f6800f00f6))))) (q (q (q (q (w 0x9c0288010804f 0xe43c880490f46 0x17b400487910092 0x7a40ac815a8023) (w 0x17dc03c804b0252 0x15ac40986c101aa 0x15ac039841302c6 0x1c2f6801101aa)) (q (w 0x5c00684310012 0xd1443a40078006 0xac250849f0796 0xe941248b1d06be) (w 0xe641cb8331080e 0x23b44f4817d0016 0x1a4c1b38b53037e 0x1acc44c861d10b2))) (q (q (w 0x17c42fa87ff0c66 0x2d6404e8be500f6 0x4b40058299051e 0x27a416f81ca801b) (w 0x5f41b382bf0c6a 0x21640ab826f02fe 0x17c42fa85c30c66 0x465f2807b037e)) (q (w 0x1c54518829f05f5 0x2574013c9590baa 0x4404e881100de 0x104c096800916a6) (w 0x2eac1fc400d801a 0x19bc1cc4011851e 0x21bc03d88ed0c3e 0x2d4c061840f0662)))) (q (q (q (w 0x219c250402b8016 0x1ce408284691672 0xac2098429056a 0x3241398b53051e) (w 0x14c008800d02d2 0xae0048a00801b 0x1a7c4118be510dd 0x2d4c015841308da)) (q (w 0x443da87ab08d2 0x2c4cd800b00a6 0x1ca4214802a805b 0xb40b480c916a6) (w 0x443d587b508d2 0x9c04e402b80a6 0x174468b8be50106 0xad2013c009105a))) (q (q (w 0x102c1cf81410542 0x244168689051e 0xad2016c00b0186 0xb420984290162) (w 0x9c0b480c916a6 0x14c008802b001a 0x209408e400d851e 0x1eac40c805f01fe)) (q (w 0x1a4c2e887ad0eb6 0x204c41680270082 0x3542b585f713be 0x36004800d0bda) (w 0x2d643cf80010139 0x1e443cc808504a2 0x1c9a000c00b051e 0x7fc05c802b8542)))))) (q (q (q (q (q (w 0x14c30180110f46 0x8d43cc8ca507ba 0xa3c60e828f0eae 0x600680010186) (w 0x1e64000825b0055 0x6147800d194a 0xad439c810501f5 0x36023828f0542)) (q (w 0x18ec087825305d9 0x147c0de81fd1862 0x2740ac81b503b2 0x1a04279882700d2) (w 0xc1c082838b0206 0x163c2b4882d0ba2 0x103c0e8809c8023 0x4415a842916b2))) (q (q (w 0x11c416866f051e 0x15a4064800d0186 0x9c06a85ed0016 0x2da006c0010ad2) (w 0x1eb407f828d0636 0x20b42e881030eb6 0x4406480b68023 0x174400687ab00be)) (q (w 0x40238569105a 0x11c4518809c801b 0x47c1c58423063a 0xa3c3c882350f32) (w 0x7cc36d85648023 0x2a434040278f32 0xcc40138b51013a 0x11c205840f073e)))) (q (q (q (w 0x2c14780210f32 0x1cfc3fd8aa0804f 0x21452b846308d6 0x159c2f680270186) (w 0x8d43c8829f0022 0x4023800d0f32 0xf2c23e4001851e 0x36c0848819093e)) (q (w 0x1994347825f06d2 0x2ec64082f10202 0x3603d80330846 0xce418f808b14d1) (w 0x112008c00b0662 0x2c205840f0762 0x6c4006809c804f 0x204c3498431051e))) (q (q (w 0x174402f86d90c42 0x2dc2b48009105a 0x21ba006c0010192 0x242b4800d0a06) (w 0xcc403e400d8016 0x3542f682430822 0x2d6404e807b0186 0xb6005800d0002)) (q (w 0x17b4018c24303e9 0x1ec01685f70ad6 0x45ac809d0012 0x51a006c00b001a) (w 0x127c4118463140e 0x1ec627801d0ce2 0x1d641b681b1013a 0x103c20583310776))))) (q (q (q (q (w 0x2c1478a51004e 0x59c51a82b8805b 0x19bc20a841707ce 0x159c41686f71032) (w 0x4061802d0bda 0x8409a87570f36 0x39201cc00d051e 0x19740738337002a)) (q (w 0x5cc15e83170776 0xe5c198834506f2 0x128442c83cb189e 0x2f9400e85f5093e) (w 0xb40d8809d00f6 0x843cd800107ba 0x5601c800d051e 0x159c40c84190055))) (q (q (w 0x3409a80150bda 0x2ec07a4015851e 0x3c41688190a06 0x245ac809d00f6) (w 0x1d5c00a80250bda 0xa3c000800d0f36 0xcc424440018016 0x14e41e483aa801b)) (q (w 0x3a40a3400f8a7a 0x2b437b401580ea 0x2c207402b9032 0xe6005845c805b) (w 0x102a01dc00b08c1 0x2c528403f8016 0x116005862a8083 0x2e32023c00b1a15)))) (q (q (q (w 0x2c3e940498016 0x13600582268097 0xb1a005c00b020d 0x794025405183ca) (w 0x15e0f281868097 0x18202fc1e50489 0x12bc29c406183ca 0x55c04b4065896a)) (q (w 0x333c16b82d50336 0x1b6431786eb139a 0x8b437e86cf00ca 0x400140678b0a) (w 0xea001c0010f4a 0x13cc29e80f1073e 0x15a437e86cf045a 0x208c00a813a8077))) (q (q (w 0x1a6416866f0db2 0x1e92006c17b0019 0x1eea037c001000e 0xd6c27384e30076) (w 0xd14290839501c2 0x19bc40986c10696 0xae201dc569105a 0xf2c0cf803b00d2)) (q (w 0x1d7c0e984a1093e 0x204c36086930f7a 0xb742b4882d0cde 0x2f2c00087c10f4a) (w 0xcc4016403b8402 0x15a403340718826 0x132001c03b0006 0x1d0c24385ad0a9e))))))) (q (q (q (q (q (q (w 0x3dc06687c505a6 0x4240df832704ea 0x1d7c3de87c1045a 0x1b642e980010f4a) (w 0x8045e585690006 0xc2b483f28077 0xe01d82011796 0x141c42986130771)) (q (w 0xee5f08c430c96 0x1204231850712f5 0xee01d82d309da 0x99406484130d2d) (w 0x15400c80530e56 0x4015888d005e 0x26001826b0012 0x2400cc001000d))) (q (q (w 0x11cc1a582b88013 0x127c4ff811900d2 0x1ef43af806f1032 0x1b0434987c50f82) (w 0x8040048c8f1026 0x32434b402b8002 0x104c21480f10e56 0x8c036804f0016)) (q (w 0x177a005c00104d6 0x2c3dd805508d2 0x9ac015888d00d6 0x1f1410087c10006) (w 0xe00c80010012 0xc00080070f25 0x7bc00683988007 0x5c6548002800f)))) (q (q (q (w 0x182000c0010006 0x884341400389b6 0x2e08c81768013 0x2006c2a70001) (w 0xc84000401785ee 0x8e006810a8033 0x2015c15f0001 0x124000402f808e)) (q (w 0x1260c98000808f 0x2026c0510001 0x34021404b8096 0x10e0ea8000801b) (w 0x2027c0ef0001 0x45c000405180ae 0x156452800080a7 0x202bc2330001))) (q (q (w 0x3cc000405f80be 0xd6c23180468003 0x127c161801a80c3 0x1a4c36c88231032) (w 0x240c416866f1026 0x204c36081290b6e 0xa601487a28037 0x2bca033c0c3129d)) (q (w 0x3601e8891001a 0x17e02f826305f9 0x3a034c07b00b9 0x20640e7822909d2) (w 0x1ef410581b9072e 0x20b433788130d26 0x51c06a86fd0d9e 0x70400286731046))))) (q (q (q (q (w 0x1b643108033019e 0x15a42fb80d300ba 0x18840f881ef041e 0x1602e85690db2) (w 0xd6c23180390f75 0xe5c24f8819039e 0x20b433788130d26 0x3c402e86210066)) (q (w 0x19436c8823028e 0x1b3c2fb800504da 0x190c41585690dfa 0xd42b4805d1026) (w 0x141f987c0800b 0x1602e80350ad2 0x1542938a97007d 0xf4078800500be))) (q (q (w 0x208c06180d5028e 0xd402e86d90bee 0x7140f740058ad2 0x160348004801f) (w 0xcc40088a8b063d 0x1e4a008c05d005a 0xce02e83f300ae 0x7cc3ac802f0125)) (q (w 0xe7c059845101e2 0xd4020803f0022 0xb74001879f0042 0xe345867100ba) (w 0x201c00180c311a1 0x159c01e805d041e 0x18a001c0350066 0x174001879300be)))) (q (q (q (w 0xe02e807b000a 0x135c40688b9000d 0x83c415896b0c86 0xe1008002800b) (w 0x10a401683310339 0x3a003c05d0e56 0xa640a7400f841e 0x1cba008c04b0032)) (q (w 0xa7c00882a10036 0x51c078800f000e 0x20b42e8877d007a 0x18842fb80c30192) (w 0x15a410080350db2 0x1e02e807b00ba 0x308c00d80150045 0x3e416866f0ba2))) (q (q (w 0x1cfa008c1b903e1 0x11ec1ad8463008e 0x1a7c3388397093e 0x19bc00f8c4e802b) (w 0x3e04c882d001e 0x1d6424f8463005d 0xeec0208027003a 0x30c0078567007a)) (q (w 0x544118be5028e 0x15e43ab802103ea 0x74237400f80ba 0x1e64014803d002b) (w 0x8043d18021001e 0xc003805d00f6 0x67406180708007 0x1ee2003c5031032)))))) (q (q (q (q (q (w 0x1d82007c07b16b6 0x104c0288001008a 0x1a7c58e84a10f76 0x614787c10ce2) (w 0xcfc02285750911 0x1340158761032a 0x4411814701e2 0xecc0074001851e)) (q (w 0x3c1498000801f 0x601a828f00f6 0x174002c07b0009 0x80402e80030002) (w 0x12402d87608003 0x33ec3dd8043008e 0x7424f846f08c6 0x14240048413008a))) (q (q (w 0xa3c3e2875f0f82 0xa4c00283dd00f6 0x64002800e8033 0x1740018035051e) (w 0x1c4a000c0010402 0x82448f4003802e 0x1632186930016 0x7b40c181c103e1)) (q (w 0x42007c0c70c1a 0x82410286070306 0x2c34f864d1526 0x2640638209001e) (w 0x143ff814717ca 0x16002880d00f6 0x2e23d82e9059d 0x51c06180f1009d)))) (q (q (q (w 0x1ec000805d17ca 0x8fc395400f80ba 0x104c1fa87ba8023 0x313c2508b1d0662) (w 0x8043e08001002f 0x1a4c2fa885900f6 0x1cac3c980dd0ffe 0x4401e401980ba)) (q (w 0x17200cc05d0032 0xea00bc001002e 0x9200dc05d0002 0xdc02c822500ce) (w 0x14c0db401f8026 0x8e415805c8043 0x2732013c01b0031 0x402e807b003e))) (q (q (w 0x1e6200fc05d041e 0x1e7c3d18025017e 0x1ec000820f1212 0x64100801f00ba) (w 0x8944fe401f804e 0x140c1e080a10562 0x2342014c05d00f6 0x1e6c03d8727000a)) (q (w 0x2244328856b0eae 0x7c01e8bcd0052 0x6402e8201004e 0x17403d8016800b) (w 0x1ffc34985f510b2 0x443dc4017801e 0x80402e87c1002e 0x1ffc3218023000a))))) (q (q (q (q (w 0x1da002c005001e 0x15c002400f8a5e 0x17403d80308023 0x82c26c40178002) (w 0x301c17985230d5a 0x1c04379812913fe 0x2f943ff86930bea 0x5c1b385090192)) (q (w 0x17d442c807b0022 0x2d4c064805d17ca 0xf200cc0050402 0xa3c02e8019016a) (w 0x1cba00cc0c9000a 0x104c00e846f0062 0x1c8400083dd0012 0x2d6a00fc05d00f6))) (q (q (w 0xa3c00f803d0ad6 0x142402e807b000a 0x6439c82b10e6a 0x1e6200cc2010022) (w 0x240128413002a 0x402e823f007a 0x1e8c3cf85090eae 0xa3c00c807b0e4e)) (q (w 0x1402e82010022 0x1f1437c87ba800b 0xa8c24180208013 0xc0b1830b0182) (w 0x4a008c0050002 0x354281805d0bc6 0x17400b803d0ad6 0x2f6c03080e28027)))) (q (q (q (w 0x804009401580f6 0x2c00a873e8027 0xfa4007400b80ba 0x1e8c1e083f30016) (w 0xf402e879f0022 0x4c3c98001004a 0xa8c0d6400b8402 0x600080050006)) (q (w 0x10a403d801d093d 0x22001c05d000a 0x1f142348003001a 0x1a001c00b0f76) (w 0x1b0c02e820f0c32 0xf4006824a800f 0x4361805d000e 0x80400080030402))) (q (w 0x11a409b40018016 0x1e643c9801b0f46 0x402e82010f3e 0xa5400240018016) (w 0xa8400240018002 0x2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h16 h31 h39 h48 h56 h79 h86 h92 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u51 := (R u115 Z2594 115)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u55 := (R u63 (R u56 (R u39 Z2814 39) 56) 63)
  have u123 := (R u127 (R u124 (R u115 Z3049 115) 124) 127)
  have good : Claims4 f s2568496 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1181 u95 95),Z2209,Z3493⟩,⟨(R (R Z348 u79 79) u103 103),(R u92 Z1370 92),Z2362,Z3726⟩,⟨(R u15 Z632 15),Z1545,(R Z2750 u125 125),Z3885⟩,⟨(R Z940 u51 51),(R u98 Z1932 98),(R u63 Z3135 63),Z4020⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1230 u86 86) u120 120),(R u124 Z2252 124),Z3543⟩,⟨(R u1 Z424 1),(R u124 (R u92 Z1439 92) 124),(R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64),Z3765⟩,⟨(R Z668 u79 79),(R u34 (R Z1729 u2 2) 34),(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),Z3920⟩,⟨(R u18 Z983 18),Z2070,Z3220,Z4047⟩⟩,⟨⟨(R u1 Z205 1),Z1273,(R Z2297 u47 47),Z3613⟩,⟨(R Z509 u66 66),Z1478,(R u115 Z2624 115),Z3826⟩,⟨Z723,(R (R Z1794 u97 97) u103 103),Z2947,Z3945⟩,⟨Z1039,(R Z2112 u97 97),Z3319,Z4074⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1322 82),(R Z2328 u125 125),Z3661⟩,⟨Z554,Z1510,Z2700,Z3861⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1866 39),(R u124 Z3003 124),Z3988⟩,⟨(R u18 Z1089 18),Z2173,Z3412,Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1187,Z2218,Z3500⟩,⟨Z400,(R u92 Z1423 92),Z2374,Z3739⟩,⟨Z638,(R (R (R Z1627 u16 16) u28 28) u31 31),(R u56 Z2755 56),Z3898⟩,⟨(R u115 Z950 115),(R u98 Z1942 98),(R u63 Z3139 63),Z4027⟩⟩,⟨⟨(R u65 Z126 65),Z1239,(R u124 Z2259 124),Z3574⟩,⟨(R u65 Z441 65),Z1453,(R u115 Z2525 115),Z3793⟩,⟨(R Z695 u16 16),(R u98 Z1739 98),Z2914,Z3924⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2083,(R (R Z3224 u125 125) u128 128),Z4054⟩⟩,⟨⟨(R u1 Z212 1),Z1282,Z2303,Z3617⟩,⟨(R u15 Z518 15),(R (R Z1495 u95 95) u125 125),(R u115 Z2636 115),Z3831⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 Z1803 34),(R (R Z2960 u123 123) u125 125),Z3953⟩,⟨Z1063,(R u34 Z2125 34),Z3327,Z4083⟩⟩,⟨⟨Z300,(R u82 Z1332 82),(R u48 Z2332 48),Z3682⟩,⟨(R (R Z586 u16 16) u28 28),Z1516,Z2719,Z3871⟩,⟨(R u18 Z887 18),Z1877,(R u63 Z3031 63),Z3998⟩,⟨Z1135,Z2180,Z3439,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z1192 56),(R Z2222 u123 123),Z3519⟩,⟨Z404,(R u92 Z1428 92),(R Z2378 u112 112),Z3756⟩,⟨Z652,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R u56 Z2768 56),Z3903⟩,⟨(R u115 Z961 115),(R u98 Z1950 98),Z3185,Z4034⟩⟩,⟨⟨(R u65 Z130 65),Z1254,Z2276,Z3589⟩,⟨(R u65 Z449 65),Z1457,(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨Z707,Z1746,Z2927,Z3932⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2091,(R Z3228 u125 125),Z4060⟩⟩,⟨⟨(R u65 Z231 65),Z1287,Z2309,Z3632⟩,⟨(R u15 Z525 15),(R (R Z1499 u95 95) u125 125),(R (R u115 Z2644 115) u123 123),Z3847⟩,⟨Z817,(R u98 Z1828 98),Z2972,Z3960⟩,⟨(R Z1070 u86 86),(R u98 Z2151 98),Z3337,Z4101⟩⟩,⟨⟨(R u39 Z310 39),Z1357,Z2339,Z3688⟩,⟨Z618,Z1529,(R Z2724 u55 55),Z3875⟩,⟨(R u82 Z903 82),(R (R Z1899 u97 97) u103 103),(R u124 (R u92 Z3112 92) 124),Z4008⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2192 u47 47),Z3462,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1213,(R u48 Z2230 48),Z3536⟩,⟨(R u1 Z417 1),(R u124 (R u92 Z1433 92) 124),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3761⟩,⟨Z664,(R u34 (R u1 Z1666 1) 34),(R (R Z2805 u86 86) u120 120),Z3913⟩,⟨Z970,(R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55),(R Z3198 u64 64),Z4040⟩⟩,⟨⟨(R Z191 u66 66),Z1264,Z2285,Z3596⟩,⟨Z462,(R Z1469 u31 31),(R u98 (R u82 Z2583 82) 98),Z3809⟩,⟨Z719,(R u115 Z1780 115),Z2934,Z3939⟩,⟨Z1027,Z2102,(R u127 Z3260 127),Z4068⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1305 18),(R Z2323 u125 125),Z3641⟩,⟨Z542,Z1503,(R (R Z2671 u51 51) u60 60),Z3852⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),(R u124 Z2994 124),Z3984⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),Z3373,Z4119⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1364 u28 28) u31 31),(R u48 Z2344 48),Z3719⟩,⟨(R u15 Z622 15),Z1536,Z2732,Z3881⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R u34 Z1910 34),(R u63 Z3125 63),Z4016⟩,⟨(R Z1177 u95 95),Z2197,Z3467,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1182,Z2211,Z3495⟩,⟨Z353,(R u92 Z1375 92),Z2363,Z3733⟩,⟨(R u15 Z633 15),(R Z1547 u86 86),(R Z2751 u125 125),Z3886⟩,⟨(R Z941 u51 51),(R u98 Z1936 98),(R u63 Z3136 63),Z4023⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1234 u86 86) u120 120),Z2253,Z3553⟩,⟨Z429,(R u124 (R u92 Z1440 92) 124),Z2488,Z3767⟩,⟨(R Z670 u79 79),(R u98 Z1735 98),(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),Z3921⟩,⟨(R u82 Z997 82),Z2076,Z3221,Z4049⟩⟩,⟨⟨(R u1 Z206 1),Z1274,(R Z2299 u47 47),Z3614⟩,⟨Z512,Z1479,(R u115 Z2626 115),Z3827⟩,⟨(R u15 Z735 15),Z1799,Z2948,Z3946⟩,⟨Z1044,(R Z2114 u97 97),Z3321,Z4076⟩⟩,⟨⟨Z288,(R u82 Z1323 82),Z2329,Z3663⟩,⟨Z558,Z1512,Z2706,Z3865⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1867 39),(R u124 Z3004 124),Z3995⟩,⟨(R u18 Z1094 18),Z2174,Z3424,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z1189 56),(R Z2219 u123 123),Z3505⟩,⟨Z401,(R u124 (R u92 Z1424 92) 124),Z2375,Z3741⟩,⟨Z643,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u56 Z2757 56),Z3900⟩,⟨(R u115 Z952 115),(R u98 Z1943 98),(R u63 Z3140 63),Z4029⟩⟩,⟨⟨(R u65 Z127 65),Z1247,(R u124 Z2265 124),Z3575⟩,⟨(R u65 Z443 65),Z1454,(R Z2539 u97 97),Z3794⟩,⟨Z701,(R u98 Z1740 98),Z2915,Z3925⟩,⟨(R u82 Z1008 82),Z2086,(R (R Z3225 u125 125) u128 128),Z4055⟩⟩,⟨⟨(R u1 Z213 1),Z1283,Z2304,Z3618⟩,⟨(R u15 Z519 15),(R (R Z1496 u95 95) u125 125),(R u115 Z2639 115),Z3832⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125),Z3954⟩,⟨Z1064,(R u34 Z2128 34),Z3328,Z4088⟩⟩,⟨⟨(R u15 Z305 15),Z1341,(R u48 Z2333 48),Z3683⟩,⟨(R (R Z588 u16 16) u28 28),Z1525,Z2720,Z3872⟩,⟨(R u18 Z890 18),Z1886,(R u63 Z3037 63),Z4002⟩,⟨(R (R Z1151 u31 31) u55 55),Z2186,Z3445,Z4144⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u56 Z1197 56),Z2223,Z3521⟩,⟨Z405,(R u124 (R u92 Z1429 92) 124),(R Z2379 u112 112),Z3758⟩,⟨Z653,(R u92 Z1649 92),Z2778,Z3907⟩,⟨(R u115 Z962 115),(R u39 Z1971 39),Z3194,Z4035⟩⟩,⟨⟨(R Z164 u2 2),Z1259,Z2281,Z3591⟩,⟨(R u65 Z450 65),Z1466,(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨Z713,(R u39 Z1751 39),Z2928,Z3933⟩,⟨(R u82 Z1012 82),Z2093,(R Z3229 u128 128),Z4062⟩⟩,⟨⟨(R u65 Z232 65),Z1288,Z2313,Z3633⟩,⟨(R u15 Z529 15),Z1500,(R (R u115 Z2645 115) u123 123),Z3848⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1829 98),(R Z2989 u60 60),Z3981⟩,⟨(R Z1071 u86 86),(R u98 Z2152 98),Z3339,Z4114⟩⟩,⟨⟨(R u15 Z314 15),Z1361,(R u48 Z2341 48),Z3703⟩,⟨(R u15 Z619 15),Z1530,(R Z2726 u55 55),Z3877⟩,⟨(R u82 Z907 82),(R (R Z1900 u97 97) u103 103),(R u124 (R u92 Z3113 92) 124),Z4011⟩,⟨Z1159,(R Z2193 u47 47),Z3463,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1214,(R u48 Z2236 48),Z3538⟩,⟨(R u1 Z420 1),(R u124 (R u92 Z1436 92) 124),(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3762⟩,⟨(R Z665 u79 79),(R u34 (R u1 Z1668 1) 34),(R u127 (R u115 Z2843 115) 127),Z3915⟩,⟨(R u18 Z971 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3199 u64 64),Z4042⟩⟩,⟨⟨(R u1 Z199 1),Z1265,Z2286,Z3598⟩,⟨(R Z484 u2 2),(R Z1470 u31 31),(R u98 (R u82 Z2586 82) 98),Z3810⟩,⟨Z720,Z1781,Z2935,Z3941⟩,⟨Z1032,Z2103,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4069⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1306 18),(R Z2325 u125 125),Z3642⟩,⟨Z546,Z1504,(R u124 (R u115 Z2681 115) 124),Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R u124 Z2995 124),Z3985⟩,⟨(R u18 Z1082 18),Z2166,Z3395,Z4121⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1366 u28 28) u31 31),(R u48 Z2345 48),Z3722⟩,⟨Z628,Z1538,Z2739,Z3882⟩,⟨Z917,(R u34 Z1911 34),(R u63 Z3126 63),Z4017⟩,⟨Z1178,Z2198,Z3488,Z1178⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1184,Z2214,Z3496⟩,⟨(R (R Z377 u16 16) u40 40),(R (R Z1393 u95 95) u123 123),Z2364,Z3735⟩,⟨(R u15 Z634 15),(R Z1552 u86 86),(R Z2752 u125 125),Z3895⟩,⟨Z948,(R u98 Z1937 98),(R u63 Z3137 63),Z4024⟩⟩,⟨⟨(R u65 Z118 65),Z1235,(R u124 Z2257 124),Z3560⟩,⟨(R u65 Z437 65),(R u92 Z1441 92),(R Z2511 u51 51),Z3773⟩,⟨Z671,(R u98 Z1736 98),(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),Z3922⟩,⟨(R u92 (R u82 Z998 82) 92),Z2077,Z3222,Z4050⟩⟩,⟨⟨(R u1 Z207 1),Z1277,(R Z2300 u47 47),Z3615⟩,⟨(R u15 Z513 15),Z1481,(R u115 Z2630 115),Z3829⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1801 34),Z2958,Z3950⟩,⟨Z1046,(R Z2115 u97 97),Z3323,Z4078⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u92 (R u82 Z1325 82) 92),(R u48 Z2330 48),Z3670⟩,⟨(R Z559 u79 79),Z1513,Z2708,Z3866⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1868 39),Z3016,Z3996⟩,⟨Z1129,Z2178,Z3432,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1190,(R Z2220 u123 123),Z3506⟩,⟨Z402,(R u92 Z1425 92),(R Z2376 u112 112),Z3745⟩,⟨Z650,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z2762,Z3901⟩,⟨(R u115 Z953 115),(R u98 Z1948 98),Z3149,Z4031⟩⟩,⟨⟨(R u65 Z128 65),Z1248,(R u124 Z2269 124),Z3578⟩,⟨(R u65 Z446 65),Z1455,Z2541,Z3799⟩,⟨Z702,(R u98 Z1742 98),Z2916,Z3929⟩,⟨(R u82 Z1009 82),Z2088,(R (R Z3226 u125 125) u128 128),Z4057⟩⟩,⟨⟨(R u65 Z225 65),Z1285,Z2306,Z3619⟩,⟨Z522,(R (R Z1497 u95 95) u125 125),(R (R u115 Z2641 115) u123 123),Z3835⟩,⟨Z814,(R u34 Z1815 34),(R (R Z2964 u123 123) u125 125),Z3956⟩,⟨Z1065,(R u98 Z2145 98),Z3333,Z4093⟩⟩,⟨⟨(R u15 Z308 15),Z1355,Z2335,Z3684⟩,⟨(R (R Z590 u16 16) u28 28),Z1526,(R Z2721 u55 55),Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),Z1887,(R (R Z3042 u51 51) u60 60),Z4003⟩,⟨(R (R Z1153 u31 31) u55 55),Z2190,Z3452,Z4147⟩⟩⟩,⟨⟨⟨Z88,(R u56 Z1200 56),(R u48 Z2224 48),Z3524⟩,⟨Z406,(R u124 (R u92 Z1430 92) 124),(R Z2381 u112 112),Z3759⟩,⟨Z654,(R (R Z1656 u95 95) u128 128),Z2787,Z3908⟩,⟨(R u115 Z963 115),(R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55),Z3196,Z4036⟩⟩,⟨⟨Z172,Z1260,Z2282,Z3594⟩,⟨(R u65 Z452 65),Z1467,(R u34 (R u18 Z2561 18) 34),Z3806⟩,⟨Z716,(R u39 Z1764 39),Z2931,Z3935⟩,⟨Z1023,Z2094,(R u63 Z3237 63),Z4064⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),Z2315,Z3635⟩,⟨(R u15 Z531 15),Z1501,(R (R u115 Z2646 115) u123 123),Z3849⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1836 98),(R Z2991 u60 60),Z3982⟩,⟨(R Z1072 u86 86),(R u98 Z2154 98),Z3341,Z4116⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1362 u28 28) u31 31),(R u48 Z2342 48),Z3706⟩,⟨(R u15 Z620 15),Z1532,Z2729,Z3879⟩,⟨(R u82 Z909 82),(R (R Z1901 u97 97) u103 103),(R u124 (R u92 Z3117 92) 124),Z4012⟩,⟨Z1161,(R Z2195 u47 47),Z3464,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1216,(R u48 Z2241 48),Z3540⟩,⟨(R u1 Z421 1),(R u92 Z1437 92),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3763⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1669 1) 34),(R u127 Z2847 127),Z3917⟩,⟨(R u18 Z974 18),(R (R (R Z2058 u103 103) u112 112) u120 120),(R Z3200 u64 64),Z4043⟩⟩,⟨⟨(R u1 Z200 1),Z1268,Z2295,Z3602⟩,⟨Z486,(R Z1471 u31 31),(R u98 (R u82 Z2587 82) 98),Z3813⟩,⟨Z721,(R u115 Z1782 115),Z2938,Z3943⟩,⟨Z1037,Z2106,Z3317,Z4071⟩⟩,⟨⟨Z244,(R u92 (R u82 Z1316 82) 92),(R Z2326 u125 125),Z3644⟩,⟨Z547,Z1507,(R u124 (R u115 Z2682 115) 124),Z3855⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1854 39),Z2997,Z3986⟩,⟨(R u18 Z1083 18),Z2170,Z3399,Z4123⟩⟩,⟨⟨Z329,(R Z1367 u31 31),Z2354,Z3724⟩,⟨(R u15 Z630 15),Z1539,(R Z2747 u125 125),Z3883⟩,⟨Z922,(R u34 Z1922 34),(R u63 Z3127 63),Z4018⟩,⟨(R Z1179 u95 95),Z2201,Z3489,(R Z1179 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u56 Z1186 56),(R Z2217 u123 123),Z3498⟩,⟨(R (R Z378 u16 16) u40 40),(R u92 Z1421 92),Z2365,Z3738⟩,⟨Z637,Z1606,Z2753,Z3896⟩,⟨Z949,(R u98 Z1938 98),(R u63 Z3138 63),Z4026⟩⟩,⟨⟨(R u65 Z125 65),Z1236,Z2258,Z3572⟩,⟨(R u65 Z440 65),Z1447,(R Z2512 u51 51),Z3774⟩,⟨Z690,(R u98 Z1737 98),Z2912,Z3923⟩,⟨(R u82 Z999 82),Z2080,Z3223,Z4051⟩⟩,⟨⟨(R u1 Z211 1),Z1280,(R Z2302 u47 47),Z3616⟩,⟨(R u15 Z517 15),Z1490,(R u115 Z2632 115),Z3830⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),Z3951⟩,⟨Z1048,(R u34 Z2122 34),Z3325,Z4081⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u92 (R u82 Z1329 82) 92),(R u48 Z2331 48),Z3680⟩,⟨Z565,Z1515,Z2710,Z3868⟩,⟨(R u18 Z886 18),Z1872,(R u63 Z3030 63),Z3997⟩,⟨Z1130,Z2179,Z3434,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u56 Z1191 56),(R Z2221 u123 123),Z3517⟩,⟨Z403,(R u124 (R u92 Z1427 92) 124),(R Z2377 u112 112),Z3749⟩,⟨Z651,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u56 Z2767 56),Z3902⟩,⟨Z960,(R u98 Z1949 98),Z3177,Z4033⟩⟩,⟨⟨(R u65 Z129 65),Z1251,(R Z2271 u112 112),Z3579⟩,⟨(R u65 Z447 65),Z1456,(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨Z703,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2926,Z3930⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2089,(R (R Z3227 u125 125) u128 128),Z4058⟩⟩,⟨⟨(R u65 Z226 65),Z1286,Z2307,Z3620⟩,⟨(R u15 Z524 15),(R Z1498 u125 125),(R (R u115 Z2642 115) u123 123),Z3837⟩,⟨Z815,(R u98 Z1827 98),Z2965,Z3958⟩,⟨Z1069,(R u98 Z2148 98),Z3335,Z4097⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1356,Z2337,Z3686⟩,⟨Z613,Z1527,(R Z2722 u55 55),Z3874⟩,⟨(R u82 Z901 82),Z1898,(R u124 Z3111 124),Z4007⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2191 u47 47),Z3460,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u56 Z1202 56),(R u48 Z2228 48),Z3525⟩,⟨(R u1 Z411 1),(R u92 Z1432 92),(R u127 Z2420 127),Z3760⟩,⟨Z663,(R u34 (R u1 Z1663 1) 34),(R (R Z2802 u86 86) u120 120),Z3910⟩,⟨Z964,(R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55),Z3197,Z4039⟩⟩,⟨⟨Z186,Z1262,Z2283,Z3595⟩,⟨Z455,(R Z1468 u31 31),(R u98 (R u82 Z2577 82) 98),Z3808⟩,⟨Z717,(R Z1770 u51 51),Z2933,Z3937⟩,⟨Z1025,Z2096,(R (R u63 (R (R (R Z3247 u31 31) u47 47) u55 55) 63) u64 64),Z4065⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),Z2317,Z3639⟩,⟨Z536,Z1502,Z2647,Z3850⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R u124 Z2992 124),Z3983⟩,⟨(R Z1074 u86 86),(R u98 Z2157 98),Z3359,Z4117⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1363 u28 28) u31 31),(R u48 Z2343 48),Z3716⟩,⟨(R u15 Z621 15),Z1533,Z2730,Z3880⟩,⟨(R u82 Z914 82),Z1905,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4015⟩,⟨(R Z1176 u95 95),(R Z2196 u47 47),Z3465,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1225,(R Z2247 u60 60),Z3542⟩,⟨(R u1 Z423 1),(R u124 (R u92 Z1438 92) 124),(R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64),Z3764⟩,⟨(R Z667 u79 79),(R u34 Z1720 34),(R u127 (R u115 Z2850 115) 127),Z3918⟩,⟨(R u18 Z982 18),Z2064,(R Z3201 u64 64),Z4045⟩⟩,⟨⟨(R u1 Z201 1),Z1271,Z2296,Z3604⟩,⟨Z491,(R Z1473 u31 31),(R u115 Z2623 115),Z3823⟩,⟨Z722,(R u115 Z1792 115),Z2946,Z3944⟩,⟨Z1038,Z2109,Z3318,Z4072⟩⟩,⟨⟨Z247,(R u82 Z1319 82),(R Z2327 u125 125),Z3651⟩,⟨Z548,Z1509,(R u124 Z2693 124),Z3857⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1855 39),Z2998,Z3987⟩,⟨(R u18 Z1087 18),Z2172,Z3405,Z4125⟩⟩,⟨⟨Z332,(R u92 Z1369 92),Z2361,Z3725⟩,⟨(R u15 Z631 15),Z1542,(R Z2748 u125 125),Z3884⟩,⟨Z934,(R u34 Z1923 34),(R u63 Z3128 63),Z4019⟩,⟨(R Z1180 u95 95),Z2207,Z3491,(R Z1180 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
