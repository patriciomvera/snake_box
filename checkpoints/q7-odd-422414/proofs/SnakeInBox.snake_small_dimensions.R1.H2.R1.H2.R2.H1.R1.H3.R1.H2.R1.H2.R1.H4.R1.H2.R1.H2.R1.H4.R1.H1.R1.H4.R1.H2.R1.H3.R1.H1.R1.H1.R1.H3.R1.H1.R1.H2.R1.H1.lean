import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2457767 : Store4 := (node (node (node (node (node (node (lf 17314234378) (lf 113259361976336) (lf 17314234378) (lf 17314234378)) (lf 3288703019) (lf 132505178595533) (lf 132507057873069)) (node (node (lf 7674638247921714299016) (lf 126456320278586) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443220149) (lf 118211661586583) (lf 16712114361)) (node (lf 50029725442067) (lf 68723570860077) (lf 68725718605909) (lf 3326245)) (node (lf 18144022437905) (lf 58829979639883) (lf 194621209362531) (lf 3375457))) (node (node (node (lf 11342651529) (lf 123155503644696) (lf 11342651529) (lf 11342651529)) (lf 11879669927) (lf 50033618231379) (lf 16175145169)) (node (node (lf 117108525703317) (lf 119860592590926) (lf 117108525703317) (lf 117108525703317)) (lf 101717107859607) (lf 66526426882073) (lf 16980549853)) (node (lf 119859250954395) (lf 696397) (lf 123709890977949) (lf 3522871)) (node (lf 1008894837821505688) (lf 6241755211) (lf 127558852821158) (lf 3309929))) (node (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (lf 16174686353) (lf 133055538446547) (lf 134156727763122)) (node (node (lf 12282175639) (lf 126458467762266) (lf 12282175639) (lf 12282175639)) (lf 136901614297269) (lf 119311441666201) (lf 3187075)) (node (lf 121506572230797) (lf 13893181639) (lf 6510338139) (lf 3342661)) (node (lf 12282306727) (lf 8707854109071898132620) (lf 136904835915945) (lf 3473779))) (node (node (node (lf 44531361898509) (lf 102266795671606) (lf 44531361898509) (lf 44531361898509)) (lf 133053122248883) (lf 14564368533) (lf 136905641320629)) (node (node (lf 119307280490633) (lf 136355146301546) (lf 119307280490633) (lf 119307280490633)) (lf 32439015923739) (lf 12765570287955624935450) (lf 3522841)) (node (lf 86441664234464075638292494) (lf 7047159881) (lf 12986944728738600517664) (lf 3359063)) (node (lf 11879653513) (lf 113813011087502) (lf 129758144512170) (lf 3391869)))) (node (node (node (node (lf 1630345) (lf 128652524994576) (lf 1630345) (lf 1630345)) (lf 4094042157) (lf 114912858284177) (lf 1135039063399415980)) (node (node (lf 1543675923) (lf 138550948364346) (lf 1543675923) (lf 1543675923)) (lf 31339772796951) (lf 972895731106496662) (lf 16711884985)) (node (lf 50029859659795) (lf 103916399665309) (lf 68725718605853) (lf 3326247)) (node (lf 53328528777233) (lf 12175328513094859710474) (lf 16242229475) (lf 3490145))) (node (node (node (lf 900812294652559497) (lf 136349643374616) (lf 900812294652559497) (lf 900812294652559497)) (lf 11812552870) (lf 50033618214931) (lf 64329148424243)) (node (node (lf 17044108140563) (lf 131955220676686) (lf 17044108140563) (lf 17044108140563)) (lf 101167352135830) (lf 66526963769417) (lf 139104664395965)) (node (lf 51129505521691) (lf 1745101) (lf 121510733389981) (lf 3391803)) (node (lf 160532187676712) (lf 5436448781) (lf 66528037642343) (lf 3457387))) (node (node (node (lf 43432789794827) (lf 102265185058846) (lf 43432789794827) (lf 43432789794827)) (lf 1466419) (lf 7852433491) (lf 68727597867123)) (node (node (lf 14429708439) (lf 138553095848026) (lf 14429708439) (lf 14429708439)) (lf 136901614280857) (lf 123709622395033) (lf 3293443)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 6376087639) (lf 3162443)) (node (lf 15503646887) (lf 44535523106831) (lf 1117024664621220008) (lf 3309941))) (node (node (node (lf 44533509529617) (lf 119858981978166) (lf 44533509529617) (lf 44533509529617)) (lf 7852171315) (lf 1761367) (lf 1117027414004367540)) (node (node (lf 119309428072601) (lf 138555109113976) (lf 119309428072601) (lf 119309428072601)) (lf 11584834533905444192282) (lf 121510733373595) (lf 3490077)) (node (lf 86441664369572064459407374) (lf 15638012103) (lf 15101305049) (lf 3490135)) (node (lf 15637749897) (lf 44535523155985) (lf 68727060930667) (lf 3359103)))) (node (node (node (node (lf 1368215) (lf 85772107743256) (lf 1368215) (lf 1368215)) (lf 12684992683) (lf 123709085556881) (lf 62129722695729)) (node (node (lf 3422740499) (lf 1835104) (lf 3422740499) (lf 3422740499)) (lf 34638307581975) (lf 53332287348821) (lf 68727329366109)) (node (lf 85231410240267290920763402) (lf 139100906021021) (lf 53332555702301) (lf 3211569)) (node (lf 123705863954589) (lf 129207314784459) (lf 56631493189671) (lf 3228003))) (node (node (node (lf 5033287691) (lf 102265050841116) (lf 5033287691) (lf 5033287691)) (lf 1450033) (lf 12470512453668838203410) (lf 1666395641519685682)) (node (node (lf 47832447000599) (lf 119861129461846) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136309) (lf 103972048106303450790821912) (lf 2072825)) (node (lf 85835946946058649289785356) (lf 56630151028807) (lf 139103322218653) (lf 3162431)) (node (lf 12081004712) (lf 15906480331) (lf 66527500754985) (lf 3375473))) (node (node (node (lf 13892722831) (lf 119857371365406) (lf 13892722831) (lf 13892722831)) (lf 63225878437907) (lf 6241820693) (lf 68727329415221)) (node (node (lf 1253401) (lf 133055940280416) (lf 1253401) (lf 1253401)) (lf 1116994424628740248) (lf 1794139) (lf 3482023)) (node (lf 8117414157133615890572) (lf 1035945575865450695) (lf 6376054815) (lf 3408207)) (node (lf 7046766631) (lf 12322848423588720590862) (lf 1630362445917470794) (lf 3408249))) (node (node (node (lf 114908697043081) (lf 131953610063926) (lf 114908697043081) (lf 114908697043081)) (lf 12416622771) (lf 47834326425623) (lf 66528306077753)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 120960977551514) (lf 3440927)) (node (lf 87971601793174) (lf 15638143177) (lf 15101272273) (lf 3391835)) (node (lf 58827831861259) (lf 62128917192783) (lf 68726792478765) (lf 3473791)))) (node (node (node (node (lf 40133852274697) (lf 1245208) (lf 40133852274697) (lf 40133852274697)) (lf 15906250925) (lf 132506252353681) (lf 1657386792259289136)) (node (node (lf 5570453523) (lf 1982578) (lf 5570453523) (lf 5570453523)) (lf 11437260579666835849238) (lf 66526963769431) (lf 1711436585663037500)) (node (lf 120409073885339) (lf 4228341791) (lf 105181121517887267174711324) (lf 3309875)) (node (lf 88521223381137) (lf 128657491853515) (lf 1612345298024710182) (lf 3359079))) (node (node (node (lf 95118293082253) (lf 119857237147676) (lf 95118293082253) (lf 95118293082253)) (lf 11879686289) (lf 133605361377491) (lf 134706483585203)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 66524279021593) (lf 123709622509769) (lf 2040033)) (node (lf 103914654638235) (lf 1468229558850879559) (lf 8265136760400524181660) (lf 3195205)) (node (lf 161635054714919) (lf 14027432077) (lf 136905372803303) (lf 3506545))) (node (node (node (lf 13892837519) (lf 131951999451166) (lf 13892837519) (lf 13892837519)) (lf 133602945179827) (lf 16443416787) (lf 13724936101522781667380)) (node (node (lf 84628054252200188107210772) (lf 131956831289446) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 33539064487979) (lf 50033349713947) (lf 3244303)) (node (lf 17044242358287) (lf 7047028807) (lf 53332555800609) (lf 3539279)) (node (lf 11879653543) (lf 114363102478534) (lf 1630361895557480490) (lf 3539321))) (node (node (node (lf 114910844559497) (lf 113262180548666) (lf 114910844559497) (lf 114910844559497)) (lf 12685090997) (lf 12617996332616565440534) (lf 1693419988130267192)) (node (lf 17044376608787) (lf 103366643761306) (lf 53332555817045) (lf 3178789)) (node (lf 1318945) (lf 1663051) (lf 1013430876934635680) (lf 3539291)) (node (lf 129205167038635) (lf 62128917192777) (lf 13429734148749316948012) (lf 85771570872336))))) (node (node (node (node (node (lf 1171593) (lf 119856431841296) (lf 1171593) (lf 1171593)) (lf 4094009387) (lf 114912858316945) (lf 139104127639757)) (node (node (lf 7674638256168252850316) (lf 128655343566906) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9002857885867424759956) (lf 118761685926086) (lf 136905641238713)) (node (lf 50029725442059) (lf 68723570860061) (lf 51133398294557) (lf 3162407)) (node (lf 53328528793625) (lf 50033081278475) (lf 194621209395299) (lf 3408225))) (node (node (node (lf 13490135177) (lf 126454038577176) (lf 13490135177) (lf 13490135177)) (lf 11879669903) (lf 63227757764691) (lf 16175145137)) (node (node (lf 116560313385109) (lf 123159127523406) (lf 116560313385109) (lf 116560313385109)) (lf 100617327796375) (lf 66526963769429) (lf 16980549821)) (node (lf 119859250970779) (lf 178126521466952) (lf 139103053766869) (lf 3211577)) (node (lf 1008894837821505680) (lf 7315497035) (lf 127558852591782) (lf 3342697))) (node (node (node (lf 17043571204107) (lf 136349911810076) (lf 17043571204107) (lf 17043571204107)) (lf 132503030833297) (lf 1744981) (lf 1099011914909499570)) (node (node (lf 14429659287) (lf 128657491050586) (lf 14429659287) (lf 14429659287)) (lf 101717107875993) (lf 136903762043033) (lf 3195139)) (node (lf 121508719730843) (lf 127008023060679) (lf 6510338135) (lf 3162439)) (node (lf 127005875314855) (lf 1695823) (lf 128108608430249) (lf 3506547))) (node (node (node (lf 26940249612303) (lf 1490998) (lf 26940249612303) (lf 26940249612303)) (lf 133053390684339) (lf 16443482325) (lf 139104664576213)) (node (node (lf 119309428007061) (lf 138554169589866) (lf 119309428007061) (lf 119309428007061)) (lf 11584834534455804051498) (lf 12765570287405265141786) (lf 3244315)) (node (lf 86441664369572614550798358) (lf 7047028745) (lf 12986944728738600452128) (lf 3408215)) (node (lf 15637815465) (lf 1712209) (lf 129758144315562) (lf 3416479)))) (node (node (node (node (lf 1237135) (lf 131951059927056) (lf 1237135) (lf 1237135)) (lf 7315267629) (lf 132506252353743) (lf 1080994218401956012)) (node (node (lf 1812111379) (lf 1687630) (lf 1812111379) (lf 1812111379)) (lf 31339772698647) (lf 118761685827734) (lf 136904835801273)) (node (lf 32437673615371) (lf 139100906021045) (lf 68725987057749) (lf 3162411)) (node (lf 53328528744465) (lf 12175328519691929477130) (lf 16242262243) (lf 3514795))) (node (node (node (lf 1006739467) (lf 138548666662936) (lf 1006739467) (lf 1006739467)) (lf 11812552846) (lf 63227757748243) (lf 63228563054643)) (node (node (lf 47830433718291) (lf 133054732320846) (lf 47830433718291) (lf 47830433718291)) (lf 101167352037526) (lf 53332287234073) (lf 1139544861982818492)) (node (lf 33537051025429) (lf 14228750536) (lf 139103053766813) (lf 3440955)) (node (lf 1417385) (lf 7315628109) (lf 62129454243913) (lf 3244397))) (node (node (node (lf 1216014781417381898) (lf 1294366) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 63225878454323) (lf 6241853525) (lf 66528306159701)) (node (node (lf 118209782210711) (lf 126458870415456) (lf 118209782210711) (lf 118209782210711)) (lf 136901614182553) (lf 136903761928345) (lf 3326211)) (node (lf 8117414157133615939732) (lf 14430101703) (lf 6376087631) (lf 3244363)) (node (lf 1892519) (lf 43435743043599) (lf 1925227) (lf 3342709))) (node (node (node (lf 82209907356971112272592904) (lf 123157516910646) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 4094107701) (lf 48934106587207) (lf 1135043461982617780)) (node (lf 6789122479188201341064) (lf 103916399648939) (lf 120410684874907) (lf 3522845)) (node (lf 88521357615255) (lf 13490512009) (lf 15101305041) (lf 3539287)) (node (lf 8560118009301034123400) (lf 53331750412361) (lf 62129722712141) (lf 3383707)))) (node (node (node (node (lf 1630359) (lf 86871619387416) (lf 1630359) (lf 1630359)) (lf 15906218155) (lf 132505178579089) (lf 1657386792527921232)) (node (node (lf 5570224147) (lf 1884262) (lf 5570224147) (lf 5570224147)) (lf 11437260579666835947558) (lf 66526426882133) (lf 68727329366077)) (node (lf 85232590957988797898440714) (lf 139100905906333) (lf 68725987057693) (lf 3244337)) (node (lf 88521357598865) (lf 129207314800843) (lf 1612345848116297798) (lf 3260771))) (node (node (node (lf 2885902347) (lf 1277980) (lf 2885902347) (lf 2885902347)) (lf 62125695672337) (lf 120410953392339) (lf 1666395090623021106)) (node (node (lf 30238650327059) (lf 123159664394326) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136297) (lf 123709622509781) (lf 2072817)) (node (lf 85837127537679366701088780) (lf 56630687899719) (lf 139103053717661) (lf 3350935)) (node (lf 1368103) (lf 13758980237) (lf 66528037642313) (lf 3441009))) (node (node (node (lf 10671497359) (lf 123155906297886) (lf 10671497359) (lf 10671497359)) (lf 11289668611578937106450) (lf 7852433429) (lf 68727597867093)) (node (node (lf 48929945346069) (lf 136354475212896) (lf 48929945346069) (lf 48929945346069)) (lf 1116994424628641944) (lf 51133398278219) (lf 3514795)) (node (lf 1302559) (lf 1646665) (lf 6375989279) (lf 3440975)) (node (lf 3825606697) (lf 12322848423038629232654) (lf 1630362445917470762) (lf 3424633))) (node (node (node (lf 114910844559501) (lf 136351656640566) (lf 114910844559501) (lf 114910844559501)) (lf 12685058227) (lf 12617996333166656897094) (lf 66528305946681)) (node (lf 7969822190145161576584) (lf 846779546229620890) (lf 990912328639266970) (lf 3473695)) (node (lf 87971601793166) (lf 14564270217) (lf 123709622460577) (lf 3440987)) (node (lf 1342104577746755594) (lf 53331750412305) (lf 68727060930637) (lf 3506559)))) (node (node (node (node (lf 10268844169) (lf 113259898847256) (lf 10268844169) (lf 10268844169)) (lf 12684992653) (lf 8855378520966094717072) (lf 132507057856689)) (node (node (lf 15944596496403) (lf 2031736) (lf 15944596496403) (lf 15944596496403)) (lf 11437260579116744491030) (lf 53332287348761) (lf 1711436585662906428)) (node (lf 120409073901723) (lf 4228309023) (lf 123709890978005) (lf 3359031)) (node (lf 123705863938201) (lf 128657491869899) (lf 128108608643271) (lf 3408231))) (node (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (lf 16174686381) (lf 119861130461395) (lf 133605898215603)) (node (node (lf 10671562903) (lf 136353804124246) (lf 10671562903) (lf 10671562903)) (lf 11511025036863824265240) (lf 136904298930391) (lf 1974497)) (node (lf 121506840682651) (lf 1468229559387750471) (lf 9298167940976811344028) (lf 3227973)) (node (lf 12282306727) (lf 15906611405) (lf 132506789404873) (lf 3359091))) (node (node (node (lf 1695887) (lf 133051511095326) (lf 1695887) (lf 1695887)) (lf 133603213615283) (lf 14295916693) (lf 13724936103172250435636)) (node (node (lf 84628054252200188107210760) (lf 136354877866086) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 33539064487963) (lf 12765570287955625001034) (lf 3490065)) (node (lf 34636696870935) (lf 4899528713) (lf 53332555735073) (lf 3244369)) (node (lf 12416524455) (lf 936862535504150670) (lf 130307900137643) (lf 3187075))) (node (node (node (lf 114910844690577) (lf 117660227125306) (lf 114910844690577) (lf 114910844690577)) (lf 12416622741) (lf 119311441748167) (lf 1693419988130136120)) (node (lf 17044376608779) (lf 102816283967642) (lf 53332555817037) (lf 3195173)) (node (lf 18144022470681) (lf 50033081294923) (lf 1859683) (lf 3244381)) (node (lf 15772115115) (lf 62128917192721) (lf 13429788191944845393964) (lf 86871082516496))))) (node (node (node (node (node (lf 1237129) (lf 123154966773776) (lf 1237129) (lf 1237129)) (lf 3020251149) (lf 123709085573321) (lf 139104127639725)) (node (node (lf 7674638256168252850312) (lf 131953878499386) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499191) (lf 972895731106496662) (lf 16712016089)) (node (lf 50031738724379) (lf 68723570810909) (lf 68725718605901) (lf 3211559)) (node (lf 53328528793617) (lf 58829174300683) (lf 133606435250403) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 128653061865496) (lf 92919001391241) (lf 92919001391241)) (lf 11879637135) (lf 63228026200147) (lf 16174948529)) (node (node (lf 116560313417877) (lf 126457662455886) (lf 116560313417877) (lf 116560313417877)) (lf 828762948696850582) (lf 53332287332377) (lf 16980484317)) (node (lf 1286173) (lf 1679561) (lf 121510733455517) (lf 3277113)) (node (lf 1008894837821472912) (lf 6241787981) (lf 127008761233574) (lf 3359083))) (node (node (node (lf 43431850270731) (lf 138548935098396) (lf 43431850270731) (lf 43431850270731)) (lf 132503030800529) (lf 5973385299) (lf 133605831098546)) (node (node (lf 118209782161559) (lf 131956025983066) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297257) (lf 123709622493337) (lf 3227907)) (node (lf 121508719763613) (lf 14430052551) (lf 6510338127) (lf 3211591)) (node (lf 15503532199) (lf 44535523139655) (lf 136904835670185) (lf 3178869))) (node (node (node (lf 44532435656719) (lf 113261912113206) (lf 44532435656719) (lf 44532435656719)) (lf 1482805) (lf 16443416725) (lf 139104664576181)) (node (node (lf 101715631349897) (lf 136355548954736) (lf 101715631349897) (lf 101715631349897)) (lf 11584834534455804051482) (lf 121510733439179) (lf 3326235)) (node (lf 86441664369572614550798350) (lf 14027399367) (lf 12986944728738332016672) (lf 3424599)) (node (lf 12416524425) (lf 53331750412365) (lf 129207784521898) (lf 3473789)))) (node (node (node (node (lf 1368207) (lf 136349106503696) (lf 1368207) (lf 1368207)) (lf 7315365933) (lf 123709085573265) (lf 1135039063399170220)) (node (node (lf 3422724115) (lf 1753174) (lf 3422724115) (lf 3422724115)) (lf 34638307680295) (lf 118211594469526) (lf 1121530463204868280)) (node (lf 50029859659787) (lf 103916399599773) (lf 53332555767837) (lf 3309867)) (node (lf 88521357631641) (lf 120410416455883) (lf 1892455) (lf 3539297))) (node (node (node (lf 1812062219) (lf 86871887822876) (lf 1812062219) (lf 1812062219)) (lf 11812520078) (lf 12470512453668972429395) (lf 1666395641519816786)) (node (node (lf 30238650343447) (lf 136353267253326) (lf 30238650343447) (lf 30238650343447)) (lf 100617260679318) (lf 66526963769369) (lf 778303)) (node (lf 51129237069837) (lf 1630279) (lf 123709890928797) (lf 3506491)) (node (lf 1482921) (lf 14027432139) (lf 62129454243881) (lf 3309933))) (node (node (node (lf 10671497359) (lf 113260301500446) (lf 10671497359) (lf 10671497359)) (lf 63225878470707) (lf 7852466261) (lf 66528306159669)) (node (node (lf 14429905047) (lf 128657893703776) (lf 14429905047) (lf 14429905047)) (lf 833265998702641304) (lf 9150593986187843240136) (lf 3350935)) (node (lf 8117414157133615939724) (lf 15503843527) (lf 6376087583) (lf 3342667)) (node (lf 15503646887) (lf 12322848423588720623686) (lf 59930565173323) (lf 3252619))) (node (node (node (lf 82209907429036952849072140) (lf 126456051843126) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852204085) (lf 48934106587159) (lf 2039929)) (node (lf 7969714099905612644488) (lf 103916399648923) (lf 120960977617098) (lf 3359007)) (node (lf 88521357615247) (lf 14564335817) (lf 123709890896033) (lf 3211609)) (node (lf 1400875) (lf 62127843434569) (lf 62129722712109) (lf 3408255)))) (node (node (node (node (lf 1630375) (lf 100065759117336) (lf 1630375) (lf 1630375)) (lf 12685025453) (lf 123709085524113) (lf 1657386792527921200)) (node (node (lf 3422773267) (lf 1917034) (lf 3422773267) (lf 3422773267)) (lf 11437260579666835947542) (lf 48934106603545) (lf 68727329235005)) (node (lf 102815008792731) (lf 1135011022027194524) (lf 68725718556701) (lf 3162419)) (node (lf 123705863954585) (lf 119860593524939) (lf 1612345848116297766) (lf 3309923))) (node (node (node (lf 5033385995) (lf 113260167282716) (lf 5033385995) (lf 5033385995)) (lf 62125695639569) (lf 133605092925651) (lf 134706483716307)) (node (node (lf 47830836371475) (lf 126458199326806) (lf 47830836371475) (lf 47830836371475)) (lf 66524279136281) (lf 136903762043093) (lf 2072801)) (node (lf 85837127663781805736280084) (lf 56630687948871) (lf 139103053652125) (lf 3547567)) (node (lf 56628540153895) (lf 14832771277) (lf 66528037642281) (lf 3457393))) (node (node (node (lf 13892722831) (lf 126454441230366) (lf 13892722831) (lf 13892722831)) (lf 11289920815357093109778) (lf 14564368595) (lf 68727597867061)) (node (node (lf 48932092846103) (lf 138553498501216) (lf 48932092846103) (lf 48932092846103)) (lf 1116994424494424216) (lf 51133398278171) (lf 3547567)) (node (lf 18144022454287) (lf 5436416071) (lf 1843297) (lf 3457359)) (node (lf 7046832169) (lf 114912858300615) (lf 1630362445917274154) (lf 3449251))) (node (node (node (lf 97317584773257) (lf 138550679928886) (lf 97317584773257) (lf 97317584773257)) (lf 12148170901) (lf 12617996333166656897046) (lf 66527500640313)) (node (lf 7969822190145161560200) (lf 103366643826858) (lf 120410617757850) (lf 3490079)) (node (lf 87971601760398) (lf 15638012041) (lf 15101272225) (lf 3473755)) (node (lf 12550774955) (lf 62127843434513) (lf 68727060930605) (lf 3539327)))) (node (node (node (node (lf 11342585993) (lf 117657945423896) (lf 11342585993) (lf 11342585993)) (lf 15906349229) (lf 8855446076609772716176) (lf 16175177905)) (node (node (lf 10182981059645284720658) (lf 2064508) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101717107957927) (lf 66526426882121) (lf 1711436585126035516)) (node (lf 102265185861787) (lf 1432179320012849182) (lf 123709890977997) (lf 3424567)) (node (lf 123705863938193) (lf 1679437) (lf 128108608413863) (lf 3424615))) (node (node (node (lf 112161729937549) (lf 126454307012636) (lf 112161729937549) (lf 112161729937549)) (lf 11879653521) (lf 133055269994707) (lf 134156727894226)) (node (node (lf 100615985504407) (lf 138552827412566) (lf 100615985504407) (lf 100615985504407)) (lf 11511308765289616048152) (lf 123709622509721) (lf 138555110064352)) (node (lf 103914386186389) (lf 118211393167559) (lf 9298167940976811278492) (lf 3260741)) (node (lf 1384615) (lf 14832738445) (lf 132506789404841) (lf 3391859))) (node (node (node (lf 13892837519) (lf 136350046027806) (lf 13892837519) (lf 13892837519)) (lf 133603213631667) (lf 14832836821) (lf 139104933028083)) (node (node (lf 101715631349911) (lf 138553901154406) (lf 101715631349911) (lf 101715631349911)) (lf 33539064422427) (lf 104575551798932480008470554) (lf 3522833)) (node (lf 34636696870927) (lf 5973352521) (lf 53332287299617) (lf 3162451)) (node (lf 15637749927) (lf 114363102478478) (lf 129207851638955) (lf 3219847))) (node (node (node (lf 6493974569610265067656) (lf 119859250413626) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443187381) (lf 119311441748119) (lf 1693419987324829752)) (node (lf 32437673631771) (lf 1548349) (lf 68725987057755) (lf 3227941)) (node (lf 18144022470673) (lf 58829174317131) (lf 63229100089443) (lf 3342685)) (node (lf 128655344107691) (lf 101553310987325458780586000) (lf 139104396091627) (lf 102264245534736))))) (node (node (node (node (node (lf 1368201) (lf 126453501706256) (lf 1368201) (lf 1368201)) (lf 7315234859) (lf 132505178595529) (lf 1135039063399416012)) (node (node (lf 7674638256168252833928) (lf 136351925076026) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 31339772796967) (lf 118761685926038) (lf 16712016057)) (node (lf 32437673615379) (lf 68723570745373) (lf 51133398229021) (lf 3309863)) (node (lf 53328528777241) (lf 58829979607051) (lf 15705358563) (lf 3473761))) (node (node (node (lf 110511187435657) (lf 131951596797976) (lf 110511187435657) (lf 110511187435657)) (lf 96768433111182) (lf 63228026216531) (lf 1990771)) (node (node (lf 1237015) (lf 128656685744206) (lf 1237015) (lf 1237015)) (lf 101167352135846) (lf 66526426865689) (lf 16980484285)) (node (lf 33537319477275) (lf 1745097) (lf 139103053766861) (lf 3359035)) (node (lf 1008894837687255184) (lf 7315529805) (lf 1908841) (lf 3391851))) (node (node (node (lf 43432789811215) (lf 100066161770526) (lf 43432789811215) (lf 43432789811215)) (lf 1080961228892078224) (lf 6241820755) (lf 2007157)) (node (node (lf 12282224791) (lf 136354072559706) (lf 12282224791) (lf 12282224791)) (lf 136901614297241) (lf 136903762026649) (lf 3260675)) (node (lf 121506572181645) (lf 15503794375) (lf 6510338079) (lf 3342663)) (node (lf 1499303) (lf 44535523139599) (lf 1080992019110232232) (lf 3277173))) (node (node (node (lf 44533509398543) (lf 117659958689846) (lf 44533509398543) (lf 44533509398543)) (lf 3825639475) (lf 9003002018649834406036) (lf 134706483601589)) (node (node (lf 119307817394313) (lf 138554572243056) (lf 119307817394313) (lf 119307817394313)) (lf 11584834534455803985946) (lf 121510733439131) (lf 3375389)) (node (lf 86441664369572614550765582) (lf 14564270279) (lf 12986944727638820388896) (lf 3473751)) (node (lf 15637881001) (lf 62127843434573) (lf 1941613) (lf 3506557)))) (node (node (node (node (lf 1630351) (lf 138548129792016) (lf 1630351) (lf 1630351)) (lf 11879686315) (lf 132505178595473) (lf 1974385)) (node (node (lf 1812127763) (lf 1785946) (lf 1812127763) (lf 1812127763)) (lf 30239992635415) (lf 1777753) (lf 2072701)) (node (lf 50031738740763) (lf 139100906021037) (lf 68725987057741) (lf 3326251)) (node (lf 88521357631633) (lf 129206509478091) (lf 57731273482279) (lf 3162467))) (node (node (node (lf 2885804043) (lf 100066027552796) (lf 2885804043) (lf 2885804043)) (lf 11409866894) (lf 12470512451469814947858) (lf 1666395641519816754)) (node (node (lf 47830836387863) (lf 138552290541646) (lf 47830836387863) (lf 47830836387863)) (lf 1515577) (lf 66526426767385) (lf 25636356158)) (node (lf 51131384602653) (lf 47834058006599) (lf 123709890863261) (lf 3522875)) (node (lf 1482925) (lf 14832738507) (lf 66527500755017) (lf 3285391))) (node (node (node (lf 1187983) (lf 117658348077086) (lf 1187983) (lf 1187983)) (lf 63225610002451) (lf 7852499029) (lf 68727329415253)) (node (node (lf 963870386419859607) (lf 131956428636256) (lf 963870386419859607) (lf 963870386419859607)) (lf 1116994424628740264) (lf 9150593986187708924056) (lf 3449251)) (node (lf 8117414155484147122316) (lf 15503909063) (lf 6376054863) (lf 3359055)) (node (lf 3825541159) (lf 12322848423588720623630) (lf 59930564976683) (lf 3375481))) (node (node (node (lf 114910844559503) (lf 128655075131446) (lf 114910844559503) (lf 114910844559503)) (lf 7852236853) (lf 48934106488855) (lf 66528306077785)) (node (lf 7969822190145161576596) (lf 103916399583387) (lf 120960977617050) (lf 3408159)) (node (lf 87421577519247) (lf 15638077641) (lf 15101304993) (lf 3359067)) (node (lf 58827831877675) (lf 44535523123217) (lf 68726792478797) (lf 3441023)))) (node (node (node (node (lf 891803995751956616) (lf 102264782405656) (lf 891803995751956616) (lf 891803995751956616)) (lf 11879686285) (lf 132505178546321) (lf 1657386792527724592)) (node (node (lf 5570256915) (lf 1966192) (lf 5570256915) (lf 5570256915)) (lf 11437233557518980268054) (lf 53332287348809) (lf 1711436585663037532)) (node (lf 120407194837147) (lf 4228341815) (lf 105180088500219139439820828) (lf 3277107)) (node (lf 123705863954577) (lf 128656686547147) (lf 1612345848116068390) (lf 3342691))) (node (node (node (lf 5033517067) (lf 117658213859356) (lf 5033517067) (lf 5033517067)) (lf 1369121227708629008) (lf 133605361361107) (lf 134706483716275)) (node (node (lf 47832446984211) (lf 128657222615126) (lf 47832446984211) (lf 47832446984211)) (lf 66524279119897) (lf 119311441764505) (lf 2040049)) (node (lf 85837127663781805736280076) (lf 1468220762757857351) (lf 9298167940976811344076) (lf 3178821)) (node (lf 161631833489447) (lf 15906513101) (lf 13282196222757367775272) (lf 3482023))) (node (node (node (lf 1302671) (lf 128653464518686) (lf 1302671) (lf 1302671)) (lf 102816619602099) (lf 14832804051) (lf 13724918087124272185396)) (node (node (lf 48932092911641) (lf 128658296356966) (lf 48932092911641) (lf 48932092911641)) (lf 1531963) (lf 51133398212635) (lf 3383707)) (node (lf 18144022421519) (lf 5973286983) (lf 53332555800657) (lf 3490127)) (node (lf 7046897705) (lf 113813078204559) (lf 13355929156955920744490) (lf 3506553))) (node (node (node (lf 114909770817673) (lf 1523770) (lf 114909770817673) (lf 114909770817673)) (lf 16443154611) (lf 12617996333166656798742) (lf 1693419988130267224)) (node (lf 1269787) (lf 103366643826842) (lf 1810525) (lf 3522847)) (node (lf 87421510402190) (lf 8560262142083443769480) (lf 15101206689) (lf 3490139)) (node (lf 15772000427) (lf 62128917192781) (lf 68726792233005) (lf 83572547584016)))) (node (node (node (node (lf 13490069641) (lf 119856968712216) (lf 13490069641) (lf 13490069641)) (lf 15906218125) (lf 1728595) (lf 132507057660081)) (node (node (lf 99516339658901) (lf 117661569302606) (lf 99516339658901) (lf 99516339658901)) (lf 101717107957911) (lf 48934106505241) (lf 16980549869)) (node (lf 119857371906203) (lf 630857) (lf 139103322218715) (lf 3506487)) (node (lf 123705863905425) (lf 5436448843) (lf 127558852821190) (lf 3457383))) (node (node (node (lf 112161730035853) (lf 128653330300956) (lf 112161730035853) (lf 112161730035853)) (lf 16174686377) (lf 133055538430163) (lf 134156727894194)) (node (node (lf 118208171548823) (lf 123159932829786) (lf 118208171548823) (lf 118208171548823)) (lf 101717107974297) (lf 136903762043081) (lf 3162371)) (node (lf 121506572230805) (lf 127007486189767) (lf 9298154428528259072156) (lf 3293509)) (node (lf 15503532199) (lf 15906480269) (lf 136904835915977) (lf 3424627))) (node (node (node (lf 1187857) (lf 138549069316126) (lf 1187857) (lf 1187857)) (lf 102266796671155) (lf 16443449557) (lf 136905641320661)) (node (node (lf 119307817394327) (lf 131957099724906) (lf 119307817394327) (lf 119307817394327)) (lf 34638576115755) (lf 12765570287955625000986) (lf 3178773)) (node (lf 34636696838159) (lf 7047094345) (lf 12986944728738600517712) (lf 3342675)) (node (lf 12416589993) (lf 114363102445710) (lf 129758144512202) (lf 3375485))) (node (node (node (lf 7674566190327676371080) (lf 123157785346106) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685058197) (lf 119311441649815) (lf 16712114393)) (node (lf 50029859676187) (lf 68723570860085) (lf 53332555816989) (lf 3309861)) (node (lf 53328528793629) (lf 58829979623499) (lf 194620672491619) (lf 3318163)) (node (lf 1417261) (lf 123709085573325) (lf 132507057873101) (lf 1179664))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf32475c4390905 0xcaa476c3f10a8a 0xd941ee48ef86da 0x30c24548f187c2) (w 0xe3c195833d11e7 0x164c196848291eb 0x23d42ef857b0c6a 0x1a7c44a8819111a)) (q (w 0x1fac3cc48f78cc6 0x1bb63f586ec91f3 0x209a47dc4ad1045 0x23f647288cf095a) (w 0x15447fc40307b9 0x236c47d88ca9203 0x240e07b82f691f7 0x1eca482c7d50fa5))) (q (q (w 0x1864483c7d30faa 0x242e087887e9213 0x122a486c5850b3d 0x24461ef890f8016) (w 0x1232489c36f06e2 0x130419549158186 0x177c1c788f5122f 0x198c34f89150c6a)) (q (w 0x24563ea878491eb 0x16a433b49198fa6 0x247637687809237 0x1b4c48fc7f30d5d) (w 0x59c491c6f51243 0x1b5c3f486ae924b 0x1f3a494c7cf124f 0x1fac3c0492b8fd6)))) (q (q (q (w 0x24be3f587e8925b 0x24ce35789318f02 0x23e43e749358aca 0x24de2d4891b0b26) (w 0x1e0449cc7eb0e4d 0x21641fd87fa9277 0x1cfc3bf86fe927b 0x19ea49fc3230352)) (q (w 0x1b443cf49419252 0x1f3a4a1c5990f3f 0x24a448d492f925e 0x24ae495871a9253) (w 0x13b24a2c00b07c1 0x7742e449478726 0x252e21c84ec9293 0xf7c4a6c3ad11dd))) (q (q (w 0x25463f587b0929f 0x102419549538fd2 0x5d24abc40312ab 0x1b5437b49598026) (w 0xf7c1c789548def 0x1eaa4aac05107c2 0xc8c2fd873b0f9a 0x1b6e3c586da8bf7)) (q (w 0x71c4adc1fb045d 0x2426484891a92bb 0x177a4afc1c70555 0x1a7c1c984ed0c6a) (w 0x16c4ae49618d42 0x258e12e82f492bb 0x21224b2c32d07c1 0x10241ef496783f6))))) (q (q (q (q (w 0x25ae05d817492d3 0x212c40c896d80b6 0x15940bc81850316 0xd044aa87ff07f6) (w 0x246c3e986cf0f0a 0x1acc44b86471126 0xcac4b0888f0a82 0x225434f85df071e)) (q (w 0x1ac444d84990cc6 0x6c24b7c6b51122 0x16940ee897183ee 0x19944b7833f0b3e) (w 0x177c1c7832b0bc2 0x25be33188950d3e 0x25ce1fd818b0ac9 0x1e144b989550ffd))) (q (q (w 0x12b448d87d30d9e 0x23d42cf88191126 0x25bc446833d1226 0x191c2ef838f0656) (w 0x1acc44b86630d3e 0x223c2a086b11136 0x1ad4448889512c2 0x23d602a83de8d3f)) (q (w 0x8c4425805d0459 0xfec2b28619030a 0x16540d989550ffe 0x1b3c3cc87850f66) (w 0x1f3c3e9832d0dae 0x1504323891b126e 0x1aba3ccc5a90af6 0x218c42587ef0636)))) (q (q (q (w 0x1e7406280bf0d9e 0x223447b8819090e 0x1e642478499095a 0x161431a88930b52) (w 0x258444785410d3e 0x224444a88971136 0x198c35a86b30d62 0x1e6618d884a8d3f)) (q (w 0x31405f87b390c6 0x12b44468819090e 0x20623e9c48f0932 0x1264256888d11e6) (w 0x150c45848f7891e 0x43c0b249138a82 0x253e4a783e0926f 0x70c2d181e7054d))) (q (q (w 0x221c24c893492ab 0x20da4b0c87b10fe 0x22c440e84ff031a 0x15942b18499095a) (w 0x72c2d1496f82f2 0x25de20683de92eb 0x1c524bcc19702e9 0x32c0bb47158fb6)) (q (w 0x25f613e866a92f7 0x25fe32a82ff0d31 0x260633e89070c29 0x240a4c1c5e90b52) (w 0x2b40b3490385fa 0x22424c2c31b0306 0x147c44e49878336 0x25324c4c88f1122)))))) (q (q (q (q (q (w 0x1f3439d494d88aa 0x26360e485a09317 0x263e44e831110ed 0x26463f087e30f05) (w 0x5ca4c9c31105ed 0xb0c075499580ba 0x26663c58788932f 0x1d5a3aac7b70ea9)) (q (w 0x1b3c38e47578f16 0x1c7648e85628d9f 0x1dba4cdc3171091 0x26763c0876f8fd6) (w 0x1ca24cfc6d30e59 0x267c3bb49a18fc6 0x268e3b787de933f 0xf624d2c4050655))) (q (q (w 0x14744d249a78692 0x1fbe3f786ae934b 0x26a6293838d09e1 0x223248bc4b7122d) (w 0xcaa4d5c8910a86 0x26be44589ad87fe 0x26c64268551113d 0x26ce42585511119)) (q (w 0x26c42a9854f109d 0x26d612482e49363 0x1bd414c86d30e3d 0x26de3ea87648e3f) (w 0x26ee23b89b98de2 0x1f3c3b0c7eb0ec1 0x26fe36786f0937b 0x1d4a4e0c3191095)))) (q (q (q (w 0x72415649c3936e 0x149e293832a938b 0x21ac433849910e5 0x27263b08780938f) (w 0x1bd24e5c7e30fc1 0x1f7437d46d38da6 0x8aa37ac1a90e46 0x26ec0b049cd80ba)) (q (w 0x274639b8322939f 0x1b360d486cd0e01 0x21ea380c11b02ed 0x8a24e9c87f0a86) (w 0x17444549d583f6 0x27660fd85e293af 0x18fa4edc05d02ed 0x16142f049dd8cba))) (q (q (w 0x278628f84ee93bf 0x1d3a4f1c5430ac5 0x279e3c089e58fd6 0x1f8c3b849e987a2) (w 0x137c4f6c76313d7 0x27c62c2864493df 0x168a4f9c7550de5 0x1d4a4fac1bf0b7a)) (q (w 0x7242d149f78faa 0x27ee0e4822e93f3 0x1aec44d85a9112d 0x109c44c49fd8d72) (w 0x16a42cb49ff911e 0x280e2be88569403 0x15f44664a0590b6 0x282613a80a4940f))))) (q (q (q (q (w 0x10723f9c78b0fe5 0xf7c1f0836d075a 0x1b4636887b49417 0x142445f47b58c32) (w 0x1072506c83b11aa 0x1e92507c3270652 0x284e3e78a118fd6 0x184c483c9070cf9)) (q (w 0x285e1a683de942b 0xb4616981ad05a1 0x1cac169c7d50f7d 0x1efe1d683988e57) (w 0xf7a3ddc7eb0f75 0x6340b847eb8696 0xb3a50dc0bf1433 0xe5a50ec1ab035e))) (q (q (w 0x287e27784f5075e 0xdda510c34b002d 0x1f3c33e4a2383ce 0x289e1f183de944b) (w 0x28562f485a91429 0x28a6138827905ed 0x1afa3e8c9cb0fa1 0x437c8a2b8fb6)) (q (w 0x192c33d4a2d8352 0x28c6324885c945f 0x3aa3dec7e30f79 0x28c442f413d827a) (w 0x1b0435f80009463 0x1b5c3d285d48d7f 0x1e9600983de8d83 0x7f2519c6490c61)))) (q (q (q (w 0x46c2774a35841e 0x28e6203832a946f 0x5d236ac6d50e5d 0xe4c1f0472f80b2) (w 0x159c48c867c9477 0x24662d4867c8acf 0x1d3e30c89510e9d 0x8b24a8c1ed045d)) (q (w 0x7ec1154a3d802a 0x7640f08a20947f 0x241e48386189483 0x148e27685230a4d) (w 0x8aa293c7b70f51 0x8aa521c211042a 0x1f8c3d34a4583b2 0x291e21b84ec8f4f))) (q (q (w 0xf7a524c4590879 0x1f6c3ae4407880e 0x159a525c7370ebb 0x19ea2b3c3fb0b52) (w 0x1f6c3a44a4d8c8e 0x269628d89a48e93 0x1a72527c05d1365 0x1641f04a518bd2)) (q (w 0x153c44589b314a7 0x293c4454a55911a 0xf7a52bc88d0a9e 0x540ba8a598aee) (w 0x26cc4d58a570022 0x295e446854f1116 0x5da52dc2b51135 0xcaa52ec0590022))))))) (q (q (q (q (q (q (w 0x1234243833d0966 0x298619e848a94bf 0x13ac0bb4a638972 0x299e2f4861694cb) (w 0xf823eac7d50f39 0x10144d74a698692 0x14741954a6b9116 0x29be28e84ec94db)) (q (w 0x1232538c3031065 0x29d60088a73802a 0x166253bc45d0655 0x29d452b4a798afa) (w 0x29f602e83dc94f7 0x29fe006801507b5 0x5d2531ca631115 0xf842408a818aee))) (q (q (w 0x222c42589d707ba 0x10cc447854b0a9a 0x29fa541ca7b14ae 0x29fe541888b14d6) (w 0x1924542c6b51139 0x1c6c36b87cf0cf6 0x46c43b824d0526 0xcac15a851d09e2)) (q (w 0x12ec25c88191136 0x6cc356848f097a 0x212c54181c710c6 0x223c21c88990aa6) (w 0x295c53d8a7f0a96 0x295c00880150916 0x29ee00a83e08e37 0x212c2a289d71116)))) (q (q (q (w 0x1c6e38d88910a8e 0x13ba53fca5f1121 0x29ac1ef4a83875e 0x6bc1234a879116) (w 0x2a2e259848a9513 0x29d44a6c94d0915 0x4400a871b14ae 0x2a36006801507be)) (q (w 0x1c6c52b8a6514e9 0x154c4258011001a 0x2a34445854b111e 0x12cc25c832a8e37) (w 0xad4155886294af 0xd2c2464a8d855e 0x13ac08d89b3151f 0x5d41a58a589523))) (q (q (w 0x153444688911096 0x2a4444785490a82 0x5d40c881209523 0x15042a688911096) (w 0x8c41164a93911e 0x128454688931306 0x22741ef8819069a 0x15dc0ca889b112e)) (q (w 0x26ac35c86bb0d6a 0x1c6c0ba8a8f111a 0x26cc2a38a7e952b 0xe3444a8a951096) (w 0x2a4454984eb0726 0x15d4275848694ff 0x2244447888d02ea 0x15142a5854f1096))))) (q (q (q (q (w 0x29fe53f888b0aa6 0x212a548c5a51125 0x29fc2a98a9382ee 0x122c1b98a20952b) (w 0xe34219834b0656 0x22442a38a9286e7 0x29fc38d837314be 0xdce54a888b071a)) (q (w 0x29fc1b981771365 0x223c2a68a9286e7 0x293c1b9ca7f06e6 0x153402c884a949f) (w 0x122c52b838d111e 0xf5e1b983d7149e 0x22442a389d71095 0xf5e1b983c307ae))) (q (q (w 0xdca527c1ab05a9 0x222c2a9884b00ae 0x15c0ba437387ae 0x222c2a9884b07af) (w 0x122c2ba857107b2 0x275c1f0457186e6 0x2952549c88b14ff 0x212a2b8c3730ae2)) (q (w 0x15142a3888b14fe 0x15c61b985711122 0x298a52ac4570655 0x298e42589b30aa6) (w 0x15c41b9800f07b9 0x2a561b984ec94ff 0x1b5c393895105cd 0x2a3418186790f9e)))) (q (q (q (w 0x226c44e88190c92 0x1ae435a89fd032a 0x11ec21c85791132 0x3dc38d86ad152a) (w 0x20cc08d8877001e 0x212c1a78893022e 0x22342b8888f0aa6 0x1b5e53f888b0a9e)) (q (w 0x1b5c393c51b14d9 0x222c2a7888d068a 0x1b5e447857114fe 0x192453fc6b91135) (w 0x298c2b78170951b 0x223c28d851d0656 0x223c36b84f10dae 0x29f442546d786e6))) (q (q (w 0x1b5c2a5854d1116 0x128433d437386e6 0xdcc0078a808daf 0x10cc52f4a638ae2) (w 0x223c4458a6b07fe 0x212c4d9854d0aa6 0x222a1b9c37314c6 0x15c444885450696)) (q (w 0x212a1b9c3731356 0x22442a385718192 0x15f444a4a5f86e6 0x5ca54ac89314c7) (w 0xe341ed4a978ade 0x12e42598a57135e 0x222c00580130906 0xdcc064884b0aa6)))))) (q (q (q (q (q (w 0x15dc0b949af94be 0x2c2a98a869533 0x120421980c91096 0x26be1b98a5f135e) (w 0x15c252fc6b91121 0xdcc4d7888f0a9a 0x26be509867c8ae3 0x168c2bd85a70ba2)) (q (w 0x17a450a88930b4a 0x226c44e84a1056a 0x102c44b86b90d6a 0x26ac38d83df07c6) (w 0x20641c9889506f2 0x222c06388630176 0x223c009816f0a9e 0x15c44d9888d0a92))) (q (q (w 0x149c2ea416f86e6 0x26ac54c83de8e37 0x222c00989d702de 0x15c44d9888d0a9e) (w 0x4c549416f86e6 0x26cc446854f02de 0x26b20b7c3730ae2 0x28ac39b4373880a)) (q (w 0xab22b8c3230002 0x97417d473784ba 0x14ec194853c9357 0x14f61fd85648a77) (w 0x121a3dcc78b0f71 0x245c47949ad8872 0x284e231863c9367 0x13d250ac39307b1)))) (q (q (q (w 0x2bc0b14a2b9506 0x9743224a838aa2 0x2a4e3f186ee950f 0x158254cc6491281) (w 0x27ac3f64a9b9266 0x2a7e35784db153b 0x15c2550c54109fa 0x168a551c37b0706)) (q (w 0x13b2552c36f06ca 0x18e43344aa7872e 0x46c17b4aa984ee 0x176417086329557) (w 0x2abe2f485d0955b 0x2ac623b89c90ac9 0x2ace087831902c5 0x2acc3b8ca930ee1))) (q (q (w 0x1d6a549c10f09c2 0xff61fe83231316 0x1d6e21484210ae1 0x262e26484c50655) (w 0x2ad61c080ff09c1 0x136c3d487b70ee9 0x15923d4c3810bb2 0x11c1f98165123a)) (q (w 0xc6407e81628f6f 0x235435888d2956f 0xcac21983949573 0x21c00180829577) (w 0x2afe1a4848c957b 0x8ba560c4fd09c1 0x1ad418a4a45948a 0x137c4ce85609587))))) (q (q (q (q (w 0x24864908776958b 0xe2436587330e99 0x180c2ef4ac78002 0x64c0ba4ac9871e) (w 0x1ee63dc87889597 0x5da566c25d0c7d 0xfe43094acf818e 0x45c0b945ab8b56)) (q (w 0x1d9448a856095a3 0x11d44dc81668ecb 0x2b4e1f88612922b 0xc6c05c89bb02c5) (w 0x2b562de85a09377 0x158256bc3eb0ac9 0x1fcc3b44ad9895a 0x2b6e23b87f38d5e))) (q (q (w 0x1aba56ec9231565 0x144c54d4adf8fda 0x70416182aa95c3 0x2b9627e8a9a95c7) (w 0x1abc3f087e30fd9 0xc8a3f6c6970fc3 0x1f7c34c47418e82 0x7160e28ad495cf)) (q (w 0x168256ac1b10c1a 0x2bae2cf8ae9802a 0x10723f8c7f10d5d 0x24b42af4aed8d6e) (w 0x1e2c3b447e98fd2 0x2e418d8ada8ed3 0xba436a87f4925b 0x1f7c34b4adb8d5e)))) (q (q (q (w 0x1c8639a872095df 0x2bc635782950fea 0x121a579c0b1056a 0xf6257ac4830026) (w 0x15e257bc3dd001e 0x1f9c34e4af9833e 0xb923c4c7890f16 0x4c0bb47e78606)) (q (w 0x2bf62058af695f7 0xaaa57fc48f15e9 0x2c0e00a8b018026 0x2baa582c0110551) (w 0x26742b14b078b82 0x2c2e05c81629613 0x5d24a9c9530d5d 0x16a42c94b0d809a))) (q (q (w 0x2c460ef82aa961f 0x2c4e3c289b708e9 0x18fa58ac1c30b41 0xc8a58bc66104b2) (w 0xd342d2473b8e76 0x167c4a485a49633 0x1ca43f18ade9293 0xbda3f1c2e70e53)) (q (w 0xb1c1554b1b8502 0x2c7e00d807e963b 0xcac1b9838f15ed 0x29be1c88a6e9643) (w 0x164a591c1dd0b8d 0x43c2704b258af6 0x2ca605f84ce964f 0x1aba39fc73f0645)))))))) (q (q (q (q (q (q (q (w 0x24bc33e4b2b8a9a 0x24be18d82b51656 0x19aa596c57b0c79 0x2cbe31e864504ee) (w 0x2bd2598c20b0bf5 0x1fa43574b338976 0x2cd60648b0c8fd3 0x158a59bc0150e6d)) (q (w 0xc8a59cc3cf13ce 0x27a42b24a4b9496 0x1dde3c5877693d3 0x119a59dc0b90529) (w 0x12cc57a44678142 0x5c40058172967b 0x25b25a0c115167f 0xe542ef496d831a))) (q (q (w 0x1ca639482e49687 0x2bd23cec9f70f39 0x24c42b149f788ba 0x137a498c4fd1656) (w 0x2a7426f4b2b81ee 0xcd41e64a9d8d5e 0x2d1e19a88ec968b 0x5925a4c3490905)) (q (w 0xcb41e84b4b808e 0x26162a38984969b 0x2b8a559c54d1565 0x15045604ae38182) (w 0x2c2e18d8b0a9583 0x2ac2489c91312dd 0x154c3db496f8a86 0x2ac62a08ae48f6f)))) (q (q (q (w 0x24c2562c5411589 0x1b2400049318a8e 0x1b2e36580008d93 0x2361c6c30001) (w 0x1b1c00046c58d8a 0x1b1e37c81a88003 0x6a237cc6fb0351 0x1bfc0d446fb8dfa)) (q (w 0xc76398831c8353 0xc8a37ec7390645 0x1fd435743238e7a 0x1ba63c586e88d5f) (w 0x1b8236ec7350db9 0x1cd437546e18e6a 0x1bfe3ed878e8dd7 0x1c0a398c7db0e85))) (q (q (w 0x1f6c38547038fb6 0xc763ed831c8e17 0x1be2361c7dd0d85 0x1f7437e46f98fba) (w 0x1cd63e687908dfb 0x1bea362c7cd0d89 0x1f3439d46fb8f9a 0x1cee3d787928e73)) (q (w 0xc8a000c7af0001 0x1dfc36443238f5e 0x1cf63bf873e8d93 0x1c22372c7330dc9) (w 0x1ccc38747098e66 0x1b2e39986ca8e1f 0x2c2a399c4591551 0x1534549473f8aa2))))) (q (q (q (q (w 0x1dfe0c287b68e87 0x25823c5c5511259 0x1a44309478f93a6 0x1274249873c8f23) (w 0x11e40ac83d28f27 0x27ac4db875509c6 0x1ebe56f87ef0fe2 0x2d123dbc34f0875)) (q (w 0x27ac3a847cd8702 0x1f7608287e68fb7 0x24fa3f3c35d127d 0x137a3fac5af0b62) (w 0x185a481c69b1206 0xb742ea492d92a6 0x274e02c83de92c3 0x11d2549c6c90e31))) (q (q (w 0x2bda554c67b137a 0x107c3214ae5871a 0x284e22b8a128c87 0x116631f84590c89) (w 0x27ce1e989f302c9 0x1382585c34d07c1 0x1424082869d1346 0xcbc2b84b458606)) (q (w 0x2cb620f8b2c969f 0x2d4615581e70b91 0x19025a9c6cb0ebd 0x17a44964b55883e) (w 0x247c3698162925b 0x2d663ed84da96af 0x2d6e26f89ed08e9 0x2d763e1877709bd)))) (q (q (q (w 0x137a554c0b11551 0x18a634d87dd0c52 0x17945afc2130c19 0x11d25b1c5df16c3) (w 0x179c3094b658162 0x2aa615a8aa896cf 0x1e825b4c32f1545 0x60448a47a18e7a)) (q (w 0x1eb248ac4a1015e 0x1eb610685f90e7a 0x273e19a8047139d 0x2a045b5c01307c1) (w 0x2db60c08a829503 0x5d25b7c0c902e9 0x17cc49f4b71818e 0x254c3094b738bea))) (q (q (w 0x2dd62f4861292a7 0x1d1e36587470671 0x2dde1bc80f709e1 0x121a5b1c39316c5) (w 0x4143144b79883e 0x142426f46298a12 0x28c0a84b7b81fe 0x2df6007848c8147)) (q (w 0x136a5bfca4b085d 0xe0454f4b818702 0x1fa61f887e8953f 0xcaa5c1c0bf090d) (w 0x136a5c2c5330a6a 0x74c33c4b87883e 0x1a5a5c4c5b50c32 0x107c2414b8b8bd2)))))) (q (q (q (q (q (w 0x2e3647684db065a 0x167a5c7c43f0905 0x2fc2454b918686 0xcee19d83cc9727) (w 0x2cba479c34f11e5 0x16142ef4b958b0a 0x19f41368658972f 0x198c21a863c8cb3)) (q (w 0x196632c86769733 0xf325cdc0c50915 0x1b2a5cec3a50742 0x2e7e1e883cd0062) (w 0x11cc23b80930861 0x10c45cf875e9743 0x2e8e23984770126 0x94a5d2c3b1072d))) (q (q (w 0x1340b942898512 0x1ce43bd8518974f 0x17fc1c885de8a33 0xf34018838a8ef7) (w 0xecc03f4ba987a2 0x2eb61a7848a9757 0x184c30c83ab1661 0xe842e84baf8b52)) (q (w 0x10e457a4bb18756 0x1e8e36687a29767 0x15825dac3430905 0x2e2a4c8c69b1322) (w 0x940f54bb78c92 0x16941b485a09773 0x190435482f69777 0x2c4e58985608d53)))) (q (q (q (w 0x19aa5dec11905ed 0xebc5a14bbf8502 0x9825e0c585172e 0x2f0e17d82f904e6) (w 0xa5238ec71d02c5 0x96c31f4bc58492 0x10f45374bc78cca 0x3dc4da4bc98652)) (q (w 0x2e1a4dac4ef0c82 0xcd42394b8786f2 0x2f361b785789797 0xf9c5e7c5f30c25) (w 0xc9c1a18b8e97a3 0x2f560538b7897a7 0x13c25ebc37909e1 0x9741534bd9872e))) (q (q (w 0x14a4292832a97b7 0x17941dd8b5e8a53 0x3245d64b5f8bbe 0x2f7e064848a97bb) (w 0x24cc2b14be1868a 0x2ea43a489d097c7 0x1e863d085b697cb 0x158a5f3c18f174d)) (q (w 0x1e2628983030f12 0xab4155827104c5 0x2fae06381cd17d3 0x5dc24580411699) (w 0x2fb620f84ec969b 0x2fbe21580b508f1 0x2fc625f84b50655 0x2eb22dfc5bf1721))))) (q (q (q (q (w 0x12442af4b91819a 0x131c1954bf38a16 0xed447744cb8996 0x10f427648ef88ba) (w 0x2fde13082f497eb 0x2fe60c180af12dd 0x2ea402486cb0e99 0x2fee19a8bef07a2)) (q (w 0x2ff6363870b03e5 0x2ffe3f782d30c59 0x3ca600c5a70b3d 0x26742704c03804a) (w 0x109c5e54c058ac2 0x301e07b81709797 0x15c23f9c7f31795 0x1dbc5c64c098a06))) (q (q (w 0x2b40b14b8d93ca 0x30361da832a9817 0x2dd2607c25d05ed 0x96c3204c1187e2) (w 0xe403e4c138cc2 0x305e21d863c982b 0x2fd2314c3030c51 0x30665b18b5f0652)) (q (w 0x251a60dc3490b3d 0x1be43884c1d88aa 0x24461a589108e23 0xe264e887490711) (w 0x18b431982690cb5 0x2d9624d8b648e93 0x307e1fd81890ac5 0x3c260cc3931831)))) (q (q (q (w 0x185a610c0130012 0x14a427847b98f72 0xce619c84729847 0x3096193833d171d) (w 0x1aaa60ec45d1839 0xe4c57b4c278e66 0x30ae324869a9853 0xcde37e8745066d)) (q (w 0x14e23a2c0c3090d 0x6d42ca4c2d864e 0x2e40b345b18b62 0x30c61bc83dc985f) (w 0xd041ef4c3380a2 0x1cf43e48656986b 0x30de2d385a28caf 0x30e6137844d0cad))) (q (q (w 0x10d461dc65f0c79 0x1a7461c8696987b 0x23fe1c788fe9873 0x2aca200c4011471) (w 0xdc42664a398172 0x3106139825e987f 0x94a52ac3af14a9 0x1cf43e447178e2e)) (q (w 0x310e24c85648f93 0x2c62622c1f10bb1 0xd342d14c47839a 0x312e22a843e9893) (w 0x25223f5c0510fd5 0x1f0a626c59f06e2 0x4424547c38ed2 0x6de2d681b6989f))))))) (q (q (q (q (q (q (w 0x2e4a628c42708e9 0x109c2394b93922e 0x31562d4861898a7 0x2aa632484271551) (w 0x315e26d89ed08f1 0x1f3262cc33d11d5 0x1e2262dc38116b2 0x1ee429e478987f6)) (q (w 0x16a448447b987f6 0xdc40f185c89213 0x19543298b7298bb 0x31861d9803c98bf) (w 0x2522631c10509bd 0x72c2c34c658b0a 0x2c2a633c1fb045a 0xd2c2454c698726))) (q (q (w 0x17a42f1886e98d7 0x12f42454c6d8bce 0x31c60fd886e98df 0x8b2639c1fb05f5) (w 0xc0c34e4c758022 0x122c22a894e98ef 0x31b263cca8f0696 0x2dca636c5e918e2)) (q (w 0x21b22d9c5b30b6a 0x42c36549199232 0x9b434d4c71820e 0x158c4ce84dc98f7) (w 0x14bc296832a89bb 0x24061c7890098fb 0x31fe17c827305f5 0xbe2640c6490c59)))) (q (q (q (w 0x13fc5624c838232 0x321e2bd8c00990b 0x117e22f84550c79 0x8aa644c04f0459) (w 0x7ec17c4c8b8482 0x323e2c2845e991b 0x27ba648c4550875 0x2b1a4f7cc53084e)) (q (w 0x541174ac78062 0x29b622e8a6c9927 0x28d61168a35045d 0x168264ac2410459) (w 0x6440b94c97837e 0x1d845124c99822a 0x15844ce84da9937 0x138c4f68472993b))) (q (q (w 0x17841d8839493db 0x279c1e74c9f8bca 0x1f263e4865893cf 0x2d82650c00900fd) (w 0xcaa5b0cb970b0a 0x16146478aeb06e2 0x96c330863e9947 0x5d4007848a994b)) (q (w 0x2cb65968aae994f 0xf2654c1bf0451 0x86e0a4814b0436 0x32ae07f854d02c9) (w 0xf6a656c33f0655 0x1692657c34b00a2 0x191c3464cb18366 0x32d622e84ee9967))))) (q (q (q (q (w 0xcaa65bcaaf11a9 0x121c1b38a2b196a 0x9cc18a4a2b891a 0x122a65cc215196b) (w 0x115c6064cbb9896 0xd961b284f509e2 0x191431e827704bd 0x1efe3df83de981b)) (q (w 0x25341ef4cbd94a6 0xd2c5478a53129b 0x33062f88698997f 0x1912661c4390c89) (w 0x331621c863d04ee 0x10e4662825f0c89 0x331e0e482aa998b 0x32fa664c05d159d))) (q (q (w 0x1f0265fc05d0192 0x115424547b58f6a 0x16923e0c34b151e 0xd941ee4ccb8692) (w 0xd0c195436587c2 0x1cae3958630999b 0x333e1bc85e70bc5 0x18c2668c3b50839)) (q (w 0x9341494cd38f7a 0x29a44a68abe99ab 0x11ec4a7494d8692 0xd242d14a6988aa) (w 0x336610e860c99af 0x336e006800f0b49 0x169266ec2491465 0xf8c6184cdf8026)))) (q (q (q (w 0x338606382aa9863 0x10f23e8c7d10d31 0xd042034ce388ae 0x33962dc85a0880f) (w 0x339e11782f10559 0x2b32674c57d0c5d 0xec42f24ceb8cba 0xcd41e84ced8bc2)) (q (w 0x33c61fa861899df 0x279e1f889e70ac9 0x1ffa679c0b908e9 0x33d6448884b030a) (w 0x158267bc11502e1 0x18042f04cf98a26 0x33ee1f883ce8c03 0x33b42f284eb0729))) (q (q (w 0x336417c4cfd85e2 0x33f466ccced0bc2 0x33f6358863f0c7a 0x1ab427f8b0909c1) (w 0x7cc364870c9613 0x33fe05d83d68e1b 0x2b124cdc99b108d 0x341144d018932)) (q (w 0x2c22682c22b1a07 0x7d46824d078702 0x342e22b843e9a13 0x1bfc2c144e789ce) (w 0x1f463e886789a1b 0x298a687c1f50361 0x162410c862f0bc2 0x19e43e787bb1a0a)))))) (q (q (q (q (q (w 0x6c4124858d0b52 0x343c17a825d1132 0x18bc2d387b494c7 0x222c2bd85a307ea) (w 0x16c66d800f0ffe 0x341411782310472 0xabc3daca631126 0xa7412482c71136)) (q (w 0xbd412e88990362 0x21dc15f82c31a1e 0x279a531c7b31382 0x224467a83790fa6) (w 0x162c35a84e713b2 0x16c66d86ab1116 0x8bc10c82390082 0x97417c86ad1a0a))) (q (q (w 0x270443b82f5053a 0x1f4c2b349e78f66 0x13dc273889119ea 0x8e435587ff0d6a) (w 0x279c44982290432 0xa740d88a630c8e 0xabc17a82f904ba 0xb0c68782c71136)) (q (w 0x270443b87b3057e 0x279e11d8d0489cf 0x343c18784e7112e 0xb0c0d889c110ee) (w 0x225a273c7b3057e 0x226432489e70f6a 0xbd4124825d053a 0x343c163889b055e)))) (q (q (q (w 0xb0c0d889c110ee 0x139c44e87b3057e 0x71c06082ac89cf 0x17a42d487d08f6b) (w 0x18fc22c897c8fa3 0x279e10a8d0492fb 0x21dc68781b109ce 0x27043d982bf0586)) (q (w 0x298e02b822c89cf 0x343c688c057045d 0x218c18b88771a27 0x77c53184e69a2b) (w 0x6c24780ec9a2f 0x225c12389830326 0x139a68cc0bb0462 0xfcc5844d1b92d6))) (q (q (w 0x190c44c4d1d8702 0x223424c89ef158a 0xcb468e888b1442 0x6540728891002e) (w 0x20cc2848d1b02f2 0x3dc08d8115111e 0x9f42e585870d5a 0x346412087ff0176)) (q (w 0x224c0d7827b1136 0x9c4164822d055e 0x21dc2738d171a2a 0x2ec0bb8863062e) (w 0x190e273805709ce 0xab268ac6bb1121 0x8ec5314d17817a 0x346e02b81769a33))))) (q (q (q (q (w 0x14245ae4d1f817a 0x226444788330c62 0x1ab439b811b022a 0x17a45774b5d81ee) (w 0x13f426f88970ede 0x2fa421c888f1a32 0x22345c1841f16ba 0x2f4356848f0932)) (q (w 0x6345384aef81ee 0x15c44b81750fa2 0x33a444c47d19a32 0x1eec3e888770e6e) (w 0x2f4577867b0f9e 0x1e243ff47d19a3e 0x5e40c681931066 0x15c44b81750bd2))) (q (q (w 0x226439b88771a32 0x2f435687d10c92 0x2e0c07481748f13 0x5d40ca88908fa3) (w 0x345c12480570f12 0xb0c05e81b11136 0xabc32182bf058e 0x222a321c89309ce)) (q (w 0x22444478cbd1a3a 0x3dc08d88330ffe 0x5e40c68193032a 0x15c2e58cff02ee) (w 0x5443b87898176 0x190c2738863062e 0x3472321c643038e 0xa741674aef8312)))) (q (q (q (w 0x190a5aec1db04e2 0xe0459c4ce98396 0x5a59cc6ad07e6 0x222c4eb8d17869a) (w 0x223c08d8a349a3f 0x5dc2e580f71a3a 0x5e40c987ff1a3e 0x654448818d1066)) (q (w 0x139c06e80e500ae 0x139a06ecce90c86 0x3744b580e580ae 0x16142d240dd89ce) (w 0x224c19a888c8c87 0x33a62c285a092d7 0x39627380e502ed 0x6c418b82bf10c5))) (q (q (w 0x7dc0ef8d1d90ee 0x347e117822d03f6 0xc5c13c82f510ed 0x8840e38863059e) (w 0x3472690cb5d03b6 0x137268ec1fb03ee 0x2234448847107f6 0x33fc53a8179032a)) (q (w 0x1c843cf82970b32 0x142427087790eea 0x223c41982490c76 0xbd42bd858906f2) (w 0x17842f1811b022a 0x86443b88970ffe 0xc5c521823b0472 0xb1c16488630362))))))))) (q (q (q (q (q (q (q (q (w 0x3dc15786ad1a42 0x3940e588930366 0x76c68e822b09ce 0x15c06e88951a3e) (w 0x37627380bb09ce 0xb3c072c27905e9 0xc5c43b86b116ba 0x347406e889d10c6)) (q (w 0x347c0e38d1f03b6 0x13763598896852f 0x34760ef81db0451 0xa5e2738057052d) (w 0x344a68fc1931619 0xb0c15f84e7053a 0x13fc0bc85669a27 0x20cc0ba88f70ffe))) (q (q (w 0x3400a8d1f111e 0x72c08d81151126 0x225c68982ad05ee 0xabc35a86b31122) (w 0xb1c44d84e7017a 0x6c406e889d061e 0x16922b3c2bf0586 0x8d40d448f7865a)) (q (w 0xfec1d186190e7a 0xb7c3ff85d30bb2 0x107c1eb86330326 0x1f4c25484a30c9a) (w 0x1ec43e7867d0cf2 0x1e6c47c87a70f7a 0x8d62d4857d0b2a 0xcb424c848b1119)))) (q (q (q (w 0x26641fd85970aca 0x1f3c3eb87ff11f2 0x19e40bc819301d2 0x226431f864707ae) (w 0x224c2c385a9046a 0x1ab415681b30392 0x2f414b8895055e 0x7fc163889b09ce)) (q (w 0x224415f82c30362 0x227435988970d6a 0x15c51a41ff81ba 0x139c14b81ff053a) (w 0x34020ffc56710ee 0x250c3ba4235884e 0x8b40ef8d0e85bf 0xc3c5fb4567845e))) (q (q (w 0x76c35882ce8c9b 0x543c4479b8ace 0x1f4e22b843a8f13 0x8b468f86b3048d) (w 0x6b40d780bb0f12 0x225427380570f36 0x218c18b8877052e 0x37606e889d03fe)) (q (w 0x7fe17b827104c1 0x28d2011c02301d9 0x2ce214bc22f03ee 0x18142f044e789fe) (w 0x7d452182f88f13 0x39613880e48f37 0x1f5e0ef81db044d 0x2ce61f983fb1151))))) (q (q (q (q (w 0x211627e84ff1089 0x5d2680c1c7045d 0x2f43e84d13832a 0x34860e38a628fa3) (w 0x27a2691c5091509 0x22724f4c6ad07e6 0xab2692c89b0d62 0x37416a81c704e2)) (q (w 0x77c0ed8a629a4f 0x298c0658d2694c7 0x15c14b81b09a53 0x298c69482c1038e) (w 0x34a618b886294c7 0xe041e64d2b90ee 0x34ae5318d2a9a5b 0x32ea5b7c05716dd))) (q (q (w 0x341a697ca75002a 0x20cc445889507e2 0x1adc4488897111e 0x3940fd80f70d72) (w 0x45408d8179197e 0x34ac02b80c902ee 0xb4606e82d116de 0xb340ef81db0459)) (q (w 0xb3602b80dd05a2 0x5dc16681c719cd 0xb3669580570192 0x46c168c0c91a35) (w 0x34ae0e382ac9a0f 0x2b12698c11505a1 0x79c16a4d3389fa 0x3c65d8b7c9a6b)))) (q (q (q (w 0x1ab45ac83d29977 0x20e428988c896b3 0x1ab45544d37908a 0x1ab45ad4aa98942) (w 0x34e619a886496b7 0x21b23b2c76518a1 0x33fc40c4d3b8afa 0xe0c1bd875a9a7b)) (q (w 0x350618582f49a7f 0x139a6a1cd3d0f65 0x7ec64f44e78312 0x29fe2508a7e993f) (w 0x191444c4d459a86 0x2d6c628841f1a8f 0x35144484d498d5a 0x17642bd8d490936))) (q (q (w 0x1dd43b98527136e 0x3dc6a186ad09c2 0xe0411782f103da 0x227435a88909a8b) (w 0x222c6a2850909fe 0x5d40098011197a 0x223c6a180b10b96 0x218c5b7888d0236)) (q (w 0x351600881749a87 0x20cc6a1889512b6 0x350e59f8b4100ae 0x2d526a4c01112b5) (w 0x190444c4b558c8e 0x353635d88969a97 0x215a506cd371419 0x350c3d94d378bd2)))))) (q (q (q (q (q (w 0x353e0e5822c9a87 0x6f46444d5199b6 0x35560fa81b11aa7 0x35566aa804f0455) (w 0x6f46abc04f044d 0x10541954d59847a 0x2c63a4d5b8822 0x357610981b098eb)) (q (w 0x8fc6afc23b0361 0x9ac1d287e69ac3 0x1a5c309820903a6 0x158a3f3c6150d32) (w 0x7f468e4d6387e2 0x16a430a4d658356 0x11cc4e183cc9acf 0x320e1888c829ad3))) (q (q (w 0xa2613380910511 0x21426b5c2d30c65 0xe042704d6d8702 0x35c620b832a9adf) (w 0x254a6b9c11909dd 0xdc42e449538bd2 0x2142345c68b03ce 0x79c1554d7589fa)) (q (w 0x97c3598b509aef 0x1edc5978c170cca 0x4c00a83950652 0xd341a3834f15d6) (w 0x35dc4b84b518b0a 0x10dc31e866704be 0x2bac5a883910656 0x16141a380150026)))) (q (q (q (w 0x25c416b896692e3 0xcac1c8843a92cf 0x11641a7834712e3 0x259e2c289670c8a) (w 0x2bac0d586010b91 0x18f4333866315aa 0xd1c19585e1086e 0xe542c2896719da)) (q (w 0xd342c2896719da 0x10ec3018b2e8c03 0x8b24b3c5850656 0x336c5cb8b610c36) (w 0x1f2230dc5850652 0x1f3c30983ed07ce 0x11cc3b387610da2 0x116c07888130942))) (q (q (w 0x172431e81e7083e 0x1a3c2fe866310b2 0x259c2218c8f0c36 0x169c2ce80090026) (w 0x152c1a7884f15d6 0xcb42c2862710a2 0x179c42e834d109a 0x2b522fec601172e)) (q (w 0x10dc31e86670cc6 0x127439c461b8652 0x2ea4239874b0926 0x184c3d889e50ec2) (w 0x107c04087fb07ea 0x21642e48b2f03c6 0x1dec1df83b70c06 0x2430d832b073a))))) (q (q (q (q (w 0x26c457585a719b6 0x213419685cb109e 0x84c2f3885d069a 0x161430085e5172e) (w 0xd1c1a785fd09a2 0x2e5c2e08d5c8bcb 0xcac4b88aeb19da 0x197c2c2834f068e)) (q (w 0x2ba22fec5e50cc2 0x17942c281b10b82 0x4c155825e8c03 0x7e4575859d0d06) (w 0x197c1958ced0c02 0x161432285e50cc2 0x204a1a3c5fd068e 0x214c078876916ca))) (q (q (w 0x266c35c8685123e 0x9641388275108e 0x18f420f863f194a 0x1a1c155459d8b0a) (w 0x2bac31f825f0bfb 0x7e467e46018b0a 0x16e42ce81b10c02 0x240098aeb0b82)) (q (w 0xd3c42789b1002a 0x17941a68585068e 0x16760e585a4868f 0xf721a3c3470b0a) (w 0x1541ee45e58726 0x1fc2301c40d0c03 0x315a30dc57d1286 0x128440a4667884e)))) (q (q (q (w 0xdbc2e4468390e6 0x31c0e3801686df 0x1284410473980ae 0x126c469474b8932) (w 0x2072414c74b1052 0x98a4a1c8b3095a 0x22ea13bc2770c72 0x238a45dc8291286)) (q (w 0x126c44f49438702 0x9dc15449679036 0x126c4124277890e 0xda45914971919a) (w 0xaac13b81c90d1a 0xb3435b80cb0916 0x12b424d889b111a 0x9de24788191122))) (q (q (w 0x22340658a6312bd 0x1ae440c889b0942 0xc6416b884b04ee 0x2f44af42779a52) (w 0xc5c13b80dd10c6 0xc5e24c884e84ef 0x9de18c82771095 0x266e01080c301e5)) (q (w 0x109c62887c30c65 0x78c0ee822c9363 0xc941cc88f094c7 0x2ba60bd8c0a95ab) (w 0xe042be82df09c5 0xcbc3d042df8d5a 0x21c41f888648f43 0x2c8e0f685e295d7))))))) (q (q (q (q (q (q (w 0x133a5a8c09f01e9 0x2d42605c461013e 0x29b2647c4cb0592 0x11f464844b98972) (w 0x33f64eb87b294db 0x33ca593c54d164d 0x15246284cf38aa2 0x357605d8d1e98a3)) (q (w 0x2ad26bbc0cd1a55 0x152c3e64ab58a96 0x2dee2a68b7a8f9b 0x2fca5a5c5531695) (w 0x153449b4bf38a86 0x2f2e2a58bca926f 0x30ba5f7c55117dd 0x126c5fc4c2f8aa2))) (q (q (w 0x1fce2a587f297f3 0x1ea23d0c3350f41 0x154448a47a98a96 0x27b62a489ec922b) (w 0x35a262bc54918ad 0x153c4e74d698a9e 0x1ebe2a987ae939f 0x1eca5fdc55317f5)) (q (w 0x150c5b24d7980ae 0xc6618c893696cb 0x309249bc54918a5 0xc6c61744bf897e) (w 0x30be2a28cfa984b 0x1fa2629c5451ac5 0x152c54f47e98a8a 0x27be2a489ee953f)))) (q (q (q (w 0x32f262dc54f18b5 0x15243334cbd80ba 0x33ee109860a8ccf 0x358e36286d90095) (w 0x18fa6bdc4e90731 0x2df2335c4590cd6 0x71c5f44d7d8016 0x360600985a29aff)) (q (w 0x13ba6c1c4271909 0x15f42ca4d8589ee 0x36261c983649b0f 0x362e45783f3101d) (w 0x1fe63fc83f31069 0x84e114821303f9 0x8b25a2c3811689 0x160a6c6c0410366))) (q (q (w 0x71c1164d8f8f2e 0x34a469089c09b23 0x22bc19a88dc9a43 0x365600582aa9b27) (w 0x365e44e85e90ba5 0x17220c3c1871065 0x27e26ccc5a11776 0x11da6cdc5a7065a)) (q (w 0x1ab419a85a91936 0x1be439182ba9937 0x23742d488e88577 0x1c8e31d85888df3) (w 0x16da6cec0bd02e1 0x71c67045b78f46 0x301627f8c048f47 0x367e4e087a31a51))))) (q (q (q (q (w 0x270469480c71a4d 0x6c46cf8d278582 0x34a43ff823d0472 0x28d26d0c3fb1a42) (w 0x368e09081c70726 0x368a6d2c6b905a9 0x31c0ba89db0322 0x222c448805d14fa)) (q (w 0x34a416b87ff07ea 0x2dc26d1cda107c6 0x368c0298891032e 0x228a6d0cda11a52) (w 0x25e26d1c80507ea 0x16c3d24da780a6 0x36866d089c08f4b 0x36a62f08ced0c19))) (q (q (w 0x36ae0e380c70549 0x34841188277120d 0x71c14b42779b42 0x270402b8d2905ae) (w 0x77c69482c10362 0x241e6cf889b1a42 0x234445f8c511165 0x36b61c084e29b43)) (q (w 0x16a415681c91125 0x77c16a827704e2 0x34a46cf82af01ba 0x31c483866d1a42) (w 0x338213bc9c11a52 0x8ec0d88d291a4e 0x348413b8897047e 0x241e1c085d884ef)))) (q (q (q (w 0xaa2602c6ad1809 0x1acc44e4d21859a 0x34a40e382769a4f 0x7ec68242779382) (w 0x24fe15c893e9383 0x25f2694c0c50551 0x14bc52b497d84ba 0x36be12b81b09b3f)) (q (w 0x219a6d8c64910e5 0x16a433c46838d06 0x2c2e02d8b0a9b67 0x18f2388c711046d) (w 0x3e43654db58872 0x46427840f981f6 0x307e3568c1e81f7 0xbec17c830d1b5d))) (q (q (w 0x36e6027822e9b6f 0x2c1612e8b0517b5 0x440e08daf0551 0x36f602d822e9b77) (w 0x1eca6dfcc750559 0x1ab456c4dc1838e 0x12341b38a768d5b 0x12846284a77890e)) (q (w 0x161c1a785a29b87 0x36560068d949b8b 0x29123e1c7c30c61 0x1ef43174dc79b2a) (w 0x36a410c85e09b93 0x372e1bc84f49b53 0x36126e6c1c9054d 0x1f846154dcf883e)))))) (q (q (q (q (q (w 0x137c5aa869a9ba3 0x249c3bb87df16ab 0x16a42ca4dd3923e 0x375e06682aa9bab) (w 0x2e8a6ecc3351099 0xd1c42b4ba3866a 0x127433b434790b6 0xa526edcb730b66)) (q (w 0x34740d84ddd849a 0xb140d84d1d81ca 0xc2c17b4ddf8582 0x2c6e58d8acc9bc3) (w 0x378e48f875707a5 0x3dc20f872b05d1 0x1cae13b84f109da 0x20e26f2c1bb0555))) (q (q (w 0x15f44604de781fa 0x228c1c088be9bd3 0x379e0878de69bd7 0x207605c80ad1039) (w 0x20b266ac27719a9 0x20c26f6c105021e 0x2bc4334def81fe 0x2ad240ac81d102a)) (q (w 0x60c402481d93d6 0x12b42af48678302 0x28ae21c8a2a956b 0xda61b4837111d5) (w 0x1fc24f9c55313e5 0x2e414c4df184ee 0x37d607e8ae89be7 0x1e22394c2770e51)))) (q (q (q (w 0x1a0456641f983f2 0x29d44ad468192fa 0x36a23c4c4391afa 0x18326d4c5e10c3a) (w 0x9b40d443bf877e 0x1da46d0426d839e 0x37de12e86409b43 0x20a527c1af149d)) (q (w 0x8b26fcc21f0432 0x142c39e4dfb837a 0x17de2fb869c9bfb 0x37fe0fd8da91a09) (w 0xf7a5e7c3f7179d 0x71c1144e01947a 0x143c28587409c07 0x381e06382ac9c0b))) (q (q (w 0x2b5a704c97d1609 0x143c6fe4ad78952 0x2c660e58b189bfb 0x79c705cc75198d) (w 0x26340e48d9903c6 0x1c0e38181b89c1b 0x383e2d08a631b31 0x384615982b10d99)) (q (w 0x384e08a8191167d 0xf7a70ac0a70559 0xe943094e178082 0x1c0e38186c69c33) (w 0x158a70dc5270ba5 0x12a419b4e1d89fa 0x16c51a4e1f8946 0x388e31283de9c43))))) (q (q (q (q (w 0x3642712c05b1b21 0x71c39b4d919b2a 0x38a606387369c4f 0x1cda701c23f1c05) (w 0x42c35f4e2b801a 0x38be1c98afc9c5b 0x38c62f48e1b1be1 0x17fe2ff83910bc5)) (q (w 0x38ce32284590875 0x138271ac3f317c5 0x2d522e7c69d0b9e 0x2b925aac9cb13d6) (w 0x6cc1134e3787fe 0x38761fd8e1c9c73 0x262a716c1071c59 0xd742b84e3b87fe))) (q (q (w 0xea401584530112 0x58c2b085630d36 0x1f7c09b813502ca 0x24e437486d31332) (w 0x3f428982e50e5a 0xae2a382770606 0x9dc08784fd0e39 0x9dc49340898a8e)) (q (w 0xea627f8c62826b 0x272229c4490cb5 0x33441ee409d88a2 0x248c5a5445191e2) (w 0x1ba61c783dc8cb7 0x1afa396c5e90c29 0x160c2ca49238166 0x3346254855e9273)))) (q (q (q (w 0x15fc31784530c65 0x213a229c7970f96 0x1db425847cb902a 0x8642f144b18dfa) (w 0x104c6b846fd841e 0xcc41f583cc8edb 0xcc63a687410716 0x2c526b8c57d0c65)) (q (w 0xde41ed4b1583ce 0x2b7c3d385d887b7 0xafc5a84e3d8afa 0x2274558888e96a3) (w 0x95654982549c7f 0x2a4e47484fd118d 0x158c24c83f31159 0x84418a4e418ac2))) (q (q (w 0x44a721c2f705f6 0x33ca722c6c50dc6 0x16c1164e47883e 0x1d7a725c2311c93) (w 0x25c21881130dca 0x1b961188d8c8227 0x353a04ac09504a9 0x123c562425580b6)) (q (w 0x393627e869a9a9f 0x36e2727c02501e1 0x6cc4ad4db983f6 0x125c1f5896e9ca3) (w 0x322c44b496f865e 0x158424c880c9ca7 0x1fe4621480d9c82 0x362c62147f99086)))))))) (q (q (q (q (q (q (q (w 0x20343fc851311d2 0x20041f8880a8ff3 0x17042d148019672 0x2ce60238924901b) (w 0x8aa621c49b1031 0x39560fa8e418472 0x204a52dca5b1031 0x395e23488150162)) (q (w 0x396611e81bb0459 0x396e3bb846d09bd 0x3976187830b0361 0x397e12182450361) (w 0x2a6c48f8e5b16ad 0x1da426a84749cb7 0x135648f8a9b16ae 0x200a5d2c5db1749))) (q (q (w 0x217a730c80f09fa 0x314c44b4d759aea 0x24c61f989309cc7 0x1436288850d0e81) (w 0x1ca2288c10f1cb5 0x2e44344e5b8492 0x4242b84e659162 0x1a6c1d387ac9ccf)) (q (w 0xe7c27047ad8d2e 0x13ec56f8be313d6 0x1440e68d169cd3 0x53268bc01b0182) (w 0x2ac443a4e6b8072 0x39be08788609cdb 0x39aa738c03b0291 0x27c0754e6b8626)))) (q (q (q (w 0x24e637f89389ce7 0x1ca2601c2c31805 0x1b8c0884e75849a 0x2bc2088c0970d8a) (w 0x1662371c249014e 0x7342c34e778af6 0x33461f58cd09cf3 0x22a273dc3090361)) (q (w 0x230a73ec8a70bd2 0x2b4a73fc8e309fa 0x20ca600c32d1802 0x1bd415e4e81931e) (w 0x13ce27b84f28deb 0x20ca741c4230ae1 0x13fc4194e8582fe 0x4341c384e29d0f))) (q (q (w 0x3a2e1b580f29d13 0x6c24d1c9a30d2d 0x440764e8d841e 0x3a463ef8a509d1f) (w 0x2062749c777164d 0x2bc26a4e958306 0xcd446c44d58936 0x206c25688ac9d2f)) (q (w 0x20ac24d88bc9d33 0x3a641f888fc9d37 0x23f62aa85610ac6 0x204e0c2818b1025) (w 0x204c3fd81830fed 0x204e24d88228fef 0x1a72411ce7d115d 0x1f2274cc8af1cfa))))) (q (q (q (q (w 0x2c39b444f889e 0x29ce53982aa9d3b 0x24d274fc45f165d 0x43c4644ea187e2) (w 0x31342454ea39112 0x3a9e19484ce9d4b 0xf7a752c3491d49 0x446cc4ea986de)) (q (w 0x3ab61a4848a9d57 0x16a4512c9271449 0xfdc1fc844e9d5f 0x24d454d89290f9e) (w 0x20e2227c5a9124e 0x1fb241ccab71566 0x78c2d04eb18bd2 0x144c5db4eb38386))) (q (q (w 0x209c24d88b89d6b 0x3ade52888c49173 0x3ae61f183df1001 0x2046408849b106d) (w 0x338241bcd9502e9 0xedc6fc4ebb839a 0x2c32304c6090c0e 0xebc6bd4b0d818e)) (q (w 0x87e10f83be9af7 0x395a1dfc0cb1a41 0x9dc1724d21850a 0xb9e13b82e685cb) (w 0xb8a174c27705d1 0x9dc18e42e384ee 0x1f7613b87dc863b 0x34b2677c54f19dd)))) (q (q (q (w 0x15041d44d2d8a96 0x15362a68e888753 0x2c6a574c31b15d1 0xc6c6fa4b1b84ae) (w 0x2b5e2a28ad69beb 0x26ea6fcc5411c39 0x9dc56d45518aa2 0x151e2a3871c9377)) (q (w 0x1f8a015c17f0055 0x15043b2471d84ee 0x18a613b86288a83 0x196a3b2c54b1bc5) (w 0x150c3fc45538aa6 0x196e13b89b48a87 0x37ca3f1c5850c79 0x9dc6ee47f98636))) (q (q (w 0x2b6e2a28cd0936b 0x35ba59dc31b1675 0x15244d8454b8a96 0xcc62a283308a93) (w 0xf3a2a2c54f1745 0xca45ec454f87e6 0x26c650f843d08ae 0x2e8e065811b1a5d)) (q (w 0x233241bc0cb106d 0x376442a4bd98bd2 0x34be3aa8cee99a3 0x33ba6b7c0c70e5d) (w 0x6ec4ea4dd987ea 0x21ec24c887e93ab 0x6000871690f7 0x1c5e46a84991179)))))) (q (q (q (q (q (w 0x238a45ec2cd0f45 0x295c57a4ddd8afa 0x3aaa6f1c43914de 0x306c6658ea503ba) (w 0xc0c07e82e483bb 0x387608785529be7 0x2de25dacbb50655 0x7f41144b79891e)) (q (w 0x21ee43d88869caf 0x14f2744c1b31469 0xb3441b4ea5830a 0x3af61f88cee9d57) (w 0x1ffa75fce951095 0x13fc2a04ec18316 0x393e1618e4e9d87 0x2c4a762c25d1c65))) (q (q (w 0x13d4278841f09ee 0x3b0676088189627 0x1264763c4871119 0x3a144254ec9891e) (w 0x3a1e743888e9d0b 0x222a765c52b09dd 0x36b644a888f1b5a 0x3b3652286fd048d)) (q (w 0x2dfa1c4c0310711 0x6346ce4ecf8126 0x3b462138d709b3b 0x224c44c861b1129) (w 0x3740ed82d49da7 0x19244c841db9452 0x3b564b5888a9323 0x3b5e44e85131065)))) (q (q (q (w 0x227249dc93b05cd 0x15f44834ed99d96 0x14da76ec88b1db7 0x6243ff4edf9426) (w 0xe7c3fa4ee19066 0x1954329855f1582 0x2504512878113d6 0x3b8e27e892715be)) (q (w 0x2c32741c42b1d05 0x6440ba4ee5832e 0x3ba635a8b629dcf 0x29a2775c1c71c41) (w 0xd2c547848b00b6 0x3b2777c0cd1ddb 0x10cc1b94ef188b6 0xd0c6278bba9de7))) (q (q (w 0x3bde20f8a329deb 0x1b0277cc38d14ad 0x31d43e046c183da 0x1f2e69087ca9df7) (w 0xcaa690c0a7157d 0x2a9a62cca5718b2 0x23aa77ec329086e 0xd2c5ef4ccd999a)) (q (w 0x3bfe3938efc97bf 0x33fa780c0c913b5 0x9ec0524f03832a 0x8aa782c0ed01e6) (w 0x296c431422b8462 0x22bc2a588c89e0f 0x3adc4614f0991c6 0x272c4f58f0909be))))) (q (q (q (q (w 0x3c4874eb782de 0x22742f48b44921f 0x20cc44788951116 0x215a5a2c16f112e) (w 0x3c26428884d153e 0x3c2e0b7810f09bd 0x3c2a407c047101d 0x25ea786cab30ee2)) (q (w 0x219c429497b921e 0x212a3fbc7f71042 0x5ee419881902f6 0x2942433c2fd1d21) (w 0x1f7c2ea854b05ba 0x247c49385270eee 0x5bc2f482771be2 0xe044b0854a9d23))) (q (q (w 0x374a4b0ca110ede 0x374e0b782771cb6 0x396e19283270a6d 0x2bd2787c179167d) (w 0x2fc40c4f11883e 0x2ad60b78ab5169a 0x3c4e1f98be70ffd 0x266426f80f7156a)) (q (w 0x2b7c48f89eb0eae 0x1adc44d8af5083e 0x13dc447888b1122 0x5bc35d853b04ee) (w 0x224471a87fe9e2b 0x3b7a71ac16f1116 0x3b7e5e085850776 0x107c42589211e15)))) (q (q (q (w 0x3c5413b84f715ea 0x225278ac88f02de 0x9dc56f89eb0a96 0xe047484f1782de) (w 0x3c544458897112a 0x3c5c4454e9189ee 0x25ee090897a9e2f 0x32c4bd8191194d)) (q (w 0x329e748888e92f7 0x3a4618181051ba5 0x225a784cf0b1e11 0x3a444194f199e2a) (w 0x34342d84f1b89ee 0xd4c62f89d11a1b 0x2f04431889318fa 0x1a6c2f385f30ca6))) (q (q (w 0x172c31384f70d3a 0x1fbc3ea8adf1396 0x2d8278ec16f04ee 0x2e1e0b78b95170e) (w 0x3c1c05f8e8b1725 0x34343664b93855e 0x19e4226874113a2 0x16a45e88b931d5e)) (q (w 0x31f41a98b871126 0x3c7417f830110c6 0x222c2e5862709ee 0x1ec456f89eb194e) (w 0x1fbc3ea89270f9e 0x14b478c82771e2a 0x5bc78d81910a5e 0x212a226c2d712f6))))))) (q (q (q (q (q (q (w 0x25ee6e986cd821e 0x2cbc196857b161d 0x3c2c449841f0906 0x14bc226884b170e) (w 0x13dc78c8f1b0a5a 0x1f5456f89eb194e 0x5bc13b8f150fde 0xfc455a444d9136)) (q (w 0x225c44588911096 0x1d5c6e980f7021e 0x5bc13b891f1332 0x2dcc3498b88956b) (w 0x1fa456d8ad30946 0x224c44885a907e2 0x2ad417f888b112e 0x249c4cc87b10f9e))) (q (q (w 0x2ad60b78277123e 0x226a5c3c78318a5 0x13dc2268edf156a 0x11364478ca71e2a) (w 0x224455acdf90ffd 0x2cfc0bc818f112e 0x137c07b891f1332 0x2b7c4f58af5083e)) (q (w 0x14ec27b816f04ee 0x113678a844d0d72 0x13dc20f8f0b1095 0x2b7c4f5844d15ea) (w 0x16da226c16f04ee 0x157c60881d506c2 0xfc43c087b114ce 0x225444885e912c2)))) (q (q (q (w 0xbfc180888b112e 0xcb4643496182de 0x1b4469685d11822 0x1f7c3f289e51422) (w 0xe0452885e907e2 0x17a44d1854a8fcb 0x2e4e69b88589347 0x223a643c90f163d)) (q (w 0x5bc5c6444d889a 0x329e4908c62971b 0x15a4226c44d1139 0x5c407b8f169a1b) (w 0x3c5a69bc18d017e 0x13dc69b8dd38d9a 0x11742678edf0a76 0x223c2268d0d1cb6))) (q (q (w 0x2f665ec88ce9a6f 0x224444a87e5112d 0x1adc445888f12c2 0x163476f8d370cda) (w 0x301a3f2cd0d09ee 0x223c6e98f17031a 0x133c2c38b2f14da 0x2fc0c683d692c3)) (q (w 0x16621ebc45d099e 0x34a41e28863050e 0x1f541248b270abe 0x26ec15789eb1332) (w 0x3b8c56f891f0fde 0x22444258893021e 0x5bc13b897b0602 0x177c2f1857b03da))))) (q (q (q (q (w 0x13dc44583d71136 0x133c1d783bb091e 0x13dc4b0888f08ba 0x117429b8e5b0a76) (w 0xa1e3f28d0d089a 0x38fa1ebcb8110ad 0x1f96226848f04ee 0x5e40c58b350ffd)) (q (w 0x130c44888190fca 0x1f962268d0d050e 0x1f944488ebf1535 0x9dc27b82870986) (w 0x5bc2268d0d091e 0x22841f888c4850f 0x209c0c18858889b 0x1f960b78a9b0fd2))) (q (q (w 0x2272413c381155d 0x318c41f4287850e 0x25860b78277153e 0x25ee24380cb1819) (w 0x9dc56f89eb12c1 0xd144d9496182de 0x2e0635a828694db 0x5bc7838af110c5)) (q (w 0x238456c8824980f 0x247c54f8999119a 0x2a7c44a482582de 0x343627b888f15b3) (w 0x20ea694c6b3050d 0x414196884111da 0x1d5c20f854b0906 0x2b7c48f896113d6)))) (q (q (q (w 0x22540b7838104ee 0x20d24b0c88b111e 0x34de45188a10752 0x34a45c084f712c1) (w 0x107c27b8ad892c3 0x222c29a8533176a 0xa1c4b0888f04ee 0x9dc686888a9ba7)) (q (w 0x374c2c3897b083e 0x3a14448497b85ae 0x37ac59388529a1b 0x3146064dd3919a) (w 0x3c22742c41f090e 0x161c6064e8b84ee 0x107c2438bb5018a 0x26646e988fd1d16))) (q (q (w 0x9dc56f891f13d6 0xf5a76fc16f05ae 0x3b7a1ebc16f1e16 0xa1c299853509ee) (w 0x107c49083d69dbf 0x14d413b84f7176a 0x3afa1ebc16f0a66 0x27ac6e98e8b1d0a)) (q (w 0x5bc16b827715be 0x3b7c44583d70b0e 0x25ec5c0828709ee 0xf5e4478d2912c2) (w 0x14ce0b7871f02c5 0x224238fc6a51781 0xc9461649218a62 0x21341f8885892c3)))))) (q (q (q (q (q (w 0x9dc653883a92f7 0x2bd420f86b502de 0xa1c490828709ee 0x20ec35a88be9077) (w 0x2cc430c483b850e 0x1fa42d484a315a6 0x210441e8adb07e2 0x1ddc6318d371086)) (q (w 0x249c48f87810f62 0x223c0b7855504ee 0x107c22b8539073a 0x13dc359871f15ea) (w 0xa1c1eb85cb0d1e 0x2e12420c83b0aaa 0x2486143884117c2 0x2c9c105837b0bf5))) (q (q (w 0x1ddc2518ad30c32 0xfc43f485a90f62 0x226c44b8927123e 0x224c0b782771096) (w 0x1a3c27b89211116 0x2e1438f83530b96 0xf5c41d88410d66 0x22421ebc88f050e)) (q (w 0x1ac41eb45fb9d82 0x1fa444b4287850e 0x9dc27b88911116 0xa1c2b48d29091e) (w 0x212c40e8ade850f 0x5bc44588951066 0x2e441ebc4f71a86 0x15bc143887717ba)))) (q (q (q (w 0x2cfa38fc53b0ad2 0x2b7c4f584df01ee 0x20da40ec16f1a86 0x20762c3881d12fa) (w 0x107c40e8e0907ad 0x21dc38f858715ea 0x15a42b784f7050e 0x1f8474c43d78a76)) (q (w 0x191c596471f82de 0x2b7c7588a9f0f4e 0x115c59e47e18702 0x20de1438876903b) (w 0x14fc1dd83af13b2 0x223c29d83d7103a 0xeec1d789d887af 0x14fe0b787e08777))) (q (q (w 0xf5e29d86b907ad 0x396c22e86b7099d 0x1aec0c68bdd099f 0x24c443f453b87ae) (w 0x1f8643c88490ffa 0x69240ec25b1a1d 0x31d45d6483b91e6 0x1aec41d82411083)) (q (w 0x27d40d8483b8a76 0xbdc0fa825b069e 0xa1c3f0892185f2 0x66409d814502f2) (w 0x37c0748cc70f66 0x20ec1eb86bb099e 0x2a6c45f47e18a76 0x13dc66387b30fc2))))) (q (q (q (q (w 0x37c247853b02f2 0x20ec35d84cf01d2 0x248444440df82de 0xa1c0a2813b01be) (w 0xb408840df87ae 0x1dbc1e784db0a96 0xfcc2b1878113ca 0x38d2074c16f0702)) (q (w 0x207417b41118f66 0x13dc08844cf85f2 0x1aec06f88371682 0x9746bb453b87ae) (w 0x14ee41b853b0fc3 0x90440ec1cb1911 0x33d229dc53b1077 0x20dc5a0853b1076))) (q (q (w 0x37e1eb86bb01be 0x1cda29dc4a316fd 0x37ea490c1cd019a 0x5142678057047e) (w 0x2b620a2c1151682 0x382444589318f66 0xa1c27b8877028a 0x284c597841f07ae)) (q (w 0x37e35b80df0b0e 0x223a0a2c1151435 0x27ac59540df81be 0x1c7c17e8adf05ee) (w 0x13dc31d8ad902de 0x3bd463e471f883e 0x350c5da871f0ad2 0x14b43f0856f0ad2)))) (q (q (q (w 0x33d408845698a5e 0x14fe29f88968223 0x1af22b7c89d112a 0xf5c06f88770ad2) (w 0xa0c0d84569850e 0x4fc0fa86870b82 0xbdc17a834f12ea 0x371209fc6350c76)) (q (w 0xc340d881cb0b82 0x21dc57a813f0612 0x1c7e1a78974827f 0x174a09fc13f0d0a) (w 0x25f645788a71cfa 0x203250dc30d0361 0xd3c2ce480d837e 0x15a4143813f0b3b))) (q (q (w 0x2f6446a413f87ae 0x4fe09f888e8ad3 0x222c70987b30add 0x161c43b84f71c12) (w 0xa1c1eb80df027e 0x6640278b1e8adf 0x2092088c1450222 0x34c43d988911d7e)) (q (w 0x161c70481111116 0x2cbc20f887709ee 0xef41da828707ae 0x161c509856f0a6e) (w 0x1ae4088c88f027e 0x1f7c36082f8827f 0xe044d1869701ee 0x1ecc29f41458bd2)))))))))) (q (q (q (q (q (q (w 0xef63f288cc876b 0xed447387e911a9 0x1ecc24784c3077a 0x2bd420f8930876b) (w 0x4fc4458d31076a 0x37c088828710ee 0x21dc3f084f707ae 0x327a06fc88f050e)) (q (w 0x7ec17a8af50c76 0xbec31d8af48223 0x295c088814319b2 0x7ec1eb852f0d76) (w 0x115c4fb411181be 0x4441dd8537027f 0x37da06fc83701be 0x240a088c45708c6))) (q (q (w 0x50e0b789eb1396 0x15c2143c6b501bd 0x29c5e243b586fe 0x1abc53b86450e42) (w 0x5bc27b8a9f083e 0x1aa43718170877b 0x2b7c4f5854b01ee 0x5bc27b8a9f083e)) (q (w 0x2a6c20f8afe87af 0x5d2231c16f153e 0x107c52d80bf16fa 0xf5e27b8a9f07ae) (w 0x223c44884631129 0x5e41eb889488c7 0x37c231888f1a1a 0x13dc41b82871116)))) (q (q (q (w 0x117459443d790c6 0x1e0407b8b8d02ee 0xe041f88c531612 0x1acc6bc888b112e) (w 0x5e43d9889109ee 0x20cc44a888f1a86 0x37c143896107ae 0x2fc56543d7906e)) (q (w 0x118e39a87aa817f 0x4fc1ddc3bb0a71 0x4fe14383d7106e 0xef645f83bd1199) (w 0x296c1de893311f9 0x29b40b7858709ee 0x1fc12343bd9116 0x8bc107813b0282))) (q (q (w 0xdd44878841099e 0x1c7c55283710b86 0x1acc1888b850396 0x50609f883701be) (w 0x50435983bd1709 0x4fc06f85350a62 0x21a454f886e877b 0x18f420f888b077a)) (q (w 0x37c35084f70b0e 0xe544ec41418282 0x20dc29a8141077b 0x50606f86a5027e) (w 0xef629a86a50779 0x5e45a08a6d1d7d 0x14d44488b850282 0x37c09f8531106e))))) (q (q (q (q (w 0x50469887b28283 0x2a7209fc837027e 0x35b442b414182de 0x37c358813e87af) (w 0x2b344908586827f 0x4fc06f88370d42 0x44414383ba8a63 0xef409f88370a62)) (q (w 0x37e06f8531106e 0x59a088c16f02c5 0x5bc239413f82de 0x59e0b7856482c7) (w 0x592143c16f0ac1 0x5bc0b0416582de 0x5a60b7816882c3 0x13821ddc16f12e5))) (q (q (w 0x5bc26f43bd82de 0x136e0b784da88e7 0x157a26fc16f0ac5 0x5bc23b44e182de) (w 0x11e60b7847888ef 0x138a23ac16f08e9 0x5bc1e744e382de 0xf460b783d0879f)) (q (w 0xf4a1e6c16f0799 0x5bc49243d382de 0x14d60b78a9a8a63 0x2a6229bc16f0a79) (w 0x5bc55b453982de 0x14fe0b78af08a7b 0x249a2afc16f15e5 0x5bc4a0456182de)))) (q (q (q (w 0x15960b786ae8ac7 0x2b7a2b7c16f0fdd 0x5bc48f45c382de 0x1aa60b787f08d4b) (w 0xcea357c16f1751 0x5bc5cf433b82de 0x1b8e0b789ba8d83 0x2d5a39ac16f1741)) (q (w 0x5bc31447ab82de 0x1f860b78b9c8c53 0x2f923f2c16f1699 0x5bc09a47ef82de) (w 0x1ee60b787b8826b 0x24d219cc16f0671 0x5bc63147f182de 0x20de0b78952904b))) (q (q (w 0x2ffa30dc16f0c35 0x5bc5f148fd82de 0x247e0b789289207 0x1fb2490c16f15d1) (w 0x5bc6e847ed82de 0x1ca60b78728924b 0x37c2493c16f1be9 0x5bc718492982de)) (q (w 0x173e0b785ce9263 0x2d52496c16f1259 0x5bc71e493382de 0x14460b78510926b) (w 0x1c724a0c16f1cd1 0x5bc59c471d82de 0x13560b784d492a7 0x113a4b0c16f1ce9)))))) (q (q (q (q (w 0x5bc757444f82de 0x268e0b78eb092e7 0x20e22a7c16f0a9d 0x5bc67c483982de) (w 0x27de0b78a249377 0x2642509c16f15c1 0x5bc769499182de 0x296e0b78dac944b)) (q (w 0x2b7253bc16f1d41 0x5bc5894a9982de 0x2a760b78ea49537 0x34020b7c16f1939) (w 0x1ddc3524ab78016 0xfa4022875a9597 0xcd41c087cd07a6 0x2b663b48476808b))) (q (q (w 0x1f2e40a87cb108d 0x11e240ac1911065 0xcd423c49b99372 0x20964cf882495bb) (w 0x2b7e0888ab31bdd 0x269a570c047027d 0x2c65d4ae9871a 0x1294255874095e3)) (q (w 0x27542c544a598e2 0x293c6d781df162a 0x12ae0e48cc7055a 0x1ec426f83ab0c2d) (w 0x31aa579c3f70f02 0x13ec26f4aff819a 0x13dc5284b1387ca 0x2c7e07e8164962b)))) (q (q (q (w 0x36da594c0a90d95 0x1e040b34b2b8232 0x25c2b84b2d8dda 0xb0c5dc4b31888e) (w 0x5c20e1c1c30b7a 0x4422dec115031e 0x22e05480d90116 0x1264352899909c1)) (q (w 0x2cf636986a49673 0x1cc0a84b3f82d2 0x2d364e585c280e7 0x183410f821d02a1) (w 0x87e0fd8a44843b 0x28525aac4e516bd 0x3b21b3c36d06ce 0x7ec6e3436d8332))) (q (q (w 0x307c35b889696af 0x109c239876f0f02 0x64c5d187ff111a 0x275c0bb817501ee) (w 0x20cc13b88770556 0x91a05ec0bd01ba 0x27b40ef837915fa 0x7d4178832d1b56)) (w 0x256c6de822d197a 0x369c4ed80f7038e 0x21dc45e888d111e 0x4ebc05d04ee))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2140065535520911015946),(17,7969898751338826875028),(21,4612122900030191558685),(34,6774589757921262547334129345167377),(57,544756790596415182150296567953),(68,309514329630138465305336471574),(69,5801462419665033234209012604674067),(74,4206118886174890352650),(78,10183021592041931055122),(81,544757697290793403921059741836),(94,2776772200957557742544298592663651111144112191),(95,968361341327909006),(110,12416393279),(111,1094496220117393614),(114,102816753819818),(116,17780392065163277217872535728483958801),(124,224852208492571),(125,990912328102273181),(136,10551816850933027127318),(137,282277532887434866873424109578),(154,3383355),(158,467996951341241270804879163528),(159,10551816850933027094542),(160,414381199000584218),(161,1032498516613678037151657975890),(162,3813556032844418788472745779486799),(176,10551681742394114621454),(177,1540279456911474758),(178,10551816850933027127310),(179,1585320401054597152),(180,10551816850382935736334),(183,29319845736440270149992480),(189,86871888822305),(195,85768416796697),(212,222104838832168),(219,10847194479830382329895),(225,72846303851798961763590289),(226,132506655146153),(237,9150427335406289895487),(238,9150666051479267893455),(252,1139539913509134509),(255,8929070911222122463386),(265,1067481767030948006),(269,66498447071048940483936400),(270,623994324093756131316914692244),(271,129205167005838),(277,11409670193),(282,299616249703458678613349761050),(298,15503843504),(310,1819518574713471015),(315,516155),(323,1585320401323098144),(324,1378133375638200343),(331,102266192576654),(349,2103172047373022330904),(358,118209916428351),(360,14429708442),(361,3449203),(367,19109822912278910582534009236425588762),(369,1414163272303001642),(370,1414163272303001626),(371,1414163272302936090),(372,1414162721943142426),(395,7895918098815776399390),(396,10551947470165694996494),(398,213859239903262),(401,220457719136328),(408,67797402372312750923445173886997069834),(411,3173218325932796346439),(412,846849518089030855946956030024),(413,827042477460455760500823244872),(419,1040418382992457758),(434,986402131404865678),(435,1058466323519627465),(436,1094502817254269129),(438,65287787225962336526409864),(439,1117024664621293736),(441,123709286916303),(452,32039633624114613744893967),(468,12765583798204147130397),(474,32342123360456350778933258),(477,12987016787981636935697),(478,1558296054712582170),(479,968374537145278527),(486,1504246261309063238),(487,1504246261309063182),(488,1504246261309030414),(489,1504245711217672206),(491,8634058098081557733406),(493,936862535235256395),(510,29017319088589939268976656),(512,132505379938511),(515,132505044328590),(550,8855419053355559501905),(551,2515318406800869481697668424515616),(552,72543814313632103021019278),(553,8276139231400080858977336694308914),(556,133605831123122),(559,133605831155925),(561,2990435),(563,73752592536779443454320793),(569,1558296054712647706),(570,1540279456911474710),(571,1540279456911376406),(572,1540278906820018198),(594,29319734988405887140585497),(597,74962330080673014796714134),(600,36271058496239748084465688),(604,1013431426891849943),(607,9187568539678377894089),(613,136903761952921),(615,1094478076094775450),(618,29319808824923427214450713),(621,1558296054712647754),(622,2072688),(623,1585320401323032608),(624,1585320401323098192),(625,1558295504352788506),(627,264948488215860274008162443278),(633,986403780672307293),(646,1837521980522823709),(648,240188176272914178472988114975),(652,37480131907821365445066780),(657,1139531116342493384),(659,3481963),(660,121510733349021),(664,279240771163570190),(665,153521491862174761384094679062),(666,436899747295903776),(667,12987016787981636993041),(668,4612231017210124419128),(669,2454453841690544221455374980022290),(670,10551803340134145040406),(671,279253966913945622),(672,284755528881373903497283764246),(673,7140032177226189398194071995605024),(674,56831271426894235342291427456484769871),(675,240188175866973202366140203030),(676,34760233285634986286137366),(677,12765628834750780792858),(678,12765628834200420605963),(679,12322861933837510909966),(680,26599578080272879938953242),(681,2914864804417272758289),(687,4464503913093844582425),(688,3383358),(689,544999332492329016),(690,3539006),(691,842274847224807566),(692,9298240005718076661856),(695,3440702),(696,378344154972962826),(718,15503999191),(725,13577312604388663763017),(728,13208413748962376736809),(729,37783396483989687744757812),(731,36271648864101102147436584),(734,842260552030011537),(735,1121523315976626377),(737,3407934),(743,7708172341677700124820318760296474),(754,1058466322915647630),(763,14020088496555383291949),(765,123155504037921),(766,1121524412602171542),(767,1085496717511073962),(768,114363102478481),(769,123708951314577),(772,76171182140358783877128334),(781,4243233078742872473638),(788,940939013525403965817992208413),(801,1094503917571063974),(806,76473487157030168680571050),(811,36272091640008665385730100),(812,931043344219167655751412547668),(813,777500098112323837167787278395),(819,34760011924705551143452694),(821,9298276039463032750258),(832,9298253512116429856951),(833,9150548930945954291766),(837,131957033476281),(847,1139545412208287850),(850,3506238),(852,3473470),(854,106389936675052950703570969),(855,827043686533867342118183862342),(863,26105495562),(864,15090940898555722252306),(865,26373931018),(866,26642366474),(867,213308745809960),(868,27179237386),(869,27447672842),(870,86867525984283),(871,3449143),(872,3481969),(873,3514655),(874,3547451),(875,13872496542762007986201),(877,3514641),(878,3547409),(880,3547417),(881,32438948806682),(882,3288653839),(884,1058460275534569614),(885,3547421),(886,3383583),(890,4427475311459307946008),(891,3547423),(892,9298276032309361516649),(893,218256548134952),(894,129206173704365),(895,3187043),(896,986391133402873998),(897,459395752247230503),(900,3350823),(901,3186987),(902,261232970529128458),(903,3350827),(904,234214121611264016),(906,3186995),(907,9298167937122211668057),(909,1914089222441615402),(910,32989308600346),(911,15571149015),(912,3547447),(913,126459072635059),(915,123709890977992),(916,32989308665882),(917,544759813427198308464242081834),(918,13577366650333239771184),(919,113810192195734),(920,3187015),(921,136355885244595),(922,846853145309220565352855535686),(923,1094477526070509718),(924,108863933374600),(925,3285347),(926,222656742391880),(927,10551929453568162258970),(928,224306009833544),(929,27808651491856696322809878),(930,118761685926041),(931,3763487111394866905098),(932,921139219441970303187357958226),(933,1008889887535603799),(935,1508768004556062768),(938,3481935),(939,3514703),(941,3357699280217553043466),(942,3187027),(944,3383639),(946,3357663246472329019406),(948,3514711),(950,132505379938449),(951,3383643),(952,2842911),(955,3514715),(957,1085496717980950733),(959,29319698108430187871027217),(964,1094503916765896891),(965,396364600662482975),(967,614085967227491212646754500640),(968,111225787617547597250273360),(969,1824024375511933004),(972,10603716663),(973,102815948292238),(974,2941263),(975,3481959),(976,297137346941367964621597106216),(977,12349530271),(978,13960339607),(979,3416427),(980,32342381650910976496230442),(981,279240771163602966),(982,7707625169460437423097580949741640),(983,225331384312137681361747558431),(985,12215107647),(986,12282380441),(987,1040451374918820039),(988,34156139337730741036646417),(989,3383667),(990,3416435),(991,8634058125027915120782),(992,118211795869846),(993,1544798451580682290),(996,7626493056676983223126425174900808),(997,963870386419859479),(998,100949254004974105169363023),(1000,64987511270063823201181838),(1001,121510666354899),(1002,3449191),(1003,101716235460750),(1005,2842959),(1006,11585118278274758623261),(1008,1504253408134668358),(1009,1099011915513651410),(1010,827009236169709322316370542671),(1011,63145794036037720617211347521329856569),(1012,4169401060405654708286),(1013,118211460325521),(1014,563013732344234046),(1015,6774587278111916776881606179225670),(1016,436897547735777312),(1017,34760417753075723381891134),(1018,36573880323514957748928556),(1019,1008893188151312417),(1020,11437373169657520111647),(1024,1080977169931051089),(1030,136904701427881),(1031,9297807599670978142223),(1032,7895909108658951888924),(1033,8486186877131357364311),(1034,123705863954460),(1038,15503589521),(1041,9298240005716868702286),(1042,11621863147636018077725),(1043,109412398870107956041179215),(1044,1117015863091470423),(1051,4612194984016132833342),(1052,86446239585456102966550550),(1053,16175128721),(1056,127008090284208),(1058,1134992874514653275),(1075,15200968365793304469596),(1085,9150593984536695742522),(1116,8855401009271242760281),(1117,1117015867252736089),(1118,118209782210623),(1141,1094495120471548102),(1142,12322934001327489499206),(1143,14832836817),(1144,113813011112078),(1145,127008090284185),(1146,114363102445713),(1147,127008760971335),(1148,3383655),(1149,9150621011629736509529),(1150,522480785270915134),(1151,1058459725644046478),(1152,129206509478033),(1153,436899746759032864),(1154,3449209),(1155,13355924648408021327914),(1156,36574286196931021798768688),(1157,8264979067335235330075),(1158,1094503917638443206),(1159,14497276047),(1160,118761685909711),(1161,871575682010008341325995057232),(1162,299607786669183913019509448718),(1163,119311441690777),(1164,931000429492393648415188647990),(1165,13872496542763753201752),(1166,2892063),(1167,4464634545523806371902),(1168,10551785325185745502233),(1169,1751930493697449994),(1170,4612231017210392854588),(1171,10551803352778528759833),(1172,3473467),(1173,3088695),(1174,4612194984014522073136),(1175,36573843375985812415176729),(1176,4612194984015730008106),(1177,1032515441575152628765896966170),(1178,4243233078743140909098),(1179,12618090910408166268998),(1180,117581244339748101895807014),(1181,1589803657770385434),(1182,8855148803293056737310),(1183,299606879753503323454850826265),(1184,3579078220201102409754),(1185,9298212923638247186507),(1186,113813011087511),(1187,1058466873409683663),(1188,9150666051479267770566),(1189,1094495670428688586),(1190,1040449725315334286),(1191,977397681265098894),(1192,11141234731),(1193,2914864804417272725521),(1194,1040440377856114857),(1195,116562259992721),(1196,109412145684622),(1197,129205166981262),(1198,129206509330615),(1199,12349530262),(1200,517946946456313882),(1201,1094478076094898346),(1202,113813010628679),(1203,7896134288640320413774),(1204,932355637073027214),(1205,126458199138375),(1206,113810125070489),(1207,3579060206902842753046),(1208,8634085116382599127127),(1209,4464621029226359275576),(1210,15571148998),(1211,1013423728900579470),(1212,1013397337400287374),(1213,8855364983771751915550),(1214,896344759624742151614636867626),(1215,14020088512500382261301),(1216,36574175493949131160223792),(1217,309521583996834513706558095408),(1218,10551974489564368805902),(1219,88521223381088),(1220,121504357154906),(1221,123709622419609),(1222,127558852821175),(1223,103914385932346),(1224,309521584070576447957808676896),(1225,1139513522008596634),(1226,113810192195738),(1227,55314591967526261657600136),(1228,3514721),(1229,7969961814928823419033),(1230,2892123),(1231,2842939),(1232,3416379),(1233,4612208498113751253054),(1234,1013431426891784399),(1235,1040449725382910154),(1236,1139531116141191322),(1237,1094477526070542490),(1238,1094495120471548054),(1239,1634873192169013304),(1240,8929278094399113904282),(1241,118211191816345),(1242,11437499272096421175318),(1243,3449175),(1244,1292580927314640918),(1245,12987070831177165439005),(1246,3088727),(1247,2547999),(1248,15772115120),(1249,2810191),(1250,127005875388566),(1251,9150593984536427307062),(1252,2892119),(1253,3416445),(1254,113811266027679),(1255,2089306092920087586909012038434833),(1256,213310893555784),(1257,114363102445727),(1258,1058448729051627689),(1259,4564081965247417660730835074695231),(1260,129758144315579),(1261,113810125045910),(1262,1139547611231699122),(1263,1094504467595583658),(1264,1139534415481421978),(1265,12986944727638753280032),(1266,3383631),(1267,12684992682),(1268,240186966904296145429062623246),(1269,3416411),(1270,27506309415048039130251290),(1271,34760011924706101771681818),(1272,1094503917571162290),(1273,195616893917576365164294520846),(1274,132506654916777),(1275,544992735422562360),(1276,127558852591799),(1277,127005875323022),(1278,15100354663),(1279,133055537406035),(1280,13208413754460270542886),(1281,8633787858466026315806),(1282,8929278060856559296542),(1283,8634085096041432768608),(1284,116560246309013),(1285,72543814295617704243101838),(1286,1135030266030686301),(1287,1080987070167130256),(1288,3383659),(1289,4612122915973915475997),(1290,1058466322915647686),(1291,127007553347726),(1292,716158662750707862),(1293,851283145991192733),(1294,136351858475181),(1295,1053962723422486682),(1296,7933032288087505485960),(1297,65289669010057027776749704),(1298,8929278100436763000870),(1299,113812742193233),(1300,102816753819802),(1301,1094495120403939478),(1302,234211372563578890),(1303,13872496542212319518776),(1304,9298275992726473170974),(1305,13651153631026661179442),(1306,128655344058510),(1307,990912328639144095),(1308,86441553801713007995387935),(1309,1058466322848465038),(1310,13356105870),(1311,129205167063182),(1312,7933032294136094572686),(1313,12684992654),(1314,11409891470),(1315,1094495670428672202),(1316,134706416500947),(1317,186372858675272),(1318,1693488158186602552),(1319,136351858401432),(1320,14020088508102268911676),(1321,113813011087519),(1322,121510196502728),(1323,123709622509772),(1324,1013423728900710542),(1325,12766200861180406939674),(1326,113810661957786),(1327,2039904),(1328,972895730905194646),(1329,15637749902),(1330,8080624275417260540046),(1331,13577366650333239574576),(1332,977399330801049742),(1333,123709286916174),(1334,118211191840921),(1335,1058469622188753101),(1336,85770296074299),(1337,968389380955103382),(1338,14430126247),(1339,4169401058206027333664),(1340,13208386729563971436582),(1341,113813010833550),(1342,114363102478495),(1343,123701031526425),(1344,8301976199304429428878),(1345,86441406115155582617075737),(1346,1843324),(1347,1094498968359362743),(1348,1080963428250878096),(1349,1013428127954157718),(1350,123703447691379),(1351,118211594543254),(1352,124258102853734),(1353,9298276025712023183453),(1354,128658296430691),(1355,1013431422864801934),(1356,3357586677029776121878),(1357,542278793642921171429886263318),(1358,12987016787981636984849),(1359,3948017612972844769342),(1360,4612122917624525439038),(1361,3357685767219580567570),(1362,127007620407462),(1363,8634067138824709456076),(1364,309521584070549423609587621913),(1365,986391685037965471),(1366,7505387856700126030729720984199195),(1367,13356005721448725102666),(1368,4612122917624927993888),(1369,10551947470165694996502),(1370,106390785351392678063595552),(1371,12282314903),(1372,123153624793184),(1373,7933050324479871901896),(1374,936845490254913676),(1375,1040449725517127830),(1376,12765709902292852490266),(1377,1013413832088191132),(1378,29319845736440270149648410),(1379,3911061066183835009039),(1380,1139539913509298381),(1381,2842686),(1382,1099011914909311159),(1383,100615985512590),(1384,986376289995956366),(1385,13577312604388730871887),(1386,1053962173465305230),(1387,12987052816778052313120),(1388,1932092624492609558),(1389,12987052816778924777545),(1390,12618036865013211848726),(1391,708157923277643610149401911318),(1392,86441110967250403264217105),(1393,12282306713),(1394,120410483581133),(1395,1855551773738893372),(1396,8523382168583667310797),(1397,8855364996965891448886),(1398,9187487469936544645264),(1399,264948488215860274008162517009),(1400,133055538454671),(1401,15200626076826045120544),(1402,14497276114),(1403,13960339658),(1404,8302025743848535433361),(1405,109412078534798),(1407,118761685901495),(1408,109413756493990),(1409,13356171447),(1410,133603213639863),(1411,136904701657257),(1412,240187873635572358946872336410),(1413,15503843530),(1414,100616052662417),(1415,13208413754460270772294),(1416,824256049930616982),(1417,12986944727088460570656),(1418,14020520860263969022012),(1419,1121529913046130869),(1420,15503999183),(1421,8966135536155247419546),(1422,1121496923670519958),(1423,86440483764441098257408014),(1424,1058469621718966472),(1425,129758144315435),(1426,1612413468148555846),(1427,12765561280205473407007),(1428,1841989291702673418),(1429,8080516178031825715357),(1430,1292586425275514912),(1431,9298276039463033012434),(1432,3431468238265322266634),(1433,136904298914002),(1434,118208238706833),(1435,1094484123408851094),(1436,4464548965584940433470),(1437,11437373169657520209951),(1438,2351166),(1439,279240221072211982),(1440,102815075917981),(1441,8707921672962785788108),(1442,76171182126839191989092411),(1443,100949475365906288218857546),(1444,1040450275608510671),(1445,86441110967250403264249873),(1446,3121214),(1447,26297235985448724523532298),(1448,65288746582760457151651976),(1449,22750052362),(1450,76171182131347190670123219),(1451,1058448729118793897),(1452,227808473316528056540720521230),(1453,227808473537925018619830550550),(1454,136351858450599),(1455,9298240006267967611082),(1456,76171292834334579537576138),(1457,76171182131347190535807180),(1458,12618009843415447429145),(1459,1657454962584387664),(1460,27506272508047443628711954),(1461,113813010702478),(1462,86441406115155032525709329),(1463,14429716639),(1464,100616052662414),(1465,37783101318056363772248104),(1466,13577366650333239771216),(1467,120960976511003),(1468,118207567044691),(1469,12765709898993713274909),(1470,118211594076303),(1473,972895731106177177),(1474,139103053611165),(1475,15348200029416728420384),(1476,113652604392412726822567977),(1477,14020088509751939129436),(1479,8929206035155875692742),(1481,8855491084563197567006),(1482,76171477315286115515269330),(1483,1094504467595583690),(1484,1139544311555875029),(1485,972895730301067417),(1489,73147945028910507017625755),(1490,130305953980587),(1491,87971601793169),(1493,62871706699349633019265160),(1494,127008090284182),(1495,61147003124512628533347499552801423432),(1496,1630361895557636173),(1497,133605361385687),(1499,114852565094406983399596124),(1501,127008761258150),(1502,986391685037965469),(1503,1135043461982617789),(1505,1089973926376063130),(1507,1139544311555645621),(1508,8929282601297611768013),(1509,103367400792108542938767439),(1510,8597196169225585631392),(1511,13577366650333038387277),(1512,13577366650333038239821),(1513,8929264583050610270409),(1514,118761684885527),(1515,120960977158219),(1517,1094477526137757862),(1518,127008090284191),(1519,118761685901471),(1523,87421711761553),(1524,1089973376687325334),(1525,1089998115900416159),(1526,120960977551443),(1527,12618090908207934595091),(1528,136903762043084),(1529,12987070831177098764368),(1530,8929215044004330766538),(1531,8929070911221921120426),(1532,3579060207452397232153),(1533,465561775549407417097021457150760446427167),(1534,2140056523923073073162),(1536,911193692718559914615343013959),(1537,65288746528717261354746001),(1538,240187873930720264126225162266),(1539,9150404799259163901974),(1540,28110882955774699495374858),(1541,74961665934843113161072789),(1542,1094498968359354550),(1543,1094478076094898330),(1544,111225787599529900205940815),(1545,1121529911972421813),(1546,53199119357155448965939336),(1547,9003105606939157643476),(1548,623994928667413969166757707983),(1549,1044962122311327951),(1550,1058466323519676623),(1552,972886933268275348),(1553,986399382491603098),(1554,10551929453568162258958),(1555,76473708738656327737770163),(1556,129207314809039),(1557,14020088512500852293692),(1559,12322934001327489499150),(1560,113808983597131),(1561,114363102011467),(1562,114363102470286),(1563,127006881923177),(1564,7707625170669437038695704552898632),(1565,1121529913046376658),(1566,1121529913046393045),(1567,9150634522432981614804),(1568,103916332564659),(1569,83569393999959),(1570,13355924648406880313355),(1571,127008761307319),(1572,127558852665510),(1573,133055538471123),(1574,9150666051479267909830),(1575,118761685827751),(1576,12618090910408166268950),(1577,12987016787981905813536),(1578,13577348635934461657136),(1579,27808651550416138681237526),(1580,73450545562828421784527052),(1581,264950301641537240492568870991),(1582,1117024664621359281),(1583,37783396502006285545832488),(1584,111611974123661),(1586,74962367014719950362837190),(1587,1022419931562860686),(1588,1058472920723611790),(1590,61057653792546199937327158),(1591,1013428126947156118),(1592,224854087557147),(1593,129205167079578),(1594,1441943),(1595,14020088505352482938909),(1596,118211392749710),(1597,14020088496554242416693),(1598,123709890822301),(1599,102816485294234),(1600,13651153631026661310546),(1601,1139531114798727325),(1602,29319808829438021958082586),(1603,65289927295978364233457804),(1605,132502560841870),(1606,129205234262170),(1607,75263159357832243644145800),(1608,119861331804371),(1609,13356056718),(1610,132502292406414),(1611,127558852821161),(1612,1013412731167154318),(1613,2454451367623817491130021256298518),(1615,1058470171877425339),(1616,7674741838959682371724),(1617,1094503917571219660),(1618,1121529913046163637),(1620,127005405561001),(1621,86441553689108172293513230),(1622,1040448076048335047),(1623,968388282987135121),(1624,127008761233447),(1625,1121523865061097589),(1626,1135011021960085660),(1627,896344759033901351275193958474),(1628,1135011021960126620),(1630,1053962173465280671),(1631,14430101663),(1632,14020088509751536091181),(1633,1094498968963571890),(1634,8966135553749580988598),(1635,127005942538390),(1636,113811735699610),(1637,1040455773166624934),(1638,73450766923757856256327884),(1639,129204025663563),(1640,8486430102296889712670),(1641,1878064824006098994),(1642,11437499272096421175334),(1643,1044962121573064870),(1645,15503999119),(1646,13651396827605965365330),(1647,127008760971415),(1648,101167352037535),(1649,133055739773139),(1650,1121528813870399654),(1651,6899906533569049313422),(1652,1094503917638443174),(1653,9335174031210079281335),(1654,129207784546474),(1655,12322888959833724805134),(1656,13577312602188029493265),(1657,12617969311018801094687),(1658,123155906691105),(1659,842261101920100502),(1661,1080994218401956011),(1662,100065155334207),(1663,10738720921),(1665,11812552847),(1666,1441962),(1667,120410953179295),(1668,12550799533),(1669,133055739805907),(1670,123155906789409),(1672,11409866911),(1673,1013397337601654926),(1674,1974368),(1675,1040445325658235025),(1676,132502762340511),(1677,10671571094),(1678,102816753746090),(1679,87421443293329),(1680,1040449725517127703),(1681,123701299994653),(1682,1015928),(1683,1974396),(1685,12282380438),(1686,12322906976431257542726),(1687,15680196381248863199246),(1688,118210050646173),(1689,37782510941183411468107802),(1690,1117020813109133464),(1692,7600878270131204579382),(1693,8486321992267675230262),(1694,10738720792),(1695,3357699280217754394696),(1696,1139513522210095274),(1697,102816552321087),(1698,91819959640206),(1699,124258908258418),(1700,129205166858382),(1701,134154512908402),(1702,1843312),(1703,65587804796825131381162010),(1704,15503999152),(1705,11812544657),(1706,102816418234513),(1707,96768433111185),(1708,11409891473),(1709,123709286916241),(1710,10671562897),(1711,132503232192680),(1712,16174710961),(1713,351290667613413386),(1714,128655344214185),(1715,13577348635934797389872),(1716,26599578134329822517215302),(1717,1896078671618916402),(1719,113811735707807),(1720,13651108587333000773682),(1721,990912328639144093),(1722,9298140884736309698590),(1723,14429905074),(1724,12214984767),(1725,128657693171867),(1726,14430126223),(1727,133053390708886),(1728,127558852329623),(1729,284755528844466903997535723546),(1730,120410617364573),(1731,13208386729564038815782),(1732,1058466322848104590),(1733,9298086833846011830353),(1734,11811479567),(1735,224308023345251),(1736,12349530288),(1737,9298194954321929101383),(1738,12349530255),(1739,13356577678601401155626),(1740,9150666051479267508390),(1741,127005874790471),(1742,824246153520562329),(1743,1013431426757615773),(1744,1062225701984066208323351543830),(1745,8265069165717538734161),(1746,1013411633064902808),(1747,123705729663121),(1748,1135036313881682090),(1751,842273747646120104),(1752,9150404784419448447030),(1753,13872496542763753201720),(1754,1099011914909573335),(1756,129205166981265),(1757,842274297670369447),(1758,13892927654),(1759,100617260761254),(1760,11208474687),(1761,103367622207080622914215958),(1764,1878064824006230066),(1765,120410617364555),(1766,127005942538418),(1767,120406858768467),(1770,13208413754460270772262),(1771,118209849516198),(1772,100949475365900790123339790),(1773,62476251402708055010567876863376916520),(1774,9298212923639857995875),(1775,136901614297260),(1776,1139513522210095258),(1777,1094503917168582871),(1778,101167352062102),(1779,981870484633411611),(1780,8486484121854260568154),(1781,8265123242997524987979),(1782,711654509138894875),(1785,11585118260681968443421),(1787,1099011913835569335),(1788,106390084321065885076029457),(1789,11812544654),(1790,1824026575072108616),(1791,138554237534395),(1792,114363102265486),(1793,132503433461929),(1794,1837537373954220104),(1795,100617260679327),(1796,9298276039463032807607),(1797,127005942538416),(1798,1117024664487215287),(1799,9150666051479267491982),(1800,1842038771873669164),(1802,100617260679191),(1803,114363102445583),(1804,13577312604388730839117),(1805,1914089222441812010),(1806,27505977261052074471448593),(1807,36573585112560483258957895),(1808,128656753508518),(1809,1085481322938769550),(1810,13893034160),(1811,133603213631638),(1812,1094477526070509727),(1813,1094477526070378639),(1814,213858971279387),(1815,1085496717913841871),(1817,1094498968896454834),(1819,123709756661965),(1820,96768432914471),(1821,1013429227197423769),(1823,9298140851200600817696),(1824,95119165497486),(1825,9298001285247925452954),(1826,3320675157441081655306),(1827,12618523254323059023903),(1828,13892976806),(1829,13892894769),(1830,14020088509750865256508),(1831,65288746528713412862705809),(1832,129205166784551),(1833,93468220309616),(1834,102815948218510),(1835,1053944579198648486),(1836,100616656527502),(1838,139100906021032),(1839,132503232192657),(1840,9298140877039728304144),(1841,12987588745134581866528),(1842,8043744286519219970071),(1843,27506161791550353108590602),(1845,76472675437228434505547921),(1846,623976789503702350425024282656),(1847,6863008500583537827867),(1848,66498483964537087903039633),(1849,55617266144289887205113992),(1851,1612413468081176614),(1852,128658095661223),(1853,851283145454321821),(1855,9298212975316300472413),(1856,103912170799132),(1857,4243142995755611521034),(1859,119857237205085),(1860,128655343861799),(1862,98967926169768),(1863,7969745628951496261768),(1864,8965680620359905665053),(1865,15827720796441258975263),(1866,83569393541151),(1867,8855473044873370263623),(1868,940910601039015841510602686524),(1869,9298122867041077305433),(1870,1094477526070509711),(1871,9298276039463033053394),(1873,9298140900131283918875),(1875,9150593986187239162008),(1876,74962256302714915336290446),(1877,968374535937318975),(1878,1040450275608486038),(1881,1040455771018895529),(1882,940872213253382008009491488797),(1883,69291121041790809157195973726378098714),(1884,8855328947281171587153),(1885,127005942538399),(1886,100949475365906288218857486),(1887,86871619936289),(1889,284755528844466903997535723542),(1890,8966135553199758074039),(1891,118761349890134),(1892,945838393240854617),(1893,1139531116342124698),(1894,72544220056416836889215118),(1895,34457559077345613054541847),(1896,111829881547431942942285874),(1898,126458200178759),(1899,138548934877277),(1900,986403777652408444),(1901,109412029908202684592807978),(1902,109415387251655096578826282),(1904,85771571437601),(1906,123707340349585),(1907,1013397337870090382),(1908,72544220164529619514024140),(1909,128656753508535),(1910,14430101654),(1911,14430101687),(1912,65289853522512868277403784),(1913,8302021239699354034383),(1915,13651540942794041221170),(1916,8302021240799134081227),(1917,118211795869872),(1918,8966171583096624423118),(1919,73450877631245545411035336),(1920,118211392823450),(1921,15100797081),(1922,65289816399338940839149704),(1923,136351656902713),(1925,12765561280206010277919),(1926,27808651527885493341773846),(1927,10671570977),(1928,14497275987),(1929,5866771765250040143951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457767,get4 s2457767 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457767 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bf641984ff1121 0x57c52d87db07a5 0x296a0adc3c302b6 0x1d544f583d302ba) (w 0x56c23c87670ec6 0x63c57e415b8786 0x56c4258173032e 0x1d541e9804118ae)) (q (w 0x296c07b83810ece 0xcd423c876313d6 0x5762e583c309a2 0x326441981011811) (w 0x1ffc1f983ef1122 0x296c020802d02ba 0x27ac69683d30fc2 0x315c3b387630eaa))) (q (q (w 0xf0c13b887708f2 0x172c1c0815b1096 0x27420aec33509a2 0x27b4058849f063a) (w 0x5dc68980f71032 0x33da0afc84b014e 0x21dc69188330322 0x13440ad884b04ee)) (q (w 0x1ac444d431d814e 0x35a43edc49907df 0x224427e83f3113a 0xcd42e58381063a) (w 0x25e4448431d82ba 0x16f441984ff009a 0x9dc43b831d0ffe 0x172c1c0815b1096)))) (q (q (q (w 0x574053833509a2 0x64c6218890863b 0x56c4258175032e 0x57405384d10b96) (w 0x26dc0b18b590082 0xe0418e84db0ee6 0x125440c49ed866a 0xfcc4488d1302be)) (q (w 0x58c4f687ff07d2 0x316c3b98041136e 0x29c18e84db16b2 0xe040ad884b02ba) (w 0x57626883350b96 0x4cc5ac80610799 0x11e405580d31546 0x1dcc3758755136e))) (q (q (w 0x125423987790eea 0x297c44d4061893e 0x398a069c4a10936 0x1dbc35b80bd0f02) (w 0x126c239889b1032 0x22646c18427046a 0x3dc0638d2b04ba 0x223c08a883309fe)) (q (w 0x2c343ff41338236 0x2e8a0afc1790312 0xb3411acce1160a 0x20cc0af8133111a) (w 0x1845e54133822a 0x109c2398773136e 0x223444588931daa 0x109c03089ee863b))))) (q (q (q (q (w 0x79412b8da480c3 0x2c44318ebb055a 0xcb400b8a7f16b6 0x69c18e81cb00c2) (w 0x21dc445817901a2 0x5b40b580f704ee 0x22642138125023e 0x18602f888f111a)) (q (w 0x65444883f309bd 0x222c0bc80611032 0x1dbc3c08125023e 0x223444c842708e6) (w 0x360a030c88f01ee 0x64c44888190936 0x226403087ff032e 0x223c44680f702f2))) (q (q (w 0x218a030c125023e 0x34fc4b780b10266 0x224424d8ac5180a 0x5e408d8197111e) (w 0x79607b827710ee 0xc766fb827d0acd 0x17a42bd83c70bad 0x225c44e868114ce)) (q (w 0x1aec35a81ed0462 0x149c0b0822f045a 0x1dac3b386f70da2 0x21dc18e841f08ea) (w 0x36e444a8a7f04ee 0x2bc02781c7160a 0x79442587b30342 0x9dc43b817901a2)))) (q (q (q (w 0x1eca0d0c12501ee 0x206406e8193160a 0x68613b88770342 0xf842f38d7b0d55) (w 0x16a4445889d1302 0x79644a8c9b1306 0x1f3c20f876108e9 0x169c2c5867d1bee)) (q (w 0x79444989f90b4a 0x128405782ad0026 0x225c6bb889b111a 0xb0413e8a2904f2) (w 0x159c11882411b5e 0x212c72a822d1cb2 0x2064157895b0f66 0x79613b887701ba))) (q (q (w 0x91a18ecc51111d 0xfa611681e583ca 0x28bc00c808d0769 0x36c06c85d90a9a) (w 0x1b8429389eb0f9e 0x1dac3b387630ec2 0x2bc2138c510a92 0xe8c2b8408d8302)) (q (w 0x28bc02180190136 0x36c06c85d90ba6 0x1b8429387cf02c2 0x1dac3b387610dee) (w 0xcb471140198302 0x20cc445801908ee 0x28a407b8119139e 0x1ffc0c0808d111e)))))) (q (q (q (q (q (w 0x8bc11681ed0482 0x2b3444c857d07d2 0x6bc160827d1136 0xabc44a87b3035a) (w 0x21dc4ad85871126 0x37440c80af04ee 0x9dc43b85671096 0x226c16085668033)) (q (w 0x9dc43b80190942 0x6606e88190f66 0x10e19689f912d5 0x1ffa046c9c307a5) (w 0x380c11e889707ea 0xe0444a81fb13aa 0x9dc43b83d307a2 0x29c155409b8f66))) (q (q (w 0x26c3a989b708f2 0x6ec5ed8899084e 0x26e13b88770f66 0x25ac02181e31c15) (w 0x22541c0815a8087 0x10c04d804112b6 0x223421384d11096 0x1ecc0dd8bdb1132)) (q (w 0xf82021c27710ee 0x6ec6de409b8f7e 0x2c0404d415b8f66 0x222c0ad81fb00b6) (w 0x1ecc0dd84d10086 0x1eca021c27710ee 0x34920adc0131bca 0x1ec430c8a670b52)))) (q (q (q (w 0x225c1bc85d91422 0x8c411f836507c6 0xbc46c8805b0f4a 0x15f40f682a70556) (w 0x1ecc0dd8bdb1132 0x1694449827710ee 0x2254021888f02b6 0x1ecc0dd8bdb0b16)) (q (w 0x26c20adc27710ee 0x56c153816185e2 0x21dc3d981bb17b6 0x10e021888f04ee) (w 0xaac0218ab70f65 0x21dc5ab87b30376 0x6ec6eb87b304ee 0x1adc44d40438f66))) (q (q (w 0xe8e213815c82b7 0x22541dac58b1522 0x21dc005801312b6 0x334446889904ee) (w 0x9dc43b8b051b82 0x370415543e98f66 0xfa63d983e9092b 0x2ada24ac4950f65)) (q (w 0x71c005895b02c2 0x9dc43b87b30786 0x2c1406681c7054e 0x21dc1f4888f092a) (w 0xa9a1f4c7b304ee 0x71c6de81f51b5e 0x1ecc1f4888b0086 0x2c52021c27710ee))))) (q (q (q (q (w 0x34ac3d943e985fa 0x127e00789f8892b 0x12ae25585670bfa 0x225c44883f517f1) (w 0x206442586b70d72 0x1b5a2a4c04301ba 0x12843248477137a 0x226415785491136)) (q (w 0x9dc43b87b304ba 0x10c06e8819015e 0x326c26e45499096 0x206405782af0942) (w 0xfbc02180dd1096 0x3b543ff8549113a 0x6402d804f1116 0x95c12e84ab1126))) (q (q (w 0x21dc3d98495053a 0x10c06e846904ee 0x57464f889487df 0x9dc43b84d1084e) (w 0x349c44b45499116 0x19ec2d486490baf 0x17f602182af0cfa 0x159a36bc6491139)) (q (w 0x10c24a8257053a 0x1bae13b88770f66 0x2252344c6890085 0x1f3c4ea87bb1ae2) (w 0x226c16a85fd03be 0x35f4247841f0d12 0xfbc44686eb121e 0xa7444c84ab1126)))) (q (q (q (w 0x1254124825d04ae 0x3743d9827710ee 0x1ecc55b829d8086 0x1f3c3b0847687df) (w 0x12ae005829c892b 0x4c2d1862303c9 0x12ac116801903be 0xfbc0fa8d77111a)) (q (w 0xa7c150827710ee 0x6602187b3053a 0x169c2dc872d112d 0x10e11685a10462) (w 0x13f444885091029 0x1dd4368804283cb 0x162c26d88931136 0x189c21383a31552))) (q (q (w 0x1ea2021c8950702 0x8bc2d281ed0af6 0x225a14ec15d1126 0x188c50884cf10ce) (w 0x7b42d1890714c6 0x15ec2c38c75045e 0x21dc0098011112a 0x51444b42a184ee)) (q (w 0x8bc0d882eb047e 0x440b5879b18ea 0x9dc43b8d4303ca 0x18f412d86470032) (w 0x79414e841f0c8a 0x6413b88771a86 0xa8400880131af2 0x218c0f280431132))))))) (q (q (q (q (q (q (w 0x21dc6a1816b1af2 0x44447889504ee 0x32f444580bb1032 0x19ea021c0190026) (w 0x226c78384a1092a 0x25ac31e86470cba 0x4405384690b4a 0x32f444580bb1032)) (q (w 0x10c44e80190026 0x22541da8898828b 0x224c20f815c853b 0xa7444a85a5028a) (w 0x440098cbd1116 0x26ba0a2c019111e 0x169c44d8f071052 0x168c35886b50bb2))) (q (q (w 0x15ec2c3822f03da 0xe04021889d028a 0x4c05d8cbd1116 0x225400c8d790022) (w 0x101c50f4043911e 0x9d40a784e50a52 0x6c4123830905ee 0x516630827710ee)) (q (w 0xbdc3dc85e9131d 0x6b411f8261112e 0x1e6c63a8231028a 0x5ac44a81791af2) (w 0x6413b88771a86 0x350c05d81a70ffe 0x224400c827710ee 0xe5c194843c829f)))) (q (q (q (w 0x53c03d89d3143e 0x224424d8a9b18ea 0x4c0bc80a708d2 0x5ac02180bb1032) (w 0x6413b88771a86 0x350c2bb87a4829f 0x53c4d8827710ee 0x646a1816b08d2)) (q (w 0x53e13b88770086 0x15b45358437146d 0xa7613b88770032 0x2d94533841f1db1) (w 0x8fc3b086d1112e 0x59c0a287810f0e 0xa7444881a70936 0x31d41f1807b0462))) (q (q (w 0xf0c3d283650f36 0x5ac0bc8d7910c6 0x21dc02188951a86 0x2ec40c814f04ee) (w 0x90444b41458032 0x59c1f983f10ffe 0x2d943b08c750f02 0x350c0bc88630936)) (q (w 0x2ec40c827710ee 0x299c542414f8032 0x25d476a429d9122 0xa743d8876108f2) (w 0x225c12383f514c6 0x1e6c63a82310d76 0x22546bc80a708d2 0x22440cb87ff0026))))) (q (q (q (q (w 0x5ac50f841f029e 0x350c0a2888b0086 0x352400c827710ee 0x31c13b88771af2) (w 0x46c68d80438032 0x223c00c827710ee 0xfcc68a8896828b 0xd6c2b8414f87ea)) (q (w 0x140c250806b1ad2 0x40c09681010a0e 0x6440ca88331032 0x5c40bc89131122) (w 0x1e0426d84e301ee 0x1d444f286dd13d6 0x11a400c83cf0eb2 0x51421384d10086))) (q (q (w 0x9240a1406b829e 0x22740f286491466 0x51421380190d6a 0x40e3de827710ee) (w 0x4542398d231065 0x21dc081817101ee 0x109c021801904ee 0x5c2081c9eb028a)) (q (w 0x9dc43b8d430266 0x2ac40c41438032 0x13e44198aa31b3a 0x21dc0a2813309fe) (w 0x18c2055c01904ee 0x28bc32587190512 0xe0c13b8aa30d92 0x218c055847282e3)))) (q (q (q (w 0x31440b880b7011e 0x1e141978761120a 0x5e448989e90f02 0x40c44884990286) (w 0x134402184690032 0x1ac0a78145084e 0x370a035c7bd13d6 0x22440ca88190162)) (q (w 0x21dc4318d431226 0x1344234801904ee 0x9c469a40ab828a 0x3aec15685a301ba) (w 0xcb476a80ab0396 0x1e0c3a8876307a2 0x11a400c814f00d6 0x1ae1e1866d0086))) (q (q (w 0x1692055cb0d0031 0xcbc0b840dd8392 0x1d843dd8905126e 0x5bc14387810f0a) (w 0x3b0c6c184ff0202 0x63c448874b1066 0x640bc81970326 0x350a080c145084e)) (q (w 0x9dc43b81010156 0x224c2c485488157 0x4061e18627028a 0x168453186231b31) (w 0x72c4ad822d0b16 0x1ffc03580410202 0x189c13b88770156 0x256c65e406b8cda)))))) (q (q (q (q (q (w 0x2ae02e81cb069a 0x2a12081c4991909 0x12844eb88631552 0x40c44881951032) (w 0x4540ba883302f2 0x21dc4ed805d01ee 0x109c268804304ee 0x1ac4458019028a)) (q (w 0x72c6738d4280d7 0x11a41e1810100c2 0x189c0a284d10086 0x21dc02b81151066) (w 0x2252030c01904ee 0x199c4ad829114f2 0xcb400a837910c6 0x20644e98a7d017a))) (q (q (w 0x360c4f1849b07c6 0x1cbc05581791126 0x1e7c3c080611116 0x13fc23987750ede) (w 0x3dc08a80571066 0x10c00c827710ee 0x514213862709a2 0x15c00c40619122)) (q (w 0x10c00c806102ee 0x226c35c806b1136 0x23e473b406180d6 0x137c44a8781193e) (w 0x6843ff83f315de 0x3dc08a883309fe 0x134400c827710ee 0x5dc0bc83c3028a)))) (q (q (q (w 0x6cc0e5889312d6 0x10c7138d4308d2 0x1ae13b88770032 0x2f600c804302ed) (w 0x13fc57781a10ffd 0x2f407b81151066 0x10c7138d43028a 0x1ac4ad88950032)) (q (w 0x9dc43b80611132 0x79427f8e80817b 0x2242080c01904ee 0x1ae400c8057017a) (w 0x1141b1867c817b 0x1b843aa87cf01b6 0x11dc3b587670ec2 0x12840a2833502ba))) (q (q (w 0x298c1ba8028808b 0x1040e585a3002e 0x10c69683cf065a 0x227206dc1450702) (w 0xef409586b514a2 0x1b844f589cb01b2 0xfd406d87590ea2 0x11444986bb112e)) (q (w 0xe044318f070162 0x65c3ff8179028a 0x206425081911066 0x11644d8019032a) (w 0x36613b8e2710ed 0x36402281e51509 0x11600c81450086 0x21dc6a18e2b02e9))))) (q (q (q (q (w 0x36206dc01904ee 0x326c6a641038086 0x2c464f85851126 0x128408188631e0e) (w 0x6540228819112a 0x1344021801901b6 0xf0c13b8877028a 0x1ac4ad40459136)) (q (w 0x1ae6bc827710ee 0x1cdc154813303b5 0x9dc43b801904ba 0x114448804300d6) (w 0x40e6bc817680d7 0x20ca095c0430032 0x21dc07b8115180a 0x4ac0bc801904ee))) (q (q (w 0x22541c080d91a86 0x114448849900d6 0x9dc43b80bd1136 0x18444c81450086) (w 0x36f41788e32808b 0x11a404d8587002a 0x18444c80db02da 0x1344022888b0156)) (q (w 0x21dc00c8043028a 0x2964448406b84ee 0x274c1bc83e31612 0x1ac4ad801514a6) (w 0x5b407b8179028a 0x2264022888b01b6 0x454419804300c2 0x276c00c827710ee)))) (q (q (q (w 0x10c00c80451116 0xd2c0b683de8087 0x32463c888a808b 0x640b68043111a) (w 0x3242ba848a80c3 0x1ae00c8043111a 0xb7c3b9828d1ad5 0x46c44780f714b6)) (q (w 0xf0c13b88770032 0x34b2055c8950afa 0x35341fa8b0f0f3a 0x2ac20f8b331136) (w 0x65c3ff88990afa 0xd3c449832d10c6 0x1ac00a895b112a 0x2234166823502da))) (q (q (w 0x6408d888f0086 0x2ae030827710ee 0x123c44d8f071499 0x107c57a8b330c7a) (w 0x1d4c4f5890514b6 0x225c1fa8d2d0ea2 0x46c44780f70d76 0xf0c0cb87ff032a)) (q (w 0x161c44a832d00c2 0x8d40b6801512b6 0x21dc035834f059a 0x10c446801904ee) (w 0x3aac6a140618156 0x10c45e888c80d7 0x32408140ab8032 0x223403580610156)))))))) (q (q (q (q (q (q (q (w 0x9dc43b80190086 0x2234064801880c3 0x107c6a740ab8086 0x2f600a8a750916) (w 0xaac5d18d9502ed 0x10c44682cd04ba 0x2ac13b88770032 0x36600c80ab0206)) (q (w 0x2c243ff83f11ca5 0x22440bc838115de 0x1ac0b680f700c2 0x20cc1788043111a) (w 0x36408d888f022a 0x36e13b88770032 0x256c0e5872314e9 0xf0c06d8895193e))) (q (q (w 0x1ac06c816d0236 0x9dc43b8043111a 0xde458440db8032 0x114081ca5307c6) (w 0x223c06d888b0696 0x3dc08a811b1066 0x2234035817901b2 0x9dc43b80190086)) (q (w 0x223a06cc0611122 0xd2c02288330206 0x5e407b81150236 0x224413b887700d6) (w 0x64021888d00c2 0x2ae0558176808b 0xefc4458cfd008a 0x64021888d01b2)))) (q (q (q (w 0x3a408082f6808b 0x184448817902a6 0x3646398895008a 0x1ac0c787ff024a) (w 0x9dc43b8043111a 0x139c3ff40db8032 0x184448804100a6 0x20cc6398895008a)) (q (w 0x364683888f01b6 0x21dc00c8043111a 0x2ae00c80ab04ee 0x206444b86ad02b5) (w 0x1dbc05f83f10f02 0xe042a587ff1612 0x3dc022817915de 0x10c446806b02da))) (q (q (w 0x223c08a883309fe 0x21dc00c80ab0236 0x116030889104ee 0x11444a80bd12b5) (w 0x5b4419888f09fe 0x3dc08a811b02d6 0x5e403088910156 0x64021888d00d6)) (q (w 0x50200cc27710ee 0x3fc7404043884e 0xf8c1e64045821e 0x1ae02383ce80c3) (w 0x2382055c42709c5 0x1dc427140bd8afa 0x3661d78394817f 0x36e16582c90361))))) (q (q (q (q (w 0x218a074c30f05f1 0xb9a080c8190162 0x11ca081c20d040e 0x2b7c43e412b884e) (w 0x25641f041339072 0x51624d87f08287 0x53e2ef83ad1685 0x15ba0aec23b1a11)) (q (w 0x5be317816d85a6 0x11d20b8c6d10d51 0x3a420c9c4a1015e 0x142449941a18a12) (w 0x8d60fb8e4083b7 0x1d5c0b4847107a5 0xa3666985c28513 0x1404271854d1ccd))) (q (q (w 0x2a7c19789eb0a0a 0x109c1c087af0b86 0x5a41e584788523 0xe4c27a429d89c6) (w 0x13c00d80848543 0xb2e38d86a88553 0x265a166c52f1ce1 0xa1a010c0210182)) (q (w 0xe042a742df89fa 0xd8e29386a886b7 0xe562f4856115cd 0xf741ef838d1959) (w 0xfec26f43a392ae 0xefe1f88166876b 0x36f21f7c62b09c5 0x1d5c35244958396)))) (q (q (q (w 0xb2e1c082ca8957 0x240a07cc0f902c9 0x27fc52d44e789fa 0x141e1c084e28a07) (w 0x21a4432886f084e 0xe4c1de888e8a5f 0x2c3c449454986f2 0x48459b8a588a9f)) (q (w 0xe4c063817702ea 0x15b454083dc8adb 0xb9c2f38b228adb 0x21da2dcc30318ee) (w 0x1b544e585b9166e 0x5e426f878d0f06 0xf841f180c702ea 0x137a2dcc0f707ba))) (q (q (w 0x540af83df07c6 0x15243b787811c52 0x2b3c07b88330b72 0x22742b688911dae) (w 0x2b3c2dc83930242 0x20cc2b688911dae 0x7b46de415f913a 0x54156824905d2)) (q (w 0x1b543b7854907c2 0x126c143878d0f02 0x6340f288911032 0x5d444681790322) (w 0x21dc44780c718f2 0x2b3c07b8115022e 0x1d020afc89d02be 0x21ca0f2c491092e)))))) (q (q (q (q (q (w 0x12ac3e645499232 0xfb41f387408adb 0xfb624d816687cf 0x1a922dcc5131205) (w 0x18ae19a85fd95b2 0x1fb2318c2770fe1 0x160c2c946458c92 0xc1418386c68c97)) (q (w 0x199e2be88fc8cbb 0x27ea344c2150361 0x642e146ad99b6 0x1bae1a08c7c8dbb) (w 0x1c6602a800907bd 0x328238dc7690d49 0x17621d9c98b0766 0x262c2bc436386c6))) (q (q (w 0xf7c1d986028e47 0x1fa1d9c40d00aa 0xebc02a803f0e32 0x180c1d985790dd6) (w 0x8e4206805507be 0xece05c8862875f 0x1b8a375ce951121 0x8fc6544719849a)) (q (w 0x11e422284308e97 0xeb45d5475188ee 0x9dc0568a988ea7 0x1dc64e481668ec7) (w 0xe4c478477388ea 0x1ce03d80728eeb 0x1de605c89b91849 0x95c7018d5f0451)))) (q (q (q (w 0x5be2be816e8f0b 0x11d23c3c3f11259 0x3b4444f479d8f86 0x228445588a7114a) (w 0x3afc37588528f53 0x1eee50388ca8f73 0x26dc29a8dcf08e9 0x299c4b847bf8ade)) (q (w 0x15a475f87bf1d36 0x1e9436883e30c2e 0x8c417881610d52 0x1ac44468ab7112e) (w 0x644ad86b71b22 0x31c15180a704ba 0x334060829f1b2a 0x39fc2f48e9a82c3))) (q (q (w 0xfc462987f10c2e 0x266435486d11d7e 0x2ae23e1c0190d4a 0x234445f88cd0522) (w 0xb4c3d487c310a6 0x162c11885a50ade 0x256c04d8d91112e 0x7923e1c88d0032)) (q (w 0x1ac43e147cd8d96 0xa8c124866d0d6e 0x334060829f1b2a 0x31c12e81610026) (w 0x217c5c9861482c3 0xc74446429f90b2 0x58635c81608547 0x214a18ec8b9119d))))) (q (q (q (q (w 0x368c46747c39aea 0x372436e48019002 0x205642d8855140a 0x259a41cc1fb0bc1) (w 0xc6218ec31d07e2 0x13f4288485b967a 0x219e1fa83d08a23 0x184a455c379155d)) (q (w 0x2cfa45cc35506b2 0x11da3ccc1530f32 0x234624d88bd8162 0x6c247cca630b8d) (w 0xa5c15681df04e2 0x395a48cc1c7045a 0xf7a499c1b10376 0xaaa4b7c3e1075a))) (q (q (w 0x107c0b1416182c2 0x2c3108a1692e3 0x7341a687370b46 0x5400987368c43) (w 0x260e005895a9303 0x38242c381c70e6e 0x1acc35b888b0c42 0x2a9434385c88c43)) (q (w 0x303a4aac9550b46 0x18fc34084eb0d46 0x9741cc8587150e 0x377c35e46a3960a) (w 0xbec08f8311061a 0x28ec71985dd12c6 0x25bc1f089550d46 0x334063800b07be)))) (q (q (q (w 0x2604582825d0022 0x286c08f49979c4e 0x974156872f0382 0x258c17d80e5156e) (w 0x260412e8a3b0bba 0x7344aa49af960a 0xf842bb89af0d46 0x260412e83df12de)) (q (w 0x2c144cb86b50d02 0x25560068e9c8d47 0x18fc34086650acd 0x12844fb466584ba) (w 0x169c34388ad0d03 0x6433285870b46 0x256c40d889f055e 0x260439b80c1019a))) (q (q (w 0x1a8c0e38955160a 0x223a310c62112aa 0x224c44688991da2 0x5bc44c4665912a) (w 0x34120b7c8951126 0x6bc32646a385de 0x206e24c891a8c9b 0x193667d864d0c15)) (q (w 0xf824c0c1cb1775 0x265e02d834b071a 0x59a4d7c499050d 0x58415349bd8932) (w 0xa9e19a897082c3 0x1ccc35583b10c15 0xbdc27784f103ea 0xec635886b305f2))))))) (q (q (q (q (q (q (w 0x3040e082c30549 0x70416281608c17 0x12141a58aa692e3 0x198c21b86409387) (w 0x273e7658d0c9393 0x2ef24eacb7707a5 0x5f43ff49d78622 0x1baa0bec8331096)) (q (w 0x9140e146eb81a2 0xb360ce82cc8387 0x29b24f1c277163d 0x67c1d749e9864a) (w 0x27b600c8a24875f 0x14ca4ffc2771531 0x193430345338636 0x60e0c184d48c0f))) (q (q (w 0x5ba07cc31b01f1 0x64603416f8032 0x135625e8bb28637 0x193619a80470ef1) (w 0x346a502c05b1bf5 0x45c50c4a078176 0x78c02d8ea89423 0x28661a6897504aa)) (q (w 0x313250dc0b915b9 0x3302512cbdd069e 0xde40304a298602 0x203e407885e80c3) (w 0x1fc474d85b91021 0x28be2558dd89023 0x207a526c3ed1031 0x137c24d8e9b09fa)))) (q (q (q (w 0x21a252cc46902ce 0x158a52fc81f015a 0x78c6544a6d856a 0x43c43c4a79992e) (w 0x141a43cc84d1142 0x1d8c43f4507821e 0x214c45f886b1042 0x29fe0fb8d048ec7)) (q (w 0x240a540c1d91621 0x23223d9c7b30f86 0x15a416549439286 0x2a1645f88a3119a) (w 0x252548c3f31205 0x2acc447409584ce 0x1a94369884b10ee 0x29dc47242678032))) (q (q (w 0x2a6e59681649533 0x21da3d9c7b310a5 0x223c44587ff1c3a 0x2ae600c884b1553) (w 0x2062562c4fd115d 0x48c0a54acf895a 0x2b1656288a095b3 0x35840e38d7d0459)) (q (w 0x1aec32082590d7a 0x58a56ec6b30c6e 0x63c5864adf866a 0x13c467184f495cf) (w 0x15e44c3883295df 0x206444884f70a12 0x291a57ec48f0942 0x28541c98373134a))))) (q (q (q (q (w 0x12bc15b893e948f 0x3c0444642b7894e 0x20cc0c688190936 0x5e400c87f10b72) (w 0x126c76344a787c6 0xf7c1f187f1091e 0x5ac08d8a35002a 0x206402e81790032)) (q (w 0x1e9453244af9122 0xec249fc05d07ba 0x1ec27281a70622 0x31d451a889d14a6) (w 0x276c52e84a70026 0xec602e893f1122 0x46c2758a7b1469 0x3b621d8c05d0762))) (q (q (w 0x269444881a7094e 0x31d451a807b146e 0x281c1508a5d0f4a 0xa8602e89db132a) (w 0xa6c124824d1a8d 0x15cc4e1888d0162 0x5ac43b8819095e 0x25bc1ef85870366)) (q (w 0x1b3c00a8a5309d2 0x71c43181cb0ade 0xa8408d805d146a 0x1f6c44644a78032) (w 0x1fc476b848f090a 0x129c0ca889109be 0xf7c2b083e30f02 0x17400c8a35002a)))) (q (q (q (w 0x5ac0bc81170236 0x24ec26f416b8542 0x8bc448830303da 0x5427b89a5113a) (w 0x251c478852307c6 0x5ac1c985e51476 0x21dc07b805d02f2 0xa8408b88330236)) (q (w 0x121651d8a3482d7 0x1cbc253c0110026 0x174150811b02d6 0x28ec2bb83b082d7) (w 0x24fc4ed8a070026 0x3ba2150c16b00ba 0xdcc1ff84370b12 0x123c3f843b19c5e))) (q (q (w 0x6b40ef80a51842 0xf8c00c8a0f048e 0x10dc2c440a59122 0x29430f84010bbe) (w 0xa5c03d83b1034e 0xd3400a822d146a 0x5ac275893f07c2 0x5e402e811b022e)) (q (w 0x46c25340a58542 0x174052817302ea 0x138c4cf82e8814b 0x38ca0b5c427049a) (w 0x5ac44c86e30492 0x22340f685dd10ee 0x44064822f12b6 0x2944478a5306f2)))))) (q (q (q (q (q (w 0x31c431817301ee 0x5d4009805d02ea 0x544ad416b80ba 0xec602e8ecc8543) (w 0xec40fb8a81048d 0xec602e817500f6 0x2152253ce971151 0x2242257c86d0172)) (q (w 0x2d5431e45739dc2 0x225c1f8888a8c3f 0xf341d087ee8fb7 0x33cc69c84ae8fdf) (w 0x58c668847502c6 0x24ee0c68ad091e3 0xa1c0b383eb1c09 0xacc05b8a2c927f))) (q (q (w 0x267e11e81b0816f 0x28de6aa89c38472 0x8ba52ecb4d14a1 0x29c29f4a658396) (w 0x13c00d8c1494f7 0x27661bc89d89603 0x226a2a4c6830a91 0x2c2644b889318aa)) (q (w 0xf4a588cacb0a95 0x2c3a58ac6a90eaa 0x3b258fc3350afa 0x20c213dc0f304f6) (w 0x379c43e80ff1bda 0x140e56585029063 0x224a144c6d30511 0x224a565c89712e6)))) (q (q (q (w 0x21a2591c047145e 0x319476a4b2d9cde 0x2e44394b33865a 0x22c458f88c0966f) (w 0x164a59fc8c71186 0x2a644694337866e 0xe9c2e84a99915a 0x73c2ca43a7873e)) (q (w 0x4b403641d783ae 0xfec36d8999076a 0x10d425b848680db 0x220c2be8880825b) (w 0x2d3669d886e8db7 0x1bca5aac4990fe1 0x2b841f980471a5e 0x2d6600a809a96af))) (q (q (w 0x2dde02e8b5b845e 0xd9e60e83670655 0x2dfe0208e5110ed 0x1c844c28ab30532) (w 0x642b280190dee 0x2b42aa86eb1e0e 0x39125c0c81910c6 0x44404589b5005a)) (q (w 0x1bdc3708721130a 0x19244dd867b0fb2 0x12b400c86b3113a 0x22e05685550dd6) (w 0x261414c89b516fd 0x2b400c86f70e42 0x261602887fe8dc3 0x225c3ed83bb0bca))))) (q (q (q (q (w 0x1e340b383e30116 0x12b45c0888f0dc2 0x1bac78388631136 0xf4a045c8190aaa) (w 0x25ac58a43bb8eae 0x10e46be46e18032 0x2d5c4aa83b2962b 0x1ffc00c81851552)) (q (w 0x2c8c6a64b579116 0x1c6c23c4b238032 0x2d5c591889096ff 0x13c02d87ff1116) (w 0x3c3218893111a 0x2c8e02b884b001a 0x255443189fd125d 0x16c3ff81811552))) (q (q (w 0x212c4498019009e 0x2064247888f00ae 0x122c25d889b18de 0x3c3218b230016) (w 0x18ec63944bb801a 0x3dc0878877193e 0x16c3ff888b0efe 0x15c4258019009e)) (q (w 0x122c2478d7d111e 0x12ec4488b230016 0x23ac44644bb801e 0x1d5454d8cef091e) (w 0x1dfe00c81650de6 0x1dfc1f9804f0ffd 0x224c02b884b0082 0x3c32184bb1116)))) (q (q (q (w 0x2b7a3bfc05b001a 0x1d340f2838b011a 0xe2e2558cee811b 0x31c4085808d07ca) (w 0x1de4431873710ee 0x11b4143408d8032 0x279437b8781027e 0xde427b83d30eb2)) (q (w 0x23420f84f509de 0x172c020877f01ee 0x15c425800b0032 0x222c449888d09a2) (w 0x190c25d8b151daa 0x23602d800d001e 0x13d41e9c3790dc1 0x2b7a27acb150082))) (q (q (w 0x1dfe00c87598e36 0x13b439b85210239 0x27cc2a8837910c6 0x1dfc20f84f501ee) (w 0x3400580190082 0x2c54446884b1126 0x1bfc32545519122 0x1c9c1bb89d10b4e)) (q (w 0x13b41f1839f06ba 0x1f543aa837919de 0x3dc37886f313e6 0x11b422284f5027e) (w 0x172c3138041083e 0x223442580030032 0x154424788911126 0x222c58a8ed5011a))))))))) (q (q (q (q (q (q (q (q (w 0x190c02b84bb00b6 0x592236c00d001e 0x13d64258019167a 0x13d407b83d309e1) (w 0x159437b89e287a7 0x21dc1e985211066 0x11b43bc88630e6e 0x222c76a808d1122)) (q (w 0x2c00c804100b6 0x2c5444680571096 0x3400786430976 0x5ec2648f04811b) (w 0x5e428d85210e4e 0x15e41f1838a87a7 0x27540b4438b8032 0x1dac3b386f70eaa))) (q (q (w 0x107c3ac446d88ee 0x2bc40c898b14de 0xf4c1c5848f08da 0x64523888b1daa) (w 0x190c449888d1096 0xafc0d8438b82f2 0xe2c0278cf487a7 0x15c25d8b15011a)) (q (w 0x2c0068003001e 0xe04370408d8082 0x15e21c5c88f112a 0x223a236c4c9080a) (w 0x10407b84c99b12 0x30940888ab309eb 0x31322a8c0b90032 0x2ce2325c59f0d0a)))) (q (q (q (w 0x154443b46e189fa 0x1bc600c87f08aa3 0x1d9e44d87598932 0x1d9a3b5c3e30eb1) (w 0x1aec44883e319ea 0x1dac44d47678d6e 0x1de635d88910d6e 0x22440bc818b1a79)) (q (w 0x1d9c3bc818b8ffe 0x31d40ba47678d76 0x1894029877902f2 0x14e46a547798ece) (w 0xabc5ae827d08aa 0x3ac00b80ed0362 0x31d40278b0106a2 0x6440e801b1aa6))) (q (q (w 0x34343dc80a11136 0x1acc44e862502f2 0x1adc44d849908d2 0x105c20786bb1122) (w 0x1bc43bc87670eda 0x224435b889b0932 0x22421a8c3e30d76 0x105e1f186bb0de2)) (q (w 0x1d9e0278a3d1365 0x104c20b84ad1032 0x226c35d88910c4a 0x105e1a8888d0d6e) (w 0xcb4425804707a1 0x223c061848b1422 0x12b441984fd1032 0x16e44818757091e))))) (q (q (q (q (w 0x222c00c86a50fe2 0x224444d889d0ffe 0x1adc35d841707c6 0x105e1a8888d0d66) (w 0x223420b8efb0801 0x33d220bc62506a2 0x1d9c3dc418b8316 0x5e40c58413166a)) (q (w 0x1aec1a8888d082e 0x6c747418b8c4a 0x53613f814c86a3 0x30440c87b90289) (w 0x9fe44881530032 0x2c220a2c6eb0289 0x165444e86110d62 0x15f40d98aaf0ba2))) (q (q (w 0x345c00d8893002e 0x1e7c29381451032 0x642b086a90f62 0x225c13f889106f2) (w 0x36bc17b414580a2 0x70443b81991cd6 0x43c02284f71d0e 0x138c26d801701ee)) (q (w 0x227440c87770036 0x109c55081830d4a 0x51444a8393111e 0x9fc44883790032) (w 0x103c20680511132 0x1441f083df07c6 0x20cc050836c828b 0x123c05780ff1032)))) (q (q (q (w 0x1ddc49b847909c6 0x223c21386a50ed2 0xdb60288c9484ff 0x2bdc2f2837904fd) (w 0x9fe44c80510032 0x18140788e4f07a5 0xd9c29185df08b6 0x226a1b3c32b1832)) (q (w 0x24da209c499163a 0xd9c44784130e36 0xf544488bf91032 0xcac13f83e3081a) (w 0x162444c888d11fe 0x4c1b6801900a2 0xd341a080150012 0x34c23b427f865a))) (q (q (w 0xaac1638819015e 0x1da43cf8b0f1136 0x22542be86a50d52 0x224c1b6889704fe) (w 0xcb41a680150026 0x22644468019028a 0x223c74389ee815f 0x3dc44c832d014a)) (q (w 0x22346ae88190936 0xf7c03b8738828b 0x276c0cb8891028a 0x212c0638d6f15ce) (w 0x1ee203bc051015e 0x28d2057c1791ade 0x5161e186210b96 0x212c3528afd1d25)))))) (q (q (q (q (q (w 0x223c44e889b13ee 0x1ad435c89fd12f2 0xabc0a288950726 0xf7c1bc80130556) (w 0x188443b801915ee 0x103450b88930786 0x71c44680511122 0x35740bc8a4c828b)) (q (w 0x197c34641979ade 0x123c24c889b058e 0xabc565889a84ff 0x3b4075827f0996) (w 0x6c57180a10b8e 0x1ee46868d170182 0xd9e2aa801902f2 0x345c57185c704fd))) (q (q (w 0x59a13fc0d31032 0x65e13f819706ce 0x4841c984370a45 0x31c573815f13b6) (w 0x57e1e1862100a2 0x251a13fc0190ac1 0x9fc3c043678a52 0x100c4ab819706db)) (q (w 0x65e1f1840f0812 0x2b0444d8d271595 0x20643bb8413058e 0x212c08781830d4a) (w 0x21dc614815f111e 0xd0457b83790c42 0xabc1e18019142e 0xf7c00980150556)))) (q (q (q (w 0x1444468145032e 0xf0c3108a3500ee 0x5140cb83df002a 0x57e028888d00ee) (w 0x57c195838f1469 0x2bdc1ef8341002a 0x1dc3108145032e 0x1de028888d0786)) (q (w 0x362421b83670239 0x43c271411d864e 0x33244254145884e 0x1aaa0afc0f7021e) (w 0x109c44e88990d3e 0x175a0c1c4e31582 0x1dbc3c082df0a6e 0x2064448849b0306))) (q (q (w 0x63409c81910276 0x35bc4ed81790242 0xde42e587ff018e 0x57c0e38dbd0bb6) (w 0x4e643b8393111e 0x182c15282bf1d19 0xba440c82490182 0x7b437b86d516da)) (q (w 0x4e4425813b8aca 0x641c9888f02be 0x16c11688770ffe 0x4e677581c71b7a) (w 0x21dc3ff80190275 0x71c6de805b045a 0x29f40c583b08277 0x16c0e3822d018e))))) (q (q (q (q (w 0x60c09d884a8307 0x132209cc1391dd6 0x16c09c80f702be 0x257409cceeb10ee) (w 0x11e209dc88d00ee 0x1da4000809112ca 0x24d43528379070e 0x22642c58c471126)) (q (w 0xb5c44682850032 0x1884134888f112a 0x36f40f6805b0786 0xf0c3104001838e) (w 0x311c0b6866482bf 0x64000815f0b16 0x311c33388928003 0x225400c88990b16))) (q (q (w 0x57c44c84270002 0x159a000c88d111e 0x2db41528819057e 0xf8407b82f10026) (w 0x1a941bc86d315de 0x162c6238893126a 0x294310884b1132 0x71c6de81ed0002)) (q (w 0x4e409d889500b6 0x6444680770ffe 0x17a446e40018786 0x4e622a80ec80ef) (w 0x233c46687bb196d 0x57e34381608277 0x5b60bc8d6f19e9 0x60e35287f11b41)))) (q (q (q (w 0x22d446d89bd1195 0xab40f38dae832f 0x1e41ef42e98556 0x3341a58a0b002e) (w 0x71c116800115fe 0xd9e35b86b900b6 0x26cc4ab8753195d 0x5e400d80510696)) (q (w 0x39ca1c3c0c10f82 0x117403943b1857e 0x1fc4ab80a101da 0x1ce60a8039042a) (w 0x5c05083410999 0x6c40e080211806 0x35bc68683b100e6 0x5b4028801b070e))) (q (q (w 0x1ce060836702f2 0x22443ff8537112d 0x4e622d813882db 0x2ba1c3c0cd151d) (w 0x111c217407380e6 0x7d411d8228815f 0x2409c43d5838e 0x31bc20a84110656)) (q (w 0x5e4062848702fa 0x100e0bd8d0d097a 0x3143938d0b090d 0x5ec25e84030af2) (w 0x37a209cd0d02f2 0x15e439384131222 0x5e40bd84bd0806 0xdac78244139a1a))))))) (q (q (q (q (q (q (w 0x15e424384570826 0x100c0628c6f097a 0x3160bd8d0d02f2 0x14400d83af0109) (w 0x34340bc836b881a 0x3232201c17d02f6 0x2a22209cc73196a 0x2bd44464417835a)) (q (w 0x8b431185a088bb 0x2bd2264c1cb19b6 0x4466f44cd9d3e 0x336c0e58e0e8a6f) (w 0xdd40f485c88b8f 0x16a424c89f683d3 0x123c24c845c86eb 0x71c673817688bb))) (q (q (w 0x184606385d780ae 0xcaa333c0c11afd 0x2b4559468792de 0x1a1e1a486868dd7) (w 0x232a39cc99d09b5 0x175c5f547679026 0x3a322ebc0dd0026 0x1e8c1568a8104e2)) (q (w 0x2c4445147798442 0x38b4088477f919a 0x12644dd427784ee 0x204e29580fa8f83) (w 0x4243d5809309c5 0x11da467c6a50eee 0x260a475c3350932 0xad414c492f8022)))) (q (q (q (w 0x25961f885b892bb 0xa0a45ec4a11179 0xa724bcc09f0592 0x271214ec429016a) (w 0x1a1462e498384e2 0x78c0ec85a28d0b 0x26ce3af8750933b 0x8ec6e680e50361)) (q (w 0x72411487850e96 0xf3c2d3874e8e97 0x1ffc00783f50b46 0x36bc37e823906f2) (w 0x8c44ad804103be 0x7246de888b0452 0x36540fd874b112e 0x27123a5c1c912b6))) (q (q (w 0x1d2e0fd874b156e 0x169c6ef86811135 0xa5c2d18819111a 0x4c00580c11aee) (w 0x644e28dcd055e 0x27da14bc74b0392 0x83436346818032 0x1b54716861505c6)) (q (w 0x4d42b286e30f62 0x1a0415c8623112e 0x8c42d181ed0b4e 0x99463a8013156e) (w 0x72400c826317d2 0x1d2c14b824910ee 0xae62558866841b 0x1d2c1068beb1095))))) (q (q (q (q (w 0xb8c349862e841b 0x1b543de84530c2a 0x15942e18c710f62 0x169c2bd86e3026a) (w 0x212c2d185a503da 0x8c43d18013156e 0xb0435b8e0b112e 0x226c1318be904ca)) (q (w 0x7242c68019041a 0xa5c12488770b96 0x2234069874b1132 0x8343338818841b) (w 0x8644ef420d8e96 0x35440f18e8d0362 0x724674858504b2 0x1a2c2444263852e))) (q (q (w 0x3345f442978b36 0x834131874b0392 0x162c66d420d84c6 0x8340e48a35041a) (w 0xba47598c7484c7 0x72413181f51b5e 0x98e106858b131a 0x37413180131389)) (q (w 0x1ab206ec20d0b16 0x37606e820d0b16 0x1d02131cd9b08ed 0x31c424e849306fa) (w 0x223437189f706c6 0x7b42bd863b15ba 0x9c46b082291aa2 0x1cdc4e288770492)))) (q (q (q (w 0x225400c85a70016 0x212c02d888b041a 0x226c0e480dd00ae 0x3582171c49f055e) (w 0xba66e68e0b04b2 0x37417486b705c5 0x1ad459c889085c7 0x1aac35884f71136)) (q (w 0x8444468931113a 0x24cc31b863b052e 0x15ec4fc88770426 0x35440078955138a) (w 0x6411481ed18ea 0x37410688950392 0x5c46784211912e 0x1ffc44b80190b4e))) (q (q (w 0x27e419682b88427 0x225c00c82310426 0x1ffc02d888b05c6 0x6bc4aa81fc8427) (w 0x83410982290422 0x225c1fa81c901ba 0x1ffc02d888b05c6 0x2c0c4fc42119b2a)) (q (w 0x83c12381e303be 0x724108822d13f6 0x223420f89148427 0x31c6bb8df71096) (w 0x271444d8819146a 0x96435b827d057e 0x84c174823f0362 0x8444fd822d041e)))))) (q (q (q (q (q (w 0x37410681c90032 0x11c44542118ffe 0x31c42580010427 0xa5e0208a350e6e) (w 0xa5a15cc1df07a5 0x8443ff80dd041a 0xd2410942978392 0x78c06589f91096)) (q (w 0x724020822d1502 0x84e12c8d7683c7 0x83c14b81e30362 0x84402089fb045a) (w 0x78e06e81c90ffe 0x8f40d8821301b9 0x98a108c1e30472 0x128435289f70ed2))) (q (q (w 0x206444d8211111a 0x29c15782b90582 0x6c412c89c51b9a 0x37400c8239047a) (w 0x78e0f1881d03c6 0x2ab2108c1051065 0xfa417c421386f2 0x174c1bc81ed09e2)) (q (w 0x247a131c5e9155e 0x10e432d42978032 0xc0c49242b99132 0xb8e3248394857f) (w 0x2bd2174c4ab1a59 0x15f4413437d887e 0x16143bd8ca287a7 0x114e321889887d3)))) (q (q (q (w 0x125c2ae8d3f0799 0x1d5c19a862b08f2 0x274224fc6a50ed2 0x1382255c4f909f6) (w 0x22622cdc4fb07ca 0x328c5d946439986 0x207c25088c68cb7 0x199e23b8479084e)) (q (w 0x1c9a345c0ad1031 0x37621b4c0df06d2 0x29140d846ad808e 0x1d3e53a822e8e97) (w 0x174454f869111f9 0xe0400c86a90a4e 0x225417188968f0b 0x30c4d647bd913a))) (q (q (w 0x12f40d0888f103b 0x34340bd86b5113a 0x139432048679066 0x179c32388950bc6) (w 0x13dc63b869b14a2 0x15ec2a745e38606 0x10dc22c8b3313e2 0x356c20684151dfe)) (q (w 0x225248ac89b112e 0x19045378647072a 0x100c0f18ed49267 0x107c0b18cf310c6) (w 0x2234247898b1266 0x642b789b710ce 0x212c07e87290492 0x5ec35a889d0606))))) (q (q (q (q (w 0x100e68688971066 0x100c48a85e30af1 0x15bc3ea886702f2 0x92400c85610fbe) (w 0xc0c38e81ed0e52 0x3f40be86b5113a 0x343444b88331096 0x223a201cd0d0d72)) (q (w 0x1ad444e84030342 0x343435d88331a1a 0x178e35d8d0c8807 0x219e2bc83e31711) (w 0x13dc28a898b1bb6 0x19246158bc90d32 0x223435c889b0f7a 0x218c31480c5111e))) (q (q (w 0x1f7c4d089eb0496 0x1ca44b089050f62 0x225c2b785610b86 0x5e400c88990bc6) (w 0x2274181884b01fa 0x20cc686817b0d6a 0x1ae468640c58806 0x17240f380f48807)) (q (w 0xc43ad41e783d2 0x2e43c587991172 0x191c3498df710c6 0x16cc33b4515883e) (w 0x241421085150fda 0xef42b087b10ade 0x1d1228ac5c313d6 0x5ec28a888d097a)))) (q (q (q (w 0x49c18280c510ee 0x170c4f58b7b083e 0x1ad444e88330032 0x1f8c44945159a1a) (w 0x184c44a864713fa 0xe7c2f9837f0fda 0x2dec1de841f0a2a 0x1ec468686b5113a)) (q (w 0x642e189eb0ac2 0x10b228ac833024e 0x19c432e8b3b0eba 0xdac445442d8b6a) (w 0x218c124842d17a2 0x189c20f8df70c82 0x22322e4c6470642 0x15e4679851b18b2))) (q (q (w 0x222c31083e310c6 0xe740bc8bd10c26 0x39e42cf45e38be6 0xcb443185a3121a) (w 0x2074446873519e6 0x16d4449865d0eba 0x17242f185a713fa 0xc842f9898b0fda)) (q (w 0x1b3c0bc8627073a 0x15843d8856f136e 0x218c0e687368643 0x167e23a8cf3014e) (w 0x2abc0b483c71115 0x2e4216836b106e 0x218c2bd8249112a 0x37dc31e86410fc6)))))))) (q (q (q (q (q (w 0x5e431386470ca6 0x2e52093c41f024e 0x19dc44a85b30886 0x107c09389a30fda) (w 0x1b3c482889b0b3e 0x1aa4293856f136e 0x227418286a50da6 0x1e2c45c873c824f)) (q (w 0x359c0e982bb0352 0x247c4b986530d26 0x74c093889283a7 0x15843d8889b01a2) (w 0x49e44e8307060a 0xc8409384d51119 0x5f400c8515111e 0x2274201889b02f6))) (q (q (w 0x31443b8d0d0d6a 0x218a093c833112e 0x18fc56682491676 0x174c32386730af6) (w 0x15bc36785e91346 0x17920e9c6a90a4e 0x7ec44a4307881a 0x640e9c1ed03a6)) (q (w 0x1f9c1598b728643 0x218c59d86750ce6 0x10b617a89630492 0x223424e84930642) (w 0x1ad444e817b103a 0x1b3c06288771a1a 0x15843ef87b10ade 0x10b2190c48f0032)))) (q (q (q (w 0x15bc36781d3093a 0x642b087df0f62 0x1d1444641d3888a 0x223c5bd841f03a6) (w 0xc14093848f0642 0x100c44d817b05fa 0x21dc68686b5113a 0x225c2e189eb018a)) (q (w 0x2dea093c0191066 0x12f440e888f1e22 0x20cc2e189eb02f6 0x343435a889d0032) (w 0x3fc4ec83bc83a7 0x3b54592430593d6 0xc863f1863d1126 0x6c24780a71e09))) (q (q (w 0x224c76a8adf08f2 0x10b6445888d02f2 0x2e5c30f83910e45 0x10dc6ad842d0b0a) (w 0x2341838321083e 0x16cc0e98305111e 0x194c32a88950bce 0x1a6c528869d0c8e)) (q (w 0x5ec0be8179024e 0x1ad444e84031136 0x170c06288771a1a 0x1f7c2b787d5136e) (w 0x6441988970ac2 0x1cdc0e6896a824f 0x11d443180a70c42 0x15e42478cf302c6))))) (q (q (q (q (w 0x10dc21c8d5b111a 0x3bf20b1c179083e 0x356c20a83cd1666 0xa242cf41cd87c6) (w 0x1d4c0208a6f0b0e 0x123c262898b165e 0x223444581cd0af2 0xde400d84d506d6)) (q (w 0x1424447816309da 0x1d5409384f70252 0x15bc35486a5136e 0x5ec0be81790032) (w 0x343435a889d0806 0x212c41980c510ee 0x21da093cd0d0d76 0x2d1443b40c5818a))) (q (q (w 0x5c60b8861882c7 0x28e10b82150145 0x736213864911f9 0x74e28285f30fd9) (w 0x225a10bc1090539 0x2da41e7429d8a9e 0xc1e4ef8898860b 0x2262190c4391131)) (q (w 0x96c44c425984b2 0xf3e330889884b7 0x2262201c63f1131 0x161444c442d8c7a) (w 0x110e31386688873 0x2262262c6270b15 0x18ec44c44d58c6e 0x153e31a88988a2b)))) (q (q (w 0x10fa130c62704c1 0x198c44c443f8c4e 0x162e34f88988b0b 0x226221ac4351131) (w 0x189c21e4437886e 0x11063138440887b 0x22622cfc6391131 0x197c44c425d84ba)) (q (w 0x16d63138a488b67 0x22622c4c6270b11 0x2cbc44c45c9950e 0x187e5ca88988bc7) (w 0x226231ac627171d 0x243444c46379732 0x116622c88988c73 0x31dcc3d1131)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362992823),(12,63),(16,824251651280019604),(17,7969898751338826875028),(21,4612122900030191558685),(33,4243165518152533000218),(34,851248505401106459),(48,1504317188130594886),(53,12322785372643845726225),(54,8701433523733667265032464413892622),(57,123159195344929),(59,9298194903193631940710),(68,309514329630138465305336471574),(69,74962071605560355104497695),(70,16309379215),(74,4206118888923669422090),(77,1053962173465280654),(78,10183021592041931055122),(81,544757696995631995089851752600),(82,14698537119),(85,12765664862997775466522),(87,12470512455318239862802),(91,299607785746815195682787483658),(94,9150638968851158327395),(95,1292583126337929242),(98,102265185861665),(105,5973401625),(108,121510666289355),(109,136901614207129),(110,16242237623),(111,1094496220117393614),(114,102816753819818),(116,1139513521673158810),(124,123623216840921568749264910),(125,990912328102273181),(128,100065759387671),(129,1414190210337841178),(136,10551816850933027127318),(137,282277532887434866873424109578),(142,601709891565230457882338902158),(147,133601267253281),(149,12765664863547799822362),(150,1094492921246458006),(153,708167595791297905581151739926),(154,3383355),(156,7859263322892843270280),(157,7342856270845887814182767992504394),(158,467996951341241270804879163528),(159,10551816850933027094542),(160,414381199000584218),(161,932356184278818958),(162,104576326557677776622018591),(166,66497598520821549844570252),(167,8707921672962785812686),(173,1974392),(174,16174768301),(175,1121524412870746278),(176,1121499123901980838),(177,76171182126839191989338268),(178,10551816850933027127310),(179,1585320401054597152),(180,10551816850382935736334),(181,129206509109407),(182,12987588814957059964960),(183,1089999768120098866),(184,508963937866727472),(189,86871888822305),(190,86871888756769),(193,4908897787115656864779979163172886),(195,85768416796697),(197,1974481),(201,12618117929806504124441),(203,871584749544235018415329902624),(208,1094443435035156509),(212,222104838832168),(219,10847194479830382329895),(225,8892371075658583056529),(226,132506655146153),(230,37783396492990838746046526),(233,4612208498112677388350),(235,1612345298024603689),(237,1032515441575152628214060523546),(238,9150666051479267893455),(241,1892535),(242,1837521980254511180),(243,614090803631881119930512515220),(244,136355549880457),(252,1139539913509134509),(255,8929070911222122463386),(262,15772475575),(264,85768014356507),(265,7505387883296789250697935456788507),(267,7018560560291902968517783527350291),(269,66498447071048940483936400),(270,623994324093756131316914692244),(271,129205167005838),(277,11409670193),(282,129204227285134),(298,15503843504),(300,100617462112370),(301,102816485367922),(302,102816619585650),(304,100067639189619),(305,7708211984171665776226566818062434),(307,981886983951613974),(310,1819518574713471015),(315,14352854951277199876118),(317,7969808679346279465096),(319,413),(323,1585320401323098144),(324,8701369146621527943908864100089870),(326,522480784197009458),(328,309519770386672096487546535967),(331,544999334170386520),(334,13208949747138566045766),(335,911200040096166688525549699102),(336,129205972459662),(337,12618554848791562485782),(339,12618523262569463603279),(340,936845490254979217),(347,4464512927989814886425),(348,777500097263769103972054827067),(349,2103172047373022330904),(351,37783396492987538264776733),(357,3984978655114472964138),(358,8301958157414907936913),(360,14429708442),(361,3449203),(367,12987070831177367224352),(369,37783396492999086156791868),(370,1414163272303001626),(371,1414163272302936090),(372,3948013103325702045758),(386,6774550139004043850762386988482574),(387,1062978720179241074),(395,7895918098815776399390),(396,10551947470165694996494),(397,1116992773346967574),(398,594278926599015239825683587153),(400,120410953375858),(401,220457719136328),(408,67797402372312750923445173886997069834),(411,7261360160768925175141195976376392),(412,846849518089030855946956030024),(413,827042477460455760500823244872),(419,1040418382992457758),(424,7969745628951496261777),(429,100949253977952506867752974),(433,481939041164967978),(434,986402131404865678),(435,16711803063),(436,8966167082245910356174),(437,1013423726350508177),(438,353),(439,1117024664621293736),(441,123709286916303),(442,36574175471427284665614392),(446,1089990971088363732),(451,118211594543287),(452,32039633624114613744893967),(453,8634112174271494742030),(458,4612208498113751007292),(465,8523382166934332252302),(467,1630361895557537869),(468,12765583798204147130397),(471,1013423727491358865),(472,55315034689386229911437448),(473,100061396852759),(474,12987016787981905428497),(477,1932087675817869326),(478,1558296054712582170),(479,12987016787981637378080),(486,1504246261309063238),(487,136905640812658),(488,1504246261309030414),(489,896306371617738378730550288463),(490,132503702003885),(491,8634058098081557733406),(493,936862535235256395),(499,1837530776011939919),(500,8966203116541158580441),(502,12986944724889504055321),(503,104576326593708772664172570),(510,29017319088589939268976656),(512,132505379938511),(513,134155586650226),(515,132505044328590),(521,9298217461877927280794),(523,131953543487632),(534,134155586912370),(538,118211795902578),(539,120410819158130),(540,129208120270962),(542,117661972979827),(543,119860996235379),(544,119861130453107),(545,1117027411990839411),(550,8855419053355559501905),(551,2515318406800869481697668424515616),(552,72543814313632103021019278),(553,1058472919313989746),(556,124259109585010),(558,115456841883737),(559,133605831155925),(561,2990435),(563,73752592536779443454320793),(566,8302025738900263403673),(569,1558296054712647706),(570,1540279456911474710),(571,1540279456911376406),(572,1540278906820018198),(578,8080606258271784059022),(586,15503843498),(591,255044967901613269404296159254),(594,29319734988405887140585497),(595,8855473096552094556231),(597,1747449987975569480),(599,8486322015906839584791),(600,36271058496239748084465688),(604,1013431426891849943),(605,133606435143823),(607,9187568539678377894089),(610,15705333875),(612,16175128802),(613,136903761952921),(614,9298276039463033037010),(615,1094478076094775450),(618,134705409581170),(621,1558296054712647754),(622,2072688),(623,1585320401323032608),(624,1585320401323098192),(625,1558295504352788506),(627,4612122917624391122976),(633,986403780672307293),(634,1058459717925560335),(641,73148646144809535443288090),(643,104576031409769848825667615),(646,1837521980522823709),(648,309514329630169992153807454239),(650,124808731189362),(652,37480131907821365445066780),(657,1139531116342493384),(659,3481963),(660,121510733349021),(663,7018293144695921571928420030791706),(664,279240771163570190),(665,16926990787607296603275286),(666,436899747295903776),(667,15503999127),(668,4612231017210124419128),(669,2454453841690544221455374980022290),(670,10551803340134145040406),(671,279253966913945622),(672,284755528881373903497283764246),(673,7140032177226189398194071995605024),(674,56831271426894235342291427456484769871),(675,240188175866973202366140203030),(676,7626800098753644282063944331755574),(677,12765628834750780792858),(678,12765628834200420605963),(679,134705409843314),(680,708172734500929640585205383199),(681,2914864804417272758289),(687,4464503913093844582425),(688,3383358),(689,544999332492329016),(690,3539006),(691,842274847224807566),(692,9298240005718076661856),(694,32342566113845914806902846),(695,3440702),(696,378344154972962826),(697,123155772473377),(706,139104664330354),(708,15436898419),(709,1139545409791606890),(717,12986944727089064566861),(718,15503999191),(719,134704335839346),(725,13577312604388663763017),(728,13208413748962376736809),(729,136905641074802),(730,134704537428083),(731,36271648864101102147436584),(732,4612122911575868964893),(734,842260552030011537),(735,1121523315976626377),(737,3407934),(739,136355549864162),(740,1017928977057505394),(743,7708172341677700124820318760296474),(747,1089998118584770719),(753,9298276030116244635762),(754,1058466322915647630),(763,14020088496555383291949),(765,123155504037921),(766,396364600662540310),(767,1085496717511073962),(768,114363102478481),(769,123708951314577),(771,73148867591322213893497014),(772,76171182140358783877128334),(773,100617260703897),(776,12550856863),(781,4243233078742872473638),(783,76171477279255118197964914),(784,133603213631566),(788,940939013525403965817992208413),(789,3800425643785434152982),(792,436897547735752736),(794,8043753311868605218931),(795,1139534964968824946),(796,1058473471284658290),(797,1121520566459342962),(801,1017933926738837618),(802,4612231017211466842174),(805,1080990919330308294),(806,255041945254986797511415685137),(811,36272091640008665385730100),(812,931043344219167655751412547668),(813,8966176092743565762764),(818,111834567592453645356679218),(819,846825948315481241548315213846),(821,9298276039463032750258),(832,66527433523256),(833,9150548930945954291766),(834,131957033476273),(835,8523364152535823220878),(836,103915929870504),(837,83566574952471),(849,103916399624347),(850,3506238),(852,3473470),(854,100949475365900790123454481),(855,827043686533867342118183862342),(863,26105495562),(864,15090940898555722252306),(865,26373931018),(866,26642366474),(867,213308745809960),(868,27179237386),(869,27447672842),(870,86867525984283),(871,3449143),(872,3481969),(873,3514655),(874,3547451),(875,138546586230899),(877,8634112156672665083962),(878,416),(880,37783396411922196894187582),(881,32438948806682),(882,3288653839),(884,1058460275534569614),(885,86441553675610017862246425),(886,3383583),(888,53332220182560),(890,4427475311459307946008),(891,3547423),(892,9298276032309361516649),(893,218256548134952),(894,129206173704365),(895,3187043),(896,986391133402873998),(897,459395752247230503),(900,3350823),(901,3186987),(902,261232970529128458),(903,3350827),(904,234214121611264016),(906,3186995),(907,9298167937122211668057),(908,517946396431958042),(909,2809918),(910,32989308600346),(911,15571149015),(912,3547447),(913,8302025739450220544153),(915,123709890977992),(916,32989308665882),(917,544759813427198308464242081834),(918,13577366650333239771184),(919,113810192195734),(920,3187015),(921,136355885244595),(922,846853145309220565352855535686),(924,1589821252104241226),(925,3285347),(926,222656742391880),(927,10551929453568162258970),(928,224306009833544),(929,27808651491856696322809878),(931,3763487111394866905098),(932,921139219441970303187357958226),(933,98967590617230),(935,118211594240142),(936,846853145309220564801958363154),(937,7564079388915934544008),(938,3481935),(939,3514703),(940,544988887064903712),(941,3357699280217553043466),(944,3383639),(945,554663030920027897868583698464),(946,3357663246472329019406),(947,8486511163792654278743),(948,3514711),(949,941318849084186656),(950,132505379938449),(951,3383643),(952,1544788004408262688),(953,29319698144469983294652438),(954,1058466322848489614),(955,3514715),(956,824256050064777366),(957,1085496717980950733),(959,579423645831947342402778808346),(962,37783175096033157212422223),(963,37783101309056311812931632),(964,1094503916765896891),(965,396364600662482975),(967,614085967227491212646754500640),(968,111225787617547597250273360),(969,1824024375511933004),(972,247715023680618510),(973,102815948292238),(974,35063091916325800731099158),(975,3481959),(976,297137346941367964621597106216),(977,12349530271),(978,13960339607),(979,3416427),(980,7505090787060779112545627602010162),(981,279240771163602966),(982,7707625169460437423097580949741640),(983,225331384312137681361747558431),(985,623989487689330235919275655198),(986,12282380441),(987,1040451374918820039),(988,123155906756641),(989,8634112177563386011744),(990,76171182126785859567468604),(991,542264284430116438528821035030),(992,106390084357094681826557981),(993,9298167939323516395550),(996,7626493056676983223126425174900808),(997,963870386419859479),(998,3579069218500345217034),(1000,64987511270063823201181838),(1001,121510666354899),(1002,3449191),(1003,101716235460750),(1005,131955220553809),(1006,11585118278274758623261),(1008,1504253408134668358),(1010,827009236169709322316370542671),(1012,4169401060405654708286),(1013,118211460325521),(1014,563013732344234046),(1015,6774587279018832520536411041497158),(1016,436897547735777312),(1017,34760417753075723381891134),(1018,36573880323514957748928556),(1019,1008893188151312417),(1020,11437373169657520111647),(1024,1080987069696835665),(1030,136904701427881),(1031,9297870661063897899023),(1032,623986463087249792682428973088),(1033,1139531115805499549),(1034,73148646198826344638726174),(1037,113643491678320666228826199),(1041,9298240005716868702286),(1042,11621863147636018077725),(1043,109412398870107956041179215),(1044,1117015863091470423),(1048,8043618172539943247899),(1051,4612194984016132833342),(1052,129758144512187),(1053,16175128721),(1056,127008090284208),(1058,1134992874514653275),(1069,3357586677029776121870),(1075,62481180285764706409408955042008801321),(1084,8043708259925788049435),(1085,9150593984536695742522),(1109,13356357008817132494946),(1116,1657386792527667271),(1117,1117015867252736089),(1118,12618117929805699014681),(1127,3357640721874572009491),(1128,12618009843414642122777),(1141,103367622153040725921095702),(1142,12322934001327489499206),(1143,14832836817),(1144,846820507706706249576388157522),(1145,127008090284185),(1146,114363102445713),(1147,127008760971335),(1148,1080992019110232206),(1149,9150621011629736509529),(1150,522480785270915134),(1151,1058459725644046478),(1152,129206509478033),(1153,436899746759032864),(1155,13355924648408021327914),(1156,36574286196931021798768688),(1157,8264979067335235330075),(1159,14497276047),(1160,118761685909711),(1161,871575682010008341325995057232),(1163,119311441690777),(1164,837771247798632590),(1165,13872496542763753201752),(1166,2892063),(1168,10551785325185745502233),(1169,1751930493697449994),(1170,4612231017210392854588),(1171,10551803352778528759833),(1172,3473467),(1173,3088695),(1174,4612194984014522073136),(1175,15772115095),(1176,4612194984015730008106),(1178,4243233078743140909098),(1179,12618090910408166268998),(1180,117581244339748101895807014),(1181,986375740105891982),(1182,8855148803293056737310),(1183,123323420671523352985853984),(1184,3579078220201102409754),(1185,9298212975317508284491),(1186,113813011087511),(1187,1058466873409683663),(1188,9150666051479267770566),(1189,1094495670428688586),(1190,1040449725315334286),(1191,977397681265098894),(1192,11141234731),(1193,2914864804417272725521),(1194,133603213631631),(1195,116562259992721),(1196,109412145684622),(1197,129205166981262),(1198,93696215411453014768295958),(1199,12349530262),(1200,517946946456313882),(1201,1094478076094898346),(1202,37783101264010418793480221),(1203,7896134288640320413774),(1204,932355637073027214),(1206,113810125070489),(1207,113813212414094),(1208,136901748514985),(1209,4464621029226359275576),(1210,15571148998),(1211,1013423728900579470),(1212,75264635128894884081279129),(1213,8855364983771751915550),(1214,896344759624742151614636867626),(1215,14020088512500382261301),(1216,15503999177),(1217,1040433231030558870),(1218,13892706320),(1219,88521223381088),(1220,121504357154906),(1221,123709622419609),(1223,103914385932346),(1224,309521584070576447957808676896),(1225,1139513522008596634),(1226,113810192195738),(1227,120410953343181),(1228,3514721),(1229,7969961814928823419033),(1230,127006882013353),(1231,98967926177937),(1232,3416379),(1233,4612208498113751253054),(1234,1013431426891784399),(1235,1040449725382910154),(1236,1139531116141191322),(1237,1094477526070542490),(1238,1094495120471548054),(1239,12987052816778924843040),(1240,8929278094399113904282),(1241,1010262439420710375717817466898),(1242,11437499272096421175318),(1243,3449175),(1244,1292580927314640918),(1247,2547999),(1248,15772115120),(1249,12081045649),(1251,9150593984536427307062),(1252,1139544311086096562),(1253,3416445),(1254,113811266027679),(1255,76472823218374094898806817),(1256,213310893555784),(1257,114363102445727),(1259,1139531114798792861),(1261,113810125045910),(1262,1139547611231699122),(1264,1139534415481421978),(1265,10551803340134145040398),(1267,12684992682),(1268,14430052505),(1269,3416411),(1270,1089999768119722022),(1274,132506654916777),(1276,127558852591799),(1278,15100354663),(1279,409860003831472150),(1280,13208413754460270542886),(1281,8633787858466026315806),(1282,13892976809),(1283,10671571097),(1284,116560246309013),(1286,1135030266030686301),(1287,1080987070167130256),(1288,986375740105891990),(1289,4612122915973915475997),(1290,1058466322915647686),(1291,127007553347726),(1292,136355549864143),(1293,103366957998188231465033759),(1294,136351858475181),(1295,1053962723422486682),(1296,7933032288087505485960),(1297,65289669010057027776749704),(1298,9150666051479267893407),(1299,113812742193233),(1300,14020088509751536082989),(1301,1094495120403939478),(1302,234211372563578890),(1303,34155954825249060804501518),(1304,9298275992726473170974),(1305,13651153631026661179442),(1306,128655344058510),(1307,12550832273),(1308,86441553801713007995387935),(1309,1058466322848465038),(1311,129205167063182),(1312,7933032294136094572686),(1313,12684992654),(1317,186372858675272),(1318,12987192428367037726752),(1319,136351858401432),(1321,113813011087519),(1322,121510196502728),(1323,123709622509772),(1324,871585958027008451779867836448),(1325,12766200861180406939674),(1326,4612194984015327379516),(1327,8043600154838469697559),(1328,972895730905194646),(1329,15637749902),(1330,15503540366),(1331,13577366650333239574576),(1332,977399330801049742),(1333,123709286916174),(1334,4464634531777159290905),(1336,85770296074299),(1337,968389380955103382),(1338,14430126247),(1339,4169401058206027333664),(1340,127008761004201),(1341,680077632351952946),(1342,114363102478495),(1343,15772025005),(1344,100617193595030),(1345,86441406115155582617075737),(1346,5111761502069503500065462410526762),(1349,1013428127954157718),(1350,123703447691379),(1352,3579082724900241408017),(1353,9298276025712023183453),(1354,128658296430691),(1355,1013431422864801934),(1356,614090803299794646622169186336),(1357,240186966941153587736965496846),(1358,12987016787981636984849),(1359,3948017612972844769342),(1360,4612122917624525439038),(1361,3357685767219580567570),(1362,127007620407462),(1363,8634067138824709456076),(1365,986391685037965471),(1367,13356005721448725102666),(1368,4612122917624927993888),(1369,10551947470165694996502),(1370,106390785351392678063595552),(1372,8043708259925788590112),(1373,7933050324479871901896),(1374,936845490254913676),(1375,1040449725517127830),(1376,12765709902292852490266),(1377,1013413832088191132),(1378,9298140911124588765262),(1379,3911061066183835009039),(1380,1139539913509298381),(1383,83571004678233),(1384,986376289995956366),(1385,13577312604388730871887),(1386,1053962173465305230),(1387,12987052816778052313120),(1388,544759510679549847462653173908),(1389,12987052816778924777545),(1391,12618036865563303231567),(1392,86441110967250403264217105),(1394,120410483581133),(1395,100615985537169),(1396,8523382168583667310797),(1397,8855364996965891448886),(1398,9187487469936544645264),(1399,1089991520709853338),(1400,133055538454671),(1401,15200626076826045120544),(1402,14497276114),(1403,13960339658),(1404,8302025743848535433361),(1405,109412078534798),(1407,118761685901495),(1408,6494033124652764831889),(1410,133603213639863),(1411,136904701657257),(1412,13577920662914648899632),(1413,15503843530),(1414,100616052662417),(1415,13208413754460270772294),(1416,3948017612972643303450),(1417,12986944727088460570656),(1418,133605361377423),(1419,1121529913046130869),(1420,15503999183),(1421,8966135536155247419546),(1423,886401642377635721902182555727),(1424,1058469621718966472),(1427,12765561280205473407007),(1428,1841989291702673418),(1429,8080516178031825715357),(1430,8043618185727237677083),(1432,3431468238265322266634),(1433,614091710584585824026916094023),(1435,9150404781668655423511),(1436,4464548965584940433470),(1437,11437373169657520209951),(1439,59487983428382150590640564383324520527),(1440,102815075917981),(1441,8707921672962785788108),(1443,100949475365906288218857546),(1444,1040450275608510671),(1445,86441110967250403264249873),(1446,8634112154473641828406),(1447,26297235985448724523532298),(1448,65288746582760457151651976),(1449,22750052362),(1450,4464548962835691454496),(1452,1053962173465026702),(1453,1053962173465051278),(1455,9298240006267967611082),(1456,76171292834334579537576138),(1457,76171182131347190535807180),(1458,12618009843415447429145),(1459,1657454962584387664),(1461,113813010702478),(1463,14429716639),(1464,100616052662414),(1466,13577366650333239771216),(1467,1053962173465051295),(1468,118207567044691),(1470,118211594076303),(1471,391858252256100374),(1473,972895731106177177),(1474,139103053611165),(1475,15348200029416728420384),(1477,14020088509751939129436),(1481,8855491084563197567006),(1485,972895730301067417),(1490,130305953980587),(1491,87971601793169),(1494,127008090284182),(1495,61147003124512628533347499552801423432),(1496,1630361895557636173),(1497,133605361385687),(1499,114852565094406983399596124),(1501,127008761258150),(1503,1135043461982617789),(1505,1089973926376063130),(1507,1139544311555645621),(1508,8929282601297611768013),(1510,8597196169225585631392),(1511,13577366650333038387277),(1512,13577366650333038239821),(1513,8929264583050610270409),(1514,118761684885527),(1515,120960977158219),(1518,127008090284191),(1519,118761685901471),(1523,87421711761553),(1524,1089973376687325334),(1526,120960977551443),(1527,12618090908207934595091),(1528,136903762043084),(1529,12987070831177098764368),(1530,8929215044004330766538),(1531,8929070911221921120426),(1533,465561775549407417097021457150760446427167),(1534,2140056523923073073162),(1536,911193692718559914615343013959),(1537,65288746528717261354746001),(1541,74961665934843113161072789),(1542,1094498968359354550),(1543,1094478076094898330),(1544,111225787599529900205940815),(1545,1121529911972421813),(1546,53199119357155448965939336),(1547,9003105606939157643476),(1548,623994928667413969166757707983),(1549,1044962122311327951),(1553,986399382491603098),(1554,10551929453568162258958),(1555,76473708738656327737770163),(1556,129207314809039),(1557,14020088512500852293692),(1559,12322934001327489499150),(1560,113808983597131),(1561,114363102011467),(1562,114363102470286),(1563,127006881923177),(1564,7707625170669437038695704552898632),(1565,1121529913046376658),(1567,9150634522432981614804),(1568,103916332564659),(1570,13355924648406880313355),(1572,127558852665510),(1573,133055538471123),(1574,9150666051479267909830),(1575,118761685827751),(1576,12618090910408166268950),(1577,12987016787981905813536),(1583,37783396502006285545832488),(1587,1022419931562860686),(1588,1058472920723611790),(1590,61057653792546199937327158),(1591,1013428126947156118),(1592,224854087557147),(1593,129205167079578),(1594,1441943),(1595,14020088505352482938909),(1596,118211392749710),(1597,14020088496554242416693),(1598,123709890822301),(1599,102816485294234),(1600,13651153631026661310546),(1601,1139531114798727325),(1603,65289927295978364233457804),(1605,132502560841870),(1606,129205234262170),(1607,75263159357832243644145800),(1608,119861331804371),(1609,13356056718),(1610,132502292406414),(1612,1013412731167154318),(1615,1058470171877425339),(1618,1121529913046163637),(1620,127005405561001),(1621,86441553689108172293513230),(1623,968388282987135121),(1624,127008761233447),(1625,1121523865061097589),(1628,1135011021960126620),(1630,1053962173465280671),(1631,14430101663),(1634,8966135553749580988598),(1635,127005942538390),(1637,1040455773166624934),(1638,73450766923757856256327884),(1639,129204025663563),(1642,11437499272096421175334),(1643,1044962121573064870),(1645,15503999119),(1646,13651396827605965365330),(1650,1121528813870399654),(1653,9335174031210079281335),(1654,129207784546474),(1655,12322888959833724805134),(1657,12617969311018801094687),(1658,123155906691105),(1661,1080994218401956011),(1663,10738720921),(1665,11812552847),(1666,1441962),(1670,123155906789409),(1672,11409866911),(1673,1013397337601654926),(1674,1974368),(1676,132502762340511),(1677,10671571094),(1678,102816753746090),(1679,87421443293329),(1680,1040449725517127703),(1683,1974396),(1688,118210050646173),(1689,37782510941183411468107802),(1694,10738720792),(1695,3357699280217754394696),(1696,1139513522210095274),(1698,91819959640206),(1699,124258908258418),(1701,134154512908402),(1702,1843312),(1704,15503999152),(1705,11812544657),(1707,96768433111185),(1708,11409891473),(1709,123709286916241),(1710,10671562897),(1712,16174710961),(1713,351290667613413386),(1714,128655344214185),(1715,13577348635934797389872),(1721,990912328639144093),(1722,9298140884736309698590),(1723,14429905074),(1726,14430126223),(1727,133053390708886),(1728,127558852329623),(1730,120410617364573),(1731,13208386729564038815782),(1732,1058466322848104590),(1733,9298086833846011830353),(1734,11811479567),(1735,224308023345251),(1737,9298194954321929101383),(1739,13356577678601401155626),(1740,9150666051479267508390),(1742,824246153520562329),(1743,1013431426757615773),(1747,123705729663121),(1748,1135036313881682090),(1751,842273747646120104),(1752,9150404784419448447030),(1753,13872496542763753201720),(1754,1099011914909573335),(1757,842274297670369447),(1758,13892927654),(1759,100617260761254),(1765,120410617364555),(1770,13208413754460270772262),(1774,9298212923639857995875),(1776,1139513522210095258),(1777,1094503917168582871),(1780,8486484121854260568154),(1781,8265123242997524987979),(1785,11585118260681968443421),(1788,106390084321065885076029457),(1789,11812544654),(1790,1824026575072108616),(1791,138554237534395),(1792,114363102265486),(1793,132503433461929),(1794,1837537373954220104),(1795,100617260679327),(1796,9298276039463032807607),(1798,1117024664487215287),(1800,1842038771873669164),(1802,100617260679191),(1803,114363102445583),(1804,13577312604388730839117),(1805,1914089222441812010),(1807,36573585112560483258957895),(1808,128656753508518),(1810,13893034160),(1814,213858971279387),(1817,1094498968896454834),(1819,123709756661965),(1820,96768432914471),(1821,1013429227197423769),(1823,9298140851200600817696),(1825,9298001285247925452954),(1826,3320675157441081655306),(1827,12618523254323059023903),(1828,13892976806),(1829,13892894769),(1830,14020088509750865256508),(1836,100616656527502),(1838,139100906021032),(1839,132503232192657),(1840,9298140877039728304144),(1842,8043744286519219970071),(1846,623976789503702350425024282656),(1853,851283145454321821),(1855,9298212975316300472413),(1857,4243142995755611521034),(1859,119857237205085),(1860,128655343861799),(1862,98967926169768),(1866,83569393541151),(1868,940910601039015841510602686524),(1869,9298122867041077305433),(1873,9298140900131283918875),(1875,9150593986187239162008),(1878,1040450275608486038),(1882,940872213253382008009491488797),(1883,69291121041790809157195973726378098714),(1884,8855328947281171587153),(1886,100949475365906288218857486),(1887,86871619936289),(1890,8966135553199758074039),(1891,118761349890134),(1892,945838393240854617),(1893,1139531116342124698),(1895,34457559077345613054541847),(1896,111829881547431942942285874),(1898,126458200178759),(1899,138548934877277),(1901,109412029908202684592807978),(1902,109415387251655096578826282),(1906,123707340349585),(1907,1013397337870090382),(1909,128656753508535),(1910,14430101654),(1911,14430101687),(1912,65289853522512868277403784),(1913,8302021239699354034383),(1915,13651540942794041221170),(1916,8302021240799134081227),(1918,8966171583096624423118),(1921,15100797081),(1922,65289816399338940839149704),(1923,136351656902713),(1925,12765561280206010277919),(1926,27808651527885493341773846),(1927,10671570977),(1929,5866771765250040143951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457767 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fd231ec62717a5 0x305c44c463f8c4e 0x19563138bc88c83 0x12fa22fc45f1131) (w 0x189c60c44bf8c4e 0x197e66288988cbb 0x2262330c62717d1 0x2d8444c466399d6)) (q (w 0x19ce65288988cd3 0x22620ffc62703fd 0x19ac44c467593ba 0x1a4e5d988988cd7) (w 0x226234dcdb51131 0x258c44c469f960a 0x1d1660988988e6f 0x22623aecc0d1131))) (q (q (w 0x2c6c44c47898f12 0x1f9e4d688988fc7 0x226240eca2b1131 0x2c5c44c4905978e) (w 0x24567198898921b 0x27b248fcde31131 0x189c57849338c4e 0x25ae704889892c7)) (q (w 0x226206fc0df1131 0x252c44c498d9dfa 0x133e26788989297 0x22624d6cccd1131) (w 0x26ac44c41a18342 0x26c631389b09357 0x22624ddc62717ed 0x189c30349bd981e)))) (q (q (q (w 0x188631088988c0f 0x1ea2332c6270cc9 0x189c0b747a98c4e 0x76e0ed889882df) (w 0x312a4e2c6271785 0x189c40a49d58c4e 0x27264e48898902b 0x22624aac9551131)) (q (w 0x189c57749d99876 0x140e313850293bb 0x22624efcb331131 0x12ec44c408d811a) (w 0x27963138d7e8977 0x22622ebc6270bad 0x133444c412d825a 0x27b67628898899b))) (q (q (w 0x60a08ec11d1131 0x2c5444c41838c4e 0x37631380dc93df 0x22621bec62706f9) (w 0x196c44c43e987d2 0xda61b488988c4f 0x502093c1271131 0x123c2268487083e)) (q (w 0x196e54285351206 0x5e412380751442 0x196a44cc1ed0032 0x7b40fa88991482) (w 0x3dc117822d12b6 0x1adc064817502f2 0x6435c8d31141a 0xb4408d80570d62))))) (q (q (q (q (w 0x14d40a088be8cb7 0x107c00c81791133 0x546278a75091e 0x1ac435c8a0d0cb6) (w 0xb4408d80f71a62 0x196e02b80c902ea 0x161c0fa89050361 0xbd24f8ca3f1a0a)) (q (w 0x6444c49f39cba 0x123c0bc80f7083e 0x15c06481750aea 0x313c168811b14ea) (w 0x8643554899802a 0xbb412d87330362 0x28344f8822113e6 0x15d44ea889909ee))) (q (q (w 0x540de8c4f14ea 0xb4408d8d310396 0x196c02b80c902ea 0xbb674388908443) (w 0x14d40a0841f08b9 0x2266448888f1136 0x22624f8c34b1979 0xbb600c80f705da)) (q (w 0x15d4243841f14b5 0x27c4352877705da 0x196c00c822112b6 0xb4408d80f71a62) (w 0x15c064817502f2 0x224c76e888e8443 0x15d64ea8a7485db 0x196e00c85091621)))) (q (q (q (w 0x5b244cc321143d 0xb9a4eac5610f02 0x41428483030b9e 0x173e41287dc85cf) (w 0x267407380750051 0x8b400b85a306e2 0x72c1a78bdd02ea 0x222a014c0c900ae)) (q (w 0x15f470d40759522 0x229445380e78d52 0x37a42e943718032 0x1f7635485270596) (w 0x209643782cb10c9 0x27c6441861b1101 0x2164429893d0c2d 0x27de2d48d8693e7))) (q (q (w 0x5ba4fdc041144d 0x10a505c863049a 0xc947534105820a 0xafe28982be864b) (w 0x3142510c1951e0d 0xc40554a278e36 0x28f66ad85789457 0x9c63e80a101c2)) (q (w 0xec038872281c3 0x352a013c02718fa 0x107c21640718492 0x28fe2908bd68e47) (w 0x37fa520c0190d49 0x1a444814a458872 0x1542078e008d23 0x846108888e948f)))))) (q (q (q (q (q (w 0xa4a524c3f709c1 0xe40434a518372 0x61c44840878486 0x27844e741879032) (w 0x273e00c81108487 0x1aaa038c64700e1 0xccc2c949e19882 0x109c19c435f86be)) (q (w 0x6c219cc4ab0e62 0x9d41304a6f94c6 0x2a12130c2f70296 0xc7429a42758032) (w 0xad429c4a879206 0x2c451388c9118e 0x2a3e2bd8bba9513 0x3462548c1fb0989))) (q (q (w 0x256c2624aa98396 0x299602b8a64955b 0x2a165068a871509 0x234a543c42716c9) (w 0x7ec5324a939526 0x2adc26285c6956f 0x2c62565c6b10d66 0x26c224ac4951522)) (q (w 0x1424447811b18e6 0x227444d8833124a 0x2b361778a649523 0xbf418482731521) (w 0x2752139c4950032 0x22ec10f84c5038a 0x32640c7818d0362 0x5cc0bc8273062a)))) (q (q (q (w 0x226a0e2c019159a 0xc405b42738f7a 0x15fc23185f8816f 0x17e647b85fc88c7) (w 0x92455588f70ccd 0x3c1c2fc86830a7e 0x2ec446856f136e 0x17e655b84c50032)) (q (w 0x5dc07b811b0a05 0x140c05385f88a07 0x72c55b8019111a 0x2b2c02b8495038a) (w 0x61c08d8a84838b 0x347c2de8da702ee 0x16940f682470026 0x1254117822d19ca))) (q (q (w 0x72c2628b070032 0x15c56581c5156e 0x72455685d6892b 0x227224ac057092a) (w 0x1a54146450394e2 0x93421389610086 0x175e2f480e68b7b 0x35ca2fcc4bd1705)) (q (w 0x3344f246838a42 0x1ef6637868a8d2b 0x126438dc71b08e9 0x137a4eac84f10ba) (w 0x11f457f47398e72 0x5e40a4817c94e3 0x2acc08780be8293 0x2a9421b832a817f))))) (q (q (q (q (w 0x28ec3d2896f098a 0x2542c00b0b4a 0x2fc43f4a7194e2 0x103457c40bf917e) (w 0x2a9600c8b7e9523 0x105c7244aab883e 0x6c40ff8d64955b 0x86c50e8aad1586)) (q (w 0x116c21b857701ea 0x10341b9840b09d6 0xf844b789a51c76 0x1400880cf0f4a) (w 0x29c400580131476 0xc9c57641ff8d72 0x25bc0ff87a5087a 0x159a50ec0130016))) (q (q (w 0x23e43468e210592 0x16d41938a1d081e 0x1e9451d8011087a 0x2c4b780cf0996) (w 0x225a164ca710026 0x4400c8e4b125a 0x100444a889d07c6 0x28ec16484370d62)) (q (w 0xb2600580130f4a 0x226a21ec71711d1 0x2234265c89116aa 0x1e941f1801919ea) (w 0x31d22b3c1ff0592 0x140c43b45b58c4a 0x16d62da87a48a07 0x238446684990ee5)))) (q (q (q (w 0xc4424c813a8e2f 0x21ec686889b0296 0x5e407a82af136a 0x1e3a09dc9c7111a) (w 0x7b4319824d138a 0x1c5c0cb89350afa 0x1e9c23a89c70276 0x1e043b4872105a6)) (q (w 0x1a942b2856f0b86 0x115422d84370ac2 0xb242b3840f12ae 0x223420f80a70032) (w 0x7fc51d8005019e 0x13ac1bc87a507c6 0x2c00983e109ca 0x4c0088a8514e2))) (q (q (w 0x3d40cd81328277 0x48c01e81df0292 0x36f4497820f048e 0x44053801918ea) (w 0x116c35286d3000a 0xf8419483991096 0x1f4c21d80130016 0x29c4067813b1922)) (q (w 0x10743d240f58032 0x10ec194832701ea 0x1ce207ac5b50276 0x1e941f083e306f2) (w 0x2752099c00b0026 0x2144550885f0d62 0x1f320cbc0a710a6 0x138c27d810d0212))))))) (q (q (q (q (q (q (w 0x1da43bb847509b6 0xde40cb80a70d4a 0x2a44005801307c2 0x29c444680cf01ea) (w 0x32443e98019083e 0x2a4444788910276 0x32443e980cf01ea 0x23d2067ca710276)) (q (w 0x10d424080f592ae 0x162c201413b819e 0x7fe06180ce832f 0x36f2107c4fd0265) (w 0x97c0cb42c98bba 0xb2472485cb082e 0x65e21a89110802 0x143c43e827713a1))) (q (q (w 0x112c3698ea309fa 0x240c35287ab0fe2 0x643b181970f66 0x4409d87f7014e) (w 0xcac1a983e307c2 0x10d4240800b12de 0x24bc067847d1222 0x151a09dca7103fe)) (q (w 0x283442580bf1062 0x24bc09181a50436 0xde43fb841f014e 0x35d409941978d66) (w 0x283a099c85310a2 0x24441f083e3032e 0x116c19480190016 0x120409d863508ae)))) (q (q (q (w 0x33c06180cf08fa 0x207c252887c832f 0x1fc4751820f0a1e 0x29c00c87ab1206) (w 0xf8c49780a7017e 0xf841bc81970fd6 0x7fc09984810016 0x2fa099c41f019e)) (q (w 0x177411740bf925e 0x22e045884a832f 0x1ac404580bf10a5 0x2c1f083790266) (w 0x29c420f80a703fe 0x2fe06784810276 0x2fe05f81ff0f71 0x120405f800b1475))) (q (q (w 0x12044a240bf819e 0x25442ec4133819e 0x1b2c28683b48277 0x202446f88cd1c8a) (w 0x18cc127824d0276 0x15bc16985610f02 0xb454a85c30f4e 0x30c3fb85310f56)) (q (w 0x642628ccb014e 0x134420f800b10c6 0xe34195835306f2 0x2fc09980110866) (w 0x4ee067832114e2 0x10cc09d84010f49 0x10cc24080f5019e 0x271442440f5819e))))) (q (q (q (q (w 0x18cc2ec824d03da 0x170c50182d30f4e 0x211c42b88550ade 0x13ac0088ccb01ea) (w 0xc84262813306f2 0x33c538841f0032 0x2c04d40f5817e 0x2fc06780f50902)) (q (w 0x3d6020809a817f 0x26c099cef307bd 0x2fc06784810016 0xf40a482668277) (w 0x2954206822f03ee 0x256c1b9845b080a 0xf8451d895b0246 0x4ec00583df12de))) (q (q (w 0x33c24080a70022 0x2fe064803d817e 0x15dc4ca84eb16d5 0xf402e80bf0882) (w 0x7ec12f866a819f 0x294c04d84170bba 0x440098e49045e 0x1ad435c803d00ba)) (q (w 0x33c21b840b081a 0xf406387a506e6 0x1dc209dc891019f 0x22ec3d2847507c6) (w 0x33c20f80a7111a 0xe64052803c819f 0xca41c6843a8293 0x3a6c107881e834b)))) (q (q (q (w 0x1e043b0847516ca 0x33c3588a5910c6 0x5241c983df07c6 0x223402c8013034a) (w 0x107c053813b017e 0xf405d8a71007a 0x223205fc03d14a6 0x2fc196848116fe)) (q (w 0x2fe20f80a70032 0x169422084390731 0xf840648011150a 0xf402c801312de) (w 0xf840cb8586819f 0x92406b8a7a8277 0x218c00c84591032 0xf405d8a71017e))) (q (q (w 0x107c05380190e36 0x32421d8441111a 0x92448a40d7807a 0x35c27589948293) (w 0x4c1f080cf0276 0x5e401e801100b2 0x12dc4a7403d817e 0x2c44ae405988fe)) (q (w 0x25c5a984308163 0xcd43158b7f088a 0x2fe29887ab005a 0x582067c30507a1) (w 0x35e0d782c11b76 0x4ee5a4803d1d59 0x189450b41a597e2 0x189a0fbc05b04aa)))))) (q (q (q (q (q (w 0x13320ffc4390ef6 0x1dd4291420f8642 0x16c1a5894e84ab 0x99e3588dfe84bf) (w 0x24140fc8a790361 0x7e621c8a4503f6 0x276213bc4390cbe 0x8fc11642c9886e)) (q (w 0xc9e21c8e0c860b 0x33433e82af198d 0x4ec66b848f0b4e 0x12cc4a744058392) (w 0x6c2205c3490276 0x114a06bc0d712e2 0x546cc44318396 0x1aec21c860d0356))) (q (q (w 0x10e42188ced060e 0x187a0d5c6b50d72 0x1ad421886b90f6e 0xca41a68b42860f) (w 0x11062188439060e 0x1ad419486bb0cd1 0xc1c0d584410bb6 0x12408681648357)) (q (w 0xc160df8304860f 0xd8a220ce7b099d 0x114e2e58019152a 0x1cdc1868d1d0d3d) (w 0x115e11c8d5688ab 0x18cc196841f0911 0x16ec2d1447d8b26 0xd3c5d680111576)))) (q (q (q (w 0x14842bc447f95ea 0x13602681768903 0x87c3cd8c7f0361 0x27a419544a583f6) (w 0x13ae598847489cb 0xa6c3fc802d0129 0x1bdc390873f184a 0x1ffc0c0884a812b)) (q (w 0x39b443541819032 0xd243c5888c8a47 0x10e42ce4561865a 0x2244699888e8acf) (w 0x192c28a848c8aef 0xf6a2c5cbad069e 0x1d1a1edc3bd07c6 0x2dfc24b802d0212))) (q (q (w 0x109c51385310f56 0x164c1ab86768b6b 0x1f842b845af8b5e 0x1d9426d84e3005a) (w 0x109c24e84931546 0x1d9c45a44db8032 0x645aa885c8b87 0x176e1f983ec8bb3)) (q (w 0xc0e28983031321 0xc1c306c9230955 0x1fc429a86d307d6 0xba2313c0190d4a) (w 0x642ab84ab06ae 0x10407b84a485d3 0x4422abcc250e7e 0x44600c8295137e))))) (q (q (q (q (w 0x18d60d88daf1a81 0x26ba325c0191541 0x1b241364669923a 0x6405c8b3b0536) (w 0x186c147847884db 0x1d5c067428f8032 0x14d2067c0190d4a 0x6402145358032)) (q (w 0x21401380828087 0x158a013c40d075e 0x6409f43af8032 0x59600c8164827f) (w 0xa520b4c01902d1 0x6414c42958032 0xa4e00c82928533 0x14c214dc0190535))) (q (q (w 0x6454145318032 0x14e600c85388ac7 0x14fa30dc0191561 0x642af453f8032) (w 0x1a7e00c87ae8abf 0x1592352c0190fd1 0x642b745658032 0x1aa600c86a88adf)) (q (w 0x1eaa38bc019153d 0x645a5471b8032 0x1d1e00c87f28e73 0x20da3b0c0191955) (w 0x6447e47638032 0x1d9e00c89028ecb 0x1fb22a3c0190a8d 0x6449247718032)))) (q (q (q (w 0x1dee00c892c8ee7 0x24d22a9c0190aa5 0x644a0478f8032 0x1ebe00c89528f57) (w 0x25ca227c019089d 0x644d147b78032 0x1f4e00c8a128f9b 0x38fa3f4c01914ed)) (q (w 0x640a047ed8032 0x1fc600c8ae08283 0x19123f9c0191671 0x6431546458032) (w 0xa4600c82908c57 0xd8a1cac0190729 0x6416543638032 0x16e600c85b88597))) (q (q (w 0x1efa2b6c0190ad9 0x642fe47bf8032 0x144600c85108bfb 0xa323fbc0191021) (w 0x64517428d8032 0x207e00c8a9a9023 0x29b2418c0191531 0x6442d48378032)) (q (w 0xa2600c828890b7 0x1b823bfc0190efd 0x640c146e18032 0x22d600c88ce8307) (w 0x127a467c01912c9 0x643c3449f8032 0x74e00c81d28f0f 0x7320b8c01902e1)))))))) (q (q (q (q (q (q (q (w 0x6410b41cd8032 0xb8e00c82e2842f 0xafa265c0190995 0x641ba42bf8032) (w 0x1d600c807486eb 0x139a2ebc0190bad 0x6408244e78032 0x23e600c8a5c820b)) (q (w 0x1f72073c01901cd 0x644f847dd8032 0x209600c882491fb 0x2942139c01904e5) (w 0x6454449038032 0x1a4600c8690920b 0x2c22dec0190b79 0x6405f40b18032))) (q (q (w 0xc1e00c8306817f 0x148a04ac0190129 0x6451345238032 0x6600c85b4923b) (w 0x16d627784b90d25 0x1c61d780710a7d 0x1b2051c1af0145 0x8840e2406d8312)) (q (w 0x71635d8cf48313 0xebe43b896110c5 0x249605c89b90e7d 0x217a496c3e30ecd) (w 0x20b6429882d0b72 0x1b2a49ac3c908ed 0xc8427749418092 0x1d4e00d8752928b)))) (q (q (q (w 0x241c2e882070e19 0xb1c3d142078702 0xd541d28b30929f 0x254e25087b692a3) (w 0x225c42586ad0ffd 0x13c64a46ad9126 0x71c330808c92bb 0x78c2c449658016)) (q (w 0x25944aa86b51bfe 0x25be0ef81b092cb 0x25944ad89190555 0x34c3154919838e) (w 0x222c0f188931032 0x304053888d0002 0x2902069c919019a 0x191c39149198ed2))) (q (q (w 0x3112391c91b15be 0x2534446491b870a 0x25c621c875c92cb 0x25ce01c831302a1) (w 0x33d475f81790551 0x155467a876d0aaa 0x26464cc85428553 0xb2a4cac0a70911)) (q (w 0xeec52049a38bd2 0x1c842b243bb866a 0x26fe2c7862e9373 0x44615a80ad0221) (w 0x44215ac983198d 0x2b5c3064111849a 0x18363698999060e 0x1b2a4c1c0311ac5))))) (q (q (q (q (w 0x2a436449d58212 0x223c08788768153 0x283e35f84aa93e3 0x42426b83cd06ae) (w 0x13f432244d7860e 0x189c25189d09427 0x290436983071246 0x289e11c8cf4943b)) (q (w 0x28be061801b04f5 0x20da154c2410551 0x9c46a548378c92 0x20dc444427184fa) (w 0x3bc4243427d910e 0x6cc14d48379e0a 0x253402c813a948b 0x1304061802280b3))) (q (q (w 0x29466fe81a88047 0x1ffc25d835b1129 0xd6e020888f1122 0x1f604283b900f9) (w 0x32402b817902e9 0x27bc48f8a34810b 0x2140938d7314ea 0x1d4c48b44bb8642)) (q (w 0x252c25d87b919ea 0x27bc349808502f2 0x14a426087b88977 0x49c34984bb1b3e) (w 0x27a429444bb810a 0x1d4e04287b91a1a 0x5ec1a280c318dd 0x2143a985210e4e)))) (q (q (q (w 0xec027807e8e4f 0x29560c08a570ea7 0x1c9c2bc84bd02f6 0xb3252ec08502f2) (w 0x9f20a6c03b029a 0x1433088630e32 0x7b40a680f70232 0x2af405181b1045e)) (q (w 0x297400e80070006 0x295c0bd81810076 0x123c25e88190966 0x5e435a86b90af2) (w 0x9f639384bb010a 0x34340bc8753122d 0x9f43dc8cf50036 0xd1451142cd810a))) (q (q (w 0xec01c832b0362 0x1fe487807e8073 0x3b407980a10072 0x30c00d82cd145e) (w 0x9f43dc8d0d19ea 0x321a13ec08502f2 0x27a463e42cd82f2 0x5e41668cf50af2)) (q (w 0x7c03f42cd810a 0x1ee40c0857918fa 0x1fe0428179059a 0xddc488837d06d1) (w 0x14b463e8345003e 0x5e43dc81810af2 0x8a00fc27d010a 0x8e2bc8c7d028e)))))) (q (q (q (q (q (w 0x3cc07680a10071 0x8c67a801b145e 0x5e403f801f0186 0x6c41b401f810a) (w 0x7c0bd817d0186 0x1d4a00fc08502f2 0x245c6868cf50036 0x7c0428179097a)) (q (w 0x1ee452a801e8047 0x214011817b02f2 0xe6c30483c08073 0x6c40a6812312b6) (w 0x1c0018abd0146 0x1aec3f58039003a 0x12cc52b8d9f0076 0x1ee40bd81810d6a))) (q (q (w 0x5e413e801f0046 0x31bc67a401d810a 0x1400480850302 0x1ee45458d5a803f) (w 0x24002801f0036 0x296a002c01d010a 0xf341e883d702aa 0x2d0c52087570eee)) (q (w 0x2eb42458589065a 0x107c00e83e3010a 0x2a543c2401f95ea 0x131429b888f112a) (w 0x168c531836e8047 0x44011814f0b12 0x116c10e801f0026 0x243c20f8433086a)))) (q (q (q (w 0x1ad4445889d15ea 0x103420c8c7d0966 0x1ae420a8d5b0822 0x2140bc817b0302) (w 0x77c746401f803a 0x54011c22d045e 0x9ec0798c6f121e 0x140bc84bd0186)) (q (w 0x77c6a9401f803e 0x77c51381b08073 0xcac03e8a2f01e6 0x3b4050890f13d2) (w 0x34343dc80050186 0x21400f817919ea 0x9e401c81b080ff 0x5e4071897302a2))) (q (q (w 0x245c1dc88ef1a1a 0x33d425b876d0d7a 0x1ee403f84c3003a 0x33d201cc01f010a) (w 0x76400b40a39aa6 0xc4c0d880a300de 0x27c67a876d0d7a 0x1ee4686817901d6)) (q (w 0x224c14b889680df 0x191c221854f189a 0x3ac04f806f0d56 0x140bc847b0072) (w 0x23bc24780c31a1a 0x1af448b83b71136 0x7467a84b70eda 0x2143dc807f0986))))) (q (q (q (q (w 0x242444b4039803e 0x123c1f186ab0c8e 0x130c35e83b71136 0x35f403e823111de) (w 0x224c0bc8917000a 0x30c01c848d069e 0x1ee403f84b70eda 0x74042801f19ea)) (q (w 0x3ac04f899e80df 0x33d468687b902f2 0x28c13c896e8147 0x35f403e806f0626) (w 0x140bc86bd0072 0x1db426180c31a1a 0x1fc48b8cf5096e 0x74042801f0f72))) (q (q (w 0x762818960800b 0x224200fc03d0905 0x13dc3b940399426 0x122c534848c80df) (w 0x156c104869c80fb 0x1cf430986150352 0x1fe3298bcf18be 0x1fc1fc87910fe5)) (q (w 0x1f3c15982b10cee 0x9fc34089cb0f62 0x10ea03fc4990dba 0x21600281790272) (w 0x28e02e803d02e9 0x38e38d8bd50281 0x1e044ff8b131439 0x287438d414784fe)))) (q (q (q (w 0xc042fb8322829b 0x53e15e86f50e4a 0x53e0a7826b18f5 0x108c32784910f39) (w 0x76607b87be82a3 0x1c840208e890535 0xd8a104c5650a62 0xa6a019c033006a)) (q (w 0x11bc360421d849a 0xcd42e14279816a 0xaf639e879484fb 0x24d2045c08b1121) (w 0x1bc452085310ed2 0x110418684ce859b 0x222c31588928627 0x1b2c6c7835e8647))) (q (q (w 0xe9427543459a7e 0x14d43b48355005a 0x29042fe871b0a62 0x60e48e8183117e) (w 0xb429a89510de1 0x1da423a871b0a62 0xda62fe835f9482 0x1da4451835f08ed)) (q (w 0x232a1afca410c56 0xd7e1af88a5059a 0xdbe21384fd1e19 0xce214cc1b30531) (w 0x1bc43b4893706aa 0x214219cca410a6a 0x213c42a884d0e8e 0xfac525873486ab))))))) (q (q (q (q (q (q (w 0x26dc3aa87e10a16 0x15bc35485350de2 0x59401a83ba86ef 0xfac56f8e830092) (w 0x1bdc4db87550fc2 0x15bc35485350de2 0x20aa1bec3350aca 0x1b2438343b98c36)) (q (w 0x242c45f43c18372 0x124085879887a3 0xacc0dc87050d86 0x1c8412689b50536) (w 0x26dc15143eb8aca 0x19f44958cd48547 0x2e410e44118b4e 0xcd43f08bfa843b))) (q (q (w 0x1b2a20ccc5307e2 0x643d581e5016a 0x12bc00c44238672 0x236221dc8551182) (w 0x15c2220c8a50fd2 0x10643f08bef070a 0xe166298335168e 0x1bc2221caf31d05)) (q (w 0x28e4444446f87f2 0x21a223ac8c910ea 0x11d2148c86f0522 0x4fa23ac8750aae) (w 0x28ac42d447b8dee 0x21ac4308b2d0846 0xf42211ca410eee 0x108c05c873f0032)))) (q (q (q (w 0x664468a410da6 0x331a211c73f0a5d 0x126422744af8046 0x12de3348a388967) (w 0x113c43944bb89fa 0x8e453f44eb90da 0x225c2d4807e8473 0x156e49e87668a5f)) (q (w 0x23842b8c3f10ad9 0x22b446388e511b6 0x17de4bd882c8b87 0x17f662989af1159) (w 0x182646d80bf1159 0xad60e482b5095d 0x12be3b383c70779 0x59405380410569))) (q (q (w 0x194e52086d30e36 0x21d2330c92305d1 0x12bc54984fd0c1a 0x290436981650e36) (w 0x1acc4f8860d9122 0x223c06e86dd13d6 0x73408184628cd3 0xdec359889d0072)) (q (w 0x109c087850709c6 0x223444788771136 0x183c2c68669000a 0xe636e89eb1342) (w 0xe4081c4390991 0x2b6c29d871688c7 0xb7c4438883135e 0x4247518b1309fa))))) (q (q (q (q (w 0x1832283c3d1021e 0xe423185070ca6 0x29044cc86dd13d6 0xf1c37040398d66) (w 0x2e43cc88911582 0x1b744f5810f10c6 0x118e002888d1136 0x118a283c1ed0e39)) (q (w 0x21dc359889d03c6 0xe635d888f0072 0x118e05c85671119 0xe40a988790ca5) (w 0x186c202887a8a77 0x43c75183d1110e 0x14ec13f87cf0ca6 0x222a1e8c6bb0d66))) (q (q (w 0x16c1ef44058072 0x34842a343498692 0xd2427e841f07c6 0x4ec24788910aee) (w 0x21dc35d889d021e 0x22421a4c4050d66 0x218c44e889b0976 0xf4444686b30d76)) (q (w 0x10421a4c34910ee 0x332c60d848f0366 0xd2444743d18276 0x10161208a468693) (w 0x54c0e280391116 0x43c32940398692 0xd2649186c6838b 0x51e0a384a90c4d)))) (q (q (q (w 0x121c21f845b15b1 0x18f42818c7d0332 0x223444886b5097a 0x2e40a382fd1032) (w 0x29c43183af0dd6 0x27fc3298ab90dee 0x223c0a9888b0aca 0x1620a3c87713e2)) (q (w 0x163400c885b0082 0x218c08888190786 0x21dc4f8888f038a 0x102c4464019828e) (w 0x216c4ff80410172 0x51c00c80dd10c6 0x247200cc877111e 0x1444688910932))) (q (q (w 0x1ad42de889c80b3 0x37443180b900b2 0x226c00c8005111a 0x6644789f110ee) (w 0x10405380b912c9 0x2ba02cc85b13fe 0x1b2c52d854b0ebe 0x118c05980b9112a)) (q (w 0x216c4ff87770092 0x222c0f188631482 0x21dc4f8888f0032 0x78c02c8862815f) (w 0x1664478877015e 0x2c62057c57b1229 0x51e00c81118872 0x55c0248b4f08ed)))))) (q (q (q (q (q (w 0x166c27084f9019e 0x9fc3c083f10932 0x29043b48777042e 0x1444685650dee) (w 0x22742c08826819f 0x12436586b50f2e 0x225452d83810512 0x85c06788910356)) (q (w 0x1bdc3b487770f4e 0x222c2b28a410dba 0x27c444780190b1a 0x223444d8039112e) (w 0x2522067c059000a 0x1e642b0804112d2 0x51e0a380ce8333 0x2e43cc856101e9))) (q (q (w 0x224424c81e310c6 0x22720d5c005111a 0x1ad403280630ef6 0x22f440c40638ffe) (w 0x18c4bb8027065a 0x218c05c87990082 0x29043b481ab03c6 0x225c0678147112a)) (q (w 0x223409389f11136 0x6402c8179000a 0x137a00cc1530072 0x79401cc3e50a1e) (w 0x9fc38d878118e2 0xe4c5854059859a 0x120c20f828c80c7 0x20cc29484c10686)))) (q (q (q (w 0x1acc44e86490056 0xae43b8863049a 0x1cac0f685ff09c9 0x10cc359889d0c92) (w 0x226c00c802b09da 0xae43b8863049a 0x223424c80b906d1 0x218c045802b00cb)) (q (w 0x224444d815301ba 0x19448b847e8057 0xe4406e88630116 0x226c00c81530056) (w 0xecc166402b9122 0x7fc446849903c6 0x224444d80190056 0x23cc40c402b9116))) (q (q (w 0x132c24784ad111a 0x22443ed889b0fd2 0x18c445802b112e 0x196069802b8032) (w 0x30aa045c43712e1 0x148428f89890a06 0x33e2aa84d109ee 0x1924317857b0b39)) (q (w 0x15bc16986b5113a 0x218c126889b0056 0x41c1f5414790ee 0x51c44680b90e36) (w 0x21dc2c680dd10c6 0x277a0a3c88b1136 0x187c20f8aa51302 0x1aec231888d0d6a))))) (q (q (q (q (w 0x194431865f0116 0x6401581470872 0xf62015c01900c6 0x4e2032c33f0812) (w 0x251c31f803d0036 0x1961c980650a52 0x6c1a88d8101d9 0x10546ad80a103ce)) (q (w 0x22e290898b0af2 0x2e4679842b07d5 0x1da406e886301db 0x21dc2c6888b1482) (w 0x1444688910932 0x64032802b1136 0x1ee4062800502f2 0x1960a9802b19ea))) (q (q (w 0x2d4472f8c150361 0x391c4b841398386 0x29043b4813910c6 0x223424c817907d2) (w 0x6c046889b000a 0x6403280c51122 0x54c01587b919ea 0x107c48c8cf28273)) (q (w 0x4e4193886312e2 0x1444688910932 0x196032889b0056 0x15e43178a8f0835) (w 0x2274045898b0c92 0x87435a831b0366 0x37443180b9049a 0x5e42b786cf05a6)))) (q (q (q (w 0x1aec446889b10ee 0x19540a980c50a42 0x19400c802b000a 0x2f32045c01900c6) (w 0xcb44ef8639189a 0xecc4b8841f154a 0x144468179064e 0x148404584390d76)) (q (w 0x54c01580c500ca 0x22c0468c690032 0x17f4472402b8032 0x30043f04065935e) (w 0x128c49f408b8756 0x4e601c8ad70e82 0x19e466a81d11205 0x28a409c87091c22))) (q (q (w 0x349c0a3c24d0c92 0x15bc36780dd10c6 0x9fc3c087cf0fbe 0x21dc44d88951116) (w 0x248a0d5c58d0056 0x27444f1853d0092 0x128c04581c38a32 0x6ac44b87e918a6)) (q (w 0x2b5c06e8863028e 0x131400c84d10b1a 0x224444a889b10ee 0x1f3c3d887811116) (w 0x1d5c369827f0fbe 0xac2b786cf1482 0x29043b480ec8117 0x218a076c005111a))))))))) (q (q (q (q (q (q (q (q (w 0x223424c80ed01ba 0x2244445808b000a 0x22e2c688771136 0x1bc448b83e315d1) (w 0x4ec1e8848f1e0e 0xf8c2b08e1681db 0x22342658499184a 0x642b286f701da)) (q (w 0x21dc045802b098a 0x37443188911136 0x3b42028cf481db 0x872076c08b02a6) (w 0x37443185611962 0x22342b284990e42 0x226c44880ed03ba 0xac262808b10ee))) (q (q (w 0x13dc07b89448117 0x2afc05385350e36 0x37609d8321091e 0x1264076c1d90e35) (w 0x1c6a0d5c0b9028f 0x2cc36541c598e2 0x2ec40e141d1838a 0x225c3f48c530946)) (q (w 0x74409c889d0d66 0x134432f857b1236 0x1b4c431889510ee 0x2b5c36e87a71482) (w 0x70e13f87811116 0x223424c80b90599 0x70e44588630386 0xd8c0d982e10535)))) (q (q (q (w 0xf242d1857b0512 0x13842dd85e3078a 0x1e0427b85290a4a 0x2e42b786cf04fe) (w 0x29043b48cf3083e 0xaa20ecc78b065a 0x21dc35981d9131a 0x33d4686888b112a)) (q (w 0x14446849910c6 0x22c0a981e30386 0x226c44880190056 0x15ec557851883b3) (w 0x13b43ae839d06f2 0x1a9427b8447154e 0x107c19781d9112e 0x5fc24c8cf30f16))) (q (q (w 0x1e9c0e18005111a 0x222c52086dd0ed2 0x226c00c808b09a2 0x218c448802b112a) (w 0x6ac446417f83c6 0x224444d808b01ba 0x640bf81e310c6 0x16142f389e08357)) (q (w 0x15ec1d185d11392 0x1e640cc83790082 0x90c29580f709da 0x1e9c05c88950032) (w 0x1da4679841f0dba 0x223424c84051482 0x218c44d8891000a 0x5fc0d58d0d19ea))))) (q (q (q (q (w 0x54c015808b03c6 0x28a452886968333 0x17a403f88b90ce2 0x101444b8199113a) (w 0x107c03882b30562 0x1ec43ef876919e6 0x22c13f8a410f16 0x5fc015889510ee)) (q (w 0x224424c815319ea 0x1444680b91136 0x1c60f188630356 0x12e44d6407f8d76) (w 0x1f9a045c51b0a3a 0x1a2c18d417f897a 0x20640cf87fe8333 0x6ae07e89270e72))) (q (q (w 0x20ca0ccc19910c5 0x8da0d5c1ab0336 0x145c30b83a100d6 0x1bec3be83e70e26) (w 0x3b1a035c2b31c22 0x14e459d80a7091e 0x111c20f806b136a 0x37cc51982ff0602)) (q (w 0x227413985e9176e 0x64268824d0d6a 0x226c43b80710aaa 0x1ec4431888b112a) (w 0x29043ab827f0fbe 0x1b542b782d30d9e 0x225c0f1802b0aca 0xae4446406b80fe)))) (q (q (q (w 0xe5439f84f70c8e 0x20cc28180fd18ee 0x70e44e85e910ee 0xb843cb85811261) (w 0x1a2c0cc871b038a 0x160445541d990c6 0x71407b879709e2 0x5fc44641e78e36)) (q (w 0x7640f380a70172 0x1ad444e81c30a42 0x1e9c03f889700d6 0x1b743ef86d30daa) (w 0x218c13f8a410aca 0x642c68877112a 0x1ae0f180710056 0x252a03fc0550745))) (q (q (w 0x22e09d808b1df2 0xac03584c51631 0x2abc2bd8b1882ff 0x10407b836506f2) (w 0x24a4298871b0a4e 0x1ad444e86bb112e 0x5fc045888d0172 0x1ac43b889510c6)) (q (w 0x78c038802b0032 0xacc381821c80d7 0xc042b7853f0d9e 0x2274139824d05fe) (w 0x1ad435d88771136 0x2e4038802b0b1a 0x1ac4318005111a 0x38b43cc408b83c6)))))) (q (q (q (q (q (w 0x75411980470d8e 0x356c3b18a670ffe 0x24a436880b907c6 0x13b42bd88aa808f) (w 0x33cc196841f189a 0x222a0bfc48f0f16 0x286444a898d008e 0x1f7c4bf817f0af2)) (q (w 0x290413f85270ed2 0x227444b85e91252 0x1ad443b889b112a 0x22c09385210d76) (w 0x5e4002888d10c6 0xac03881e300d6 0x22fa00cc1530032 0x1f741b840478efe))) (q (q (w 0x1c620f821280d7 0x51405a83a1158d 0x12a45d7408b8086 0x2eba0a2c7b10946) (w 0x1fa46298ad70946 0x1dac446417f87e2 0x3d20e1c6951852 0x31e444640f5865a)) (q (w 0x128c25487ac83b3 0x1f7c27e84e70c36 0x17c42e941e784fe 0x16ac70241ff83de) (w 0xe9c2f586128427 0x1c6c1a482ba8467 0x39c01b82dd0406 0x15bc3ea81d70ba2)))) (q (q (q (w 0x13c44f8423784d6 0x2a40d4424381ee 0xdc16e82030e36 0x75c2e880e7046e) (w 0x2a6135856f0faa 0x2854020885b111d 0xeac70f40e787be 0x132c3b386f10c26)) (q (w 0xa7419680e707c6 0x224c44d88970b52 0x15bc3ea827f0f62 0x36220ebc88b1122) (w 0x8de07b89f100aa 0x223c4f883ef0dc5 0x17841bc839303da 0x29043bb88770bbe))) (q (q (w 0x2804372816484d7 0x39c3ff832d046e 0x359c30983e307f6 0x222c0eb826b0bce) (w 0x21dc2c4889102fe 0x224c44d88970b52 0x1b4c13f87b10f02 0x349c2b787d51482)) (q (w 0x227435a85cb0032 0x3b2c038824281cf 0x27c407e88330a56 0x15bc169887701ee) (w 0x218a038c6dd0f4e 0x3a242ca42378d2a 0x1f5444988970b52 0x1c40b280410ade))))) (q (q (q (q (w 0x1b4c44e8a95112a 0x226c69380e71482 0x1bc27740718032 0x1d94317841f05b6) (w 0x3dc2b782d30c92 0xb6c77b84ee80df 0x1924322869909ee 0x1b2c09c40e781ee)) (q (w 0x179c135888b0487 0x42c083806f01ce 0x1c444d88770b12 0xb4c13f87df0f02) (w 0x24fa037c0190ade 0x70c764888b1282 0x107c049824d10c6 0x192443b87650c5e))) (q (q (w 0x15bc169827f0f02 0xcb45cd41c3814e 0x38440e788630b2e 0x37f470288190352) (w 0x126425484ad111a 0x1fd433c8677091e 0x25fc287850b0602 0x192443b86450d32)) (q (w 0x1f5413f87df0f9e 0x94436541a98ade 0x222c37181390092 0x179c2f0826b03da) (w 0x1c6c0b281c30352 0x16240f3888f00de 0x1c4324889310ee 0x1b4c13f87811136)))) (q (q (q (w 0x183c2e580191482 0x384411b406f9a2a 0x12a444685f50e82 0x206c0d48bcf0946) (w 0x1f3c6d985a90f62 0x224c44b829704fe 0x226c03886490032 0x261c43382ba8387)) (q (w 0x28cc40c824d0496 0x17cc2fa841f056e 0x33c41980e709de 0x21dc07b89f101fa) (w 0x1f7c3e787b10c92 0x123c2b782d304fe 0x22c76340cf9122 0x38421f87ff0e72))) (q (q (w 0x261c07780f30142 0x21dc44786291066 0x1b543bb827f0fbe 0x1b4c0b288910aca) (w 0x22e38d80a71482 0x1ffc0cf801b01e5 0x1792070c88b0e72 0x22c0708b6307fe)) (q (w 0x29c06a80411032 0x2244067871b02ca 0x36cc24782af0386 0x172c0378897052e) (w 0x192434788930b12 0x9fc3e7889b00e2 0x1be00c8a410da6 0x42c16d8b310ee5))))))) (q (q (q (q (q (q (w 0x19dc28587f48117 0x1c6c0538ec9050e 0x224c0d485ef0116 0x192451487cf0f02) (w 0x21dc125827f0fbe 0x16bc44a8d15083e 0x224c2b787d50f9e 0x1bc0b78a950eca)) (q (w 0x226c038827f0c92 0x17a4054408b8032 0x22c44b82731b66 0x1e9c0378a95112a) (w 0x21dc13f86dd0f9e 0x192434780191126 0x314a037c89b00e2 0x22e1f8807189ae))) (q (q (w 0x2a61dd8159017d 0x8a067c46d0655 0xab206ac95f038e 0x3560e380d504b2) (w 0x38611a8e590361 0x39e0b2804118f1 0x21c2077c0a71dd9 0x10ba0d4c49909d6)) (q (w 0xabc3db41c396a6 0xc843f38a73091e 0x92e1908386846b 0x1a4a128c0b911d5) (w 0x70a143c3bf091e 0x152c45a84e30a02 0x5943bb80490702 0x38a0e1ca410da6)))) (q (q (q (w 0xa2627e861b091e 0x16c31287a501a9 0x2de416f42a99c4a 0x1bb44f5878108e6) (w 0xcaa159c4fd0dde 0x298419542b78dd2 0x100415b42b9922e 0x12ba15bc12d067a)) (q (w 0x222c42d8a410eee 0x22461887428577 0xadc40c42cd89fa 0xb3405380ad00fa) (w 0x12dc446407d811a 0xaec154886300fa 0x27c4447887709fa 0x1bc44d8d271a2a))) (q (q (w 0x38c37f84aa80fb 0x223424784a90b06 0x5fc259844f03ae 0x224c44d887700de) (w 0x225c2e589f1111e 0x1f413f87b10f02 0xe22071c8910032 0x2b0462984a90946)) (q (w 0x1eac07184fd0c36 0x172c4f8889b1122 0x21dc447885b112e 0x29043bb827f0f02) (w 0x37c51e407d80fa 0x22340d584bd025a 0x34c43180b90d16 0x29c0a9888b1572))))) (q (q (q (q (w 0x1b4c43b888f13fe 0x1f6037807d1482 0x37e0538c790001 0x37c43180b903b1) (w 0x216c053804100fa 0x1f6447887713fe 0x12456b8093141d 0x216c4458a5b0576)) (q (w 0x9fc3c0888f13fe 0x50206fca410eee 0x144425484a31d9e 0x27fc44e87ed09fa) (w 0x248a071c88f0f56 0x2744431841f0a9a 0x12a42518aff0eba 0x12cc227888d091e))) (q (q (w 0x38c34786b3112e 0x226c03787ab01be 0x22542c389f11126 0x1ddc43b888f13fe) (w 0x37e00c807d1482 0x10bc2b683e71a99 0x24c22386cb0ebe 0x222c52d854b0092)) (q (w 0x27fc42d889513e2 0x29043bb8877111e 0xe64657888c81c7 0x20c40c803b0ac6) (w 0x19c3ff819d004e 0x20cc6b383e30462 0x227417385e90ec6 0x1aec44b85a90d6a)))) (q (q (q (w 0x1b5406f889101c6 0x1ec43ef86d30eee 0x9fc52085650082 0x27c403e889510b6) (w 0x226c43b806f111e 0x2272013c0191126 0x41c359803b8486 0x9fc3c088770216)) (q (w 0x74409c889c80cf 0x12406a88630d66 0x19c38d8165014e 0x9fc52087810da6) (w 0x1bc046889b10ee 0xa1a033c88b1122 0x5143b3407d86da 0x18c2041c27f0fd2))) (q (q (w 0x1f444640d58932 0x19c44b87db01aa 0x226c43b806f1116 0x472033c891004e) (w 0x249443140d5811a 0x251c4468001083e 0x10044ab84511296 0x179407b832d01aa)) (q (w 0x54c1c98d891476 0x1bc03380df811a 0xde40544067804e 0x148448f84f1111a) (w 0x21dc07b80fd1066 0x34c1d940e389a2 0x38c38d891f111a 0x64449806f1116)))))) (q (q (q (q (q (w 0x29aa071c067004e 0x2341e185e501aa 0x54c03380e301ab 0x2b7a033c02700de) (w 0x251420f888d0932 0x20cc01d852b1d96 0x3dc07e810b020e 0x9fc3c0889310ee)) (q (w 0x225a01dca410ed2 0x1f9c24786b3089e 0x12cc26e40e38d1e 0x38e34780e3111a) (w 0x1b2c05a820f1119 0x124071889d0272 0xec38d8165014e 0x1bc01388931136))) (q (q (w 0x1b4c13f87810b0e 0xee00c80671482 0x218a071c24b0cbd 0x3b405c81458002) (w 0x222c071888d0932 0x1bc013889b0076 0xee03380190b0e 0x3f427785211065)) (q (w 0x8d444b40ed81ee 0x3b438d80a70d76 0x224c43b83210cbe 0x2a451f8832833b) (w 0x2a626880f701fa 0x2dd4391849307cd 0x1ad444b889d13fa 0x59402486bb0d96)))) (q (q (q (w 0x223405f80b50152 0x224c43b888b033a 0x9fc3e787b109a2 0x2a652087690da6) (w 0x20641c68987019d 0x10dc290819309e2 0x3f40768833083e 0x512067c89101ee)) (q (w 0x38c44680cf0e7e 0x1da401d88910152 0x161c44a8a410da6 0x21dc44d802700ce) (w 0x136a013c01900de 0x1b4c3a38335042e 0x29043bb87690eae 0x19e039888a8077))) (q (q (w 0x1be1de8ccf0d39 0x18ac054c49d0eb5 0x138c1dd81570092 0x2a8a067c005111a) (w 0x33c2698adf093a 0x1da410b85050a02 0x223452087770da6 0x1e4c32c40e3800a)) (q (w 0x5041de842106f6 0x29043bb827f0f9e 0x3b639d87c70f2a 0x33c3c984d315bd) (w 0x1d5c3ca80ed0fc2 0xcd452087770ed2 0x33a076c005111a 0xcd42a583810fc2))))) (q (q (q (q (w 0x5a207ec005111a 0xcb423883df0082 0xc7c1d28bae828b 0x6ae2f58e18833b) (w 0xe0c0ab834519dd 0x1ddc3ab80fd0c56 0x10a42b787d51482 0x160a0ebc005111a)) (q (w 0x1ddc3ab80fd01da 0x2a40eb40ed9482 0x144468bd10706 0x5042d4827f0f62) (w 0x2a65208777077a 0x12404c86cb1365 0x1da4369816908f2 0x1446458cf48133))) (q (q (w 0x184276405199ea 0x11e4247841f0902 0xa9a030c52108ee 0xde424084ed091e) (w 0x55c67783bb07c6 0x22340bc833500c2 0x29043b48757000a 0x75c06740618a42)) (q (w 0x126401d859b15be 0x9fc3c08005111a 0x33e52087770ed2 0x13720ebc3db0fe5) (w 0x13ec44e87c90b52 0xccc21081d709fa 0x1e2c6798041065a 0x218c05c82a30f32)))) (q (q (q (w 0x1ddc067888b00e6 0x29042b787cf0ed2 0x224c44789f104fe 0x226c44884990032) (w 0x33e0138005111a 0x300c2308c3f03d5 0x8412282c30382 0x6c04383b10362)) (q (w 0x218c67783e30fb6 0x1e2c3ab80a702ae 0x224c0bc8a410c56 0x12640a98cf50f72) (w 0x222c446889b1122 0x6406280051daa 0x1212010c02702a6 0x21dc10e81b300aa))) (q (q (w 0x14446815319ea 0xcb4013807310c6 0x55e20788f4810f 0x251c52481ab1129) (w 0x2274224852b0f92 0x225c29785a9052e 0x33cc20f808702ae 0x1da4367832d0666)) (q (w 0x1e2c3c087b10f9e 0x31413f8a410ade 0x12640a98cf51126 0x14446889b1122) (w 0x840398863019e 0x2a2010c019004e 0xa742d480ed01c6 0x15bc35d87d5112e)))))))) (q (q (q (q (q (q (w 0x223444789f10076 0x222c01088931136 0x6401380051daa 0x2a654a829c810f) (w 0x222c04380611125 0x54c01380c50032 0x2d9c13540618042 0x2bdc0e683e3152a)) (q (w 0x1ad44fe8897113a 0x162405583790d76 0x84449889b111a 0x1ec44f8888f00c2) (w 0x14520877704fe 0x178a043c019004e 0x51420f829d0af6 0x13dc2b5852d0282))) (q (q (w 0x1f5452086d31136 0x48c10d40cf8ade 0x11b459083290142 0x5e40c086b5019e) (w 0x1840a980c5111a 0x27c404386bb000a 0x64013888f0042 0x15ec22f85e28143)) (q (w 0x51427b829d0af2 0xde427183bd083e 0x28435a840d0c02 0x1b4c030888d02f2) (w 0x15bc3ea8a410eee 0x226c04386bb000a 0x9c447802113e2 0x1a430a40a18032)))) (q (q (q (w 0x1ad444e8b750bd2 0xdfc1fe40698ffe 0x5041de83530842 0x1ddc2aa84f718fa) (w 0x191c32040cf9482 0x15e4247845f052e 0x103444e8b75019e 0x2254034805f0d6a)) (q (w 0x225c2d480a10b0e 0x9fc3d880870d76 0x22340bc888f13e2 0x9c062889b000a) (w 0x8400c889302a6 0x24c2043c0610786 0x2a5444a816f05b2 0x162432e82730c92))) (q (q (w 0x28644e88971136 0xdac78389531031 0x35444a800100d2 0x27f449486d10142) (w 0x21c35d88970d6a 0x22340bc802100c2 0x9c44d8877000a 0x8600c889302a6)) (q (w 0x1ac401040278d6e 0x21f4273888880c3 0x21e0f2837c80d3 0x2862588b290389) (w 0x1132062c1cf0781 0x2082067c16705be 0x123c2618a5f0772 0x41c062829a81ab))))) (q (q (q (q (w 0x316016824d136a 0x158429889fb0de1 0x297c18c881681c7 0x4ec4a684c30082) (w 0x29c05c80ad111a 0x4ec25a868681db 0x6cc61b86808247 0x55e15e857e828b)) (q (w 0x43c3c68a5f08f5 0x173a087c81f02ce 0x107c27941678a12 0x70664983e08357) (w 0x24c13785ad1459 0xb94319862f08fa 0x1b542b782d30faa 0x30e20ebc0a70aca))) (q (q (w 0x13c427b876707ee 0x9fc3ef85d506f2 0x7662f486dd0f4e 0xb740f7826d0729) (w 0x15bc36781d905c2 0x125c0a381070216 0x42e07b80b90f7e 0x766460828911b9)) (q (w 0x3542d88a930a69 0x9bc0eb86c7091e 0x80c0f8862f1246 0x258412687190afa) (w 0x2b42b782d30faa 0xed402540d58e36 0x1b2c36c8e0518a6 0xde43c7404b8d8a)))) (q (q (q (w 0x7be251833683af 0x6761fb819d0ecd 0x1d3a0f8c9c709d5 0x14d427b894b0bba) (w 0x197c19087e7091e 0x8d6254846e8437 0x4763ba811d0655 0x1b3c2988d8d0535)) (q (w 0xd6428642438ade 0x391447e8d87076a 0x93c0d98d630d96 0x1e042688209146a) (w 0xcc2b787d504fe 0x220c29880410db6 0x672019c3c31102 0x30ba0cec27f0f62))) (q (q (w 0xd60248165006a 0xcf448b801f0571 0x13dc3b3401f8656 0x28c02e82548093) (w 0x351451a42098726 0x19240f3424580ba 0x22246fc888483cf 0x217a125c87d0ffa)) (q (w 0x21443fd88591bf2 0x314c19a87ee84ab 0x9ae24b849107e2 0xc0a136c4990fd1) (w 0x25ec2ec42978932 0x25ec3e187668547 0x33c3f488e6854f 0x1945628a930932)))))) (q (q (q (q (w 0xba4398833a80cb 0x22341438850819f 0x20c3ac899909fa 0xd1c42a8a410ece) (w 0x9ac44642a98b96 0x6744e84287850e 0x67611a844f0946 0xade29b8cdb02e9)) (q (w 0xae64568ac5135d 0x107215ec61b06ed 0xb6602e8a7d0eea 0x177c5b183b714f9) (w 0xe4c16c42db8726 0xb7625f812285b3 0xb862f4851318ed 0xb961f6865f1119))) (q (q (w 0xc0e4158a871191 0x18cc20f8dcb06c5 0x19e218cc56f05a6 0x9343248cd5137e) (w 0xc9e002888c863f 0x29c31580bb1051 0x5e4677804102ea 0x4a43944329864e)) (q (w 0x126c4824129825e 0x5161968144825f 0x20a08ec8ff0239 0x212a199c375064e) (w 0x54724433b8042 0x29f4529820900f6 0x1624564839305b2 0x185411889cc8413)))) (q (q (q (w 0xb662d485e10bce 0x276c0c680a70635 0x1c6407b821102d6 0x4d43d882d903da) (w 0x21dc4498897049a 0x8242c4833b050a 0x3af2104c89b0676 0x82c5a388eb016e)) (q (w 0x1da456983270562 0x5c419987b10eae 0x4d452085a90106 0x224444b87db1116) (w 0x1a3c2e588771126 0x2de359889b0412 0x113c446848f17bd 0x224c0b581790966))) (q (q (w 0x6743ea893882e3 0x225a0cec5a90ade 0x1a3c44d889102e2 0x222a05bc33b016e) (w 0x224444b87db0106 0x2dc34785cb1126 0x29043ab83288107 0x22443ed888b02e3)) (q (w 0xcec05b80831126 0x1af4041c6b31136 0xe3c096801e816f 0x223440c8a7d0192) (w 0x79c24c84ad07c6 0x29444787ed09ce 0x183c19d889d0b96 0x7e0418891016e))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362992823),(2,1761313),(12,136354945515551),(14,76169189527141825707958298),(15,5030619483045578095401705899745312),(16,16644522015),(17,101716906524814),(19,16174759967),(20,15503909023),(21,1117021915707818015),(25,175120599693590832499393680360933014421187703307722774),(26,827030388608137522873677111307),(28,12987070831176561827872),(29,36574249258400280969076767),(30,14161666199),(33,517964540790104090),(34,851248505401106459),(35,70730425570698803507068954),(36,121502545084448),(37,7139717699650942731038497636999178),(38,87421510402193),(40,8892339563655398146081),(44,309514329482560009116032688150),(48,16980066335),(49,129208120205519),(50,58491143595847221928563082456961048608),(51,123157583872033),(52,76170370253860637745037344),(53,579425459663894030720105799722),(54,1062186709440144928164131512334),(55,7708172374925484602595248007774234),(56,3925385819705789048481302547171431579302223899),(57,123159195344929),(58,927794855726546961),(59,9298194903193631940710),(62,66196621237325128859770912),(63,1040451924674601105),(65,76473708734158226540937271),(66,8043730759781446647841),(67,8275507875632336085717309616029727),(68,309514329630138465305336471574),(69,479173073694554327207190252339709734019099),(70,15771754610),(74,8782565635006407006921444039057430),(76,71282163691516434097740894920224489494),(77,1053962173465280654),(78,10183021592041931055122),(80,556721892507939505766176609300892445040650),(81,116012369576095),(82,14698537119),(84,108207716346633456483983430),(85,12765664862997775466522),(87,981902378457251939),(88,11437526309087280939033),(91,74962256311734760719728695),(94,9150638968851158327395),(95,282281462117727569246406565910),(98,6287831734170838832575640127062031),(103,3724370105957280796572412520803682689225408584),(105,15772426423),(106,1544923141807955562306164113146372239102638067730763472922),(107,136901748514988),(108,121510666289355),(109,136901614207129),(110,571994494771501847447356047391),(111,581899526390633400106253287455),(112,1058446529826791566),(113,571990863640075441368765554710),(114,102816753819818),(115,86446129134725269484199962),(116,1139513521673158810),(118,389324404664698830578083149166215768039447),(119,14430101527),(122,1053962173464240143),(124,123623216840921568749264910),(125,990912328102273181),(126,57495885442119063234187121778248376346),(128,100065759387671),(129,132506923622514),(130,4243165518152532975645),(133,2442101759366354820398644733992113145494364187),(135,36225154660049913781514436500005314574),(136,129208120107122),(137,282277532887434866873424109578),(142,581898014790542433067499372658),(145,9187518998432672448654),(147,86871888511009),(148,418867204294189085),(149,12765664863547799822362),(151,623996741243946148984655372313),(153,68010157995617108115374222),(154,3383355),(156,123323420671536547729367072),(157,127008090284239),(158,467996951341241270804879163528),(159,1288047087694561294),(160,50583642456090),(161,932356184278818958),(162,8522940745992001486887),(163,66193153172863779785138198),(164,1017933376915390515),(166,20106541055307373028807192243696033818),(167,63140865398117378243453527212329074712),(168,37783175050991113221849110),(171,3911169165219880075336),(173,1974392),(174,16174768301),(175,1121524412870746278),(176,1121499123901980838),(177,76171182126839191989338268),(178,1288047087694594062),(179,4612095891077415190557),(180,1288046537603203086),(181,129206509109407),(182,12987588814957059964960),(183,1053968764427460658),(184,74961665673581001681002529),(189,86871888822305),(190,86871888756769),(191,61151627521332319459823603763085172768),(192,86871620321313),(193,4543799557756877097648252462030870),(195,123155772538913),(196,74961924054142260065067123),(197,1974481),(201,12618117929806504124441),(203,1058470720626278542),(204,1116992773346967583),(206,2515318406800869495211766445293600),(208,563012631691485213),(210,1121523315238363340),(212,337599989490849359727203834295085353582624),(213,986399379404070995),(219,10847194479830382329895),(224,113813010858126),(225,2535583483127539239161829783756826),(226,1842004685335289878),(230,4612231017210795745367),(232,15089702394911145582602),(233,563013732679770189),(235,914293953456300074),(236,5111736738432681950130636503375898),(237,1032495794575179479080858001434),(238,9150666051479267893455),(241,1892535),(242,1837521980254511180),(243,309521584070644009649404862496),(244,136355549880457),(247,487304456113845770582258270127587676749896),(248,337598327834239416652502011215532094046240),(251,16175128783),(252,129208119943282),(255,13356005718149585920045),(259,896300930824261719805153918986),(262,15772475575),(263,9298276030116714438770),(264,119857236893723),(265,1010270297844469834767580012637),(267,856757880895007686586643243027),(269,39050514756255542140988236154373152800),(270,93695994163116321102151711),(271,129205167005838),(272,14429937823),(277,11409670193),(281,111234531356220838533414989),(282,544997683828957216),(283,118209983176758),(284,15772000401),(289,6493501639415205978134),(290,1053956124741730463),(293,7140032174808780615930571496308768),(296,846787560677709626745616261151),(298,7140032174808780489829781929721886),(300,100617462112370),(301,102816485367922),(302,102816619585650),(303,119311441756367),(304,544750443698991235197847158899),(305,7708211984171665776226566818062434),(307,136904970092731),(309,479173070185680136428511368532915827367968),(310,4464621025927757422624),(312,115461137539186),(313,9298276037814301646908),(314,623994323983093688972834766890),(315,8671010166568364982386),(316,1012735900725291188677219966999),(317,7969808679346279465096),(318,569520125813064405312535650375),(319,413),(323,3925385808573524905810851008813596361555042336),(324,64984374927203939310100506),(326,63779392602162),(327,6936868843000473018281953585455155),(328,4746623644122356301449358861582367),(329,1396146674501828646),(330,1396146674501828630),(331,309521584070576445207083221021),(332,1396207697464320022),(333,1396146124410372118),(334,13208949747138566045766),(335,911200040096166688525549699102),(336,129205972459662),(337,614090802635495674542060470302),(339,5111761499046967536030421218492446),(340,39049277296515228792798413326486077470),(345,710642567847198789508945674266),(346,127005875159182),(347,127008760922271),(348,7140032177226632345205983198953504),(349,510060616031313097582314774554),(350,309519467786268800557179781152),(351,4612231017210728374301),(356,1121520566727778418),(357,486447589735653418),(358,4198810400709563766922617561538582),(360,14429708442),(361,3449203),(365,76171182131347190535807135),(366,75264155648675650097758323),(367,12987070831177367224352),(368,114852565058373787259985949),(369,4612231017211802509372),(370,58490616181380682658020269913045991449),(371,940939013525403961419945697309),(372,117269752542751101043810383),(374,109416273159295822887477290),(385,6937208072120736654353789046415415),(386,132506654679182),(387,10551947481160811274251),(393,842265499832369266),(395,7895918098815776399390),(396,66194370739048437453832234),(398,594278926599015239825683587153),(399,62481221061005004897964556338986418231),(400,120410953375858),(401,1035941169899167766),(402,1117015867454496920),(403,704545),(408,67797402372312750923445173886997069834),(411,7261360160768925175141195976376392),(412,284757040223115862520848039968),(413,16644522142),(419,1040418382992457758),(426,569518312424578215683681878046),(429,100953571061030451168559183),(431,569520125517628268653828104214),(433,58830449360938),(434,986402131404865678),(435,16711803063),(438,353),(439,2535585955985303265378411156332566),(440,70730646877534465519370282),(441,123709286916303),(450,263428914408203592401049964223101294572569326965227551),(453,8634112174271494742030),(468,12765583798204147130397),(472,55315034689386229911437448),(473,100061396852759),(474,12987016787981905428497),(477,463918595677175822),(478,1558296054712582170),(479,12987016787981637378080),(486,1504246261309063238),(487,136905640812658),(489,896306371617738378730550288463),(490,132503702003885),(491,8634058098081557733406),(502,12986944724889504055321),(512,132505379938511),(513,134155586650226),(514,16174932113),(515,132505044328590),(521,9298217461877927280794),(523,131953543487632),(524,32156849903345165088026223914710504380701331423263),(529,470998320466051795553780915749505871372314),(534,134155586912370),(536,129208120033394),(538,118211795902578),(539,120410819158130),(540,129208120270962),(541,38219726894767858523100628846864089120),(542,9298276029016866521177),(544,72544035606949261717733408),(545,68457574539831355936373721603198156810),(550,8855419053355559501905),(551,307045703955184262902547415072),(553,1035891143395065898),(554,842273747042017394),(555,95119165669521),(556,124259109585010),(558,115456841883737),(561,8671010108833265868823),(563,73752592536779443454320793),(570,5801393139456613075406372145987615),(571,1540279456911376406),(572,1540278906820018198),(574,61484056442545548688442607980019204146),(586,8523359635189951357043),(591,31133418933302401050091542),(594,129205166882958),(595,8855473096552094556231),(597,1747449987975569480),(601,307045703955184262902547406880),(610,15705333875),(612,16175128802),(613,1117015858729320480),(614,9298276030116445962354),(615,846779545558401138),(618,134705409581170),(624,1585320401323098192),(625,1558295504352788506),(627,563003285842821152),(629,41210733274188887150868609200074178592),(634,1058459717925560335),(641,138550948626493),(643,94012271190042),(646,1837521980522823709),(648,37782510941182860168790047),(650,124808731189362),(657,76170591596771825752129568),(659,3481963),(664,17594266599438),(665,16926990787607296603275286),(666,53332488683552),(667,15503999127),(671,30790016974870),(672,284755528881373903497283764246),(673,7140032177226189398194071995605024),(674,56831271426894235342291427456484769871),(675,29319845686869884500394006),(676,7626800098753644282063944331755574),(677,12765628834750780792858),(679,134705409843314),(680,708172734500929640585205383199),(681,355801964828901393),(683,86446866914381592246091807),(685,72541378996576721530257438),(687,544983387359035417),(688,8523328116583991533599),(690,432),(692,9298240005718076661856),(694,3948067152569081397327),(695,420),(696,34156102471269142070222927),(697,123155772473377),(698,981904030208155763),(708,15436898419),(709,8855477605104021061746),(718,15503999191),(719,134704335839346),(725,13577312604388663763017),(727,113652235457531251960594505),(729,136905641074802),(730,8302021239699286474866),(731,36271648864101102147436584),(732,563003285104230429),(734,37783175023969513712836634),(735,1121523315976626377),(737,5030631863655118179298559530901591),(739,136355549864162),(740,1017928977057505394),(747,4612203994514123972650),(749,106389051186294267465375761),(753,9298276030116244635762),(763,5111761499046524597998770563842078),(764,1013428127752511641),(765,123155504037921),(769,123708951314577),(771,72544293987523164351414387),(772,41210733333608800110643659473311490070),(773,100617260703897),(776,12550856863),(781,563003285842886688),(784,102816619053134),(788,940939013525403965817992208413),(789,463919145969901590),(794,9334894775044209459368),(795,1139534964968824946),(797,1121520566459342962),(801,1017933926738837618),(805,563003285842837578),(806,255041945254986797511415685137),(811,36272091640008665385730100),(813,4612167953620597448730),(814,623994324019996184869802205299),(815,8338914727845095194738),(816,17780392067639157665472765989098807306),(817,9335174021861613166706),(818,111834272426527470155358258),(819,846825948315481241548315213846),(821,9298276030114096889970),(825,1121520564580032626),(826,1139547610090455154),(832,66527433523256),(833,1013430326775996573),(834,131957033476273),(836,103915929870504),(837,83566574952471),(840,4612212999513684181024),(841,120411020517490),(842,118209983733875),(845,1099002568590942322),(847,27506272499040244306853919),(849,103916399624347),(850,508960090381549647),(852,424),(854,100954161410891702050938959),(855,827043686533867342118183862342),(863,26105495562),(864,15090940898555722252306),(867,213308745809960),(869,27447672842),(870,86867525984283),(872,3481969),(873,3514655),(874,3547451),(875,138546586230899),(877,8634112156672665083962),(878,416),(882,3288653839),(886,3383583),(888,53332220182560),(890,4427475311459307946008),(891,3547423),(892,9298276032309361516649),(894,129206173704365),(896,986391133402873998),(900,3350823),(901,3186987),(902,261232970529128458),(903,3350827),(904,234214121611264016),(906,3186995),(907,481935743771099215),(908,517946396431958042),(909,17594266632214),(911,15571149015),(912,3547447),(918,13577366650333239771184),(919,113810192195734),(921,136355885244595),(923,846779546565165170),(924,10551893412126692425745),(927,10551929453568162258970),(928,224306009833544),(930,1121511768487010418),(931,4243215057748501389391),(932,921139219441970303187357958226),(933,98967590617230),(936,846853145309220564801958363154),(938,3481935),(939,3514703),(940,544988887064903712),(941,3357699280217553043466),(942,1017928976990388338),(944,10551947455322220896270),(945,563012083009781840),(946,63779392733266),(947,53332488618016),(948,3514711),(951,3383643),(952,68727262249052),(953,563016481593065532),(955,3514715),(956,824256050064777366),(957,563012083009585200),(963,4612194984015663063088),(964,1058466323385245810),(965,396364600662482975),(967,517972787932512298),(972,247715023680618510),(973,102815948292238),(975,3481959),(976,297137346941367964621597106216),(977,12349530271),(978,13960339607),(979,3416427),(980,7505070978810781986970028349177906),(981,436899196801646618),(983,355801964828868625),(985,623989487689330235919275655198),(986,12282380441),(987,544997684231733304),(988,123155906756641),(989,8634112177563386011744),(990,68010010345069779467100183),(991,66194370657973198062354454),(992,106390084357094681826557981),(993,9298167939323516395550),(997,963870386419859479),(998,563013732679901276),(1000,64987511270063823201181838),(1001,563003285641101341),(1002,3449191),(1003,101716235460750),(1005,131955220553809),(1009,8338770595064497520754),(1010,827009236169709322316370542671),(1011,986407080079573106),(1012,508960090113040416),(1014,1135026959375073312),(1016,10551893412126692392977),(1017,544988887400505424),(1019,76170222544830296958304288),(1020,11437373169657520111647),(1024,1080987069696835665),(1030,136904701427881),(1031,9297870661063897899023),(1032,4169428079254035374094),(1033,1139531115805499549),(1034,70730646661362233630933022),(1038,986406526230118514),(1041,9298240005716868702286),(1042,70729761325728686972256298),(1043,109412398870107956041179215),(1044,1117015863091470423),(1046,76170591488721168286089246),(1048,74962256262181963698995232),(1051,65289927079803383096459400),(1052,129758144512187),(1053,16175128721),(1056,127008090284208),(1058,1134992874514653275),(1100,8634062633025789968498),(1114,409868250168680467),(1117,1117015867252736089),(1118,12618117929805699014681),(1127,4612194978516896579613),(1128,12618009843414642122777),(1141,103367622153040725921095702),(1142,12322934001327489499206),(1144,846820507706706249576388157522),(1146,114363102445713),(1147,127008760971335),(1148,563012083009683516),(1149,9150621011629736509529),(1152,129206509478033),(1155,13355924648408021327914),(1158,1121520564311597170),(1159,14497276047),(1161,871575682010008341325995057232),(1162,1017933376915914866),(1164,343),(1167,1058469622188793970),(1168,10551785325185745502233),(1169,1751930493697449994),(1172,3473467),(1174,114905475416096),(1175,15772115095),(1177,1053968764359983142),(1181,986375740105891982),(1182,8855148803293056737310),(1185,9298212975317508284491),(1186,990912328974418034),(1191,136901479882905),(1194,102816619290738),(1195,116562259992721),(1196,109412145684622),(1197,129205166981262),(1198,16174596241),(1199,12349530262),(1201,119861197004915),(1203,7896134288640320413774),(1205,9298276030114566692978),(1206,113810125070489),(1210,15571148998),(1212,75264635128894884081279129),(1214,896344759624742151614636867626),(1217,351322003829030927),(1218,13892706320),(1221,123709622419609),(1223,103914385932346),(1224,8701777716707368020838010344628256),(1225,1139513522008596634),(1226,972895731106496535),(1227,120410953343181),(1229,7969961814928823419033),(1230,127006882013353),(1233,4612194984015260409898),(1234,1013431426891784399),(1235,1040449725382910154),(1236,1139531116141191322),(1237,842273747041992818),(1239,12987052816778924843040),(1240,8634062632476034154611),(1242,11437499272096421175318),(1243,3449175),(1244,311),(1245,6936818044912748806259),(1246,846779546565034098),(1248,15772115120),(1249,12081045649),(1250,842273197286178931),(1251,9150593984536427307062),(1253,3416445),(1254,113811266027679),(1255,1288047087694594070),(1256,213310893555784),(1257,114363102445727),(1258,1842022277454192650),(1259,1139531114798792861),(1260,1121520566325100658),(1261,113810125045910),(1262,986405979695562867),(1266,102266863534195),(1267,12684992682),(1269,3416411),(1270,8338910223695779127410),(1271,120410952818802),(1272,119859249930267),(1273,911196412728069753011326812190),(1274,132506654916777),(1275,108203325485551235583762470),(1276,127558852591799),(1279,409860003831472150),(1281,8633787858466026315806),(1282,13892976809),(1283,10671571097),(1284,116560246309013),(1285,8634112154473709068347),(1286,1135030266030686301),(1288,986375740105891990),(1291,127007553347726),(1292,136355549864143),(1293,103366957998188231465033759),(1294,20106541055307373028807192243696033815),(1295,1053962723422486682),(1296,9150598470542459920441),(1298,9150666051479267893407),(1304,9298275992726473170974),(1305,13651153631026661179442),(1306,128655344058510),(1307,12550832273),(1312,428),(1313,12684992654),(1314,1396207697397170198),(1318,12987192428367037726752),(1319,136351858401432),(1324,871585958027008451779867836448),(1329,15637749902),(1330,15503540383),(1335,128105185640590),(1337,968389380955103382),(1342,114363102478495),(1344,100617193595030),(1350,123703447691379),(1352,8302025743848468324497),(1354,128658296430691),(1355,1013431422864801934),(1358,12987016787981636984849),(1362,47834259308566),(1364,132506654711967),(1365,116004315774998),(1367,13356005721448725102666),(1370,106390785351392678063595552),(1376,12765709902292852490266),(1378,9298140911124588765262),(1383,83571004678233),(1384,986376289995956366),(1385,13577312604388730871887),(1386,1053962173465305230),(1387,12987052816778052313120),(1391,12618036865563303231567),(1394,120410483581133),(1395,100615985537169),(1397,8855364996965891448886),(1402,14497276114),(1405,109412078534798),(1408,6494033124652764831889),(1411,136904701657257),(1412,13577920662914648899632),(1414,100616052662417),(1415,13208413754460270772294),(1417,12986944727088460570656),(1420,15503999183),(1423,886401642377635721902182555727),(1427,12765561280205473407007),(1429,8080516178031825715357),(1435,9150404781668655423511),(1437,11437373169657520209951),(1439,59487983428382150590640564383324520527),(1440,102815075917981),(1446,8634112154473641828406),(1452,1053962173465026702),(1453,1053962173465051278),(1455,9298240006267967611082),(1458,12618009843415447429145),(1463,14429716639),(1464,100616052662414),(1467,1053962173465051295),(1470,118211594076303),(1474,139103053611165),(1475,15348200029416728420384),(1477,14020088509751939129436),(1481,8855491084563197567006),(1490,130305953980587),(1491,87971601793169),(1496,1630361895557636173),(1499,114852565094406983399596124),(1503,1135043461982617789),(1518,127008090284191),(1523,87421711761553),(1526,120960977551443),(1528,136903762043084),(1529,12987070831177098764368),(1534,2140056523923073073162),(1541,74961665934843113161072789),(1544,111225787599529900205940815),(1553,986399382491603098),(1554,10551929453568162258958),(1555,76473708738656327737770163),(1560,113808983597131),(1561,114363102011467),(1562,114363102470286),(1564,7707625170669437038695704552898632),(1572,127558852665510),(1575,118761685827751),(1577,12987016787981905813536),(1587,1022419931562860686),(1590,61057653792546199937327158),(1591,1013428126947156118),(1593,129205167079578),(1594,1441943),(1596,118211392749710),(1598,123709890822301),(1599,102816485294234),(1600,13651153631026661310546),(1601,1139531114798727325),(1605,132502560841870),(1606,129205234262170),(1607,75263159357832243644145800),(1609,13356056718),(1615,1058470171877425339),(1620,127005405561001),(1625,1121523865061097589),(1628,1135011021960126620),(1630,1053962173465280671),(1631,14430101663),(1642,11437499272096421175334),(1646,13651396827605965365330),(1657,12617969311018801094687),(1658,123155906691105),(1661,1080994218401956011),(1663,10738720921),(1665,11812552847),(1666,1441962),(1670,123155906789409),(1672,11409866911),(1673,1013397337601654926),(1677,10671571094),(1679,87421443293329),(1694,10738720792),(1695,3357699280217754394696),(1699,124258908258418),(1704,15503999152),(1705,11812544657),(1708,11409891473),(1710,10671562897),(1712,16174710961),(1713,351290667613413386),(1715,13577348635934797389872),(1723,14429905074),(1726,14430126223),(1730,120410617364573),(1733,9298086833846011830353),(1734,11811479567),(1737,9298194954321929101383),(1739,13356577678601401155626),(1742,824246153520562329),(1747,123705729663121),(1748,1135036313881682090),(1751,842273747646120104),(1752,9150404784419448447030),(1758,13892927654),(1759,100617260761254),(1770,13208413754460270772262),(1774,9298212923639857995875),(1776,1139513522210095258),(1781,8265123242997524987979),(1788,106390084321065885076029457),(1789,11812544654),(1791,138554237534395),(1793,132503433461929),(1794,1837537373954220104),(1795,100617260679327),(1802,100617260679191),(1810,13893034160),(1814,213858971279387),(1819,123709756661965),(1820,96768432914471),(1825,9298001285247925452954),(1826,3320675157441081655306),(1828,13892976806),(1830,14020088509750865256508),(1838,139100906021032),(1840,9298140877039728304144),(1842,8043744286519219970071),(1855,9298212975316300472413),(1859,119857237205085),(1866,83569393541151),(1868,940910601039015841510602686524),(1882,940872213253382008009491488797),(1883,69291121041790809157195973726378098714),(1884,8855328947281171587153),(1886,100949475365906288218857486),(1893,1139531116342124698),(1896,111829881547431942942285874),(1898,126458200178759),(1899,138548934877277),(1901,109412029908202684592807978),(1906,123707340349585),(1907,1013397337870090382),(1909,128656753508535),(1910,14430101654),(1911,14430101687),(1921,15100797081),(1923,136351656902713),(1925,12765561280206010277919),(1927,10671570977),(1929,5866771765250040143951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457767 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223c78380bb1421 0xafc0f3831f1066 0x224c05b860f0b96 0x1c8413f87cf1122) (w 0x22742b782d30aca 0xcec14288770106 0x2ee0c68ace816f 0x5dc0ba87ed0242)) (q (w 0x4b606480570436 0x223476a84990579 0xa1405b812d0413 0x20c44e88910676) (w 0x1ffa00fc01f1116 0x29c08083f31a3e 0x5ac445862b02e2 0x224c1938179050a))) (q (q (w 0x7c19384990676 0x20e0bc8cfe803f 0x33fa00fc01f1121 0x7c44d40b7831a) (w 0x8ba096c6b5003f 0x2dbc44641718366 0x64467f88190942 0x1424283806e831b)) (q (w 0x9fc3ef888f0422 0x1be4198a410eee 0x128444680c90fcd 0x140c0378f031032) (w 0x1edc18f848f031a 0x1594390827f0f9e 0x227443b856f05a6 0x3c1c5108cfe80df)))) (q (q (q (w 0xcec00f889300de 0x1aec0968897050a 0x212a00fc89b003e 0x1ac400f406f8aa2) (w 0xa342d38cb28193 0x121c196841f0b2e 0x1c8414d80a70916 0x4b62b787d50aca)) (q (w 0x29c59d8eed1119 0x9342b28721136a 0x1f6c3488ad28323 0x18cc2c781911116) (w 0x130c243841f051a 0x223405380ad1032 0x93459d8cd5136a 0x1594390827f0f62))) (q (q (w 0x224c00f856f05a6 0x646064889d112e 0x14c44ff84f50e35 0x4b426188188437) (w 0x223410d828b015a 0x159437b824d00de 0xabc4258893003e 0x142c0e88330815b)) (q (w 0xe4629803509ce 0x2b4096c88b0fb6 0x225c44e884b0322 0x3242e588931122) (w 0x159437b827f0f02 0x2b643b8a410eae 0x646419818f0ffd 0x5ac44786291bf2))))) (q (q (q (q (w 0xb6c4488897113a 0x1e0405685890192 0x159436a827f0fbe 0x86e43b8a410eee) (w 0x9ac08b82d11119 0x314c2738ed7111e 0x227444587db0fd2 0x1e044498891112e)) (q (w 0xa2e520875704fe 0x2b406485cb0436 0x223c36685bc815b 0x2fb210dc89d064e) (w 0x2e41bc8aa516be 0x224444b884b11da 0xcd4158ca410eae 0x1410d865d1116))) (q (q (w 0x3244498877064e 0x34f215ec0ad0b12 0x3b54520876911a2 0xaf415fc89102d6) (w 0x2b4193800502f2 0x7a056c01f0d72 0xa2444642bd8d72 0x37c037888f13e2)) (q (w 0x159437b884b1122 0x1e0437b8757025a 0x212c13f85651482 0x224c4488897113a) (w 0x21dc05680c90b96 0x294145406f857a 0x37e03780c90b96 0x5ac6fc81a10321)))) (q (q (q (w 0x224444b889d111e 0x1bc05680c910ee 0xa2c06f827f0f02 0x1be03780c90b96) (w 0x22743ed84e7111d 0x7c35c806e81bf 0x33d402a811c80df 0x47402e8142823b)) (q (w 0x260a08ec1790726 0x3c2c59387990852 0x212c27e80b913e2 0x29043bb83271122) (w 0x17c44788770786 0x474064889d19ea 0xf8202fc0ad00de 0x4c008875d032e))) (q (q (w 0x17c02e81750146 0x1bc0bc80ad050a 0x6d40a7853e8023 0x156424b85990132) (w 0x151405c857b02aa 0x212c1588ebd17e6 0x1e0444888970fb6 0x1da43ab827f0fbe)) (q (w 0x22742b787d51482 0x222c19a87b901a2 0x224c33684d1064e 0x212c05c849e80bf) (w 0x223c04cc3271122 0x224c43b888b00be 0x7c03780ad0192 0x14c56840118022)))))) (q (q (q (q (q (w 0x5e467f85fb030e 0x5e415f801080a7 0x1ae40378327000a 0x27c41444011803e) (w 0x30c776405f911e 0x22441b7888e80df 0x1502051c84b0172 0x25b440c81010936)) (q (w 0x6c64740ad9066 0x7c35b80108193 0x125c0e7814e8023 0x87459d81510ab2) (w 0x224442580b90f16 0x1f7c3dc80d1064e 0x9342b2872104fe 0x227427e82ba803f))) (q (q (w 0x2244425888f13e2 0x3b5c03a87fe823b 0x2fe05c80be825b 0x212a0a1c85f11ba) (w 0x32fc4254151814a 0x223c24c83388323 0x16340cbc89b1122 0x18c44683c30022)) (q (w 0x4401581910022 0x44015884a8323 0x1c7c342822c8057 0x6865ee81cb00ae) (w 0x20cc0dac0b71031 0x440d0802a8517 0x225c136888a8343 0x2234136c89b1122)))) (q (q (q (w 0x6460d081910577 0x68600880290055 0x22342af8f031031 0x21dc15ec89b049a) (w 0x6460d081910056 0x206409480b71065 0x5ac3ed855f0fe6 0xc9c0bc889b1122)) (q (w 0x6440158877049a 0x64400282bc82d7 0x5ae43b816b0056 0x1c844da80b70201) (w 0x192424c867b0fb2 0x1acc014889d111a 0x2dc7834191850a 0x64644d82850322))) (q (q (w 0xa444e82971119 0x22440c888330d66 0x21dc0b580111136 0x20ec2fd41918056) (w 0x5ac00881910106 0x1aec0b5402b8056 0x40c2e3402b8056 0xac00880838872)) (q (w 0x42081c6b10057 0x5c414d406380c6 0x28e051889c82d7 0x43a0b8c0df1121) (w 0x123c261804107c6 0x4ec16e89a71122 0x43e0158011050a 0x86a0c8c10302e1))))) (q (q (q (q (w 0x2d940da41a18206 0x223c2de84270422 0x1da4108c891113a 0x844446421b9482) (w 0x43c42542978052 0x440d28029071e 0x43e43b80630056 0x28c21381670159)) (q (w 0x93427e810f111a 0x21dc448889d111e 0x28e0318103050a 0x1d343a083570d5d) (w 0x1bdc01a81d0815b 0x43e52087570aca 0x2234319849702ad 0x45c2778bdd083e))) (q (q (w 0x143c056810f1096 0x112c3ab82d309ee 0x15bc3b38833091e 0x1f6c46787e91482) (w 0x224444e88971116 0x934268858d0b96 0x4408180a310ee 0xac35b80a30322)) (q (w 0x53c3848e048147 0x2cec19781cf0372 0x212c00f80d1043a 0x224419380530f72) (w 0x9fc3ef824d113a 0x1e045f985650e42 0x227444587db04fe 0x19b42c688771122)))) (q (q (q (w 0x28c19381030056 0xac35b80630022 0x21dc10d81a080c7 0x18c05183270206) (w 0x2612031c02b0d72 0x223c04482cd07f6 0x28e448889d112e 0x2b600880630221)) (q (w 0x223c13b80591119 0x227444587db0112 0x118c05688771122 0xac35885cb068e) (w 0x166142801100c6 0x20cc24d893b1031 0x233c3f4808d111a 0x225c44581710052))) (q (q (w 0xac3588891113a 0x2b402c80630022 0x10c202cc02b0d72 0x10e435882b1065a) (w 0x4403181111116 0x2260158059064e 0x2b0435284971a7d 0x223c4f884fd1e16)) (q (w 0x225c52087770112 0x227443b83271122 0x164088888b0d62 0x442e583470056) (w 0x4421c82b700c6 0x1ae402c817900c6 0x4601586b70056 0x212405c80330e7d))))))) (q (q (q (q (q (q (w 0x159437b888510fe 0x120a015c88d0022 0xd2c4cb803d17e2 0x16619d80339dda) (w 0x1ac419d402b8056 0x19440e786c680c7 0x1cfc10e8b3b1c5a 0x225454a8a0b03fe)) (q (w 0x1bdc142889d02a2 0x1b743d385650e42 0x22340158063049a 0x314a015c01100b2) (w 0x22542f4810f0426 0x227444b888b1096 0x1ec43c088931122 0x21dc031805984fe))) (q (q (w 0x30c2015c0110056 0x92c0348aaf00aa 0x221443f86b11112 0x9fc3c086db1106) (w 0xcec00886dd0f4e 0x35433240698056 0x224444b89f1112a 0x15bc16982851126)) (q (w 0x1a4015824d0022 0x472034c84b00c6 0xac034887700c6 0x2cec0e786f48057) (w 0xc9c2b28721043a 0x7fc328884b049a 0x18bc36e87a70c92 0x9342b782d30afa)))) (q (q (q (w 0x1a4031889c80d3 0x224c43b87b901a2 0xae008802b112a 0x1c6407b801313b5) (w 0x18e5bb81ed0136 0x1a6008805d014a 0x107c358845d1135 0x1f6c54a86f10c66)) (q (w 0x2262b782d31122 0x2384453817f11ad 0x1ec43c088cd11be 0x1a404440ad84fe) (w 0x440158877049a 0x3dc08b801c80d3 0x28d40538a44803b 0x226008805d13b6))) (q (q (w 0x314c31983790355 0x222c44a8a95155e 0x1e04448889d112e 0x1e9c2b782d304fe) (w 0x7404480d18dba 0xac00885650e42 0x2260348877049a 0xac008805d00c5)) (q (w 0x2240b8808910ee 0xb4c332406380d2 0x14c12680050ade 0x44015806310ee) (w 0x282a031c6b50057 0xa14031889d151a 0xae43b802b0022 0x222c44783d31129))))) (q (q (q (q (w 0x18e449889d112e 0x5440ee81971119 0x2232034c58d0786 0x212c034826d144a) (w 0xac26280190d6a 0x1540b640698022 0x22609d8123091e 0x2e461280c50e7d)) (q (w 0x1a63588068818b 0x41444786b500a5 0x206405b88330252 0x6444d884b0abe) (w 0x1ac41938877049a 0x3812029c02b00d2 0x314c01a81d106c2 0x2244458ad3077e))) (q (q (w 0x9fc3d887811122 0x29043ab85650dee 0x22342df86b9112e 0x212c2f48021018a) (w 0x131444e8897112a 0x1bdc029802b0b1a 0x4443b85650e42 0x1f6c05b8a4c80d3)) (q (w 0x223417081511066 0xa444a8891052e 0xac0a9889d112e 0x9fc3ef878100a6) (w 0x1a40088a410ed2 0x6d4281408990ee 0x4444d82730abe 0x2234062c6b900a6)))) (q (q (q (w 0x934034802b0052 0x7a034c08910ee 0x87433681b311ee 0xc9c262884b0042) (w 0x227400885650e42 0x1a443b80530056 0xac00c884a803f 0x84200cc01f0d72)) (q (w 0x21dc02b8173003a 0x29043b4832702f2 0x21dc12680c4803b 0x1a400c801d064e) (w 0xa6451a401980a6 0xea4419401d814e 0x2064447841f016e 0x2234256865f0eba))) (q (q (w 0x224444d84b3089e 0xa14425868f1126 0x1ddc2c3801910ee 0x225c00880211482) (w 0xae05388ea803f 0x15c12281751116 0x224c448889b1096 0xc9c0bc80210022)) (q (w 0x7c029ca410ed2 0x15c0e58a34803f 0x4400f80699096 0x5d200fc6b10042) (w 0x1af200ec057003a 0x4400e4089803e 0x197c02f401d82f2 0x1cfc08580a280bf)))))) (q (q (q (q (q (w 0x16402f888d0172 0x6443b828502a6 0x224444e8895112e 0x7c2b286f70b0e) (w 0x63c55a40598022 0x440a88245111e 0x1f6c172405f9096 0x2dc40c805f02e2)) (q (w 0xb8441980591096 0x161c13f87810fbe 0x225c43b8019050a 0x7c44e8011112a) (w 0x3b405140599122 0x22400f8877050a 0x125c025405f80b2 0x30940718107005a))) (q (q (w 0x37444680b90e7e 0x225c43b801900be 0x1e0402c8891113a 0x7c2b286f704fe) (w 0x142c1b087408097 0x314c6088039021e 0x21dc025888b0fd2 0x224444e8895112e)) (q (w 0x7c13f87b10f02 0x5443ed404b8022 0x223424d83ed0fda 0x212c05b80291032) (w 0x1f7c17088330096 0x225c43b827f0f02 0x7c44e8011112a 0x1c42025c0591122)))) (q (q (q (w 0x23e42d682ff0602 0x15742ac87630ef6 0xf7c4ec895680b3 0x33d4008858700aa) (w 0x33cc196841f1daa 0x54c0c280590f16 0x225c04488770032 0xc9c448889d112a)) (q (w 0x12c0028a410ed2 0x1664498011003e 0x2064080849b0645 0x16442580b7048a) (w 0xb84419832702f2 0xa14025827f0fbe 0x2244008889510ee 0x16644b801f113a))) (q (q (w 0x1494263843708cd 0x158202fc07f0b66 0xbfc1f08657092e 0x1f34210837906fe) (w 0x13f47858ac111f2 0x15402f888f13e2 0xc9c044866d0032 0xb844198a410eee)) (q (w 0x225443b827f0fbe 0x225c00f889d0022 0x33d44488e9500b2 0x16da02fc04b02a6) (w 0x125c47c82ff0602 0x1e8203fc3270ab2 0x1fc3c584e10a1e 0x1e1c6088bf303aa))))) (q (q (q (q (w 0x21dc02f888b0fb6 0x225444b80890cda 0x1e041938891113a 0x7c025827f0f62) (w 0x1a402c858d0022 0x1ad400fc01100b2 0x166781801e8097 0x223c173818d1065)) (q (w 0x1edc250888d0cbe 0x224c02c88191e0e 0x7c43b80190b0e 0x226c44e8895112e) (w 0x9fc3ef80211096 0x29043bb85650daa 0x212a00cc011050a 0x51445e40599e06))) (q (q (w 0x206478380b10942 0xa4446805980b2 0x290439087690032 0x8444d884b0aca) (w 0x1ae4025801f050a 0x35742b94019803e 0x12e3598018803f 0x17e44d86d702dd)) (q (w 0x440258877049a 0x62034c0190d6e 0x9c425407f8d76 0xa2a044c019004f) (w 0x1fb444784ad05ce 0x82444540a3913a 0xa1405180a50cbe 0x9fc3ef80690b0e)))) (q (q (q (w 0x29043bb85650daa 0x4444a808910ee 0x22440ad804b113a 0x14c00c86bb0032) (w 0x14c35b801880a7 0x45c789405380fe 0x26bc0528ed71116 0x1e0444884cb0146)) (q (w 0x159436a827f0fbe 0x16444d8a410eee 0x212c44d8029111a 0x1c84010805310ee) (w 0x225452087690aca 0x4614280110096 0x7478380b7003d 0x164010884b050a))) (q (q (w 0x8402982851136 0x29043b485650e42 0x6435b8011064e 0x660e58c488023) (w 0xcec43180c713c9 0x44431401d8022 0x12ca014ceeb003f 0x3bbc35e888d0d1e)) (q (w 0x216442a885d10a6 0x740108011108e 0x38943bc8dbc8097 0x218c029c0c7038e) (w 0xad2025c0110096 0xcec02e801f018e 0x1444446404b8096 0x227444789f10512)))))))) (q (q (q (q (q (q (q (w 0x7a02cc89110ee 0x2dc2025c04b06ce 0x1cc431406980ae 0x7a025c0110096) (w 0x9c014804b01a6 0x482014c01f00a6 0x12e063804d15ce 0xa8c026c6951119)) (q (w 0x44010884710a6 0xaa2029c6b10052 0x213442c885307e2 0x14c014802110ba) (w 0x106402640538d62 0x13443c087570ed2 0x224c02c81351482 0x225c425888b1122))) (q (q (w 0x172c0148877041a 0xa1a039c01f00a6 0x9fc3f487550f02 0x21dc26885cb1252) (w 0x2244014888b112e 0x1cc00f820d1126 0x14c014889101be 0xe140508e0480a7)) (q (w 0x22742f484e70b56 0x2ec4225803500c2 0x1b4c3ab87690f4e 0x1e043d886dd0ece) (w 0x2a5409a8a410de2 0x222c44b81e31126 0x19b401487db112a 0x7c448884b0042)))) (q (q (q (w 0x712030c05310ee 0x1f4702888d04f2 0x1643b1875706c2 0x21dc52087e90ece) (w 0x1f6c44a888b112e 0xa4029889d1122 0x212c01086b100c2 0x1f6c265804c8043)) (q (w 0x13600888630052 0x9ac06387e51119 0x5c476b84e7022e 0x842e586b1113a) (w 0xa43ed88971116 0x218c24781e31126 0x4411b40538022 0x164c38481b680b3))) (q (q (w 0x223476a81e51266 0x225454a8bb100b2 0x1f543d3804d00a6 0x1b743f487670eae) (w 0x4d43c08a410ade 0x218c3ed81e31126 0x4443b88971116 0x1f5a026c8910052)) (q (w 0x14e52782d503fa 0x8a02cc0570569 0x15c3d182ad04b2 0x7c01081c7018e) (w 0x31c02c4021809a 0x1660698020809b 0x1e7c30c86e50b2d 0x16a41fa88110f62))))) (q (q (q (q (w 0x1ffc76a81350d52 0x21dc44588931136 0x7c34a888d0052 0xcec00f80211dca) (w 0x18601086b9112e 0x1ce01086b90675 0x2df448f827100a5 0xc8406585f914e6)) (q (w 0x2c3a029c01110c6 0x1e7c30983cd0b9a 0x225435486d10eaa 0x3b943ff83f501a6) (w 0x224c44d8ed50b52 0x7c02980291116 0x225c03080730042 0x3b9a029c0210d72))) (q (q (w 0x58a030c057018e 0x16401480610d6a 0x840398053003e 0x89a010c01f03c6) (w 0x71c58080e103fa 0x6c1d8804f1386 0x5e400888630182 0x843dc8d0d19ea)) (q (w 0x218c0bc806880a7 0x166010833b0022 0x257a030c1791619 0x14a039c2c70182) (w 0x17ea029c0590d72 0x444318061129e 0x8402c80530d72 0x14e0e3895c8043)))) (q (q (q (w 0x8202cc6b70041 0x1acc0104027804e 0x1efc0538d1a80c3 0x2261f9875880ff) (w 0x28647088a71012 0x9c008806910c5 0x176c3ff401182f2 0xa444588911032)) (q (w 0x7602c801c80d3 0x228c41a87d3115d 0x28e065881c80b3 0x45c6ce8be700d1) (w 0x28c446827f0f02 0x9c00f8117003a 0xfc0c5808080d3 0x69c1928a4f1502))) (q (q (w 0x240ba87d105aa 0x29cc2468b7d04e2 0x8406587e70642 0x1a400e8027003e) (w 0x22443e0889c807f 0x223441980819136 0x18413f8781007e 0x2ec743403f80d2)) (q (w 0xfcc03a81750de2 0x224402587ff06b6 0x1d5401f888b1136 0x9c00e801f0d52) (w 0x7c065801d8052 0xac00e403f804e 0x222c44d88911126 0x22340148a410ed2)))))) (q (q (q (q (q (w 0x7601086bb007e 0x7c00e804d004d 0x4601086b70022 0x359c44d401d85ae) (w 0x7ec6828231112e 0x442c488390bce 0x7e13f87b11126 0x8bc0d9819d1125)) (q (w 0x226c448808d1a1a 0x172c3478c83112e 0x224a010c01103f6 0x23411781b31baa) (w 0x37fc2bd88971136 0x7ec354879f0042 0x70200fc011003e 0x440fd839300b6))) (q (q (w 0x7c2c482668043 0x2e42a340278022 0x1e246868ed7111a 0x12941f880f70232) (w 0x218c44b884b1122 0x44010808d1116 0x9e013801f0d62 0x26ac351821501ad)) (q (w 0x1ac46ff85890e6e 0x440fd801f004e 0x132c0f786f0803f 0xcb411983d907c6) (w 0xa7411a85a906f2 0x22444498a9508a6 0x1ec444a889b112e 0x1aa4293879f04fe)))) (q (q (q (w 0x181c35540278786 0x14ac76589a90e66 0x4408c831113ae 0x7b400f80268053) (w 0xf2c07c850c8057 0x20cc14e8ad718a6 0x224454a84531116 0x226c43188971096)) (q (w 0x159437b827f0f02 0x204a01fc6a90f3e 0x2b4229803f06f2 0x309a025c0110d1e) (w 0x275c2958ecb174a 0x4408c83111026 0x7c015804a809b 0xa4026402b83da))) (q (q (w 0xa600f802b1a1a 0x8c40b2806d0ffd 0x8bc114804100aa 0x224444989f70366) (w 0x20cc44a88971096 0x1aa43cf8a411136 0xae2b286f71a1a 0x1434105870f03e5)) (q (w 0x16a46298b090c26 0xfc4198035046a 0x2244449888b0fb6 0x1e0444d88971096) (w 0x159437b827f0f62 0x7468686a90eaa 0x320c686802b015a 0x4400f868f0052))))) (q (q (q (q (w 0x236c2eb88e88053 0x1af2025c8e5007f 0x233c41e40298052 0x1f12026c5d7114a) (w 0x107c38d87491246 0xde427884ed01ee 0x15f427b844b06c6 0x23743f48c53006a)) (q (w 0x9fc3c08875115e 0x1aa43aa85650dee 0x134030c56f05a6 0x1a64e28010809b) (w 0x2772036c6b10051 0x217a03ac8d903ae 0x15f446e40a38bae 0x224c2eb889c8163))) (q (q (w 0x7c0368897112a 0x95c008406d83da 0x30612d80108177 0x42062c30b0021) (w 0x7ec00840c78612 0x35608c80108197 0x4206ec11b0021 0x45400840df85e2)) (q (w 0x38e17a801081c3 0x42076c2f90021 0xc4400840f985ee 0x41617d80108207) (w 0x94a083c2f30021 0x740f9410b803a 0x44612e8010821f 0x4208ac1f50021)))) (q (q (q (w 0xc3c008411785d6 0x46e18680108233 0x263a08ec2ef0021 0x17240084121803a) (w 0x4a663380108247 0x4209ac6630021 0x74386413b8ce6 0x53e64f8010828b)) (q (w 0x420a8c95b0021 0x320c00841538f36 0x56e51b801082af 0x42072c0e50021) (w 0x31b400841639b5e 0x5b600e8bfc82cf 0x420b7c7370021 0x1e2400841738e8a))) (q (q (w 0x6166f0801082ff 0x39120c5c7e30021 0x3974008418d803a 0x44e00e8112831f) (w 0x420c8c96b0021 0x390c0084197899e 0x3ee07d8010833b 0x420d0c9ab0021)) (q (w 0x323400841a59376 0x6ae6398010834f 0x420dacb2b0021 0x270400841b79072) (w 0x7164de80108373 0x420e7c21f0021 0x275c00841d18c42 0x776351801083ab))))))) (q (q (q (q (q (q (w 0x420b0c1610021 0xa8400841ef92aa 0x7d66ff801083e7 0x420fdc4130021) (w 0x1844008415f82be 0x7fe4f6801083fb 0x42104c3d50021 0x98c008420b925e)) (q (w 0x84663f8010841b 0x42109cb410021 0x574008421b84c2 0x876341801082bb) (w 0x4210fc2210021 0x125400841898312 0x8ce13380108443 0x420fcc1f90021))) (q (q (w 0xc4c00840d781ae 0x91622a8010846f 0x42125c7010021 0x7404a424d894a) (w 0x3a60748010812b 0x42129c5570021 0x7410342578c6a 0x464c98010803b)) (q (w 0x314c1bc84f701f5 0x1842f483710baa 0x149c13f8781009a 0x1f6c30b404d8d52) (w 0x9fc3d885ed0402 0x24c5a6863280c3 0x512048c0b30122 0x24e017806180c2)))) (q (q (q (w 0x54e10881530e95 0x1cfc61280f70082 0x223412cc863040f 0x1b42b286f70066) (w 0xde40e0425b8052 0x96e12d884a84bb 0x238c41f88cf114d 0x984049804c84c3)) (q (w 0x354358866d1122 0x2442b286f702ca 0xb4c03480f70e36 0x17dc429404d8ade) (w 0x1a406a8897009a 0xa403686b104b6 0x15f4106404d803e 0x3434449889d01aa))) (q (q (w 0x1ac40268897112a 0x1aa43ef85270052 0x1aaa014c01f04fe 0x26a47658cfb0b3e) (w 0x35408181d50a56 0x1a6c3508944809b 0x2e40a3889a80db 0x1a3c036888d03e2)) (q (w 0x223439f81f080db 0x1b407b80df0c86 0x159437b868f0b0e 0xa44258891112e) (w 0x1f04417406d803e 0x1af2049c87310ea 0x36143b3406d80da 0xd0400b8eb9007a))))) (q (q (q (q (w 0x7c61b2838d0656 0x29c3e5867f01e5 0x35438d84030346 0x17520d1c0f701be) (w 0x7c41bc88cd0ad2 0x7c6354852706ca 0x68c429893d1059 0xb240f681f101aa)) (q (w 0x78411e81df0d62 0x16c0198a05037a 0x161c036813b0362 0x68e08a8029003e) (w 0x7c632180df1131 0x2e444881470c11 0x223426888631096 0x96e11e8d52828f))) (q (q (w 0x98e46b826b114d 0x17542c883cb1149 0x25413185e9041a 0x107c55284a71b26) (w 0x30941af80f7143e 0x1e0426880b90e7e 0x159437b827f0fbe 0x212c35485270eaa)) (q (w 0x22340f6889110c6 0x1b42c386b103e2 0x1b6014801f0346 0x68e31b825f0d25) (w 0x212c44882070351 0x1ac42b286f71136 0x161c34781a3111a 0x68e0368029003e)))) (q (q (q (w 0x3540d4c05b02a5 0x81c42542638126 0x81c429426384c6 0x83c446826310d6) (w 0x9fc2b287810dee 0x1b4014801f0b0e 0x8ac4f942078346 0x217c02d815b1726)) (q (w 0x15943d886f704b2 0x4ec019888d04fe 0xa400f8587040e 0x2242019c1a300da) (w 0x1f644b888b00fa 0xa403e86b1028d 0x10471c407d8066 0x1663f48058828f))) (q (q (w 0x1a6c107867f0d25 0x1f4014801f0b0e 0x30940a3829a8347 0x51e39086f70172) (w 0x225444b87871115 0x4861188cb90242 0x484425814710c5 0x48607681050492)) (q (w 0x354431873f0bed 0x1bdc446812101ee 0x2fc45141218aca 0x48443588531196) (w 0x1f40d1888d09a2 0xa400f806d0066 0x49c02681568067 0x7c01980290d7a)))))) (q (q (q (q (q (w 0x287c05c8aaa809b 0x222c06a884b066a 0xc9c01481271126 0x134019801f10c6) (w 0x17140de81ea809b 0x149c2ea83791846 0x8f401285e90d52 0x33d444b80d501b6)) (q (w 0x1ac444e81270f72 0x22540f681150362 0x35640d840258276 0x33d406a80ed0236) (w 0x13409d8025024e 0x7c2c380290066 0x67778000804b 0xb0c2be88fb0881))) (q (q (w 0xaac12481630c66 0x287c6bb80cd083e 0xb4c0e381151362 0x1c6c42540298ade) (w 0x3dc06f82ad014e 0x71c34780ad0052 0x2b466e88e08067 0x287c0148d77083e)) (q (w 0xa62b782d31362 0x98421e8eb5007d 0x3546bb883300b2 0x1f7c019802901be) (w 0xa60f6889704fe 0xfc43da88bb0de1 0x74408881f10067 0xa644b85870052)))) (q (q (q (w 0x35dc12480df0631 0x7b43dd8b1f1166 0x1aa43cf88cd1196 0x22cc0c98820807f) (w 0x48c0f887b5083e 0x29043b4803f0222 0xa442988d31146 0x225c00f85870002)) (q (w 0x20043784029804a 0x35dc3058d591176 0x13608c8256807f 0x38c17e803f04e6) (w 0x107c54a8632807f 0x1662b782d3143e 0x1bdc02081651095 0x3dc036c22f0aca))) (q (q (w 0x71c01f824900b2 0xcc44b403f9122 0x2b7c3da88288067 0x1da401988cb1166) (w 0x48c321841f1482 0x401f81d10222 0x7c01285870052 0xb140dd81608053)) (q (w 0xfe08a80d68067 0x1fda02cc0250052 0x1ed402684571002 0xcc06b81c71aee) (w 0xd9c01981b501c6 0x136012802900b2 0x9241b380e901a1 0x1b203ec03302c6))))) (q (q (q (q (w 0x7c03e80f7038e 0x94014804d00b2 0x1f60e38456809b 0x3dc2a9880501ae) (w 0x83446a40bf820a 0x1f440240d181d2 0x58c06880f70aa6 0x1aa43ef8527017e)) (q (w 0x228c46687bb04fe 0x7c44b804d10a6 0xa402c83670066 0x7bc113404d804a) (w 0x243418a8215038e 0x6d4026813502de 0x161c014803300b2 0x1af2014c025003e))) (q (q (w 0x19a019cd0d03aa 0x226c0198111163e 0x1aa43cf8895112e 0x940148893064e) (w 0xa43dc8073003e 0xf8c024401f804a 0xd2c21983df09de 0xa611f8a04804b)) (q (w 0xce13f87810101 0x6c40638833111a 0xcac35980250052 0x16c2038365071a) (w 0x9607c801f02ba 0x217446d8a1b1159 0x223447889c70932 0x362c54a8c808093)))) (q (q (q (w 0x226c487848f0de2 0x6c411f825b1bf6 0x15bc169841f018e 0x3e435980cb143e) (w 0x904096404d82ba 0x227476b877280b3 0x21d46d8862c80cf 0x19c44d4073969a)) (q (w 0x124359804d05fa 0x287c20f8a410ed2 0x7c07c8891004a 0x265438d40258196) (w 0xf8c378882d091e 0xd2c19583df0866 0x212a026c05b132e 0x223404980678e7e))) (q (q (w 0x15943c086f7009a 0x7c02d840704fe 0x7c3598891009b 0x206359801e80fb) (w 0xd8c0b283c70ecd 0x2254425888b1dae 0x2042b286f7152a 0x3dc06a807d03da)) (q (w 0x9601288910196 0x10042038ae50655 0x2464024407d80b6 0x107c21b889100fa) (w 0x94321801f1a8e 0x17a012c0cb0b0e 0x32c03ec6b30492 0x236a049c01f004a))))))))) (q (q (q (q (q (q (q (q (w 0x377446e40bd817a 0x201205fc0bd0c92 0x214c46588a30c9a 0x223448c804910d6) (w 0xa450f81f1083e 0x45c049819704b6 0x32c2c3802501be 0x1644484025803e)) (q (w 0x6dc30e8d048053 0x126012801f0b12 0x19e37b806710c5 0x19c3c685431121) (w 0x8fc0c7817f111a 0x3dc06a81dd0482 0x8a2049c0e3020a 0x3046b081b1037a))) (q (q (w 0x57401080490126 0x132024c025003e 0x35407b8d61018a 0x7c01280691a0a) (w 0x3140d8404d9122 0x574448804d00b2 0x1a4682823f01aa 0x38a026c01f004a)) (q (w 0x9400f804d00fa 0x19c2b2404d8092 0x190c07b8059911a 0x3412033c587020a) (w 0x13403380c11ac2 0x9600f80250092 0x12667a804f1915 0x2aaa026c01f0196)))) (q (q (q (w 0x10144458a1f066a 0x224c06a884b0172 0x218c0268d0d19ea 0x9600f8025064e) (w 0x9601286b7003d 0x39410581c70549 0x58c071818f062a 0x380c0da8d050476)) (q (w 0x4012404d8196 0x4440c5866a80cf 0x1d9203ec6b70d66 0x1acc20f889d0c92) (w 0x2254449857d143e 0x1adc033807d1136 0x9400f804d0b0e 0x37c0e38dbe809b))) (q (q (w 0x19e012804d1a0a 0x343403380810051 0x7c026800101aa 0x1a9c0db401f804a) (w 0x3922012c589034e 0x94014c05b16b2 0x7b4013404d803e 0x86a03ec02500cf)) (q (w 0x5e46868103170a 0x1341118ad500fa 0xaa026c01f004a 0x9402680ed0206) (w 0x542ba8c4e804b 0x1364b1822d0057 0x1f634782ed0159 0x7b4040c2ed1129))))) (q (q (q (q (w 0x53c049c6a90a4e 0x1a400f8589004a 0x175c43a40258d7a 0x149c03140c590da) (w 0xbf407640d18d52 0xc40598d6281af 0xed43b083bd0e36 0x212c7438833008a)) (q (w 0x159437b8863111e 0x29043bb827f0f02 0x13aa059c68f0206 0xd2c44684990f16) (w 0x16c04d884b065a 0x226c06588970d1e 0x40c12d819681cb 0x2242074cd0d19ea))) (q (q (w 0x94074801f01ca 0x4640de81b081cb 0x39410880ed1b7a 0x2cc7438c5281cb) (w 0x2ce13f87810206 0x113c0458b130299 0x222c447884b1126 0x1e042b286f710c6)) (q (w 0x8d4520875704fe 0x7c074c8970d1e 0x1c6a012c0e5004a 0xd40458c530cc2) (w 0x21cc41888ad118e 0x1d5c01288e510ba 0x290405686f70f02 0x1a3c00f856504fe)))) (q (q (q (w 0x225a012c0cb01ca 0x222c449888f0ae2 0x7c0128327112a 0x9644880cb01ca) (w 0x40c68680b3112d 0x224401280ed003e 0x139c43a40258d7a 0x9d2045caeb10d2)) (q (w 0x19a059c1ed0196 0x2e427540678196 0x29c776888d0932 0x2cdc44640e58e36) (w 0x29c44b8eed01ca 0x3dc347884b0e36 0x19e35e8067004a 0x2e43c580f502d1))) (q (q (w 0x226c42584990196 0x1bdc033832710c6 0x9407b801f0aca 0x36f41128b5880cf) (w 0xf8c58440e59a0a 0x36f402d801507be 0x9fc3d881b90462 0x19c00f80e500ce)) (q (w 0x231476d88a8802b 0x1f4068406791b2 0x1aa429381ed0196 0x8ba03ec015003e) (w 0x59444680410056 0x1ddc2b286f70846 0x3dc425802b9482 0x542c4814f00fa)))))) (q (q (q (q (q (w 0x1af2012c01f004a 0x5400f889b01d2 0x1e2c4254025804a 0x224c4458499066a) (w 0x9443183271136 0x123c13d4015802a 0x5600a8890804b 0x399203ec3b30a61)) (q (w 0x290438d87770156 0x110c46240ab911a 0xcb41188aa5084e 0xb424b809b0052) (w 0x2e461281830082 0x3a62b286f704fe 0x1b2c3d581e51539 0x399405a88711ac6))) (q (q (w 0x273c39f81650062 0x159437b888d0156 0x1fa2018c27f0f02 0x159437b83f100e2) (w 0x29043ab827f0f02 0x2ae358801480e3 0x23c1fd85b90319 0x1540b285311006)) (q (w 0xdc1bc81c10082 0x15f42eb8aaf03da 0x231446088c31192 0x1aa429385650dee) (w 0x14c201bc58903ea 0xd2c04d408f81de 0x7d40478041016b 0x1c544e8408f8b12)))) (q (q (q (w 0x1244134810b06fe 0x3b44557862d092e 0x21bc5a688750a46 0x109c074810910e2) (w 0x23c44680310876 0x1aa429383c3006e 0x16240fa856f05a6 0xf8c61985d08063)) (q (w 0x215c5c982551406 0x1e0442a885f0f66 0x7d4354852704fe 0x2ac00f80310b12) (w 0xde456084748063 0x31e40e0888d1cca 0x1bdc05381650082 0x1b742b2871b13d6))) (q (q (w 0xacc07340378196 0x1540f988f4811f 0x1f0c3d9855b07c6 0x32c0d480f7006e) (w 0x2bd201bc0ab003e 0x18ec776803d04be 0x2a941ce875a81cf 0x26c1ee832d0732)) (q (w 0x1bdc05c8c250082 0x17a461c40e98aca 0x3d6438886f07ee 0x3d439f810d01d1) (w 0x186c27e83e3092e 0x1bdc447889d09ce 0x223436e85651396 0x39e2c3866d01ce))))) (q (q (q (q (w 0xfdc1fc89cb1871 0x1ecc5c986dd0a6a 0x39c42c87c310be 0x19b400f8031006e) (w 0x72018c0ab002a 0x39e01a8037916a 0x8044e8870b021d 0x17a43c3850b0b56)) (q (w 0xe462980350bae 0x228446288c11186 0x1ec43c085650dee 0xe6520875704fe) (w 0xcda074c82306e1 0x9bc327816d0b5a 0x3a643b8857d0406 0xfdc4528823114e))) (q (q (w 0x1f7c2c481f500e2 0x139c354879f04fe 0x122a07ac10d09fa 0x5c2081c90f03e6) (w 0xc600f80ab0062 0x4fc07b80410499 0x1afc17440ab939e 0x4261838c53116a)) (q (w 0x15448080c90e95 0x222a064c2390196 0x343467a80c90132 0x7c449888f0f72) (w 0xc44318179002a 0x270c012878a802b 0xa400d832d0026 0x26444580550136)))) (q (q (q (w 0x224c44787b919ea 0xc9c431884b002a 0x224400f803102f2 0x960658068802b) (w 0x2274018c20b011d 0x15606581a901ee 0x1bb43c082df1139 0x154446849904a6)) (q (w 0x5444d888f0d66 0x3dc0184055803e 0x972018c0cb0352 0x1dbc0b28ac10082) (w 0x26bc3c687810dee 0x21d427e8031111a 0x6a407b888f00aa 0x226c00f80150d66))) (q (q (w 0x5435b884b0196 0x32c00a80511122 0x1462c4814e8063 0x1bdc1f28a1d0155) (w 0x222c2b284e70952 0x223c44d86b30fda 0x212c43186b3113a 0x224400f80150062)) (q (w 0x32c02480150d6e 0x1acc00a4031802a 0x223403788188093 0x226c3f68499095a) (w 0x5435b801f0092 0x542028cf51122 0x222c128889280ab 0x1b2a037c89b10c6))))))) (q (q (q (q (q (q (w 0x17c09c8307049e 0x226c431888b111e 0x1e042b286f7113a 0x7c024884b04fe) (w 0x275202fc03100aa 0x1bc09c81c3060e 0x226c445888f112a 0x1e042b286f7113a)) (q (w 0x212c520876904fe 0x15400f804900be 0xda024c8910062 0x237447189430afa) (w 0x1bdc18386a90a4e 0x1adc02440378aca 0x3f44694049802a 0x1ddc2ae81550d6e))) (q (q (w 0x29043c583bb0eae 0x15b442583350702 0x2254449888f1116 0x154024832710c6) (w 0x5600f80150062 0x16240a780318002 0x91408f4049803e 0x7c06580490342)) (q (w 0x92423e4049802a 0x16a40668d77091e 0x230459f87e90afa 0x1aa43cf88a1118e) (w 0x15644b856f05a6 0x3b6c01a88b500c1 0x159437b888b0702 0x1aa42938a410eae)))) (q (q (q (w 0x12640674035912e 0x11041c08c5307e2 0x1e0411a8035114a 0x9fc44b8a410eae) (w 0x2f41c080e6806b 0x159437b8035115a 0x1aa42938a410eae 0x212c01ac055112e)) (q (w 0x314a02ac68f015a 0xd402fc8a71cfe 0x9fc3c08055054e 0x2c7c44d4035912e) (w 0xc9c44a88931116 0x1aa43cf8897006a 0x15605088b6806b 0x228440180891161))) (q (q (w 0x12ac212871680c3 0x22d436586bf0e82 0xe04589830715ae 0x1bdc02a80611116) (w 0x15613f87810aca 0x35dc026823f02c5 0xc5c1aa404d8412 0x33d4029804d00aa)) (q (w 0x7c01a889b00a6 0xd60188049002a 0xc9c45a83070039 0x1eec6f588a30076) (w 0x232c45f88cd11a6 0x1bdc293803510a6 0x12401885650d52 0x35dc0ff4035803e))))) (q (q (q (q (w 0x1242c380350222 0x41a01ac015003e 0xee0f682fd01ee 0xcd404382170d81) (w 0x229c45b83f11626 0x159437b88d71186 0x1ddc3b487570f02 0x2322024c27f1482)) (q (w 0x16ac07a40398072 0x22bc41180e90512 0x13613f87b108d2 0x15f40268827006d) (w 0x17c01c86a90a4e 0x76201bc27f0f02 0xe401b88a500e2 0xec0954037854e))) (q (q (w 0x2b1407482491d32 0x42201dc89f0f52 0xb4c01d87e90702 0x1bdc3c087df0eee) (w 0x15bc01b80490072 0xa9c2b2827f1482 0xc400f88970d62 0xde01a85890466)) (q (w 0xda00ec57d0039 0x1a7a01bc0350d6e 0x212c19a84270702 0x2254449888f1116) (w 0xc1c00e4039864e 0x22d435486d30a4e 0x23346f588a31482 0xdc42988cb117e)))) (q (q (q (w 0x162411980310072 0x223a00ec035003e 0x2834629878303b6 0x227441980f705fa) (w 0x1ac40d5816f048a 0x225c08881d10196 0x3adc5c340318d6e 0x91407b82fd141a)) (q (w 0x107c01f81a102de 0xc42c386750246 0x7441e18111003e 0xd400e86b7112e) (w 0x1ee200fc891002a 0x74088801f0f6a 0x3740124015802a 0x7e0528014803b))) (q (q (w 0x87c00e80dd1362 0x1ec0ba401d802a 0x73c4e9820b048e 0x17410c861d03e6) (w 0x32c0db8051139a 0x10c44740258b12 0x223401386b3141a 0x38407b8b7703da)) (q (w 0x9465e801313b6 0x9e00a821f003a 0x87c44686b304d9 0x23840f388e28063) (w 0x283405b8302806b 0xd41c087170c96 0x183c447842700e6 0x223401882b900ca)))))) (q (q (q (q (q (w 0xb4c13f8781136e 0xc610f80250ade 0xcd47688427051d 0x22fc46680359146) (w 0xb4c018886b1196 0x2234013856f136e 0x5410f801d004a 0x1744ac8cbc804f)) (q (w 0x223c24c87468063 0x1acc2e188931116 0x218c0978d3c806f 0xdc10f8179111a) (w 0x9c0bc8031111a 0x5400e821f004a 0x232c01a88be806f 0x15bc4db82d3006e))) (q (q (w 0x22540bc88630062 0x223400e8025004e 0x93200ec015043e 0x281c45d402780ae) (w 0x92a01ac0dd043e 0x1fa01bc0a700ae 0x37410f888d006a 0x281c4104035802a)) (q (w 0x22342b789b7117a 0x234c4358015043e 0xd446588a3066a 0x37410f888d003e) (w 0x5406e8f0f002a 0x87c1b68912806b 0x82c397889b006a 0x1740f989d307c6)))) (q (q (q (w 0x1aaa01cc891002a 0x6c430286fd01b2 0x63c07180c109aa 0x1e7c2cc88da8077) (w 0x504354849908d6 0x2244447889d0c36 0x73c0d9803b141a 0x53c2bd805702a2)) (q (w 0x3dc0708d050072 0x87c44680cb004e 0xe601a801d002a 0x276c2c380df1229) (w 0x2ddc65e821f0026 0x5400e80350072 0x29c76a8476803b 0x15c50381771176))) (q (q (w 0x87c5208769111a 0x26ba01dc015003a 0xfe13f87811d0e 0x22b442184ff0a95) (w 0x38401f88c711c2 0x29043bb803b01ee 0x7401a821f111a 0x7644880150072)) (q (w 0x5e41098cff030d 0xc61058030806b 0x7600a80350039 0xc602e803102e9) (w 0x7600e81fd0029 0x13bc27b892d0f49 0x5406e89db007a 0x5406e80268073))))) (q (q (q (q (w 0xee358801c804f 0x2a943df827d12cd 0x92c20f80a7111a 0x9c02b8a07143e) (w 0x5406e821f0072 0x107c0538aa48073 0xcd402b8a1f0496 0x232c00f80271146)) (q (w 0x87c44680dd0072 0x4c65e401f802a 0x9e02e89db049a 0x113429a8be71089) (w 0x1ac452c831d1002 0x9fc3c08a070d6e 0x87c446801d004e 0x1d9a013c01f002a))) (q (q (w 0x274c1f186b1141a 0x29f201cc05d03e6 0xf8c46088c303ae 0x87c44687670086) (w 0x283448a8b7703da 0x161c5bb80df0076 0x7c00e821f0072 0x5401380e101ee)) (q (w 0x20046ae831c8073 0x1ac450687670a6a 0x7c10f801d0d6e 0xe400a802701c2) (w 0x5600a80351122 0xf7c09989a509dd 0x1dc03a401d8696 0x7444a85d50f1e)))) (q (q (q (w 0x1ad435d86a90a4e 0x1a41b281ed06f2 0x7600a802100b6 0x92418c8a330161) (w 0x12c13982fd01f2 0x1aec2b782d3112a 0x287c20f86b5003f 0x7403481ed0196)) (q (w 0x1ad4107401d802a 0xdcc61a832a8043 0x146c21b84ee804f 0x38dc02d80268073) (w 0x16d2013c0150072 0x87201dc0150642 0x8540fd81f50a2a 0x69c35a800d0452))) (q (q (w 0x54065824d0356 0xfe3aa86ac801b 0x3e4021cbbf0805 0x3435a85870072) (w 0x21d2024c01d002a 0x13641185e90286 0x13dc61c866f1715 0xe7c1ae86f909e2)) (q (w 0x175430b861506f2 0x225c44a88f1009a 0x1ec43ef87690a4e 0x134413f8a410d52) (w 0x6c46fd86bb0462 0x287c20f80490182 0x3435a811503da 0x74013803b111a)))))))) (q (q (q (q (q (w 0x30944314049802a 0x10452086d31096 0xec4468049009b 0x1340a94049803a) (w 0x7401d888d0092 0x162435a81f4803b 0x13635a80148093 0x14e42a80a310ad)) (q (w 0x230446485d71185 0x2254054804a80ab 0x1e7c02d809b065a 0x5400e80490d52) (w 0x5435d804d03da 0x17e76d80768097 0x19a02ac0551189 0x15444a806b00be))) (q (q (w 0x1aa429381ed01d2 0x13402586bb0092 0x9ca025c015003a 0x12402586b501ae) (w 0x12e00a86bb002a 0x61202fc1671049 0x1f444640618182 0x17542f4889c80cb)) (q (w 0x1b2c3af875109b2 0x3094552802d012e 0x1da436980b90e7e 0x225c35485271482) (w 0x218c4258067912a 0x26c196834b111a 0x1340f6804b00b6 0x252035c0cb003a)))) (q (q (q (w 0x1be6128d8d0172 0x17e434805f10e9 0x1ef2038c1170085 0x31d46fd8243001e) (w 0x3e4124805f002a 0x133421a8071032e 0x1ac1cd81ed112e 0x12c0658587009a)) (q (w 0x1b4c0374073803a 0x17c44685651482 0x7b40258073112e 0x74035839b009a) (w 0x2e4c165405f8196 0x215c42f884d10a2 0x3c40cd8a0880df 0x66425e80c31336))) (q (q (w 0x3e40f081df0492 0x133421a8071032e 0x223476a806680e7 0x1bc02f886300e6) (w 0x7400a804d00d6 0x32c2c381ed0096 0x93202fc0150d76 0x222a033c05f1a06)) (q (w 0x212c12986f3007e 0x218c11e8d7d111a 0x85411281b11b7a 0x1ad40fa851500ce) (w 0x4141088015049a 0xfe025805f01da 0x359c45a82010289 0xc1c2f483810596))))) (q (q (q (w 0x224c44e88951116 0x1b4c13f87b1111e 0x212c0d488971482 0x7400a803f0d6a) (w 0x5435d805f1136 0x21bc0628870803b 0xd2c0998488807f 0x1cfc345888d097a)) (q (w 0x2904369871b014e 0x14e02988588097 0x16c35a803f0096 0x7b400e80f7002a) (w 0x2d4446405f8196 0x3dc0b2873f0082 0x32c01f8a410da6 0x17c026805303da))) (w 0x1aec06581ed003a 0x5f802a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1695927),(2,1761313),(6,1058472370967363698),(8,139100167577754),(10,1884384),(12,15571149007),(14,9150620988540395405344),(15,41875712484232015532942077305291423786),(16,9150602997785480061042),(17,101716906524814),(18,1058472370900295795),(19,1035948324711252082),(20,128657491878064),(21,4746623651378014395674906312564762),(24,119860660273311),(25,9298276029008342941725),(26,15033688097),(27,14698143767),(28,1013430326977052786),(29,1035948325248122994),(30,14161666199),(31,623994323983120690773282439210),(33,76171477238712274647400562),(34,851248505401106459),(35,70730425570698803507068954),(36,129208053145715),(37,557139214004636612553479544858),(38,2072806),(40,1058472370900680819),(41,623994323983120677579142807582),(42,623994323983120710564492034090),(44,963870386418876442),(47,614087780357948253194295336992),(48,139100368879730),(49,896344759624742164816830513267),(50,963870377963151374),(52,100066967896179),(54,765703206721552410),(55,623994323983066660774779109406),(56,76171477238712274647343218),(58,4868347823491056700655860959764522),(62,819702963084976142),(64,109416420787298211269074986),(65,136355214319730),(66,8043730759781446647841),(69,623994323392716794022311936032),(70,15771754610),(72,916146359717950851494646571027),(73,8634112174270958624883),(77,1053962173465280654),(78,10183021592041931055122),(84,108207716346633456483983430),(87,981902378457251939),(89,76171182081803195715510368),(93,12282405043),(95,76171477274750962438660195),(96,12148170866),(99,12685058205),(101,1925291),(104,76171182126845789864575091),(105,15772426423),(106,14698127515),(109,136901614207129),(110,14698143899),(111,12013887643),(112,10671595675),(113,12617924778),(114,128657491878058),(116,623994323983120703967422169130),(118,12617859226),(119,14430101527),(124,12617924762),(125,120960977551517),(128,100065759387671),(129,129207113539734),(130,11946770586),(136,12282388594),(137,34457706651298199509360650),(138,1417387),(139,12685041835),(142,12684976283),(147,86871888511009),(148,124806382313614),(157,136904365744242),(158,467996951341241270804879163528),(160,50583642456090),(162,24192141639690),(164,1017933376915390515),(167,129207784653006),(168,15771943054),(169,11409768590),(173,1474705),(175,136904835522726),(176,136901547188390),(178,1288047087694594062),(181,11437747015705591955478),(184,9298240000220116664352),(185,136903292002418),(189,86871888822305),(190,86871888756769),(192,86871620321313),(194,139100369076378),(195,123155772538913),(196,9150625492140962340979),(200,1135043460707311730),(203,103365368561778),(206,1135006074090520730),(208,100616723710066),(210,846776797584769139),(212,13892927642),(213,15772041370),(226,103366375194738),(230,4612231017210795745367),(231,15771967630),(233,563013732679770189),(241,1892535),(244,136355549880457),(251,16175128783),(252,15772475506),(254,1499295),(255,1017933376915955826),(261,1925271),(262,940943845723931660218104897634),(264,12148097178),(270,123709756686493),(271,1761439),(272,1040449173210783859),(283,92369514086514),(301,1384593),(310,9150666047629633970208),(313,9298276037814301646908),(314,623994323983093688972834766890),(317,7969808679346279465096),(319,413),(326,63779392602162),(328,4746623644122356301449358861582367),(329,1396146674501828646),(330,1396146674501828630),(333,1396146124410372118),(334,13208949747138566045766),(335,911200040096166688525549699102),(349,9150666047630171815968),(361,3449203),(369,4612231017211802509372),(386,132506654679182),(400,120410953375858),(403,704545),(411,7261360160768925175141195976376392),(429,100953571061030451168559183),(453,8634112174271494742030),(473,100061396852759),(487,136905640812658),(491,8634058098081557733406),(513,134155586650226),(523,131953543487632),(534,134155586912370),(539,120410819158130),(550,8855419053355559501905),(556,124259109585010),(572,1540278906820018198),(610,15705333875),(612,16175128802),(625,1558295504352788506),(650,124808731189362),(659,3481963),(664,17594266599438),(665,16926990787607296603275286),(667,15503999127),(676,7626800098753644282063944331755574),(679,134705409843314),(690,432),(695,420),(697,123155772473377),(708,15436898419),(709,8855477605104021061746),(718,15503999191),(727,113652235457531251960594505),(732,563003285104230429),(739,136355549864162),(747,4612203994514123972650),(753,9298276030116244635762),(769,123708951314577),(813,4612167953620597448730),(819,846825948315481241548315213846),(821,9298276030114096889970),(832,66527433523256),(834,131957033476273),(836,103915929870504),(837,83566574952471),(852,424),(854,100954161410891702050938959),(863,26105495562),(873,3514655),(886,3383583),(909,17594266632214),(911,15571149015),(912,3547447),(918,13577366650333239771184),(924,10551893412126692425745),(927,10551929453568162258970),(939,3514703),(947,53332488618016),(948,3514711),(955,3514715),(965,396364600662482975),(972,247715023680618510),(975,3481959),(983,355801964828868625),(988,123155906756641),(992,106390084357094681826557981),(1001,563003285641101341),(1016,10551893412126692392977),(1019,76170222544830296958304288),(1020,11437373169657520111647),(1024,1080987069696835665),(1030,136904701427881),(1031,9297870661063897899023),(1034,70730646661362233630933022),(1051,65289927079803383096459400),(1056,127008090284208),(1100,8634062633025789968498),(1144,846820507706706249576388157522),(1155,13355924648408021327914),(1162,1017933376915914866),(1164,343),(1168,10551785325185745502233),(1198,16174596241),(1199,12349530262),(1201,119861197004915),(1210,15571148998),(1212,75264635128894884081279129),(1214,896344759624742151614636867626),(1221,123709622419609),(1224,8701777716707368020838010344628256),(1230,127006882013353),(1233,4612194984015260409898),(1240,8634062632476034154611),(1244,311),(1251,9150593984536427307062),(1261,113810125045910),(1267,12684992682),(1271,120410952818802),(1274,132506654916777),(1275,108203325485551235583762470),(1276,127558852591799),(1281,8633787858466026315806),(1286,1135030266030686301),(1291,127007553347726),(1292,136355549864143),(1295,1053962723422486682),(1304,9298275992726473170974),(1312,428),(1313,12684992654),(1329,15637749902),(1330,15503540383),(1335,128105185640590),(1352,8302025743848468324497),(1354,128658296430691),(1355,1013431422864801934),(1362,47834259308566),(1364,132506654711967),(1378,9298140911124588765262),(1386,1053962173465305230),(1405,109412078534798),(1411,136904701657257),(1420,15503999183),(1453,1053962173465051278),(1491,87971601793169),(1499,114852565094406983399596124),(1541,74961665934843113161072789),(1554,10551929453568162258958),(1591,1013428126947156118),(1594,1441943),(1598,123709890822301),(1609,13356056718),(1620,127005405561001),(1630,1053962173465280671),(1658,123155906691105),(1666,1441962),(1670,123155906789409),(1672,11409866911),(1673,1013397337601654926),(1699,124258908258418),(1704,15503999152),(1710,10671562897),(1712,16174710961),(1723,14429905074),(1726,14430126223),(1739,13356577678601401155626),(1747,123705729663121),(1748,1135036313881682090),(1795,100617260679327),(1802,100617260679191),(1819,123709756661965),(1828,13892976806),(1830,14020088509750865256508),(1840,9298140877039728304144),(1898,126458200178759),(1921,15100797081),(1923,136351656902713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457767 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x202c40485d7100d 0x67c41b4067901e 0x1a2c25e80670036 0x59438d8739014e) (w 0x1cfc4468a410da6 0x1ad401f80e900a6 0x1aec01fca410da6 0x7b407b801501aa)) (q (w 0x19e065805f003a 0x19c35485270101 0x17e0f680cb00be 0x1624682804d1b51) (w 0x21bc4fb887080cf 0x8bc02581b310da 0x290436981650082 0xa7a025c6a90f3e))) (q (q (w 0x12c42a88590b52 0x8c435d827f0f62 0x3dc00a889b1a0a 0x13400e805f00ce) (w 0x1ae17e82728097 0x21bc43a82e310e1 0x248404e407390e6 0x81403981370262)) (q (w 0x1afc0a286df0406 0x694132803f005e 0x59438d809100d6 0x9fc37380f7002a) (w 0x15bc1698a410da6 0x20cc02f80670096 0x212c00e80d5009a 0x52017c0150d76)))) (q (q (q (w 0x140419b403f8092 0x2edc0e985af039a 0x21644288a030b52 0x215442b885f1462) (w 0x1b4c3cf86b502ca 0x290435487cf0fbe 0x10444d83c304fe 0x5401f86bb16b6)) (q (w 0xbc02f801d01ee 0x3dc028802a8093 0xbc024805f003a 0x1cfc431402b9096) (w 0x1c6c077888d01ee 0x212c52086d301ee 0x3b5414e402f803a 0x6cc04681508093))) (q (q (w 0x212c783868b0a66 0x82c0818863097a 0xac00e80f7002a 0x12e00e80f700b2) (w 0x1e001800702a1 0x3dc028c3b30e35 0x12c2c38021111a 0x212c00a801d0056)) (q (w 0x1ad413d866a8043 0x12f4637819b0012 0x2638d80a70d16 0x213442883d709c5) (w 0x47c20f88630012 0x3dc52087771a8e 0x144446400981be 0x7b435a806e80a3))))) (q (q (q (q (w 0xac2c3800900a2 0x3dc017804b0042 0x5435d8015003a 0x8602180e28013) (w 0x218c3458c9318dd 0x1c6c0b280a70082 0x3dc52086d3002a 0x1644258009003a)) (q (w 0x49a004c01d01ee 0xfc006801d81aa 0x1e7c024402b8012 0x15ec35d80050d52) (w 0x5444d81a9029e 0xae01580cb0012 0xabc783813d01c5 0x6cc14d87f90492))) (q (q (w 0x1e64390804102a2 0x2e407b80cb0aca 0x212c431832702f2 0xac09380070416) (w 0x832003c009007e 0xae0028075152a 0x227401581ed00d1 0x9fc35487df0a4e)) (q (w 0x26a015c6bb112a 0x1da423c832d00b6 0x15452080b9084e 0x7b4431832700a6) (w 0x1ad4015802f8d76 0x39400a8009000e 0x5400486b50056 0x13a4548402b800e)))) (q (q (q (w 0x5ec0be898b0c06 0x10e00a8e3701aa 0xac021802f01c9 0x5400486b5000e) (w 0x10b423285e28057 0x31f40c080850296 0x2b540f0823d0026 0x16c01481b10136)) (q (w 0x49c48a80c1022e 0x5e40d48027022a 0x1ad40038587000a 0xa601580150012) (w 0x35448a80df01c9 0x140158029024e 0xa600385870012 0xae44d8ed50151))) (q (q (w 0x1e7c35d802f800a 0xa400480150d52 0x24644784043800e 0xe5c1d68579091e) (w 0x148410e80fb083e 0x49c1938179002a 0x2402180070052 0x12e35683268093)) (q (w 0x15608a825b0361 0x1540a980410715 0x2454060888b0096 0x1aec0248a410eae) (w 0x161c0048005002a 0xa602180070052 0x245412480df02d5 0x212c05c87990082)))))) (q (q (q (q (q (w 0x49c06a85650e42 0x161c021802901ee 0x141938863000e 0x1e00a86b90012) (w 0x276c54b803d09dd 0x7a004c0dd00ba 0x1a450f81ed083e 0x37401f86b50012)) (q (w 0x199a004c007002a 0x32f40ca832d0202 0x1da4012888d0062 0x149c031821f1482) (w 0x9435d86b50d52 0x2600380150012 0x107c01b8ed51549 0xe42c386b50bc6))) (q (q (w 0x5406e8027001a 0x24003821f111a 0x9244dc8292801b 0x32c1238a4301c6) (w 0x1aec0a881b3039e 0x82c6d38d131e0e 0x32c4318d0500ae 0x21c200fc007002a)) (q (w 0x3c0c00a40258a92 0x52414a4027800e 0x1594390888d0202 0x9fc3e78f07004a) (w 0x34004821f004e 0x1aec003801f0b0e 0x1e00a86b9002a 0x223c419865b1139)))) (q (q (q (w 0x52004c8951116 0x1a006c00701a6 0x2fc146401f8002 0x35dc20f82490c66) (w 0xb4c00a86b5143e 0x96003803b0ade 0x1c02689b10321 0x3400f80250b0e)) (q (w 0x2ec011895e804b 0x71c4b18d77019a 0x1c2013c025000e 0x9c08881c508b2) (w 0x1340068587000e 0x1c04981fe804f 0x7c01280270b0e 0x3440d04027801a))) (q (q (w 0x7c0128027009a 0x5435c8007001a 0x1c6a012c0150d76 0x71c000802f1c2a) (w 0x14c01280df01ee 0x1aa43cf81ed009a 0x1340c8800d000e 0x1aec0068587000e)) (q (w 0x35dc0154027802a 0x3400386a90f3e 0x8ba000c0070002 0x290436981650082) (w 0xae51888148053 0x9c07b81c70051 0x4124802b004a 0xbc003800d009a))))) (q (q (q (q (w 0x34354879f003e 0x44422c80208003 0x161c003804d0002 0x5435d8027001a) (w 0x381a000c0150d72 0x401281c701be 0x1c0e38d11000e 0x365c44a40018002)) (q (w 0x3650c8000800f 0x5626285c70001 0x268c447401f8356 0x8644a888b113a) (w 0x25d4531835b1115 0x1d5c44c8055069e 0x6c40d58a410576 0x7c00686bd030a))) (q (q (w 0x1a012c001022a 0x171c2bd86a90a4e 0x1ad40d581ed112e 0x1a012c0250002) (w 0x6ac354852703da 0x31c008866b0af6 0x9444b80f9024e 0x52008c105003e)) (q (w 0x267463a40158196 0x1ffa00fc58b069e 0x149c0ac897d0f5e 0x1bc02886a900ca) (w 0x82012c2bb0d6a 0x9467a88970d6a 0x15ec28a8a1f003e 0x65c50c85c700aa)))) (q (q (q (w 0x32c08b80150182 0x7e008800103da 0x1a2010c0ff111d 0x72c1144025803e) (w 0x7c4f380ec804f 0x32a4007899c8053 0x30401481b102a6 0x7c00080250022)) (q (w 0x22443c087c08023 0x3094376889d1066 0x42ce89b0803f 0x2a92012c0cb098a) (w 0x2e42dc85310792 0x217446988e9115a 0x21d414888648053 0x20cc01080088057))) (q (q (w 0x131426440219096 0x32c0008011005f 0x7dc000403180d2 0xcb455240378022) (w 0x104094862312ea 0x1acc35d80b9003e 0x271c3e9886a803f 0x8dc419801f10ea)) (q (w 0x223442586b30d76 0xc1400789f4803f 0x20cc01488728073 0x1c401c8237003e) (w 0x226420f8437111a 0x435986bb143e 0x3e406580370022 0xe40d8401f8062))))))) (q (q (q (q (q (q (w 0x7c01080c70053 0x4400086b301f2 0x7e01b81150196 0x408b8039032d) (w 0x33d406380548043 0x8407c801f024e 0x7e00880310d76 0x7c1088d61004d)) (q (w 0xba008c0010022 0x5600080150196 0x29c0b28041002d 0x212c520871b0da6) (w 0x72c38f834f03d2 0x164000801101ee 0x4a200fc01101ee 0x13244f7871f0c46))) (q (q (w 0x7c00880f700b2 0x1a02010c001002a 0x35f42a78283055e 0x4a42478c0b1136) (w 0x169c2dd86231082 0x132401c871f0362 0x4406f811d022a 0x400a801f0d76)) (q (w 0x1640108011023e 0x241a00fc01101ee 0x2254447888b015e 0x343548527000a) (w 0x4400e80df03da 0x160658015003e 0x1435d895d19e9 0x16000801f0396)))) (q (q (q (w 0x8bc007862312e9 0x1b2006cd050396 0x4407b80158396 0x3ca008c001000a) (w 0x26742d182cf0d0a 0x3c0018181082e 0x72c117804f0016 0x400881791a0a)) (q (w 0x340004003800a 0x40f180050006 0x232439688c48007 0x2e455284271186) (w 0x9fc03787b10056 0x223411885a7065a 0x35442d085a5004a 0x1ac40e58b190b3a))) (q (q (w 0x13140f680010006 0x167402c40058196 0x1407b80cb098a 0x14dc07540058002) (w 0x33d406d801b013e 0x140bc8d0d0f72 0x131458381b10d72 0xc00080cb022a)) (q (w 0x105c10a81a4800b 0x13c007880d048e 0x140e5822f0452 0x2242002c0010006) (w 0x191c08980451c9a 0x2a94011868d088a 0x1cfc020802d091e 0x1b4c3ef878b0172))))) (q (q (q (q (w 0x290413f886300fa 0x3e442582fd0d72 0x3982005c88d0a2a 0x1b4c05c8ac50fe2) (w 0x9d4520808b0ece 0x672006c8011096 0x287c28a800b024a 0x96c1a7888d001a)) (q (w 0x6fc2e0832d069a 0x4540d88b07101a 0xc35c86b103da 0x2e000800503f2) (w 0x3c114880d0d11 0x2c07681530396 0x162005c0010006 0x4540d8880d069e))) (q (q (w 0x2c07b80010006 0x400580f7002a 0x2c0ad8cf48017 0x105a005c0030d72) (w 0x285c01e801700f2 0x72c1a6805b1c92 0x149c0038896801b 0x7b40fc80078d52)) (q (w 0x15ec00086b10422 0x14001800b0276 0x1ae406a81708023 0x5cc008800d0d62) (w 0x1400080030016 0x47c1908058802b 0x5cc00880f7002a 0x4600280030016)))) (q (q (q (w 0x49c3dc80c712f1 0x2c06083cf0022 0x1adc00180050d72 0x57c4fc40058006) (w 0x5841608023001e 0x400281c90006 0x4a4009899c8007 0x6c402b85c702ee)) (q (w 0x29940018001022a 0x1a002c0030002 0x7b420180078af6 0x3040cb82110502) (w 0x6bc0c481f900c2 0xc0008005035a 0x2e08a8a64800b 0x9b2007c0030002))) (q (q (w 0x286444686b5006a 0x240018001043e 0x3c0c481f91432 0x1407b80dd01c2) (w 0x882002c0030002 0xc10f80010016 0x203402b8afa8013 0xc00080050362)) (q (w 0x2e9c2b9400b822a 0x1c09d401182f2 0x1435881ed0016 0x2994000800903f2) (w 0x1d9a003c0030002 0x15cc00c80b31002 0x2834007805514de 0x1ac407086b901ba)))))) (q (q (q (w 0x1c02b8001000a 0x11343fb400b8006 0x357405981870282 0x5cc20b841f001a) (w 0x245402b81290016 0x283407b821f01be 0x38400486b901ba 0x143588003000e)) (q (w 0xc0008a650002 0x45548220800b 0x1e0028003043e 0x1400081150051) (w 0x26000800314ca 0x31c41986bb0065 0x87c44681ad032e 0x1c35986b70012))) (q (q (w 0x31c00880050006 0xc00386bb032e 0x2600481ad000a 0x11c2b989911481) (w 0x28340e581f712ba 0x3dc06e80e10d76 0x1acc35b80830012 0x44468005000e)) (w 0xc0fe8003043e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h55 h59 h61 h67 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u87 := (R (R (R Z4019 u23 23) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2457767 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),Z3906,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,(R u18 Z1077 18),Z2040,Z2783⟩,⟨⟨Z402,Z4059,Z402,Z402⟩,(R u82 Z1332 82),Z2211,(R u128 Z3110 128)⟩,⟨Z625,Z1509,Z2335,Z3496⟩,⟨Z782,Z1866,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3758⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3931,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u87 Z1156 87),Z2065,(R u128 Z2902 128)⟩,⟨⟨Z498,Z4104,Z498,Z498⟩,Z1375,Z2233,(R u128 Z3215 128)⟩,⟨(R (R Z669 u69 69) u73 73),(R u34 Z1723 34),Z2359,Z3579⟩,⟨(R Z826 u96 96),(R u34 Z1910 34),(R (R Z2642 u119 119) u123 123),Z3799⟩⟩,⟨⟨⟨Z300,Z3957,Z300,Z300⟩,(R u87 Z1218 87),(R (R Z2116 u73 73) u97 97),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u67 Z546 67),Z4127,(R u67 Z546 67),(R u67 Z546 67)⟩,Z1424,Z2258,Z3318⟩,⟨Z706,(R u67 Z1779 67),(R u63 Z2385 63),Z3641⟩,⟨(R u67 Z951 67),Z1955,Z2682,Z3839⟩⟩,⟨⟨⟨Z357,Z4034,Z357,Z357⟩,(R (R Z1285 u73 73) u81 81),(R u98 Z2158 98),Z2995⟩,⟨⟨Z606,Z4160,Z606,Z606⟩,Z1464,(R Z2300 u61 61),Z3439⟩,⟨Z746,(R u34 Z1813 34),(R Z2458 u64 64),Z3716⟩,⟨(R u82 Z1008 82),(R (R Z2010 u111 111) u119 119),(R (R Z2748 u119 119) u125 125),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3913,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u18 Z1087 18),Z2044,(R Z2801 u114 114)⟩,⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1344,(R Z2220 u123 123),(R u128 Z3116 128)⟩,⟨Z631,Z1532,Z2339,Z3506⟩,⟨Z792,(R Z1875 u33 33),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3762⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3938,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2077,Z2922⟩,⟨⟨Z513,Z4110,Z513,Z513⟩,(R (R Z1390 u95 95) u123 123),Z2240,Z3222⟩,⟨Z675,(R u98 Z1739 98),Z2364,Z3591⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1918 34),Z2652,Z3806⟩⟩,⟨⟨⟨Z315,Z3965,Z315,Z315⟩,Z1235,(R u34 Z2125 34),Z2966⟩,⟨⟨(R u67 Z556 67),Z4132,(R u67 Z556 67),(R u67 Z556 67)⟩,Z1436,Z2267,Z3325⟩,⟨Z719,Z1789,(R u63 Z2394 63),Z3661⟩,⟨(R u87 Z961 87),Z1965,(R Z2699 u114 114),Z3848⟩⟩,⟨⟨⟨Z373,Z4040,Z373,Z373⟩,(R u18 Z1297 18),Z2170,(R Z3015 u114 114)⟩,⟨⟨Z610,Z4167,Z610,Z610⟩,(R Z1473 u61 61),Z2311,Z3456⟩,⟨Z750,(R u98 Z1828 98),(R u128 Z2473 128),Z3722⟩,⟨(R u82 Z1012 82),Z2015,Z2755,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3918,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u82 Z1107 82),Z2052,Z2872⟩,⟨⟨(R u1 Z420 1),(R (R Z4070 u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1358,Z2224,Z3194⟩,⟨Z639,Z1536,Z2344,Z3546⟩,⟨Z807,Z1886,Z2610,Z3769⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3945,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1182,(R Z2089 u33 33),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z522,Z4114,Z522,Z522⟩,Z1398,Z2247,(R u128 (R u127 Z3291 127) 128)⟩,⟨Z692,Z1752,Z2371,Z3606⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1937 98),Z2656,Z3826⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3971,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1254,(R u34 Z2135 34),Z2972⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,(R Z1443 u96 96),Z2276,Z3335⟩,⟨Z723,(R Z1793 u97 97),(R u63 Z2401 63),Z3682⟩,⟨(R u18 Z974 18),(R Z1983 u55 55),(R (R Z2721 u55 55) u61 61),Z3859⟩⟩,⟨⟨⟨Z392,Z4046,Z392,Z392⟩,(R u82 Z1316 82),Z2185,Z3086⟩,⟨Z615,Z1490,(R (R Z2326 u111 111) u125 125),Z3463⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1839 98),(R u128 Z2478 128),Z3735⟩,⟨Z1043,Z2019,Z2762,Z3884⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z3925 u32 32) u96 96),Z159,Z159⟩,(R u82 Z1115 82),Z2057,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z426 1),(R (R Z4076 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1366 u59 59),Z2229,(R (R Z3199 u61 61) u64 64)⟩,⟨Z654,(R u63 Z1569 63),Z2354,Z3560⟩,⟨Z814,(R (R Z1903 u69 69) u97 97),(R (R Z2620 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨Z287,Z3951,Z287,Z287⟩,(R u87 Z1211 87),Z2102,Z2948⟩,⟨⟨Z531,Z4120,Z531,Z531⟩,Z1414,Z2254,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z700,(R (R Z1769 u3 3) u33 33),Z2377,Z3633⟩,⟨(R (R (R Z940 u3 3) u17 17) u23 23),(R u98 Z1944 98),Z2678,Z3831⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3977,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1265,(R u98 Z2151 98),(R Z2990 u50 50)⟩,⟨⟨Z588,Z4154,Z588,Z588⟩,Z1452,Z2294,Z3385⟩,⟨Z735,(R u34 Z1802 34),Z2448,Z3688⟩,⟨(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),(R (R Z2726 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨Z398,Z4053,Z398,Z398⟩,(R u82 Z1325 82),(R Z2196 u59 59),(R (R Z3093 u59 59) u64 64)⟩,⟨Z619,(R (R Z1497 u95 95) u125 125),Z2330,Z3488⟩,⟨Z777,Z1852,(R Z2483 u111 111),Z3741⟩,⟨Z1058,Z2028,(R Z2776 u50 50),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3908,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u18 Z1081 18),Z2041,Z2787⟩,⟨⟨Z403,Z4060,Z403,Z403⟩,Z1337,(R (R Z2217 u111 111) u123 123),Z3112⟩,⟨Z627,Z1510,Z2336,Z3498⟩,⟨Z784,Z1867,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3759⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3934,(R u67 Z176 67),(R u67 Z176 67)⟩,(R u87 Z1158 87),Z2067,(R u128 Z2903 128)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4105,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1381,Z2235,(R u128 Z3216 128)⟩,⟨(R (R Z670 u69 69) u73 73),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2361,Z3582⟩,⟨(R Z827 u96 96),(R u34 Z1911 34),(R (R Z2645 u119 119) u123 123),Z3800⟩⟩,⟨⟨⟨Z302,Z3959,Z302,Z302⟩,Z1224,Z2117,(R Z2963 u125 125)⟩,⟨⟨(R u67 Z547 67),Z4128,(R u67 Z547 67),(R u67 Z547 67)⟩,Z1428,Z2259,Z3319⟩,⟨Z707,Z1780,(R u63 Z2388 63),Z3642⟩,⟨Z952,Z1958,Z2683,Z3840⟩⟩,⟨⟨⟨Z361,(R (R Z4035 u32 32) u96 96),Z361,Z361⟩,(R (R Z1286 u73 73) u81 81),(R u98 Z2160 98),Z2997⟩,⟨⟨Z607,Z4161,Z607,Z607⟩,(R Z1469 u61 61),(R Z2302 u61 61),Z3445⟩,⟨Z747,(R u34 Z1815 34),(R Z2459 u64 64),Z3718⟩,⟨(R u82 Z1009 82),Z2011,(R (R Z2750 u119 119) u125 125),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3914,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u18 Z1089 18),Z2045,(R Z2802 u114 114)⟩,⟨⟨(R u1 Z411 1),(R (R Z4067 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1349,(R (R Z2221 u111 111) u123 123),Z3117⟩,⟨Z632,Z1533,Z2341,Z3517⟩,⟨Z795,(R Z1877 u33 33),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3763⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3939,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2080,Z2932⟩,⟨⟨Z516,Z4111,Z516,Z516⟩,(R (R Z1392 u95 95) u123 123),Z2241,(R Z3228 u125 125)⟩,⟨Z677,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2365,Z3593⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z2653,Z3813⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u23 23),(R (R Z3966 u32 32) u96 96),(R (R Z323 u3 3) u23 23),(R (R Z323 u3 3) u23 23)⟩,Z1242,(R u34 Z2128 34),Z2968⟩,⟨⟨Z557,Z4135,Z557,Z557⟩,Z1440,Z2269,Z3327⟩,⟨Z720,(R u67 Z1790 67),(R u63 Z2396 63),Z3665⟩,⟨(R u87 (R u67 Z962 67) 87),Z1971,Z2700,Z3849⟩⟩,⟨⟨⟨Z375,Z4041,Z375,Z375⟩,(R u18 Z1299 18),Z2172,(R Z3017 u114 114)⟩,⟨Z612,Z1478,Z2320,Z3458⟩,⟨Z751,(R u98 Z1829 98),(R u128 Z2475 128),Z3724⟩,⟨Z1021,Z2016,Z2756,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3919,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u82 Z1109 82),Z2053,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z421 1),(R (R Z4073 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1363 u59 59),Z2226,Z3195⟩,⟨Z643,Z1546,Z2345,Z3547⟩,⟨Z808,Z1892,(R (R Z2615 u55 55) u59 59),Z3771⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z3946 u32 32) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1198,Z2091,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z524,Z4115,Z524,Z524⟩,Z1403,Z2250,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z693,Z1754,Z2374,Z3613⟩,⟨Z917,(R u98 Z1938 98),Z2664,Z3828⟩⟩,⟨⟨⟨(R u87 Z334 87),Z3972,(R u87 Z334 87),(R u87 Z334 87)⟩,(R Z1256 u17 17),(R u34 Z2137 34),Z2977⟩,⟨⟨Z569,Z4139,Z569,Z569⟩,(R Z1445 u96 96),Z2281,Z3337⟩,⟨Z724,Z1799,(R u63 Z2402 63),Z3683⟩,⟨(R u18 Z981 18),(R Z1984 u55 55),(R (R Z2722 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨Z395,Z4048,Z395,Z395⟩,(R u82 Z1319 82),(R Z2191 u59 59),Z3087⟩,⟨Z616,(R Z1494 u95 95),(R Z2327 u125 125),Z3464⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1840 98),Z2479,Z3737⟩,⟨(R (R Z1044 u17 17) u23 23),Z2020,Z2767,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3928,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u82 Z1119 82),Z2060,Z2898⟩,⟨⟨Z460,(R (R Z4077 u32 32) u96 96),Z460,Z460⟩,(R Z1367 u59 59),Z2230,(R (R Z3200 u61 61) u64 64)⟩,⟨Z660,(R u63 Z1572 63),Z2356,Z3572⟩,⟨Z816,(R (R Z1904 u69 69) u97 97),Z2623,Z3786⟩⟩,⟨⟨⟨Z288,Z3952,Z288,Z288⟩,(R u87 Z1212 87),(R (R Z2112 u73 73) u97 97),Z2958⟩,⟨⟨(R u67 Z543 67),Z4122,(R u67 Z543 67),(R u67 Z543 67)⟩,(R Z1415 u32 32),Z2255,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z701,(R (R Z1770 u3 3) u33 33),Z2378,Z3635⟩,⟨(R u87 Z948 87),(R u98 Z1948 98),Z2679,Z3833⟩⟩,⟨⟨⟨(R u87 (R u67 Z345 67) 87),Z3978,(R u87 (R u67 Z345 67) 87),(R u87 (R u67 Z345 67) 87)⟩,Z1268,(R u98 Z2152 98),(R Z2991 u50 50)⟩,⟨⟨Z590,Z4156,Z590,Z590⟩,Z1453,(R Z2297 u61 61),Z3397⟩,⟨Z736,(R u34 Z1803 34),Z2450,Z3691⟩,⟨(R u82 Z998 82),(R Z2006 u111 111),Z2736,Z3866⟩⟩,⟨⟨⟨Z399,Z4054,Z399,Z399⟩,(R u82 Z1328 82),Z2198,(R (R Z3094 u59 59) u64 64)⟩,⟨Z620,(R (R Z1499 u95 95) u125 125),Z2331,Z3489⟩,⟨Z778,Z1854,Z2488,Z3745⟩,⟨(R u87 Z1064 87),Z2031,(R Z2778 u50 50),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3909,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u18 Z1082 18),Z2042,Z2788⟩,⟨⟨Z404,Z4061,Z404,Z404⟩,Z1341,(R Z2218 u111 111),(R u128 Z3114 128)⟩,⟨Z628,Z1519,Z2337,Z3500⟩,⟨Z786,Z1868,Z2525,Z3760⟩⟩,⟨⟨⟨Z184,Z3935,Z184,Z184⟩,(R u87 Z1161 87),Z2070,(R u128 Z2905 128)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4108,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R Z1388 u95 95),Z2236,(R u128 Z3217 128)⟩,⟨Z671,(R u98 Z1735 98),Z2362,Z3585⟩,⟨(R Z828 u96 96),(R u34 Z1916 34),(R (R Z2646 u119 119) u123 123),Z3801⟩⟩,⟨⟨⟨Z304,Z3960,Z304,Z304⟩,Z1227,(R u34 Z2119 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z548,Z4129,Z548,Z548⟩,Z1429,Z2262,Z3321⟩,⟨Z713,(R u67 Z1781 67),(R u63 Z2390 63),Z3644⟩,⟨(R u67 Z953 67),Z1959,Z2693,Z3842⟩⟩,⟨⟨⟨Z362,Z4038,Z362,Z362⟩,Z1288,(R u98 Z2163 98),Z2998⟩,⟨⟨Z608,Z4163,Z608,Z608⟩,(R Z1470 u61 61),Z2307,Z3449⟩,⟨Z748,(R u98 Z1826 98),(R Z2460 u64 64),Z3719⟩,⟨(R u82 Z1010 82),Z2013,(R (R Z2752 u119 119) u125 125),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3916,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u18 Z1094 18),Z2046,(R Z2805 u114 114)⟩,⟨⟨(R u1 Z414 1),(R (R Z4068 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1352,(R (R Z2222 u111 111) u123 123),(R Z3121 u123 123)⟩,⟨Z633,Z1534,Z2342,Z3524⟩,⟨Z804,Z1880,Z2594,Z3764⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3940,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),(R Z2085 u33 33),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z518,Z4112,Z518,Z518⟩,(R (R Z1393 u95 95) u123 123),Z2242,(R u63 Z3246 63)⟩,⟨Z680,Z1746,Z2368,Z3595⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z2654,Z3816⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3969,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1248,(R u34 Z2131 34),Z2969⟩,⟨⟨(R u67 Z558 67),Z4136,(R u67 Z558 67),(R u67 Z558 67)⟩,(R Z1441 u96 96),Z2270,Z3328⟩,⟨Z721,(R u67 Z1791 67),(R u63 Z2398 63),Z3670⟩,⟨(R u67 Z963 67),(R Z1979 u55 55),Z2706,Z3854⟩⟩,⟨⟨⟨Z377,Z4044,Z377,Z377⟩,(R u18 Z1303 18),Z2174,Z3071⟩,⟨Z613,Z1479,(R (R Z2323 u111 111) u125 125),Z3460⟩,⟨Z752,(R u98 Z1836 98),Z2476,Z3726⟩,⟨Z1023,Z2017,Z2757,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3923,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u82 Z1113 82),Z2055,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z423 1),(R (R Z4074 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1364 u59 59),Z2227,Z3196⟩,⟨Z647,(R Z1552 u96 96),Z2348,Z3553⟩,⟨Z810,(R (R Z1900 u69 69) u97 97),(R (R Z2616 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3949,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1201,Z2093,Z2946⟩,⟨⟨Z525,Z4118,Z525,Z525⟩,Z1404,Z2252,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z694,Z1763,Z2375,Z3620⟩,⟨Z926,(R u98 Z1942 98),Z2665,Z3829⟩⟩,⟨⟨⟨(R u87 Z336 87),Z3975,(R u87 Z336 87),(R u87 Z336 87)⟩,(R Z1260 u17 17),(R u98 Z2145 98),Z2978⟩,⟨⟨Z575,Z4140,Z575,Z575⟩,(R Z1446 u96 96),Z2283,Z3339⟩,⟨Z726,(R u34 Z1800 34),Z2435,Z3684⟩,⟨(R u18 Z983 18),Z1985,(R (R Z2724 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨Z396,Z4049,Z396,Z396⟩,(R u82 Z1322 82),(R Z2193 u59 59),Z3091⟩,⟨Z617,(R (R Z1495 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3465⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1841 98),(R u128 Z2480 128),Z3738⟩,⟨(R u87 Z1051 87),Z2021,Z2768,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z3929,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u82 Z1120 82),Z2063,(R u128 Z2900 128)⟩,⟨⟨(R Z483 u2 2),(R (R Z4078 u32 32) u96 96),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1369,Z2231,(R (R Z3201 u61 61) u64 64)⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z1574 u23 23) u32 32),Z2357,Z3575⟩,⟨Z818,Z1905,Z2630,Z3787⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3955,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u87 Z1214 87),(R (R Z2114 u73 73) u97 97),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z544,Z4123,Z544,Z544⟩,(R Z1420 u32 32),Z2256,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z703,Z1777,Z2379,Z3637⟩,⟨(R u87 (R u67 Z949 67) 87),(R u98 Z1949 98),Z2680,Z3835⟩⟩,⟨⟨⟨(R u87 Z346 87),Z3979,(R u87 Z346 87),(R u87 Z346 87)⟩,Z1274,(R u98 Z2154 98),Z2992⟩,⟨⟨Z597,Z4157,Z597,Z597⟩,Z1455,Z2298,Z3399⟩,⟨Z738,(R u34 Z1810 34),Z2453,Z3697⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),Z2745,Z3868⟩⟩,⟨⟨⟨Z400,Z4055,Z400,Z400⟩,(R u82 Z1329 82),Z2200,(R (R Z3096 u59 59) u64 64)⟩,⟨Z621,Z1500,Z2332,Z3491⟩,⟨Z779,Z1855,Z2499,Z3749⟩,⟨(R (R Z1074 u69 69) u81 81),Z2033,Z2781,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3912,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u18 Z1083 18),Z2043,(R Z2800 u114 114)⟩,⟨⟨Z405,Z4063,Z405,Z405⟩,Z1343,(R (R Z2219 u111 111) u123 123),(R u128 Z3115 128)⟩,⟨Z630,Z1520,Z2338,Z3505⟩,⟨Z790,Z1872,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3761⟩⟩,⟨⟨⟨Z185,Z3936,Z185,Z185⟩,(R (R u87 Z1176 87) u95 95),Z2076,Z2912⟩,⟨⟨Z512,Z4109,Z512,Z512⟩,(R (R Z1389 u95 95) u123 123),Z2239,(R u128 Z3218 128)⟩,⟨Z674,(R u98 Z1736 98),Z2363,Z3589⟩,⟨(R Z829 u96 96),(R u34 Z1917 34),Z2647,Z3803⟩⟩,⟨⟨⟨Z309,Z3964,Z309,Z309⟩,(R Z1234 u96 96),(R u34 Z2122 34),Z2965⟩,⟨⟨(R u67 Z555 67),Z4131,(R u67 Z555 67),(R u67 Z555 67)⟩,Z1430,Z2265,Z3323⟩,⟨Z715,(R u67 Z1782 67),(R u63 Z2392 63),Z3651⟩,⟨(R u87 (R u67 Z960 67) 87),Z1962,(R Z2696 u114 114),Z3847⟩⟩,⟨⟨⟨Z363,Z4039,Z363,Z363⟩,(R u18 Z1290 18),Z2166,Z3001⟩,⟨⟨Z609,Z4164,Z609,Z609⟩,(R Z1471 u61 61),Z2309,Z3451⟩,⟨Z749,(R u98 Z1827 98),(R Z2461 u64 64),Z3721⟩,⟨(R u82 Z1011 82),Z2014,Z2753,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3917,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u82 Z1103 82),Z2047,Z2859⟩,⟨⟨(R u1 Z417 1),(R (R Z4069 u32 32) u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1355,Z2223,Z3177⟩,⟨Z634,Z1535,Z2343,Z3525⟩,⟨Z805,Z1881,Z2598,Z3765⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3944,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2088 u33 33),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z519,Z4113,Z519,Z519⟩,Z1394,Z2243,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z687,Z1751,Z2370,Z3596⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),Z2655,Z3823⟩⟩,⟨⟨⟨(R u87 (R u67 Z332 67) 87),Z3970,(R u87 (R u67 Z332 67) 87),(R u87 (R u67 Z332 67) 87)⟩,Z1251,(R u34 Z2134 34),Z2971⟩,⟨⟨(R Z561 u73 73),Z4137,(R Z561 u73 73),(R Z561 u73 73)⟩,(R Z1442 u96 96),Z2275,Z3333⟩,⟨Z722,(R u67 Z1792 67),(R u63 Z2399 63),Z3680⟩,⟨(R u18 Z972 18),(R Z1982 u55 55),Z2710,Z3858⟩⟩,⟨⟨⟨Z389,Z4045,Z389,Z389⟩,(R u18 Z1306 18),Z2179,Z3085⟩,⟨Z614,Z1481,(R (R Z2325 u111 111) u125 125),Z3462⟩,⟨Z761,(R u98 Z1837 98),(R u128 Z2477 128),Z3733⟩,⟨Z1032,Z2018,Z2761,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3924,(R u67 Z139 67),(R u67 Z139 67)⟩,(R u82 Z1114 82),Z2056,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z424 1),(R (R Z4075 u32 32) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1365 u59 59),Z2228,(R (R Z3198 u61 61) u64 64)⟩,⟨Z648,(R u63 Z1566 63),Z2351,Z3559⟩,⟨Z812,(R (R Z1901 u69 69) u97 97),(R (R Z2619 u55 55) u59 59),Z3774⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3950,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1203 u23 23) u32 32),Z2096,Z2947⟩,⟨⟨Z528,Z4119,Z528,Z528⟩,Z1410,Z2253,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z695,(R (R Z1768 u3 3) u33 33),Z2376,Z3632⟩,⟨(R (R (R Z938 u3 3) u17 17) u23 23),(R u98 Z1943 98),(R Z2671 u50 50),Z3830⟩⟩,⟨⟨⟨(R u87 (R u67 Z343 67) 87),Z3976,(R u87 (R u67 Z343 67) 87),(R u87 (R u67 Z343 67) 87)⟩,Z1262,(R u98 Z2148 98),(R Z2989 u50 50)⟩,⟨⟨Z584,Z4153,Z584,Z584⟩,Z1447,Z2285,Z3341⟩,⟨Z729,(R u34 Z1801 34),Z2446,Z3686⟩,⟨(R u18 Z985 18),Z1997,(R Z2725 u61 61),Z3863⟩⟩,⟨⟨⟨Z397,(R (R Z4050 u32 32) u96 96),Z397,Z397⟩,(R u82 Z1323 82),(R Z2195 u59 59),(R (R Z3092 u59 59) u64 64)⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),Z2329,Z3467⟩,⟨(R (R Z776 u95 95) u111 111),Z1850,(R u128 Z2481 128),Z3739⟩,⟨(R u87 Z1053 87),Z2025,Z2773,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z3930,(R u67 Z174 67),(R u67 Z174 67)⟩,(R u82 Z1121 82),Z2064,Z2901⟩,⟨⟨Z497,Z4103,Z497,Z497⟩,Z1370,Z2232,(R u128 Z3214 128)⟩,⟨(R (R Z666 u69 69) u73 73),(R u34 Z1719 34),Z2358,Z3578⟩,⟨Z821,(R u34 Z1906 34),(R (R Z2641 u119 119) u123 123),Z3789⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3956,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u87 Z1215 87),(R (R Z2115 u73 73) u97 97),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z545,Z4124,Z545,Z545⟩,Z1423,Z2257,Z3317⟩,⟨Z704,Z1778,Z2380,Z3639⟩,⟨(R u87 Z950 87),(R u98 Z1950 98),Z2681,Z3837⟩⟩,⟨⟨⟨Z353,Z3980,Z353,Z353⟩,(R (R Z1282 u73 73) u81 81),(R u98 Z2157 98),Z2994⟩,⟨⟨Z598,Z4158,Z598,Z598⟩,Z1458,(R Z2299 u61 61),Z3412⟩,⟨Z741,(R u34 Z1811 34),(R Z2456 u64 64),Z3706⟩,⟨(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),(R (R Z2747 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨Z401,Z4056,Z401,Z401⟩,(R u82 Z1331 82),Z2205,(R u128 Z3109 128)⟩,⟨Z622,Z1507,Z2333,Z3495⟩,⟨Z781,Z1860,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3756⟩,⟨Z1076,Z2039,Z2782,(R (R Z3903 u32 32) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
