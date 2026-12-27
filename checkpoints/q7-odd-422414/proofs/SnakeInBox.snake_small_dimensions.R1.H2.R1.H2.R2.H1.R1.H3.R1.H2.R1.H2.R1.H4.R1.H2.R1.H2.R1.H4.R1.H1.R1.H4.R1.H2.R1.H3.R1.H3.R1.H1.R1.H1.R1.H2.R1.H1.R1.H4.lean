import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131956025983066) (lf 141838208024582) (lf 141838208024582)) (lf 26941189365777) (lf 14832804051) (lf 136905641238745)) (node (lf 5570224147) (lf 31339772813337) (lf 68725718605853) (lf 3506479)) (node (lf 12550643867) (lf 56630151028807) (lf 1612345298024710182) (lf 3506535)) (node (lf 819750800968704134) (lf 8707854109071898132620) (lf 13577380161132188991536) (lf 85772107743256))) (node (node (node (lf 110512261243017) (lf 133057014022256) (lf 110512261243017) (lf 110512261243017)) (lf 32439284441139) (lf 1777753) (lf 139104597410012)) (node (lf 99516071190675) (lf 1116994424628740248) (lf 139103322218709) (lf 3309885)) (node (lf 51131384569883) (lf 5973352521) (lf 13282196222757367775272) (lf 3441009)) (node (lf 15637881001) (lf 62127843434569) (lf 1666395641519816786) (lf 128653330300956))) (node (node (lf 95118293082253) (lf 1089971177462849682) (lf 136904298930377) (lf 3162371)) (node (lf 10268893319) (lf 1548349) (lf 1843297) (lf 3440975)) (node (lf 53328528744465) (lf 58829174317131) (lf 1630362445917274154) (lf 3424633)) (node (lf 129205167038635) (lf 132506252353743) (lf 68727597867061) (lf 128655075131446))) (node (node (lf 1695879) (lf 1499191) (lf 121510733373595) (lf 3211553)) (node (lf 7969714099905612644488) (lf 851282596235411612) (lf 123709555343520) (lf 3539291)) (node (lf 1482925) (lf 981897982156300426) (lf 139104396091627) (lf 3539327)) (node (lf 11879686285) (lf 63227623530515) (lf 1990887) (lf 1917034)))) (node (node (node (node (lf 9799024774) (lf 128657893703776) (lf 9799024774) (lf 9799024774)) (lf 62125695639569) (lf 16443449557) (lf 68727329366109)) (node (lf 12013707411) (lf 66524279136281) (lf 68725718556701) (lf 3326259)) (node (lf 120409073885339) (lf 6912794631) (lf 15504007367) (lf 3309929)) (node (lf 3825541159) (lf 1504253957957607498) (lf 132507057856721) (lf 113259898847256))) (node (node (lf 1138699) (lf 63225878470707) (lf 6510288969) (lf 1139544861982818492)) (node (lf 810733705035423890) (lf 32439015923739) (lf 139103322218653) (lf 3178821)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 132506789404841) (lf 3359091)) (node (lf 32438747504683) (lf 62127843434513) (lf 16443662563) (lf 1425454))) (node (node (lf 918828892453707914) (lf 7852171315) (lf 1117015867454554312) (lf 3293443)) (node (lf 819738705199775878) (lf 68723570860077) (lf 106390194929471084095537232) (lf 3162451)) (node (lf 15100813469) (lf 50033081278475) (lf 129207851638955) (lf 3219847)) (node (lf 129205167022219) (lf 123709085556881) (lf 139104933028083) (lf 119859250413626))) (node (node (lf 1187857) (lf 34638307680295) (lf 120960977617050) (lf 3195173)) (node (lf 7969822190145161560200) (lf 4228341807) (lf 194621209395299) (lf 3408225)) (node (lf 56628003282983) (lf 5436448843) (lf 139104127639725) (lf 100065222246416)) (node (lf 8707709976289488486540) (lf 12470512453668838203410) (lf 2039929) (lf 2064508)))) (node (node (node (node (lf 1122439) (lf 138553498501216) (lf 1122439) (lf 1122439)) (lf 132503030833297) (lf 9003002018649834406036) (lf 14020102025498824900700)) (node (lf 14161207443) (lf 136901614297269) (lf 123709890977997) (lf 3473719)) (node (lf 14698111115) (lf 127007083520135) (lf 66528037642343) (lf 3457387)) (node (lf 11879653543) (lf 14027448519) (lf 132506990739664) (lf 136349643374616))) (node (node (lf 1269899) (lf 102816619602099) (lf 8120901657) (lf 778303)) (node (lf 1237015) (lf 11584834533905444192282) (lf 9298154428528259072156) (lf 3342661)) (node (lf 1319067) (lf 15638077641) (lf 136904835670185) (lf 3506547)) (node (lf 58827831894059) (lf 62128917192777) (lf 1099011914909499570) (lf 133052584837166))) (node (node (lf 1187975) (lf 12685058227) (lf 51133398278171) (lf 3449251)) (node (lf 48929945346057) (lf 11658900734476825231388) (lf 106390194929471083827036192) (lf 3473751)) (node (lf 123705863938201) (lf 12175328519691929477130) (lf 129207784521898) (lf 3441021)) (node (lf 1053944579064422538) (lf 132505178546321) (lf 139104933028021) (lf 131953878499386))) (node (node (lf 10035389090458612408328) (lf 11437260579666835849238) (lf 1810525) (lf 3326245)) (node (lf 32437539397643) (lf 696393) (lf 16242262243) (lf 3539297)) (node (lf 56628540137479) (lf 7315529805) (lf 1080994218401956012) (lf 119856431841296)) (node (lf 1360121175547961386) (lf 133055538430163) (lf 13872528070710125199448) (lf 128656685744206)))) (node (node (node (node (lf 13356032135) (lf 138553901154406) (lf 13356032135) (lf 13356032135)) (lf 1080961229026328720) (lf 1540282755513466950) (lf 139104664527069)) (node (lf 7748434236364146507923) (lf 136901614280857) (lf 121510733455517) (lf 3391803)) (node (lf 8043618171440365453450) (lf 1646665) (lf 66527500754985) (lf 3342701)) (node (lf 12416589993) (lf 53331750412365) (lf 1085497268139327664) (lf 1277980))) (node (node (lf 13624369291) (lf 133603213631667) (lf 66526426767385) (lf 8658067553)) (node (lf 3691175955) (lf 103366643826858) (lf 6510338127) (lf 3244363)) (node (lf 1318945) (lf 15638012041) (lf 59930565173323) (lf 3309941)) (node (lf 10994736874783114616842) (lf 123709085573325) (lf 66528306159669) (lf 113261912113206))) (node (node (lf 1433739) (lf 16443187381) (lf 12765570287955624935450) (lf 3383707)) (node (lf 84628054252200188107210760) (lf 139100906021037) (lf 123709622460577) (lf 3391835)) (node (lf 368681) (lf 129207314800843) (lf 68727060930637) (lf 3408255)) (node (lf 11879686315) (lf 1728595) (lf 1135041812513849524) (lf 1687630))) (node (node (lf 7674638256168252833928) (lf 12282388647) (lf 53332555816989) (lf 3359023)) (node (lf 50031738707979) (lf 1745101) (lf 57731273252903) (lf 3359079)) (node (lf 127004935774343) (lf 14832771277) (lf 70926084186217) (lf 131951059927056)) (node (lf 11879702695) (lf 7852433491) (lf 16712114409) (lf 138552290541646))))) (node (node (node (node (node (lf 1138823) (lf 136354072559706) (lf 1138823) (lf 1138823)) (lf 62125695688749) (lf 16443416787) (lf 136905641238713)) (node (lf 5570256915) (lf 66524279136309) (lf 68725987057749) (lf 3522863)) (node (lf 14698127515) (lf 6912860231) (lf 15638257891) (lf 3539303)) (node (lf 1035923583082487942) (lf 1695823) (lf 13577312604388730732592) (lf 100065759117336))) (node (node (node (lf 756688309946753158) (lf 138554572243056) (lf 756688309946753158) (lf 756688309946753158)) (lf 63225610018867) (lf 6510288981) (lf 139104597409980)) (node (lf 99516339626131) (lf 1116994424628641944) (lf 123709890928797) (lf 3211583)) (node (lf 51131384602653) (lf 7047094345) (lf 13282196226605859799080) (lf 3482023)) (node (lf 15637749897) (lf 44535523123217) (lf 1666395641519816754) (lf 136349911810076))) (node (node (lf 774704907479523466) (lf 1482805) (lf 123709622395033) (lf 3187075)) (node (lf 12282175639) (lf 33539064504349) (lf 53332555735073) (lf 3457359)) (node (lf 1297054836503805968) (lf 43435877294091) (lf 1630361895557480490) (lf 3449251)) (node (lf 102816082649227) (lf 123709085573265) (lf 13724918087124272185396) (lf 136351656640566))) (node (node (lf 13892968583) (lf 34638441930803) (lf 120410684874907) (lf 3277089)) (node (lf 7969822190145161576596) (lf 1135011022429913260) (lf 1859683) (lf 3244381)) (node (lf 12081004712) (lf 1053955576194228362) (lf 132507057873101) (lf 83572547584016)) (node (lf 15906250925) (lf 7718264915) (lf 1990839) (lf 1966192)))) (node (node (node (node (lf 1105927) (lf 131956428636256) (lf 1105927) (lf 1105927)) (lf 132503030849709) (lf 14564368533) (lf 68727329366077)) (node (lf 14161191059) (lf 66524279119897) (lf 68725718491165) (lf 3359031)) (node (lf 12550627475) (lf 12027736546106405347334) (lf 15504007335) (lf 3342697)) (node (lf 7046766631) (lf 1504253957957607494) (lf 132507057856689) (lf 119856968712216))) (node (node (lf 2885902347) (lf 63225610002451) (lf 8120967257) (lf 1139544861982818492)) (node (lf 954862087250813074) (lf 11584834534455804051498) (lf 139103053717661) (lf 3195205)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 136905372803273) (lf 3391859)) (node (lf 58827026571307) (lf 62128917192781) (lf 16443662547) (lf 119858445107246))) (node (node (lf 1187979) (lf 7852204085) (lf 1117012018828214424) (lf 3326211)) (node (lf 1253401) (lf 68723570860061) (lf 106389051217826615441096736) (lf 3359063)) (node (lf 10805780625) (lf 58829174300683) (lf 129758144512202) (lf 3375485)) (node (lf 837765199746654346) (lf 132505178579089) (lf 139104664576213) (lf 123157785346106))) (node (node (lf 44533509529617) (lf 30239992635415) (lf 120960977551514) (lf 3227941)) (node (lf 1269787) (lf 4228309039) (lf 133606435250403) (lf 3440993)) (node (lf 30239724199943) (lf 6241755211) (lf 139104396091597) (lf 102264245534736)) (node (lf 1433647) (lf 133605361361107) (lf 70926621122649) (lf 119860592590926)))) (node (node (node (node (lf 1237127) (lf 128658296356966) (lf 1237127) (lf 1237127)) (lf 132503030800529) (lf 5973368855) (lf 14020102025498824900668)) (node (lf 12013756563) (lf 101717107875993) (lf 139103322218715) (lf 3506487)) (node (lf 14698373275) (lf 113263121064070) (lf 62129454243913) (lf 3506539)) (node (lf 12416524455) (lf 13893198023) (lf 132506990739632) (lf 138548666662936))) (node (node (lf 1400971) (lf 100617462112403) (lf 66526963769429) (lf 210015311609918)) (node (lf 1677910035) (lf 103916399648939) (lf 9298167940976408625308) (lf 3162439)) (node (lf 1319063) (lf 14027399305) (lf 1080992019110232232) (lf 3539315)) (node (lf 58827026554891) (lf 53331750363153) (lf 2007157) (lf 138550143057966))) (node (node (lf 1433745) (lf 16443154611) (lf 51133398212635) (lf 3482023)) (node (lf 48932092846103) (lf 103916399665309) (lf 123709890961617) (lf 3490135)) (node (lf 123705863938193) (lf 120410416455883) (lf 1941613) (lf 3473789)) (node (lf 7315234859) (lf 132506252353681) (lf 139104664330421) (lf 133053390143546))) (node (node (lf 11879587985) (lf 11437260579116744491030) (lf 53332555817045) (lf 3309863)) (node (lf 50029725442059) (lf 178126521466952) (lf 1892455) (lf 3162467)) (node (lf 10847144907794660253702) (lf 14027432139) (lf 1135037413930401964) (lf 123154966773776)) (node (lf 1360121175547961382) (lf 133055135768722) (lf 13872528070710125199416) (lf 131955220676686)))) (node (node (node (node (lf 13745036271623) (lf 131957099724906) (lf 13745036271623) (lf 13745036271623)) (lf 1080961229026295952) (lf 1540282755513466902) (lf 139104664527037)) (node (lf 15944596496403) (lf 136901614182553) (lf 139103053766861) (lf 3440955)) (node (lf 33537319477275) (lf 5436416071) (lf 66528037642313) (lf 3285391)) (node (lf 11879653513) (lf 62127843434573) (lf 1990771) (lf 113260167282716))) (node (node (lf 13624500363) (lf 133603213598867) (lf 136904298930389) (lf 8658034801)) (node (lf 3691175943) (lf 103366643826842) (lf 778331) (lf 3342667)) (node (lf 18143888220177) (lf 8560262142083443769480) (lf 59930564976683) (lf 3252619)) (node (lf 102816082665643) (lf 132505178595533) (lf 68727329415253) (lf 119858981978166))) (node (node (lf 1695883) (lf 12685058197) (lf 12765570287405265141786) (lf 3522833)) (node (lf 119307280507029) (lf 139100906021021) (lf 123709823844560) (lf 3440987)) (node (lf 160532187676712) (lf 120410416439435) (lf 68727060930605) (lf 3441023)) (node (lf 12684992683) (lf 6107603027) (lf 2040051) (lf 1785946))) (node (node (lf 1204243) (lf 12282388631) (lf 68725718605909) (lf 3408175)) (node (lf 10404224881745549475850) (lf 14228750536) (lf 1612345848116297798) (lf 3408231)) (node (lf 100617059360903) (lf 15906513101) (lf 62129722695729) (lf 133050571571216)) (node (lf 11745452199) (lf 7852466261) (lf 16712114393) (lf 123159932829786))))) (node (node (node (node (node (lf 1204359) (lf 138553095848026) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 14295916693) (lf 1121530463204868280)) (node (lf 10134659219) (lf 31339772715033) (lf 68725987057741) (lf 3162419)) (node (lf 102814874558611) (lf 5302181895) (lf 15638257863) (lf 3211625)) (node (lf 1035927981128999046) (lf 44535523139655) (lf 13577380161132188794928) (lf 102264782405656))) (node (node (node (lf 900812294115631238) (lf 136355683172466) (lf 900812294115631238) (lf 900812294115631238)) (lf 63225878454323) (lf 8120901717) (lf 139104597278908)) (node (lf 117110136283283) (lf 1116994424494424216) (lf 139103322218701) (lf 3350935)) (node (lf 121506572230805) (lf 7047159881) (lf 136905372803303) (lf 3506545)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 1666395641519685682) (lf 138548935098396))) (node (node (lf 918820095555379338) (lf 3825639475) (lf 136904298930329) (lf 3227907)) (node (lf 12282159251) (lf 68723570860085) (lf 70925010280529) (lf 3490127)) (node (lf 10805813401) (lf 58829979623499) (lf 130307900334283) (lf 3539321)) (node (lf 129205167055019) (lf 132505178595473) (lf 13724936101522781667380) (lf 1523770))) (node (node (lf 1695919) (lf 31339772796951) (lf 120960977617098) (lf 3293473)) (node (lf 7969822186296669536392) (lf 1135011022027194524) (lf 63229100089443) (lf 3318163)) (node (lf 1368103) (lf 1053962173263995018) (lf 132507057873069) (lf 85771570872336)) (node (lf 12684992653) (lf 6107586579) (lf 1892535) (lf 1982578)))) (node (node (node (node (lf 2617434119) (lf 133055940280416) (lf 2617434119) (lf 2617434119)) (lf 132503030849705) (lf 16443482325) (lf 68727329235005)) (node (lf 10403111059) (lf 66524279021593) (lf 105180088500219139439820828) (lf 3408183)) (node (lf 14698111123) (lf 127007486189767) (lf 1044962122311188646) (lf 3391851)) (node (lf 7046832169) (lf 1504253957890457670) (lf 132507057660081) (lf 123155503644696))) (node (node (lf 5033385995) (lf 63225878437907) (lf 6510288921) (lf 1056863)) (node (lf 954862087519248530) (lf 11584834534455804051482) (lf 139103053652125) (lf 3227973)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 136905372803241) (lf 3424627)) (node (lf 58827831877675) (lf 53331750395921) (lf 16309313747) (lf 123156980039726))) (node (node (lf 11745239179) (lf 7852236853) (lf 1794139) (lf 3350935)) (node (lf 48930482233367) (lf 68723570810909) (lf 106390194929471084095537184) (lf 3408215)) (node (lf 15100813465) (lf 58829979607051) (lf 129758144512170) (lf 3391869)) (node (lf 1053937981860438154) (lf 132506252353737) (lf 139104664576181) (lf 126456320278586))) (node (node (lf 10035389081661512712200) (lf 11437260579666835947558) (lf 990912328639266970) (lf 3260709)) (node (lf 32437539397651) (lf 1432179320012849198) (lf 15705358563) (lf 3490145)) (node (lf 56628540203047) (lf 7315497035) (lf 139104396091565) (lf 1179664)) (node (lf 11142112670088899674150) (lf 120410819158163) (lf 66528306077785) (lf 123159127523406)))) (node (node (node (node (lf 1368199) (lf 131956831289446) (lf 1368199) (lf 1368199)) (lf 797232803100295312) (lf 5973270551) (lf 14020102025498824769596)) (node (lf 14161240211) (lf 136901614297257) (lf 123709890977949) (lf 3522871)) (node (lf 120409073868947) (lf 126457260597382) (lf 62129454243881) (lf 3539307)) (node (lf 11342766217) (lf 114363102478534) (lf 132506990543024) (lf 95667980976156))) (node (node (lf 1663115) (lf 102816485367955) (lf 66526963769417) (lf 8658067577)) (node (lf 1677910023) (lf 103916399648923) (lf 6510338139) (lf 3375433)) (node (lf 1269911) (lf 15638143177) (lf 1117020816129196200) (lf 3178869)) (node (lf 58827831861259) (lf 62127843385361) (lf 68727597867123) (lf 102266795671606))) (node (node (lf 1695889) (lf 12685090997) (lf 12765570287955625001034) (lf 3514795)) (node (lf 48932092846089) (lf 139100906021045) (lf 123709890961569) (lf 3539287)) (node (lf 123705863905425) (lf 129206509478091) (lf 68727060930667) (lf 3359103)) (node (lf 4094042157) (lf 8265082710607389065360) (lf 1135043461982863540) (lf 136351925076026))) (node (node (lf 14027071633) (lf 12416639155) (lf 53332555817037) (lf 3195179)) (node (lf 50031738724379) (lf 1679561) (lf 57731273482311) (lf 3309923)) (node (lf 100617059377319) (lf 14832738507) (lf 1135039063399170220) (lf 126453501706256)) (node (lf 1360121175480811558) (lf 1089990970819895442) (lf 13872528070710125068344) (lf 133054732320846)))) (node (node (node (node (lf 40133852274697) (lf 136355146301546) (lf 40133852274697) (lf 40133852274697)) (lf 1080961228892078224) (lf 1540282755513368598) (lf 139104664395965)) (node (lf 46731190542357) (lf 833265998702641304) (lf 121510733389981) (lf 3506491)) (node (lf 51129505521691) (lf 7047028807) (lf 66528037642281) (lf 3375473)) (node (lf 15637815465) (lf 44535523155985) (lf 64329148555347) (lf 119857237147676))) (node (node (lf 15944059559947) (lf 837769598330101906) (lf 123709622493337) (lf 8658034785)) (node (lf 10268893331) (lf 103366643761306) (lf 6376087631) (lf 3359055)) (node (lf 53328528777241) (lf 1663051) (lf 1630362445917470794) (lf 3375481)) (node (lf 129204361732267) (lf 123709085573321) (lf 68727329415221) (lf 123157516910646))) (node (node (lf 13892968587) (lf 16443220149) (lf 121510733439179) (lf 3522841)) (node (lf 101715631349909) (lf 139100905971869) (lf 123709823844512) (lf 3473755)) (node (lf 1417385) (lf 129206509461643) (lf 13429734148749316948012) (lf 3473791)) (node (lf 15906218155) (lf 7718215763) (lf 2040039) (lf 1835104))) (node (node (lf 1812127763) (lf 828762948696850582) (lf 51133398294557) (lf 3440943)) (node (lf 10537361555) (lf 1630279) (lf 1612345848116297766) (lf 3424615)) (node (lf 127005875364007) (lf 14027432077) (lf 70926084186193) (lf 136349106503696)) (node (lf 96768768688294) (lf 7852499029) (lf 16712016089) (lf 126458467762266))))) (node (node (node (node (node (lf 1204363) (lf 126458870415456) (lf 1204363) (lf 1204363)) (lf 62125695672337) (lf 14832836821) (lf 2072701)) (node (lf 10403094675) (lf 66524279136297) (lf 68725987057693) (lf 3309875)) (node (lf 102814874558603) (lf 56630151012359) (lf 15638257831) (lf 3260777)) (node (lf 1035927981531652230) (lf 12322848423588720623686) (lf 13577380161131920359472) (lf 1245208))) (node (node (node (lf 900812294652502150) (lf 138555109113976) (lf 900812294652502150) (lf 900812294652502150)) (lf 32439284424723) (lf 5973385241) (lf 139104060407996)) (node (lf 99516339658901) (lf 1531963) (lf 123709890863261) (lf 3547567)) (node (lf 121508719763613) (lf 99135754527527676485877768) (lf 132506789404873) (lf 3539313)) (node (lf 1400875) (lf 53331750412305) (lf 1666395090623021106) (lf 102266258800686))) (node (node (lf 918828891648401546) (lf 4094074931) (lf 136903761928345) (lf 3260675)) (node (lf 12282159239) (lf 33539064438813) (lf 53332287299617) (lf 3539279)) (node (lf 10805813393) (lf 58829979639883) (lf 130307900137643) (lf 3187075)) (node (lf 129204361715851) (lf 132506252353741) (lf 13724936103172250435636) (lf 113262180548666))) (node (node (lf 927837190414745734) (lf 34638441930775) (lf 990912328639266970) (lf 3178789)) (node (lf 7969822190145161576584) (lf 4228341815) (lf 194620672491619) (lf 3375457)) (node (lf 30239724216359) (lf 1053962173398212746) (lf 139104127639757) (lf 95667175669776)) (node (lf 15906349229) (lf 7718199315) (lf 136355684073654) (lf 2031736)))) (node (node (node (node (lf 4764917767) (lf 136354475212896) (lf 4764917767) (lf 4764917767)) (lf 132503030849681) (lf 14832803989) (lf 68726792364093)) (node (lf 12013723795) (lf 101717107974297) (lf 123709890978005) (lf 3424567)) (node (lf 12550627467) (lf 113812943986823) (lf 1908841) (lf 3441003)) (node (lf 7046897705) (lf 14027448523) (lf 132506789224625) (lf 126454038577176))) (node (node (lf 1155211) (lf 11289668611578937106450) (lf 5973286937) (lf 1056831)) (node (lf 954862087519273109) (lf 11584834534455803985946) (lf 8265136760400524181660) (lf 3293509)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 132506789159081) (lf 3473779)) (node (lf 32438747488267) (lf 62127843418129) (lf 16309313715) (lf 131953073193006))) (node (node (lf 13892722827) (lf 12416622771) (lf 51133398278219) (lf 3416479)) (node (lf 31337759301641) (lf 68723570745373) (lf 106390194929471084095471648) (lf 3424599)) (node (lf 15100813457) (lf 12175328513094859710474) (lf 129758144315562) (lf 3416479)) (node (lf 1053944578930204810) (lf 123709085524113) (lf 139104933028053) (lf 128655343566906))) (node (node (lf 10035389090458612408332) (lf 11437260579666835947542) (lf 120410617757850) (lf 3309861)) (node (lf 50029725442067) (lf 630857) (lf 16242229475) (lf 3514795)) (node (lf 56628003266567) (lf 6241787981) (lf 132507057627309) (lf 113259361976336)) (node (lf 1360113478899417126) (lf 133605361344659) (lf 70926621024345) (lf 126457662455886)))) (node (node (node (node (lf 1630343) (lf 133056342933606) (lf 1630343) (lf 1630343)) (lf 1080961229026328744) (lf 5570617367) (lf 14020102025498287898684)) (node (lf 14161436819) (lf 136901614297241) (lf 139103053766869) (lf 3359035)) (node (lf 120409073868939) (lf 126457663250566) (lf 66527500755017) (lf 3309933)) (node (lf 15637749927) (lf 1712209) (lf 132506722107568) (lf 102265050841116))) (node (node (lf 11476885643) (lf 102816619585683) (lf 66526963769369) (lf 8658067569)) (node (lf 3691192343) (lf 103916399583387) (lf 794719) (lf 3162443)) (node (lf 10738679958) (lf 14564270217) (lf 1925227) (lf 3277173)) (node (lf 10994520702001000833034) (lf 62128917192721) (lf 66528306159701) (lf 1490998))) (node (node (lf 13892968593) (lf 12416622741) (lf 12765570287955625000986) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 103916399599773) (lf 123709890896033) (lf 3359067)) (node (lf 1008894837687255184) (lf 129207314784459) (lf 68726792478765) (lf 3383707)) (node (lf 7315365933) (lf 8855378520966094717072) (lf 1117027414004367540) (lf 138550948364346))) (node (node (lf 97317584773261) (lf 12416639143) (lf 68725987057755) (lf 3244331)) (node (lf 50031738707987) (lf 1745097) (lf 57731273482279) (lf 3342691)) (node (lf 127005338443943) (lf 15906480331) (lf 1974385) (lf 128652524994576)) (node (lf 11879702699) (lf 1744981) (lf 13872528070709319761976) (lf 136353267253326)))) (node (node (node (node (lf 110511187370119) (lf 138554169589866) (lf 110511187370119) (lf 110511187370119)) (lf 1466419) (lf 1540282755110715414) (lf 139104127525053)) (node (lf 86321931657363) (lf 1116994424628740264) (lf 139103053766813) (lf 3522875)) (node (lf 51129237069837) (lf 4899528713) (lf 13282160193960348811304) (lf 3408241)) (node (lf 12416524425) (lf 53331750412361) (lf 64329148424243) (lf 123155772080156))) (node (node (lf 24740957921293) (lf 1089973376620331187) (lf 136903762026649) (lf 8657969249)) (node (lf 100615582834835) (lf 102816283967642) (lf 778319) (lf 3408207)) (node (lf 53328528777233) (lf 50033081294923) (lf 1630362445917470762) (lf 3408249)) (node (lf 102815948431499) (lf 132505178595529) (lf 68727597867093) (lf 126456051843126))) (node (node (lf 1433735) (lf 16443154581) (lf 121510733439131) (lf 3244315)) (node (lf 6789122479188201341064) (lf 139100905906333) (lf 123709823778976) (lf 3490139)) (node (lf 1482921) (lf 129207314768011) (lf 13429788191944845393964) (lf 3506559)) (node (lf 12685025453) (lf 63228026200147) (lf 2039991) (lf 1884262))) (node (node (lf 3422740499) (lf 1515577) (lf 51133398229021) (lf 3457327)) (node (lf 10537361547) (lf 5302198343) (lf 1612345848116068390) (lf 3457383)) (node (lf 127005338427527) (lf 15906611405) (lf 13577380161132188991568) (lf 138548129792016)) (node (lf 1450033) (lf 14564368595) (lf 16712016057) (lf 128657491050586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20a63b682050f51 0x161a415c32f05f5 0x1d5c37c482d9052 0x20c63a18740905f) (w 0x20ce3a087430e41 0x1d5c33c48358b0e 0x20e63a186ea906f 0x20f6268883b8e82)) (q (w 0x14442f8483f8bea 0x210e3af86329083 0x1d5431948458caa 0x212639e88478cb2) (w 0x1b9a425c7570e79 0x1d5c3aa484d8eae 0x1344427c6330dce 0x13ec417873c90a3))) (q (q (w 0x1a5a429c5111082 0x1b9433748558eae 0x215e179815b0d5e 0x1bfa42cc8490be9) (w 0x2176280885b8ca6 0x1a2a42fc8491081 0xd64232484b9096 0x4c01a800890c3)) (q (w 0x21961b9882a90c7 0x1d54433c7570e39 0x1444319858710d3 0x21b60b681ec90d7) (w 0x1d8241ac8351081 0x1ea2437c6330cae 0xfbc1b2487185d2 0x144441648738012)))) (q (q (q (w 0x21d60d881f0905b 0x4e443bc42b09a1 0x21ee11d800890f3 0x1602342c7470d09) (w 0x153a43ec5f71066 0x774311487f806a 0x5443ee488183b6 0x1f7424987e89107)) (q (w 0x15842c848858fb6 0x137c1ff8864910f 0x2196235846909ba 0xbcc371873b0d59) (w 0x15842a5448d891a 0x222622184e08dc7 0x222e3f482db0f89 0x22363a6874f0dd1))) (q (q (w 0xaea447c3c109c1 0x19643a5489185b6 0x225637786ec9127 0x138244bc7230d85) (w 0x1bbc3624899879a 0x1a3a340c6810d8b 0x1d5c36b468f8ca2 0x1a7244ec6e71137)) (q (w 0x1d3c34c469d8caa 0x1a7634e86de913f 0x22863e582db1021 0x220c451c6390fd1) (w 0x229644d874a9107 0x3f4453c0ff0011 0x22ae1de82fa9153 0x137427084a50942))))) (q (q (q (q (w 0x22ae24888aa915b 0x137a3adc75b0c65 0x10f417d84a50772 0x1a52457c8ad0886) (w 0x128417d486f90de 0xd6c3ec48b1894a 0x1eac03287ea9167 0x2402d87ea8f57)) (q (w 0x22de329867e916b 0x1f7245cc05b0011 0xee417d48bb896e 0x2245fc7d9117b) (w 0x230e08688c18222 0x1a4a345c7570d15 0x1d0c36746558caa 0x1b2e3ab86ca918b))) (q (q (w 0x195c39348c78e7a 0x1c8c3ae48c98b0e 0x7cc33fc6330cfe 0x233632b86829197) (w 0x1b02467c6d503e6 0xe2c20e88d1918a 0x235624d82fa91a7 0x235e3de842b0f85)) (q (w 0x1d3246cc6cb0dcd 0x123c17d48db8e9e 0x237e35482f291bb 0x19360ad864d0ce1) (w 0xbac338c0590f51 0x4da470c7b70012 0x239608588e3817a 0x22470c7c511c2)))) (q (q (q (w 0x22473c7c511ca 0x23ae08788e98216 0x1f62476c1c503f9 0xbac3d448ef9172) (w 0x1f643db806511e3 0x23d60e2854e91e7 0x133a449c8930d79 0x1d5c35e48f7896e)) (q (w 0xe2c47dc6e711f3 0x23fe1e688b091fb 0x1b3436cc74f0db1 0x1f9a481c4571203) (w 0x1bf427f49058c6a 0x242631d87e6920f 0xbec45883c709bd 0x241a485c7e90fc6))) (q (q (w 0x18f43f349078ca2 0x216c368490d8fba 0x1b02488c4ff121f 0xf8c3fe49138e86) (w 0x1f9248bc817122b 0x13fa48cc7db07c6 0x12ec3ed491b8a22 0x12fc477810d123b)) (q (w 0x103c09280ac923f 0x234c3ec4125810e 0x2486272880891a7 0x16542c983310a69) (w 0x1d7e377875e9247 0x249619783350b2d 0x1e7c40884810ff5 0xefc293833a924f)))))) (q (q (q (q (q (w 0x76c0f3854e9253 0x24b641985f69257 0xa86151815f0541 0xae415e80930481) (w 0x24be3a1872c8547 0x1d5c39449318d36 0x164c1bd85728e53 0x24ce0d087578b2e)) (q (w 0xbd41bd85350b2d 0x24cc49ac9230ae6 0x24de0a281369267 0xa7a49cc25505c9) (w 0xd8a49dc15d02c2 0x24f6234846f06ea 0x8dc15d493f80ca 0x250e0cc82149283))) (q (q (w 0x1ff24a2c0610011 0x17da4a3c7bb02da 0x19443a849498e7a 0x15ca328c7410c2a) (w 0x1d062cb85930776 0x252e12782550575 0x7324a6c8db0e7d 0xaec15f894f83b6)) (q (w 0x16c03088eb12a3 0xafc019894e92a7 0x1d1c320494f8576 0x56c000866712ab) (w 0x25660d581b312af 0x1caa4adc5b70be9 0x7fc2ca495d8e9e 0x25860d881f492bf)))) (q (q (q (w 0x1bea4b1c23712a5 0x224b2c72b0e9e 0xcdc0124967821a 0x25ae2da87e892d3) (w 0x190632186410001 0x190e06380c50011 0x169238fc8db0e3d 0x1d3c33d496d8b6a)) (q (w 0x25c620084b292df 0x11a24b9c1b10f89 0x94412049758226 0x25e60b6827092ef) (w 0x7d24bdc3bf05f5 0x195c34f497d82da 0x1a7e2da86148caf 0x18c43d5897d0ff9))) (q (q (w 0x26060b6850092ff 0x1a4242ac8550e95 0xe42a846538ca6 0xcc41ea4983806e) (w 0x15424c2c5930b2a 0x25224c3c033006a 0x8142c349498a22 0x15842a64989876e)) (q (w 0x161c43386bc9317 0x219e2d986208d7b 0x18924c6c2d502c5 0x161a4c7c5b30582) (w 0x1584310492d925a 0x1ef42ef880e9323 0x265602f80089327 0x265e2ee85db09dd))))) (q (q (q (q (w 0x178c4ccc5e509dd 0x267615d81ca9337 0x119446ac49711a9 0x25f6318897c933f) (w 0x175a4d0c091026d 0x25bc39549a38812 0x269616c81628e57 0x154c43349a785aa)) (q (w 0x45423449a98b42 0x26b639187109357 0x26be313825d0c41 0x175a329c6530dfd) (w 0x1bfe313862104ba 0x15024d8c2290559 0x1d3c38649b38362 0xfca4dbc68d136b))) (q (q (w 0x13b42d849b98806 0x16342b849bb8bc2 0x26fe05e8008937b 0x1d0c38749c18182) (w 0x1cb62d0853d0e5a 0xaaa4e1c3370349 0x149c2c849c58cae 0x27260b2850c938f)) (q (w 0x149c01181950a19 0x25bc38641959252 0x18c42a181f11253 0x272e08982be92df) (w 0x1b224e6c40d0c4d 0x13ea364c6a90e8e 0x1d1c35b49cf8a1e 0x27460a687868d6f)))) (q (q (q (w 0x2dc05888bb026e 0x274e318868d04de 0x12fc3ec8061123d 0x22aa4e9c9d313ab) (w 0xf0426d48ab891e 0x22ea4ecc49313af 0xd6423749db93a2 0x194048895313bb)) (q (w 0x44c09b80130192 0x22e24efc78b0f0a 0x278609b8013017a 0x2784088810d1289) (w 0x239403088b493c3 0x276c4ef89e10f92 0x17da45ac4bb097e 0x10c41e085970a1e))) (q (q (w 0x8140ff88031002 0x25fc3b881f10bba 0x22ec318862d0f56 0x1cfc33d84bb097e) (w 0x14343e647ab80aa 0x13c417d816d066a 0xe4c4a784e10f4e 0xd642478491071e)) (q (w 0x2443d5846908de 0x4dc00980c900ca 0x9c40b280cb1176 0x18c413088b5016e) (w 0x259c3d540c98d1a 0x166c064803100c2 0x274c10f8229116a 0x44c3e240c984c2))))))) (q (q (q (q (q (q (w 0x14141ca47a78fb6 0x1f7c3f183c10b2e 0x7fc414895106b2 0x1ea40b687c503e2) (w 0x1e9c032805b0f56 0x2dc13880c9029e 0x12ec45d8631116a 0x87c130868d0cf6)) (q (w 0x1e2064c9d30452 0x3243ec4505866e 0x165c3f140c9897e 0x17dc3d3c2050a1e) (w 0x1db43d4843103e2 0x53c03287e70f0e 0x18b43db85df029a 0x1cfc33d88bb0c62))) (q (q (w 0x22d603287a88f57 0x19ec31881ff03e2 0x185a064c0c90f56 0x11c444282cb0aaa) (w 0x25446047ab8c5a 0x1542460c46508d6 0x25c27782e5133a 0x11bc1f7815d02be)) (q (w 0x16c48f88ef0306 0x124c17d830d00ca 0x230424a848f0922 0x1f641ac88bb0032) (w 0x253e25d87db097e 0xef41dc88dd1181 0xd644a7839500c2 0x1f6c25f87d91176)))) (q (q (q (w 0xef41ca48dd8976 0x2304247849105f6 0x1f6c25f87d91176 0x12fc3ec80610976) (w 0x15542c887e2929f 0x214c3f149678aa6 0x1d0427285b50862 0x5740c887e50fce)) (q (w 0x61c0c183ef0bbe 0x1f84316806511de 0x221423782fd11ba 0x1f7c1968493096e) (w 0x13840a68787061a 0x124417d83bd0656 0x64461846b091e 0x1f6425d87db129e))) (q (q (w 0x58a00cc8bb097e 0x1d06310862704ba 0x1f12429c2890fcd 0x184c0d882c10546) (w 0x18b42da85550a82 0x268c310494f8fca 0x253c44287e909b6 0x1964327874b0e1a)) (q (w 0x20a40f986790cf6 0x7342cb87e30ae2 0x5740af81910fce 0x60428385e10bba) (w 0x22ec0b28631030e 0xcf446e87e1096e 0x12ec3ed835306b6 0x22d402a806100ca))))) (q (q (q (q (w 0x6425f87d9071e 0x25bc10287e2830f 0x6440cb81b10b2e 0x1f7c0c187c509ca) (w 0x178c2f289630fca 0xcf446e87e1030e 0x23bc1c788b500ca 0x1543b6801900c2)) (q (w 0x161200cc4bf0fb2 0x57417241878aaa 0x1d0e3a186fc91bb 0x22fe3ec83bd117d) (w 0xbea4a7c49108d5 0xb2c3cc496f8922 0x267620382fa92ff 0x23ba4e9c49108c9))) (q (q (w 0x14d2477c7d900c2 0x276e2c88595033a 0xb824efc40905f5 0x52426f49e183be) (w 0x279622082fa93c7 0x154c4af49e787fe 0x1eac30b81f10fc6 0x1964327874b0cf6)) (q (w 0x18c431686970d32 0x221416581b108e2 0x1f9411487b68d2f 0x97c12b89bb04fa) (w 0xaac10f8099015e 0x18c40d882cb0d2e 0x1e6444287e10032 0x1a5e2ee87e684bf)))) (q (q (q (w 0x3244be82890fbe 0x1eae45a838f0cf6 0x15543ef81950fc5 0x1c342a1854109ca) (w 0xe4c19e87ab0c9e 0x6563c3806100aa 0x155430b871f0b01 0xcec3f1850f1052)) (q (w 0x77c0f380230b2a 0xaf416082e502ba 0x1f942788195034e 0x254443d82350f6e) (w 0x53412f87c512c6 0xe3c01a862d09c2 0x125423883590fc2 0x1304226888508c2))) (q (q (w 0x22d424782fb0926 0x23bc030805500ca 0xe4c48e835308ba 0x135409b41958706) (w 0x65648e8461032a 0x9fc386874f0191 0x179c272827d0a86 0xbec19a850d0fbe)) (q (w 0xfb44f387e509e2 0x642348873012e 0x1f841c98035067a 0xe0c477806106b2) (w 0x24741a984db0262 0x3261c7819509be 0x1f1415f809708d1 0x4c406481a70362)))))) (q (q (q (q (q (w 0x65426f88b511de 0xe0c48e83590fc2 0xa92064c8bb071e 0xafc3e2419582ba) (w 0x1f6212fc21f0452 0x23ba064c0c9097e 0x1f641ca88bf07da 0x22ec06484bf08ca)) (q (w 0x1c7e45f83948e1b 0x1c7a386c70d1239 0x12ec3ec87db091e 0x32438688bb097e) (w 0x1c7e247896e8e1b 0x7cc27f81ff0f4d 0x19e631886790df2 0xb0416582bb0f89))) (q (q (w 0x1f842aa87e28df3 0x1e9e2a9854b0b22 0x16d43d5c4310be9 0x9f43f3827f10e7) (w 0x1cfc0b687b70bbe 0x1d3432c864f0cf2 0x1be43d386170e96 0xcb418687df09de)) (q (w 0xfbc04b82fb0fca 0x123c24887990f0e 0x22140a4814d08de 0x247c25d81370fb6) (w 0x15447787a90eda 0xbf400c862d00ca 0x1f6400b84710982 0x6638680c9097e)))) (q (q (q (w 0x12ec3ed80171181 0x6638680c90032 0x11ac04a84bf11dd 0x32648e80c908ca) (w 0x86610d815d0431 0x1f6c25e83910fb1 0x3241bc82fb091e 0x22ec38680190652)) (q (w 0x1f7c27287e08033 0x86e4d4853c8193 0xe4627f865304e1 0x1502327c1330031) (w 0x6c43a98653935a 0x254c37c87c50c2e 0x19445a8863011e 0x193c270833512ce))) (q (q (w 0x1f8419e80190c5a 0x12dc442847106b2 0xd4c24782fb117e 0x12543cc84bf0fb2) (w 0x1f6c4ea84691176 0x79c2b8448f8976 0x23ba316c6210c4a 0x64247864f8122)) (q (w 0x193c00c448f897e 0x6409a846f097e 0x6624784bb0fb6 0x1a0a09ac3bd1179) (w 0x1d2c30b448f9192 0x2554354464f8cb2 0x6c32cc2f30002 0x36404e809b003a))))) (q (q (q (q (w 0x255a00dc13b01ae 0xbea04dc221044e 0xde426e409d879a 0x8e415f40d789c2) (w 0x137c19784dc81b3 0x19e620486208473 0x1a0e30e825d05c9 0x1c92354c3b709a1)) (q (w 0x53447246f98dde 0x1d4e1ac83948e1b 0x11a23d3c4930c49 0x2162431c46f06ea) (w 0x213c26648bb8b6a 0x230636c8758917b 0x11dc464c63308aa 0x196248ec4b50c72))) (q (q (w 0x188219fc33f0692 0xe41b1491f83ce 0x15ca4a9c46908ca 0x44c15d495586fe) (w 0x115432786d692bf 0x143c2d985f08c9f 0xe2447d84c88daf 0x155429e4967874a)) (q (w 0x26a6292859692fb 0x26ee20e88d909a1 0x27561f283db0cb1 0x279e221843d05f5) (w 0x2724f2c43b13c9 0x78c4aa409d878e 0x1b724f4c5970b22 0x150c22a87110e46)))) (q (q (q (w 0x10dc41e85f68e23 0x44013483d8a22 0x1d64319402780f2 0x115c44e84cc80f3) (w 0x168437787308eb3 0x211436f49eb8dbe 0x27b62b3854a908b 0x1be437649ef86aa)) (q (w 0x1be6437826e8ddb 0x9bc32ac6550da5 0x1d763ae863290df 0x1332361c6c30e46) (w 0x1342367c6cf1072 0x1d7c3694723873e 0x121c45e475f8c66 0x27c60ee81ca9073))) (q (q (w 0x1d343a7c74f00f1 0x27ce23b88bc8e9b 0x692358c6b105e5 0x7742a849f58542) (w 0x213426449f78aea 0x1bbc36947558eaa 0xac432b87608da7 0x1a9c34a484d8c66)) (q (w 0x2dc14486f88d2b 0x27ee00b839493f3 0x27ea4fec2cb0559 0x27ec18a49ff8782) (w 0x22742674a01872a 0xdfc1bd84da9407 0x21a64348632940b 0x106a503c51109f5)))))))) (q (q (q (q (q (q (q (w 0xbca504c6eb118a 0x1d3c34c46ad8d5a 0x18823a7c2af0d33 0xd545004a0b8b92) (w 0x283e17d8135141b 0xbca4e9c35713a5 0x62c29146af8d5e 0x18ca508c4fb0a02)) (q (w 0x23ec26747558eaa 0xf6c19f4a138712 0x1b2417943e587ca 0x23f647e84d08d93) (w 0x11ba36fc6ef0dbd 0x1a6415646ef822e 0x152c01d83608d33 0x244c37e4a158a9a))) (q (q (w 0x172c25086208dfb 0x213e42784ce9227 0x230631988c108ad 0x285e26f840709c1) (w 0x188250cc08f026d 0xc0c1c34a1b9162 0x287e2928590943b 0x1aa2420c63b1081)) (q (w 0x18fc4b346a98c7e 0x21e625b887892cf 0x27ca4ddc4b71375 0x12d43ac49f3896a) (w 0x20f631e883c8eb3 0x2469c01911a5 0x192c00046498c92 0x191632280008c97)))) (q (q (q (w 0x56a000c6470001 0x19a40ad46478cce 0x19a6335815a8ccf 0x56a335c66d02b5) (w 0x1a8c176415b8cde 0xbce35582f285db 0x18ca193c6b5064d 0x1a9c32d46338ec2)) (q (w 0x1976353865c8cb7 0x1aca336c7470de5 0x1d2433a466f8e8e 0x199e3a486668ceb) (w 0x1912179c74905e5 0x1cec33446458e76 0x1a8e39d86ac8cd3 0x2353c71b0e0d))) (q (q (w 0x1c6c33540018e36 0x199637286648cd7 0x1aba324c6e50c91 0x1a9434446ab8dca) (w 0x192e352864a8d13 0x259a352c37b1379 0x18f443c46ad8972 0x1ace31d882c8d5f)) (q (w 0x258a35ac63913e5 0x243c27d46e580ca 0x1c1e077833e8de7 0x1afa38dc3471439) (w 0x3d44fe473b8db2 0x1d261bf85948e8f 0x1d8628b851910ad 0x2542416c1db05c9))))) (q (q (q (q (w 0x161243cc007012a 0x534225490f90d2 0x259e1a98a0092c7 0x276a4dec8d10719) (w 0x240422d49f38ad6 0x287601a836493fb 0x78c2b94a21872a 0x1162511c5910b2e)) (q (w 0x120407a8617114a 0xbfc32c4a258596 0x21a42bf4a27860a 0x21412d80aa9453) (w 0x2ae09b8129025a 0xe22096c64b0ded 0x54c26f46c38d86 0x732515c4a70792))) (q (q (w 0x1cec22d4a2d8066 0x28c60028118945f 0x243a519c52513d1 0x77c10a490f8aaa) (w 0x16442ca86270a52 0xf642344a358ad6 0x24bc3604a3781d6 0xe2a51dc5a11473)) (q (w 0x1cec22a4a3d860e 0x1bee46d86fa947f 0x106a452c8a508ad 0x115a520c4571202) (w 0x1c02521c7310dbe 0xc0c27d84550dbe 0x229430a4a45868e 0x1842452c2cb01ea)))) (q (q (q (w 0x236c22a85a10a72 0x292650e8a00948f 0x18543a3859f08ad 0x293620186249497) (w 0x15d2527c2db0c49 0x27dc2a54a5183ba 0x294e05b841a93ef 0x17d252ac0150011)) (q (w 0xbfc19f46518ca2 0x1c2252cc30514af 0x192c3854a5b8d56 0x297e4ae85a094bb) (w 0x2852530c8d10831 0x1aac38b4a638ac2 0x139a2aec1d70aba 0x26b4368412d825a))) (q (q (w 0xc0c27284190a7a 0x11aa38bc3e3068e 0x27ec0044a658226 0x392533c4630062) (w 0x12044524a69804a 0x156c2ac8856914b 0x29ae2e7862c8ab7 0x27da536c5cf0c41)) (q (w 0x3d452549f786b2 0x9743134a4b8902 0x29c649786da94df 0x16424f5c9eb08a9) (w 0xd1c4644a738a1e 0x29d61ba854a9193 0x1d5253bc3050cb1 0x63c28f4755874a)))))) (q (q (q (q (q (w 0x12ac25682fa8a3f 0x19e253dc62714f3 0x29f637f8679880e 0x164253fc5550c21) (w 0x164a540c32d0652 0x1712541c5950662 0x17162f885f70496 0x2a162b0856b12a5)) (q (w 0xdae1b7836b070d 0x106420e808107d1 0x2a1e1bb836287d3 0x17d2544c10308d1) (w 0x8ba28fc5f10a3e 0xd5c2a54a8b84ca 0x19343854a8d8ac6 0x185444684cc951f))) (q (q (w 0x29fe2da8a7e9523 0x2a4e08b835f08d5 0x2a5615f82d90399 0x13ea504ca090999) (w 0xe5c2c84a7394e6 0x2a664bb82bc952f 0xcd44434a9b857e 0x87c1374a9d865e)) (q (w 0x41c15e4a9f8d2a 0xfca551c1c91543 0x274c552c46b012a 0x274e17c849106ae) (w 0x1062553c09d09bd 0x25c43c4aa98606 0x15fa555c3f310f3 0x149c51145598ab2)))) (q (q (q (w 0xd8c2354aad85ea 0xfcc0038095155f 0x149c2774ab192a6 0x2ace2b08887142a) (w 0x39c07480850159 0x127424c82fa956b 0x15441bf8a50893b 0x19dc0dc4a518a96)) (q (w 0x296c29041b98cd2 0x19de2b586208cd3 0x11ac1ec833d0435 0x158c2a5421b88d2) (w 0x2ae629582fa956f 0x2aee24184230991 0x10fe223843f05f5 0x20ae20383791055))) (q (q (w 0x58a55ec5630b21 0x2a942324abf8332 0x27b61ab89ec954b 0x2b062b482d90c4d) (w 0x2b0e2e882d50c49 0x1682562c3030715 0x1762563c75b125e 0xb7c3134ac984ba)) (q (w 0x2b360ec82149597 0x1162567c09d110d 0x165a568c4cd113a 0xf8c5544ad3872e) (w 0x2af604e8abc9553 0x2aa256ac0eb026d 0x8442cc475f8ebe 0xdfc1bb846495af))))) (q (q (q (q (w 0x2b6e1bc82fa95b3 0x282a56ec56d0c45 0x235456fc2fb0ad6 0xb2c5254ae187d6) (w 0xe541958a009497 0x2b961a98aa495c7 0xd3a573c25505c1 0x171a1a7c8df0d6e)) (q (w 0x1ade2d085a70492 0x2ba6206840310c1 0xbea529c42d14a5 0x29b417d4a6b94d6) (w 0x4fc2674a6d91aa 0x16cc3024aeb876e 0x16f411185a295db 0x1064007830a95df))) (q (q (w 0x159c37f430b8836 0xcc2a84af185f6 0xe521aec35d15e7 0xd5455b4af5861a) (w 0x11ac04a8a66956f 0x1332430c35910c2 0xbdc257483b9076 0x2bde2cf826e94cf)) (q (w 0x170e35587390b85 0x170a57cc3751339 0xe522e1c24d07f6 0x170c3084afb865a) (w 0xddc2c845c38c2e 0x25ee1dd897a95fb 0xbec1df852b1445 0x283617a8a0c95ff)))) (q (q (q (w 0x158454e867905f5 0xbd417c84489603 0x288e57e8a228893 0x17da581c23b057d) (w 0x1aac39c48499092 0x2c1e1f68468960b 0x2620dac1b50a85 0x15ac37f4b0981fa)) (q (w 0x6440c04b0b85f2 0x1aa437685868303 0xf8c20d46ed876e 0x2c3e1f18418961b) (w 0xaea588c5110b0d 0x31409b4b1390f6 0x25264238948962b 0x2c5e22a8901083d))) (q (q (w 0x2b9234ec69d055d 0x12445524ae58922 0x22c45784b1993ca 0xcac54e8a2095e3) (w 0x1a243584b1b85ea 0x22c2124c249045e 0x1a2627084df0882 0x2c761a38a3f0e35)) (q (w 0x1c4a58fc5890c41 0x297c3664b218d8a 0xbec1bf859094bf 0x164430086209647) (w 0xffc4a94b258ad6 0x25c1f94b2785f6 0x2cae1dc89e49653 0x2a4239cc6490e71))))))) (q (q (q (q (q (q (w 0x144441a4b2d890e 0xf84131822e906b 0x1a1427385a10b46 0x156c32686470dee) (w 0x18bc2da8650845f 0x17042df855a84c7 0x147428d822e87c3 0x210416782cd0596)) (q (w 0x29fc30885f50be2 0x1ca431785b50c2a 0x20c437488db0dce 0xa342fb422f8dd6) (w 0x115a146c62f0a3a 0x70c15e42cd81ea 0x146e07e8008859f 0xafa0f7c16503dd))) (q (q (w 0x72415f451d838a 0x129c25182fa8ab7 0x1a16089846e8ca3 0x2cbe15e8251057d) (w 0x602598c4a10c4d 0x1d620c0c01503f2 0x141c0fe475988f2 0x2cce0e282bc8a0f)) (q (w 0x240a59ac2510c49 0x25ba481cb0f07c6 0x254232496f880e 0x2af44f24b3788d6) (w 0x16c42f34abd8876 0x227422a4b3989da 0x2cee23c889d899a 0x26f618189bd1551)))) (q (q (q (w 0x27f61f189fd1551 0x240622d89010831 0x15442a6837706c1 0x171658285c4967b) (w 0xaea582c20f1249 0x78c3134b3f8476 0x65c0c24b4183be 0x2d0e2f68610832f)) (q (w 0x2d1615e80930571 0x11a5a3c1df0b29 0x11e094812b03ca 0x175a0f2c9970a99) (w 0x29ca5a4c5ab0806 0x23542344a7390b6 0x2d360f080429697 0x16825a7c3bf0729))) (q (q (w 0x4c0044b5192ca 0x82c4914b53811e 0x23340f84b5582ba 0x123e24781f296af) (w 0xb925acc37307a9 0x23c0044b5b84a2 0x11ac2008ada96bb 0x155c3094adb88de)) (q (w 0x2d860e18a9a96bf 0x7ca5b1c0e502ad 0x27c42a54b6582da 0x24a42a049f18aa2) (w 0x2da64d6854296cf 0x5a60b7816912ad 0x153a5b5c2290b49 0x13f25b6c33d0aa6))))) (q (q (q (q (w 0x25742d24b6f8a1e 0x2dce46681ec96e3 0x2b225bac22904d9 0x79c2ba4ac98c3a) (w 0x2de60cd80e496ef 0x11aa5bdc5b50c21 0xaea5bec103093e 0x10042354a95952a)) (q (w 0x184a377c6ef07e6 0x10041f9494d929a 0x125c5268b4a96ff 0xb141554a4d85ee) (w 0x4d25c0c2e70442 0x4d626e84e10946 0x14fa5c1c0c10011 0xc525c2c1b109ca))) (q (q (w 0xfc4ab4315865a 0x14ac2c8403d807a 0x15341bb8550807f 0x2e261d48586970f) (w 0x1eda33fc67f03e9 0x1ad43ed48f191e2 0x253e1ab894e9717 0x15325c6c101026d)) (q (w 0xe941c44b8f8aca 0x2e4e1d287d89723 0x2ddc15e4b958afe 0x18ca5bbcb870a9a) (w 0x23e41c549c5938a 0x11625ccc303172f 0x18c431784791406 0x238e08688e29407)))) (q (q (q (w 0x29560fe803114a9 0x29525cdc10f0579 0x6ec5cec2bd168a 0x117c20083f4973f) (w 0x188c20685d687eb 0xae25d0c62708bf 0x25342f94ba384ea 0x6ec0b1494d8c5e)) (q (w 0x1554288894c974b 0x253449187e2929b 0x1f7c2f187e50b6a 0x79c0ef87e70582) (w 0x95413f829302c6 0x70c02f88e6929b 0xb8c0a28ba783fa 0xb9c0cc819305ca))) (q (q (w 0x23c43db829f1276 0xb8e12a8607129a 0x24ee02f818503f9 0x23c40b181db03be) (w 0x95417182970536 0x17c5a2800885c7 0x23c45d2894d80b2 0x2ea63db82e70f8a)) (q (w 0x121c2678b990dcd 0x2e9c09c81450f32 0x1db438687dd074e 0x17c02988f30012) (w 0x18c431781fd0386 0x1edc17387c511e2 0x280a5d3c7df0332 0x2652501c347074e)))))) (q (q (q (q (q (w 0x2eb64788bab80b2 0x93c5d6810b0575 0xb9c3e28ba71752 0x98a5d3c2e30f6e) (w 0x1f7416584870856 0x5140a68ba98f32 0x1f142f181370fca 0x30c171827f1282)) (q (w 0x2ebe5d382970fce 0x1f941f185b51149 0x1f143cc87db0bc6 0x2ebc08580fd021a) (w 0xa5c3f386310c5e 0x2eac3d44baf974e 0x2ece3e282e91763 0xf8c2408a430b41))) (q (q (w 0x44c08087db0f32 0x290e31880eb1766 0x5140a68ba90f89 0x139452181370576) (w 0x30c2f187e50b6a 0xa5c3f38baf04ea 0xb8c3ef827f174e 0x23c402f818485c7)) (q (w 0x280a521c2e30326 0x1e643b687dd01ea 0x4e40a2814b029a 0x20ee41d85f49407) (w 0x9de17182771485 0x1db409f83a71425 0xaf416b80530f32 0xb9c3e28ba511d6)))) (q (q (q (w 0x23c43db816302fe 0x18c431782970532 0x25c23742e38326 0xe9c1a38a129487) (w 0x23ca509c6310c5e 0x17843f24ba78bca 0x2ebe43887c49753 0xafc15d81bb1271)) (q (w 0xfca49ccbab012e 0x24e447888790bc6 0x24e6237846b0802 0xb9c5d9c5e50f6d) (w 0x2ed449c87c4976b 0x284c1c487db067a 0x133c37388f90262 0x1f742438ba7074e))) (q (q (w 0x52c0a687990eda 0x18c43178139028a 0x24e613b85370c0e 0x23825d3c5e504ed) (w 0x2e9c5dbc8f100be 0x9de13b8bb51272 0x9d42a681e70571 0x1f140b181c11336)) (q (w 0x23c4174828f0526 0x9dc3f082758f52 0x1f6c0a688e29273 0x2e9e24384810fba) (w 0x17845dcc3030fbd 0x154c47a87c49777 0x16d434f86110596 0xe2c19e8bbb0fca))))) (q (q (q (q (w 0x1ba447c88db0712 0x2e9c1d384cf0dce 0x5140a687990fba 0x18c431781370272) (w 0x1f645d582770fc2 0x24e4029876d00ca 0x2e9c1718184977b 0x24ac3cc81fd067a)) (q (w 0x2d143ee82d703be 0xb9c0de87c50e1a 0xa6414d87b702c6 0x1f645de87e7052e) (w 0x24e4032805f1756 0x1eda171c2770fc2 0x1f140b182e7051e 0x2ef615c87c4974f))) (q (q (w 0x2e9e0e281bd174d 0x22925dfc99b1679 0x2e9c5df48a587c6 0x239c17387b70526) (w 0x1645d58131021a 0x24e4171806500be 0x2eb213bc2770fc2 0x9de13b80c3017a)) (q (w 0x1532171c2550571 0x58c5d385691336 0x9dc3f4828f0526 0x6640c981fc9273) (w 0x95416c8163174f 0xb9c3e281c5168a 0x1fa45d589390f6e 0x117c560493984ee)))) (q (q (q (w 0x9d222fc2d90ad2 0x178c2eb42759272 0xa5c3138623081a 0x58c13b87e905b2) (w 0x2e8a49cc28f0526 0x1fa416c893903ba 0xa3c149816304ee 0x20be41784fc9273)) (q (w 0x2c541c680eb145d 0x18c4501834707c6 0xe9c21588fc9407 0x238c09c814d0fba) (w 0x1f7c1818a030fb6 0x1db42f185e50fca 0x2eac03280530fb2 0x9d43f086310c5e))) (q (q (w 0xba43d482970fce 0x23ca14bc9390f8a 0xb6415142e99426 0x1f7423c82e89273) (w 0x52c0a687990eda 0x9d43f08139028a 0xb9c5db42e9852e 0x17c4754a038f6e)) (q (w 0xa5c1748a02945f 0x8ec5d542e98fb6 0xfbc06e80989407 0x17c5d588e1017a) (w 0xba408988f11406 0xa5c3db82e70f8a 0xc0c28687de81bb 0x1b9c47c838b05fa))))))))) (q (q (q (q (q (q (q (q (w 0x1f741d3842b09a2 0x1c343b687e70272 0xa6c0d0819311c2 0x17c5d5805311e6) (w 0x18bc12a82d902c6 0x23c413b87e90c62 0xa5c3db82e70f8a 0x9de13a80dd09e2)) (q (w 0x93c1208097127d 0x9dc15e82bb0386 0x1f14174811301ba 0xa5c47887b705ce) (w 0x27342eb40dd84ea 0x9de530838a84eb 0x153214bc56d16a9 0xb8a174c1bd0ad2))) (q (q (w 0x9d42ea42e3849e 0xe9c1db87f284eb 0x11dc23c87a48bab 0x23861a38a248fe7) (w 0x1e023acc62f0eb1 0x1e2a49fc7a3086e 0x165a4e6c803086e 0xe9c47e4a03813a)) (q (w 0x20f247ec6310c5e 0x1eda512c141076e 0x2d563e28a6185ce 0x6125d1c5610b25) (w 0x6160fe805f0326 0x1f6c3f484771425 0x2ede08982bc8327 0x28fe3188a3f0719)))) (q (q (q (w 0x1fcc3ce84871009 0x1dfc2da877a8f3b 0x43c01982bc8ef7 0x2efe12082be8fe7) (w 0xaea520c6311481 0x17243114b5396a6 0x1b3e3678b0c9783 0x145c1c588f9064d)) (q (w 0x7631883a3003a 0x98e144843104c5 0x23c2193c7f316a5 0xdfc2b84b5380be) (w 0x2f164728bac9787 0x1e1a5e3c13f1425 0x71459e4bc5978a 0x2f2e5dd87e49793))) (q (q (w 0x1f6a59cc5e11671 0xdf426f4bcd88ee 0x2f3409480470fba 0x27d25e6c00708e2) (w 0x13842208335066e 0x137c25184a705f6 0xf8c58e49f58196 0x1f7c31887db0fca)) (q (w 0xa842ed85dd179f 0xbec1998331034a 0xe5c06584a3094e 0x4a41be8046834b) (w 0x64a094c9f5034a 0x2f3409487dd0282 0x4dc0488085127a 0x7dc0fd81630fc2))))) (q (q (q (q (w 0xafc16b82d3038a 0x42c0038bc50576 0x1db44798065175a 0x21630388f100a6) (w 0x42c04288910fd1 0x17ec2254085975a 0x154c094c6210cf2 0xe2435f89b50a82)) (q (w 0x137c26e8239072e 0x18c423c83470fba 0x24f20c9c4710f32 0x4a20d2c0071342) (w 0x2f3a094c4dd0472 0x16c419483310a1a 0x138c09486831162 0x26d42a085430aa6))) (q (q (w 0x18c41cb83890d7e 0x270a094c7db068e 0x138415088b1066a 0x244094868909be) (w 0x64c5e387dd026e 0x58c3f081a50fb6 0x69c0e281f703f6 0xaec15f82d905aa)) (q (w 0x2eb40858bc50196 0x14c3b688f300ca 0x32e042879911e2 0x4a617a82f70961) (w 0x16740c9c5b10fc9 0x11542a1861509c6 0x18bc36c89b511b6 0x255426f42a18c62)))) (q (q (q (w 0xe5c1d487e30b2a 0x1f7415086bf0712 0x2441a38481178e 0xb9409b87db04ba) (w 0x6ec0fb87e1034a 0xafc16081a7038a 0x2eb408586310576 0x14c3b688f300ca)) (q (w 0x1fa4042879911e2 0x2eb40858a190196 0x32e3ce8926810b 0x1892094c1290471) (w 0x1d5a12ec6231786 0xbea150c1fd038a 0x58a1e4c3c9079e 0x167610684b18416))) (q (q (w 0xde445888d5095d 0x2e3a341c40d14f2 0xbe41ea479d837a 0x249e0cc85929123) (w 0x73a4d0c3a5099d 0x270e0ae8ba70066 0xe1a4fac5110b01 0x2a2a50cc41911a2)) (q (w 0x2642122c24500fe 0x189a537c56114de 0x164a341c6230d06 0xd1c3614a8b8a4a) (w 0xb5431146c3897a 0x27426d4bc38ba2 0x2f1e2b08622978b 0xbea5e6c5d10c41)))))) (q (q (q (q (q (w 0x4242344bcf87a2 0x1bf637e84fa97a3 0x28a25a8cb5109f5 0x14fa514c6370aaa) (w 0x1a040f94bd38362 0x228e45187dc8d03 0x2f5653c82df0c55 0x2176272885d0eb9)) (q (w 0x38a5ebc3e3162d 0x10c43c14bd981ba 0x10c43f34bdb8f86 0xf8c1664bdd8f0e) (w 0x2f862ef87b697bf 0xf5a173c2e717ba 0x1e325f1c06500a6 0x203a5f2c42b0862))) (q (q (w 0x2f9e5f28791085a 0x259627d89650b4d 0x2fa617b82f907ad 0x7f237dc6fb09f9) (w 0x15c43154beb8066 0x1f9a2b8c2f90942 0x1f745f6c5df0856 0x2eaa5f7c2a716aa)) (q (w 0x30c5ec8137010e 0x2fbc5d7814d16aa 0xb9e17382a70842 0x2f6617a89e71131) (w 0xafa5f7c52d0ead 0x26ea5f8c23703f6 0xbfc3344bf38606 0x219624a88648cd3)))) (q (q (q (w 0x2b22352c1e30d49 0x2541fa4ac9881a 0x61e31b8186812b 0x1a7a1fac3bf007d) (w 0x12ec586469f8c6a 0x1c6e25e871a961b 0x2aa255dc4b71575 0xcbc58d4aa9897a)) (q (w 0x268631f89a09637 0x1d7a22fc16108bd 0x4340d2475f897a 0x2fbe0ae8bee834b) (w 0x217a334c3030cd1 0x18d445d485f8c76 0x259e17a89669177 0x27f23aac63f0ea9))) (q (q (w 0x12ec48049fd897a 0x2c5e25d8b169203 0x28625cac63f1729 0xc0400e4a19897e) (w 0x2c6621d8b18803b 0x2aea522c4bf1489 0x12dc5294abb8c72 0x2c3e25d8b0e94a7)) (q (w 0x26825c8c4b91721 0x18ec53f49a18972 0x2d860038b6094ff 0x23223aac4b90ea9) (w 0xbd455944bd897a 0x240e25d89029193 0x2c724dec4bf1379 0x12ec5eb4ab3897e))))) (q (q (q (q (w 0x7621c801c963b 0x2e6221cc4bf0e2d 0xe9c1c54717897e 0x280a5ccc4b70606) (w 0xf8c3ac4bd7841e 0x2fd623884688eb3 0x28c25fbc4e509f9 0xe9c3bf4a318006)) (q (w 0xe9c3cd4bf98ff2 0x7740e74bfb8eca 0x1f925fec1fd17d6 0x298417385e30872) (w 0x1f6c442846a97ff 0x1f841b1813117fe 0x2ffe26087d90c0e 0x30061538059175d))) (q (q (w 0x1a2427089250a69 0x30045ff4c038b2e 0x1942a9856b1806 0x2ff40ba817d0fbe) (w 0x2ebc53083970b2a 0x14c3b64bff854e 0x2ffc3ee8c01874e 0xa9c5d780650fb2)) (q (w 0x5f42ef853497ff 0x29841538baf02ea 0x139437d869e9807 0x178c3cc87e50596) (w 0x2f143f3814908e2 0xbdc19a852b09c2 0x1db41d387dd1806 0x5940be87df00a6)))) (q (q (q (w 0x143c0328bfd0fb2 0xe5c53085970b2a 0x1fa43f082a7175e 0x30043ec46fb97fe) (w 0xb2c2464bfd80ca 0x2aa4309861107ba 0x1cfc36588db0832 0x16d418185f10e7a)) (q (w 0xe741d187df0fca 0x14c3b685e50bc6 0x298417386310c5e 0x1fa403287d90aa6) (w 0x2ebc1cb85950ac2 0x13fa246c6fb054e 0x2ff424646fb8606 0x1f9c28782a7175e))) (q (q (w 0x12365308ad30bbe 0x16d42f88b970e79 0x178c3ef87e50606 0x1fa42ef87e70bca) (w 0x143c03285610fb2 0x18c431785970b2a 0x2ebc2468a6105ce 0x28c584473f854e)) (q (w 0x14c50181568147 0x26458a80a1014a 0x1f6a050c0c50146 0x1e64050810d114a) (w 0x15843f485b50146 0x9e449181630b12 0x314318862f02ea 0x266c3ce85e50e7e))))))) (q (q (q (q (q (q (w 0x178c3f282a7175e 0x28653085df0fce 0x11a42a384d71309 0x2a34086846f162a) (w 0x1b044628aa90fb6 0x14c3ec83030716 0x18c405081fd00ca 0xa9c5d7848d05ce)) (q (w 0x17943ef899b0e7e 0x28653085e30fca 0x1943ec830304ed 0x1f7c05080a387b2) (w 0x123417386310bca 0x28653082a7175e 0x2ebc17386310145 0x29842f287df054e))) (q (q (w 0x2961a389bc8147 0x1943ec893d0fb6 0x2943ec42778fc2 0x9dc08687db00ca) (w 0x178c3ef87e50146 0x2ebc24682e70bca 0x1f845308007054e 0xa9c5d78bab0142)) (q (w 0x1fe418188188143 0x57c2f281828147 0x18c43178b2c814b 0x123647e876c84ef) (w 0x298239fc0fd1629 0x24c5d548a58bbe 0xc0c4888aa895a7 0x2c2603287d89223)))) (q (q (q (w 0x5ec46187db1222 0xa9c5d782e702ca 0x1f7c28885e30fca 0x2843f18a610bca) (w 0x2aa2488c8a50fce 0x1f642fb87db118e 0x2eac032827f021a 0x1f94288891104fa)) (q (w 0x18bc2f285e30fbe 0x1f8c56987e705ce 0xa9c5d788a50142 0x4f43cc491194c2) (w 0x2401b8a5495a7 0x298448880c7018a 0x2eaa01bc2a7175e 0xa9c5d78a61018a))) (q (q (w 0x33c01e806c9223 0x17dc14680b50496 0x20c43cc87870be2 0x1b040a4814d0cb6) (w 0xe2c46987dd0d8e 0x1f7c288830311fa 0xea417386310c5e 0xa9c5d780650fb2)) (q (w 0x1db45da81370272 0x24445d5805300f6 0x1f8c5d787e7006e 0xde45280a1054e) (w 0xf61d2862f17e5 0x28640c8511104d 0x136a067c3430abd 0xbdc17c840107ae))))) (q (q (q (q (w 0xd0e0618136851b 0x15342a5803b0395 0x229623c8ad08abf 0x1fb2488c5df0fcd) (w 0x2402568c7730752 0xea4584490187c6 0x2cb643880530eda 0x15d25cbc2cb0d3d)) (q (w 0x2eaa2bac54d170e 0x14444124bf3834a 0x14c10e4825902e 0x21c401b815f02c2) (w 0x2f7c4424bfd8aee 0xb843124bdf88e2 0x1e645ef8b4117ff 0x1f742da81490fd2))) (q (q (w 0x225441884d11082 0x1c7439287211136 0x1f943f385110b0e 0xa9c318862f0fbe) (w 0x2cb401b81ff05ce 0x29842ef85e30bca 0x9f2392cbfd0272 0x7e40628b150126)) (q (w 0xdc53087251756 0x20d43f3472590e2 0x7fc173862f0fbe 0x177c2f28b2d006e) (w 0x1c9639285b314c2 0x7fc173862f1259 0x9fc2888b2d006e 0x29842f287250fbe)))) (q (q (q (w 0x1c9653085df0fce 0x20d64068b0d0ff5 0x150a496c34708b5 0x18bc4524b2d868e) (w 0x29bc3f448a58c62 0xd1c23884810fc2 0x58c17389011206 0x1c943f1820d0416)) (q (w 0x1f92480c03710e2 0xc0c4804bfd8bc6 0x43407e87db0f32 0x2f7c312490181d6) (w 0x1e642fa85b50fd2 0x1b2c0a486d90e7a 0x23f420c87dd0d9a 0x2c5404c813907b2))) (q (q (w 0xc0c3f387e51202 0x96412b82910bc6 0x1f6413e827f04aa 0x1940fc80c50466) (w 0xb9c318862f1756 0x1db45da87df14c2 0x8341058163041e 0xdc43887250fc6)) (q (w 0x7e60e28b9c806f 0x9f20dec1bd03f9 0x9d456e41ef83de 0x1140f442338ada) (w 0xb9e1188162808b 0x1c9641185b51041 0x1f0a410c50f0c09 0xcc457d48718b6a)))))) (q (q (q (q (q (w 0x136457145338a66 0x298628885f29203 0x290e08a8a430575 0x18c6318862f15d5) (w 0xafc15e82d705cd 0x2bee018800895d7 0x2c325cec3a9030d 0x78c2a64bb58862)) (q (w 0xcf42374c018aea 0x2fd61ec8bf49807 0x1d3631a874d0d3d 0x2236266888d0d3d) (w 0x181252ac11514a9 0x9ba564cac909aa 0xb5415d4c058452 0x247e48f8624980f))) (q (q (w 0x1ee2604c1bb1689 0x21d2605c7ef02da 0x7ca5b3c1b116ce 0xbac0b6853d1252) (w 0x1f4c3da87cd09ca 0x2d9e01b8b669253 0x1cac0f649299252 0xd1c3fd472b8b46)) (q (w 0x26dc1364c0d8fda 0xbac272816d17a6 0xfe452d49b78452 0xc740c6852306da) (w 0x14042a185a70b46 0x6c44db81ed09fa 0x26b442d88b709ca 0x9b4346895d0d22)))) (q (q (q (w 0xc76175816d0452 0x10b458688d90995 0x744022436d816e 0x7460b68390808b) (w 0x1d8a1c8c63d109d 0x2142265c13f027a 0xdc5ba468d8c7a 0x26de5b9863291b3)) (q (w 0x4da34cc0370d31 0x89c1394a5b8026 0x228c2e8890c844f 0x2dae1f18b6a96e7) (w 0xe2418183471025 0x20a43f14b758716 0x1f040b68812981f 0x22223e0c1f310ea))) (q (q (w 0x5840ca4889829a 0x18dc1d4890e832b 0x1a7634e84589823 0x4da609c4830d55) (w 0x30560808327864e 0x1ac22acc3ab0ab1 0x154260bc4850906 0x10d43914c1986be)) (q (w 0x304e2428c128e47 0x5ca60dc2350575 0x6a43264173801a 0x2d0e5a184c8983b) (w 0x307e14382830c99 0xaea610c1050011 0x26b429f4c23820a 0x309e23b84ce984b))))) (q (q (q (q (w 0x211a614c359166d 0x5342704c2b806e 0x14ec22c4c2d8782 0xee44b34c2f8c2e) (w 0x2b9617c8ae49863 0x309e31b83b7184d 0x165a619c5291745 0x165261ac3390666)) (q (w 0x2a0c46a4c37813a 0x65e00a81969873 0xb3261dc37b13cd 0xfe42e34c3d88f2) (w 0x30fe2958a0287f3 0x3106553843b09b9 0x26c2097c40b025d 0x10f41e449b1806e))) (q (q (w 0x1892621c4dd09be 0x8a434c4c458b92 0xb1e1638646988f 0x1382530c63b14c1) (w 0x59c1364c4982aa 0x13a427e4c4b850e 0xdc0d889c4989b 0x313e4f28898938b)) (q (w 0x137c27084a713c9 0x191c33684e6894f 0x31462e7897a8c8f 0xfe62d183f90b4d) (w 0x56c27385b90b45 0xc8c2904c538dea 0x7540eb85850b02 0x31562b085948a43)))) (q (q (q (w 0x315e0a783d309bd 0x29f262cc4a90c4d 0x124c26f84dd1876 0x316e1e085969877) (w 0x153a62ec8b109b9 0x2ae262fc1d903c6 0x15be2ca85970ade 0x15bc55cc3cb179d)) (q (w 0x2f3e0d882aa8adf 0xd44180839f070d 0x188a180c6bb0d62 0x169a12cc25904aa) (w 0x73c0fe46bb89ca 0xf444e34c6197d6 0x150a53dca7b18c7 0x31962728079136a))) (q (q (w 0x26ca633c52f05f5 0xe3c26d49b3868e 0x31ae4f284dc98d3 0x1fa20aac1551885) (w 0xb5c0b14b8b9716 0x70c5504c4385a6 0xd3e016834e9543 0x133c21583a70fed)) (q (w 0x20b415f4c6d899a 0xc0c4c0482d8576 0x79c0ef8a8a9303 0x1334215877c98df) (w 0x2fec43b4c6d98da 0x2fe443b4c718f46 0x31b46388487104e 0xce619c802490ef)))))))) (q (q (q (q (q (q (q (w 0x17543b783a50ef1 0x121c11786308bab 0x18c631b880a845f 0x1faa3b7c42d0f0d) (w 0x13342688477074e 0x214e42987868ef3 0x1b9a465c16d1195 0xe94428482f905e)) (q (w 0x31c6297859698db 0x2a1e01d8547150d 0x1dfe3bf84770ee1 0x1a060b686811589) (w 0x31ce4d8893116d5 0x2d6263ac4e31301 0xdc42ae4c779506 0x301a2aec6110c2a))) (q (q (w 0x3a230ac16305ce 0x29c06f40e9804a 0x31363368c4c814f 0x3ea611c2371845) (w 0x1bea07dc6450cbe 0xf8c2d3464582da 0x3e4324465f8452 0x222c3cc46fb81ee)) (q (w 0x31ee238846c98f3 0x1962236c3d908d9 0x24c41584c7d87ba 0x1e62498c62f0b4e) (w 0x15ac50f4c7f88f2 0x320e0ec81629903 0x5b45fb4c85833a 0x18fc31c882297ef)))) (q (q (q (w 0x1e2421b87f69047 0x1df421b87628fef 0x133426787f7074e 0x1e040a08764899f) (w 0x10dc41344cb8996 0x11dc5fc477d8f26 0x1df23fbc4d1099a 0x1fde3fb84cf08ee)) (q (w 0x27c2643c42d0f1d 0xff42e24c8986b2 0x157e2b0855e8b8b 0x2f4415d8a4d1651) (w 0x1de2594c109093e 0x1fdc3bf8805139a 0x10342ec4779899e 0x1dfe0e485508bb3))) (q (q (w 0x17123fbc5290ead 0x217c39e83ab0762 0x1444423868d117a 0x134438b86e68b8b) (w 0x11dc4464717874a 0x8144348b88939b 0x2626288898890d3 0x86a645c2050dd9)) (q (w 0x2944552421b89ca 0x2fea528c2f906ae 0x217a5fdcbf9090e 0x43458a485f8b6a) (w 0x303e0f58c0e991b 0xaba156c0370559 0xdc15842af806e 0xaae01b82aa8563))))) (q (q (q (q (w 0x1d1a176c03705d9 0xdc43a4747806e 0x12fe25f8ac490eb 0x1562562c4b51879) (w 0x12e439145598c6e 0x27d631d89f48e47 0x2622613c4b5184d 0x58411949898c76)) (q (w 0xa361ff828c8467 0x1a725f8c10b17e1 0xbdc61f469d806e 0x232e17588ca987b) (w 0x20fa426c0371099 0xdc3e0483f8c7a 0x74617581d08f83 0x2dd2376c63f0dd9))) (q (q (w 0x12dc1b644bb8976 0x5660ac852086db 0x1b3a290c0370e9d 0xb6c59444b5896a) (w 0x1d3e01b8a4a8d9f 0x21da525c01917bd 0x18f45a144b7896e 0x2ca601b8c0490ef)) (q (w 0x312a391c63d0e45 0xdc5e74b4385d6 0x243e31b890e96eb 0x1a022b7c2110add) (w 0x2a34528468185d6 0xc0625c830094a3 0x1bba25cc3a70711 0xbdc4484bcf806a)))) (q (q (q (w 0x100417c8aae9123 0x22200c93d07e6 0x2c540098aaf979e 0x322a5efc113026e) (w 0x3d43d04c058a22 0x30fe2aa88088f43 0x2f3a625ca5f0831 0x25745234bcf800e)) (q (w 0x13d42d04a478db2 0x1ca44188b0f0be2 0xf8c3a587510d96 0x323e28785988ea3) (w 0x22648c897097d 0x285c2254c938096 0x3d43d24c9589c2 0x944052827c8f4b))) (q (q (w 0x128c09784dc814b 0x128e1ec8bd0825f 0x137464bc43d154d 0x2c3418187fc9933) (w 0xea425f4c9b883a 0x13842828026993b 0x14160f38574804f 0x210264fc49309bd)) (q (w 0x22419c9f51066 0x16d44124841846e 0x20fc41885f70142 0x28635483b70dd6) (w 0x92412c42b0f95 0x10ac40849f5986a 0x17cc06a85f0986b 0x1c8432d883100e2)))))) (q (q (q (q (q (w 0x1c61d48b890e4e 0x3562df84890c21 0x2e5a244c93f0f3d 0x20943ea46118902) (w 0x24fe23c88028e43 0x12fa5cbc17517d5 0x30143b64ca1874a 0x1ea4602c7df0fc6)) (q (w 0x1db2652c04b1947 0x1e1c65281410096 0x217c3f24ca58012 0x2f9c652485f8fd2) (w 0x5043b64ca78982 0x5740a382e49953 0x60c65182bb02be 0x42c58a827d0272))) (q (q (w 0x2372655c237018a 0x51c0c182bb02be 0x3140858b1504fa 0x2f9c6554183846e) (w 0x2c5246ecca70982 0x217c3f14ca78216 0x32ae5d7885f8fbe 0x4e417281471945)) (q (w 0x42c4a08b1504aa 0x32ac46e8195194a 0x220cac4c117ce 0x25060ca88dd80b2) (w 0xf601e805d0fb1 0x8dc0628bf104f9 0x2fc602b876c80bb 0x20fc3bd80a10e49)))) (q (q (q (w 0x9fc03280530baa 0x13045f3894100ba 0x329c5d540a1832a 0x65405087258272) (w 0x65601b87c48143 0x13045f3885f0142 0x1f1401b885e8143 0x2862f180a08ef7)) (q (w 0x1ec241fc1471629 0x1e543d987af045e 0x8be0a28c050ece 0x1d9e08781370096) (w 0x244728183045d 0x60e06180dd0ece 0x4e44728afb026d 0x2eaa0c1c0c30306))) (q (q (w 0x28406e818300ba 0x52c47240a197da 0x8be4728baa8307 0x2865f680a110bd) (w 0x282117c139045d 0x178c215877b0bc6 0x1d9e649876c8143 0x1c5e02a87170fb1)) (q (w 0x1d9a3bdc7df1946 0x1dec09c8141162a 0x30123b3c8eb0f0e 0x1d9c1a181390296) (w 0x1d9e5f688eb0f52 0x31401ec03d0011 0xb6430a477b8162 0x11e425a4615857a))))) (q (q (q (q (w 0x1dee392877a896b 0x1db41d280570fb1 0x9f413f8a25107a 0x301c5d2405782ea) (w 0x1d643cc4795857e 0x3ac08a81050fb6 0x8dc02b87af8f2a 0x1c943bd80590012)) (q (w 0xf202bc7df0f0e 0xf63ef80b1017e 0x1f8426684e5105d 0x1e643ed855108f2) (w 0x185408381170072 0xe60e1816502ea 0x7fc02686ed0ed9 0x1eba01cc03917d6))) (q (q (w 0x2411b827d02ea 0x3743ef803d0072 0x2a8461180088073 0xe402b403d85b6) (w 0x15c11787df0a22 0xe627787e517da 0xe2026c05302ad 0x1f1405087670bc6)) (q (w 0x1f6201cc7e3006e 0x1c5c3b6405780aa 0x1f7c28887a91916 0xc9a05fc787086e) (w 0x4f43cc88eb05b6 0x2fe3c380bf0272 0x41e3b68bed1915 0x144447583430296)))) (q (q (q (w 0xd0a09ec7a90fbe 0x2fc09e88eb0272 0x154c31440a18142 0x4f616d8c14817f) (w 0x1f8a117c8410575 0x11c450440a18142 0x1856237846b07b2 0x1f641d28bb90715)) (q (w 0x1b144c4876d009e 0x1f7c42388430e3a 0x32a43c3404f8f52 0x4e41a1804b0c53) (w 0x13e01c804e8ddb 0x31b2083c055020d 0x1f640a58787086e 0x1ea458a810700ce))) (q (q (w 0x2c52083c5110012 0x2408384378272 0x13e02780390fbe 0x1e643f283e31589) (w 0x1f6c3e280fd0bc6 0x2408688430dbe 0xe4050804f0062 0x71c60c404f8fc6)) (q (w 0x1f6c4228ac48143 0x1f62083c7c50f32 0x1b9c63686a917e2 0x13c01c8bed108e) (w 0x71411b82be838f 0x1c9663f87da8e2f 0x127c2344767917a 0x13c21b88dc8ef7))))))) (q (q (q (q (q (q (w 0x24b43ec4437838e 0x37a3d7c7e10fb6 0x14c26580e312d2 0x21c39f827d02ea) (w 0x9fc0048093011a 0xc409c842b1292 0xe402781c7086e 0xe63f387e30fbe)) (q (w 0x23e43b68b9911dd 0x11e426686e70096 0x13e3ed87df000e 0x2ee41d383471431) (w 0x1db41f1805b0fb2 0x11dc32740878096 0x154c160888b067a 0x7242a68aa30aa2))) (q (q (w 0x21c3f041c7854e 0x10ac0278799038e 0x13bc3f287db07c6 0x21e0a28342809f) (w 0x1ba2027c5e3009d 0xf8c2da84cd148e 0x1f943f087e90856 0x2964a580a4838f)) (q (w 0x1f943cc83e31675 0x15842a5833d086f 0x2734445464f85ca 0x29432782c10fca) (w 0x8bc15f81db039a 0x2411b80c517da 0x193e27782a70072 0x193a35dc3e30d75)))) (q (q (q (w 0x11dc0e3464f809e 0xd1c58441c78fd2 0x71c3f0803d086e 0x2201ecbed0c9e) (w 0x193c01e81c78e2e 0xf63ed85e3009e 0x1f7c3f28aa911dd 0x210c21586d3000e)) (q (w 0x1fa2027c03d032a 0x178c02744378d6a 0x193e4f982fa809f 0xe5c4c886d7110d) (w 0x22f4346883108e2 0x8345cb46d78eb6 0x2b1c18d82488f63 0x1b4c1f18b0f0b4e))) (q (q (w 0x11d43ad892f1086 0x98426684d108e6 0x1ec5d788470dce 0x1c843e687cf09ca) (w 0x9263e980090982 0x19040d8834d18c9 0x3c18d88df0fc2 0x22390cb0d161e)) (q (w 0x9243f2872100f6 0x133423a8473009e 0x1b4c42386e709a2 0xf45d787a91086) (w 0x3e41a5845a8e43 0x237c33786410616 0x2c34587800f0636 0x205c48b881300f6))))) (q (q (q (q (w 0x1b7c36987210012 0x134402782491086 0x1b9c266847508e6 0x10ac01e8baf108e) (w 0x10ac21b404f8bc6 0x262c0ed82328493 0x13bc12484378abe 0xe4027803d175e)) (q (w 0xddc4ed404f8bc6 0x926510839505ea 0x1f943ef875f1611 0xf4027842b032a) (w 0xbe41dd864e807b 0xf62f1803c809f 0x1c86106817503f9 0x157a01ec03d0fb5))) (q (q (w 0x1bba3d9c98b03b6 0x2edc117803b000e 0x2418188b28f9f 0x11ac1ec88791896) (w 0x2a443cc847117a2 0x13943e782c104ee 0x8ba40bc7e50fc2 0x69c5b442cf859e)) (q (w 0xcf42d087210e5e 0xb4c23583d902c6 0x1e642388bd105ae 0xb3c16082771522) (w 0x1f943f084e5102e 0x1e6423884a2902f 0x128e41c88bd158e 0xe43f084e5102e)))) (q (q (q (w 0x19a40bc7e50fbe 0x51c549846b06b2 0x9dc548879908e2 0x9de5ef87cf0582) (w 0x1c5c0e3835f0ddd 0x13d627a84188ddf 0x1b4c5e885f107b2 0x128c3cc84710e7a)) (q (w 0x20e445e88471086 0x1f942da86ef04ee 0x16d43ef803d102e 0x9de3f48bed0fca) (w 0x128e5e788411529 0x19c03a807318a9 0x152c0e48bdf06b2 0x13bc25185611316))) (q (q (w 0x26d410d87e08947 0x1e436b8471125e 0x1f7c3f288bd0eb6 0xf425182768437) (w 0x187c61c44a38072 0xbec4bd8c708e2f 0x11ac58583ed06c6 0x1ec4004871708d2)) (q (w 0xb543778163041a 0x9dc2518297059e 0x2b1a13bc03d0072 0x11c423483d909ea) (w 0x1cf42da88bd0be2 0x210c36987c51856 0x1fa43e280370fbe 0xf413b87e517da)))))) (q (q (q (q (q (w 0x94e1298b348947 0xe4251821b0079 0x86e2158277175e 0x13d602c806506c5) (w 0x13d20cac2770329 0x22f4238846b1616 0x128c21581950dae 0xf601e80390436)) (q (w 0xf20cacbb90fb1 0x25ec1ca403d8bc6 0x23a4018803c8437 0x121c3cc4277807a) (w 0x45400444a38fd2 0xf401881188daf 0x46601e88a704ee 0x1f4c3e487590f2d))) (q (q (w 0x3ac07e8767006e 0x9dc01e81190856 0x43457d803c8233 0x1f9201ec119007a) (w 0x1f843ef87c5170a 0xf62f1803c8233 0x9de11b88790131 0x4e43768b150011)) (q (w 0x41a377c03d0ddb 0x3f43f287db07c6 0x23ac5d788eb15f6 0x1bb2083c5e30dde) (w 0x41c09c8c8d15f6 0x13945964107807a 0x1f6c3f086ed8fb2 0x4fc3b647678fca)))) (q (q (q (w 0x3f4029813f8f32 0xf437780310012 0xf9c63e403d820e 0x1bbe01e87e6820f) (w 0xfca3d8c35313c9 0xadc3d3428d851a 0xade1ac855113ee 0xcea3e4c8b109b5)) (q (w 0x6c415747d38046 0x20be0868b06902f 0x165241cc1c50429 0x9ec15f483d92aa) (w 0xd6c018846a90bf 0x229e0e287a89117 0x9fc41048b38a9a 0x212e4258b289043))) (q (q (w 0x254a46ec113064d 0x8a1f5c2f907d6 0x8e2cb833b0336 0x20e20cdc5ad08dd) (w 0x15342c8819d03b2 0x53426e45ad8b2a 0x23a64bb82be9073 0x2b248bc37306c5)) (q (w 0x24b607080e704ae 0x1eda423c019108d 0x1e94402494190a6 0x155431b88e08f4b) (w 0x1f6c3f087d90fd2 0x238600c87e30f32 0x21124aac20f0ed9 0x2fe41c448458032))))) (q (q (q (q (w 0x19fa4b4c0190ff2 0x1d2233fc01902da 0xdd462f874986f2 0x262631b87e292ef) (w 0x26ca4e6cc3f1015 0xf3c62449b38aaa 0x242648487e293e7 0x1eda4fbc0191855)) (q (w 0x282600c89410df2 0x299a512c5611505 0x18fc3f14a4785ea 0x18a631487dc94cf) (w 0x2a463ec87550fc5 0x1da2482c9050fd1 0x1fda3b4c77502da 0x2a8458947f782ba))) (q (q (w 0x2a8e43d89509527 0x2a4e5508c211525 0x1fa24e6c9cd1021 0x70c00449899312) (w 0xdfc1ba88f49543 0x208c318881095f7 0x1d6e00c875a8c63 0x208e1e7814f09c1)) (q (w 0x1db460783a9091d 0x64460448f8fc6 0x158434189da9183 0x1360268136960f) (w 0x1d1a589c52d0b21 0x20ea42ac61110aa 0x6420c483b8032 0x134600c84d08833)))) (q (q (q (w 0x1162266c0190999 0x6422b44598032 0x115600c845488af 0x1072264c0190991) (w 0x6420f441d8032 0x106e00c841a883f 0xe2222dc01908b5 0x641c543898032)) (q (w 0xe1e00c83868717 0x22f21c6c0190719 0x6435448bd8032 0x22ee00c88ba8d53) (w 0x27e237cc0190df1 0x6442c49f98032 0x18ce00c863290b3 0x210a03cc01900f1))) (q (q (w 0x643ae48438032 0x27ae00c89ea8ebb 0xfa2426c0191099 0x643a743e98032) (w 0x28f600c8a3c8e9f 0x1c421b5c01906d5 0x6418547118032 0x214600c88508617)) (q (w 0x28a2166c0190599 0x6442e4a298032 0x2b1e00c8ac690bb 0x1d32427c019109d) (w 0x6434c474d8032 0x1a7600c869c8d33 0x1a3259ac0191821 0x641c8468d8032)))))))))) (q (q (q (q (q (w 0x2cee00c8c2e8723 0x243a4e2c0191389 0x6443b490f8032 0x2da600c8c6490ef) (w 0x232a4dbc019136d 0x6434048cb8032 0x148600c85208d03 0x311a267c019099d)) (q (w 0x642e24b858032 0x252600c89488b8b 0x326a434c01910d1 0x6425c4b978032) (w 0x1de600c87788973 0x2232424c0191091 0x6401e488d8032 0x1ebe00c87ae807b))) (q (q (w 0x31b201cc0190071 0x644354ba58032 0x185600c861490d7 0x1bba44ec0191139) (w 0xd1c1c640198032 0x17f457e46ef8606 0x107257ec3c113ca 0x1bcc20c4baf8da6)) (q (w 0x2b8a051c0a31032 0x106a379c3c10f62 0x1e623d8c62f10de 0x233c20e486f8292) (w 0x233e31780b702da 0x1bf618186fd0719 0x2dd25e8c5db0fc9 0x1f843cc87c50596)))) (q (q (q (w 0x3d434e4bdf8fd2 0xc5e18b87d28d3b 0x1f4e00b80110675 0x136a3d8c0b70f61) (w 0x2af43024beb8e3e 0x65e0cb81fc97e3 0x2baa602c3c71901 0x15b45a341098212)) (q (w 0x4040a3813695d7 0x305642386e69823 0x143c3224c198992 0x18f42158c189843) (w 0x308e0d3854e9833 0x49626e812501c1 0x1e22adc10f0ab5 0x6c44264c2b91b6))) (q (q (w 0x30e62188786985f 0x53402f805911cd 0x74c0db48e7806e 0x1ebc3b384390056) (w 0x26b41f180370fc2 0x2aa436686d90da2 0x6de3ec87db0fca 0x2f2213dc27b0ab5)) (q (w 0x311e4cd8c3f80b2 0x10c43ee88e70f0d 0x19462381b70856 0x177c2f287e70fbe) (w 0xdc3e287a90bc6 0x6de13082ed0cea 0x53c3cc84790fb9 0xe32176c1371822))))) (q (q (q (q (w 0x107c3688675912e 0x1b2473c303068e 0x5341cb878701a2 0x47c210813709b6) (w 0x1ebc20c80eb023a 0x1b0432d86d9118a 0xe0c1c686c70d7e 0x34622684710162)) (q (w 0x1e645c6c1491719 0x2c401b87c501a2 0x69c622876681a3 0x1afc15e87e7136a) (w 0x1c6c16d81010856 0xe9c3f487991432 0x3443ee847708f2 0xd1c1c180370f8a))) (q (q (w 0x239c181844d0a6e 0x14447540d188e2 0x3443b682ed0ecf 0x239c05880370f8a) (w 0xbb63b787dc81a3 0xc0c1a380d1147d 0x2cc19f8a3e81a3 0x115c36d88c5083e)) (q (w 0x30e2217c42f084e 0x265c04287e7029a 0x1dbe0e285511336 0x4dc073801111d5) (w 0x239e06e80c3029a 0x239c3c384311221 0xcf4210876f11e2 0x223b7c3470fc2)))) (q (q (w 0x9ee06280c704f6 0x2ee43b68bed11f9 0x8dc00488ef00a2 0x23bc0ca848c91cf) (w 0xf4002806100a2 0x4e45f685df0fce 0x9ec31785e5026e 0x240c030819484f7)) (w 0x17945f685e30fca 0x1e6447580eb08f2 0x123608987db0202 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(12,9150620989088540393569),(13,5679292589441038684265956960772106),(14,36573806428446223667240977),(17,4888635183947949998675866315522182),(19,557135888315051691075982991500),(27,516155),(28,74962256289190918019350625),(30,74961887142613322904313953),(31,1121528814205796553),(34,321265438430319699119964784956359499186314),(35,544755278406032920444406988938),(38,8264929560728911937686),(39,76473708761179823164465352),(43,1187918),(46,842274297670394003),(56,21270102391356940924473125725249150993),(60,27918336062),(66,102816552321087),(67,100615851294873),(74,133055739748507),(77,17833685210871661313736710),(78,132506252378321),(80,1058470171944280203),(81,623991300635076561630015455314),(82,467997858884264306003884032134),(83,55617266144289887205113992),(85,66498742218954119836795020),(95,1139544860908814445),(100,128658296430691),(101,1135030266030686301),(103,901257829322032526695904673803),(104,3948067152568745844799),(106,114852675792889122365546525),(107,123709555318944),(108,1094477526070542490),(110,12416393279),(116,4381495706021261492624337325392006),(125,2139948428184489377798),(131,4243124977508542398470),(132,8080516178031825715357),(140,109416715953224384858914863),(146,557138306314228841378277933192),(148,9298172442926029996188),(150,3911169165215450349574),(151,8301994203254759858316),(154,1013428677307007133),(158,139100771582109),(159,85771571437601),(170,123709823328401),(172,911232676960712175905661231149),(173,222104838832168),(180,31131758528153741401669642),(185,10847144907794660253719),(192,12215263399),(193,102814606057617),(194,8486335539904828006570),(195,13577366650333239574576),(201,1099002567986659442),(202,15436726343),(203,8597218666330316988586),(205,1094499518719279258),(210,1053962723153674387),(218,13355924648406880313355),(219,119859048865838),(220,32038452888361113923944458),(222,1058442681200779430),(227,71031291808897980798419078),(232,31435871654542306642878486),(242,136905037275306),(247,747771401068382013159069048874),(252,1058449279075877039),(268,131953275027600),(269,1085484072322023622),(275,93694038682141518159069203),(279,6936818045460759527558),(281,9335169527061702738093),(284,123709823721632),(290,1378133375638200343),(292,614091105900292572028834799814),(297,139102986346675),(300,139104060121269),(302,9335151511563211866284),(303,765696606766293043),(305,309521584070553914014874132505),(314,9150688575525389566132),(315,579412462419916994552028889235),(317,8670811988389457043519),(326,73148867537266374115213456),(331,9335169526511208620205),(336,623994626140594960057253593254),(337,8929070911221921120426),(341,1414163272303001642),(342,1414163272303001626),(343,1414163272302936090),(344,1414162721943142426),(347,40546322231644941599426053730656018587),(355,14314948153214964662301),(358,12765561280206010277917),(359,6936818045462168944774),(369,102816753819818),(371,842273747646120104),(372,1139539913509036205),(374,15033630809),(377,216059672625224),(384,67797402372312750923445173886997069834),(389,103375185313602399072010312),(394,128108541304966),(395,38552277366824368913276026352047358086),(398,2434173912501107104681488659439663),(403,103366643679386),(412,1049431081818857606),(415,27506161805062804009533446),(417,100616052621465),(423,32039633624114613744893979),(430,129207784562827),(437,1504253408134668358),(438,284755528881373899097089769497),(451,1504246261309063238),(452,183623811194954),(453,183623811194950),(454,183623744045126),(456,4464548965584470523936),(484,123709286916241),(496,37783396502006285545832488),(498,3357681263619953197062),(500,103375628089504463544025158),(501,8966171583096624423118),(506,1121528814205788361),(508,921139219441970303187357696050),(512,73148646149313139567640714),(524,188022394601542),(525,188022394601494),(526,188022394503190),(527,188021991850006),(535,15287967871178577727402999479602978822),(539,626472622208528154501192302766),(540,34760602292582301121052751),(543,136903761952921),(548,136354476007629),(554,1558296054712647754),(555,1558296054712647706),(556,1558296054712582170),(557,1558295504352788506),(559,9335169527061300076717),(566,990912328102002771),(580,9150593952648576835612),(582,102816619389025),(583,594254744909323559267631226918),(590,121510733349021),(593,138548934877277),(595,1121520016233332893),(600,1085466478122492072),(602,316947410253449497209351675926),(603,7140032177226189398194074076061728),(604,1504255607157899281),(605,12323479010000729931855),(606,38689574245281106435366974),(607,183625354707023),(612,12987084341976316444752),(613,702645114417979425),(614,12987084341976316444704),(615,7140022261010161706786314215194656),(616,12987084341976047943712),(634,128656552321199),(642,76171182140359338062487722),(643,1049465718582927530),(653,86322065784966),(654,1058448728716075162),(655,7627077366491404415415201427030088),(656,576493741612023834),(665,8855486620551492485288),(684,13577366650333038387277),(685,129205167079563),(686,63140926257732844179407098236942032968),(687,76473450479738993033724076),(695,1121528812594897041),(696,626471413208890032881357258924),(698,9298240006267967209642),(718,132503232192687),(726,72846488553454369890590864),(737,63140926257734053179022696360545189960),(738,21270163250965454835942610632910028832),(746,1080977169931051089),(748,1135041812513923252),(776,114852565094406981922807837),(778,542278793643060787966204182550),(788,123155504037921),(790,9335151511563212128460),(792,138554573062273),(793,28992077886),(800,213856219643910),(801,12282159242),(802,13208337187767436369967),(803,3911169165217732329512),(804,222652312666118),(805,224851335921670),(806,224853617901608),(807,76473708761179823500034248),(808,123709890822301),(809,1914089222441615402),(810,2810167),(811,3547451),(812,3099395317538511470598),(813,3547409),(814,3547417),(815,13651108582384392953911),(818,3318049),(819,216057524879400),(820,36271648783040158756298792),(821,220455571390504),(822,3187043),(823,3187015),(824,1138734),(826,233651523108934),(827,1139544862318362829),(828,139104060383445),(831,4722830387719816208426),(832,3800389610588757950511),(833,1139540462124204220),(834,120410617757883),(836,1139547610023592096),(837,3383607),(838,4464548963385447268384),(839,3449143),(842,3547447),(843,1892472),(844,576493741612089370),(846,27808651491857247890653213),(847,14020088512500852293692),(849,218258695880776),(850,130307833077937),(851,3285353),(852,12987016787981636993041),(853,222656742391880),(854,4169401060405654708298),(855,1585355587641417808),(856,224306009833544),(857,111227595520068409375907920),(858,4612122917624927993888),(859,921139219441970303187357958226),(861,13651108587333000847410),(862,12359895052267089952816),(865,4722848418062922276926),(866,3514703),(868,186372858675272),(869,3383639),(871,1139543761330069661),(873,3514711),(875,986391133134340230),(876,3416411),(879,3514715),(881,1139543212648317130),(882,1053956124809027731),(886,109415387251655096578826282),(887,1504261106326790223),(889,75264524637605818181296335),(892,4722645736836559159318),(893,1824007880823758854),(894,468430992672677962),(895,9335169527061367455956),(899,225330477507074490446836359174),(902,123707608735891),(904,32342381650910976496189482),(907,9335137990317962666160),(909,12322906983029065515087),(911,123709890977992),(912,1085468127255675049),(913,12987052816778052313120),(914,119857237205085),(916,3383667),(917,2353044269853599608671035514503206),(918,35063092006408789468790858),(924,205060126621702),(925,2842959),(927,100616052646035),(928,1139540462862172328),(929,3449191),(931,11585118278274758623261),(932,132505983885488),(934,4612231017210392854588),(935,7708172398800220013494626989596701),(936,943349000026321984230041280600),(937,1058466322915647686),(938,4169401060405654708286),(939,9298244509318241452204),(940,284755528844466890803396190234),(941,28186771518),(942,28455206974),(943,38689869442725882091921470),(944,36573880323514957748928556),(947,12550627473),(948,8486322008206566809616),(951,68008976845482958109892671),(956,58491143595840572172175143684769849376),(957,1139531116342124698),(958,9298275989428407902297),(959,1058470170803527819),(970,9334894772295631700122),(974,1085496717980590253),(976,8633778846318163615771),(978,9298140883638609731611),(979,1139544861244612796),(981,13872528070710124806169),(983,12766200861180406939674),(984,38991104678854723226714137),(985,76473450479738993235148974),(992,91282533493058972573630511),(996,1139534415280079048),(999,73148092607368896418365574),(1001,1044953874766045319),(1017,12617998475),(1019,9298244509318174343337),(1035,11585037196439035699226),(1040,1121530462130217017),(1041,123709555286161),(1042,1008908579233275962),(1044,95667176218673),(1045,14832836817),(1046,9298001285247925452954),(1047,120960977641619),(1048,3449209),(1049,36574286196933771584536624),(1050,103372086810108639601950742),(1051,3383599),(1052,123709823844505),(1053,316949224343182217754622492704),(1054,76171219020328988810018988),(1055,824245053807550609),(1056,842273747645841542),(1057,28723642430),(1058,23287824446),(1059,27717009470),(1060,4722911475605067776056),(1061,13909362977973501091862),(1062,576493191252230170),(1063,4722803382616404246560),(1064,4722803380417380991008),(1065,136349642858551),(1066,37783396492986988307562525),(1067,3099395317540793450536),(1068,4722911482202137542712),(1069,3481959),(1070,38689869460746876463071270),(1071,842273747041992855),(1072,1058466873409667279),(1073,120410617782426),(1074,1013430323420307610),(1075,139104060407925),(1076,38689795660246588066226193),(1077,38690090848697359413002288),(1078,91277699689437103546294314),(1079,15100813340),(1080,9150404784419448447030),(1081,113643749973274493660364825),(1082,1360145915297792047),(1083,7708187196958688130282974519984208),(1084,1053958323832209555),(1085,1094477525801844870),(1086,316949224232551299505336025136),(1087,129758144053387),(1088,139104596893867),(1089,1134995627320746113),(1090,121504357154906),(1091,1139543212648366288),(1092,123709018415257),(1093,120960977592459),(1094,2596457950851484390713205973286944),(1095,1085491219751624864),(1096,1008923428546789520),(1097,3121487),(1098,3514721),(1099,3481935),(1100,1085491219751575712),(1101,3383643),(1102,316941969902793790644325793824),(1103,3416379),(1104,8264992611671437213754),(1105,16913268865),(1106,240187873930720264126225162266),(1107,129205167022126),(1108,10537361542),(1109,1013431426891784399),(1110,1139534415280070816),(1111,1139534414675706009),(1112,139103322218696),(1113,1062978719843835950),(1114,1695790),(1115,3481903),(1116,13892731014),(1117,4612231017210124419128),(1118,4722803382616941117472),(1119,123709286916174),(1120,4722780864068645797914),(1121,14698111110),(1122,3449175),(1123,3088727),(1124,626470808782878213465190285513),(1125,576517380843634735),(1126,3547439),(1127,319419663222425426811811127321),(1128,2810191),(1129,927789907119226902),(1130,139103053766856),(1131,1117015865104736310),(1132,11437499272096421175334),(1133,3416445),(1134,120409141239968),(1135,213310893555784),(1136,76171182126839191989092411),(1137,120407261913235),(1138,102815075868819),(1139,569508942105656461551322259488),(1140,73146985798218124566413458),(1141,12550627462),(1142,1058448728581857446),(1143,1196110),(1144,12215238719),(1145,12214452287),(1146,1062978718233223343),(1147,12987084341976316379168),(1148,3383631),(1149,2892111),(1150,29319698108434588065071121),(1151,1139543211977187537),(1152,8486515703133456908449),(1153,4243165518152600174618),(1154,16913465473),(1155,1896072624640409638),(1156,16644964481),(1157,8301989706252201984112),(1158,16644833409),(1159,4612194984014522073136),(1160,1499256),(1161,1139544312227045589),(1162,1035947768780996691),(1163,1053957225595887754),(1164,16242131027),(1165,13208413754460270542886),(1166,4612122917624525439038),(1167,139104597278893),(1168,8634085096041432768608),(1169,9150670557827942449320),(1170,132505715417264),(1171,1085497268139139241),(1172,4908912632723541230892363903533103),(1173,129206173802669),(1174,534854175943384603354314457224),(1175,3449203),(1176,319423290368873197568212156442),(1177,623996742093032377855052742828),(1178,623996742093032377854448730280),(1179,86321998798998),(1180,76473487157030168680571050),(1181,8486322025807343861928),(1182,8634062630277010899082),(1183,9150566911255912357917),(1184,136351656902713),(1185,833263249520951440),(1186,13892731018),(1187,8486484158686758821927),(1188,38690090848697359949873208),(1189,102816753819802),(1190,103366643802282),(1191,1058469622188712090),(1192,8633918497494601515146),(1193,8634067138824709456076),(1194,132503030849552),(1195,1918659564040838266886),(1196,32340684347767820887670790),(1197,113643749955256794804297784),(1198,3416435),(1199,120409141239986),(1200,11142315339769518088230),(1201,9150598489787336294561),(1202,34760454700612563551961138),(1203,1035948324778795213),(1204,100954604024655382099796042),(1205,138546586230899),(1206,13651153631026661179442),(1207,1013431426891849928),(1208,9298167940976341516444),(1209,102261762416683),(1210,120960977617083),(1211,1085496717645291693),(1212,93695551328666912121282582),(1213,132505379938511),(1214,13356005721448725102666),(1215,85770296074299),(1216,13208332681419029930031),(1217,129207784136843),(1218,72846488503903778604712080),(1219,15772434571),(1220,16913399937),(1221,1139543212648317098),(1222,1139514622124327080),(1223,139102985822269),(1224,1139544862318485724),(1225,123153356161078),(1226,11745247370),(1227,2040035),(1228,16242204855),(1229,1859767),(1230,121510599164104),(1231,1139531116342493384),(1232,12987016787981905813536),(1233,1117027414004408500),(1234,1139514622124392616),(1235,139100906021032),(1236,1121528813870252208),(1237,990912328639144083),(1238,3481963),(1239,139104060407989),(1240,11585073225236054728730),(1241,896306371543924372040243961903),(1242,3416427),(1243,4722645732437975711782),(1244,134706416476306),(1245,38689205292379185615208470),(1246,4243215057748501323850),(1247,84122774093958),(1248,10268893322),(1249,1053944579802652841),(1250,4722848401019082522671),(1251,1085497268072218825),(1252,1044962122311188519),(1253,120409074057386),(1254,9298240005718076661856),(1255,1612416766616289350),(1256,15100813336),(1257,1090000317541212365),(1258,3357681261970483920902),(1259,1085491220020134095),(1260,9335137992516986142927),(1261,9150670557827942711496),(1262,1058466323049865370),(1263,134704738697416),(1264,851282596235452572),(1265,123709823778973),(1266,136904298930380),(1267,123709622419609),(1268,9298244509318241820880),(1269,35063091961364546388115530),(1270,1139539913509396685),(1271,1139539913509298381),(1272,8670987639222433071242),(1273,1013428676904296593),(1274,8892123369431062618246),(1275,27717009467),(1276,4722911452513108901913),(1277,114363102478471),(1278,34760417753075722844979226),(1279,1085491219147604103),(1280,1035942277397692616),(1281,1085495068646342832),(1282,130307229155533),(1283,13208413754460270772294),(1284,74960116115567355374223382),(1285,1139547611231781084),(1286,1058472370229600461),(1287,8671005666267071373512),(1288,891425031574052344718489616454),(1289,264948488252807814149484838929),(1290,8707921672962785788108),(1291,123709354016928),(1292,3246996296128092782662),(1293,1139544861982859464),(1294,128657491853515),(1295,1121528814205984976),(1296,8634058125577939419334),(1297,9298244509318241714379),(1298,1139543212648112304),(1299,3099408830539973672970),(1300,4612194984016132833342),(1301,123708816728209),(1302,128654538801323),(1303,12550791323),(1304,981886983818403975),(1305,76171514199766513923891408),(1306,626470506182420868841535291536),(1307,120960976576539),(1308,3039567),(1309,1508769654561849426),(1310,1504258905759932423),(1311,27808651527896491276943423),(1312,27808651554919737570050070),(1313,986399381686542483),(1314,264950604278852041718247342159),(1315,1008927827197239452),(1316,70730646931628794983317704),(1317,104580237416055585389371421),(1318,1139531116543705242),(1319,1139544860908806301),(1320,9298249013467222335693),(1321,1540284404378034201),(1322,8080516174183870578843),(1323,27506161805062803942424582),(1324,3357685767219580559378),(1325,10738679943),(1326,198463056855046),(1327,1544798451580813394),(1328,13872496542763753201720),(1329,76473450479738995181469900),(1330,120960977551547),(1331,16107184225),(1332,4381495706021261461097490666356870),(1333,76473745650166570851860680),(1334,9335174027361318961352),(1335,1139543212648267957),(1336,3039579),(1337,128457260727661745998151750),(1338,1062978719844114637),(1339,25390357139784017641619466),(1340,139103053611165),(1341,76473450484245341574242449),(1342,9335169527061367455961),(1343,114852565094406983399596124),(1344,132506990485703),(1345,132506990485680),(1346,76473450488742895968469198),(1347,130305953980587),(1348,120960977617053),(1349,1121528814205984944),(1350,1085496717980950733),(1351,198465338834984),(1352,8855364950236311781438),(1353,8965964399368870273158),(1354,76473192009122789901680778),(1355,132506990739537),(1356,73146911988722182323912850),(1357,8929066404872709161106),(1358,1139543212648243401),(1359,15975686546254390026262),(1360,842269349062525062),(1361,73450877460084016599351430),(1362,1089992070801293514),(1363,1085491220020101280),(1364,12618090917005437370447),(1365,8929278090550621724846),(1366,9298244509318174605513),(1367,8929210522808490279046),(1368,73148646153823889913397452),(1369,32342566118351713591754831),(1370,534854176828936409132123234440),(1371,1085496717980852429),(1372,132505379938449),(1373,1585335794821406800),(1374,9187564045425740357849),(1375,101716906614956),(1376,1139539913106481325),(1377,1139547609687875765),(1378,12765583798204147130397),(1379,4722888963654916128830),(1380,616567288136508743590943850657),(1381,1139540462862180509),(1382,797232803033186448),(1383,9335137998015416770772),(1384,8265069165717538734161),(1385,85768416796697),(1386,10738647067),(1387,8892393620597372199057),(1388,130306826453197),(1389,986403230916870298),(1390,1139544862318100653),(1391,76473745663681218024734920),(1392,76473745663681217957617864),(1393,1035947225267167434),(1394,1089994819580321997),(1395,851282596570955932),(1396,1103511116020621519),(1397,1139543210836074669),(1398,1121523865061097589),(1399,13651153627726985224245),(1400,76473708765686172778922184),(1401,129207784521867),(1402,1040445877025063113),(1403,767558189680284468151704805398),(1404,121510599155912),(1405,1058467422225785007),(1406,9187564039927175438539),(1407,76171514199766512648708300),(1408,1139543212648243404),(1409,1094477525197996179),(1410,1085486820698218641),(1411,76473708761182573486997692),(1412,1433678),(1413,9335169527061703000269),(1414,1540294300586934294),(1415,1540294300586934342),(1416,111225898316026437949849648),(1417,1121528814205796521),(1418,100616052621459),(1419,3394610782213591580694),(1420,9187568543526937108682),(1421,9335137988668561154249),(1422,4243165518151660650518),(1423,9335151512112900833489),(1424,2974031),(1425,8892375600151817486536),(1426,76473745654662473696542925),(1427,70730278001255868154872008),(1428,11437499272096421175318),(1429,1121520016837714127),(1430,13355924648408021327914),(1431,102816485294234),(1432,1139540463198052540),(1433,1058449279075868826),(1434,37783101309046415067316241),(1435,120960977551507),(1436,74962403921718345498804402),(1437,63145347830456800377835441619514777626),(1438,8670987648019868237962),(1439,1094478076094660755),(1440,139102986313901),(1441,11437526291494759424041),(1442,103366643761299),(1443,1085497266528559277),(1444,136355885244596),(1445,1139531116342476954),(1446,797222905616375946),(1447,1085481323207401670),(1448,35063091988392191936053318),(1449,12214919231),(1450,12483739711),(1451,1950092726733496362),(1452,8265082710607321956496),(1453,1135011021960085660),(1454,98416425255046),(1455,114852675792886373519163437),(1456,8929066404873044705419),(1457,4543794596931473715751632397009032),(1458,11142297325370740178991),(1459,3984978645767281836079),(1460,38689869460746876731506730),(1461,13651113095329869160503),(1462,129204025663563),(1463,1612416766616289318),(1464,1878064824006098994),(1465,134705208270977),(1466,11585037196439035723823),(1467,76171182131347188388020378),(1468,65288783458239153595138196),(1469,114852675792889122835497052),(1470,139102919409821),(1471,133055739748498),(1472,11585118260682304167978),(1473,84122774159498),(1474,4722884429816101527578),(1475,129207784546474),(1476,111225898279992691517685777),(1477,9298140851200600817696),(1478,123707608768662),(1479,1085496717980573866),(1480,1504264404458922058),(1481,113257281757265),(1482,13577731441903123890273),(1483,103371644061172647422713878),(1484,1504258906900783121),(1485,103366643761291),(1486,111225787599529898527817745),(1487,846779546095444141),(1488,9335169527061367193780),(1489,1139543212648366256),(1490,38689795628726339617931296),(1491,101716571013289),(1492,1892466),(1493,1433746),(1494,12215009343),(1495,235851150311446),(1496,1196078),(1497,1892406),(1498,12618117945200270843926),(1499,120409141239978),(1500,15435685959),(1501,16308101191),(1502,103366039781434),(1503,73146911988722732079726738),(1504,1139547611231781052),(1505,1139547610761617589),(1506,1085491220020134100),(1507,1139544862318485692),(1508,71032730812578761746538634),(1509,7651057735),(1510,1139547610761887925),(1511,1089991518897520779),(1512,2039922),(1513,13355929156955920621615),(1514,9335151509361906786461),(1515,8892375602350840471697),(1516,1085491218744606873),(1517,1116992773347287094),(1518,16644243545),(1519,94909975052706117683920943),(1520,2039862),(1521,1080978823225868463),(1522,123155503849561),(1523,136354475475033),(1524,1080981022584717456),(1525,1013430327178821832),(1526,12281716825),(1527,9298280541963685331113),(1528,75264635367615354770301112),(1529,1053962723153797280),(1530,120406858768467),(1531,108203104088588605979025455),(1532,9298086833846011830353),(1533,76169927396920719559073873),(1534,1499250),(1535,76473561092627450245251228),(1536,9298240006267967250602),(1537,120410617364555),(1538,9335174030110903509197),(1539,1139513522210095258),(1540,846779546028318867),(1541,8486430115490425069607),(1542,8265123242997524987979),(1543,131951059410991),(1545,1824026575072108616),(1546,23690477630),(1547,1837537373954220104),(1548,544988887400448062),(1549,846779546430816403),(1550,15089702393262884872232),(1551,1842038771873669164),(1552,13208918152119367163951),(1553,129758144315435),(1554,1914089222441812010),(1555,106390084321065885076029457),(1556,1058466873409659027),(1557,25569525822),(1558,1085491219751624857),(1559,4722848400468722704410),(1560,1035951624051876045),(1561,9335137998015349260457),(1562,1135030259722166361),(1563,1085497267669598384),(1564,10201538649),(1565,76473708765680674817704089),(1566,1121528813467541680),(1567,8670987648019868377263),(1568,1121528813467697312),(1569,103916399558813),(1571,8670951612624504545455),(1574,117581244339748101895807014),(1575,9187564039926302974112),(1576,9335174032310597722319),(1577,8195009592078595304595239553302568),(1578,1139543212648169648),(1579,132506252443793),(1580,1139540463197847709),(1581,1085495068646301872),(1582,1139534415280013472),(1583,129206173704365),(1584,8633913992795529773222),(1585,1085497268072161425),(1587,1085495617529675945),(1588,1013430876934627531),(1589,1121520017038999712),(1591,1121528813870096557),(1593,35063091929821754662772762),(1594,13208891130521602940975),(1595,596758433823993266230007300240),(1596,103912170799132),(1597,986403780672307293),(1601,98967926169768),(1602,128105185681579),(1603,1035911484024823897),(1604,71032730817082911062605962),(1606,120408805474451),(1607,1085497266528452713),(1608,233653133770831),(1609,9799082118),(1610,9150598484838728335512),(1611,8892344074405005230233),(1612,1085491220019675289),(1614,1504264404861575185),(1615,1139534415481405600),(1616,1504264404861722703),(1620,79171347030041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6c462842f1551 0x1f7c0ca83e308ae 0x10c434b442f8fb2 0x290405b8bb29823) (w 0x3ac005842f1822 0x10be3ed87e507c6 0x5343ee83a711ed 0x1f6409c842f0f0e)) (q (w 0x115c44d86e70c5e 0x1f6c07587e507c6 0x1e1c2168758885f 0x1db40a7814b0fba) (w 0x3ac09c87e5085e 0x2c343ed442f8fb6 0x454048893c9137 0x2ece2f287de9483))) (q (q (w 0x1f84068c3e301a1 0x231c3d54c119792 0x1f142268c108f57 0x1eaa463c7d9006e) (w 0x21ba3d5cbb50b6a 0x304623b87dd0902 0x1f1406281330109 0x31265d68c45806e)) (q (w 0x1f14475803310bd 0x31140638009006e 0x8dc5574c459892 0x44c3e781db057e) (w 0xaf416c8b769893 0x18420081c1171e 0x44c6248003000a 0x179427780370f8a)))) (q (q (q (w 0x124c14689749893 0x524172898b051b 0xafc11888e70fba 0x179427781370272) (w 0x18420080511892 0x1f140898003188a 0xa32625c005006e 0x6840a482e51746)) (q (w 0x250c13d82a50fba 0x9f42ef80dd1296 0x312409b8c4b0566 0x100402f8051002a) (w 0x44c0018c4500c2 0xa3600280370f8a 0x124c3d389b912e9 0x25744b68910854b))) (q (q (w 0xcf41ec838d0d7e 0xdc3e28a6512ea 0x1f9c2da80708567 0x14bc29887e3181e) (w 0x135c38f833b0a1e 0xa943f482b309aa 0x239c3ee814d0f0e 0xa3415d821f05ce)) (q (w 0x23bc0ca876d0f52 0x14402f80170022 0x18bc001800500c2 0x44c62281370272) (w 0x1f942f280370f8a 0x252c02e40719892 0x9da146c113014a 0x1bfc2a3837709ea))))) (q (q (q (q (w 0x29944ba882f0116 0x1f740a482e50926 0xafc14685df0032 0x1c43e78aaf046e) (w 0x311409b862f1892 0x179401b87c50226 0x2c8429f40718bc6 0x13213bc555193a)) (q (w 0xbec0728749178a 0x14ac2fe85ff05a6 0x2fbc3ab89f502c6 0x23cc3f482770fc6) (w 0xfb4029876d00be 0xfbc3f284e50116 0x23c40328059127a 0x31140898071175a))) (q (q (w 0x9de01b87c50fc2 0x299455883770b25 0x1402146c7170a5a 0x25743a185a704d2) (w 0x1f8c64e86bf0d82 0x179c13b8795051a 0xfb41f787e509ca 0x7dc3f0893d07b2)) (q (w 0xaec28e81a70376 0x1645d687b7057e 0x23c4029876d00ca 0x1c44798bb90fbe) (w 0x9a601b87c50226 0x49c0f3861f16b5 0x24f40e28b330a9a 0x8ec04b84ef1356)))) (q (q (q (w 0x1645d6813704d2 0x311403888f100ca 0x8ee01b87c50226 0xe9c47b88fb0971) (w 0x98c3f342698c5e 0x22140a687870bba 0x11c419e82690fba 0x25c3f289ab08de)) (q (w 0x2ccc28e8b030582 0x1edc09b8139038a 0x14c3b688f3175a 0x1f14089807111e2) (w 0x1f6c11d8c45006e 0x2214131878684ef 0x1edc09b84c1029a 0x1f9c15d82c10fca))) (q (q (w 0x24f41f780970bba 0x9dc5d6806500b2 0x311401b87c50226 0x1f6c11d807111e2) (w 0x256c32c426388e2 0x20c400782ff04ce 0xd2c1a088fd0c2a 0x23dc134842b0dd6)) (q (w 0x117413187dd074e 0x4dc09c862f08e2 0x1db403d88f30f6e 0x1f9c3f287e100a6) (w 0x16449e83ef0bba 0x44c13b8bad00ca 0x23c462280370f8a 0x98e3ed823b00e2)))))) (q (q (q (q (q (w 0x155430988930711 0x1fa43f185b50752 0xddc1b986ff0b2a 0x98c5328ab1067a) (w 0x7dc16085dd0fce 0xfbc15f82bb0fca 0x1f8449e809707da 0x14c3b6823b04ee)) (q (w 0x2eb4479805900ca 0x1f6c089807111e2 0x1c601b87c50c5e 0x30443ee8af10fd1) (w 0x1b6437384550d5e 0x166c1c486bf11f2 0x8ee2f4807107c6 0x1f8c3ee89631789))) (q (q (w 0xbe411d83a9074e 0xd41b0836705ea 0x1c42268c45026e 0x8ee19e83830bd2) (w 0x1fa45538c11085d 0x1f741d48af10fc6 0xbe444b84b90712 0xd9c3cc86dd05ea)) (q (w 0x23ac080845b06c2 0x1f1411d80eb021e 0xf8c2cd844d006e 0xcf41c185e900e2) (w 0x2d418f86588477 0x10c45da806d1432 0x47c077847f08fa 0x5343cc878701e6)))) (q (q (q (w 0x4e435787dd0292 0x115422d80eb026e 0x196c36c88c50dce 0x1b1c35f86c111f2) (w 0x1c41f18c450712 0x6c079845a80db 0x1b54366865d0db2 0x1edc4a080b7176a)) (q (w 0x17943c385e907c6 0x10843cc89bd0fbe 0x137c26d8149029a 0xe5c1ce83a70fba) (w 0x2dea036c07100da 0x154c2b087e91822 0x266c47842638c5e 0x99e13188f50a96))) (q (q (w 0x108458786cd11b6 0x1f8c3ee84df09b6 0xe5c1c283a9074e 0x1f1403883470fc2) (w 0x99c3e24269806e 0x4c428e4267806e 0x179410f88f104ef 0x166c27184ef0b4e)) (q (w 0x1c743658aa8851b 0x20a42f285850fbe 0x152c0e2855311e2 0x1f14038862f0aa2) (w 0x234455442a5806e 0xa3415242b3897e 0x1c41f180370f8a 0x1e1c21882670fc6))))) (q (q (q (q (w 0x236c4ae8071029a 0x1f7c21082b284cf 0x99c04285e509ba 0x1f8403480370f8a) (w 0x1b41348071068e 0x123409b42678476 0xa3601b87c5010a 0xcfc04380b30f0d)) (q (w 0x123423c84730f32 0xa9601b87c500e2 0x16dc34382450b49 0xdc19f864912b6) (w 0x115a122c3490c5e 0x2e403e87b7054a 0x1b2c4188b0d048a 0x1b9c37582ff060a))) (q (q (w 0xa3409c86af11fa 0x311413387dd0856 0x1b4134807107c6 0x1f64ae86d90476) (w 0x99e3c380b71769 0x21435787dd029a 0x1c401b87c50f6e 0x1b341c581950bca)) (q (w 0x9a403e86e90d7e 0x1b61c1823b00da 0xdc3e28767026d 0x91211dcc4500fb) (w 0x1ca44188b0f05fe 0x133437386eb0d96 0x11e407780b5113a 0x2f943cc84b50eb2)))) (q (q (q (w 0x52c0a387dd0f0e 0xf8c3178139029e 0x1db2077c23b00e2 0x31a2036c0ef00da) (w 0x20ca0a5c54b14fa 0x1d4413187e3181e 0x8ee2a980710c5e 0x21f4466827f03dd)) (q (w 0x303c35985110e4e 0x136c2b083970fc6 0x52c2a985471202 0xafc05281a7105a) (w 0x8dc372822f0862 0x23bc030805b0f0e 0x4dc0a6814f0292 0x311401b87c50c5e))) (q (q (w 0x266c3d487d90bd2 0x52e47885e50fbe 0x1940a5806111d5 0x1f6401b87c50b36) (w 0x179400c414b80da 0x23c40a587dd00c2 0x17a403687d900ca 0x177c478406d8c5e)) (q (w 0x13bc02c88c68297 0x7be2cd80710fbe 0x1f9c0a580650bba 0x2bc04c406d80da) (w 0x11e463c40af87e2 0x2f420a5c0371822 0x225c377424580da 0xc0c20e86d104c7))))))) (q (q (q (q (q (q (w 0x1f7a134c43100e2 0x2dc134828d8bc2 0x1f9c0a687870f6e 0x178c04242698bc6) (w 0x9da152c0370f8a 0x23c402c8bc90b5e 0xa9413487e10bc6 0xdc3e28071089a)) (q (w 0x4c458142698706 0x1f1447881c5175a 0x1f142f18085006e 0x52c5094277806e) (w 0x14c5d6876d167e 0x23c409c80370f8a 0x52e13487dd00e2 0x1f9412282770fc2))) (q (q (w 0x22943cc42a580da 0xdc3e280eb0202 0x178c04282a50272 0x10ac13b87e1068e) (w 0x9143f382690fba 0x1f9403880370f8a 0x178c478424580da 0x9143ec806504d3)) (q (w 0x2ba036c06d0fca 0x1f74416814d0942 0x6411b8127014a 0x16c03088ef045e) (w 0xdc3e2862f0706 0x17942ef85e300da 0x6dc0f58c45026e 0x1c1a057c071089a)))) (q (q (q (w 0x8ec481801d0b6e 0x1dbc00587990f0e 0x1f740338149029a 0xcf413d89870a96) (w 0x3bc51f87e10eda 0x2bc3ec819501a2 0x4dc3f387df03d6 0x177c4cd85e5036e)) (q (w 0x1f142f187e507c6 0x1c42268c45006e 0x2d4c00ec06d08e2 0x5344628266815f) (w 0x284c22a87dd0db6 0x1edc0368471068e 0xdc3e280850272 0x3bc3b6807107c6))) (q (q (w 0x7447880650fb2 0x24ac30f82e481a3 0x8d4093836111ea 0x2bec5b080091666) (w 0x2bc06887e10a3a 0x2140368071089a 0x1943f280370f8a 0x7bc34b801d11e2)) (q (w 0x7447880650fca 0x1f640a58084815f 0x2bc00e88f100ca 0x2bc2ed80370f8a) (w 0x7145818bac81a3 0x23c405780d10fc2 0x7601b87c5003a 0x9a401b87c5145e))))) (q (q (q (q (w 0x10bc2f28084815f 0x1b423888eb0706 0x113400e81010f32 0xdc3e280af00e2) (w 0x1f743b7838c810b 0x1f7c5dc8aa91732 0xdc3e2876d010a 0x1b6c46286dd112e)) (q (w 0x2bc3f283e308ae 0x1b4238801d01d6 0xe0c217807d00e2 0x11c4038844d188a) (w 0x4043cc88eb00da 0x2bc01b87c5003a 0x1f1400e810b11de 0x15945bb401d806e))) (q (q (w 0xf8c460406d8a9a 0xf441e58a6c80e3 0x2161cb838680fb 0x1ea2057c3e308b5) (w 0x8343d440d192aa 0x52e2728a4481df 0x27941e38149094d 0x6de4518989120a)) (q (w 0x228c4828afd1311 0x8ee2ee8a0083df 0x27941e3844103de 0x7be4c488a3120a) (w 0x28c272854b103d 0xf8c40c84ef0a1e 0xdfc3ed8a1f0b22 0x10845e8859b12de)))) (q (q (q (w 0x24144f283c70882 0x28e0f788a31312 0x1dc02180590429 0x16541c0852d03c2) (w 0x27941e384df0b22 0x10e4518989120a 0x207c21c8b190fb5 0x206402185530ac6)) (q (w 0x6dc2108bd10b36 0x279405181ef0fb2 0x17744518989120a 0x2aac4ba4043920a) (w 0x164428786fc80ef 0x2f4440f84e50147 0x287c40c833d0fb2 0x27941e3804306ee))) (q (q (w 0x7bc45189051312 0x1f5c62b85ac83c3 0x274c3ed89fd0f4a 0x287c40c84ef03c2) (w 0x10c19e837715f2 0x166c0db81ef0fb2 0xf1c220842117a2 0x228c4c4890513ca)) (q (w 0x283c4de87d88087 0x1f7c21084410876 0x274c3ed8abd0a4a 0x27944c48bd10b36) (w 0x137a0dbc8a3120a 0x152a0f0c4711822 0x149427781b7067a 0x2f442cd8abd0ac6)))))) (q (q (q (q (q (w 0x228c4c4890513ca 0x1f642ee8900836f 0x2f820f7c33d068e 0x1e1c2108b0d016e) (w 0x228c4828bd1088a 0x2a9c5198a00848b 0xcf41a381ef0fb2 0x91436686d908aa)) (q (w 0xf1c21d844103c2 0x6dc02187e113ca 0x24144c48bd107c6 0xddc05140439146) (w 0x1f7c2728b19067a 0x6dc3f08bd10b36 0x27941e380430fb6 0x1f644518989120a))) (q (q (w 0x1f6c57289050bba 0x2f442cd89e50086 0x2fc2021c8a3120a 0x28e0af81990bb2) (w 0x1cc0dbc0650429 0x27a4051859103c6 0x2f442cd89d718b6 0x10c44783c1120a)) (q (w 0x223a0f0c8a31312 0x10c4c488a300e6 0x8545668b8e83df 0x166c2ee84ef00ca) (w 0x7bc482898917a2 0xdd401a83650a5a 0x1c7c2ee83c11402 0x275c48281e10a56)))) (q (q (q (w 0x7be02189891146 0x5b405b825f04e5 0x177c3c387a90f6e 0x18bc61680650262) (w 0x2f442ee87df111e 0x10c4c488a3120a 0x1a540f785950a8e 0xf8c22a83650dc2)) (q (w 0x1f6c19e803506ea 0x784295871f1402 0xf044eb84710bba 0x228c482898917a2) (w 0xdd41b041e18086 0x228c05b89d083df 0x195c4d88be0848b 0x3d416682cb0dc2))) (q (q (w 0x2f441f187e90f32 0x7d212fc7db120a 0x91420f86d5119a 0xc0c270862f02da) (w 0x1f6402185dd0fbe 0x24145e883e303c2 0x69c2ef87b71146 0x1f145e485510f52)) (q (w 0x13bc23881ef04be 0x136c0f0859b0bba 0x24145e887db0086 0x97c3e242679146) (w 0x91458e833d0efe 0x2f844828bd10fb6 0x13bc23884e104ce 0x136c2ee87df0606))))) (q (q (q (q (w 0x10c4518bd10b36 0x97e0f087d9120a 0x1f6c1f1814b0fc1 0x27a4287852b0e3e) (w 0x1f7c23881e10fb2 0x228c5e884db0bba 0x99e48289890086 0x30f43e980a3062d)) (q (w 0x19440a988830a56 0x53418b42698bba 0x30f43e980a300e6 0x9a412f871f0a56) (w 0x138426d85dd04ce 0x24144c48bd10b36 0x1ce0f080431146 0x3ac051c0b1026d))) (q (q (w 0x1b644628457083e 0x12fc1f186bf0d82 0x1c7c3ef87db0606 0x2f4423885dd09ae) (w 0xe5c0f087d9120a 0x97e4c488a3079a 0x231420f824517c1 0x1f7c18184bf0d82)) (q (w 0xe5c0f087d9120a 0x228c021825f09ba 0x9160f987a883c3 0x1cc48285dd03c1) (w 0x1f6c098846883c3 0x13740f083d907c6 0x228c4828bd104be 0x1f7a021c0730086)))) (q (q (q (w 0x77c0b140738bba 0x97e53387dc83c3 0x1f843f2831d0f6d 0x9a63d482678fbe) (w 0x188a13bcaeb0429 0x9ee0218bc3134a 0x2bac27785a90c45 0x10c56682151316)) (q (w 0x16442978a8300ca 0x271c2498a810492 0x24341e089d71162 0x64a152c0431212) (w 0x1eda0c9c3d907c6 0x30b43c342ff8bc6 0x1b6c46284190862 0x11c43f38799059a))) (q (q (w 0x288417e87db0952 0x10c4eb84a50926 0xc5e484890d0782 0x195c15881b11169) (w 0xac63ed80f50fc2 0x5c420e85ef09fd 0xd341a289d50176 0x1b54370870308b2)) (q (w 0x3d42f187b70562 0x1f9c3ef87990fca 0x87c1f183190fc2 0xc5c3ed84ed0326) (w 0xc3417e84a908e2 0x22c425284931442 0x24341e0804313ae 0x23ac15e42b19212)))))))) (q (q (q (q (q (q (q (w 0x187c30c82b10f8a 0xa942b08a21061e 0x275c45884a50926 0x242448683c10086) (w 0xcc0fb81cc8563 0xcb462d82b1061f 0xa942b685611442 0x275c24984a51162)) (q (w 0x10c48689090782 0xac60ec830e854b 0x97a187c5f90ced 0x12845354317917e) (w 0x97c1de83b9062e 0x220218ec3830086 0x9ea18fc0430b9e 0xd9e2c9833f8a5a))) (q (q (w 0xdfe14c829b02c5 0xc7c1c2c0651459 0xc76152831d12f6 0x15ac29583651401) (w 0x26a42ca85970066 0x10c4408384863f 0x181c1f18884870b 0x29721f8ca670086)) (q (w 0x1404508841f001a 0x1cc41a6885b0da6 0x13942d087110e5e 0x36400881b102a) (w 0x2d4439785791849 0x1f843ef84e50b42 0xe142d983f1001a 0xc6403d85db0fca)))) (q (q (q (w 0xbf44fd8a010012 0x17a40198a2106ca 0x136c2528471034e 0xac418e831f04be) (w 0xa942ee8043054a 0x1e1c05b841e801b 0xcf41ca814d05fa 0x19f436c88c508aa)) (q (w 0x1edc0b681ed0cf6 0x181c31787df110a 0x10c12f847114ce 0xfc403287a9181e) (w 0x17742ef85db0fca 0x69c15284db09c2 0x20842c1431984be 0x20dc347871d04e2))) (q (q (w 0x20a40b681ed0cfa 0x2f8c18ec62f0f52 0x1edc0a68787016e 0x177c2ee87e30fbe) (w 0x128445686210aa6 0xef41dc83170b9e 0xe0c12f8319072e 0xc6602181a7054a)) (q (w 0x14b413d869d0f89 0x294c3c3837f0c0a 0xf8c22a86db118a 0x1edc2a587e5067a) (w 0x1f742ef89970bb6 0x29e445882c10f32 0x22044c8862308e2 0xc7e0218561034e))))) (q (q (q (q (w 0x25ec17d8a1f1419 0x1f6c18f85cf069b 0xc7e021856107ea 0xa921a6c3f50699) (w 0x360068319063e 0x66412c81e10d05 0x10c352858f0c0a 0x8a407a89308633)) (q (w 0x1ea40d887b70f32 0x1f941f184e5032e 0x1f7c3ed85df0bb6 0x18840218a790fc2) (w 0x173c1b387c50b26 0xc642ee800d0086 0x10c1dd82fb0b9e 0xdb218fc2a5077e))) (q (q (w 0x1edc3c384cb08f2 0xd9e16d87dd0f32 0xa6c3d482670f8a 0x9fc12a8163174e) (w 0x176c30285df0fca 0x17a418f856d0b12 0x1f6c1cb8577001a 0xeec17d85dd0b9e)) (q (w 0xf0402182a5077e 0x1f1417182a2863f 0x17a42ef85db04ce 0x1624341436d84fe) (w 0x6143d443858c0a 0xe142bb85df06da 0x173c0068319063e 0xefc1dd82fb0bba)))) (q (q (q (w 0x262a18cc043054a 0xa940218319132e 0x6642cb4319801a 0x14ac52441998a5a) (w 0x16544d485970ad6 0x9540b1431f98aa 0x188a1c2c04315d6 0xe5618f858b0c06)) (q (w 0xe542c8856d036d 0x664021831f070a 0x1eda1c2c2a50632 0x1c5446681ed02da) (w 0x8343d481b10232 0x1f140b187e10fbe 0x17742e8861b0546 0x15842c586050bbe))) (q (q (w 0x7fc31785530ada 0x58a1cac0430bb6 0x189c4d7842f95d6 0xd941ba84578086) (w 0x13bc29680351316 0xfd450f85911402 0xc7c1c285db072a 0x3415280430632)) (q (w 0x7a401780448633 0xcb43028ac90c32 0x12942708a211162 0xbe2ed84db0952) (w 0x86401785df1271 0x176c18c825f001a 0xbe0328043054a 0x34017856903c9)))))) (q (q (q (q (q (w 0xb32017c043054a 0x1edc3e28b6b14e2 0x177c56485b30546 0x1e6445885310c0a) (w 0x3401781630fb6 0xfc4254847109c2 0x10c15285db0fca 0xbe18c825f09b6)) (q (w 0x1943d4882916c9 0x1f7c22a86e1119a 0x18bc3f187db0f6e 0x177c2ee8533067a) (w 0xbc0af85d10c0a 0xa942ed87e507e2 0x97c02184db08e2 0x1a544bc402f8632))) (q (q (w 0x107c03286d50f52 0xc343f287df07e2 0xcec2ed80b705fa 0xa6c0cf81a10f0e) (w 0xbc13f82a50c5e 0x97c26d80431162 0x292c5de40458632 0x299c30385db0fca)) (q (w 0x10c12f84a90f32 0x5b413886930dbe 0x18bc3ef81850f52 0xbc13f800d054a) (w 0x1edc18c825f09b6 0xa643c380b70bba 0x58c10e824f04aa 0xbc15287b7008a)))) (q (q (q (w 0xa540b140458632 0xbc15280450522 0x6162ef82a4808b 0x13840c2814d0539) (w 0x584017831904be 0x1542017c04502ba 0x344cb862d071e 0x10c25082a50b9e)) (q (w 0xe0c01783b9062e 0x72a006c31904be 0x154415b800900c6 0xd642b4846b166e) (w 0x29ac53685cf130e 0x136c61883bd062e 0x10c1c1825f0926 0xa9400689970bba))) (q (q (w 0x1f144e18268805f 0xe3c532404584fe 0x181412a8163008a 0x176c2ef85e90b12) (w 0x247c31285dd0aee 0x264417c82f714da 0x3401782a50b9e 0x66430240638086)) (q (w 0xfb44a241858a5a 0x6140b1825b0822 0x189448f80631116 0x3401782a50b9e) (w 0xa6430240638086 0x6645bc419f96e6 0x6662cb819f02c6 0x2440cc83930045))))) (q (q (q (q (w 0x11a41f9808b000a 0xfd42b6852b12f6 0x176c552835305f6 0xa9400689d900c6) (w 0x22011c02f0086 0x14ac011810d0fa6 0x25ec1a9835b05f6 0xa942ed8063154a)) (q (w 0x165a011c00d005e 0x15b430c8185036e 0xefc152852b07ea 0x10c006802311aa) (w 0x110412f400d805e 0x21e45ff40239212 0x8540af80091692 0x184098806508d2))) (q (q (w 0xcd42c8856d124a 0x110419587530046 0x10c249832f09be 0xd6c24989e3001a) (w 0xbe0068043065e 0x1f140b18b6701dd 0x7fc02182dd05b6 0x6162fd862480c7)) (q (w 0x154c492849f00c6 0xcd42c8856d067a 0x24340118043065e 0x24340c2804280c7) (w 0x1ea20c2c00d005e 0x177403283271252 0x55c19e855303fe 0xcac3a987e100c6)))) (q (q (q (w 0x6142ef8461088e 0xcbc2c8802f121a 0x3419a8023124a 0x18e017890d0bb6) (w 0x1943d480771251 0x187c2ef85db0bba 0xbc48687e100c6 0x154c49281ff067a)) (q (w 0xbdc01183350b22 0xcac19787530086 0x8c10d8b1b001a 0x3402182f70656) (w 0xd6c4178944805f 0xbc17d804311aa 0x176c552406386a6 0x97c249843b00ef))) (q (q (w 0x18c021800d1212 0xffc57083f2830b 0x3446a899f166e 0x6140318043005e) (w 0x222c59b80088333 0x664486849313fe 0x18e0218063030a 0x16520c2c3e30f61)) (q (w 0x15ac1c08151169a 0x66645882fb0896 0x1f943db89410309 0x2642f085e5043e) (w 0x10f43c381310266 0x240cc83ff0816 0x1f6c006842100b6 0x137c50089ff00c6))))))) (q (q (q (q (q (q (w 0xf0401780431162 0x301417d4133921a 0x6161e0843b1402 0x666017823b0265) (w 0x3dc07c800f0e71 0xabc5868b0f0d6e 0x1c3c32b88c5125e 0x1f1408c81b10e2a)) (q (w 0x13941f180430c0e 0xd9c3ef87e10fca 0xe5c00684210086 0xb0403187db0fca) (w 0x189433c8553116a 0x2c0441585e90bbe 0x10241fb83bb087e 0x6140cc85dd12f6))) (q (q (w 0x10c006802f0266 0xc5a099c1330bb6 0x97c21d8ae30706 0x17740998909001a) (w 0x1ba099c1331212 0x2cc00780fb023e 0x11542be81b10366 0x150c5868b0f08b6)) (q (w 0x26b436986df0a7a 0x1ccc39787310cb6 0x1682007c4e507c6 0xf8c272800f10ce) (w 0xddc09c8a0b0fca 0x2cac4f284df0f0e 0x97c3f18c0f088a 0x1db419e84210086)))) (q (q (q (w 0x4cc57c80630fb6 0x18aa007c02f001a 0x1644300852d04ee 0x10c1dd856b063e) (w 0x3c50e8063001a 0x4cc57c87df00c6 0x14dc0f5802f001a 0x24240278a1c801f)) (q (w 0xbc0218537001e 0x97a007c13300c6 0x2c0417d89090876 0xbc006804306aa) (w 0x3c45a404f8266 0x2432007c04f0fc2 0x2ce007806f8bba 0x23a207dc0f510dd))) (q (q (w 0x47e02186250bca 0x18c17c804f1439 0x28d4021404f8266 0x82c3a040639212) (w 0x16542c8852900c6 0xf044f38af906ee 0x3402189090896 0x2cc0078133005e)) (q (w 0x2dd43d0400d809e 0x1774006402f8ffe 0x1f64006c055001e 0x154c53986d0801f) (w 0x139418184391552 0x1adc1fe872c809f 0x14f4387892f08a2 0x97c210804e80c7))))) (q (q (q (q (w 0x24343ed8bd1001e 0x23545928b26809f 0x1c5446688748167 0x4ce3f082a70232) (w 0x616582815717e5 0x2ac424f844704be 0x10c17b82f5001a 0x7fc48681330f52)) (q (w 0x2cc492803f0aa6 0x10c3f0804f0bb6 0x1f7c12f890d001a 0x13c2fe8886809f) (w 0x13e12f890d0086 0x221c589860104f5 0x97c48680430ac2 0x1644300833e8267))) (q (q (w 0x2f420ccc25f121a 0x243421087db0872 0x28b45db41a1801e 0x1b3c12f800d030a) (w 0x187c48685db0086 0x15b400685db1562 0x10c12f856b087e 0x2ac20c2c2f7121a)) (q (w 0x2ca0dbc5c90c32 0x6642a981a1030a 0x13c3e281330fc2 0x243400680430fbe) (w 0x13e48685dd04be 0x18bc0b682290e55 0x4ce2fd86208167 0x97c021882b0b1a)))) (q (q (q (w 0x1f6a0c2c04f121a 0x1f7c3f281998566 0x10c5458a0b00fa 0xe5c007825f121a) (w 0x1f840d0807280fb 0x154c02183cb1602 0x20ac0c2890d00fa 0x254c027825f0842)) (q (w 0x2ae41e583ff1602 0x20ac12f800d0086 0x205c3e2407d809e 0x1684399865714ca) (w 0x3ac16085b309ca 0x1a0c31087e107b2 0x2d64546846515b6 0x2b7c3f283d506f6))) (q (q (w 0x10c12f800d1122 0x1f7c2778199121a 0x2b7c1bd87e51516 0x61403e889107aa) (w 0x2434210800d0086 0x20ac1cb800f04be 0x58a0c2c04f065e 0x10c105820d179a)) (q (w 0x19da0ccc25f121a 0xdec0cc85930c02 0x6143d4807d07aa 0x97c027882b065e) (w 0x13e0068043121a 0x24c1708007008d 0x23445da4047847a 0x1edc3c380b70712)))))) (q (q (q (q (q (w 0x10e43ef85e50fce 0x3c1a383970aa6 0xf1c0218b010fc2 0x1f6c53e8421009e) (w 0x10ec21e8b0112a6 0xf1c269800d0086 0x13a03ec04f0fca 0xffc03e4093813a)) (q (w 0x266c59c407d8126 0x28c20e40938b62 0x1c6c15a86c1118a 0x178c3ef80470606) (w 0x94c00784210bc2 0x15b43ed80930086 0x244c3f089530c4a 0x2c0420483ff0816))) (q (q (w 0x1f42cd8bd1154e 0x134c1e383d309b2 0x13c0068043072e 0x1e1c05b87b6808f) (w 0x1edc4a0826e80fb 0x1f420e86d50d2a 0x17842f187df0606 0x10843178093043e)) (q (w 0x3c21e83ff0812 0x10ec02182f91602 0x1418940a3809e 0x165c0c8811f0a1a) (w 0x58c3ef81a70a52 0x15b416a84390a82 0x1f1453e86250aa6 0x1b6422d80eb01f6)))) (q (q (q (w 0x108436886cd135a 0x11c50b840905ee 0x13c43f0800f068e 0x1f6c05187e507c6) (w 0xbe41ff8b0112a6 0x10ec021800d080e 0x179403e411f809e 0x2aa43ef843d161a)) (q (w 0x1f94210800f023e 0x2c044a987db0146 0x10c006840707fe 0xaba051c2f9009e) (w 0x2ac208fc1d703a6 0x11c422a41858926 0x1b342a986d914fa 0xd1c554843907c6))) (q (q (w 0x10c3ef81850fb6 0x343ec804f0842 0x129458541918fc2 0x1a5413887b68343) (w 0x250403e8b0d0daa 0x14343ed85e502ca 0x13c419a832b030a 0x2c040c882fb13ce)) (q (w 0x34021862f0342 0x13c3f280a30842 0x64602789e5030b 0x10c0c884a51649) (w 0x6160278185008e 0x28c02184f30c9d 0x11c0c2859b17a2 0x14a42174191866a))))) (q (q (q (q (w 0x26bc02381910fbe 0x11c2c880430c4e 0xa3418188ce8323 0x1edc00687d90842) (w 0x7fc49241cb830a 0x1ea42f181ca83d3 0x6442b589e70f0e 0x7a402781850086)) (q (w 0x6442b580a305f6 0xd2c00d41cb8086 0x34469838d073a 0x197444b87870f32) (w 0x1db420c86d50da2 0x178c181894100fa 0xb741ec85e10fbe 0x173412986250126))) (q (q (w 0x2f5c492820d02c6 0x279c17d83350396 0x1f840c8856d0ad6 0x1f6402180a30842) (w 0x6142cd8bd1001a 0x784313401b809e 0x221c62a8a6f0a52 0x6c54e864f0ac2)) (q (w 0x2f4402180a3008e 0x61200dc1850b36 0x2a7c0c940a38bc2 0x1f420e8b170daa) (w 0x18bc2f187b71282 0x18642c841918fb6 0x1f7c18181910397 0x1f841a380a309da)))) (q (q (q (w 0x110c54e83350fb6 0x6c23888b10926 0x6142cd8bd10fb2 0x10840068043008e) (w 0x176c484401b809e 0x1ca051c01b008f 0x108405187e5137a 0x28e1a3801b1212)) (q (w 0x6160a783c909bd 0x10620f0c3770265 0x12940f041e994be 0x13c21d802305f6) (w 0x1dc00d80431212 0x242421d82fb094a 0x28c3ed804f0046 0x4ca03bc0430036))) (q (q (w 0xbec02184a50ace 0x1f8401189090876 0x13c00d800f00ee 0x12a40a984dc8037) (w 0x13e468841e8047 0x4c426e4077870e 0x10c00d825f0926 0x65403e80768147)) (q (w 0x5341cb85dd0bbe 0x136c00684dd067a 0x11a41ec89090036 0x10c12f84930146) (w 0x1dc0238aa480ef 0x136c26e814f17d2 0x6c00680430926 0x139451d404784be))))))))) (q (q (q (q (q (q (q (w 0x317203bc3e30e36 0x1f82051c14f1046 0x18842a585b300ee 0x22c426d83d7140a) (w 0xea402387db001a 0x1f7c4cb87e30eda 0x28c2ed87e50bba 0x2424021801b04be)) (q (w 0x107c64886d08263 0xea426e814d00fa 0x1f7c2ef87e30eda 0xf8c00685dd032a) (w 0x97c05185db0fca 0x1f6c48480430036 0x292c3e24133808e 0xc7436681c50db2))) (q (q (w 0x299c00d8607083e 0x12a43cc87e31212 0x7860d3804304be 0x22241bf83310c09) (w 0x15a430c81e100fa 0x1f842a585510aa6 0x4c409984711566 0x1f7c0ca87e507c6)) (q (w 0x17744cb85db0f6e 0x1f6c484800d0bbe 0x28c3b683a9008e 0x1f8c021801b04be) (w 0xe1c39d84548263 0xea43ed830307c6 0x1f8c00d80a30eda 0x10c12f8471067a)))) (q (q (q (w 0x24245e88131008e 0xd82039c90900e6 0x1cc26d8373006a 0x6c00680470262) (w 0x2b4070404784be 0x12a40a484dc80e7 0x4c644c8c5c815b 0x17e404e81cb1789)) (q (w 0x2f7420e41338b9e 0x138c27d87010da6 0x173431182510326 0x7443d4829702c6) (w 0x250403e850f0a5e 0xc0c2f185910f6e 0x2f1445889c70fbe 0x5343f28913013a))) (q (q (w 0x2434021801b0262 0x64e02383e317a2 0x24c04482530151 0x72e25085cb0822) (w 0x250413782630d21 0x6442f18bdb0826 0x113431784f309da 0x2f1423887e1068e)) (q (w 0x87c48680470036 0x186414683d90126 0x5342b081cb178a 0x24343f280ad0262) (w 0x2f4402181930036 0x2eec02383d907c6 0x248a049c3e30fca 0x2d044c58ba30a06))))) (q (q (q (q (w 0x2cc417081db02ba 0xdcc4a9856114de 0x11944ba8bc509b6 0x24343ed80ad0926) (w 0x64600d800d0086 0x69c29f8b21097d 0x42c04484e5057e 0xb8405487ff0ffa)) (q (w 0x154c2b6825b12a6 0x104431086251322 0xe5c1e3809d09ae 0x17745e880ad001a) (w 0xf6404981910266 0x6c0238131029a 0x221426d40a98086 0x6c26086070152))) (q (q (w 0x31da054c0930086 0xb8457581df0ade 0x18844d786270b9e 0x40c542800d0086) (w 0x34232846912ea 0x96430241938086 0x72e00d804316e6 0x1ea42ee86810fbd)) (q (w 0x7fc023820d03a3 0x1f7c27280b283c3 0x1f943f085dd0362 0x28e41c440b38f52) (w 0x138c19e82198b46 0x16cc059898b0a9e 0x82c0ef81d90c46 0x7fc11481e102c6)))) (q (q (q (w 0xfc54187b7072e 0x176c3f287c50bbe 0x64c46a852b0396 0x64405480430fb6) (w 0x87602383d90126 0x2edc01d81c11279 0x8ee089846f05b2 0x8f6003803b177d)) (q (w 0x221c512839703c1 0x177c3db823d127a 0x44c237823b02c6 0x176c00681cb043a) (w 0x1f6c0c988d50a56 0xf6404981910152 0xd8a10ec043008e 0x10c24d800d006a))) (q (q (w 0x1f141338bb0849f 0x93c237810d0226 0x177430285df04fe 0x176c10e85610c32) (w 0x1f6c0c988d50a56 0x24c0c885e90152 0x15dc00d804307b2 0xdb45d84093808e)) (q (w 0x18640e785dd0c0a 0x14ac2bb856d0c3e 0x2a6021890d0036 0x82c31185b30165) (w 0x7fc0f0816303be 0xfc54187b7072e 0x176c05481cb0bbe 0x11c0c988d50a56)))))) (q (q (q (q (q (w 0x4440868043121a 0x152a054c1130f8a 0x2a42b0821d932e 0x10c486804708de) (w 0x8a427182188153 0x188c3e2898b0b66 0x58c0ef823b03b2 0x177c1cb87b703c2)) (q (w 0x15844438a250396 0x14ac2ed87e5001a 0x2434023819311aa 0x786054833d0086) (w 0x93a10cc59d0f51 0x11c0c980a903c2 0xbdc1f940a9921a 0xd8c003890d0bb6))) (q (q (w 0x3402185610ad6 0x58c11e80448327 0x293430282550bbe 0x64c17d85cf0bba) (w 0x15dc006846306c6 0x15842b5856d0bd2 0x10c486801b0bb6 0x189457386048327)) (q (w 0xbec46a85cf14ca 0x10c5be890d0036 0x1ea40cf804c83c3 0x73c022836d02c6) (w 0x187c00380911486 0x177c55883f3012a 0x15dc00685dd0c0a 0x6c2ed85610bd2)))) (q (q (q (w 0x78417b8b7d121a 0x6dc021856d0ad6 0x340c981e105ee 0x15842b5856d121a) (w 0x8a44b240458086 0x13943db87c50606 0x1f7c2ef87e51586 0x149446a8ae102c6)) (q (w 0x114287852b0a5a 0x11c2b685610fc2 0x2a4021890d0126 0x29b446a830e808b) (w 0x136021890d0a56 0x189c04ac1df0b25 0x67e021849b0327 0x2ca0c9c1930085))) (q (q (w 0x1edc0ff820b18be 0x188c2d985df1506 0x29b40c9845d012a 0x10c48685db033e) (w 0x87405941938f8a 0x2a0c2d981ff041a 0x117424f82e10c46 0x177c3db87c511aa)) (q (w 0x72c2ed819302c6 0xe22059c90d0086 0x225c2c8819f872e 0x16945be872f067a) (w 0x188431385b305c2 0x177c3db82290166 0x1f940e587c50326 0x2a4022804d0bb6))))) (q (q (q (q (w 0x10c48680470126 0x7fc0cc81d08167 0x11c2c88593072e 0x1342ef87b7121a) (w 0x64e4868045008e 0x2aac04b81f7057d 0x164c4cb854b07e6 0x44c0c9845d092e)) (q (w 0x11402685db0166 0x243402380430152 0x1a9c1908a10808b 0x1cdc21c83030e36) (w 0x1b7c22d845500c6 0x1c3c38987430d8a 0x15dc30384e50a7a 0x1f941a385e9008e))) (q (q (w 0x136021890d0bb6 0xdcc1ba8b1308ad 0x34021854b14c6 0x323c5a84063921a) (w 0x16cc0b1830303be 0x10c3138621135e 0x18c3f084e50126 0x1bc3ef859b09de)) (q (w 0x11c022890d17a2 0x18842d980768153 0x10c054839700ef 0x18c3f087df0fb6) (w 0x2f442cd806f09de 0x2a60238045121a 0x1f7c3ed80770085 0x1bc27780630fc2)))) (q (q (q (w 0x1144868bd10b36 0x2a42968a97008e 0x264a03bc047121a 0x14042d384c504d6) (w 0x216c462892f161e 0x1b6c1818ab3162e 0x1dc23884550dba 0x18c3f0834709ca)) (q (w 0x1f7c3ed85e90126 0x2f442cd806f09de 0x18e0238045121a 0x154c2b0804d0fc1) (w 0x1f6c03787df00c6 0x24c0238043008a 0x14ac2c487c8808b 0x11c40cf84da809b))) (q (q (w 0x1c4c36286df08aa 0x1f7c1a384e50a7a 0x1145e885dd0aa6 0x1f843ed801b0126) (w 0x18e02180470ac2 0x44c532823d0801 0x1e9c302825505c2 0x2f142ef85cf105e)) (q (w 0x158402680630926 0x6c056800d0ada 0x1145e8859b0086 0xd1c4f5404d808e) (w 0x6c099804680c7 0x2afa037c043008a 0x9643118593012a 0x6c021806f0c0a))))))) (q (q (q (q (q (q (w 0x286a037c04d008e 0x13403785f90a56 0x1360218047008a 0x154c2c8850f0295) (w 0x26b402384e50a7a 0x24c1a384550dba 0x9c417e89c880df 0x1edc4a0807d083e)) (q (w 0x149c2f280778c5e 0x1a54462806f0fbe 0xd1c22a86e10db6 0x135c46487e109e2) (w 0x24c00684711162 0x6c0238131029a 0x1f6c2cd80450086 0x231403b406f809a))) (q (q (w 0x1b041c440778d1e 0x24c2f2809580ee 0x11c0268131029a 0x2a602280430036) (w 0x1b141c440b3868e 0x1f7c272853d0e26 0x13c42a983470166 0x18841cb85890fc2)) (q (w 0x11403784db1322 0x166c021801b008e 0xe5c38d406f8fb6 0x11c439784db112e) (w 0x1f8427280630b42 0x3427984ef14c6 0x166c0d080930036 0x1f6c0218047008a)))) (q (q (q (w 0x18e03785b3009a 0xb640b185290129 0x24c07d87c50bca 0x6c0238131029a) (w 0x166c27880450086 0x25602687e1068e 0xb640b1852900ed 0x1b6c3e280430bca)) (q (w 0xb0404a845b18e6 0x4c40a680930d06 0x17943db85b30036 0x166c27880630fbe) (w 0xe5c3ed87e1068e 0x11c04e85d3079a 0x10c0378045009a 0x2542c480a8812b))) (q (q (w 0x166c27880630fbe 0xe5c3ed87e1068e 0x271c4584095808e 0x1ea2059c4db0c32) (w 0x23d40ff81a703e2 0x58c1b08c330a9e 0x1f1410f8ac10ab6 0x1a5403e8b2904de)) (q (w 0x138c2d08733119a 0x2542e9856114c6 0x250405984d7013a 0x18c3ef85e50f6e) (w 0x534049800d0c5e 0x166c0d0801b0262 0x10c0238045009a 0x2842031c06f0b66))))) (q (q (q (q (w 0x1cbc179885b0e0a 0x16842f783250682 0xc0c5a881e90e5a 0x17ac3f3406f89ca) (w 0x1bc64886d10832 0x13404985770606 0x26c43e2406f808e 0x1a6c2358a6501d6)) (q (w 0x2a43db8077067a 0x162403787df0bca 0xb043f084f10aa6 0x100c3d389910c42) (w 0x136c5e2839707ee 0x18c22684930322 0x4c40a680930b36 0x10c00d8047009a))) (q (q (w 0x18e5d4804d808a 0x1c6c03e8303009d 0xe5c1f587db0bc6 0x24c00684db178a) (w 0x6c0238131029a 0x1343f280450086 0x13e03187e10fbe 0x2c5c037c5e300f9)) (q (w 0x124c3ed83470606 0x24c3f0804f08e2 0x6c0238131029a 0x1343f280450086) (w 0x107a027c0630fbe 0x13ec38086d300de 0x143c53184e30606 0x2f145678493094a)))) (q (q (q (w 0x1f7c02785611226 0x3402687e500c6 0x11c098814d0126 0x3602280430036) (w 0x2b2a00dc56d007d 0x12ec3ed40438ada 0x11e58f8604808b 0x1ed2006c00d001d)) (q (w 0x3e3e087cd1196 0x1eca026c8d50c49 0x262c0b18bc303ee 0xd41ba8aeb06ca) (w 0x162c50086210c46 0x265c295852d0bf2 0x22dc007404f863e 0x243ae861b168a))) (q (q (w 0x1543d489430c0a 0x23cc032805b00c2 0x107a007c1ff001a 0xac4007406387c6) (w 0x13c44385910ada 0x13e2ee85df063e 0x58c296800f0b2d 0x17742ef8065145a)) (q (w 0x2354417406f8ac2 0x73c007407785f6 0x14ac2cb86051296 0x177c004810d00ee) (w 0x15842ee804f12ce 0x16c030806f0ba2 0x1be1fa8a6c801f 0x259c037856d001d)))))) (q (q (q (q (q (w 0x27da007c5dd009e 0x213c3ee404f801a 0x249c302406f801a 0x3442740938a5a) (w 0x2a65aa8397012b 0x4e4265806101d1 0x1f741df83c50152 0x95416e825b05aa)) (q (w 0x24c1e085df02c6 0x2032049c61f0c3a 0x1fec07a85db170a 0x1ef43cf87cb11aa) (w 0x4fc42740a9801a 0xb7c16c8b550152 0xefc00682c10126 0xe5c1e283c10bbe))) (q (q (w 0x245a281188127 0x1e44da805b00c2 0x1ea43418553001a 0x262c2ef83bf11e2) (w 0x19404985db09de 0x2ce2b086828153 0x1946288add1459 0xefc04980a90166)) (q (w 0x2a662886248127 0x1bc0b1829b0c51 0xe5c1e081eb11e2 0x15b4054804704aa) (w 0xf142ef8c510c42 0x11e03287a90126 0x1f7439282db0231 0x251403b8079136a)))) (q (q (q (w 0x264431085530bb6 0x19447887a918a2 0x11c23880a900b6 0xefc1e0800d0bbe) (w 0x3e2ee800f0776 0x11e2a583731429 0x189a037c20b173d 0x15b44c5897703b6)) (q (w 0x168c497875a80ef 0x3e00787d88127 0x2a62c388470e39 0x210a074c00d00f1) (w 0x3437c40fb801a 0x4ce369841e8233 0x2b1a0a5cc2b0c25 0x1b4c07d4191801a))) (q (q (w 0x66600e80e88327 0x1d7203ccb7100f1 0xf142ca419f912e 0x72e329875c836f) (w 0x73e5ec86511931 0x22f20e8c5290b2d 0xcbc03941e1801a 0x58410b407385ee)) (q (w 0x5c18941e982be 0x8764d6875c842f 0x52e2aa86370295 0x78e0f381e303f1) (w 0x232a0fcc14d115d 0x25c120423b801a 0x93e22189f2847b 0x211a12ac1551162))))) (q (q (q (q (w 0x174412e4259801a 0x149c501425d82c2 0x85a12fc8b10942 0x5dc0e8850d0652) (w 0x5440e742178a52 0x6060c0850c82a3 0xaf20e5c3470395 0x3431941cf8202)) (q (w 0x99e48c87ae84c7 0x1f7a134c71f09b9 0x15145004277940e 0x9ee4cb84ed13b6) (w 0xa4621184290d61 0xa562f084f10a19 0xa6631c8487109d 0xdc14ec00d10a1))) (q (q (w 0xc0c5d78842854b 0xace1f7893c8563 0x4da15ac00d0eb5 0xecc46f42b79152) (w 0x5bc28042cd875a 0x9e415f42f389d2 0x87610e854284f3 0xbf62ad81c91531)) (q (w 0x168a10ec00d0439 0x344e2430d8b6a 0x5742b68922861f 0xc5e114884c8627) (w 0x210a188c3110a19 0x195459443198c6e 0xc7e580800e863b 0xd32190c00d136d)))) (q (q (q (w 0x2ba44c843298ac6 0xcae1df897b11aa 0x1c08a88791279 0x31540ce8886865f) (w 0x24404580e4833b 0x8421f829b07e6 0x8e2198c2f705ea 0xb6c0e7433b8292)) (q (w 0x38c19b899c839f 0x110c57840df81be 0x7245cd40e3887a 0x11ac4b8846e866f) (w 0x1c8425881fc867f 0x139404942318462 0xd361d2890e8127 0x1fd43f886bb0fdd))) (q (w 0x3415843538fd6 0xd6e49088068563 0x231445e8bf50835 0x54c63543658eb6) (w 0x18a1b3c6511456 0x7442140638606 0xdd65d7836d801a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,129),(7,1139547611097399374),(12,9150620989088540393569),(13,9335174030109359808685),(14,63),(17,1139534415279661201),(19,557135888315051691075982991500),(23,52176945458194211648724393209652174875),(27,516155),(28,74962256289190918019350625),(30,74961887142613322904313953),(31,1121528814205796553),(33,1139543211641249949),(34,12323479010009252757583),(35,8707921672962785812686),(38,1139544860841803964),(39,3383355),(43,1187918),(46,842274297670394003),(49,12618090917005437296662),(54,76170997623352613229904026),(55,1085470876840091821),(56,4722884447410435112986),(57,4239521313466557384883049461858440),(59,9335137998015013953709),(60,4722888963653842223154),(62,12215058455),(66,1504317179809054790),(67,100615851294873),(73,38689906390266022138986546),(74,436899746759032864),(77,17833685210871661313736710),(78,132506252378321),(80,1058470171944280203),(81,139103322177681),(82,467997858884264306003884032134),(83,55617266144289887205113992),(84,4722875446807511941168),(85,66498742218954119836795020),(86,139103322177693),(87,1558308699096301594),(89,9335137998013873062076),(95,1139544860908814445),(100,128658296430691),(101,1135030266030686301),(103,901257829322032526695904673803),(104,132503029792784),(106,114852675792889122365546525),(107,123709555318944),(108,1094477526070542490),(110,12416393279),(111,66800678634040638034854036),(113,76473708765686172778963097),(116,3407934),(119,132503030800430),(125,3506238),(131,4243124977508542398470),(132,8080516178031825715357),(140,279253966913945622),(143,1414190210337841178),(146,557138306314228841378277933192),(148,9298172442926029996188),(150,3911169165215450349574),(151,8301994203254759858316),(152,1139543211977146528),(153,235850747658262),(154,1013428677307007133),(158,139100771582109),(159,85771571437601),(165,4612208498113751007292),(168,132506251927705),(170,123709823328401),(172,911232676960712175905661231149),(173,222104838832168),(180,31131758528153741401669642),(185,10847144907794660253719),(192,8560329705973257519281),(193,102814606057617),(194,123709823811729),(195,13577366650333239574576),(200,522480785270915134),(201,2809918),(202,15436726343),(203,8597218666330316988586),(204,416),(205,1094499518719279258),(206,1139543212648169641),(207,22482518078),(208,9335169527061703041229),(210,1053962723153674387),(218,13355924648406880313355),(219,1085497266461343889),(220,32038452888361113923944458),(222,1058442681200779430),(227,71031291808897980798419078),(229,38689611206323248063561770),(231,139100771664029),(232,1085494517749383337),(240,436899747295903776),(241,1067482316853862573),(242,136905037275306),(244,131953543487662),(247,995415378242396298),(252,139103322103961),(267,72846304045470238884880553),(268,132503232192558),(269,1085484072322023622),(270,481939041164967978),(275,93694038682141518159069203),(279,6936818045460759527558),(280,72844680538322124993282214),(281,9335169527061702738093),(284,123709823721632),(285,56628540211247),(286,1089987120515678387),(290,1360182749138649126),(292,614091105900292572028834799814),(295,123708548259985),(297,139102986346675),(298,139103321661585),(300,3383358),(302,9335174029561348718773),(303,9335137995815923720368),(305,3539006),(307,12766236898774325248026),(308,1013430327178756256),(314,9150688575525389566132),(315,13208904651218371756102),(316,842273747042099354),(317,8892366596250829185224),(326,1990758),(328,224306882355276),(330,1053969871657287846),(331,9335169526511208620205),(332,4612122911575868964893),(334,436897547735777312),(336,623994626140594960057253593254),(337,8929070911221921120426),(338,436897547735752736),(341,1414163272303001642),(342,1414163272303001626),(343,1414163272302936090),(344,463919145432891414),(345,73450877604216796861325450),(346,3440702),(347,87971467542662),(355,14314948153214964662301),(358,1747449987371507729),(359,6936818045462168944774),(369,102816753819818),(371,842273747646120104),(372,1139539913509036205),(374,15033630809),(377,886472062269703258505560317959),(382,73148682898672904771354763),(383,1990710),(384,67797402372312750923445173886997069834),(389,103375185313602399072010312),(390,13651153631026661310514),(391,481918149437308975),(392,8560329705973458714759),(393,9335169526511208628397),(394,128108541304966),(395,4722884429266077171738),(396,235303877877822),(398,12654984380961251581974),(399,9335174030111171772494),(400,279249568330498086),(403,103366643679386),(404,9187564045424398033101),(405,9335137998014544224463),(407,8634062628076712738963),(408,9187568535829147361433),(411,129205234262155),(412,1049431081818857606),(413,123709823721629),(415,76170591763467142023053466),(417,100616052621465),(422,37783101309056311812931632),(423,32039633624114613744893979),(425,916148777717380262761379512370),(429,8634112177563386011744),(430,129207784562827),(434,542264285573855104045215383574),(435,1121520015696437393),(437,1504253408134668358),(438,428),(442,5906153494),(447,136901614207129),(451,1504246261309063238),(452,183623811194954),(453,183623811194950),(454,183623744045126),(456,4464548965584470523936),(484,123709286916241),(496,37783396502006285545832488),(498,3357681263619953197062),(500,103375628089504463544025158),(506,1121528814205788361),(508,921139219441970303187357696050),(512,73148646149313139567640714),(524,188022394601542),(525,188022394601494),(526,188022394503190),(527,188021991850006),(539,626472622208528154501192302766),(543,136903761952921),(548,136354476007629),(554,1558296054712647754),(556,1558296054712582170),(559,9335169527061300076717),(566,990912328102002771),(580,9150593952648576835612),(583,594254744909323559267631226918),(590,121510733349021),(593,138548934877277),(595,1121520016233332893),(603,7140032177226189398194074076061728),(606,38689574245281106435366974),(607,183625354707023),(612,12987084341976316444752),(614,12987084341976316444704),(615,7140022261010161706786314215194656),(616,12987084341976047943712),(642,76171182140359338062487722),(643,1049465718582927530),(653,86322065784966),(654,1058448728716075162),(655,7627077366491404415415201427030088),(656,576493741612023834),(684,13577366650333038387277),(685,129205167079563),(686,63140926257732844179407098236942032968),(687,76473450479738993033724076),(696,626471413208890032881357258924),(698,9298240006267967209642),(718,132503232192687),(737,63140926257734053179022696360545189960),(738,21270163250965454835942610632910028832),(746,1080977169931051089),(776,114852565094406981922807837),(788,123155504037921),(790,9335151511563212128460),(792,138554573062273),(793,28992077886),(800,213856219643910),(801,12282159242),(802,13208337187767436369967),(803,3911169165217732329512),(804,222652312666118),(805,224851335921670),(806,224853617901608),(811,3547451),(815,13651108582384392953911),(818,3318049),(819,216057524879400),(820,36271648783040158756298792),(821,220455571390504),(822,3187043),(823,3187015),(824,1138734),(826,233651523108934),(827,1139544862318362829),(828,139104060383445),(831,4722830387719816208426),(832,3800389610588757950511),(833,1139540462124204220),(834,120410617757883),(836,1139547610023592096),(837,3383607),(838,4464548963385447268384),(842,3547447),(844,576493741612089370),(847,14020088512500852293692),(849,218258695880776),(852,12987016787981636993041),(853,222656742391880),(854,4169401060405654708298),(856,224306009833544),(857,111227595520068409375907920),(858,4612122917624927993888),(861,13651108587333000847410),(862,12359895052267089952816),(865,4722848418062922276926),(866,3514703),(868,186372858675272),(869,3383639),(871,1139543761330069661),(873,3514711),(875,986391133134340230),(876,3416411),(879,3514715),(881,1139543212648317130),(882,1053956124809027731),(886,109415387251655096578826282),(889,75264524637605818181296335),(893,1824007880823758854),(895,9335169527061367455956),(902,123707608735891),(907,9335137990317962666160),(909,12322906983029065515087),(911,123709890977992),(912,1085468127255675049),(913,12987052816778052313120),(914,119857237205085),(916,3383667),(927,100616052646035),(929,3449191),(931,11585118278274758623261),(934,4612231017210392854588),(935,7708172398800220013494626989596701),(937,1058466322915647686),(938,4169401060405654708286),(939,9298244509318241452204),(941,28186771518),(942,28455206974),(943,38689869442725882091921470),(944,36573880323514957748928556),(948,8486322008206566809616),(956,58491143595840572172175143684769849376),(957,1139531116342124698),(958,9298275989428407902297),(974,1085496717980590253),(981,316950433453550337362281832470),(985,76473450479738993235148974),(1017,12617998475),(1019,9298244509318174343337),(1041,123709555286161),(1042,1008908579233275962),(1044,95667176218673),(1045,14832836817),(1046,9298001285247925452954),(1048,3449209),(1050,103372086810108639601950742),(1052,123709823844505),(1053,316949224343182217754622492704),(1054,76171219020328988810018988),(1055,824245053807550609),(1056,842273747645841542),(1057,28723642430),(1058,23287824446),(1059,27717009470),(1060,4722911475605067776056),(1061,13909362977973501091862),(1064,4722803380417380991008),(1065,136349642858551),(1066,37783396492986988307562525),(1067,3099395317540793450536),(1068,4722911482202137542712),(1069,3481959),(1070,38689869460746876463071270),(1071,842273747041992855),(1072,1058466873409667279),(1073,120410617782426),(1074,1013430323420307610),(1076,38689795660246588066226193),(1077,38690090848697359413002288),(1078,91277699689437103546294314),(1080,9150404784419448447030),(1081,113643749973274493660364825),(1082,1360145915297792047),(1083,7708187196958688130282974519984208),(1084,1053958323832209555),(1085,1094477525801844870),(1087,129758144053387),(1090,121504357154906),(1091,1139543212648366288),(1092,123709018415257),(1094,2596457950851484390713205973286944),(1096,1008923428546789520),(1098,3514721),(1099,3481935),(1101,1540350927046377494),(1103,3416379),(1104,8264992611671437213754),(1107,129205167022126),(1109,1013431426891784399),(1110,1139534415280070816),(1112,139103322218696),(1113,1062978719843835950),(1114,1695790),(1116,13892731014),(1117,4612231017210124419128),(1118,4722803382616941117472),(1121,14698111110),(1122,3449175),(1124,626470808782878213465190285513),(1125,576517380843634735),(1126,3547439),(1130,139103053766856),(1131,1117015865104736310),(1132,11437499272096421175334),(1133,3416445),(1134,120409141239968),(1135,213310893555784),(1136,76171182126839191989092411),(1137,120407261913235),(1138,102815075868819),(1141,12550627462),(1142,1058448728581857446),(1143,1196110),(1147,12987084341976316379168),(1148,3383631),(1149,2892111),(1151,1139543211977187537),(1155,1896072624640409638),(1157,8301989706252201984112),(1161,1139544312227045589),(1162,1035947768780996691),(1163,1053957225595887754),(1165,13208413754460270542886),(1166,4612122917624525439038),(1167,139104597278893),(1173,129206173802669),(1174,534854175943384603354314457224),(1175,3449203),(1177,623996742093032377855052742828),(1178,623996742093032377854448730280),(1179,86321998798998),(1180,76473487157030168680571050),(1181,8486322025807343861928),(1182,8634062630277010899082),(1183,9150566911255912357917),(1184,136351656902713),(1187,8486484158686758821927),(1188,38690090848697359949873208),(1189,102816753819802),(1190,103366643802282),(1191,1058469622188712090),(1192,8633918497494601515146),(1193,8634067138824709456076),(1195,1918659564040838266886),(1196,32340684347767820887670790),(1198,3416435),(1199,120409141239986),(1200,11142315339769518088230),(1203,1035948324778795213),(1204,100954604024655382099796042),(1205,138546586230899),(1206,13651153631026661179442),(1209,102261762416683),(1210,120960977617083),(1213,132505379938511),(1214,13356005721448725102666),(1215,85770296074299),(1216,13208332681419029930031),(1217,129207784136843),(1218,72846488503903778604712080),(1219,15772434571),(1221,1139543212648317098),(1222,1139514622124327080),(1223,139102985822269),(1224,1139544862318485724),(1226,11745247370),(1227,2040035),(1228,16242204855),(1229,1859767),(1232,12987016787981905813536),(1233,1117027414004408500),(1235,139100906021032),(1237,990912328639144083),(1238,3481963),(1240,11585073225236054728730),(1241,896306371543924372040243961903),(1242,3416427),(1245,38689205292379185615208470),(1247,84122774093958),(1248,10268893322),(1251,1085497268072218825),(1253,120409074057386),(1254,9298240005718076661856),(1255,1612416766616289350),(1257,1090000317541212365),(1260,9335137992516986142927),(1261,9150670557827942711496),(1262,1058466323049865370),(1263,134704738697416),(1264,851282596235452572),(1265,123709823778973),(1266,136904298930380),(1268,9298244509318241820880),(1270,1139539913509396685),(1271,1139539913509298381),(1272,8670987639222433071242),(1276,4722911452513108901913),(1280,1035942277397692616),(1281,1085495068646342832),(1283,13208413754460270772294),(1284,74960116115567355374223382),(1297,9298244509318241714379),(1298,1139543212648112304),(1299,3099408830539973672970),(1300,4612194984016132833342),(1301,123708816728209),(1302,128654538801323),(1304,981886983818403975),(1307,120960976576539),(1310,1504258905759932423),(1312,70730241049204429214081162),(1313,986399381686542483),(1315,1008927827197239452),(1319,1139544860908806301),(1320,9298249013467222335693),(1321,1540284404378034201),(1322,8080516174183870578843),(1323,27506161805062803942424582),(1324,3357685767219580559378),(1325,10738679943),(1328,13872496542763753201720),(1329,76473450479738995181469900),(1330,120960977551547),(1332,4381495706021261461097490666356870),(1334,9335174027361318961352),(1335,1139543212648267957),(1338,1062978719844114637),(1339,25390357139784017641619466),(1340,139103053611165),(1341,76473450484245341574242449),(1342,9335169527061367455961),(1343,114852565094406983399596124),(1344,132506990485703),(1345,132506990485680),(1347,130305953980587),(1348,120960977617053),(1349,1121528814205984944),(1350,1085496717980950733),(1351,198465338834984),(1352,8855364950236311781438),(1353,8965964399368870273158),(1354,76473192009122789901680778),(1355,132506990739537),(1357,8929066404872709161106),(1358,1139543212648243401),(1360,842269349062525062),(1361,73450877460084016599351430),(1362,1089992070801293514),(1366,9298244509318174605513),(1368,73148646153823889913397452),(1370,534854176828936409132123234440),(1371,1085496717980852429),(1372,132505379938449),(1373,1585335794821406800),(1376,1139539913106481325),(1378,12765583798204147130397),(1380,616567288136508743590943850657),(1383,9335137998015416770772),(1384,8265069165717538734161),(1385,85768416796697),(1386,10738647067),(1387,8892393620597372199057),(1388,130306826453197),(1390,1139544862318100653),(1397,1139543210836074669),(1398,1121523865061097589),(1399,13651153627726985224245),(1401,129207784521867),(1402,1040445877025063113),(1403,767558189680284468151704805398),(1404,121510599155912),(1407,76171514199766512648708300),(1408,1139543212648243404),(1411,76473708761182573486997692),(1412,1433678),(1413,9335169527061703000269),(1414,1540294300586934294),(1415,1540294300586934342),(1416,111225898316026437949849648),(1418,100616052621459),(1421,9335137988668561154249),(1425,8892375600151817486536),(1428,11437499272096421175318),(1429,1121520016837714127),(1430,13355924648408021327914),(1431,102816485294234),(1433,1058449279075868826),(1434,37783101309046415067316241),(1435,120960977551507),(1437,63145347830456800377835441619514777626),(1438,8670987648019868237962),(1441,11437526291494759424041),(1442,103366643761299),(1443,1085497266528559277),(1445,1139531116342476954),(1447,1085481323207401670),(1451,1950092726733496362),(1453,1135011021960085660),(1454,98416425255046),(1455,114852675792886373519163437),(1456,8929066404873044705419),(1457,4543794596931473715751632397009032),(1460,38689869460746876731506730),(1461,13651113095329869160503),(1462,129204025663563),(1463,1612416766616289318),(1467,76171182131347188388020378),(1470,139102919409821),(1471,133055739748498),(1472,11585118260682304167978),(1473,84122774159498),(1474,4722884429816101527578),(1475,129207784546474),(1476,111225898279992691517685777),(1477,9298140851200600817696),(1478,123707608768662),(1479,1085496717980573866),(1480,1504264404458922058),(1481,113257281757265),(1482,13577731441903123890273),(1483,103371644061172647422713878),(1484,1504258906900783121),(1486,111225787599529898527817745),(1488,9335169527061367193780),(1490,38689795628726339617931296),(1492,1892466),(1493,1433746),(1496,1196078),(1497,1499238),(1498,12618117945200270843926),(1500,15435685959),(1504,1139547611231781052),(1506,1085491220020134100),(1507,1139544862318485692),(1508,71032730812578761746538634),(1509,7651057735),(1511,1089991518897520779),(1512,2039922),(1513,13355929156955920621615),(1514,9335151509361906786461),(1516,1085491218744606873),(1519,94909975052706117683920943),(1523,136354475475033),(1524,1080981022584717456),(1525,1013430327178821832),(1526,12281716825),(1531,108203104088588605979025455),(1532,9298086833846011830353),(1533,76169927396920719559073873),(1534,1499250),(1536,9298240006267967250602),(1537,120410617364555),(1539,1139513522210095258),(1540,846779546028318867),(1541,8486430115490425069607),(1542,8265123242997524987979),(1543,131951059410991),(1544,88519075405915),(1545,1824026575072108616),(1546,23690477630),(1547,1837537373954220104),(1548,544988887400448062),(1549,846779546430816403),(1550,15089702393262884872232),(1551,1842038771873669164),(1552,13208918152119367163951),(1553,129758144315435),(1554,1914089222441812010),(1555,106390084321065885076029457),(1556,1058466873409659027),(1559,4722848400468722704410),(1560,1035951624051876045),(1561,9335137998015349260457),(1562,1135030259722166361),(1563,1085497267669598384),(1564,10201538649),(1565,76473708765680674817704089),(1566,1121528813467541680),(1567,8670987648019868377263),(1568,1121528813467697312),(1569,103916399558813),(1571,8670951612624504545455),(1574,117581244339748101895807014),(1575,9187564039926302974112),(1577,8195009592078595304595239553302568),(1578,1139543212648169648),(1579,132506252443793),(1580,1139540463197847709),(1584,8633913992795529773222),(1585,1085497268072161425),(1587,1085495617529675945),(1591,1121528813870096557),(1594,13208891130521602940975),(1597,986403780672307293),(1601,98967926169768),(1602,128105185681579),(1603,1035911484024823897),(1604,71032730817082911062605962),(1606,120408805474451),(1609,9799082118),(1610,9150598484838728335512),(1611,8892344074405005230233),(1612,1085491220019675289),(1614,1504264404861575185),(1615,1139534415481405600),(1616,1504264404861722703),(1620,79171347030041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202a1bdcb970fd5 0x15321c0c5d515a2 0xea41c54385838a 0xe9605b841c872b) (w 0x142413d43b3885a 0x2adc1aa83bb0436 0x22c210dc2f505f2 0x22b464f84df1636)) (q (w 0x1aec3ed427b8782 0xd563f087df0fca 0x1f843ef80930fc9 0x58449c4093801a) (w 0xeee6338a028773 0x13617b85cf0099 0x165a1dec42b0999 0x7045c743c58a5a))) (q (q (w 0xf2e24d8b0a878f 0x278a1e6c0fd107d 0xbac43643eb8952 0x35631a80d487e3) (w 0x21ca01ec63d0079 0x1c52043f78c6a 0xace00382b287ff 0x29420f1c1e30709)) (q (w 0x18f441d440993da 0x6600680188817 0x1ca208c6350f55 0x111407140738666) (w 0x107631a888c81c7 0x85a217c63b10d5 0x1c17e4217841a 0x24e00e809285fb)))) (q (q (q (w 0x123a21cc00d1411 0x17a401e4457803a 0x116e31d8948807b 0x2f3a175c2eb0cfd) (w 0x18fc5d24463822e 0x10e600e843888f3 0x15ca036c1c500d9 0x40c49b447d83ce)) (q (w 0x102e215840a88ff 0x212246c2c916bd 0x67c64e448f867a 0x21445fd88bc892f) (w 0x12c612981628937 0x11c2ca8c850b21 0x2162023cb870ac6 0xb6c54944b58512))) (q (q (w 0x2e4447d89a08973 0x20244e681ca8977 0x131631887fb0fda 0x298a265c3470711) (w 0x3460a44d3808e 0x1066181841889ab 0x135e2358b7f08dd 0xc5a0a0c14110a1)) (q (w 0x26443f444d9801a 0x2662276c47108ee 0x20ac59144f58b36 0x4fc3ee4501880e) (w 0x14265c987e2827f 0x305a1e2c20d0789 0x143626684d1073e 0xd9e25383cf06cd))))) (q (q (q (q (w 0x12a4011823913bd 0x8e60c98b0c8047 0x21521e7c6f317d5 0x1af425f45258452) (w 0x34c20f45318a22 0x1a02299c3e3161e 0x2c443f34205840a 0x150e00687e30fbe)) (q (w 0x1c22a5c00d0979 0x343ae4071801a 0x1f922b3c85b0ac7 0xea42a145699782) (w 0x150e3f1876d0fb2 0x281a2b5c6750eb9 0x3822b7c30309ca 0x7ba070c0e704ae))) (q (q (w 0x15b44e340e7806a 0x34422826684af 0x26c44c78b6a84cf 0x30ca2b9c95d113e) (w 0x17940494579841a 0xae410f8ac10b66 0x247c16c862703ba 0x1d6c49783548afb)) (q (w 0xae410f801d001a 0x124c2f281dd05b2 0x177c5d041dd8afa 0x77616c816103ba) (w 0x178c0ee85df08bd 0x1db46078b9c83bb 0x6bc175445f8fc6 0x89e05c82268afb)))) (q (q (q (w 0x1b2c3458af70835 0xda41b8853c8b07 0x63c0c484fc86d3 0xca617c83288313) (w 0x1f72023ca8d008d 0x21421b8c78715a6 0x6c41f8453d8856 0x161e0fe87a887e3)) (q (w 0xe322c4c01d04c5 0x340cf458d8d8a 0x67410a419f803a 0x30842cb45a198aa) (w 0x232c3ad81ff0e86 0xe541c587e3072e 0xc0c00e800d033e 0x16a64428a64833f))) (q (q (w 0x23bc1f7810d13b9 0x2ee42b5410d8fb2 0x17842b5c01d001a 0xfbc237833d0b5b) (w 0x14402580091186 0xcf42d6810c8b5f 0x178c17587b68b5b 0x1ea40068551034e)) (q (w 0xfbc2f087df1756 0x66a2d6c5ad08de 0x16b4275856b067a 0xbfa0cdc00511de) (w 0x1d0c4f884e31302 0x13cc2b5875b067a 0xa3400e87a9001a 0x230c089803100be)))))) (q (q (q (q (q (w 0x13ac2d6428d821a 0x1a8c06a85c289d7 0x125435c85530f32 0x1f7444283510a9e) (w 0xe741d180290066 0xe2c20c8009074e 0x1b4c1ec83ef08e2 0x11bc235874b0d8a)) (q (w 0x15ac19e88471086 0x66c27587df1772 0x3429b859b051a 0x16bc3b6844d003a) (w 0x67c3b64029821a 0x14447787a905fe 0x17843ef800500be 0x43619e856a81ab))) (q (q (w 0x1f620cdc87b0a39 0x93c38f419f8ad6 0x43608687d8849f 0x1f6c3f083470ad5) (w 0x158453a8a62851b 0x212420a827085ff 0x13f427486f7183e 0x18cc34a875d10b6)) (q (w 0xf0c1e08c0e86a3 0xe8e28d8136873b 0x30620d1c1a30671 0x3429e433988ee) (w 0x5061d381408787 0x61a1f7c10314b5 0x23ba0c3c7e3181e 0x13ae00284e98706)))) (q (q (q (w 0x29a20dc6d30835 0x25ec12440a7851e 0x1db435487e2851f 0x2344ee451b8fba) (w 0x16cc205408d8122 0x1416282854c8a7b 0x201a0f1c1e30ae9 0x52439f45ad990e)) (q (w 0x16c60a683428b5f 0x15c22e1c1a30c09 0xf24011812f0082 0x8e25484df1456) (w 0x7423d83db0979 0x4be0e281e28083 0x78e5ec871f1931 0x31042488c4f0e3d))) (q (q (w 0x12464c38c8888f7 0x12f616c856d0c4d 0x31542d081df0c4d 0x2bac11944df8ac2) (w 0xa2413845718b42 0x1726285879c8b43 0x26421d2c4310749 0x289405945cd8e2e)) (q (w 0x2a0c34185948167 0x148600685208b9f 0xf2227c44f070d 0x31520bec17b02fa) (w 0x162c0cb40b38166 0x174e00688488b17 0x1e621bac43106e9 0xb2c3a645d581ea))))) (q (q (q (q (w 0x52e2da814a8bb3 0x176e31b82cb0d31 0x158454e86790895 0x2e1422880788897) (w 0x17862da82290e9a 0x11ce239847511bd 0x210c36284c7097d 0x113e22784c888eb)) (q (w 0xe341a382f307c9 0xe7c1cc88df0cda 0x1d7444a885b089e 0xf6c1f1801d06da) (w 0x28dc03c42f38606 0x1ca18bc229062e 0x8143f643db8182 0x201c3de87731016))) (q (q (w 0x135a1f2c3810f5a 0x1342227c1131486 0x2dc41a44c78c7a 0x22c464b45e38f1a) (w 0x11a22f5cbd90262 0xcb414745ef8926 0x1662147c53505ee 0x11c42b9432d8a5e)) (q (w 0x8161d482048a5f 0x14d6139869504c5 0x1f8a2b9c4630801 0x52e3f487e10296) (w 0x1f8a054c00d0151 0x29641c4427784ee 0x6f610581bc8bf3 0x13c22ebc59b0bad)))) (q (q (q (w 0x166c12044f18b36 0x134600684d08483 0x1f92266c00d0999 0x342fa45cb8b96) (w 0x17de00685f68beb 0x17ca2f8c00d0be1 0x166c1f945f3801a 0x1616006858487e7)) (q (w 0x185a2bfc00d0afd 0x342c04603801a 0x181600686128b03 0x1322309c00d11ed) (w 0x166c2f344c9801a 0x16ae2d587e48bcf 0x13ba11fc59b047d 0x166c4d144ef8b36))) (q (q (w 0x185e00689ba8c2b 0x1f9230cc00d13f1 0x166c37f461b9226 0x18ae00688588c4b) (w 0x1d3a28fc00d0a3d 0x166c558462f801a 0x18ce2cd8aa48c63 0x274a31ac59b1191)) (q (w 0x343af46378b36 0x18ee2cd8a7c8c73 0x9d231ec59b16c1 0x3436142758b36) (w 0x193e006885c8c7f 0x8ca328c00d1711 0x166c5d042338b36 0x19562cd8ac88ca7))))))) (q (q (q (q (q (q (w 0x30ea32cc00d0d31 0x3459d465b8b36 0x56600681588cbb 0x1572336c00d16d1) (w 0x3425b455d801a 0x133e00684ce896f 0x171233ac00d1709 0x3443445c5801a)) (q (w 0x19ee00687788cf3 0x118a204c59b0811 0x166c36744638b36 0xe600680388cfb) (w 0xf2a21bc59b086d 0x3417543cb8b36 0x115e006845685d7 0x68233fcaa30fc9))) (q (q (w 0x3643f241a18b36 0x10062cd840081b3 0x1f92151c59b0545 0x340e542b38566) (w 0xbf62cd82fc8397 0xef2198c59b0661 0x341b243bd801a 0xd562cd835486cb)) (q (w 0x24a1a9c59b06a5 0x166c54d40938b36 0x38e2cd80e28d03 0x1e224dc00d0935) (w 0x3424b4079801a 0x1236006848c892f 0x135a1dcc59b0771 0x166c13344d78b36)))) (q (q (q (w 0x12e625c87e484cf 0x30ba298c00d0a61 0x3425a4683801a 0x1436006850c896b) (w 0x1f922bec00d0af9 0x166c2b840298052 0x66e0cd87e48ae3 0x50211ec59b0479)) (q (w 0x340204141801a 0x35606a87e48083 0x17821a8c00d06a1 0x3423a45e1801a) (w 0xbce00682f288eb 0x113a006c00d062d 0x166c2f143178b36 0x15ce2cd8572889f))) (q (q (w 0x552122c8290489 0x3f409f4155849e 0x3f609c813700aa 0x1f6a127c93f101d) (w 0x166e3f087df0dda 0x1204165865d055d 0xe9c04a42af81ea 0x139461245e38fb2)) (q (w 0x8a4049465d8ac6 0x2fdc3db46878f6e 0x1a0a345c7df0fc2 0x1294224468f8452) (w 0x1a4e07a80708d23 0x250234bc4870bb1 0xdf40554699829a 0x1b9c26840ab85f6))))) (q (q (q (q (w 0x1346611852086fb 0x37e17c840f01bd 0x103e0a4810310c9 0x78234dc4770129) (w 0x7434ec7dd0856 0x11c4108813f0fce 0x15b45418493093e 0xe5c60c46a391aa)) (q (w 0x1a9e5d483128d4b 0x1a8c31386a983be 0x1c5a351cbd10ada 0xfa357cadd03be) (w 0x1ea235bc095072e 0x1ae60ff820b0476 0x187435b88070b9e 0x11c424986af11aa))) (q (q (w 0x2b5a30ec01d0ada 0x4fc30e46af87a2 0x15b446a852b0d5e 0x18762ee849f0926) (w 0x19d42d280eb08d9 0x2bac1b987c50452 0x7415a892f0b66 0x189c160852b14da)) (q (w 0x247c35184bd0ada 0x189c0ef85930c3a 0x1f821b9c56d0c3a 0x1ea43e28229061e) (w 0xb042778297086e 0x1a8c1b9823305b2 0xc3c28387a8886f 0x76c16082290fc2)))) (q (q (q (w 0x77c2b684370b26 0x1f1435183730466 0x1a8c1b9823305b2 0x11b4281854c88db) (w 0x77c0ed84370b26 0x15b435183730466 0x1f54412862a86e7 0x291a21bc1190452)) (q (w 0x15b4119862505be 0x8a403c446d85ee 0x18ac21b88250826 0x4e4098801d0fce) (w 0x11c460c87dc886f 0x8442ca8397123e 0x15b45ea813f0fce 0x16cc09c8131003a))) (q (q (w 0xdcc098846d086e 0x77c11944378272 0x1a4417d83350b32 0x247c2b6882b080e) (w 0xcd60b084370c2a 0x101e0b082d90ca5 0x201a19ac56d066a 0x17d421586b91752)) (q (w 0x16cc00e82b51062 0x1f9c19a856d0c46 0xbea21bc3350d4e 0x1084315446d894a) (w 0x10dc3f3809d09c2 0x188c2d985cb003a 0x1aa419a81390ada 0x8ec3ef4335866a)))))) (q (q (q (q (q (w 0x10de0ff820b0f52 0x15b411985cf1752 0x2d1c39286a4894b 0x15b42f587e70fba) (w 0x7416f813906e6 0xcd6252833510a6 0x1f7c562847505e5 0xbce00e87db0f32)) (q (w 0x19d43d9830f005d 0x1f145e884ef0452 0x14c3d482630cae 0xb0400e8373027e) (w 0xcd416c82df18de 0x310447f8688805f 0xcd401784758272 0x12960288008805f))) (q (q (w 0xbcc3ee450791ca 0x1ea428387c50fb2 0x225c09c80530096 0x7407486d90ac6) (w 0x8440db8a8b06e2 0x15b41b98335027e 0x6de02f87a881d3 0xf8c03c42118012)) (q (w 0x1f6c31185b305e7 0x3a409e87c50452 0x15a409c8373003a 0x11d419a856d005e) (w 0x15b462c402f866a 0x6c53c40e985be 0x1c6c403401b8086 0x25444b87fb1012)))) (q (q (q (w 0x15a427782ff0ac6 0xe0c23882df0ada 0x6c1cb85dd001e 0x3a400e802f06e6) (w 0x2314227401b8086 0x108421f82b503c2 0x10c23884ad0036 0x15b42b4801d01d2)) (q (w 0x6e16f802f06e6 0x189c23884a90d39 0x7401782df0ada 0x13f200dc01b0fce) (w 0x7408c402f8ace 0x3a612787a28087 0x24ea127c0950786 0xc7a0aec15d0376))) (q (q (w 0x1de03b8a630706 0xb7e30083f50a01 0x1f8459681a70545 0x3c4158590866b) (w 0x1ea4345850f066a 0xb6431384e500de 0x1dc3ed87c50fc2 0x13bc2b6816104c2)) (q (w 0x158c4d682b50e86 0x1f12037c373003a 0x152a19ac56d080e 0x1fba1fac7fd122a) (w 0x11c41fa800f05be 0x204c16c86270c46 0xcd403b806f0f9a 0x13bc1b9801d0ada))))) (q (q (q (q (w 0x188c2d9868680df 0x19d40d382c11316 0x9843ed80f509b2 0x1bc27783730ada) (w 0x8ca037c01b0f32 0x17543ed40778bba 0x1dc16089b105bf 0x98c32b806f0036)) (q (w 0x101c3e2801d06e6 0x1be2b6806f0bba 0x1de0378bd10d4e 0x15a41bc8ba913b5) (w 0x1034257806f148e 0x77c31383730c46 0x6e00d856d00ee 0x6c5e8825f0625))) (q (q (w 0x22c203bc43700de 0x27400d807704ae 0x1bc00d856d0c36 0x189c0ef8c3680ef) (w 0x6c2b6861b00ee 0xa343ec401b80de 0x1de1d584c880df 0x5ce137817304d9)) (q (w 0x226a12bc4a905d9 0x127c01b82570326 0x1f8455c86348327 0x1f643aa854b0fc6) (w 0x3f464942578fb6 0xf8c17d825700c2 0x3343ee8ca90fb6 0x1f1401b81930162)))) (q (q (q (w 0x12ac24f84ad0f0e 0x4f201bc4a908e2 0x2eca01bc0370272 0x15e02b801d0c72) (w 0x108402b807d0471 0x221409d876d1046 0x743cc87871162 0xdc1b884c10c0e)) (q (w 0x156c5168680806f 0x2202bc10f0c7a 0x4e4236888907b6 0x90402b40cd8942) (w 0x1c34066810f0686 0x15e09f80370272 0x1c7411485850fa1 0x1ea460782590232))) (q (q (w 0x3f631180590aa6 0x1c07e80b100e5 0x4da07ec2e1072e 0x334092c0bd024a) (w 0x3743db85d701fa 0x15c13f82930536 0x22245ec8021156a 0x4e40b1846d0886)) (q (w 0x8609f84a1006e 0x1f143cc86931109 0x7426084710c0e 0xb543f94057827e) (w 0x30405e800900ae 0x110c444833301c2 0xdc09c802108da 0x2e0a010c13f0942)))))))) (q (q (q (q (q (q (q (w 0x1c341dc8073037e 0x15e444816103ba 0x3360b081250011 0x1f12070c00507b5) (w 0x30c3db81190452 0x33400380730162 0x9fc06e805701c2 0x110c4448333156a)) (q (w 0x4e4010816108da 0x8609f84a1006e 0x15e0f584a51051 0x9141ca84f91765) (w 0x3ec05488cd0d8a 0x15dc607801d04c6 0x2eac3b683a90f52 0x1f7a039c8ef00a2))) (q (q (w 0x153c14a40cd9752 0xe240d38553067a 0x1b1428781f10b0a 0x3ec05488cd0e3a) (w 0x8ec3ef826304b2 0x5400b801d0f6e 0x2eac3d48577181e 0x23bc028876d0752)) (q (w 0x153c3f0401780e6 0x16141c485530a76 0x233438e86c503e2 0x74131825901f6) (w 0xea43d48577181e 0xd4019804b0eda 0x23bc5d580170012 0x1ce30f89aa802f)))) (q (q (q (w 0xe841cd83fd14ed 0x132c2a580f3071a 0x2cf43f08267068e 0xf8c03c85a709c6) (w 0x73c15f8799043e 0x5c085807b000e 0x24bc07d86c50706 0x2a63ed801d056a)) (q (w 0x1ea40d9804114ed 0xe6c2a0876d00a6 0x15541c683a90742 0x5c03d83470996) (w 0x158c4d680fb0d8a 0x138c5bb4041803a 0xafc10f83e30b4e 0x1fa449780410fc2))) (q (q (w 0x15dc3ed80a9056a 0x10600b810b003a 0x2a623884bb1109 0xc2a06ec7090a3d) (w 0x21c406e40e187c6 0x38206ec7c31826 0x1362070c4730cde 0x94411f40f381f2)) (q (w 0x4fc04a84c481fb 0x2560658381003a 0x201440182891175 0x1e2065c0b70472) (w 0x8e42da88bb04ca 0x1e2c3c9879107c6 0x43c31e41198f06 0x2dc11c87fa824b))))) (q (q (q (q (w 0x1f720c9c78d0f7a 0x6ce3ed83e314a6 0x244c681fb1689 0x17940bb817f024a) (w 0x30fc039838482ff 0x1f6402087e2839f 0x18920eec6850083 0x39e1b080e705f2)) (q (w 0x26ac3ec80a90fc5 0xcf42a280e7089a 0x269c10681cf03ba 0x2d7404b81370272) (w 0x181c0858b450a3a 0x2403281c5024a 0x177409288ed00be 0x102054c17f0bca))) (q (q (w 0x26540858b2f0b3a 0x106032812503ee 0xe5c1d485950fc5 0x1f840e5863f0aa6) (w 0x39e3ed87d90eda 0x39a0e5c05f1541 0x14c02081fd034e 0x1062f2801d00ca)) (q (w 0xe241e1833d0b51 0x225c3b687e30752 0x39e226801d0ac6 0x2c24073821702c5) (w 0x25c0d28c070272 0x23ac020893d0ae6 0x17c03280530fce 0x13c42f281250c0e)))) (q (q (q (w 0x1ea42ee817f0152 0x2a609980fa8083 0x1e1c38681450129 0x90411e893d0c32) (w 0x1f9c029815f042e 0x16402f801d11d6 0x58c10f84f10bca 0xaec0048235064e)) (q (w 0x17942ee87b711d6 0x1940fe81a7038a 0x25602c805f0082 0x25604a81f71299) (w 0x11a40c984d50cf5 0x5240a2812717ce 0x8f404781370272 0x2cbc15f868105ca))) (q (q (w 0x17942ee801d11d6 0x14c02f804100ca 0x1c343ee4065812a 0x310c2f984a31282) (w 0xa843fb88310a1e 0x52c15a874d0b6a 0x740e582c10fd2 0x7dc2f285dd0fce)) (q (w 0x10404a8065038a 0x23ac59781628083 0x1960fd817700be 0x1f6c3cc84810e99) (w 0x19402040958fd2 0x1960a587e68083 0x1fa2020c0410f51 0x183403c40e792fe)))))) (q (q (q (q (q (w 0x8a41f1867500e2 0x4ce2aa865c81f7 0x2a20a5c0190fb9 0x30d441340a9803a) (w 0x1f741e187e682ef 0x39e07387c482ff 0xe5c0bfc01d02fd 0x1e1c1ba87e68327)) (q (w 0x11e55b8046838b 0x1eda0e5cb5704c5 0x32e00e81190196 0x46617c83570c65) (w 0xc3c32082c3058d 0x1a3c11480f101da 0x1682076c16702d6 0x17e41c54167816e))) (q (q (w 0x77600e8562839f 0xbdc2498a9d1789 0x28436b81c683f7 0xb4c60d40a182f6) (w 0x85e0288c92838f 0x23e41be423f879a 0x94c12042518712 0x141e6806684a7)) (q (w 0x9341794257800e 0xbfc5374247848e 0x97e0a284b6849b 0xba131c01d09a9) (w 0x10ac263402f803a 0x96600e825884df 0xa3624382cb0839 0x134a149c01d0539)))) (q (q (q (w 0x8342cb424d849a 0xa5600e891c841b 0x107a14cc01d0531 0x9ae00e864f04d6) (w 0x11a408c83ed05f5 0x98c3094119893a 0x78600e81e084c7 0x52a038c01d00e1)) (q (w 0x5b40b3429b8bbe 0x743154167803a 0x7ce00e81f2853b 0x7b20f8c01d03e1) (w 0x740fa41ed803a 0x9c600e827083eb 0x9ca136c01d04d9 0x7445d4273803a))) (q (q (w 0xb0e00e86b48543 0xad2163c01d0c31 0x7431c42b5803a 0xbe600e8a2885db) (w 0x64217fc01d0c9d 0x743a64191803a 0xcce00e8b348617 0xe4219ac01d0d19)) (q (w 0x743364347803a 0xc8600e832086e7 0x116a1bac01d0b89 0x7433c4379803a) (w 0xe1600e85d286fb 0x10ba1c5c01d08f1 0x745c5438d803a 0xe5600e8a908723))))) (q (q (q (q (w 0xac21cdc01d1831 0x7410e42b1803a 0xc6600e8318843b 0x126a1b2c01d06c9) (w 0x7403c43a1803a 0xeae00e849680f3 0x160a133c01d04cd 0x7425a43cd803a)) (q (w 0x89e00e822687b7 0x50219cc01d0671 0x741a84141803a 0xd3600e834c86a3) (w 0x321fac01d0bc1 0x74122400d803a 0xf0e00e83c2848b 0x93a04ac01d0129))) (q (q (w 0x740e5424f803a 0x101e00e86968397 0x4ca20ec01d0bc5 0x742ec4133803a) (w 0x8e600e8238883f 0x1a4a217c01d0d35 0x7432e4437803a 0x113e00e89608887)) (q (w 0x19222dc01d0a69 0x740b94065803a 0x3ee00e80fa82e7 0x91a179c01d05e5) (w 0xba4036401d803a 0x6f62e481bc80db 0x1482123c85b03b9 0x167c20d42e9834e)))) (q (q (q (w 0x2dc1ed804306da 0x2d3c50040438512 0x78e0a681e28513 0x1f7c3f18c9d0ed9) (w 0x7f660081fc87b7 0x1b141edc3db0fb1 0x124c537441b86da 0x6d61a581b488db)) (q (w 0xae155802b0559 0xe8a1a5c9730fc1 0x154c221405f80be 0xc0c2c6836c8747) (w 0x11d627b85a288e7 0x1f9a0e8c21303a1 0x6bc04d4479812a 0x195c15685210352))) (q (q (w 0x14943cc409b8b12 0x2d0c32385a2892f 0x1db409d87988937 0x128607386748277) (w 0x12960ff8595181d 0x1ea209dc13b0f0d 0x83c3d4405380a6 0x37e06f83c8841f)) (q (w 0xad200bc0170fc5 0x180a1a8c351120e 0x16040ad84c303aa 0x15641f086ab0afe) (w 0x18242bf41d58b7e 0x17c40ea83b10736 0x1c7439e82870506 0x66412c838511b6))))))) (q (q (q (q (q (q (w 0x16d420541d58856 0xf8610587a88763 0x273a0ddc1bb0f51 0xbb43df44ab89c6) (w 0x2c32256c7b90f76 0xc6c070431d863a 0x78414986d3161e 0x1b241f440e186da)) (q (w 0x225c1b58483073e 0x7740f08293118a 0x8e41bd436b856a 0xad405b88c50473) (w 0xf143d4437b895a 0xf163248672873f 0x71a1f4c8c51135 0x10ac1614105820a))) (q (q (w 0x576105815c838f 0x25ea105c42b06e9 0x14440ea43758b96 0x9d40af821483ab) (w 0x8cc0598bc714f6 0xe943c342338ac2 0xe64242861284eb 0x17342018b4a8733)) (q (w 0xf2c0598a2505f6 0x100e46a8a6e85f7 0x120e19588d510c1 0x12b638f88ab15e9) (w 0x124c44280e70d3d 0x13042268471092a 0x12be12a876c889b 0x1432148c2910a19)))) (q (q (q (w 0xe6439186b10866 0x37419185f0896b 0x149c0c0859681bb 0x1fec60680ae8303) (w 0x10cc21a855c815f 0x1d2c23b842f0586 0x155c29f443584b2 0x54c01144bb835a)) (q (w 0x278418982e08047 0x7ee0fd846d160e 0xb8612c86e70779 0x221a116c22d0c95) (w 0x2182189c24d0956 0xef41378471072e 0xcac540828888db 0xa261ac85610906))) (q (q (w 0x116622c8b6d0c05 0x2ca232c48f08c9 0x1ecc4c5855f03b2 0x18b456c862083b3) (w 0x168c2d385b307b2 0x12ae43a87e0891f 0xc3a261c3d918f5 0x2562162c225058a)) (q (w 0x197a111c22b0446 0xb32096c0bb025a 0x16cc05f422b989a 0x114422980790a82) (w 0x1e60cc89b508e2 0x10d205fc1b105d5 0x2a043a942cd8b6a 0xcae19584830ac2))))) (q (q (q (q (w 0x10ba228c42b0715 0xd7c26b4483874e 0xa32088c0070222 0x16d4179428d8856) (w 0x3b4227435f8452 0x72a227c589119a 0xb0c1b544c583fe 0xf64601821c86d7)) (q (w 0x87615a892f0b4e 0x1d9424481410f35 0xe9c14c41418f02 0x1f5c3b587970f8e) (w 0x1df424384ce8533 0xe120a0c3a10282 0x11d42f9448789f2 0x11d611485b511b2))) (q (q (w 0x1c2244c4310085 0x238c4ca44c78a5e 0x14ac4f4405980b2 0xf0437983cf09b6) (w 0x30400f892c879f 0x5d60ba87a8803f 0x19a0bdc17b0f51 0x7ac0e6406783d6)) (q (w 0x8560f58214839b 0x1ea20e1c1c30f51 0x7ac35941f783ee 0x132e0f588788993) (w 0x1ea2269c1eb13e1 0x7ac54a44d58c7a 0xa5e14b87a889ef 0x1ea227ccbc90f51)))) (q (q (q (w 0x29543d444fd9812 0x12460f584908a0f 0x1ea2286c7210f51 0x7ac0ec42cf859e) (w 0x2960f580a483b3 0x254202ec05d0f51 0x7ac33f452183d6 0x65e0cb87a88a57)) (q (w 0x28b2297cc470f51 0x2ccc3d4453583d6 0x147628e87a88a77 0xcba036c06d0f51) (w 0x7ac0f4432f83d6 0x8c611887a883d3 0x1ea226fc1eb09bd 0x7ac2b841bd837a))) (q (q (w 0x66e0cd87a88a7f 0x1ea2097c12f0f51 0x7ac1f245458b16 0x12e625c87a887cb) (w 0x1ea2122c1eb0489 0x2a843d4417d82fa 0x5760ae87a88a97 0x1ea2092c1250f51)) (q (w 0x2843d4455798c2 0x95e0f582568143 0x1ea2106c20d0f51 0x7f43d4405f80be) (w 0x15662bc87a883fb 0x1ea20f5c1eb0465 0x1ac0f9405980b2 0x48c08e865883e7)))))) (q (q (q (q (q (w 0x6a416482aa823b 0x195c49782830936 0x162415a82a10d2a 0x46c18741238452) (w 0x9842f3411b8d06 0x6dc47180088467 0x80c0f6449b8272 0x16241a888cd0352)) (q (w 0x22d40f6c16d0a22 0x14dc3ef87e70fc6 0x12fa101c7c50466 0x1f641a8c36d0d8a) (w 0x12fe3ef87dd0a12 0x34462a42038406 0x10ac1528397074e 0x22d43e287dd0fb2))) (q (q (w 0x126c18940d18406 0xd443a1807d072e 0x10ac13082b50562 0x1f7c3ee87d9032a) (w 0x80c06888b50ce2 0x172c27640d18fce 0x221c1cb897b0736 0xa243ed802f0a1e)) (q (w 0x91c4c0402f8fbe 0x1f740b6802f0fb2 0x138c11987df0fce 0xbe10180d103b2) (w 0x221c23883970735 0xe142d9850f1322 0xe42068c42b053a 0x1543b642478856)))) (q (q (q (w 0x1f8c0ea87e88513 0x1f6a0eac7df0fba 0x11b41c842a58922 0x1f7412c86e70856) (w 0x270423f449b805e 0x11d43cc87db1282 0x15dc29b8407059a 0x1cf43ee87df0406)) (q (w 0x24bc2c4869504b2 0x1f1401787e9056a 0xdaa101c2610ce2 0x80c166c1950856) (w 0x1f6401787e90fba 0x146460e42038936 0x192c18384ff05d6 0x9b4138807f0442))) (q (q (w 0xad43a185890d2a 0xbaa03fc57d02da 0x80c03f8c1f0352 0x1f6412c86e7096a) (w 0x1f7c3ee87e90936 0x1db203fc02f0f8a 0x8861d3820380a6 0x1f7c45a87d906a2)) (q (w 0xaa615482ea860f 0x21dc33083ad0285 0x182c30687610cce 0xaa404d82c90596) (w 0x14642df85c10176 0xe1414e827104da 0x1d2c373816d0856 0x162434a816704b2))))) (q (q (q (q (w 0x13bc1fa82a48137 0x7cc144429d8f8a 0xa7401487db0672 0x1f7c2c488cd02da) (w 0x18343b085f0853b 0x7cc1cd8abb090a 0xb2c33386610286 0x1cf4373842b0592)) (q (w 0x7ce2c488cd04b2 0x9944ab81a90555 0x1f64158857d0176 0xa1c14181f3053a) (w 0x195c0b382270136 0xc1c0b685890d2a 0xbc3e287df0fd2 0x1f9c3ee807f0856))) (q (q (w 0x1fe0fc8c38805f 0x7bc16080f509a1 0x188431188850926 0x1f641d4857f0aa6) (w 0x28c3cc876d00fe 0x298421085b3015a 0x1c7430384c106f2 0x1fe28882590e7a)) (q (w 0x1c6432480cf0711 0x28f41038c1f02b6 0xea4328807b0afe 0x6dc3ec876d0012) (w 0xa1c14181f904aa 0x1f8c288807f1282 0x19c430385370fbe 0x1b1412c871d04c2)))) (q (q (q (w 0x1fe3e2802f06da 0x26e05681510895 0x2f2c30d809d0625 0x7ec45a87d90466) (w 0x1fc2b087df0136 0x1fe01782b50e86 0x1a541c2841504e1 0x14440b6891b0b12)) (q (w 0x1f62067c2b50e86 0x25040fc825508ae 0x1f8c0b68511019e 0x2b3a067c2610fbe) (w 0x1f7c30d816d16de 0x15840ec84e309de 0xbc15a8743019e 0x26fc02f407f80fe))) (q (q (w 0x52461c805f836e 0x12041748458819f 0x9643a587db05be 0x3d63cc836d0dbe) (w 0x30e402cc14d00b1 0xde406780e701ea 0x3d2067c7e90f8a 0x16402f81ef81ce)) (q (w 0x1fa406789410d32 0x19c401787c50fbe 0x33e03f87e304c2 0x54445a819504e9) (w 0xe940f1878683e7 0xdb436980f51796 0xa0c0e981b8840f 0xac1558605050e))))))))) (q (q (q (q (q (q (q (q (w 0x81c11485b508ea 0x7cc07388b50fb2 0x14dc3e287df0fd2 0x1a5412c874b0e7a) (w 0xdb436985890cae 0xbc06782b5125e 0x105c13940cf80fe 0x162434a822912da)) (q (w 0xad43a1891b125e 0x1f7c3f4816d03da 0x33c03f85370f8a 0x7ce0a8807c83db) (w 0x39c07a81e300f9 0x1a54130827103e6 0x81e3f487c50b12 0x25040a881e303dd))) (q (q (w 0x1f7c3f4816d040e 0x1f8c01782610f8a 0x1f9c03f80cf03da 0x1fe65087d8805f) (w 0x1f7c3ee87e3116a 0xada067c36d0d8a 0x17a0f6c9bf028a 0x14c09f41ef828a)) (q (w 0x18a2119c1ef040f 0x8ce338823300a6 0x2ec32087350b8d 0x3e422a83fd0496) (w 0x2dac1368273044e 0x8a40b684c707c6 0x181c3e287df0fb6 0x1b7c2c486950332)))) (q (q (q (w 0xcf415a892f06da 0x13bc248805b09a6 0x9b601782658bd2 0x2f440178265019d) (w 0x1fc3f14265805e 0x99613284be80ff 0x1e6213acbd1005d 0xa0e2388885086e)) (q (w 0x1f42228839015a 0x130430382611652 0x20e40f78282850f 0x136a141c4c1088a) (w 0x221421083d908ca 0x14cc15880a90fb6 0x19c4141878700fa 0x1f7c3ec8195050e))) (q (q (w 0x130430382610f8a 0x1b142c4869504ca 0x22d4017836d0da6 0x1f2141c02f17a2) (w 0x5b41398205095e 0x9843ef87e30fb2 0x1f1411485890d2a 0x2f44141826504da)) (q (w 0x309c1444265805e 0x12443f187e90fb6 0x96437384ef04ca 0x1b1403f87de84db) (w 0x33c3ee826d06da 0xc643628ca080ff 0x1f8c3f488b50fb2 0x33e13287df0fba))))) (q (q (q (q (w 0x3ea136c0bd1761 0x13bc24887db15aa 0x1f7c0b682730162 0x162434a87c50452) (w 0x9943f484bf01f7 0x1fe067807f0272 0x2192067c15306cd 0xaac07580e70292)) (q (w 0x5940fe81a709b2 0x8a402c807d04e6 0x162432b86950f8a 0x984132807f09de) (w 0x1f40a4805e80b3 0x1f6c31780630f32 0x19c445a87d900b2 0x1b4c3e2807f04c2))) (q (q (w 0x1f7c3f183190dbe 0x9643a582650fd2 0x129a02cc5890cae 0x4d60a481351656) (w 0x1fa43ed87470f32 0x37c27041538922 0x111441c814d0eda 0x54c3ec807d040a)) (q (w 0x2364139827f0162 0x8a43ef87e302da 0x13bc13282610f8a 0x162432b869500fe) (w 0x215a02cc02f00b2 0x10bc3ed407f8a26 0x1fa206fc7e90a12 0x16413a40f581ea)))) (q (q (q (w 0x1e1c0a280fa80b3 0x9cc31780d30f32 0x1fa41c887db11b2 0x22d40ec849102da) (w 0x1f143ef87dd0452 0x1a5412c874b00b2 0xdb436f85890cae 0x27bc18f40d389de)) (q (w 0x6bc07941538706 0x34e069827481e7 0x7f6302854515d9 0x54c3f4813901f5) (w 0x16406988b509de 0x34e0178bd1005e 0x39c3e282df0ce9 0x13bc0a98491026a))) (q (q (w 0xbc02c80d3116a 0x2f1a069c02f17a2 0x3bc64182c10ba2 0x29b40d38a250556) (w 0x3ee54685611316 0x6e42a681d303f9 0x14dc01582ab034e 0xcf4042803e82a7)) (q (w 0x2a342b086e314da 0x11fc0298298807f 0xecc3c2803f1382 0xc0c1b686c50da6) (w 0x34c3e587cd0f8e 0x164017867109de 0x128c20e876c807f 0x270423f8053010b)))))) (q (q (q (q (q (w 0x1f740ca83b30f0e 0xdb432b86d301f6 0x8a433884ef0b12 0x34c02c802f007e) (w 0x11dc20e8202807f 0x9343ee87db0fd2 0x16427780d3007e 0x14c02f813e807f)) (q (w 0x1f740ca83b30f0e 0xfc1b686d30272 0xbc5e880d30ce2 0x2ec3258290807f) (w 0x15f41398399044e 0x1f643f4822902da 0x1b9c3e287df0fba 0x34c2c4869504b2))) (q (q (w 0xfc02c84ef03b2 0xbc43a3830080bf 0x198c291814305de 0x2ec32580010e16) (w 0x23641398227031e 0x15f45cc86450766 0x1fa40ca822902da 0x1f143ef87dd0fb2)) (q (w 0x1b142c486570d2a 0xad43a1836d0da6 0x14dc27781d900be 0xfc02c85770bd2) (w 0xbc5e8802f01a6 0xfe07d824c8003 0x9fc142828102a5 0x1e1c03e80e71652)))) (q (q (q (w 0x18dc4f2814d0292 0x9643a5800108f6 0xfc3f482610d2a 0x1f1411485890cae) (w 0xbc02c80d309de 0x18c0f9879880bf 0x1fa402f87db0c5e 0x195c36986df007e)) (q (w 0x9642c4836d0e96 0x1f143ef87d90452 0x34c02c802f04c2 0x3d201fc4ef0002) (w 0x1f40f981e301ce 0x9843ef816d04e6 0x13bc02c81d90002 0x1f1411485890d2a))) (q (q (w 0x60178bd1007e 0x1f743ed842b01c1 0xfe279802f8fce 0x1e1c02cc67103dd) (w 0x1f8c22887d880bf 0x22d4069c7e70fba 0x1f6c1a4812c81c3 0x1db446183a90712)) (q (w 0x2c405c8053026e 0x73a07ac14d036e 0x1f6c1f483a9084a 0x1ec02988e30eda) (w 0x1f6407a86710012 0x1e1c0a681b7116a 0xad416386c5125e 0x8a4279853706da))))) (q (q (q (q (w 0x1e4207ac7e30fce 0x3d43e240fb816e 0x1e620a9c0e10002 0xe6c3c3811d00b2) (w 0x1f7445a8509058e 0x54c3e282290fce 0x63e07180ac82a7 0x1f140a980f50001)) (q (w 0x954010883881eb 0x14f45e3402181c6 0x58c53782dd08e2 0x1f20a9c01b0ab2) (w 0x1a540888b2903de 0x17d423b87450fb6 0x1fa42da842b0816 0x25020a9c26102a6))) (q (q (w 0x1f9c130815300b2 0xac1e2817282a7 0x23642fb82c10316 0x20c45e380bb0172) (w 0x16cc1e686950cae 0x102c37886e70dd6 0x29bc2158471099a 0x13cc00d855902c6)) (q (w 0x128c1d841738452 0x2620b9c1730fd2 0x153c004845d017a 0xb7c0d381b70222) (w 0x96c15682ab01d6 0x262a04cc2c101fa 0x16cc2d184e303ee 0x1ca404c8bc70166)))) (q (q (q (w 0x133437886e70cae 0x58c537842b08e2 0x98400d85610ab2 0x1fa204cc2290002) (w 0x5cc4a08099051a 0x1f9c3ee81530f32 0x1f1407a800104c2 0x2ce03e84388133)) (q (w 0x8a4103826100b2 0x1f6a04cc0990f8a 0x7cc3f487870822 0x54420789410fce) (w 0x221204dc2610136 0x58c2188a6f063a 0x181c130878700fa 0x4c40a686990036))) (q (q (w 0x9840d085591602 0x212c1fb40fd8982 0x78c4a0878700fa 0x1e643f485250fb6) (w 0x407e815384c2 0x3d404c87c50136 0x11b401740998fce 0x1f9c21580d30716)) (q (w 0x13c37387e30fba 0x26e3e2800109e6 0x1f6c1ec84951511 0x63c3f4835f12da) (w 0x26c11482c70f0e 0x1f1415a892f0fce 0x11c451b87da81eb 0x10da07ec96d0bb6))))))) (q (q (q (q (q (q (w 0x196c26e87db08e2 0x3f420f417381c6 0x5340b987e9092e 0x3d43cc82c70f0e) (w 0x1f9c3f182b5125e 0x26e04d87c50452 0xcf41ac8b910fb1 0x3cc09640f596fa)) (q (w 0x2e63ed889b0172 0x4fc08e80550729 0x3ce3ee842b0f32 0x1fa407ec5b50245) (w 0x10ac05c80f301ea 0x8a43f185370fba 0x24bc1b686d30d8a 0x63c01040b9856a))) (q (q (w 0x6bc0b586488043 0x113400682730dea 0x1f6c1f3841309ce 0xd7c4b681230b46) (w 0x2e401087e90b6a 0x1d2c34a892f0f0e 0x13c2c482b5058e 0x14dc3e287e70452)) (q (w 0x26c000809909e6 0xd7c0b987e8801b 0x78c0a887db0f32 0x341638787029a) (w 0x863e282290fce 0xf0413d814f0a7d 0x2ec0b582728137 0x1f9c5a18c528173)))) (q (q (q (w 0xac0d480b90c92 0x16cc5e382c10556 0x24bc2d385a307ce 0x162415a86950cae) (w 0x138c11484f30a6e 0x343e2809903b2 0x10ac07e400d8002 0x1f9c29b87dd0fd2)) (q (w 0x427987c5001a 0x45d480210132 0x8606f87dc801b 0x600085dd0019) (w 0x3615a892f06a9 0x11c4247402b8002 0x1f7428480c904c6 0x411482b5125e))) (q (q (w 0x400687c5116a 0x128204cc7c50452 0x130a05dc0eb0206 0x25f44d085a7067a) (w 0x1f8c3ec87e10192 0x96437387dd0fd2 0x6644da82b5125e 0x8a400080bb116a)) (q (w 0x8205dc0990f8a 0x26604c80bb116a 0x2ee09c81a51761 0x18a2006c2290019) (w 0x37e029813704da 0x1f1445a80bb0019 0x123a006c0010132 0xad449784930192))))) (q (q (q (q (w 0x1f14114800d0002 0xbe4104807e801b 0x16ec1d483330682 0x1db425d897d0b7a) (w 0x1f643f080c90d0e 0x26d43ef87e90fc6 0x3445a80530332 0xac00082610f8a)) (q (w 0x255a006c7c50452 0x13ec1f3818b02e2 0x6d42d385bd05fe 0x32434381950976) (w 0x1f7c3f487d90fc2 0x6644da874304c2 0xae15a892f0452 0x1fc440983ab0eed))) (q (q (w 0x1f1445a802a80ff 0xfc42bd8bd28057 0x1f8c3f080c90d16 0x23343e282610fbe) (w 0x26d415a87430b12 0x3600680010332 0x99a04cc1f90165 0x53432d80b385be)) (q (w 0x264163878700b2 0x8a413087e701c2 0x342ee80010f8a 0x1f6c45a80ba81e7) (w 0x1643cc811d086e 0x43f382c70f0e 0x3cc2ee87c50452 0x17c07340bb801a)))) (q (q (q (w 0x43f38065058e 0x1f1411485dd0176 0x15428d405f801a 0x1f9c12c86e70856) (w 0x177406980bb8fba 0x36c05540f3801a 0x2fa419d812b026e 0x12a405681490046)) (q (w 0x264227879907d6 0xb0434780eb04c2 0x8e11487e1061e 0x17c00680f30bba) (w 0x1dea04cc7c50002 0x61a026c04d07e6 0x2ae3f1876d076e 0x114c1ec84670fb5))) (q (q (w 0x3ac53f896d08e2 0x117c3ec40ad867a 0x1f9c06dc13506ce 0x15040798149015a) (w 0x2f7c0d8868f0aaa 0x1c743f187e10fd2 0x162432b82590e96 0x6644da82b5125e)) (q (w 0x1f14114800100be 0x27c1f940998132 0x127c3bd812b080a 0x16dc18d88de813f) (w 0x2c3c1cd80770c82 0x3e403c80f716d6 0xb1c3c3809f0fb6 0x1b4c12c86e70856)))))) (q (q (q (q (q (w 0x8a415a892f06da 0x564168407781d6 0x1bec00e86a10e12 0x134045812a803b) (w 0x743ed849f0ef6 0xb0407586070fce 0x8c3ee401d8f32 0x1e6400e85e900ee)) (q (w 0xc3c08d80b90582 0x1f8411481b10d1e 0x3427987c50fc6 0x162434a82590e3a) (w 0x26409c800100be 0xecc3328142801b 0x2aec0c6866902b6 0x14245ca834d0682))) (q (q (w 0x1a43f185550fb2 0x1b9c05580550156 0xdb436982590e3a 0x7406d87dc803b) (w 0xb242a080ad0fce 0x46c162855517be 0x8a40d8868f061e 0x1f143f187e10fd2)) (q (w 0x195c12c874b0e3a 0x26d415a892f0b12 0x4e4000805f0332 0x2f44006c00d0132) (w 0x1f7410587e6803b 0x1f8c00686070fbe 0xbac3ef40238466 0x8c02fc1b1009b)))) (q (q (q (w 0x2ea400087e10f8a 0x1f82011c01d001a 0x1f14000805f80be 0x345d480e100d3) (w 0x8c0ea87e680ef 0x2f440068ba900ee 0x14e41c34023801a 0xea42bf819504ee)) (q (w 0x7e412a87d90eda 0x1f8c5d487df0a22 0x10c41bc40778fce 0x1dc04cc7871282) (w 0x9843f38ba90fbe 0x8c00687e10fc6 0xdb436282590e3a 0x1de00082b50e86))) (q (q (w 0x69400440ab803a 0x22d447080ad8ce2 0x40a68059036e 0x1f7c04c80230f8a) (w 0x26613087e70fc6 0xabc3ed88b50159 0x53402c81b70f32 0x2ea404c40ad8fc2)) (q (w 0x26600e80ab001a 0x712055cc0f10e9 0x1f6c0aa807d1796 0x2ac02a87d91366) (w 0x2334011800d0fd2 0x1f8c0cc89b50b12 0x98400080770fc2 0x3600e80990f8a))))) (q (q (q (q (w 0x763ec83a704dd 0x72011c72505c1 0x13c37387e7116a 0x8cc029876d0f8a) (w 0x7e4059401d8fba 0x1f9a03bc1e302a2 0x1dc3c38229058e 0x400687c5003a)) (q (w 0x2f6421e890a80ef 0x181c2bb814d0262 0x10c424383a48133 0x25043c3807d04e2) (w 0xdb434a86d30132 0x1dc5d487df0b12 0x1f9c0068261003a 0x1e640a2809e803b))) (q (q (w 0xb8403c81210fb6 0x1a3c07581b10fce 0x1f14114830f0582 0x1de00087e1003a) (w 0x192c18d83450d61 0x2c3c22a85b70736 0x2dac03c80f701f2 0x1e6404f87db07c6)) (q (w 0x4e408d842b0172 0x1b4c0d887e700ee 0x162434a836d0dbe 0x1a3c07582b5125e) (w 0x1f14114830f0582 0x1de00087e1003a 0x8a403b82c70f0d 0x33203bc7e70f8a)))) (q (q (q (w 0x1f8400e87c5017e 0x1f7403b80798002 0x1a540b387de80ef 0x3b43cc409f8b12) (w 0x98459488d903e6 0x1e4055c5890d2a 0x7403b80991282 0x413087c50fc2)) (q (w 0x2a3c291401d801a 0x190439a83f880ef 0x1f640b181b50486 0x2042ab88b501de) (w 0x2364594816502e2 0x1a542f4801b0c0e 0x1f840cc89b50b12 0x24bc11485a70002))) (q (q (w 0x32400e800d056a 0x17c3e280010fbe 0xaaa00dc7c50002 0x19ac0d6844303ae) (w 0x92c1fc81890e6e 0x1f8404987df0192 0x24bc3a185890cae 0x1f14114801b056a)) (q (w 0x742f486070002 0x742ee801d17a2 0xbd428086768037 0x1f9c4b58092803b) (w 0x400d802a80bf 0xb343ec402b80d2 0x6c3f4802b116a 0x2065e887e680f3)))))))) (q (q (q (q (q (q (q (w 0x1e601587dd00f2 0x1f6405b84310561 0x2b43c387df116a 0x9643a585890cae) (w 0x6c1b686df0fd2 0xae01580810002 0x1e603487c500f2 0x2064bd896715fd)) (q (w 0x43f080bf0465 0x1e63ef87c500f2 0x1a403c802b0f89 0x22d411087d88057) (w 0x10e2034c7dd02fe 0x54c11481f300b2 0x1a45d487e704c2 0x6c006802b0f8a))) (q (q (w 0x17c4191851e80b3 0x1934385842b066a 0x8a42da8b43091a 0xac279800d0aee) (w 0x1a5412c874b0e7a 0x162432b81b11702 0x2ea400d87e90f8a 0x5445ef40698056)) (q (w 0x98405582291282 0x1f1400680010036 0x1a43ee80799752 0x162432b802b0fce) (w 0x16602c80010fc2 0xbcc3c381e30fb5 0x2ea411485b5058e 0x1f143f487e70466)))) (q (q (q (w 0x16400d800d0056 0x183c035839a801b 0x19942a084ab0286 0x12344ab815b005a) (w 0x20c1878b430172 0x16d44b684070086 0x9643a5868f0452 0xad44978695119a)) (q (w 0x6c45c08199136a 0x162432b800d0fc2 0x6c3f487c50002 0x1643f387dd0856) (w 0x1f8403c802b1752 0x42c486570056 0x601585dd001a 0x6e2f2800d8f6e))) (q (q (w 0x1692015c5df0019 0x16e411286b107be 0x6bc0d481690c96 0x5bc0f883af076a) (w 0x303c3b684c900f6 0x1f6c02a88ef048a 0x1f143f187df0fce 0x1c7427784910706)) (q (w 0x24bc2c488cd04b2 0x345fe88b5056a 0x303c1a581f08087 0x1624466804300aa) (w 0x16bc3cc4043916a 0x1fa424887db0c5e 0x2ff404d84ef11de 0x1f7402187c50706))))) (q (q (q (q (w 0x1d2c1b686df0032 0x22d42c4865704b2 0xe8c5fe4059801a 0xd2c02a8875094a) (w 0xf0446680590fc2 0x1f7c00c87dd0b12 0x3402188b50f8a 0xac00685e509d6)) (q (w 0xe0c194831e8087 0x1a6216889a80b3 0xe2a035c72500e1 0x1f8c3ec87b717da) (w 0x1e63ee80430002 0x1f643ef83ab0ed9 0x1f8c02980838086 0x53c64682168127))) (q (q (w 0x2641be876c8133 0x1f643ef87e70a22 0x3404cc0430fc6 0x342ef80790126) (w 0x28c21082ec8157 0x1f643e2862f0fd2 0x8fc3cc8bfd0086 0x1b7c44f88db0eda)) (q (w 0x14441b6819906fa 0x1f643ef87e70fb6 0x1e4056c0430fc6 0xac055800d0126) (w 0x208c13440798036 0x1c7c0c24093829e 0x24e049843b0882 0x14401cc0390fb9)))) (q (q (q (w 0x8cc02b85308157 0xe0439f808701fe 0x4fc31487e70fbe 0x1edc09c80430fb2) (w 0x1edc055800100f2 0x26405640578002 0x14c02b80010f6e 0x1ac3ed40578106)) (q (w 0x179402b406b8fba 0x177c3f180010f6e 0x1f7202bc0010f6e 0x10c12c86e7096e) (w 0x1f7203cc0c308fe 0x20e02186e70cf6 0x1fc43bb83a70785 0x6dc0a54099903a))) (q (q (w 0x14401e40ab801a 0x1f7403c80ad8fce 0x34277805703b2 0x2f9c15040798156) (w 0x87c00a827d04fe 0x1f9c01e896d018e 0x11a419e83d912d2 0x133c081847108d6)) (q (w 0x1f7405680790282 0xad43628895125e 0x13bc02b81d906da 0x56055800d0086) (w 0x110c0ff85531309 0x1f7c1a587e110ea 0x233402180570f8a 0x343ee80ad0b12)))))) (q (q (q (q (q (w 0x8b203cc0570796 0x17c3f084b5036a 0x1f143ec87e90192 0x2c0ee89ad0086) (w 0x1f743f3803d00f2 0x3400a836d112a 0x2b4006400b8156 0x134c0238360802b)) (q (w 0x3fc0338011014e 0x12dc0618087028a 0x13bc02b81d90106 0xdb444a8259001a) (w 0x463ee80150086 0x2c008804300dd 0x254a005c01b0156 0x15c02181fb0796))) (q (q (w 0x41c078811e8023 0x122c14585170ec2 0x107c15085f10c0a 0x443f480e70b6a) (w 0x106405a83d907ba 0x6c3ef84310562 0x78c3c380430fb2 0x162432b873d00ae)) (q (w 0x103c3cc836d0da6 0x1f14027874b089a 0x5600580118fce 0x99a023c73f1761) (w 0xb7c30887e9049a 0x10c3e287db0f32 0xbb2027c4ef00ae 0x1f6c3ef87870862)))) (q (q (q (w 0x54402fc0430fb2 0x13c00a800b00ae 0x2e00a82590e96 0x563ed8bb50f0d) (w 0x1f9c00685e50015 0x402387b68017 0x4402740478272 0xf412c87dd0e96)) (q (w 0x1edc0db87e70036 0x4600580470002 0x230c20780870c51 0x1edc11f813907de) (w 0x2e645d940478002 0x1db402187d90fba 0x13e00087b7047e 0x13c0a885e500bd))) (q (q (w 0x1f9c1b686c5008e 0x400587b700ae 0xcf426987e0808f 0xf423988c3015e) (w 0x10c3ec84ef0fbe 0xc4075813f00a2 0x1edc09c83710686 0x6c00c880f0002)) (q (w 0x4fc028836d0dbe 0x4400580010f6e 0xc2c402401b808e 0x95423880e700e2) (w 0x3ac018806718ae 0x15c02181e30b62 0x11c00880010f6e 0x323464940118036))))) (q (q (q (q (w 0xf4c01b8c950252 0x43db813918ae 0x2c008813b00ae 0x4ea008c01b008e) (w 0x14409b8a3103c6 0x1edc09c8057018e 0x443f340018002 0x2c023801b0002)) (q (w 0x1d8c5cc878e8003 0x18c3c7400b8f12 0x8e2008c7890f16 0x200dc36d0da6) (w 0x60068bfd0056 0x1184129400d854e 0x1ca015c0010d02 0x40158b45012e))) (q (q (w 0x135411e893c8057 0xc60008b2f057e 0x201bc2350001 0xb4c000403d85aa) (w 0x11e0e080008087 0x2027c1c90001 0x45c0004057914e 0x18e08a800080bf)) (q (w 0x2039c1130001 0x4040004079821e 0x29e08580008107 0x2055c2b90001) (w 0xaec00040ad857a 0x2ce16d8000815f 0x205ac2bf0001 0x70c00040b78376)))) (q (q (q (w 0x2fe11b80008173 0x2061c1bf0001 0xb5c00040c785b2 0x36e4728000819b) (w 0x2006c00d1141 0x1b9400040e191d6 0x3b64a5800081cf 0x2078c70d0001)) (q (w 0x135400040f38996 0x3de27b800081eb 0x207cc3270001 0xb8c00040fd89f2) (w 0x406173800081ff 0x2081ca430001 0x13f40004107980e 0x43e28380008217))) (q (q (w 0x2089c9a70001 0x19f4000411588c6 0x46e1678000822f 0x2052c0a50001) (w 0x8bc000411d8306 0x17602e8000823f 0x2090c82d0001 0x14ac00041238a42)) (q (w 0x4ae29780008253 0x206cc0d90001 0x14ec000412d8546 0x5062ad80008277) (w 0x20a1c51d0001 0x1b4000414b92ea 0x5461ff800080db 0x20a9c85f0001))))))) (q (q (q (q (w 0x237400041098212 0x566459800082ab 0x20adc32f0001 0xbf4000416584f2) (w 0x5a619b800082cf 0x20b5c6850001 0x1a04000416f8462 0x5ce1e3800082e3)) (q (w 0x20bfc95f0001 0x293c00041838772 0x61e0cd8000830b 0x2097c12f0001) (w 0x2cbc0004189897a 0x63e18b80008317 0x209ec13d0001 0x12e4000419b9396))) (q (q (w 0x6962a580008343 0x20aec15d0001 0x49400040418082 0x6a65c68000824b) (w 0x2050c0a10001 0x41400041ad9082 0x3bc38b846a8003 0xf41e5816306c6)) (q (w 0x212082c0b900ae 0x832042c7dd041e 0x58c2378197071e 0x62c05a80970432) (w 0x65e0ae81710062 0x164c59b83770c61 0x58c077852d0e2e 0x41e0578bd1020e)))) (q (q (q (w 0x3640b784ef0141 0x9f2050c0570286 0x3fc004801302f6 0x404055811305ca) (w 0x17c031810f07c2 0x15c28681090142 0xd8c081840080bf 0x18e1e580b9020a)) (q (w 0xa5c03181650b0d 0x9f2031c05f0bbe 0x54449a893302ea 0x2dc05c8401017e) (w 0x28603185df00be 0x87c1ad830d1021 0x1f9c05a858702fa 0xad449780630142))) (w 0x21202fc05f0bbe 0x2bc64181050086 0xf840778101016a 0x10e2ef8bfd00be))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12147990675),(5,100953792367920538268213272),(6,1008910230916923488),(7,1139547611097399374),(8,846820508149536190439750828054),(10,12618554814707104899094),(11,1966226),(12,1117019163707097185),(13,8486484171882576412694),(14,9335151512112833700045),(15,534854177456035633446475939975),(16,9298240000220116664352),(17,981870488794701856),(19,557135888315051691075982991500),(20,15772377202),(21,626469296813802820954270023795),(23,74961665939299978242015264),(24,579422134675060176569446064174),(27,12148170899),(28,9150666050929377599622),(30,16980091061),(31,74961924220795233661206560),(32,127005136674862),(33,4888630234606050347263398611632160),(34,12323479010009252757583),(35,15772000427),(38,126447528566826),(39,15771984011),(41,1187886),(43,15771983918),(44,1139547611097555151),(46,101167351881774),(50,9298276037814301646908),(51,927820697337643055),(52,12618554794364528435222),(53,1008926173768343578),(54,1058470168857100334),(55,128658297274574),(56,63228093358106),(57,1794203),(59,36271907132028932963270696),(60,1269899),(62,12215058455),(63,8634112167669727633514),(64,623997044324487281514628415695),(65,1286299),(67,100615851294873),(70,1058466322848080019),(73,136904298946705),(74,9298140883638408863804),(76,74962034820154200091795488),(77,626472622171607639257175187503),(78,132506252378321),(79,1035894438440067097),(81,139103322177681),(82,57128497300358411217584175),(83,1269907),(84,5503500310),(86,12617859226),(89,16980091037),(90,11946770586),(91,11611234350),(92,11476754478),(93,1117024664017297440),(97,11611234443),(99,16980091053),(100,128658296430691),(101,76171477202666982470475864),(102,12684992669),(103,136904298438801),(104,9335137998007966638136),(105,1117024664017289248),(106,1106034),(107,123709555318944),(109,10738671763),(110,281379258510763385941133587263205122780148179197894710),(111,1008894287796355105),(112,1269894),(113,9335110970919087186035),(115,128656753483923),(116,9150593986733705986141),(118,12416622746),(119,132503030800430),(120,15100747923),(121,128657021624367),(122,819739803905843246),(123,9335106441476708581423),(124,12617777306),(125,1116976278525108247),(126,8670987648019867975726),(128,100617327837352),(129,120410080772243),(131,2821383228899317081263540921001840541810450478),(133,103365704048686),(134,15436726475),(136,129207314243699),(138,14697980019),(139,139102919041139),(140,71032472477069996270444659),(141,846777345595457582),(142,10268860561),(143,846777345595490438),(144,1135006074090520730),(145,1053940179675463727),(146,100064887201838),(148,8633769856713981050927),(149,1058465773025419310),(150,846776797584769139),(151,1135039063265132590),(152,1139543211977146528),(153,4612203994514123972650),(154,136904298848413),(157,129205233991726),(158,16979853469),(159,123155772473377),(160,15772041355),(161,129204562903086),(165,14765744338),(168,1053962723153600659),(169,100616723710103),(170,14698381472),(172,129758144512046),(173,1053962723153567791),(174,1085493966248714286),(179,1058445978326098035),(180,15772123275),(181,14698561738),(184,819748601005752435),(185,132506923581613),(187,1135043460572610649),(191,14698381490),(192,72846304045471340074418358),(193,1139510772894089331),(194,139104597278877),(195,8670663344861400154158),(196,139104395952301),(197,12148097178),(199,120410080772211),(200,63779392733266),(201,136354475941920),(202,15436726343),(203,4888640139939753251634003684778030),(204,416),(205,14698299562),(206,1139543212648169641),(207,15436726346),(208,1139497026381037614),(209,128102769434758),(210,94018043166766),(212,15100780694),(214,100617327558790),(217,12618581872588349693977),(219,1105966),(222,1085496718316118062),(227,563016480385097760),(229,3221610538),(230,1053936882281431087),(231,12322834914988928917522),(232,1085494517749325969),(238,424),(240,53332488683552),(241,132506252435609),(242,136905037275306),(244,131953543487535),(245,5132063720829809807805934358913071),(246,86321931567238),(250,166029410254886),(251,11879669806),(264,9799024686),(266,797231703320035375),(269,132506923425997),(270,66194370739048437453832234),(273,284758549830683712087677796358),(277,59485265268544525803150469104295788561),(281,15032762401),(285,56628540211247),(286,950359589014364275),(288,819754100241612915),(290,1360166259886776358),(291,1135026960985759776),(292,614091105900292572028834799814),(294,9335137998015014060238),(295,74961665939322517894856736),(296,3579064711052628934688),(298,139103321661585),(299,927842139089559599),(300,413),(302,9335174029561348718773),(303,7140032177226189420717021088981024),(305,53332488618016),(307,1053962173397491738),(309,846785747436581176239911788595),(311,1585333595798110240),(313,1396146124410372118),(327,614091105900306089425457766568),(329,53332220182560),(330,563003285842837578),(333,126458871079046),(336,563016481593032760),(345,8634062628074497925234),(346,420),(353,563003285842886688),(373,56628540203050),(374,517970588104065103),(381,626472622171607635956560248947),(383,517972787932479526),(389,563016481593065532),(392,8560329705973458714759),(394,128108541304966),(399,9335174030111171772494),(400,26391433527334),(404,1121528814138679501),(405,1139543212648259791),(406,8892393607402762928297),(408,9187428918740993122419),(415,76170591763467142023053466),(417,100616052621465),(419,544988887400448032),(423,32039633624114613744893979),(425,916146359718113031114648567858),(426,13651644583316340760626),(429,8634112177563386011744),(430,129207784562827),(434,8080367511959618453526),(436,1630361895557537869),(438,428),(440,123155772538913),(441,517972787932512298),(442,9335156015710917484658),(445,69521278336098901424799769),(447,136901614207129),(448,1080987069696835665),(452,183623811194954),(454,544997684231667760),(456,1135026959375073312),(462,1013424829015400495),(463,1121528812326428718),(464,76169927396920719559032864),(466,1540297597712261145),(477,8892344070006086434985),(478,1585333595798208544),(481,66526963695648),(484,123709286916241),(487,623997044324487281515031126223),(493,1504334232373805200),(496,132503030833198),(498,594280740356679559739465269295),(500,1896135297608646678),(512,70730241049186286936604787),(513,9335137998014544150709),(516,1058470171944525939),(519,15101288605),(525,131956832059536),(535,563003285842821152),(538,309521584107537497796823965728),(543,136903761952921),(548,136354476007629),(554,1558296054712647754),(557,30239925518358),(572,9298276025714439249980),(574,1135037413930401981),(575,120407060586646),(577,4612122917624323768337),(580,66528171450393),(590,121510733349021),(594,1062963870932803631),(598,8523409193480704614602),(600,1139531664017686696),(603,871585959134056323021737304096),(610,11878653994),(619,986399379404505203),(623,76473450479735695974989871),(628,1695890),(629,1695879),(631,15436898419),(632,15705333875),(634,15235211379),(640,1085495068377948360),(642,9298240006267967348906),(644,131955220553809),(646,1085468126920122414),(666,128654404575279),(671,626472622171607629907098492975),(673,111230326070596812242288688),(693,15435685962),(695,108203325485551235583762511),(698,9298240006267967209642),(707,96768433111086),(708,432),(717,109416420787298211269074986),(725,16443400306),(726,1035951069798907993),(727,123707340333203),(728,123707340308633),(737,75264635254997320633229446),(755,136354878374003),(759,1139534415481421978),(779,3579064711052024610838),(788,123155504037921),(797,9335169523761758806131),(801,12282159242),(810,616564265563687257995042103411),(824,1138734),(829,7140032177226632345236223594078240),(837,108207494967663784778072111),(842,3547447),(854,4169401060405654708298),(861,13651108587333000847410),(866,3514703),(873,3514711),(879,3514715),(889,75264524637605818181296335),(911,123709890977992),(914,119857237205085),(927,100616052646035),(929,3449191),(937,1058466322915647686),(939,9298244509318241452204),(944,36573880323514957748928556),(948,8486322008206566809616),(1054,76171219020328988810018988),(1069,3481959),(1073,120410617782426),(1080,9150404784419448447030),(1087,129758144053387),(1096,1008923428546789520),(1098,3514721),(1109,1013431426891784399),(1114,1695790),(1116,13892731014),(1126,3547439),(1130,139103053766856),(1131,1117015865104736310),(1149,2892111),(1163,1053957225595887754),(1173,129206173802669),(1175,3449203),(1177,623996742093032377855052742828),(1182,8634062630277010899082),(1184,136351656902713),(1187,8486484158686758821927),(1191,1058469622188712090),(1217,129207784136843),(1218,72846488503903778604712080),(1219,15772434571),(1224,1139544862318485724),(1227,2040035),(1229,1859767),(1232,12987016787981905813536),(1238,3481963),(1242,3416427),(1247,84122774093958),(1251,1085497268072218825),(1260,9335137992516986142927),(1261,9150670557827942711496),(1262,1058466323049865370),(1280,1035942277397692616),(1297,9298244509318241714379),(1299,3099408830539973672970),(1315,1008927827197239452),(1321,1540284404378034201),(1323,27506161805062803942424582),(1332,4381495706021261461097490666356870),(1347,130305953980587),(1350,1085496717980950733),(1355,132506990739537),(1366,9298244509318174605513),(1399,13651153627726985224245),(1401,129207784521867),(1404,121510599155912),(1415,1540294300586934342),(1418,100616052621459),(1421,9335137988668561154249),(1435,120960977551507),(1438,8670987648019868237962),(1445,1139531116342476954),(1453,1135011021960085660),(1454,98416425255046),(1457,4543794596931473715751632397009032),(1484,1504258906900783121),(1492,1892466),(1496,1196078),(1500,15435685959),(1506,1085491220020134100),(1512,2039922),(1523,136354475475033),(1524,1080981022584717456),(1532,9298086833846011830353),(1534,1499250),(1541,8486430115490425069607),(1543,131951059410991),(1544,88519075405915),(1556,1058466873409659027),(1560,1035951624051876045),(1566,1121528813467541680),(1585,1085497268072161425),(1594,13208891130521602940975),(1609,9799082118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x268202fc2c10159 0x91c3f340638e4a 0x2864c180fc810b 0x13bc05080f501f9) (w 0x1f642b787e68157 0x2be3f187e10fbe 0x2fe0b180c70215 0x31e33881b7030d)) (q (w 0x22d403982b31761 0x3662f38073018e 0xef207ac0a70421 0x6dc0d087e70e4a) (w 0x96437380d90bce 0x1f7406c80850fba 0x21409c80de810b 0x36603c80f4810b))) (q (q (w 0x10c01c4085810a 0x2140db8073116a 0x10e0db80188073 0x6dc06fc6710359) (w 0x17b40c840f58286 0x216c1f182ed09f6 0x20240ee8bfd09ca 0x3f640383030ff6)) (q (w 0x10c40787ed0256 0x8cc0428039116a 0x15d4448839e8073 0x4dc30f81270966) (w 0x564047846902c6 0x5c4029823d00da 0x4ec0c584ef0812 0xe402b80c70286)))) (q (q (q (w 0xdcc3f7404380e6 0x235459b833d0712 0xe043f1833100fe 0xe401e8107017e) (w 0x5fc039805307da 0xd8c19f407f812e 0x1084072802505ea 0x1fc09083a102be)) (q (w 0x294c005847f06fe 0x25c04580530f6e 0x69449e815107b2 0xc409281a7016e) (w 0x1b4c36280730072 0x2f4445a804306da 0x9aa005c1b70072 0x69c10e893d07b2))) (q (q (w 0x1cc018835b024a 0x1fb418188090f7a 0x2f441b686d3100e 0x2c45a80430072) (w 0x22d405580c68017 0x10e2e180e4804b 0x2c45a802500dd 0xe40558bd080ff)) (q (w 0x99a042c8b50016 0x22d404280ab81d6 0xe45e8800b00fe 0x2e01c85df0466) (w 0xe6235891709b5 0x1fe04e883d1789 0x276202fc05f00c9 0x1f9a032c3cf0de6))))) (q (q (q (q (w 0x3c45d84015802a 0x1f9c0ca83a4810b 0x2141b686d30f0e 0x21600587b7116a) (w 0x4ec207802b16b5 0x2f44012806d0286 0x2c4cb855103ca 0x282012c057010a)) (q (w 0x265c0128073116a 0x14c1ed4025810a 0xae45a836d0d8a 0x7dc3ab85fd00fd) (w 0x100404b83ed020e 0x2140ae8bd1032e 0x94338893d0016 0x1ba015c02b116a))) (q (q (w 0xae012802b116a 0xac03988b50155 0x960428bd1004a 0x2fc1f680ef0775) (w 0x1652015c5ef007a 0x694015847d03ee 0x46c0d680b51862 0xf0401284eb00b6)) (q (w 0x7dc2cb402b8016 0xf0412484eb062a 0x40405a40538016 0x1434147859707c2) (w 0xf04012802b00a6 0x18ec2d5402b8016 0x11ac01c8a870c42 0x2e449e800b0926)))) (q (q (q (w 0x135c01a84008017 0x2e005859a806b 0x216c45a80af17f9 0x36401280f503ba) (w 0x7dc00589328073 0x69c05b81a500ba 0x7744d681b717fa 0x9407a80390056)) (q (w 0x940db80df016a 0x2e01285df01b2 0x962798383005d 0x161a015c71f08d1) (w 0x1c2017c1df0a16 0x1e643ed87e90902 0x14e2ee800a8073 0x2dc02bc0411751))) (q (q (w 0xbc096405d8016 0x1740208183025e 0x1040c1805f0016 0x2c5d4800b00ba) (w 0xbc0b08056805f 0x9ca017c0d90016 0xba02bc7b700fa 0x102017c00b0bba)) (q (w 0x33404a405d837a 0xc40c180ad0582 0x2dc3f388b500ba 0x2c06c80530082) (w 0x17940058ba9005e 0x10fc021400b8016 0x87c0d380b4805f 0x9cc18482228063)))))) (q (q (q (q (q (w 0x5b409982ff0a2a 0x1f7c3f487e10d16 0x6340d580768083 0xc82021c23b05d6) (w 0x1043f1405382da 0x176282812c8083 0x1f6c3ee81c70fcd 0xf0c06e83bc80bf)) (q (w 0x21c43e187bd11ae 0xf601e825c80db 0x1fa203bc0030801 0xdbc22a405f80be) (w 0xc145138a57039e 0x21605981ea80ff 0x19a04ac2130b31 0x1f7204ec1370026))) (q (q (w 0x4f2031c7d900c6 0x90407b40a1828e 0x18a055c003000a 0x2c64987e302b6) (w 0x2ac050836d112a 0x1cc13340638016 0x18e03180a181d6 0x303c0b881a70395)) (q (w 0x2b6033800a8157 0x2c0558007000a 0x14242168616815f 0x1f740ca878700fa) (w 0x177400480b3823a 0x18a05bc05102ce 0x144070403d807a 0xf601e80b700c7)))) (q (q (q (w 0x1c9413140af815e 0xf9405780730106 0x1774005803d0702 0x5840e6403d8bbe) (w 0x2be09181710482 0x1442ee80b31925 0x5c400380ac8167 0x2cc60781cb034e)) (q (w 0x1405540b78016 0x2ae00580b3016e 0xf405580730041 0x30c29a40218bbe) (w 0xf6004817102ce 0xd940d940ab8016 0x1b4c03e8787085a 0x2ce3db87dd06da))) (q (q (w 0x5b4059811d0489 0x162446687df0f6e 0x177400580ab0fc6 0x1aa010c02100c2) (w 0x1ae07580730106 0x22010c5df0042 0xdc405bc04b023a 0x4dc009813d027e)) (q (w 0x1a43ee40b98272 0x1b4c00b80db0f0e 0x4e409b80b106da 0x244086816a80d3) (w 0x1a408a80090bba 0x8409c81370026 0x1544df862880d3 0x4c03480bf80b6))))) (q (q (q (q (w 0x1a60108139026e 0x18e0418063027d 0x34c010c02100d2 0x1c08e806680d3) (w 0x1a401080ba8187 0x203c185800c80d3 0xcf423887d90d5a 0xdc45f3816b0296)) (q (w 0xb0400480c30122 0x840058155022a 0x4e403181370026 0x2f400b400d80d2) (w 0x3415a83e917ce 0x4e409b80b10042 0x2fc3f1806900c6 0x4e403181370026))) (q (q (w 0xec26b400d80d2 0x1ba010c1710012 0x8400481670bba 0x8406180b28043) (w 0x59c00440218016 0x2f9c03e83648077 0x2c05580c30042 0x34404280e880d3)) (q (w 0x250403480cb03c2 0x30c010800d17ce 0x12c2034c00b0156 0xe5c238818903a2) (w 0x7840658123015a 0x1c034815b0526 0x30c010800d17ce 0x842f3800b0156)))) (q (q (q (w 0x1ef4244878c80d3 0x2ac0618069101e 0x2612010c00b0042 0x69c0058051098a) (w 0x135c2a38997151a 0x840028171001a 0x302c241876880d3 0x1443f481f5128e)) (q (w 0x1a41268589119a 0x3400585dd132e 0x840028171034e 0x318c201816280d3) (w 0x5e418840bb8426 0x14fc10a858f07aa 0x2c17d85e70176 0x15241ab8047001a))) (q (q (w 0x140b884d70a8e 0x1fe45fc82508177 0xa8407d40bf82ee 0x5144a08be706ca) (w 0x225439e84b700da 0x27405f836d04b2 0x135c19e800300a2 0x13cc2f3406d800a)) (q (w 0x15dc00580bb00da 0x1b6034800d0042 0x2142818a97049d 0x34005824d0ac2) (w 0x2ee5f380ca810b 0x2ec028825f0139 0x21427740bf8006 0xdb444a80bf049a))))))) (q (q (q (q (q (q (w 0x34005806900da 0xc00580af0042 0x863ee8021000a 0x58c09080750339) (w 0x66c05281db02ae 0x2c5406282570186 0x2c00481ad023e 0xcf42f2819e80d3)) (q (w 0x444034800509ae 0x12da036c021001a 0x6203ac67b010e 0x21601085df0bca) (w 0x1d4043c99b0499 0x214028836d112a 0x8400685df00da 0x34088806880db))) (q (q (w 0x1b603687dc80d3 0x1dc03ac5e50535 0x2c036815b0042 0x21607e880e80ef) (w 0x17942ef80190fda 0x1dd435d87708033 0x24bc1a98099074e 0x1142ef8085056a)) (q (w 0xad4362892f06a6 0x144091821f06da 0x2c2f280190006 0x66010806d00ee) (w 0x11240af80ed14d1 0x12cc17282f50652 0x24ac09381570656 0x1541f6808b026e)))) (q (q (q (w 0x2341ac8c290206 0xfc2f3402193ba 0xe0c10d831f007f 0x3400c803b0042) (w 0x1b605e80b2808b 0x10a421183ad069d 0x10bc1f18071052a 0x1fa41c8876d1822)) (q (w 0x4dc02a87dd0fb6 0x11429b838300da 0x3400c803b0042 0x10a010c01900c2) (w 0x1fa41c88aef064a 0x1f7c3f080c90d16 0x24bc3a187dd0f6e 0x8043b04043856a))) (q (q (w 0x8ec57783690866 0xe443b68c11068e 0x1f84064868b0fd2 0x1edc3f387db0fbe) (w 0xad449787430fba 0x3da022c199136a 0x5c2036c00b16ba 0x16c03640778066)) (q (w 0x3a036c0210032 0x6042f34085888e 0x55c1df8393010a 0xe0c08b8b4b02d6) (w 0x10fc0ab4085801a 0x2c6c280801d030a 0xe0c00785fd0bf6 0x240798085007e))))) (q (q (q (q (w 0x154036805b026e 0x3400c83830016 0x48a007c02109e2 0x13a4003801d811e) (w 0xfe00c80210016 0x12642ff802f02ad 0x17740408a23081a 0x127414f8b62805f)) (q (w 0x2ab429481a315f2 0xe3c01785e71446 0x2240b5814b10c6 0x2bc09180f3006e) (w 0x3c010800d0016 0xfc02a813700b6 0x1774021402f8032 0x342bb800b0bd2))) (q (q (w 0xde010802f001e 0xbc01b80250089 0x3c01f813700aa 0x3e01080190016) (w 0x3c0018005015d 0x18403a800b0042 0x58a001c06b0032 0x41e88527012a)) (q (w 0x5ac02385470232 0x30c048819b06e2 0x44401d809d16ba 0x4c006800b00d2) (w 0x3e0018139026e 0x2e401d80c30175 0x4e409b80130016 0x3e00785dd0006)))) (q (q (q (w 0x3a00cc04b0c51 0xf44196400f8bca 0x84c0b581190a8e 0xdec17585ac8043) (w 0x1e1c00081630042 0x1edc061809106e2 0x2d40d386430012 0x5cc4c3809d16ba)) (q (w 0x34005800f09de 0xc09c81370026 0x360ad80348003 0x177405d80bd0155) (w 0x3409b80130172 0x2c00181390002 0xd0c00c8008801f 0x4dc009800f162a))) (q (q (w 0x3403780030272 0xc031800b0002 0x4fc0f686288003 0x16c09b801300aa) (w 0x4006c0630272 0x1dc05740018006 0x19c0a781368007 0x9a009c091001f)) (q (w 0x179c0af89c703d2 0x48402385470092 0xf2409b8b5d016a 0x17bc4a7814f0126) (w 0x4c0b5802b05ee 0x2c00081110076 0x3a009c111015a 0x2c08880130c86)))))) (q (q (q (q (q (w 0xfa415a400f8002 0x4dc05880a30842 0x1f6a009c001029e 0x663f487990902) (w 0x1154054802d00fd 0x302c21383e300e2 0x177400d89470022 0x23340fa801908f2)) (q (w 0x162436286d30dbe 0x4c058807b06da 0x2d7416080b5034e 0x2c0a7813701f2) (w 0x59c01d800f0002 0x46005816700ce 0x53c0258643026d 0x179420d40138002))) (q (q (w 0x79c43f4019810e 0x13c0a0816916b6 0x6600980190012 0x4c00c800700cd) (w 0x3e005800f0022 0x463c384890fcd 0x59c3db8067019e 0x4e00780010016)) (q (w 0x1cfc004804f02a5 0x3c0a481a90026 0x15945ad400f8002 0x2d4096854d00ba) (w 0x124c61440138316 0x5603e80148033 0x15a00cc0010032 0x1f7c0b680530062)))) (q (q (q (w 0x177402c8c0f0f6e 0x162436986950032 0x6602a800b06da 0x1d4c07683150ca9) (w 0x22ac09b81210bce 0x23404b818f095a 0x44ee83591852 0x177400a401b8076)) (q (w 0x1f7a010c36d0da6 0x2802012c7b700a6 0x7fc2528c3d0a8e 0x179c005839d181e) (w 0x13bc00981a7004a 0x2c00c801b0042 0x3c01d800100aa 0x4600887b68027))) (q (q (w 0x40078013026a 0x6627a835c8027 0x48404d8c0f0395 0x16bc06281a7014a) (w 0x6b408f8009016a 0x15400985df0032 0x3e000800b001e 0x19a001c00b0006)) (q (w 0x7409b4013829e 0x2c0008007029e 0x3c0018007015a 0x1bc19e84d68033) (w 0x3c00c85e5033e 0x1c0098b148037 0x400580190036 0x24bc2ee83548027))))) (q (q (q (q (w 0x3dc10f8019856a 0x5407985ef000e 0x3cc2f7836d0da6 0xc00780010016) (w 0x17740328040802b 0x1d0c2c486950016 0x6e3db8001056a 0x6c00c821f0245)) (q (w 0x4c003800b00fa 0x4400780150006 0x39c45c80128007 0xe00780130006) (w 0x2c003c04d0f6d 0x140b881a70bba 0x1f6a007c0110006 0x67c587833d09ae))) (q (q (w 0x179421886d31772 0x1e1c3ec87e706da 0x3c2ef8061000a 0x30401e40038006) (w 0x16c40a680f1026e 0xe001800b0002 0x3e028800581c2 0x13bc59e81a7000d)) (q (w 0x1e400585df0bba 0x44003c00300e6 0x96438e85428023 0x442f28087181e) (w 0x3c00180730016 0x20c0758039000e 0xc050800300e6 0x2fa400f83d6800f)))) (q (q (q (w 0x4c406b84e1000a 0x29c041825501c6 0x4003814d0006 0x1cc04180eb0072) (w 0x600180a10006 0xc000806101c1 0x2ea2001cbd10003 0x27c00540058002)) (q (w 0xa2003c0011752 0x1c3c3400f8002 0x1f9c0008bfd0f6e 0x18409440078006) (w 0x4005807300b6 0x1c0a2813c8023 0x1c02880b68027 0x1db41db838c802b))) (q (q (w 0x1f743ef87e70fc6 0x2c0018015181e 0x23ec1374019800a 0x1f643f383a71732) (w 0x543ee87df0eda 0x137a001c0050006 0x4005899106ea 0x291c0c989da8037)) (q (w 0x5419585610036 0x40028bd10026 0x1f9a00dc0190006 0x6c00887dd0046) (w 0xc000801317a2 0xfec3a1822a8027 0xad4161842f0bda 0x1fa43ed816d086a)))))))) (q (q (q (w 0x1f7c3b6800f0fce 0x15dc00587b70fba 0x2f4429b8013002a 0x3e00280190002) (w 0x3c008801300bd 0xe000800317a2 0xcc05a821f08b5 0x5b409b809d0162)) (q (w 0x4e43db800d0106 0x5400187df027e 0x5a001c00b000a 0x36001800701e2) (w 0x243a18c7515e5 0x15ac06a82b5067a 0x43db87df0fb2 0x2c002800701e2))) (q (w 0x78c03740098006 0xc0048005001a 0xc07884e9000e 0x8bfd000e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h79 h95 h96 h97 h107 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4129,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1185,(R u98 Z2148 98),Z3111⟩,⟨(R u1 Z421 1),Z1397,Z2339,Z3542⟩,⟨(R u79 Z647 79),Z1752,(R (R Z2620 u55 55) u59 59),Z3791⟩,⟨(R Z964 u81 81),Z1955,(R Z2881 u55 55),Z3918⟩⟩,⟨⟨⟨Z187,Z4162,Z187,Z187⟩,Z1236,Z2223,(R (R Z3224 u125 125) u128 128)⟩,⟨Z488,(R Z1443 u96 96),Z2367,Z3603⟩,⟨Z681,(R u34 Z1810 34),(R Z2671 u50 50),Z3828⟩,⟨(R u82 Z1011 82),Z2017,(R (R Z2933 u59 59) u61 61),Z3956⟩⟩,⟨⟨Z287,(R Z1285 u81 81),Z2266,Z3317⟩,⟨(R u79 Z543 79),Z1500,Z2435,Z3683⟩,⟨Z795,Z1855,(R (R Z2724 u55 55) u61 61),Z3860⟩,⟨Z1058,Z2045,Z2978,Z4045⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),Z1341,Z2311,Z3470⟩,⟨Z613,(R Z1547 u96 96),(R (R Z2486 u111 111) u128 128),Z3741⟩,⟨(R u82 Z910 82),(R Z1900 u97 97),Z2781,Z3886⟩,⟨(R u82 Z1114 82),Z2074,(R u127 (R u123 Z3055 123) 127),(R (R Z4074 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4136,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1201,(R u98 Z2157 98),Z3194⟩,⟨(R u65 Z440 65),Z1404,Z2348,Z3561⟩,⟨Z654,(R u43 Z1766 43),(R u123 Z2634 123),Z3799⟩,⟨(R u18 Z972 18),(R (R Z1982 u7 7) u55 55),Z2897,Z3928⟩⟩,⟨⟨Z194,Z1248,(R u43 Z2228 43),(R Z3228 u125 125)⟩,⟨(R Z506 u66 66),Z1464,Z2371,Z3632⟩,⟨Z719,(R u98 Z1826 98),Z2680,Z3833⟩,⟨Z1025,Z2021,(R u123 Z2940 123),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1297 18),(R Z2270 u107 107),Z3325⟩,⟨(R Z562 u107 107),Z1509,Z2456,Z3697⟩,⟨(R u79 Z807 79),Z1867,Z2745,Z3868⟩,⟨Z1069,Z2052,Z2992,Z4055⟩⟩,⟨⟨Z353,Z1352,(R (R Z2325 u111 111) u125 125),Z3489⟩,⟨Z617,(R u63 Z1568 63),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3759⟩,⟨Z924,(R u34 Z1906 34),Z2788,Z3901⟩,⟨Z1126,(R Z2089 u33 33),Z3071,(R (R Z4078 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4140,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1224,Z2166,(R Z3198 u61 61)⟩,⟨(R u65 Z447 65),Z1424,Z2357,Z3577⟩,⟨(R u79 Z659 79),Z1782,Z2652,Z3806⟩,⟨(R u82 Z997 82),(R u71 Z1991 71),(R (R Z2906 u119 119) u128 128),Z3938⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1262,(R u43 Z2233 43),(R u63 Z3246 63)⟩,⟨Z512,(R Z1473 u61 61),Z2380,Z3641⟩,⟨(R u79 (R u71 Z752 71) 79),(R u98 Z1837 98),Z2693,Z3840⟩,⟨Z1038,Z2028,(R Z2963 u125 125),Z4031⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),(R u82 Z1319 82),Z2283,Z3333⟩,⟨Z574,(R Z1526 u32 32),Z2460,Z3721⟩,⟨Z816,(R Z1877 u33 33),(R (R Z2752 u119 119) u125 125),Z3876⟩,⟨(R Z1075 u81 81),Z2056,Z3004,Z4061⟩⟩,⟨⟨(R Z378 u7 7),(R Z1366 u59 59),Z2329,Z3496⟩,⟨Z626,(R u34 Z1720 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3764⟩,⟨Z937,(R u34 Z1917 34),(R Z2802 u114 114),Z3908⟩,⟨(R (R Z1153 u7 7) u55 55),(R (R Z2111 u97 97) u107 107),(R Z3092 u59 59),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4157,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1232 u96 96),(R (R u43 Z2191 43) u59 59),Z3220⟩,⟨Z455,Z1436,Z2362,Z3591⟩,⟨Z669,Z1799,Z2656,Z3817⟩,⟨(R u82 Z1007 82),Z2013,(R Z2911 u128 128),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),Z1274,Z2243,(R u63 Z3267 63)⟩,⟨(R u43 Z528 43),(R (R Z1495 u95 95) u125 125),(R u63 Z2390 63),Z3665⟩,⟨Z777,(R u98 Z1841 98),Z2706,Z3848⟩,⟨(R Z1046 u17 17),Z2039,Z2969,Z4038⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),(R u82 Z1329 82),(R Z2300 u61 61),Z3341⟩,⟨Z590,Z1535,Z2479,Z3735⟩,⟨(R u18 Z890 18),Z1892,Z2767,Z3882⟩,⟨(R u82 Z1103 82),Z2064,(R Z3016 u114 114),(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨Z405,(R u123 Z1382 123),Z2333,Z3536⟩,⟨Z638,(R u98 Z1739 98),Z2604,Z3784⟩,⟨Z953,(R u98 Z1942 98),Z2870,Z3914⟩,⟨(R u71 Z1161 71),(R u34 Z2125 34),(R u123 Z3099 123),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4131,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1186,(R u98 Z2151 98),Z3112⟩,⟨(R u1 Z424 1),Z1398,Z2341,Z3543⟩,⟨(R u79 Z648 79),(R u43 Z1763 43),(R u123 Z2622 123),Z3792⟩,⟨(R Z966 u81 81),Z1958,(R Z2882 u55 55),Z3923⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4164,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1239,(R u43 Z2224 43),(R (R Z3225 u125 125) u128 128)⟩,⟨Z491,(R Z1445 u96 96),Z2368,Z3608⟩,⟨Z687,(R u34 Z1811 34),(R Z2673 u50 50),Z3830⟩,⟨(R u82 Z1012 82),Z2018,(R (R Z2934 u59 59) u61 61),Z3959⟩⟩,⟨⟨(R Z294 u66 66),Z1288,Z2267,Z3318⟩,⟨(R u79 Z544 79),Z1506,Z2450,Z3684⟩,⟨(R (R Z798 u15 15) u32 32),Z1856,(R (R Z2726 u55 55) u61 61),Z3861⟩,⟨Z1063,Z2046,(R Z2989 u50 50),Z4048⟩⟩,⟨⟨(R u71 Z345 71),Z1342,Z2320,Z3472⟩,⟨Z614,(R Z1548 u96 96),Z2488,Z3745⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1901 u97 97),Z2782,Z3895⟩,⟨(R u82 Z1115 82),(R u43 Z2076 43),(R u127 (R u123 Z3057 123) 127),(R (R Z4075 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4137,Z88,Z88⟩,Z1212,(R u98 Z2158 98),Z3195⟩,⟨(R u65 Z441 65),Z1410,Z2349,Z3572⟩,⟨(R u79 Z656 79),(R Z1769 u33 33),(R u123 Z2635 123),Z3800⟩,⟨(R u18 Z974 18),(R (R Z1983 u7 7) u55 55),Z2898,Z3930⟩⟩,⟨⟨(R u1 Z211 1),Z1251,(R u43 Z2229 43),(R Z3229 u128 128)⟩,⟨(R Z509 u66 66),(R Z1469 u61 61),Z2374,Z3633⟩,⟨Z720,(R u98 Z1827 98),Z2690,Z3835⟩,⟨Z1027,Z2025,(R u123 Z2941 123),Z4024⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),(R u18 Z1303 18),(R Z2273 u107 107),Z3327⟩,⟨Z565,Z1510,Z2457,Z3716⟩,⟨(R u79 Z808 79),Z1868,(R (R Z2747 u119 119) u125 125),Z3873⟩,⟨(R Z1070 u81 81),Z2053,Z2997,Z4056⟩⟩,⟨⟨Z373,Z1355,(R (R Z2326 u111 111) u125 125),Z3491⟩,⟨Z618,(R u63 Z1571 63),Z2525,Z3760⟩,⟨Z934,(R u34 Z1910 34),Z2793,Z3902⟩,⟨Z1129,Z2096,Z3083,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4153,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1227,(R u43 Z2174 43),(R Z3199 u61 61)⟩,⟨(R u65 Z449 65),Z1428,Z2358,Z3578⟩,⟨(R u79 Z660 79),(R (R Z1794 u97 97) u107 107),Z2653,Z3808⟩,⟨(R u82 Z998 82),(R u71 Z1997 71),(R (R Z2907 u119 119) u128 128),Z3939⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1264,Z2235,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u43 Z516 43),Z1478,Z2381,Z3642⟩,⟨(R u79 (R u71 Z755 71) 79),(R u98 Z1838 98),(R Z2696 u114 114),Z3841⟩,⟨Z1039,Z2029,Z2965,Z4033⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),(R u82 Z1323 82),Z2285,Z3335⟩,⟨Z575,Z1532,Z2472,Z3722⟩,⟨Z818,Z1880,Z2753,Z3877⟩,⟨(R u18 Z1083 18),Z2057,Z3010,Z4062⟩⟩,⟨⟨(R u71 Z387 71),(R Z1367 u59 59),Z2330,Z3505⟩,⟨Z627,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2594,Z3765⟩,⟨(R Z940 u17 17),(R u98 Z1932 98),(R Z2804 u114 114),Z3909⟩,⟨(R (R Z1154 u7 7) u55 55),(R (R Z2114 u97 97) u107 107),(R Z3093 u59 59),Z4110⟩⟩⟩,⟨⟨⟨⟨Z146,Z4158,Z146,Z146⟩,(R Z1233 u96 96),(R (R u43 Z2193 43) u59 59),Z3221⟩,⟨Z460,Z1440,Z2363,Z3593⟩,⟨Z674,(R u34 Z1800 34),Z2664,Z3823⟩,⟨(R u82 Z1008 82),Z2014,Z2912,Z3949⟩⟩,⟨⟨(R u65 Z239 65),Z1280,Z2261,(R u63 Z3269 63)⟩,⟨(R u43 Z532 43),(R (R Z1496 u95 95) u125 125),(R u63 (R u43 Z2394 43) 63),Z3670⟩,⟨Z788,Z1850,Z2710,Z3854⟩,⟨Z1051,Z2040,Z2971,Z4040⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),(R u82 Z1331 82),(R Z2302 u61 61),Z3399⟩,⟨Z595,Z1536,(R (R Z2482 u111 111) u128 128),Z3737⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1893,Z2768,Z3883⟩,⟨(R u82 Z1107 82),(R u43 Z2065 43),(R u127 (R u123 Z3045 123) 127),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z406,(R u123 Z1383 123),Z2335,Z3538⟩,⟨(R Z639 u15 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2615 u55 55) u59 59),Z3786⟩,⟨Z960,(R u98 Z1943 98),Z2872,Z3915⟩,⟨(R u71 Z1167 71),(R u34 Z2131 34),(R u123 Z3100 123),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,(R u98 Z2152 98),(R Z3123 u128 128)⟩,⟨(R u65 Z434 65),Z1402,Z2343,Z3553⟩,⟨Z650,(R u43 Z1764 43),(R u123 Z2628 123),Z3794⟩,⟨(R Z967 u81 81),Z1959,(R Z2883 u55 55),Z3924⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4165,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1242,(R u43 Z2226 43),(R (R Z3226 u125 125) u128 128)⟩,⟨Z495,(R Z1446 u96 96),Z2369,Z3613⟩,⟨Z704,(R u34 Z1813 34),Z2678,Z3831⟩,⟨Z1021,Z2019,(R (R Z2935 u59 59) u61 61),Z3960⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1290 18),Z2268,Z3321⟩,⟨(R u79 Z550 79),Z1507,Z2452,Z3686⟩,⟨(R u79 Z804 79),Z1860,Z2732,Z3864⟩,⟨Z1064,Z2047,(R Z2990 u50 50),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),Z1344,(R (R Z2323 u111 111) u125 125),Z3473⟩,⟨Z615,(R Z1552 u96 96),Z2499,Z3756⟩,⟨Z917,(R Z1903 u97 97),Z2783,Z3896⟩,⟨(R u82 Z1119 82),(R u43 Z2077 43),(R u127 (R u123 Z3062 123) 127),(R (R Z4076 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4138,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1215,(R u98 Z2160 98),Z3196⟩,⟨(R u65 Z443 65),Z1414,Z2351,Z3574⟩,⟨(R u79 Z657 79),Z1778,(R Z2643 u119 119),Z3803⟩,⟨(R u18 Z983 18),(R (R Z1984 u7 7) u55 55),Z2901,Z3931⟩⟩,⟨⟨(R u1 Z212 1),Z1254,(R u43 Z2230 43),(R u63 Z3235 63)⟩,⟨(R Z510 u66 66),(R Z1470 u61 61),Z2375,Z3635⟩,⟨Z721,(R u98 Z1828 98),Z2691,Z3837⟩,⟨Z1032,Z2026,(R u123 Z2952 123),Z4025⟩⟩,⟨⟨(R u71 Z329 71),(R u18 Z1306 18),Z2276,Z3328⟩,⟨Z572,Z1519,Z2458,Z3718⟩,⟨(R u79 Z810 79),Z1872,(R (R Z2748 u119 119) u125 125),Z3874⟩,⟨(R Z1072 u81 81),Z2054,Z2998,Z4059⟩⟩,⟨⟨(R Z375 u7 7),(R Z1363 u59 59),(R Z2327 u125 125),Z3493⟩,⟨Z624,(R (R Z1574 u15 15) u32 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3762⟩,⟨Z935,(R u34 Z1911 34),Z2794,(R (R Z3903 u32 32) u96 96)⟩,⟨(R Z1151 u55 55),Z2097,Z3085,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4154,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1229 u96 96),(R u43 Z2179 43),(R Z3200 u61 61)⟩,⟨(R u65 Z450 65),Z1429,Z2359,Z3579⟩,⟨Z663,(R (R Z1796 u97 97) u107 107),Z2654,Z3809⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),(R (R Z2909 u119 119) u128 128),Z3943⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1267,Z2240,(R u63 Z3265 63)⟩,⟨(R u43 Z521 43),Z1479,(R u63 Z2385 63),Z3652⟩,⟨(R u79 (R u71 Z761 71) 79),(R u98 Z1839 98),(R Z2697 u114 114),Z3842⟩,⟨Z1043,Z2030,Z2966,Z4034⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R u82 Z1325 82),(R Z2297 u61 61),Z3337⟩,⟨Z585,Z1533,Z2474,Z3724⟩,⟨Z821,Z1881,Z2755,Z3880⟩,⟨(R u18 Z1087 18),Z2059,(R Z3013 u114 114),Z4063⟩⟩,⟨⟨(R u71 Z388 71),(R u123 Z1371 123),Z2331,Z3519⟩,⟨Z628,(R u98 Z1735 98),Z2597,Z3773⟩,⟨Z948,(R u98 Z1936 98),(R Z2805 u114 114),Z3912⟩,⟨(R (R Z1155 u7 7) u55 55),(R Z2115 u97 97),(R Z3094 u59 59),Z4111⟩⟩⟩,⟨⟨⟨⟨Z159,Z4160,Z159,Z159⟩,(R Z1234 u96 96),(R (R u43 Z2195 43) u59 59),Z3222⟩,⟨Z472,(R Z1441 u96 96),Z2364,Z3595⟩,⟨Z675,(R u34 Z1802 34),Z2665,Z3826⟩,⟨(R u82 Z1009 82),Z2015,Z2920,Z3951⟩⟩,⟨⟨Z249,(R Z1282 u81 81),Z2262,(R u63 Z3270 63)⟩,⟨(R u79 Z539 79),(R (R Z1497 u95 95) u125 125),(R u63 Z2396 63),Z3680⟩,⟨Z790,Z1852,(R (R Z2721 u55 55) u61 61),Z3858⟩,⟨Z1053,Z2042,Z2972,Z4041⟩⟩,⟨⟨(R u71 Z342 71),(R u82 Z1332 82),Z2307,Z3439⟩,⟨Z603,Z1545,(R (R Z2484 u111 111) u128 128),Z3738⟩,⟨(R u82 Z906 82),Z1894,(R Z2776 u50 50),Z3884⟩,⟨(R u82 Z1109 82),(R u43 Z2067 43),(R u127 (R u123 Z3049 123) 127),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1388 u95 95),Z2336,Z3539⟩,⟨(R u79 Z645 79),Z1746,(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨Z961,(R u98 Z1944 98),Z2873,Z3916⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2134 34),(R u123 Z3105 123),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4135,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1198,(R u98 Z2154 98),Z3177⟩,⟨(R u65 Z437 65),Z1403,Z2345,Z3560⟩,⟨Z652,Z1765,(R u123 Z2629 123),Z3797⟩,⟨(R Z969 u81 81),(R Z1979 u55 55),(R Z2884 u55 55),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4167,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1247,(R u43 Z2227 43),(R (R Z3227 u125 125) u128 128)⟩,⟨Z497,Z1447,Z2370,Z3620⟩,⟨Z713,Z1824,Z2679,Z3832⟩,⟨Z1023,Z2020,(R (R Z2938 u59 59) u61 61),Z4018⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1293 18),Z2269,Z3323⟩,⟨(R u79 Z555 79),Z1508,Z2453,Z3688⟩,⟨(R u79 Z805 79),Z1866,Z2736,Z3866⟩,⟨Z1065,Z2051,(R Z2991 u50 50),Z4053⟩⟩,⟨⟨(R u71 Z349 71),Z1347,(R Z2324 u111 111),Z3488⟩,⟨Z616,(R u63 Z1566 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3758⟩,⟨Z922,(R Z1904 u97 97),Z2787,Z3900⟩,⟨(R u82 Z1120 82),(R u43 Z2080 43),(R u123 (R Z3068 u107 107) 123),(R (R Z4077 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1218,(R u98 Z2161 98),Z3197⟩,⟨(R u65 Z446 65),Z1423,Z2356,Z3575⟩,⟨(R u79 Z658 79),Z1779,Z2647,Z3805⟩,⟨(R u18 Z985 18),(R u71 Z1988 71),Z2904,Z3934⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z1256 u17 17),(R u43 Z2232 43),(R u63 Z3236 63)⟩,⟨(R Z511 u66 66),(R Z1471 u61 61),Z2377,Z3639⟩,⟨Z723,(R u98 Z1836 98),Z2692,Z3839⟩,⟨Z1037,Z2027,(R u123 Z2953 123),Z4030⟩⟩,⟨⟨(R u71 Z330 71),(R u82 Z1316 82),Z2281,Z3331⟩,⟨Z573,Z1520,Z2459,Z3719⟩,⟨(R u79 Z812 79),(R Z1875 u33 33),(R (R Z2750 u119 119) u125 125),Z3875⟩,⟨(R Z1074 u81 81),Z2055,Z3003,Z4060⟩⟩,⟨⟨(R Z377 u7 7),(R Z1364 u59 59),(R (R Z2328 u111 111) u125 125),Z3495⟩,⟨Z625,(R u34 Z1719 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3763⟩,⟨Z936,(R u34 Z1916 34),Z2795,Z3906⟩,⟨(R (R Z1152 u7 7) u55 55),Z2109,Z3088,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4155,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1230 u96 96),(R u43 Z2185 43),(R Z3201 u61 61)⟩,⟨(R u65 Z452 65),Z1430,Z2361,Z3589⟩,⟨Z664,(R (R Z1798 u97 97) u107 107),Z2655,Z3816⟩,⟨(R u82 Z1000 82),Z2011,(R (R Z2910 u119 119) u128 128),Z3945⟩⟩,⟨⟨(R u65 Z237 65),Z1273,Z2242,(R u63 Z3266 63)⟩,⟨(R u43 Z522 43),Z1481,(R u63 (R u43 Z2388 43) 63),Z3661⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1840 98),Z2700,Z3847⟩,⟨(R Z1044 u17 17),Z2031,Z2968,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z336 71),(R u82 Z1328 82),(R Z2299 u61 61),Z3339⟩,⟨Z588,Z1534,Z2476,Z3733⟩,⟨(R Z829 u96 96),Z1886,Z2762,Z3881⟩,⟨(R u18 Z1094 18),Z2060,(R Z3015 u114 114),Z4064⟩⟩,⟨⟨Z393,(R u123 Z1376 123),Z2332,Z3521⟩,⟨Z637,(R u98 Z1736 98),Z2598,Z3774⟩,⟨Z950,(R u98 Z1937 98),Z2859,Z3913⟩,⟨(R u71 Z1158 71),Z2117,(R Z3096 u59 59),Z4112⟩⟩⟩,⟨⟨⟨⟨Z176,Z4161,Z176,Z176⟩,Z1235,(R (R u43 Z2196 43) u59 59),Z3223⟩,⟨Z486,(R Z1442 u96 96),Z2365,Z3596⟩,⟨Z680,(R u34 Z1803 34),(R Z2670 u50 50),Z3827⟩,⟨(R u82 Z1010 82),Z2016,Z2922,Z3952⟩⟩,⟨⟨Z261,(R Z1283 u81 81),Z2265,(R u63 Z3272 63)⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),(R u63 (R u43 Z2399 43) 63),Z3682⟩,⟨Z792,Z1854,(R (R Z2722 u55 55) u61 61),Z3859⟩,⟨Z1057,Z2043,Z2977,Z4044⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),(R u82 Z1334 82),Z2309,Z3445⟩,⟨Z612,Z1546,(R (R Z2485 u111 111) u128 128),Z3739⟩,⟨(R u82 Z907 82),Z1898,(R Z2778 u50 50),Z3885⟩,⟨(R u82 Z1113 82),Z2070,(R u127 (R u123 Z3051 123) 127),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z420 1),Z1394,Z2338,Z3540⟩,⟨(R u79 Z646 79),(R u43 Z1751 43),(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨Z962,(R u98 Z1948 98),(R Z2880 u55 55),Z3917⟩,⟨Z1182,(R u98 Z2145 98),(R u123 Z3106 123),Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
