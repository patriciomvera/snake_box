import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 14832853203) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 87421711769739) (lf 876623) (lf 87421711769739) (lf 87421711769739)) (node (lf 12953460911) (lf 3522871) (lf 12953460911) (lf 12953460911)) (node (lf 127008023109831) (lf 100066161770526) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 110511187435657) (lf 1794263) (lf 110511187435657) (lf 110511187435657)) (node (lf 6510092317) (lf 133605831098546) (lf 6510092317) (lf 6510092317)) (node (lf 1396146674501828646) (lf 3318163) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 7315628109) (lf 131953073193006) (lf 7315628109) (lf 7315628109))) (node (node (lf 96217938911371) (lf 1892455) (lf 96217938911371) (lf 96217938911371)) (node (lf 127005338427527) (lf 136904768684216) (lf 127005338427527) (lf 127005338427527)) (node (lf 33539064487979) (lf 3187075) (lf 33539064487979) (lf 33539064487979)) (node (lf 133605092925651) (lf 15705071722) (lf 133605092925651) (lf 133605092925651))) (node (node (lf 30238650327059) (lf 129758144512170) (lf 30238650327059) (lf 30238650327059)) (node (lf 128655344099466) (lf 3547567) (lf 128655344099466) (lf 128655344099466)) (node (lf 1441187618913452080) (lf 95667712540696) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 66526963769417) (lf 16242098290) (lf 66526963769417) (lf 66526963769417)))) (node (node (node (lf 1204363) (lf 68725718605901) (lf 1204363) (lf 1204363)) (node (lf 1288046537603203086) (lf 647215) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 132504104607919) (lf 3473723) (lf 132504104607919) (lf 132504104607919)) (node (lf 7047159881) (lf 14362591262) (lf 7047159881) (lf 7047159881))) (node (node (lf 11476787339) (lf 1761439) (lf 11476787339) (lf 11476787339)) (node (lf 319523) (lf 136905641320661) (lf 319523) (lf 319523)) (node (lf 1515577) (lf 3342697) (lf 1515577) (lf 1515577)) (node (lf 15906480269) (lf 14362820666) (lf 15906480269) (lf 15906480269))) (node (node (lf 936845489248256136) (lf 127008761233574) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1515697) (lf 1711436585126035516) (lf 1515697) (lf 1515697)) (node (lf 1414163272302936090) (lf 3539325) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 133605361344659) (lf 126457662455886) (lf 133605361344659) (lf 133605361344659))) (node (node (lf 87421443301511) (lf 110016382146554406048989228) (lf 87421443301511) (lf 87421443301511)) (node (lf 3288719403) (lf 3178789) (lf 3288719403) (lf 3288719403)) (node (lf 811075) (lf 14362542104) (lf 811075) (lf 811075)) (node (lf 136903762043081) (lf 126458870415456) (lf 136903762043081) (lf 136903762043081)))) (node (node (node (lf 2617434119) (lf 123709890863261) (lf 2617434119) (lf 2617434119)) (node (lf 6509813789) (lf 132506990543024) (lf 6509813789) (lf 6509813789)) (node (lf 16174686353) (lf 3375425) (lf 16174686353) (lf 16174686353)) (node (lf 14564335817) (lf 131951999451166) (lf 14564335817) (lf 14564335817))) (node (node (lf 1171471) (lf 123709823844560) (lf 1171471) (lf 1171471)) (node (lf 1368103) (lf 138554908754132) (lf 1368103) (lf 1368103)) (node (lf 66524816023607) (lf 3391859) (lf 66524816023607) (lf 66524816023607)) (node (lf 132505178595473) (lf 14362869824) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 14161207443) (lf 132506789404873) (lf 14161207443) (lf 14161207443)) (node (lf 1400875) (lf 139104060407996) (lf 1400875) (lf 1400875)) (node (lf 1548349) (lf 95667175669776) (lf 1548349) (lf 1548349)) (node (lf 14564368595) (lf 136353267253326) (lf 14564368595) (lf 14564368595))) (node (node (lf 828746454143238280) (lf 139104396091597) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3154436111) (lf 3244331) (lf 3154436111) (lf 3154436111)) (node (lf 1859779) (lf 131951596797976) (lf 1859779) (lf 1859779)) (node (lf 136903762026649) (lf 128658296356966) (lf 136903762026649) (lf 136903762026649)))) (node (node (node (lf 11208417415) (lf 1843419) (lf 11208417415) (lf 11208417415)) (node (lf 4362330129) (lf 1666395641519685682) (lf 4362330129) (lf 4362330129)) (node (lf 133603213598867) (lf 3342661) (lf 133603213598867) (lf 133603213598867)) (node (lf 129207314784459) (lf 113261375242286) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 96216999387275) (lf 133056343859394) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282355879) (lf 1693419987324829752) (lf 12282355879) (lf 12282355879)) (node (lf 12416639129) (lf 3375481) (lf 12416639129) (lf 12416639129)) (node (lf 132506252353737) (lf 133053792796736) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 86321931657363) (lf 16712016073) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816082649227) (lf 3350935) (lf 102816082649227) (lf 102816082649227)) (node (lf 106115557187741) (lf 123154966773776) (lf 106115557187741) (lf 106115557187741)) (node (lf 14564384967) (lf 1753189) (lf 14564384967) (lf 14564384967))) (node (node (lf 32437673615379) (lf 925799) (lf 32437673615379) (lf 32437673615379)) (node (lf 96768768688270) (lf 3359031) (lf 96768768688270) (lf 96768768688270)) (node (lf 1745101) (lf 113260167282716) (lf 1745101) (lf 1745101)) (lf 136903761928345)))) (node (node (node (node (lf 1138823) (lf 14698569931) (lf 1138823) (lf 1138823)) (node (lf 102815008792731) (lf 876591) (lf 102815008792731) (lf 102815008792731)) (node (lf 11879702673) (lf 3359035) (lf 11879702673) (lf 11879702673)) (node (lf 127008023044231) (lf 105563719991326) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 1138699) (lf 1794255) (lf 1138699) (lf 1138699)) (node (lf 6509764625) (lf 2007157) (lf 6509764625) (lf 6509764625)) (node (lf 1396146674501828630) (lf 3514795) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 14832738507) (lf 105565330604086) (lf 14832738507) (lf 14832738507))) (node (node (lf 7600842271574514024582) (lf 127558852821190) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450151) (lf 2072701) (lf 1450151) (lf 1450151)) (node (lf 33539064422427) (lf 3375485) (lf 33539064422427) (lf 33539064422427)) (node (lf 133605361361107) (lf 16107724912) (lf 133605361361107) (lf 133605361361107))) (node (node (lf 30238650327047) (lf 1062978719843958954) (lf 30238650327047) (lf 30238650327047)) (node (lf 7315234859) (lf 3383707) (lf 7315234859) (lf 7315234859)) (node (lf 106115490054320) (lf 100065759117336) (lf 106115490054320) (lf 106115490054320)) (node (lf 66526963769369) (lf 16644751480) (lf 66526963769369) (lf 66526963769369)))) (node (node (node (lf 1597579) (lf 68725987057749) (lf 1597579) (lf 1597579)) (node (lf 87421510402190) (lf 7584194609) (lf 87421510402190) (lf 87421510402190)) (node (lf 132503030849681) (lf 3506491) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027399367) (lf 123155906297886) (lf 14027399367) (lf 14027399367))) (node (node (lf 13624500363) (lf 1695903) (lf 13624500363) (lf 13624500363)) (node (lf 352291) (lf 139104664576213) (lf 352291) (lf 352291)) (node (lf 35737953558581) (lf 3309933) (lf 35737953558581) (lf 35737953558581)) (node (lf 13893165199) (lf 123157785346106) (lf 13893165199) (lf 13893165199))) (node (node (lf 936845489248239752) (lf 1908841) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1908913) (lf 139104597410012) (lf 1908913) (lf 1908913)) (node (lf 103916399648939) (lf 3383707) (lf 103916399648939) (lf 103916399648939)) (node (lf 8043744303020015894674) (lf 128656685744206) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 100615985504407) (lf 139104396091627) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719399) (lf 3227941) (lf 3288719399) (lf 3288719399)) (node (lf 1630403) (lf 123155503644696) (lf 1630403) (lf 1630403)) (node (lf 119311441666201) (lf 128657893703776) (lf 119311441666201) (lf 119311441666201)))) (node (node (node (lf 10134610055) (lf 139103322218653) (lf 10134610055) (lf 10134610055)) (node (lf 2080579601) (lf 132506722107568) (lf 2080579601) (lf 2080579601)) (node (lf 132504104607889) (lf 3522881) (lf 132504104607889) (lf 132504104607889)) (node (lf 15638077641) (lf 133051511095326) (lf 15638077641) (lf 15638077641))) (node (node (lf 25840603766799) (lf 1859683) (lf 25840603766799) (lf 25840603766799)) (node (lf 30239724199943) (lf 138555110105300) (lf 30239724199943) (lf 30239724199943)) (node (lf 66524279136281) (lf 3424627) (lf 66524279136281) (lf 66524279136281)) (node (lf 132506252353741) (lf 123158187999296) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 12013756563) (lf 16175145191) (lf 12013756563) (lf 12013756563)) (node (lf 32438747504683) (lf 3162371) (lf 32438747504683) (lf 32438747504683)) (node (lf 68723839311931) (lf 105562780467216) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443416787) (lf 138552290541646) (lf 16443416787) (lf 16443416787))) (node (node (lf 972861642219094152) (lf 138554371817676) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11142049619144025096206) (lf 3326251) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 11953940565911115726914) (lf 133051108442136) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 136904298930377) (lf 131956831289446) (lf 136904298930377) (lf 136904298930377)))) (node (node (node (lf 13356032135) (lf 1843415) (lf 13356032135) (lf 13356032135)) (node (lf 6509813777) (lf 134156727894226) (lf 6509813777) (lf 6509813777)) (node (lf 102266796662930) (lf 3391835) (lf 102266796662930) (lf 102266796662930)) (node (lf 129207314800843) (lf 14362722350) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 96216999387271) (lf 827491) (lf 96216999387271) (lf 96216999387271)) (node (lf 15503581351) (lf 136905574121688) (lf 15503581351) (lf 15503581351)) (node (lf 12953526425) (lf 3408249) (lf 12953526425) (lf 12953526425)) (node (lf 123709085524113) (lf 1753155) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 117108525703317) (lf 130307900334251) (lf 117108525703317) (lf 117108525703317)) (node (lf 129205167055019) (lf 3449251) (lf 129205167055019) (lf 129205167055019)) (node (lf 139101174472891) (lf 133050571571216) (lf 139101174472891) (lf 139101174472891)) (node (lf 14430134471) (lf 15436791910) (lf 14430134471) (lf 14430134471))) (node (node (lf 32437673615371) (lf 925775) (lf 32437673615371) (lf 32437673615371)) (node (lf 96768768655502) (lf 3408183) (lf 96768768655502) (lf 96768768655502)) (node (lf 116561924391106) (lf 14362574876) (lf 116561924391106) (lf 116561924391106)) (lf 8265118743802991411352)))) (node (node (node (node (lf 1204359) (lf 68725987057755) (lf 1204359) (lf 1204359)) (node (lf 102814874558611) (lf 843855) (lf 102814874558611) (lf 102814874558611)) (node (lf 16174686383) (lf 3391803) (lf 16174686383) (lf 16174686383)) (node (lf 7896134315035445444742) (lf 13087522846) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 2885902347) (lf 1794207) (lf 2885902347) (lf 2885902347)) (node (lf 6510092313) (lf 68727597867123) (lf 6510092313) (lf 6510092313)) (node (lf 1396146124410372118) (lf 3309923) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15906480331) (lf 14362787894) (lf 15906480331) (lf 15906480331))) (node (node (lf 792713258540826760) (lf 127558852821158) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1515687) (lf 1711436585663037500) (lf 1515687) (lf 1515687)) (node (lf 1414163272303001642) (lf 3391869) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 133605361377491) (lf 14362984526) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 87421443301523) (lf 129207784521898) (lf 87421443301523) (lf 87421443301523)) (node (lf 7315267629) (lf 3408159) (lf 7315267629) (lf 7315267629)) (node (lf 12953551024) (lf 105563317338136) (lf 12953551024) (lf 12953551024)) (node (lf 136903762043093) (lf 16913186940) (lf 136903762043093) (lf 136903762043093)))) (node (node (node (lf 1597587) (lf 68725987057741) (lf 1597587) (lf 1597587)) (node (lf 2080612377) (lf 132506990739664) (lf 2080612377) (lf 2080612377)) (node (lf 12953460881) (lf 3522875) (lf 12953460881) (lf 12953460881)) (node (lf 14564270279) (lf 126454441230366) (lf 14564270279) (lf 14564270279))) (node (node (lf 86321394720907) (lf 1008926177661403294) (lf 86321394720907) (lf 86321394720907)) (node (lf 811043) (lf 139104933028053) (lf 811043) (lf 811043)) (node (lf 66524279136309) (lf 3342701) (lf 66524279136309) (lf 66524279136309)) (node (lf 132505178595533) (lf 13087801408) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 12013707411) (lf 13282160193960349040712) (lf 12013707411) (lf 12013707411)) (node (lf 1908921) (lf 139104597409980) (lf 1908921) (lf 1908921)) (node (lf 103366643826842) (lf 83572547584016) (lf 103366643826842) (lf 103366643826842)) (node (lf 6241820755) (lf 131955220676686) (lf 6241820755) (lf 6241820755))) (node (node (lf 118207768879239) (lf 132507057873101) (lf 118207768879239) (lf 118207768879239)) (node (lf 3154468903) (lf 3326245) (lf 3154468903) (lf 3154468903)) (node (lf 1663171) (lf 126454038577176) (lf 1663171) (lf 1663171)) (node (lf 136904298930389) (lf 131956428636256) (lf 136904298930389) (lf 136904298930389)))) (node (node (node (lf 11208351879) (lf 139103053717661) (lf 11208351879) (lf 11208351879)) (node (lf 4362330137) (lf 1990771) (lf 4362330137) (lf 4362330137)) (node (lf 1466419) (lf 3547567) (lf 1466419) (lf 1466419)) (node (lf 15638143177) (lf 1753123) (lf 15638143177) (lf 15638143177))) (node (node (lf 25840603750411) (lf 106993846205060452603936802) (lf 25840603750411) (lf 25840603750411)) (node (lf 56628540203047) (lf 1693419988130267192) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953526455) (lf 3539315) (lf 12953526455) (lf 12953526455)) (node (lf 123709085556881) (lf 126456722931776) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 14161240211) (lf 16712016103) (lf 14161240211) (lf 14161240211)) (node (lf 32438747488267) (lf 3293443) (lf 32438747488267) (lf 32438747488267)) (node (lf 68723570860085) (lf 113259361976336) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443449557) (lf 14631485530) (lf 16443449557) (lf 16443449557))) (node (node (lf 972878684850667668) (lf 138554573168844) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 96218744414351) (lf 3440943) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679561) (lf 86871887822876) (lf 1679561) (lf 1679561)) (node (lf 123709622395033) (lf 131957099724906) (lf 123709622395033) (lf 123709622395033)))) (node (node (node (lf 84122371432583) (lf 1843407) (lf 84122371432583) (lf 84122371432583)) (node (lf 6510092319) (lf 134156727894194) (lf 6510092319) (lf 6510092319)) (node (lf 133053390700723) (lf 3490139) (lf 133053390700723) (lf 133053390700723)) (node (lf 129207314768011) (lf 123156980039726) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 96217938927759) (lf 860261) (lf 96217938927759) (lf 96217938927759)) (node (lf 15503646887) (lf 136905574121656) (lf 15503646887) (lf 15503646887)) (node (lf 16711688377) (lf 3424633) (lf 16711688377) (lf 16711688377)) (node (lf 132505178546321) (lf 1753283) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 1237015) (lf 130307900137643) (lf 1237015) (lf 1237015)) (node (lf 129205167022219) (lf 3482023) (lf 129205167022219) (lf 129205167022219)) (node (lf 139100906021021) (lf 85772107743256) (lf 139100906021021) (lf 139100906021021)) (node (lf 118211661586583) (lf 15705227370) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 50031738740763) (lf 925743) (lf 50031738740763) (lf 50031738740763)) (node (lf 96218677297294) (lf 3424567) (lf 96218677297294) (lf 96218677297294)) (node (lf 127008023060679) (lf 123155772080156) (lf 127008023060679) (lf 127008023060679)) (lf 51133398278171)))) (node (node (node (node (lf 1597575) (lf 68725718605909) (lf 1597575) (lf 1597575)) (node (lf 102814874558603) (lf 843823) (lf 102814874558603) (lf 102814874558603)) (node (lf 106114751783057) (lf 3440955) (lf 106114751783057) (lf 106114751783057)) (node (lf 1646665) (lf 113260301500446) (lf 1646665) (lf 1646665))) (node (node (lf 11476770955) (lf 1761487) (lf 11476770955) (lf 11476770955)) (node (lf 6510092305) (lf 139104933028083) (lf 6510092305) (lf 6510092305)) (node (lf 101167352037526) (lf 3342691) (lf 101167352037526) (lf 101167352037526)) (node (lf 15906513101) (lf 123157516910646) (lf 15906513101) (lf 15906513101))) (node (node (lf 936845489248256140) (lf 127558852591782) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1908903) (lf 1711436585662906428) (lf 1908903) (lf 1908903)) (node (lf 1414163272303001626) (lf 3416479) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 133605092909203) (lf 123159127523406) (lf 133605092909203) (lf 133605092909203))) (node (node (lf 118207768879251) (lf 1941613) (lf 118207768879251) (lf 118207768879251)) (node (lf 1433647) (lf 3490079) (lf 1433647) (lf 1433647)) (node (lf 12953518256) (lf 113259898847256) (lf 12953518256) (lf 12953518256)) (node (lf 119311441764505) (lf 123159932829786) (lf 119311441764505) (lf 119311441764505)))) (node (node (node (lf 106662426919046) (lf 123709890928797) (lf 106662426919046) (lf 106662426919046)) (node (lf 4362330141) (lf 132506990739632) (lf 4362330141) (lf 4362330141)) (node (lf 16174817457) (lf 3350935) (lf 16174817457) (lf 16174817457)) (node (lf 15638012103) (lf 128653464518686) (lf 15638012103) (lf 15638012103))) (node (node (lf 112710479126669) (lf 1843297) (lf 112710479126669) (lf 112710479126669)) (node (lf 1315106070263595042) (lf 1135043461982863572) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 35737953558553) (lf 3359091) (lf 35737953558553) (lf 35737953558553)) (node (lf 132505178595529) (lf 113262583201856) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 12013723795) (lf 136905372803303) (lf 12013723795) (lf 12013723795)) (node (lf 1908873) (lf 139104597278908) (lf 1908873) (lf 1908873)) (node (lf 103366643761306) (lf 86871082516496) (lf 103366643761306) (lf 103366643761306)) (node (lf 6241853525) (lf 133054732320846) (lf 6241853525) (lf 6241853525))) (node (node (lf 1253401) (lf 139104127639757) (lf 1253401) (lf 1253401)) (node (lf 3154468879) (lf 3227943) (lf 3154468879) (lf 3154468879)) (node (lf 1728707) (lf 128653061865496) (lf 1728707) (lf 1728707)) (node (lf 123709622493337) (lf 133055940280416) (lf 123709622493337) (lf 123709622493337)))) (node (node (node (lf 13355835527) (lf 139103053652125) (lf 13355835527) (lf 13355835527)) (node (lf 6509813785) (lf 1666395641519816754) (lf 6509813785) (lf 6509813785)) (node (lf 63225878470707) (lf 3293509) (lf 63225878470707) (lf 63225878470707)) (node (lf 1663051) (lf 105564793733166) (lf 1663051) (lf 1663051))) (node (node (lf 25840603750407) (lf 133606435250403) (lf 25840603750407) (lf 25840603750407)) (node (lf 10847144912193109418018) (lf 1693419988130136120) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 106115288719513) (lf 3252619) (lf 106115288719513) (lf 106115288719513)) (node (lf 132505178579089) (lf 131954281152576) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 14161436819) (lf 136905372803273) (lf 14161436819) (lf 14161436819)) (node (lf 90068884478223274941366282) (lf 3326211) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 68723570860077) (lf 14362476560) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564384979) (lf 15034138720) (lf 14564384979) (lf 14564384979))) (node (node (lf 972878684850667656) (lf 925803) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 96768768688294) (lf 3457327) (lf 96768768688294) (lf 96768768688294)) (node (lf 1745097) (lf 105563585773596) (lf 1745097) (lf 1745097)) (lf 136904298930329))) (node (node (node (lf 10268844169) (lf 1843359) (lf 10268844169) (lf 10268844169)) (node (lf 6509797401) (lf 134156727763122) (lf 6509797401) (lf 6509797401)) (node (lf 31339772698647) (lf 3539291) (lf 31339772698647) (lf 31339772698647)) (node (lf 8043708269824413548682) (lf 126455514972206) (lf 8043708269824413548682) (lf 8043708269824413548682))) (node (node (lf 113811198713999) (lf 893029) (lf 113811198713999) (lf 113811198713999)) (node (lf 15503515783) (lf 136905573990584) (lf 15503515783) (lf 15503515783)) (node (lf 16711622809) (lf 3449251) (lf 16711622809) (lf 16711622809)) (node (lf 132506252353681) (lf 15033983072) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 30238650343447) (lf 129758144512202) (lf 30238650343447) (lf 30238650343447)) (node (lf 102266259726474) (lf 3514795) (lf 102266259726474) (lf 102266259726474)) (node (lf 139101174472861) (lf 86871619387416) (lf 139101174472861) (lf 139101174472861)) (node (lf 14430036119) (lf 16107880560) (lf 14430036119) (lf 14430036119))) (node (node (lf 87421711769747) (lf 876647) (lf 87421711769747) (lf 87421711769747)) (node (lf 1450033) (lf 3506487) (lf 1450033) (lf 1450033)) (node (lf 127007083520135) (lf 95668115193886) (lf 127007083520135) (lf 127007083520135)) (lf 1558296054712582170)))))
set_option maxRecDepth 65536 in
private def p2242575 : Prog := (q (q (q (q (q (q (q (q (w 0xe7e1f9827d073d 0xe7c13c82870741 0xfce04e8390873f 0xbd21fbc09d0719) (w 0xb8418942f5867e 0xcf619f833c8627 0x5ea1fcc2370485 0xd2c18141eb83d6)) (q (w 0x27404c83588607 0x46608c800e87f7 0x5821fec1310241 0xef400743ff82a6) (w 0xb8e17183428803 0xbf2201c10f02cd 0xd1c18242db85b6 0x3a172c2e5060b))) (q (q (w 0x79c0f543ad875a 0x101610e83c483d7 0xbe216ec2dd05ed 0x4c41f142f78696) (w 0xd12098c3b1074a 0xb7c17342f9868e 0xe4413d838685bf 0x9f4143824c85cf)) (q (w 0x2bc16c82ec849b 0xbb618282fa85b3 0xf6a1a2c23704c1 0x91a203c3df049e) (w 0xbf2123c0bb04a6 0xa141c342f585ea 0xa041c742fd871a 0xa241d7438f870e)))) (q (q (q (w 0xa141ed4409872e 0x36407c440b878a 0x6440ca8292881b 0xcce19f83328323) (w 0xd2c197433f860e 0xa3c0d382728697 0x2841bd41a78526 0x10461a382fa881f)) (q (w 0xcea171c2e3065d 0xbd4090432f85f2 0xba41a082d285eb 0xad2169c0af0002) (w 0x78c15b42e98496 0xcc61a3833083c7 0xcee0a282ed0249 0xdd21a0c08d06d5))) (q (q (w 0x6bc0bd4347813e 0xb86170830c835f 0xd62099c13303c5 0x5120f1c38b0126) (w 0x30c07c430d85da 0x104e08b814686b3 0xf4a20ac0a306ad 0x32c1484417854a)) (q (w 0x7cc0bd4419851a 0xc6e208831a83e7 0xafa158c2b10575 0x5ea208c2bb019a) (w 0xb840a341b98372 0x107611483a48837 0xa4a087c10f051d 0x7bc0bd441f849e))))) (q (q (q (q (w 0x7b40f941ef83ea 0x6ce0d981b883e7 0x3f20dcc20503fd 0x86c1cd40fd86b2) (w 0x7fe113839a83eb 0x59a102c2530489 0xc640b94359821a 0x9d405f82048633)) (q (w 0x108606e8118817f 0xc02211c13b02cd 0x1f420d4301862a 0x106e0948166862b) (w 0x108a0fac1f50739 0xe5c1a883610226 0xd4604e809b012e 0x95412280c50581))) (q (q (w 0x95405e824486c3 0x91400d8184872f 0x31c124439d8486 0xaee12782ba884b) (w 0xa6a0b9c31702e5 0xc8c18e43178566 0x97c015819e863b 0x52c06f432384c2)) (q (w 0x5c60b88238884f 0x6120e5c16f0395 0x5b40cf416b82d6 0x2ae05580d682db) (w 0x2da06bc23f04d1 0x2b411a40b78152 0x61611e824c815b 0x20cfc2d50001)))) (q (q (q (w 0xbac057400185ae 0x8d619b82ee815f 0x67a057c337015d 0xc840b9419f8642) (w 0x8e618782f282e7 0x2b2000c30f0001 0x3a056c23b02d2 0xf0c0074169870a)) (q (w 0xa740e982a08477 0x8f615482ba83a7 0xc9a126c0570395 0x7b411e42698002) (w 0xb5613a825e847b 0xb5e06b81730655 0x5ea134c2690159 0xdfa10ac215042e))) (q (q (w 0x9ec1d0822906a2 0x44c0b242178736 0xa440c9828e85d7 0xbbe11b825e8327) (w 0xbce15581c10535 0xc3e136819904bd 0x63e124818f0489 0x72a190c087029d)) (q (w 0x7d2195c16d0012 0x44c0b341f5842e 0x7a40f2817a842f 0x90c0c6839c83cb) (w 0x7e40f8817a83d3 0x5dc12b82b083e3 0x90e136828c83f3 0x90a12bc26f02f5)))))) (q (q (q (q (q (w 0x93414e42438366 0xa94163424d8536 0x6b60d681ae851b 0xe62087c253021d) (w 0x3a0d7c1f503fe 0x8dc13240198032 0x1e403d800083eb 0x844107817a80f3)) (q (w 0x7fe20e838080f7 0x7460ea81d10535 0x3e20eac09d0701 0x90c0f942b18216) (w 0x2ec12241ed83da 0x90e086842283e7 0xbba067c0cf0095 0x2ec07b433784ea))) (q (q (w 0xe0608b829686a3 0x992007c04f001d 0x45c090439981be 0x5400b82488743) (w 0x98c0a5811a802b 0x9bc16582cd0346 0x52c10082ce802f 0x93408d820304ca)) (q (w 0x15c00b816f03ca 0x744153829d0536 0x99200bc2a70822 0x9320a5c261034a) (w 0x2741d741a383ae 0xe7a0d2c3c7070e 0xa6c02b811b01b6 0x26c1a94057853a)))) (q (q (q (w 0x52a0f2c3b30706 0x5bc0ca817b00ae 0x7ea02bc1d10536 0xb520cac175027e) (w 0x71410c81950406 0x15c15e81d1002e 0x74414d81a30536 0x88c12a81e8802f)) (q (w 0xa6c0b781d7049a 0xaf200bc01703a2 0x5ec12c81910192 0x5c0eb824d061e) (w 0x104414d816f03a2 0x52c13a8260802f 0xd6c08383b880af 0x656053838a82df))) (q (q (w 0x68e14e81d30565 0x9120e2c18f02d5 0x31407b41d1846e 0x3d404540c98192) (w 0x75e135828e81eb 0x59a0fdc417079d 0x3f2100c13b0202 0x4040b240fd81b2)) (q (w 0x93606d81a68407 0x5600a80c101f5 0x6d60da81bb02f5 0x38607d802901c1) (w 0xe0a0ddc24f051d 0xd7a12cc35f014a 0xd1c1af42638146 0xb360de817a854f))))) (q (q (q (q (w 0xe62167c22705cd 0x2ec08d82d58012 0x954122430f817a 0x94c1878244868f) (w 0xe1413283370842 0x6041c4430f846e 0x94c167816a8303 0x37c05d8245031e)) (q (w 0x140158181046e 0xb3e0c18388831f 0x63e015818f02d2 0xe140c782cf0231) (w 0x140e5418f8056 0x71c0b442cf82d6 0x66416741c78306 0x7240b4419982f6))) (q (q (w 0x6640ba817f0646 0x63c15081d3038e 0x8dc1c2825d0056 0x6740b441758302) (w 0xb9a0c7c32b0392 0x5fc0c7831704d6 0x9840c0817702fa 0x5de11b81750296)) (q (w 0x5fe002822102d5 0xaac0bf80bf02d1 0x6040ce81c30536 0x52c0bb817b04c2) (w 0x2fe11b838502ea 0x91405d828906fd 0x5ac179827504a6 0x5ec05f816d0006)))) (q (q (q (w 0x5d4130814b02ee 0x6041c38237070a 0x74c179830e817f 0x49a0bac23702f2) (w 0x46c05e8245019a 0xc5c0ee82b3053a 0x5ac0ba817b04de 0xe14001800901ba)) (q (w 0x2fc13282ef0302 0x95c18b40bd846e 0xe140c181c702ea 0xe2405f82ef046e) (w 0x5f41c440bd817a 0xd8205ec0bd017f 0x2f411b80dd831a 0x5ac12a839c82d7))) (q (q (w 0x60411b8385038e 0x108406f416b817a 0x954122801b0176 0x52c05e8237070a) (w 0x2f4154838502f6 0x5ac05f82370542 0xa6c0e383888037 0x2f200dc2370036)) (q (w 0x5ea05fc237072e 0x46c210814b01ba 0xc11b83850552 0x2fc05e801b0012) (w 0x2f411b80bf002e 0x5ec0be818e802f 0x6041c282650296 0x74c150801b0006))))))) (q (q (q (q (q (q (w 0xb9a001c237002e 0x6441b040bf8302 0x30c05f826d02f6 0xac1778255048a) (w 0x6c00b81d30006 0xe11b8385017a 0x5e136825102f5 0x8dc001842507f1)) (q (w 0x6e09a81668007 0xb8c16240bd8202 0x3ec01480f6817f 0x106020840c8053) (w 0x5340a780d9001d 0xfec0ca834e801f 0xac0b640c383ca 0x3da015c25f04c2))) (q (q (w 0x87c1eb40dd81c2 0x52e115835481c3 0x3820a6c1c50491 0xa941f2414f8146) (w 0x96c147416b87c2 0x5d60ac816482db 0x48a0bbc10106a1 0x2fc14b417f822e)) (q (w 0x4e405c8126817f 0xe9402f83688173 0x4e60d88292824f 0x6061c5809506d5) (w 0x51c14c81fd058d 0x636182833105f2 0x584057812b016d 0x8d419680d70516)))) (q (q (q (w 0x68405582f10472 0xb1c076802501c6 0xb841a18147028a 0xcd41a5823f0626) (w 0x2a40a98297017e 0x109c004811a804b 0x2a608381648013 0xc62055c03d0561)) (q (w 0xe22057c20d0416 0xb6205bc3570136 0x21420040e3825a 0x4ae11183d4810b) (w 0x4b61f0816b0701 0x63e14b833f0289 0x2d41ed82370409 0x2741d840b58162))) (q (q (w 0x65612782bc8323 0x824072818905ad 0xb1415b82b5040e 0x4c40b5828d07fe) (w 0x9ec1ef819507c6 0x8641e2840b07aa 0xeec0c883d7043a 0xc1c19e82c307b2)) (q (w 0x51418183430622 0x54c1d283e1022e 0x7dc15f41958762 0x67604e83d68333) (w 0x70e11b80bb068d 0x68a0e2c21d0815 0xb0c0e282370386 0xf741c4819107ae))))) (q (q (q (q (w 0xf8c119812c838f 0x654066813f048a 0xc1c19982c30176 0x45c0a2809506d2) (w 0xe941d8815307c2 0x5e420382ae827f 0xf141ce802b04f6 0x9041de821d0432)) (q (w 0x6841928173030e 0x8cc05681cd04ce 0xa5c14c82c5058e 0x714120813f0546) (w 0xc1c18183330686 0x71c1f08117028a 0xf641dd819107ae 0xec40a982c3074a))) (q (q (w 0xae1ee80d10712 0xf5c10e82810789 0x5ce1c4813f8322 0x5e603e821907a9) (w 0xae1d481730055 0x66c1ea807d0371 0x8741eb4173832e 0x102c0c8c09d030f)) (q (w 0xa4c07f83fe832b 0xfe41a4818b0626 0xa8c0bd8017058a 0x99c136829d03a6) (w 0x5e0a98345046e 0x62e1c483bd032a 0x15c11b827907b5 0xb0c098818b07be)))) (q (q (q (w 0x6541c440578762 0xf741d880570386 0xc740b9818680af 0xf5403e81470616) (w 0x5c420582650336 0x5c61f0811702a6 0x440568079064d 0xff40bf8147025a)) (q (w 0xeec17b83030696 0x45c0a982c3072a 0xa2c16b401187c2 0x3940e781890342) (w 0xadc15a828d058a 0xc4419c834307fe 0xf8c098816b0022 0x54c16183d90776))) (q (q (w 0x461d283e10762 0x9419a83010741 0xa8c1ce8233052e 0x7b415d81f9043a) (w 0xef4127809d07ae 0xf8408b83dd0586 0x6441e240258482 0x5c401283df04f6)) (q (w 0x9ec202402587ba 0x7dc160840700f3 0x4bc1b4809d07ae 0x90400880250252) (w 0xe941ee83b102e2 0xac09f80570712 0xf72008c3890752 0x8ac2054025827e)))))) (q (q (q (q (q (w 0xf7c07a80168057 0x14028827b029a 0x8ac0e58055078a 0x8dc11281d30542) (w 0xb02002c3bd0056 0x9ec11b840703d2 0x8ac1e2840b050a 0xef400281290262)) (q (w 0xb6c1d040058762 0x3ec0a280b1060e 0x2ac01e810b01a2 0x9ec05383df06ae) (w 0x8ac10f83c507ae 0x5e1f0811702a6 0x42c0f8826d0375 0xf7c20383570582))) (q (q (w 0xf141eb827b014e 0x4bc1b4822b043e 0x90400b81290262 0xef41ee80050056) (w 0xf12002c3b1074a 0x1414080178456 0x19403f808a800b 0x4400283a88057)) (q (w 0x107c11e81b2800b 0x344058833a8023 0xda2028c0f901f6 0x15e04b80558402) (w 0x1960a482e50111 0x19203fc2010009 0x3dc07d80d10062 0x1fc09380c502f2)))) (q (q (q (w 0x59c02b83d70752 0xe24080816502a2 0x404002407f800a 0xf40a783568157) (w 0xda40b380c501f6 0x14055807f0846 0x1fe13d83de800b 0xd5c10e810b078a)) (q (w 0x2ae04e809907ae 0xff2072c3890762 0xf8c16d814d0162 0x8dc0088307002a) (w 0x1f401283df028e 0xf1420583d504f6 0x2741eb821d0432 0xec40a983a5077a))) (q (q (w 0x1408a838901ca 0x46002811d0752 0xd5c01e802b0235 0x294053837b06d2) (w 0x1400883b10142 0x15c008c01101c2 0x49c09140158712 0xda2012c3a50402)) (q (w 0x15e1bd808d0846 0x51c18382db0049 0x59c0a8812902f2 0x541eb81010406) (w 0x1408a83a90712 0x28c02a40158022 0x22c1eb803d06ae 0x46c0278053043e))))) (q (q (q (q (w 0x160028011002a 0xf6a008c25303ad 0xf7406e827f0176 0x6ac124401584d6) (w 0xf6c05d823701f6 0x9dc13c83c507ba 0x6b2012c3df04f6 0x85420582cb0556)) (q (w 0xa44147819304a6 0x9601283bd002a 0xea408b83e10206 0xdec04c8357074a) (w 0xe2400283e5011e 0x441ef404f8762 0xa04205827b07ba 0x141f2816101fe))) (q (q (w 0xc0c188821d078a 0xf5403e804f028e 0xe2404e83d70432 0x8c2008c3a90762) (w 0x6640fb82ad036a 0x13e1de81290262 0xf7a029c10306ad 0x56168827b002a)) (q (w 0x13c00881510156 0xdec10e8213078a 0x23c1eb836906ae 0xe2404e80950132) (w 0x461d8800507ca 0x382027c0a701c1 0x14a02ac369014a 0xec40128053809e)))) (q (q (q (w 0x9600283e50022 0x20420080c10815 0x3ec028805d0116 0x45c02a802b0456) (w 0xf4029802507c2 0xe941d4804f06ae 0xf12012c3b10022 0x141f2822b002a)) (q (w 0xec4012815100a6 0x28407040158022 0x541bd80110762 0x9ac14083dc802b) (w 0x854029807f0326 0x141f2840f077a 0x8ac1e280150762 0x46008821f07ae))) (q (q (w 0xdec211809f06d1 0x15a00ac3d702be 0x87c1c4816502be 0x40400a8164804b) (w 0x9400283e50022 0x4400283e50202 0xe240ce83b0800b 0xe6c14484048023)) (q (w 0x460028011002b 0xe6c00bc289002d 0x482008c0050022 0x8dc0d14025861a) (w 0x45408b83e1009f 0xa0c1ee83a5004a 0xb22028c28707b6 0x99c0118001015e)))))))) (q (q (q (q (q (q (q (w 0xbbc1cc81e100c2 0xd0c0b982b90246 0xc0c18e833d05b6 0x92c0a2830b060e) (w 0x8dc0278245022a 0xe941ca83d90776 0xa0c1ee83e50752 0xa241e2828707b6)) (q (w 0x61f180050736 0xc1c122833d05d1 0x45c0c781450466 0xe9400083e102d6) (w 0xa1c1ed83d70752 0x61f180050736 0x2011c1e10309 0xe9402880b10166))) (q (q (w 0x6002839b0752 0x4540b9831b0241 0x1461f2804f03ea 0xe8417d818d0255) (w 0x1441f0816b022e 0x34407683e307ca 0xf5c1d483a50002 0xa1c1ed828307ba)) (q (w 0x141cd8289078a 0x44c0d880468003 0x7d41cc8357004e 0x3cc0b980310066) (w 0xc2418582dd063a 0x8dc0278115028a 0x9f41ef83a907ca 0xa1c1ed828307ba)))) (q (q (q (w 0x14e1cd8289078a 0xd401b8061033d 0xb7416d80f3024a 0x2b41848307064a) (w 0x5ac08b818f028a 0xe541dd805307c2 0xa0c00883a9074a 0xf8c002839b050e)) (q (w 0x19403e812a806b 0xea401a80f1023e 0xe6c14483c507ae 0xe941c48001000a) (w 0xc7c18a83d4806b 0x7d408a81730336 0xb1a01bc3e5009e 0xd2c06b8343041a))) (q (q (w 0x5ac0968117017e 0xcb4056803707c2 0x34406980e3064e 0xe541ec8001006a) (w 0xf5c1c483a9074a 0xa0c1ee827d07ca 0xa241e2828707b6 0x61f180050736)) (q (w 0xe9405a82f501e5 0xa0c1ee827d07be 0x9c06f4035822a 0x14408981b1008e) (w 0xc401980f106ae 0xf5c1d2804f006a 0xa0c1ee827d07be 0xa241e2828707b6))))) (q (q (q (q (w 0x141cd80110712 0x8c15a40278752 0x4b41a58339056e 0xb641938329015a) (w 0xa1c141839507b2 0x5ac1f2815502ae 0xe941d480270047 0xf8c002839b07ae)) (q (w 0x26c1ab40278002 0x4a40b181130063 0xf7c1eb80270067 0xe24000815104fa) (w 0x9e002839b0022 0x9a2019c03300a1 0x224096806100c6 0xbfc17d82df0662))) (q (q (w 0xb4a01ac3950776 0xd4092806100c6 0x3540a181410066 0x9c06880ef01da) (w 0x40a8815702aa 0xea41ca83d90776 0xe2400883e5074a 0xf7413e83df07ae)) (q (w 0xf1414383db0506 0xf8c002839b0512 0x46c0b982d48003 0x45409082ff063a) (w 0xea41f283a5009e 0x8dc14483c507ae 0xa1c1ed828307ba 0xda013c0050736)))) (q (q (q (w 0x13c0b181510012 0x441d480270252 0xf6c14183dd07ae 0xe6c14483c5050e) (w 0x8c0124009800a 0xf8408b80eb01d2 0x3fc07580090836 0xea41d283e30002)) (q (w 0xe6c1eb83890022 0x44c09c4001800a 0xf1400084070062 0x9f4143828907be) (w 0xe2400880050736 0x5c002801507ae 0x43a000c0050736 0xa0c1ef83dd04d6))) (q (q (w 0x4002839b04fa 0xe6c14383db0022 0x87c1c44001800a 0xda403580b8800b) (w 0xf5c0ce8389014a 0x5c1c440098002 0x24008c39b033a 0x560db82cc8013)) (q (w 0xa4a004c0090761 0xe6a00bc251037a 0x87400440238512 0x42c0678292804b) (w 0xc61368418804f 0xe6c018828307b9 0xef40f7802f004e 0x2541b4808f06f6)))))) (q (q (q (q (q (w 0xe2404c8357037e 0x9e00483b1043e 0x5ec08880170815 0x9c118820f0422) (w 0x2641bd8357037e 0xef410f8389011e 0x5e01283b10012 0x5c012c07907bd)) (q (w 0x409a80098012 0xc8200bc00906b2 0x94c09c402781b2 0xe3c00182fc8063) (w 0xa0413b83cc8007 0xa2413e83cc8067 0xde0438084806b 0xf1a018c1110061))) (q (q (w 0x6bc0ce82270512 0x314122404f813a 0xa241c34051819a 0x6bc0088229044e) (w 0x89c1d84011809e 0x13c0088408809f 0x2441bb40118022 0xe4c11483e0809f)) (q (w 0x156201801080a7 0xd202bc13702cd 0x4409d81af00aa 0x89c11580b6806b) (w 0xf5c01a80110486 0xd92008c035044e 0xd7201ac09d012e 0x15615380970122)))) (q (q (q (w 0x98a02ec41506d1 0x25c1a640618136 0xd64030c061069e 0x8bc0738011026a) (w 0x19609a840280c7 0x1ae1b3809f06f1 0x8a409a835900b9 0x8bc073801100c6)) (q (w 0x1e612981a680c7 0x6a038c05900e1 0xa141e3401b821a 0xa041e4407f87d2) (w 0xd601a82588103 0xe0a042c3f3076d 0x70414f404f809e 0x28404e8374810f))) (q (q (w 0xfdc1da404f809e 0xeb404e81688113 0x20604083f08123 0x20413f82850795) (w 0x21e15580868103 0x2ae0bf82ed0825 0x2b6019827b07e9 0x18603081e306d5)) (q (w 0xce01980ad0795 0xeca056c09706cd 0x42057c0350302 0xa041f540b18402) (w 0x19c03940b3878e 0xe4048405980b2 0xdf41a0838a8073 0x6c030405580aa))))) (q (q (q (q (w 0x60c06082488037 0x2d604b837080cf 0xf4205bc1d5074d 0x86c1f040b983f6) (w 0x3060088372817f 0x122067c1ef0461 0x1c2068c03b003a 0x3c200801f019a)) (q (w 0xdc14983bd004e 0xf5a007c10b01a2 0x2840478027800a 0xec4007837b006f) (w 0x36c139400f8152 0x31c02580f70352 0xdc1bd815d003e 0xa4400784230762))) (q (q (w 0x2007c10b0526 0x108a02bc00900ae 0x6404540718216 0xf4020802b01f6) (w 0x2741bd83890106 0xf5c03883b10142 0xef402b800f037e 0x254013400f8216)) (q (w 0x3341264019814a 0xbac0ad81670192 0xda408580190762 0x194000400f801e) (w 0x9a000c00f0012 0x4ec1b4809f011a 0x3e0b3815906f6 0x9e00b811305d6)))) (q (q (q (w 0x6601380190761 0xa4a020c21f0021 0x440df8057819a 0x19600c83690002) (w 0x9c01bc0370761 0xb400f804a804f 0x8403d80ce80e3 0x8602380490352)) (q (w 0x87402080710085 0x10e1de80110042 0x12c03b81a903dd 0x84021801d0026) (w 0xdec00881bf0522 0x641b48065004e 0x60888001077a 0x5c086800f02c9))) (q (q (w 0x92009c037001f 0x3f420040018002 0xf4045802b00d2 0xda41c480410106) (w 0x41eb80a5013a 0x241d8801306f6 0x2c41d84001801e 0xd5c1eb80a700ba)) (q (w 0x80401140098002 0xe241e2809306d2 0x41ab821f043a 0x264002400f8012) (w 0xd5c004800f0762 0x6dc02540018002 0x25c1b64005805e 0xf5a004c38d07d2))))))) (q (q (q (q (q (w 0x2f40d7822900c6 0x3e05e80110036 0x2009c2290001 0x3e00780178436) (w 0xfa404482010011 0x86c1428289035e 0x94c0f940198452 0x13403a80b48037)) (q (w 0x7640ed823b0542 0x32c124802903be 0xc0f980bb00a2 0x6bc0338229044e) (w 0x6c1f6827b0512 0x9ec10d8019046e 0x5ea00cc289035e 0xa41388119010e))) (q (q (w 0x1e40be818301ba 0x41412380bb051e 0xcc04083c104a6 0xa2414081af0032) (w 0x8041b34019844e 0xf1c04e83af012e 0x8a410d80030032 0x44056401b844e)) (q (w 0xc00c83c70036 0xe10d8229044e 0x30a00cc1eb00b1 0x30200dc0610402) (w 0x14c05f83ef012e 0xee40b78422803b 0x25c04e809b06e6 0x14c05f83ef003a)))) (q (q (q (w 0x8613d8370803b 0x2e2001c0030039 0x74400e4023852a 0xe8c00980b6803b) (w 0x9600b80110402 0x941b1809703fd 0xefa00bc017074e 0x1e003800b0122)) (q (w 0x4005c00d0031 0xd440b681f2801b 0xc116401984a6 0x43c12d81f28007) (w 0x4240b380cd02ee 0xa140d7836f06da 0x59a012c2890502 0x1aa013c10900ae))) (q (q (w 0x641c740298456 0x3ec01f82e705fa 0x2ec17e402b820e 0xe440d88026805f) (w 0xbc05d800904f2 0x4c05780610056 0x4e04b806f045e 0xe1c1c880310011)) (q (w 0x9f4144806f00c2 0x4ca004c1af050e 0xf4401182c5065e 0xc400e826707a6) (w 0x1e406680c5021e 0x85c0a8815f027a 0xf3200ec11305d6 0x9f4144801d0456))))) (q (q (q (q (w 0x8ac1e4401d835e 0x6bc1438289003a 0x1bc00780170052 0x4c00481af0512) (w 0x102200ec22f012e 0x24052801d0456 0x52c11780970026 0x4c0d782890012)) (q (w 0x2611780a3012e 0x242009c03b0071 0x11c068801d805a 0x30c009804f006a) (w 0x740224023845e 0x2c039801300da 0x1402d800103ce 0x4140278035003e))) (q (q (w 0x8a005c22f0186 0x8bc0618007002a 0x7c002800b001a 0x4140618035009e) (w 0x1f40554005845e 0x59c0a883ab0252 0x17c086816502ea 0xdac030800f002e)) (q (w 0x1e1c580af00aa 0x1fc13d801907d9 0x1c00883c70166 0x8841f382270006) (w 0x6a005c21b0452 0x1c008800b0206 0x884113800307ce 0x212001c21b0452)))) (q (w 0x2c40d2827b000a 0x8a410d80030022 0x940104005844e 0xc113809706ce) (w 0x86c1148005015e 0x1c004835e800f 0x41148003000a 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2242575 : (runProg 5 (evenMask 217) (s2242575,get4 s2242575 0) p2242575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h16 h31 h43 h55 h61 h84 h86 h95 h111 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u111 Z2303 111),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z646,(R u63 (R u55 Z2820 55) 63),Z646,Z646⟩,⟨(R u84 Z1213 84),Z3579,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1789,Z3964,Z1789,Z1789⟩⟩,⟨⟨Z185,(R u127 (R u111 Z2420 111) 127),Z185,Z185⟩,⟨(R u16 Z793 16),(R (R Z2964 u123 123) u125 125),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3756,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u34 Z1922 34),Z4030,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z340,Z2594,Z340,Z340⟩,⟨Z962,(R (R Z3122 u123 123) u128 128),Z962,Z962⟩,⟨Z1452,Z3866,Z1452,Z1452⟩,⟨Z2093,Z4094,Z2093,Z2093⟩⟩,⟨⟨Z524,(R (R Z2748 u119 119) u125 125),Z524,Z524⟩,⟨(R (R Z1074 u81 81) u86 86),Z3339,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1628 u31 31) u64 64),Z3922,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨Z2240,(R Z4121 u43 43),Z2240,Z2240⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2337,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z750 u31 31) u47 47),(R u63 (R u55 Z2826 55) 63),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨Z1217,Z3594,Z1217,Z1217⟩,⟨(R u34 Z1813 34),(R Z3970 u43 43),(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨(R u65 Z232 65),(R u127 (R u111 Z2427 111) 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2994,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1394,Z3800,Z1394,Z1394⟩,⟨(R u98 Z1950 98),(R Z4054 u43 43),(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z2646 u119 119) u123 123),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z3201 u61 61) u64 64),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3879,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2109,Z4108,Z2109,Z2109⟩⟩,⟨⟨Z543,Z2776,Z543,Z543⟩,⟨(R u55 Z1133 55),Z3488,(R u55 Z1133 55),(R u55 Z1133 55)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z3929 u43 43),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨Z2257,Z4135,Z2257,Z2257⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2370,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u16 Z781 16),(R (R Z2909 u119 119) u128 128),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u84 Z1227 84),Z3614,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u98 Z1836 98),Z3977,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z300,(R (R Z2487 u80 80) u128 128),Z300,Z300⟩,⟨Z917,(R (R Z3016 u90 90) u114 114),Z917,Z917⟩,⟨Z1401,Z3835,Z1401,Z1401⟩,⟨Z2047,(R Z4068 u43 43),Z2047,Z2047⟩⟩,⟨⟨(R u65 Z447 65),Z2679,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1023,(R (R Z3227 u125 125) u128 128),Z1023,Z1023⟩,⟨Z1500,Z3900,Z1500,Z1500⟩,⟨(R u98 Z2145 98),Z4112,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨(R Z612 u80 80),Z2793,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u55 Z1148 55),Z3521,(R u55 Z1148 55),(R u55 Z1148 55)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3936,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2265,Z4153,Z2265,Z2265⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 (R u111 Z2411 111) 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u16 Z785 16),(R (R Z2935 u59 59) u61 61),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1280,Z3641,Z1280,Z1280⟩,⟨Z1886,Z4022,Z1886,Z1886⟩⟩,⟨⟨Z329,(R (R Z2538 u81 81) u114 114),Z329,Z329⟩,⟨(R u84 Z948 84),(R (R Z3096 u59 59) u64 64),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u84 Z1428 84),Z3858,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2054,Z4076,Z2054,Z2054⟩⟩,⟨⟨Z486,(R u84 Z2693 84),Z486,Z486⟩,⟨Z1063,Z3328,Z1063,Z1063⟩,⟨Z1529,Z3909,Z1529,Z1529⟩,⟨(R u111 Z2201 111),(R Z4116 u43 43),(R u111 Z2201 111),(R u111 Z2201 111)⟩⟩,⟨⟨Z630,(R u63 (R u55 Z2811 55) 63),Z630,Z630⟩,⟨(R (R Z1179 u95 95) u119 119),Z3572,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 Z1739 98),Z3949,(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u111 Z2313 111),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z647,(R u63 (R u55 Z2821 55) 63),Z647,Z647⟩,⟨(R u84 Z1214 84),Z3589,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1792,Z3966,Z1792,Z1792⟩⟩,⟨⟨Z194,(R u127 (R u111 Z2422 111) 127),Z194,Z194⟩,⟨(R u16 Z795 16),Z2965,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3763,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1936 98),Z4035,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z352,(R (R Z2641 u119 119) u123 123),Z352,Z352⟩,⟨(R u84 (R u82 Z997 82) 84),Z3177,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1455,Z3873,Z1455,Z1455⟩,⟨Z2096,Z4096,Z2096,Z2096⟩⟩,⟨⟨Z529,(R Z2751 u125 125),Z529,Z529⟩,⟨(R u18 Z1083 18),Z3341,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1653 u80 80) u95 95),Z3923,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨Z2242,(R Z4122 u43 43),Z2242,Z2242⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2341,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z771 u80 80) u95 95),(R u55 Z2863 55),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨Z1218,Z3595,Z1218,Z1218⟩,⟨(R u98 Z1826 98),Z3972,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u65 Z239 65),(R u127 (R u111 Z2428 111) 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2997,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1395,Z3816,Z1395,Z1395⟩,⟨(R u111 Z2002 111),Z4056,(R u111 Z2002 111),(R u111 Z2002 111)⟩⟩,⟨⟨(R Z405 u80 80),Z2647,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z3224 u125 125) u128 128),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1478,Z3881,Z1478,Z1478⟩,⟨Z2112,Z4109,Z2112,Z2112⟩⟩,⟨⟨Z544,Z2781,Z544,Z544⟩,⟨(R u55 Z1136 55),Z3491,(R u55 Z1136 55),(R u55 Z1136 55)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3931,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2258,Z4136,Z2258,Z2258⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2371,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u16 Z782 16),(R (R Z2910 u119 119) u128 128),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1228,Z3619,Z1228,Z1228⟩,⟨(R u98 Z1837 98),Z3978,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z308,Z2488,Z308,Z308⟩,⟨Z934,(R (R Z3017 u90 90) u114 114),Z934,Z934⟩,⟨Z1404,Z3837,Z1404,Z1404⟩,⟨Z2051,Z4070,Z2051,Z2051⟩⟩,⟨⟨(R u65 Z449 65),(R u84 Z2680 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1025,Z3317,Z1025,Z1025⟩,⟨Z1504,Z3903,Z1504,Z1504⟩,⟨(R u98 Z2151 98),Z4113,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z2804 u86 86) u114 114),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1150 u31 31),Z3525,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3937,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨Z2266,Z4154,Z2266,Z2266⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 (R u111 Z2414 111) 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u16 Z786 16),(R (R Z2959 u123 123) u125 125),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1282 u81 81) u90 90),Z3735,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z1892,(R Z4023 u43 43),Z1892,Z1892⟩⟩,⟨⟨Z332,(R u34 (R u18 Z2551 18) 34),Z332,Z332⟩,⟨(R u84 Z950 84),(R (R Z3118 u123 123) u128 128),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u84 Z1437 84),Z3859,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2055,(R Z4081 u43 43),Z2055,Z2055⟩⟩,⟨⟨Z498,Z2733,Z498,Z498⟩,⟨Z1064,Z3333,Z1064,Z1064⟩,⟨Z1530,Z3915,Z1530,Z1530⟩,⟨(R u111 Z2207 111),(R Z4118 u43 43),(R u111 Z2207 111),(R u111 Z2207 111)⟩⟩,⟨⟨Z632,(R u63 (R u55 Z2814 55) 63),Z632,Z632⟩,⟨(R (R Z1180 u95 95) u119 119),Z3574,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z3950 u43 43),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩,Z2271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2332,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z650,(R u63 (R u55 Z2823 55) 63),Z650,Z650⟩,⟨(R u84 Z1215 84),Z3591,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1794,Z3968,Z1794,Z1794⟩⟩,⟨⟨(R u1 Z211 1),(R u127 (R u111 Z2424 111) 127),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u16 Z796 16),Z2966,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3773,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1937 98),(R Z4039 u43 43),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z2642 u119 119) u123 123),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z3199 u61 61) u64 64),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3874,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2102,(R Z4103 u43 43),Z2102,Z2102⟩⟩,⟨⟨Z539,(R (R Z2752 u119 119) u125 125),Z539,Z539⟩,⟨(R u18 Z1089 18),Z3462,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3925,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨Z2252,(R Z4123 u43 43),Z2252,Z2252⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2343,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u16 Z778 16),(R (R Z2906 u119 119) u128 128),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u84 Z1225 84),Z3596,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u98 Z1827 98),Z3975,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z275,(R u111 Z2430 111),Z275,Z275⟩,⟨(R u18 (R u1 Z840 1) 18),Z3003,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1398,Z3817,Z1398,Z1398⟩,⟨Z2040,Z4066,Z2040,Z2040⟩⟩,⟨⟨(R u65 Z440 65),(R Z2670 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z3225 u125 125) u128 128),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3895,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u34 Z2122 34),Z4110,(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩,⟨⟨Z547,Z2782,Z547,Z547⟩,⟨(R u55 Z1142 55),Z3496,(R u55 Z1142 55),(R u55 Z1142 55)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3934,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2261,Z4137,Z2261,Z2261⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2374,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u16 Z783 16),Z2912,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1235,Z3620,Z1235,Z1235⟩,⟨(R u98 Z1839 98),(R Z3995 u43 43),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z314,Z2511,Z314,Z314⟩,⟨Z935,(R (R Z3093 u59 59) u64 64),Z935,Z935⟩,⟨(R u84 Z1425 84),Z3841,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2052,Z4073,Z2052,Z2052⟩⟩,⟨⟨(R u65 Z450 65),(R u84 Z2682 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1037,Z3325,Z1037,Z1037⟩,⟨Z1507,Z3906,Z1507,Z1507⟩,⟨(R u98 Z2157 98),(R Z4114 u43 43),(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z2805 u86 86) u114 114),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1167,Z3539,Z1167,Z1167⟩,⟨(R u98 Z1735 98),Z3940,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2267,Z4158,Z2267,Z2267⟩⟩⟩,⟨⟨⟨Z172,(R u127 (R u111 Z2416 111) 127),Z172,Z172⟩,⟨(R u16 Z787 16),(R (R Z2960 u123 123) u125 125),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1283 u81 81) u90 90),Z3739,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z1898,Z4025,Z1898,Z1898⟩⟩,⟨⟨Z334,(R u34 (R u18 Z2557 18) 34),Z334,Z334⟩,⟨(R u84 Z952 84),(R (R Z3119 u123 123) u128 128),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u84 Z1438 84),Z3860,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2056,(R Z4082 u43 43),Z2056,Z2056⟩⟩,⟨⟨Z512,Z2736,Z512,Z512⟩,⟨Z1069,Z3335,Z1069,Z1069⟩,⟨Z1536,Z3918,Z1536,Z1536⟩,⟨Z2211,(R Z4119 u43 43),Z2211,Z2211⟩⟩,⟨⟨Z634,(R u63 (R u55 Z2815 55) 63),Z634,Z634⟩,⟨(R (R Z1181 u95 95) u119 119),Z3575,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1780,Z3952,Z1780,Z1780⟩,Z2283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2335,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z652,(R u63 (R u55 Z2824 55) 63),Z652,Z652⟩,⟨Z1216,Z3593,Z1216,Z1216⟩,⟨Z1799,Z3969,Z1799,Z1799⟩⟩,⟨⟨(R u65 Z226 65),(R u127 (R u111 Z2425 111) 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u16 Z797 16),Z2992,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3774,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1943 98),Z4041,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z2645 u119 119) u123 123),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z3200 u61 61) u64 64),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3875,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2106,Z4105,Z2106,Z2106⟩⟩,⟨⟨Z542,Z2753,Z542,Z542⟩,⟨Z1129,Z3465,Z1129,Z1129⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z3928,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨Z2253,Z4124,Z2253,Z2253⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z2368,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u16 Z780 16),(R (R Z2907 u119 119) u128 128),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u84 Z1226 84),Z3613,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u98 Z1828 98),Z3976,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z288,Z2435,Z288,Z288⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R Z3012 u114 114),(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1400,Z3833,Z1400,Z1400⟩,⟨Z2043,Z4067,Z2043,Z2043⟩⟩,⟨⟨(R u65 Z446 65),Z2678,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z3226 u125 125) u128 128),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3897,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u34 Z2128 34),Z4111,(R u34 Z2128 34),(R u34 Z2128 34)⟩⟩,⟨⟨Z565,Z2787,Z565,Z565⟩,⟨(R u55 Z1145 55),Z3501,(R u55 Z1145 55),(R u55 Z1145 55)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3935,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2262,Z4138,Z2262,Z2262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2375,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u16 Z784 16),(R (R Z2934 u59 59) u61 61),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1248,Z3639,Z1248,Z1248⟩,⟨Z1852,Z4019,Z1852,Z1852⟩⟩,⟨⟨Z317,Z2525,Z317,Z317⟩,⟨(R Z939 u20 20),(R (R Z3094 u59 59) u64 64),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1426,Z3854,Z1426,Z1426⟩,⟨Z2053,Z4075,Z2053,Z2053⟩⟩,⟨⟨(R u65 Z452 65),Z2690,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1046,Z3327,Z1046,Z1046⟩,⟨Z1509,(R Z3907 u43 43),Z1509,Z1509⟩,⟨(R u111 Z2197 111),(R Z4115 u43 43),(R u111 Z2197 111),(R u111 Z2197 111)⟩⟩,⟨⟨(R Z616 u80 80),(R u63 (R u55 Z2808 55) 63),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3540,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 Z1736 98),Z3946,(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2268⟩⟩,⟨⟨⟨(R u84 Z184 84),(R u127 (R u111 Z2418 111) 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u16 Z790 16),(R (R Z2961 u123 123) u125 125),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1349,Z3741,Z1349,Z1349⟩,⟨Z1900,Z4028,Z1900,Z1900⟩⟩,⟨⟨Z336,(R u34 (R u18 Z2560 18) 34),Z336,Z336⟩,⟨(R u84 Z953 84),(R (R Z3120 u123 123) u128 128),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u84 Z1440 84),Z3861,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2057,Z4086,Z2057,Z2057⟩⟩,⟨⟨Z518,(R (R Z2747 u119 119) u125 125),Z518,Z518⟩,⟨(R (R Z1070 u81 81) u86 86),Z3337,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1542,Z3919,Z1542,Z1542⟩,⟨(R u111 Z2214 111),(R Z4120 u43 43),(R u111 Z2214 111),(R u111 Z2214 111)⟩⟩,⟨⟨Z645,(R u63 (R u55 Z2817 55) 63),Z645,Z645⟩,⟨Z1182,Z3578,Z1182,Z1182⟩,⟨Z1782,Z3963,Z1782,Z1782⟩,(R (R Z2300 u47 47) u61 61)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2242575 ok2242575)
