import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2384413 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7717969971) (lf 958565) (lf 113259898847256)) (node (lf 117108257235091) (lf 3422904347) (lf 66528306159701) (lf 16107044899)) (node (lf 10671579275) (lf 127007486173319) (lf 3522845) (lf 1597554)) (node (lf 127005875364007) (lf 48934106587159) (lf 3318163) (lf 127005875364007))) (node (node (lf 11208351879) (lf 12685058197) (lf 1908841) (lf 105563585773596)) (node (lf 30238650327047) (lf 68723839311917) (lf 13872528070710125068344) (lf 15369355310)) (node (lf 1288081172555055126) (lf 927853687049044106) (lf 3408175) (lf 14362124374)) (node (lf 1400875) (lf 53332287348821) (lf 3342697) (lf 1400875))) (node (node (lf 13624500363) (lf 100617260679318) (lf 9150666052578913616040) (lf 105563719991326)) (node (lf 118209782145171) (lf 106115490054304) (lf 14020102025498287898684) (lf 12214681654)) (node (lf 105563922071704) (lf 13893189774) (lf 3506491) (lf 15436914790)) (node (lf 11879686285) (lf 977398781112287384) (lf 3539315) (lf 11879686285))) (node (node (lf 5570224147) (lf 106115288719541) (lf 1974385) (lf 12214255651)) (node (lf 119309428072601) (lf 1679561) (lf 3227907) (lf 136352327729216)) (node (lf 1876141) (lf 963886882651390098) (lf 3162439) (lf 933994)) (node (lf 96768768655502) (lf 12839492372788570325020) (lf 3359103) (lf 96768768655502)))) (node (node (node (lf 1597575) (lf 98968060313746) (lf 2007269) (lf 15369175064)) (node (lf 810733705035423890) (lf 172626681348122) (lf 68727597867061) (lf 16643981347)) (node (lf 1279072875734867994) (lf 8486466154191170060422) (lf 3473695) (lf 1597564)) (node (lf 8486285992611741450374) (lf 12617996333166656897046) (lf 3490145) (lf 8486285992611741450374))) (node (node (lf 13356032135) (lf 31339772796967) (lf 66528037642281) (lf 117658213859356)) (node (lf 84023517438318590189256710) (lf 103915929829532) (lf 136904835801273) (lf 11677876270)) (node (lf 87421577519247) (lf 7315497035) (lf 3359031) (lf 131955757547606)) (node (lf 7181033515) (lf 66526426882073) (lf 3457387) (lf 7181033515))) (node (node (lf 113810124955787) (lf 35737953558569) (lf 1630361895557480490) (lf 117658348077086)) (node (lf 118209782145159) (lf 581699) (lf 8658067569) (lf 12214829110)) (node (lf 811043) (lf 7584096335) (lf 3408193) (lf 16108003440)) (node (lf 8707709976289488486540) (lf 1810635) (lf 3252619) (lf 8707709976289488486540))) (node (node (lf 12013707411) (lf 106115288719513) (lf 132506990739632) (lf 1335363)) (node (lf 1269787) (lf 1876181) (lf 3350935) (lf 14362001475)) (node (lf 56628003282983) (lf 7852499029) (lf 3342667) (lf 136355548954736)) (node (lf 106114751783081) (lf 6510338127) (lf 3473791) (lf 106114751783081)))) (node (node (node (lf 1335443) (lf 7852204085) (lf 1612345848116297766) (lf 10201481240)) (node (lf 17044108140563) (lf 4362575901) (lf 136355885383860) (lf 100067235512366)) (node (lf 8117414157133615939732) (lf 1663051) (lf 3195173) (lf 15369617486)) (node (lf 7046766631) (lf 119311441748119) (lf 3342691) (lf 7046766631))) (node (node (lf 2885902347) (lf 1396146674501730326) (lf 132506789404873) (lf 131951865233436)) (node (lf 118207768879251) (lf 1441222253865304120) (lf 136904768684216) (lf 12214362166)) (node (lf 87421510402190) (lf 15906480331) (lf 3506487) (lf 827488)) (node (lf 95668988559498) (lf 136903762043093) (lf 3375473) (lf 95668988559498))) (node (node (lf 113811198697607) (lf 66524279136281) (lf 68726792478765) (lf 126454441230366)) (node (lf 7896026202252887867526) (lf 1630403) (lf 8658034785) (lf 117660629778496)) (node (lf 1859747) (lf 925773) (lf 3522881) (lf 1015909)) (node (lf 20267261990) (lf 1663131) (lf 3449251) (lf 20267261990))) (node (node (lf 12013756563) (lf 106115288703129) (lf 64329148555315) (lf 14362001443)) (node (lf 2080595987) (lf 56630687883271) (lf 3514795) (lf 1876163)) (node (lf 56628540137479) (lf 14295916693) (lf 3277139) (lf 16644014200)) (node (lf 132504104607913) (lf 6375989279) (lf 86871619387416) (lf 132504104607913)))) (node (node (node (lf 319495) (lf 16443154611) (lf 127558852821190) (lf 10469269532)) (node (lf 47830433718279) (lf 4094009373) (lf 66528306077753) (lf 113261375242286)) (node (lf 157232243359766) (lf 13893214411) (lf 3326245) (lf 13825359950)) (node (lf 15637749927) (lf 118761685926038) (lf 3457383) (lf 15637749927))) (node (node (lf 11476787339) (lf 101167352135846) (lf 136905372803273) (lf 10603487262)) (node (lf 118207768879239) (lf 106115557171361) (lf 68727329235005) (lf 12214599734)) (node (lf 106113677893785) (lf 1504253957890457670) (lf 3359035) (lf 16107044960)) (node (lf 11879686315) (lf 136903762043033) (lf 3539313) (lf 11879686315))) (node (node (lf 927837190347636870) (lf 66524816023593) (lf 110016824881924623227781164) (lf 136350046027806)) (node (lf 10330573028832560988180) (lf 1459221260487196738) (lf 8657838145) (lf 126456722931776)) (node (lf 1417385) (lf 12470386349580669698066) (lf 3227973) (lf 15435972710)) (node (lf 97318524477583) (lf 68725987057741) (lf 3375485) (lf 97318524477583))) (node (node (lf 15944596496403) (lf 136902151184537) (lf 1666395641519685682) (lf 15435874339)) (node (lf 10671595675) (lf 127007486189767) (lf 3211543) (lf 1597546)) (node (lf 100617059377319) (lf 14832803989) (lf 3424599) (lf 100617059377319)) (node (lf 1466419) (lf 125359560868002) (lf 100065759117336) (lf 1466419))))) (node (node (node (node (lf 1138823) (lf 7717937171) (lf 1876195) (lf 117657945423896)) (node (lf 99516339626131) (lf 172627352502314) (lf 66528306159669) (lf 16107462768)) (node (lf 1286173) (lf 127008023044231) (lf 3359007) (lf 16643981379)) (node (lf 127005338427527) (lf 52232641470535) (lf 3375457) (lf 127005338427527))) (node (node (lf 13355835527) (lf 16443220149) (lf 66528037642343) (lf 10469531676)) (node (lf 47830836371463) (lf 68723839311901) (lf 13872528070709319761976) (lf 126455514972206)) (node (lf 88521357615255) (lf 1679437) (lf 3440943) (lf 15369683030)) (node (lf 3154485291) (lf 66526426882133) (lf 3359083) (lf 3154485291))) (node (node (lf 94568470126730) (lf 1515577) (lf 1630362445917470794) (lf 10603749406)) (node (lf 100615985488007) (lf 106115489988768) (lf 1056863) (lf 131953610063926)) (node (lf 319523) (lf 13893157006) (lf 3522875) (lf 868453)) (node (lf 15906250925) (lf 1117012018962432152) (lf 3277173) (lf 15906250925))) (node (node (lf 5570256915) (lf 101717107974297) (lf 1657395039200706664) (lf 12215148598)) (node (lf 828750302635278484) (lf 1745097) (lf 3260675) (lf 12885917760)) (node (lf 1026919682631073954) (lf 1744981) (lf 3211591) (lf 16643981418)) (node (lf 96218677297294) (lf 14832803997) (lf 3383707) (lf 96218677297294)))) (node (node (node (lf 1204363) (lf 1482805) (lf 1892455) (lf 126454038577176)) (node (lf 954862087250813074) (lf 1548349) (lf 112434528969722038816768052) (lf 16644333688)) (node (lf 103914654638229) (lf 14564270279) (lf 3490079) (lf 117661569302606)) (node (lf 8486322021408760414342) (lf 12617996333166656798742) (lf 3514795) (lf 8486322021408760414342))) (node (node (lf 204807) (lf 31339772698647) (lf 13282160193960349040680) (lf 10469769244)) (node (lf 84023517546404981246148614) (lf 1581121) (lf 136905574121688) (lf 136351119769646)) (node (lf 87971601793174) (lf 761933) (lf 3408183) (lf 14362230870)) (node (lf 7181000715) (lf 66526963769429) (lf 3539307) (lf 7181000715))) (node (node (lf 113811198697611) (lf 35737953558553) (lf 1941613) (lf 10603986974)) (node (lf 6715326495144419672198) (lf 614467) (lf 8658067553) (lf 12885450816)) (node (lf 1368227) (lf 794703) (lf 3440961) (lf 1876082)) (node (lf 1433647) (lf 1728715) (lf 3375481) (lf 1433647))) (node (node (lf 10403111059) (lf 136902151184567) (lf 16175169712) (lf 1597603)) (node (lf 2080612379) (lf 1026937276964864194) (lf 3416479) (lf 14362894422)) (node (lf 56628540153895) (lf 6241820693) (lf 3490127) (lf 16107143280)) (node (lf 132503030849705) (lf 6510338079) (lf 3506559) (lf 132503030849705)))) (node (node (node (lf 1597587) (lf 12416622771) (lf 1612345848116068390) (lf 136349643374616)) (node (lf 17044108140551) (lf 8389140541) (lf 134705476960436) (lf 105564793733166)) (node (lf 8117414157133615939724) (lf 58829174300683) (lf 3227941) (lf 126457662455886)) (node (lf 7046897705) (lf 119311441649815) (lf 3359079) (lf 7046897705))) (node (node (lf 5033517067) (lf 1396146124410372118) (lf 132506789404841) (lf 10469916700)) (node (lf 87421443301511) (lf 175930450911292) (lf 70926889492541) (lf 13087719478)) (node (lf 88521357631641) (lf 15906611405) (lf 3522871) (lf 1876064)) (node (lf 1417261) (lf 119311441764505) (lf 3441009) (lf 1417261))) (node (node (lf 113811198828687) (lf 66524816023605) (lf 68727060930637) (lf 10604068894)) (node (lf 7896026205551489900678) (lf 1663171) (lf 8658034753) (lf 12885688384)) (node (lf 10773348927599370633250) (lf 925793) (lf 3547567) (lf 1876092)) (node (lf 166029410254886) (lf 120960373571738) (lf 3539321) (lf 166029410254886))) (node (node (lf 14161240211) (lf 136902151184565) (lf 64329148424243) (lf 14362632278)) (node (lf 2080595979) (lf 12027736546106338197510) (lf 3547567) (lf 15435874371)) (node (lf 88858040197222780681601030) (lf 14832836821) (lf 3293523) (lf 88858040197222780681601030)) (node (lf 864788446912544936) (lf 12987084341976450695256) (lf 10200834072) (lf 864788446912544936)))) (node (node (node (lf 2617434119) (lf 12685090997) (lf 127558852821158) (lf 10940022812)) (node (lf 47832447000599) (lf 8389107757) (lf 66528305946681) (lf 117659421818926)) (node (lf 1288081172555055126) (lf 113813212455051) (lf 3211559) (lf 136353267253326)) (node (lf 12416589993) (lf 118761685827734) (lf 3539303) (lf 12416589993))) (node (node (lf 13624270987) (lf 101167352135830) (lf 136905372803241) (lf 10940039198)) (node (lf 118209782161559) (lf 106115557105825) (lf 14020102025498824900700) (lf 12214640694)) (node (lf 88521290514584) (lf 113813078204559) (lf 3391803) (lf 933984)) (node (lf 12684992683) (lf 136903762026649) (lf 3359091) (lf 12684992683))) (node (node (lf 1204243) (lf 66524816023577) (lf 132507057627309) (lf 10604216350)) (node (lf 101715094462613) (lf 1646787) (lf 3162371) (lf 12885770304)) (node (lf 1482921) (lf 14430150867) (lf 3260741) (lf 136354877866086)) (node (lf 96218744414351) (lf 68725987057693) (lf 3391869) (lf 96218744414351))) (node (node (lf 46731190542357) (lf 4094058539) (lf 1666395090623021106) (lf 15436374118)) (node (lf 10537361555) (lf 127008023060679) (lf 3424537) (lf 16107044931)) (node (lf 127005338443943) (lf 9003002018649834406036) (lf 3490135) (lf 127005338443943)) (node (lf 3691421747) (lf 827491) (lf 105563317338136) (lf 3691421747))))) (node (node (node (node (lf 1204359) (lf 100617462112403) (lf 1908965) (lf 10201333784)) (node (lf 117108525670547) (lf 172627352502298) (lf 68727329415253) (lf 933923)) (node (lf 51131384569883) (lf 7896134315035445444742) (lf 3408159) (lf 16644595832)) (node (lf 127005875298439) (lf 52232641470487) (lf 3408225) (lf 127005875298439))) (node (node (lf 11208417415) (lf 9002857885867424759956) (lf 62129454243881) (lf 13087506460)) (node (lf 47832447049751) (lf 106115557138589) (lf 136905641238745) (lf 11677810734)) (node (lf 88521357615247) (lf 630859) (lf 3457327) (lf 126458199326806)) (node (lf 7181017131) (lf 66526963769431) (lf 3391851) (lf 7181017131))) (node (node (lf 112161729912970) (lf 35737953558581) (lf 1630362445917470762) (lf 13087522846)) (node (lf 118208171532423) (lf 106115221553312) (lf 25636634718) (lf 12214747190)) (node (lf 352291) (lf 113813011087502) (lf 3350935) (lf 1876074)) (node (lf 12684992653) (lf 1117012018828214424) (lf 3309941) (lf 12684992653))) (node (node (lf 5570453523) (lf 136901614297269) (lf 132507057856689) (lf 12885426211)) (node (lf 7969822190145161576596) (lf 1876169) (lf 3293443) (lf 13825065027)) (node (lf 1368103) (lf 6241820755) (lf 3162443) (lf 1015914)) (node (lf 106114751783085) (lf 14832738461) (lf 3408255) (lf 106114751783085)))) (node (node (node (lf 1335435) (lf 3825639475) (lf 57731273482279) (lf 10201415704)) (node (lf 954862087519248530) (lf 4362575925) (lf 112434676557187076642734132) (lf 1015843)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 3522847) (lf 13825212494)) (node (lf 8486322024707295297670) (lf 12617996332616565440534) (lf 3162467) (lf 8486322024707295297670))) (node (node (lf 335897) (lf 1396146674501828646) (lf 13282196226605860028456) (lf 126454307012636)) (node (lf 87421443301523) (lf 175926223011896) (lf 136905574121656) (lf 11677958190)) (node (lf 87971601793166) (lf 893005) (lf 3424567) (lf 136353804124246)) (node (lf 95669055742114) (lf 53332287332377) (lf 3342701) (lf 95669055742114))) (node (node (lf 96217938911367) (lf 66524816023607) (lf 68727060930667) (lf 10604027934)) (node (lf 7895918115861830975622) (lf 680003) (lf 8658067521) (lf 13087801408)) (node (lf 1400995) (lf 925775) (lf 3473729) (lf 16643981413)) (node (lf 166029410254886) (lf 14161633435) (lf 3408249) (lf 166029410254886))) (node (node (lf 12013723795) (lf 136901614297257) (lf 16175136944) (lf 13825064995)) (node (lf 1946378259) (lf 1630279) (lf 3449251) (lf 786499)) (node (lf 30239724199943) (lf 14564368595) (lf 3539279) (lf 16643981426)) (node (lf 132504104607919) (lf 6376054863) (lf 3539327) (lf 132504104607919)))) (node (node (node (lf 873787397950750854) (lf 12685058227) (lf 1612345298024710182) (lf 10201563160)) (node (lf 30238650343447) (lf 4094074909) (lf 2039929) (lf 11677491246)) (node (lf 8117414155484147122316) (lf 12175202411205714526218) (lf 3260709) (lf 13825294414)) (node (lf 11879653543) (lf 118211661586583) (lf 3408231) (lf 11879653543))) (node (node (lf 9597722763) (lf 101717107859607) (lf 136904835915977) (lf 136349911810076)) (node (lf 100615985504407) (lf 175930450911288) (lf 68727329366109) (lf 113261912113206)) (node (lf 106113677910173) (lf 1062970472097464460) (lf 3211577) (lf 15435874400)) (node (lf 4094009387) (lf 136903762043081) (lf 3457393) (lf 4094009387))) (node (node (lf 783713206178758790) (lf 66524279119897) (lf 68727060930605) (lf 131951999451166)) (node (lf 7896026205551422750854) (lf 1728707) (lf 8657969249) (lf 12885729344)) (node (lf 1417379) (lf 1728595) (lf 3178821) (lf 15435907174)) (node (lf 97318524510375) (lf 1810525) (lf 3187075) (lf 97318524510375))) (node (node (lf 14161436819) (lf 106115288604825) (lf 1666395641519816786) (lf 786467)) (node (lf 87421711769747) (lf 12027736550504384708614) (lf 3383707) (lf 15436636262)) (node (lf 88859811084653856798556166) (lf 16443449557) (lf 3342675) (lf 88859811084653856798556166)) (node (lf 1080961229026328744) (lf 63229100089443) (lf 10939990040) (lf 1080961229026328744)))) (node (node (node (lf 4765048839) (lf 12416622741) (lf 127558852591782) (lf 95667980976156)) (node (lf 30238650327059) (lf 8389107741) (lf 13872528070710125199448) (lf 11677728814)) (node (lf 157236471259162) (lf 13758980235) (lf 3326247) (lf 13825441870)) (node (lf 15637815465) (lf 118211594469526) (lf 3211625) (lf 15637815465))) (node (node (lf 11476885643) (lf 828762948696850582) (lf 8855486620552901755048) (lf 95668115193886)) (node (lf 100615985488019) (lf 106115288670369) (lf 14020102025498824900668) (lf 15369420854)) (node (lf 105563922088092) (lf 13893189830) (lf 3440955) (lf 16643981408)) (node (lf 15906218155) (lf 136903761928345) (lf 3391859) (lf 15906218155))) (node (node (lf 1812111379) (lf 94300641405253634983526424) (lf 131957302001836) (lf 11677319203)) (node (lf 101715631349911) (lf 1679555) (lf 3187075) (lf 131954281152576)) (node (lf 1876137) (lf 118211795902611) (lf 3293509) (lf 15436054630)) (node (lf 96768768688294) (lf 68725718556701) (lf 3416479) (lf 96768768688294))) (node (node (lf 46732801187861) (lf 4094058523) (lf 2007157) (lf 868387)) (node (lf 10537361547) (lf 127008023109831) (lf 3522841) (lf 16107724912)) (node (lf 127005875314855) (lf 1761367) (lf 3539287) (lf 127005875314855)) (node (lf 7717953587) (lf 860261) (lf 10201096216) (lf 7717953587))))) (node (node (node (node (lf 1335431) (lf 100067639189666) (lf 1941733) (lf 10201374744)) (node (lf 117110136348821) (lf 172627352436762) (lf 68727329415221) (lf 1335410)) (node (lf 10478164998020038606868) (lf 8486430125394151096454) (lf 3440927) (lf 1015875)) (node (lf 6715398561535624495238) (lf 12617996333166656897094) (lf 3440993) (lf 6715398561535624495238))) (node (node (lf 13355901063) (lf 1499191) (lf 66527500754985) (lf 113260167282716)) (node (lf 47832446984199) (lf 106115557073053) (lf 136905641238713) (lf 131953073193006)) (node (lf 88521357582479) (lf 6241755211) (lf 3522863) (lf 14362165334)) (node (lf 3154468875) (lf 53332287348761) (lf 3441003) (lf 3154468875))) (node (node (lf 96217938911371) (lf 66524279136309) (lf 1630362445917274154) (lf 113260301500446)) (node (lf 118209782210711) (lf 1597507) (lf 8658067577) (lf 136351656640566)) (node (lf 417827) (lf 6510207053) (lf 3375425) (lf 16107044965)) (node (lf 15906349229) (lf 1810643) (lf 3342709) (lf 15906349229))) (node (node (lf 10134659219) (lf 106115288719529) (lf 16175169768) (lf 12886237248)) (node (lf 972878684850667668) (lf 1745101) (lf 3326211) (lf 13826023502)) (node (lf 30239724216359) (lf 7852433491) (lf 3244363) (lf 16107061360)) (node (lf 132503030849709) (lf 6510338135) (lf 3441023) (lf 132503030849709)))) (node (node (node (lf 1597579) (lf 4094107701) (lf 1612345848116297798) (lf 131951596797976)) (node (lf 1237015) (lf 4362575917) (lf 136905641074869) (lf 1335420)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 3178789) (lf 13825253454)) (node (lf 3825541159) (lf 119311441748167) (lf 3309923) (lf 3825541159))) (node (node (lf 1138699) (lf 1396146674501828630) (lf 136905372803303) (lf 10469851164)) (node (lf 100615582834835) (lf 1441222253865304120) (lf 136905573990584) (lf 105565330604086)) (node (lf 87971601760398) (lf 7315628109) (lf 3473719) (lf 14362312790)) (node (lf 94569476931722) (lf 66526963769369) (lf 3285391) (lf 94569476931722))) (node (node (lf 113810124955783) (lf 66524279136297) (lf 68726792478797) (lf 15369224222)) (node (lf 7896026205551489900690) (lf 811075) (lf 8658034801) (lf 113262583201856)) (node (lf 1466531) (lf 794701) (lf 3506497) (lf 16644874360)) (node (lf 20267261994) (lf 1728667) (lf 3424633) (lf 20267261994))) (node (node (lf 14161207443) (lf 136901614297241) (lf 132506990739632) (lf 13825761358)) (node (lf 1946378251) (lf 56630687948871) (lf 3482023) (lf 1597536)) (node (lf 56628540203047) (lf 16443416787) (lf 3162451) (lf 1015922)) (node (lf 132504104607917) (lf 6376054815) (lf 85772107743256) (lf 132504104607917)))) (node (node (node (lf 1105927) (lf 12148170901) (lf 128108608413863) (lf 86871887822876)) (node (lf 47830836387863) (lf 8389107765) (lf 66528306077785) (lf 13087653934)) (node (lf 1302559) (lf 12175328511995280900106) (lf 3309861) (lf 131955220676686)) (node (lf 12416524455) (lf 118761685926086) (lf 3424615) (lf 12416524455))) (node (node (lf 10403045515) (lf 100617327796375) (lf 136904835915945) (lf 10469998620)) (node (lf 118208171548823) (lf 106115557171377) (lf 68727329366077) (lf 117659958689846)) (node (lf 106113677910169) (lf 1695823) (lf 3277113) (lf 868448)) (node (lf 7315234859) (lf 119311441666201) (lf 3482023) (lf 7315234859))) (node (node (lf 927828394254614662) (lf 35737953443865) (lf 68726792233005) (lf 10604134430)) (node (lf 1253401) (lf 1859779) (lf 8657969217) (lf 15369502784)) (node (lf 1482915) (lf 63227757764691) (lf 3195205) (lf 131956831289446)) (node (lf 97318524510351) (lf 68725987057749) (lf 3219847) (lf 97318524510351))) (node (node (lf 7748434236364146507923) (lf 136902151184553) (lf 1666395641519816754) (lf 1335392)) (node (lf 87421711769739) (lf 118211393167559) (lf 3162391) (lf 868419)) (node (lf 88859811120682653817520134) (lf 16443482325) (lf 3359063) (lf 88859811120682653817520134)) (node (lf 1080969475564863656) (lf 106993846205060452603936802) (lf 95667712540696) (lf 1080969475564863656)))) (node (node (node (lf 10134610055) (lf 16443187381) (lf 127008761233574) (lf 100066027552796)) (node (lf 47830836371475) (lf 68723839311925) (lf 13872528070710125199416) (lf 11677769774)) (node (lf 157236471259158) (lf 13893197963) (lf 3359023) (lf 14362083414)) (node (lf 15637881001) (lf 1777753) (lf 3309929) (lf 15637881001))) (node (node (lf 13624369291) (lf 101167352037526) (lf 9150634525732254580904) (lf 100066161770526)) (node (lf 118208171532435) (lf 106115490054320) (lf 14020102025498824769596) (lf 126456051843126)) (node (lf 105563922088088) (lf 113813011087502) (lf 3473723) (lf 1015904)) (node (lf 12685025453) (lf 1117012018962530504) (lf 3424627) (lf 12685025453))) (node (node (lf 1812127763) (lf 94300641436780481642561560) (lf 130307430383788) (lf 11678277678)) (node (lf 119307817394327) (lf 1745091) (lf 3195139) (lf 12885835840)) (node (lf 1482925) (lf 14430134419) (lf 3342661) (lf 16107044970)) (node (lf 96768768688270) (lf 12839366271999003951132) (lf 3539325) (lf 96768768688270))) (node (node (lf 86321931657363) (lf 4093992987) (lf 68727597867123) (lf 1335402)) (node (lf 10671579283) (lf 118211393151111) (lf 3490077) (lf 933955)) (node (lf 100617059360903) (lf 48934106587207) (lf 3244381) (lf 100617059360903)) (node (lf 3691405331) (lf 893029) (lf 13087473688) (lf 3691405331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da439e83490e35 0x164e2f185928ee7 0x151c281c5e30a05 0x1dde2e885228eeb) (w 0x10540e687798b2e 0x1df601c83408ef7 0x1dfe39a84230e79 0x151a3c0c3af0c15)) (q (w 0xebc30747838bc6 0x15423c2c7690e72 0x1e0439a455189e6 0x13c42a747818eb6) (w 0x173a3c3c50b056a 0x152e2a587898ba2 0x16ce2e785d10b65 0xbaa3c5c01f0685))) (q (q (w 0x178c28f478d876e 0x173c2e885868f1f 0x173e211849c8b0f 0x1e4627a85e10989) (w 0x17823c9c5e30b95 0x13142c187958bc6 0x103c2c985ca8f2f 0x14e23ccc4230b9e)) (q (w 0xd4c3ab45398bc6 0x1e761a986548f37 0x10543cfc4ef0b31 0x1e563ca85ca8f43) (w 0x1e962e787a3898a 0x14a228fc7830a3d 0xe5419e47938f26 0x1ea617e833c8f4f)))) (q (q (q (w 0x16c23d5c1990881 0xec1a147ad8bc6 0x1ec61a9875e8f5f 0xd0218dc31b05d5) (w 0x13cc28647b3806e 0x1ede0b781cc8f6b 0x1ee63b483530e79 0x13123ddc0210685)) (q (w 0x13cc2f647bd8bd6 0x1422286c50d098a 0x18c23dfc5250b6e 0xbb41a147c18522) (w 0x1f160b781d08f87 0x9023e3c08f0475 0x73a3e4c41502ca 0x1f3631e87cb8352))) (q (q (w 0x8b23e7c0c70261 0x105c21f47d1849a 0xa4c15747d3861a 0x122414b84bc8fab) (w 0x25408f4489898e 0x1f6629c85468faf 0x15623edc1390da5 0xf7c16c857f0b92)) (q (w 0x1f760c0841a87bf 0x1a4c35786d9085e 0x12c23efc6e10dba 0x14c09647e18772) (w 0x1bac33980148fc7 0x1a4402986b48fcb 0x1fa627a85d88fcf 0x153c2c4c58b0b11))))) (q (q (q (q (w 0x1fb60f882c48fd7 0x14b22b5c58b0ad5 0x17742a447ef89da 0x177429d45498bb6) (w 0x1cfa3f9c5050fe3 0x1c2400a47f5899a 0x199c00a47f78d1e 0x1bbc00a47f98d9a)) (q (w 0x13a42af47fb8cee 0x13123fec51905b2 0xc7c36745e78bce 0x1e361d9878c8fff) (w 0x1492400c18103b9 0x15340e8880389de 0x1fec024870c8a9b 0x1c2c0248014900b))) (q (q (w 0x20141f386eb0ce6 0xfa41f6871e900f 0x2dc403c80707db 0x4dc096812b015a) (w 0x1c34029869c9013 0x1b4c1f386d09017 0x1c2c029869a901b 0x1a72407c80b07ce)) (q (w 0x52408c69b07ce 0x14a2409c0ff0202 0x152c25048158bc6 0x206640a8546902f) (w 0x142c11884f10a61 0x15e62e885789037 0x207e1c5881d8a0e 0x141a2bbc5e30aed)))) (q (q (q (w 0x198c00a48218fde 0x16dc2f448238d66 0x744292c4c50a4a 0x9a405a80e2904b) (w 0x149e2798526904f 0x902414c1e50585 0xe94363482b8302 0x176a416c6b90d6e)) (q (w 0x13c4285482f8bba 0x20c61dc84ae89e3 0x1ae4369824d0e79 0x14d42eb85109067) (w 0x124096453582a6 0x20de0f28162906b 0x20e63a9868f0d5a 0x1ab241dc05303bd))) (q (q (w 0x58a41cc83903d2 0xb62339c7230ce6 0x1a3c0b1483d8aaa 0x13a428c468f8ea6) (w 0x11c09644e982a6 0x20fe056812a8a33 0x21061f783e70c95 0x209a41bc1e9106d)) (q (w 0x1e3c2c14827826e 0x1fac159484383a2 0x21161af83988fd7 0xd7c423c0490ff1) (w 0x53c12048498d9e 0x211c367484b8296 0xb4416a839c908f 0x213e0298130909b)))))) (q (q (q (q (q (w 0x14aa428c1ed057d 0x214e11982850fe2 0x4aa2a6c54d0565 0x208408c485581fe) (w 0x216617e834290af 0x216e394842f0e49 0x217626584c70e79 0x10760bd84330839)) (q (w 0xb0a296c7770a59 0x53c11c477783de 0xec02a485f8296 0xc22430c343067a) (w 0x85411c486385a2 0x207e40f811e90cb 0x217c0c08865106d 0x217e0c081e2906f))) (q (q (w 0x219614982910c6d 0x131415987830bc1 0xb4416b841e8f07 0x1e1e3c3811e90cf) (w 0x5212ec53504b9 0x5232fc65f0d2e 0x52425c84d1096 0x1922337c6e70cde)) (q (w 0x21a6420871f07d6 0x21ae39a83eb0ca1 0x195c436c3f50ca5 0x21c61fa873690df) (w 0x21ce43783eb0e76 0x1cca046c2170119 0x18ea43ac64f07d6 0x47a33bc67707d6)))) (q (q (q (w 0xe6243bc1d10f7e 0x21e61d9835d86ba 0x8220c4c14b0311 0x7a40f0487b8432) (w 0x3ac316487d82f2 0x162c2f5487f8ca2 0x143408f45eb8a16 0x101420484ac8a1b)) (q (w 0x220e187846c9103 0x1aaa2dac4ef0b69 0x1282442c69b074a 0x178c2d1488788fe) (w 0x222e18083429113 0x128c446c42108d9 0xa740d48286911f 0x16fe2e885be9123))) (q (q (w 0x168e23187ad0b45 0x16ea3d6c4c30569 0x112c23548938bc6 0x225e446849e912b) (w 0x11b244cc44b08d1 0xbfc1a1489b833e 0x170627985c0913b 0x227e16882d30679)) (q (w 0xac2450c04f0029 0xf6c15184bf0a92 0x22242ec42a38986 0x177429545498886) (w 0x1fa42dd48a38b7a 0x80414e8477097e 0x172c25145bb8986 0x22961a987288fd3))))) (q (q (q (q (w 0x229e06280bf0029 0xd0a454c40708bd 0x20bc2e648ab804e 0xac43ec8284915b) (w 0x14b629681d28fb3 0x22be23d83830829 0x143c458c5d509b5 0x1282459c1530002)) (q (w 0x13c40248b5875e 0x22e623f8658916f 0x8ba45dc5dd0b79 0x74a45ec4771146) (w 0x59420a48bf8352 0x230e22584669183 0x231640482510c09 0x228e23b88a30465))) (q (q (w 0x231e2de85dd0b29 0x89c39e88c51065 0x4662788118918b 0x232636781370c01) (w 0x110a45cc8b90cb5 0x147c15948cb8622 0x147e2618293039e 0x136e26e84db0001)) (q (w 0x165226ec31f0681 0x7b445248cd8fe2 0x23460f6846c919f 0xd0a469c47d0979) (w 0x11fc23c48d58052 0x236640181cc91af 0x128a46dc0ff0ff5 0x1eb246ec2310f26)))) (q (q (q (w 0x13d629484f50a8e 0x6ba294c4dd0ff5 0x177429048df8372 0x1ce229dc53b11c3) (w 0xa4c15948e388ce 0x92c126861291cb 0x23a615482be91cf 0x23ae0ac815b03e2)) (q (w 0xa8a476c1a90d55 0xfa43678627049a 0xfa438c42a388fe 0xfa435a48ef8e76) (w 0xfa438d48f18d72 0xfa439f48f38e7a 0x80414448f58e3a 0x13ce279854291ef))) (q (q (w 0x130c1ed829d097d 0x22d612888b48a87 0xd0247cc08f0261 0x13c09748fb80a6) (w 0x13be277852e91fb 0x20cc12881370c09 0x12f247fc73d044e 0xd3439c49018896)) (q (w 0x1c341f3870a9207 0x241e1a98716920b 0x128a2c3c5870945 0xfac32349098846) (w 0xfc4325490b87d2 0x183a485c90b0e1a 0xfac302490d86a6 0x934320490f8be2))))))) (q (q (q (q (q (q (w 0x1ae41f5863e9223 0x2456100847a9227 0x1b9a48bc9070e19 0x241248cc6ef07d2) (w 0xfac322490587da 0x19de33b80150ff6 0x8ba48dc2f70679 0x8ba40cc2b11032)) (q (w 0x7b432a485790ae 0x1754287491d86a6 0x16f248fc1530ade 0xfac31e48e191c2) (w 0xfac32949218d3a 0x16dc2d449238e6e 0x77a2dbc53f0b53 0x77a492c1bb037e))) (q (q (w 0x13bc2cc4927832a 0x105446688f689df 0x24a610082848b33 0x14ac2d2c5dd0b49) (w 0x1fec1f4866e9257 0xa1c2db8444925b 0x24be13382be8b6f 0xa0a498c3f50891)) (q (w 0x124450493389e6 0x198e359866311e2 0x1c4a450c3530ecd 0x232249ac73507d2) (w 0x23fc126825107d2 0x17542b748c991e6 0xb641ac85550adf 0x16f42cb88ae926f)))) (q (q (q (w 0x148429184eb09da 0x108420744eb83a6 0x15962ea856489db 0x16f616c83150aaa) (w 0x197a457c47f0e39 0x242249cc04f00a6 0x59411849098986 0x24f622684c09277)) (q (w 0x1fe249fc2510dc1 0xe724a0c0c1063e 0x54098835f0676 0x190418f89411026) (w 0x1b341f483eb0d9e 0x250640686d30cce 0x1eee4a080290f75 0x19044a1c3cd0261))) (q (q (w 0x1eec367494587e2 0x94014839d128a 0xcfc40689410042 0x4c23ddc0290042) (w 0x1b3c1f88641079e 0x94014839d0f76 0x1b4a3ddc80d0042 0x17442cb494187d2)) (q (w 0x6a41fa877a8b2f 0xbb417e86db0db2 0x212436f8693073a 0x1b34409813100a6) (w 0x1b3c3dd81650cce 0x1dee40680c71282 0x1eee0c481970475 0x1b4a424c2fd0689))))) (q (q (q (q (w 0x1dec4a2c64107d6 0x251e14e86208ef7 0x252601280290739 0x6324a5c37305d5) (w 0xd0419e805305fa 0x1b4c4a483eb0c82 0x25363bd880d0cce 0x25344a0c9410d9d)) (q (w 0x14cc2e0847a929b 0x211a2e0c23307ea 0xd04423c6cf009e 0xfac367864106be) (w 0x20344a686d307d2 0x253e07f8130929b 0x10400a8951914e 0x203433386cd03be))) (q (q (w 0x62c0ca8945129a 0x203433382fd031a 0x1dee4a080290ef6 0x25343bd833b1281) (w 0xe7405f89448ef7 0x543bd880d06be 0x1b34333894d0076 0x254e1a186ce928b)) (q (w 0x544a289511019 0x254a4a8c6cd0cce 0x1dec4a8864107e2 0xfa43ff4945928a) (w 0x7de0af81f68fff 0x1b4a3bdc77b0685 0x25164a689450ffe 0x1dee4a280210ef5)))) (q (q (q (w 0x253440689431291 0x19044a280250042 0x1dee3bd86cf07e2 0x119c235819d087d) (w 0x251617f839c9287 0x1b4c1f581310c81 0x7e4120494d87a2 0x19041af884692a3)) (q (w 0x1b4c1ce895387d6 0x253419b833b101a 0x211c19f49419282 0xfac1af86cf0c82) (w 0x2034369839d07d2 0x87c24948479282 0x16ea4a6c4ab0962 0x8fc37086af08fe))) (q (q (w 0x18840a080e10772 0x1b8c1b982eb07ca 0xe6417b877b07aa 0x254c36d83f50256) (w 0x204c36f86d70262 0x199c1f5864105fe 0x1b3c17e86d90d9a 0x203442386d307d2)) (q (w 0x204c098895307a6 0xfac367864105fe 0x211c40686d307d2 0x1dee33386cd1282) (w 0x229c02487ff0681 0xfa41f586cf0c82 0x1dec33386cd0da6 0x1b641fa86da8ccf)))))) (q (q (q (q (q (w 0x1ffe1a086ce8ef7 0x12ac257819f0879 0x211e0ce84b09027 0x152626185490981) (w 0xcf2333c6671019 0x200c0e7480d85a2 0x25060298344914f 0x9024a9c1970311)) (q (w 0x17d400a47bb8f76 0x86c16145f58bfe 0x22c42aa4955858a 0xac2aac2d90002) (w 0xae06c807b00f2 0x1e60fd81ff1165 0x12b203dc1a90b6d 0x10440ffc2430842))) (q (q (w 0x14ec47b48b18462 0x1ff63fe815291ef 0x14b60b7852d0465 0x255e348824b0bed) (w 0x256638a83e90e6d 0x256e34c83e90d39 0x257626584d90dc5 0xfca4afc30b0609)) (q (w 0x25c08d47eb8fd6 0x81411d496187de 0x13143ca84a092c7 0xfca4b2c47f0f2b) (w 0x208408f47978f2e 0x205c1584821845e 0xccc22f481789a6 0xe541c9837a88bf)))) (q (q (q (w 0x25a6226844292cf 0xb024b5c42f08d9 0x70c22f496d8272 0x118a4b7c46d08ce) (w 0xbaa2f1c5e30b62 0x25c6441846908b6 0xe724b9c0eb0235 0x249c0f1497585fa)) (q (w 0xd0c0108860924f 0xfe01f87b292ef 0x17ae26285eb0239 0x1a724bcc0f90259) (w 0x142c090497b8696 0x157c16c450b8b16 0x17742c283f28abf 0x179426245858bb6))) (q (q (w 0x25fe1ed879692fb 0x13142ed85dd0bc9 0x1a9a2eec4bb0bb7 0x162c2bd45e586a6) (w 0x260627985ec8af7 0x14ca4c1c4c50512 0x8bc2f685338aa6 0x9c1cc4985898a)) (q (w 0x8c19e4987872e 0x9bc25749898682 0x13142f185e09317 0xbfc00f83448bc3) (w 0x9c1a245e3928a 0x261c1838396928b 0xcf44c48308931b 0x263e1cf83f28613))))) (q (q (q (q (w 0x8e411d80250311 0x264e1a9869c9323 0x29408d49958d4e 0x106c0cb84b0932f) (w 0x5f420d4999886e 0x15662ac82d89337 0x106420d80290609 0x267e180841e933b)) (q (w 0x1eae20c87ab083d 0x10f24d0c42f0955 0x2ec1e249a38332 0xb624d2c397073a) (w 0x644216455d8aba 0x17da4d3c40f082a 0xe7c1d783990162 0x103c21084669353))) (q (q (w 0x26064c084c49357 0xa124d6c0a5045d 0xbf41cb49af9302 0x26ce21784669363) (w 0x12ba4dac1650821 0x1a404649b784d6 0x2360a7820880d3 0x6320c3c14b030d)) (q (w 0x1024249418d8296 0xfe60a883f88413 0x6b2182c2d10609 0x5340d741ad829a) (w 0xd8616a8360835f 0x1f4a0c5c14b0315 0xb441834493880a 0x10262048490860f)))) (q (q (q (w 0x6c2103c14f040d 0xb4c19041b1829a 0x10f6202843c8643 0x1172220c4050881) (w 0x101421f445d880e 0x12460a7887a887f 0x237a3e9c0491271 0xb444af487b829a)) (q (w 0x173e26785ce91bf 0xbd2215c3fd0855 0xb2c18b42f58592 0xc561658314862f) (w 0x1232216c3fd0859 0x1004245448d8802 0x5ce0a181728917 0xd6222cc3ff08b1))) (q (q (w 0x50c0bb4359859a 0x5d60a1817482ef 0xfda179c2c905e5 0xfac3eb43f78292) (w 0x203e40788688faf 0x21e2403c80710d1 0x134445a48798162 0x198e3318912916b)) (q (w 0x242a3ccc4cf0f31 0xadc41b48c99192 0x1fae26c87ea856f 0x2272c4e50001) (w 0x137c00044e789ce 0x1386270800089bf 0x54a000c4e30001 0x14440a944e38a1e)))))))) (q (q (q (q (q (q (q (w 0x144628981528a1f 0x54a289c51502a5 0x155c16c41538a2e 0xb662ad82d88a2b) (w 0x131228bc5ed0989 0x174427d44c58bd2 0x13fe2c584fe89f7 0x140227ec55309f9)) (q (w 0x17542c645018aa6 0x155e2ea85608aa7 0x137a27bc5d509ed 0x175c28744df8bae) (w 0x14562eb85148a1f 0x1442270c5c909c1 0x17242ac45118b92 0x62d780008ab3))) (q (q (w 0xb62289c5af0a25 0x16042b942d98b5e 0x13962c084e48ab7 0x14722aec5810ab9) (w 0x1514273451d8a8a 0x52e0a5801489cf 0x520abc1570029 0x53400a415182a2)) (q (w 0x53e0a78014829b 0x520aac1550029 0x18ec00a45458cd2 0x15ce33d80148ac3) (w 0x522c0c6870029 0x186c00a458b8d06 0x16be34580148b1b 0x58a00ac67f0029)))) (q (q (q (w 0x340b14007800e 0x460088162801b 0xfda0b1c66b02c5 0xfe21fbc3fb059e) (w 0x66424943f98806 0x54616b81508927 0x58a2a2c2c70a89 0xfb440741638de2)) (q (w 0x1586322856087db 0x16022b9c6f50ae5 0x1bf42c545818e02 0x1636312858c8b17) (w 0x522d7c7050b5d 0x13343ea40158df2 0x17461f789968b93 0x11b21d1c3a30ab9))) (q (q (w 0x22a40e18159087e 0x17822ebc9430bab 0x1c0a745e18846 0xa4415845e9801a) (w 0x186e21387fc8bdb 0x1896002806f0f75 0x47a31dc7910a8d 0xc641844669812e)) (q (w 0x19ee05288208cd7 0x119c23681c31151 0x25a42d484c48387 0x139a33fc6a50d4e) (w 0x47c341c0a3013e 0xa8615084e88d0f 0xad2345c0970a19 0x142c3de46f18c76))))) (q (q (q (q (w 0xad42a584a28a17 0x15d22a5c4670842 0x1c32f46f589ce 0x1ff2407c00d0022) (w 0x10bc4b74821834a 0x24e622686a6906f 0x8e20f9c1bf03e5 0xa2c161495f832a)) (q (w 0x26e64178594932f 0x1a841398277101d 0x18ee31d82b09377 0x4b24dec8630685) (w 0x840a549bf8fa6 0x1f1e0fc87c69383 0x4ba4e1c03b0cbd 0x3ac08e49c58186))) (q (q (w 0x115422987fc938f 0xb040df81f488a7 0xa2c1604455858a 0x40407f865e9393) (w 0x273623e84ae9397 0x8d41cc49cf8486 0x189603a862493a3 0xe724e9c26912d9)) (q (w 0x158c17a49d585da 0x158e350880e85eb 0xfca215c1930855 0x113425d480f8b12) (w 0xbec218841893af 0x276e21088c293b3 0x11da4eec0bb030d 0xbec20c49df87ee)))) (q (q (q (w 0x278e05d839a93c3 0xc820b9c22b02e5 0x10ac250422b8662 0x14542ce842b893a) (w 0xf824f2c5cb0a2b 0xd621f0c5590afe 0x15fe23b847500ca 0x197a4f3c2a50019)) (q (w 0xbb41cd49e986be 0xcbc193844293d7 0x16162c284be864f 0x11dc2bf80650de9) (w 0xbc24b817108ea 0x197c348840f082a 0xe5c4c380bb05da 0x197434a89a90732))) (q (q (w 0x17dc1d583a5073e 0x11fc4eb4065875e 0x26a603480e68deb 0x275e20f830d0835) (w 0xfca4f6c0a5023d 0x2c432f49ef87b6 0x1c411d40b98172 0x27ce18781c293e3)) (q (w 0x12fa4fac2930f05 0x10c40e1449b8936 0xd5423c49f785c2 0xbaa4fdc1f913f3) (w 0xe6a4fec3e507c6 0x9ac15f49ff818a 0x280e1c783d29403 0x106c20c8029030d)))))) (q (q (q (q (q (w 0x8fc109808c940b 0x30c0c28a078482 0x282e12182b49413 0xbaa506c43905d5) (w 0x11d2507c3b50762 0x10d420c437f86fe 0x278621a89e09423 0x284e20c830b1339)) (q (w 0xef61de83bb05d5 0x285611d82190411 0x17dc348826f095a 0x285e0478097014a) (w 0x25321bbc3771299 0x274250cc2e30872 0x12c420d8a0506b6 0x28644cc894d133a))) (q (q (w 0x27a41cb49d1885e 0x286e047850c93d3 0x28762f385bf08e9 0x82250fc4210825) (w 0x179a510c43d02b6 0x26645024a238b7e 0x289614f82b09333 0x289e1cf87970d39)) (q (w 0x16f2514c2fd0831 0x285c31e40338066 0xcc41e982e71396 0x1a84233896f0386) (w 0x16f61c3838b06aa 0xc2619e830b0611 0x103a50bc3190f51 0x1ea417686a307ea)))) (q (q (q (w 0x11342314a2b867a 0x123c2574a2d8d4e 0x158e0f789bb0ac6 0x1e2e17f878b0735) (w 0x26ee21d842f0311 0x28aa517c31f0679 0xbac21085970632 0xfe44f08a290bce)) (q (w 0x1a6c4d8835b0d4a 0x1a6435486a10d2e 0x10bc51649e192f6 0x9bc4cc4a2d8842) (w 0xe9c2fb8a2d0962 0x1e5c35287910b62 0x1a5c4f083f90d5a 0x24e24f0ca270d3a))) (q (q (w 0x11f417384bb0386 0x1a9435084ab129a 0xbb44f449398d5a 0xfd4515840f063e) (w 0x108449c49e98f16 0x165c35486a513d2 0x1a6c3c885e70bb2 0xdfa516c97b0d32)) (q (w 0x1a4c1598797096e 0x112c175846b0ac6 0x19fc2218a190876 0xbb419e83110632) (w 0x1ab449c8421081e 0x25ec34c86a10d2e 0x1e442ec854707ea 0x16942f385bf0b2e))))) (q (q (q (q (w 0x28b435486a512fa 0x289c34e89e10d46 0x1e2c4e1834286ff 0xe6a2b1c2fd0f52) (w 0x26c417e856300de 0x221644287968ac7 0xebc1cd80b90bed 0xc4ee40b9873e)) (q (w 0xebc05c839b0bee 0x3044ba40b9873e 0xbac32f818706b6 0xc3c18c831f0042) (w 0x1a5c2b187a90686 0x107c0cc82fd0d42 0xfe42b1c2fd1452 0x24e64bd86990d2e))) (q (q (w 0x22124e1c47f097d 0x24e61bf869d1272 0xd5423a849713d1 0x1a643cb839f00ca) (w 0x16fc2cb83f512f6 0x1aa435586a30bce 0x1a7449c86a5110a 0x2b44df406586fe)) (q (w 0x221613582c086ff 0x122e2ae85c50915 0x119a2e2c30d0679 0x10bc3d489398662) (w 0xbac21c81c2937f 0xb8417383be93bb 0x175619885d493c3 0x250a4f4c9390385)))) (q (q (q (w 0xcc22245d58baa 0xfd44be867f0b4a 0x11344bd86950d3e 0x1a62019c6a50d4e) (w 0x4722b1c97b0ac6 0x1a0c286467f81e6 0x19fc1ec83d70abe 0x158c34d85170f6a)) (q (w 0x1a5434f80330d46 0x1941ec83d70cba 0x10bc51440338d3a 0x1a0e21081c28ac7) (w 0xd041768319081e 0xcec1e949438686 0x1112516c39d144f 0x11d423d84b50502))) (q (q (w 0x23c0748a2d06aa 0xfd44a1850d023a 0x165c3da85630d46 0x179c28b85a51176) (w 0xcc35283d512fa 0x1a5c03286ad07f2 0x28c64bd86990d52 0xfd433f83150885)) (q (w 0x20f428a844b0aca 0x1ed424e842108ce 0x179c28b85a50f12 0x1aac23f846112fa) (w 0xf5c34a869f1462 0xfe401986a507b2 0x1a5c34e80650d5a 0x28aa28ac97b0d52))))))) (q (q (q (q (q (q (w 0xd6c1e5894d0842 0x165c286808f0732 0x1aa435286a10bce 0x2e22b2c97b0d32) (w 0xbf4514841f0866 0xfd4511857e8173 0x20f42b780b90d46 0xe7c2b286ab08fe)) (q (w 0x1a5434f869b0a2a 0x25ec34c83d907ae 0x1941fc80330d4a 0x1ab435486970d3a) (w 0x27c07985548067 0x143408e809f8146 0x1a5434f85170f6a 0x1941ec83d70cba))) (q (q (w 0xce01986ad0d3a 0x1f4c05f835f1459 0xa4c10088188173 0x1a4c34889570a2b) (w 0x4d4099808f018e 0x3e405c812d0262 0x1ef42bd85bc8173 0x10641768301085e)) (q (w 0x179434b83f9085e 0xcc31e80b90d36 0x1a641ea83db0c3a 0x1ab403286a912f6) (w 0xcec09843018d3a 0x15961aa808f07a6 0x8141e1840906f5 0x21409580770266)))) (q (q (q (w 0x1f4c0c382eb017a 0x10cc01083cb0632 0x106420f833d0686 0x1a5c1fc80f90d42) (w 0x15941c343c393ee 0x15dc1e182ed0716 0xc04355847f13ca 0x118434a869f0816)) (q (w 0x2e434d80f90bca 0xf6c30e80330c7a 0x1aa44bd869907aa 0x1ab403283d707b2) (w 0x6ac22443018d3a 0xcf427383110787 0x2592204c2ed05e2 0x269c00d819102e6))) (q (q (w 0x102420a840f0716 0x1f4c28e859f00b6 0x165c4a1855f0aba 0x25f42f3857b0b4a) (w 0xc0435183f50f7a 0x1a9432e86950d3e 0x2e434d85e508c2 0xf6c30e80330c7a)) (q (w 0x1aa44bd869907aa 0x1ab403283d707b2 0xdfc09541738d3a 0x5cc1d385f70266) (w 0x1a641ea80b90d36 0x18f407c86a912f6 0x1ab41ed861d0066 0x267a019c69d00ca))))) (q (q (q (q (w 0x1bc4d84065830a 0x25d205cc2fd0736 0x1eaa039c07300d6 0x28420b9c419061e) (w 0x6540c3430185f2 0x102623f881686ff 0x8e22b2c0bd0255 0x13cc143456f83f2)) (q (w 0x16f629982308aef 0x13be11784ef081d 0x1a722f2c42f0831 0xce01986ad0996) (w 0x8222fbc2770961 0x1976256863d86ea 0x7d22c2c3db0b09 0x52a33fc15b02be))) (q (q (w 0x1ad234bc02500de 0xd4c35c46ab8696 0x205e1a986c28f57 0x208a4abc3490d69) (w 0x1eac361497b81ea 0x1f9e1a587e6934f 0xd124f2c25b0d8d 0x10a42294a11879a)) (q (w 0x25ee07b897a9447 0x139a518c04b0681 0x2892519c0f101e6 0xcb422c425384a6) (w 0x840ec837e944b 0x3fc056813086ff 0x249c0c581e2946b 0x78443d81e2924f)))) (q (q (q (w 0x28de0d781dc90f7 0x106a40fc097103d 0x225425d4a3982f6 0xd0a2e6c5cd105e) (w 0x9c41604a3b80a6 0xa941604a3d854a 0x29060cc818a947f 0x73a521c17b03b9)) (q (w 0x7140224a458a4e 0x1812022c10f0222 0x43e12588330772 0x44614281190a81) (w 0x21a208cc16503c5 0x244a0e2c90b0f52 0xd4c3254a4792a2 0x1ac33b4a498caa))) (q (q (w 0xa7403d4a4b87a6 0x103c522859a80f7 0x21cc21081a9149b 0x21ac1e9896f1246) (w 0x242c19e82ed0f52 0x26aa527c87510d2 0x1ec29f844b0f3e 0x26ae49188731122)) (q (w 0x19da528c16503a1 0x32643480c10192 0xe5c50789f30ba9 0xcf4322887510d2) (w 0x178c52549f39216 0x19522f1c90b10d2 0x102c325835313e6 0x27cc18c833c93e7)))))) (q (q (q (q (q (w 0x70402149f39216 0x1442021c46b066a 0x103c2ac807d0322 0x164c2b38107082a) (w 0x177c2ec83150a02 0x16dc26081ab034a 0xc8c021844b0a92 0x19343218639066e)) (q (w 0xa741ed83530caa 0x2302021c4c30c2e 0x244c2ec82410b26 0x283c45c85bb0a86) (w 0x21cc30b83db0086 0x3a403880fb0cae 0x192c322887507a6 0x19dc17689230cb6))) (q (q (w 0x27cc1c9890b05fe 0x1544472404390d2 0x7b420786670b36 0x1954233846b0842) (w 0x154199887306a6 0x10c1b9834105d6 0x192c32288750986 0xbfc17b82ed0cb6)) (q (w 0x10e485886913e6 0x12bc210824309dd 0x16ec23e88b90956 0x185c32b88730402) (w 0x178c48983d513fa 0x10c1cc808f0192 0xbb432d864510ea 0x21a448589f305ee)))) (q (q (q (w 0x1f61bb84aa8087 0x12c32a8a4f1241 0x242c021834106a6 0x10c485803f0c96) (w 0x41e23e89668087 0x150a0e0c03f07a5 0xe644178067020e 0x17544a18a0f0b2a)) (q (w 0xa742a4844d0caa 0xc4432d840b07b6 0xbdc18c82eb0676 0x80423b41078c8a) (w 0x32423e891306ef 0x16541cc837b1176 0x21a42ea8943141e 0xc64175831f0816))) (q (q (w 0x2143ce88751216 0x195c43981070c2e 0xcec17586770792 0xbdc0218319063e) (w 0x21a443a89f305fe 0x248c32586451216 0x253451088128087 0x13be29387cc820f)) (q (w 0x112c22245018b56 0x248419a81a90a02 0x262433b804b006a 0xf2c48d82eb0682) (w 0x19144858875078e 0x21cc1ad835f1246 0x242a021c8690086 0x27640b94501867a))))) (q (q (q (q (w 0xc641fc8a0f05d6 0x194417e864510ea 0x21a41ad890b0086 0xe5c34b839a8a93) (w 0x174c12885bc8ab3 0x23c064849d1226 0x25d432c88b9121e 0xe7c2a48a0f0f1a)) (q (w 0x107c21081650ab2 0x130c32b83f90832 0x194417e864510ea 0xc7c18c88690086) (w 0x10c32881c51216 0x10840b288dc8087 0xfe40e2c419083e 0xec4487873d04a2))) (q (q (w 0xe7c04784c30766 0x26c451780c91226 0x10c1f586ef05fa 0xece485886912ea) (w 0x10641878a1705d5 0xbf44d883b307f2 0x1bbc485886910ea 0x24821d9c04307d6)) (q (w 0x11240b781a103ba 0x172c29988890462 0x6640ce84a30ba6 0x130c210830f087e) (w 0xfac39e839f10d6 0x112c47145498086 0x16a42e584431212 0x8ba2dbc52f102a)))) (q (q (q (w 0x15242db85bd8402 0xecc435873b10e6 0xc44047839f1246 0x244c507873d04a2) (w 0x243c1ce8a2f0192 0x242c28083190f1a 0x1bbc43a8869072e 0x11aa280c04307d6)) (q (w 0x175c39c454983ce 0x283c39e847f0f32 0x1bbc43a8399073e 0xb9c39d82f705da) (w 0x14041d9886b10e6 0xfac39f88691216 0x94445e45b78086 0x1e7c27645d588fe))) (q (q (w 0x8bc23e852f0956 0x231c23b44ab917a 0x12bc210847d081e 0x1cf425582430962) (w 0x32448982010baa 0x1cfc2db808f0726 0xbb433b8879121e 0x242c434850105fe)) (q (w 0x21cc02183eb0e76 0x18aa255c3b310d6 0xf8c25f84ed853a 0x130c0e085b787aa) (w 0x242c255831f0e7e 0x1654417804307d6 0xbb44398421081e 0x27341d9886b0a02))))))))) (q (q (q (q (q (q (q (q (w 0x175643483b10962 0x3ac1e983e30c55 0x12dc14345d781d2 0x16942cd84f3088a) (w 0x28c449045e38b2a 0x108420785e30352 0x178e485831f10d6 0xc7c1d8807d0381)) (q (w 0x12ac43a88691216 0x87406d808880fb 0x16dc1e9837b01fa 0x178c2078595105e) (w 0x175c03e8421094e 0x248c17684c30baa 0x2c1d9886b10e6 0x1404255831f0e7e))) (q (q (w 0xe6402183eb1216 0x247a03ec8690762 0x15fc0d281fd084e 0x224c1438285081e) (w 0x176414e84f30b26 0xf8c2db862b0bbe 0x19d439888410986 0x11fc1b1804307d6)) (q (w 0x175c03e873d0382 0x21cc255831f0e7e 0xbb41d9886b1246 0xfac39d890b0a02) (w 0x9ac39e407d8086 0x172c3d689090da6 0x10542cd85930aa2 0x90411d81650486)))) (q (q (q (w 0x24f2044c04307d6 0xf4c29c83d50bb2 0x130c0fc8071050a 0xee43bf840e81b7) (w 0x25429f86050f3e 0x244c1008111050a 0x12c33b80db0112 0x1cec17f82ed0682)) (q (w 0xecc43588731246 0x1cfc14e8399073e 0xbdc03e82eb0632 0x1bbc43a88690a02) (w 0x22602183eb1216 0xf4c07e80fb0ced 0xbac18c82ff13fa 0x21a428082f700fa))) (q (q (w 0x10c1f586ef10ea 0x26e425e40db9216 0x1cf43bf847f081e 0x24840448393020e) (w 0x130c39c844d00f6 0x21cc491873b05da 0xa7407583b310d6 0x1f439f80db0c56)) (q (w 0x21a4485850105ee 0x1ee02183eb10ea 0x32448982010221 0x1cf2044c043011e) (w 0x16fc1dc847708fe 0xa1404a853d0c0a 0xfac43482010222 0x1c41e940c98086))))) (q (q (q (q (w 0x10840b2896f0482 0x10fa083c40f082a 0x5e40ec846d0952 0xa140fc82410476) (w 0x244c083859b09e6 0x19dc04483990192 0xd044d589210096 0x18ac075829d00f6)) (q (w 0xc6439f887301b6 0xbdc39d807d05d6 0x21d428082ed05fe 0xfac377890b10d2) (w 0x1ee1d9886b0086 0xe3c48583cb0679 0x291a03ec86900f6 0x74c3db847b02ca))) (q (q (w 0x16ac2d385270b7e 0x21cc22581a9088a 0xd449083351246 0x19dc1ca886b0096) (w 0x1e2c19e87a90682 0x1bbc485887505d6 0x1cec1ad835f06aa 0x10c1f5886900f6)) (q (w 0x21a4485891b00fa 0x2264b4873e8087 0x10c18f878b0ced 0x1ec1af890b00fa) (w 0x149c0e9404390d2 0x3260d4851e80fb 0x10e03d83c70085 0x1ee0e5834d1015)))) (q (q (q (w 0x8fc41940db8086 0xf1433380e10a96 0x20dc20b81ed11e6 0x36c39c846708d6) (w 0xf4c1b982eb0666 0x3fc095839f0986 0xc2c18387330dde 0xd7c05f839d0732)) (q (w 0xfb40298047125a 0x36e021804d0396 0x22a2083c4c30fa9 0x11ac0ee82e7037a) (w 0x1b4c40481ed078a 0x128c2e98551020e 0x105c21788f3118a 0xc1c1cf84c30842))) (q (q (w 0xe641ce830b11ea 0x24b41af80ff017e 0x72c1f6804d008e 0x8fa083c04300a6) (w 0x41c1e288f101c2 0x4ac49c89b3082e 0xc8419882e7060e 0x2fc1cc839d0616)) (q (w 0x134496835f01fe 0x11c02981cb07da 0x202c48180db0086 0x253a06dc0430396) (w 0xf344a44107817e 0x24b4062813110f6 0x10c4828107063a 0x24b44a4887a8223)))))) (q (q (q (q (q (w 0x10c48281070202 0x23d20e0c3cf01b6 0x1ccc4fe862b053a 0x4d4369421d8dde) (w 0x23d414e82930c56 0x206219ac043063b 0x240a1b1c4c30496 0x6840ef837b83da)) (q (w 0x36c29587f10506 0x5941bd81e08763 0x1c3406d83b10466 0x10c06388f1011e) (w 0x23c1b186d3120a 0x23bc10080b70c0a 0x241402180c711e2 0x92c27a822e86f7))) (q (q (w 0x4c418e837a8763 0x36c02181c1025a 0xc7618f88fa8383 0x1b40a7437b8ff6) (w 0x7041bd80428767 0xc012887a86f7 0x62c0ac81ae878f 0x7021e6c87b124e)) (q (w 0x8921f1c0db0686 0x18ac008829d11a6 0x4d415d82bd03ca 0x6840ef88e50da6) (w 0x70c39c844d088e 0x20542d4882f0a8e 0x804119852f0a56 0xf8c20b873f0e76)))) (q (q (q (w 0x21ec0b283cd02f6 0x130c18883190e6e 0x1b4005808f0e66 0x4b405e86b900ce) (w 0x7041e3837b00d6 0x10c47d80db0086 0xf444a040678382 0x1fec0bdc87b0052)) (q (w 0x19c098810101fe 0x19e0e080db0086 0x36e0f1803d10f5 0x24b20e0c4510979) (w 0x4bc09680c50202 0x8964828043020e 0x24b41bdc0bf10a9 0x10c1128047009a))) (q (q (w 0xd3438643c7920a 0x6d445943cd8e72 0x21ec1e7894887c7 0x1c2c06281310006) (w 0xfa4021804d07ce 0x7b448343ed80ce 0x18041d88667084f 0xf4098808f016e)) (q (w 0x41c0f081e30cde 0xf9c1f4870b0086 0x109a1d8c3ed00ce 0x23ca213c06707d2) (w 0x1c2c0a082a30772 0x241a151c3e707d2 0xcc420488f31366 0x18041e9824b0642))))) (q (q (q (q (w 0xa4c151813313fa 0xe7c47780430d9e 0xfa4388891911ea 0x102621788d08547) (w 0xd4c23f871711e6 0xa0c29c85d90a86 0xa7421381dd0342 0x23d415181350c4e)) (q (w 0xe741cc830b060e 0x494093892d06be 0x10c10083b1008e 0x19c1f383e90e16) (w 0xa8e47783ed078e 0x10c08080ff1259 0xd4c23687168763 0x7641858307082e))) (q (q (w 0xd7c083839d0732 0x1c2c021814b017e 0x246403383e707d2 0x221a213c3ed0546) (w 0x129e26188f31192 0xccc41b8a4108cd 0x129c507811107a6 0x80411988150b96)) (q (w 0xf1c48c871111de 0x23c1518165044e 0xfa43858391073e 0x11c098806707ce) (w 0xfb41d88043084e 0x23cc1d784a68223 0xe5c20b898c894f 0x2464175835b0386)))) (q (q (q (w 0x25342178a408957 0x129c50c84ab05ce 0x80411988150b96 0xf1c388811111de) (w 0x23c1518165044e 0x11c09880b70c02 0x1c2c1f683b1084e 0x19c1f4804307ce)) (q (w 0x1c7403383e9120e 0xf4a088c06707d2 0xb9c1b982a38642 0x8fc20d84a9078a) (w 0xe6418583070302 0x134425835f073a 0x23c40638131008e 0xfa438580430222))) (q (q (w 0x24641fc806707ce 0xec40bf887a8643 0xf1c0218101024a 0x8fa1f6c11111e2) (w 0x38418384278302 0xd7c1ce83990616 0xc84023804d1096 0x23c406383ed0262)) (q (w 0x10c38583c70222 0x44603383e907ce 0x2f4061831d0fc9 0x4c403383e7018e) (w 0xc1e021811100a6 0xc76021831d0221 0x1cbc149820106c5 0xc1c35b808f0cce))))))) (q (q (q (q (q (q (w 0xc743f280ad0c06 0x10c08880530262 0xc8603383e70e56 0x68439481ed03bd) (w 0x1fc44178283127a 0xa740b282330a56 0xf6c43d87270402 0xc8409a86290e5e)) (q (w 0x23c09684c30e56 0x4c418e83070d6e 0xf9c021811100a6 0x52c0f1406780ce) (w 0xb4c4a04307829a 0x41c183432185a2 0xc84029831d00ce 0x4c445580430222))) (q (q (w 0x19e088804300a6 0xc8407f817b060d 0x44402980670202 0x14c44e40678086) (w 0x5ee0f681408223 0x106420f8199030d 0xf1e0d48736863b 0x236a087c10f0d71)) (q (w 0x22dc09643ed8202 0x12ae02183370aca 0xfb427ac04f1389 0x73a255c0430956) (w 0x13c4454501878e 0x15fe0d488d88a97 0x7e4100824111e1 0x14ee29d82828b27)))) (q (q (q (w 0x8741e9459b839e 0x1fc41ca82fb0506 0x73c39a8521063a 0x23c033869d0a5a) (w 0x10c06388f1018a 0x8041e383f9120a 0x23c4496803b11de 0x4ac06380c5017e)) (q (w 0x2414033869d0dde 0x73a10ec043044a 0xf3c1ce45a791ee 0x16de1d881290046) (w 0x10c4828225043a 0xfb4013833f043b 0xf44021812f025a 0x13aa19fc043025a))) (q (q (w 0x166a275c16f07ea 0x27f431585d5853a 0xc7419d82f907a6 0xfe410084eb0e6a) (w 0x1ccc39f83c70e76 0x1ae4033869d0dde 0x1c7c03787370956 0x1fec1f6812b017e)) (q (w 0x87419f804f0092 0x1594403421d8086 0x4a60218129018e 0x1fda19fc2fd083d) (w 0x80442983ed853a 0x4b44bc80e90b1a 0xf444a287e48957 0x4b4097810101fe))))) (q (q (q (q (w 0x27f42ea862889d7 0xc7419d82f907a6 0x1bc100852d0e4a 0x159409586b7011e) (w 0x13ac027880701fe 0x1cac39783f90352 0x1c8c375869b0e4e 0xf9c0338043120a)) (q (w 0xbf418e44eb843a 0x80429685730baf 0x19c04781290cc6 0x540d4858102a2) (w 0xdec02780490fa6 0x198a2f1c04309d6 0x4ac42580e90b4e 0x542c081a90bc6))) (q (q (w 0xdec3e98049009e 0x10a2d3c04309d6 0x16de2d384eb0b6e 0xf4c4fe85d50c4d) (w 0x24d418e839505f6 0x198c01d82010a5a 0x23c00f81290cde 0xfe40d485b70256)) (q (w 0x1a644ac88ef11ea 0x19c2d387111232 0x13ac1bd821d07d2 0x5bc2b941298086) (w 0x208c2c082fd0956 0x31c062865f068a 0x4bc08083d1011e 0xdec0948225025a)))) (q (q (q (w 0x4a6033804309d6 0x1e7c20a83f50029 0x8761f682850a7e 0x1662112c8cd0829) (w 0x8721a2c1a907ea 0xe7210ec16f0402 0x8742b9437b9422 0x16041bd82ed05fa)) (q (w 0x272c2c6884b1046 0x3a407c810101fe 0xd160b78344843b 0x56c0cb808d0475) (w 0x4221bdca070312 0x426142854109fe 0x10c09180670439 0x1d3a10ec89d0252))) (q (q (w 0x22ec23c43d19102 0x12ae100822c87db 0x100c2028a290e81 0xc7418f815089d7) (w 0xd0a27fc2fd1092 0xfec459452d871e 0x8941414599859e 0x23b414e83f50402)) (q (w 0x8963b887630eda 0x804224892b0465 0x16040d4816f07ea 0x197c41180150ae6) (w 0x13fc1a08311063e 0x1f3c04780bf018a 0x4c40218067043a 0x1cca10ec043043a)))))) (q (q (q (q (q (w 0xe6a27fc71107d2 0x281a2d3c30f061a 0x4c41d883cf1292 0x24d22dbc043043a) (w 0xe741768303068a 0x256c1e7895911de 0x23c41d880e900ce 0x87402181310b6e)) (q (w 0x18121a2c043020e 0x17021d8c60107d2 0xa4c1b143cf82de 0xa741f4862686c7) (w 0xc7449a4335866a 0x256c1aa8395079e 0x2564062808f00ce 0x23bc100891907f2))) (q (q (w 0x10c1a280c711e2 0xcd409443cf843a 0x8bc4e784be866b 0x14f429c87ef0bb2) (w 0xf4c1ea83350506 0xd8c33381350986 0x1c5a19ac0430252 0x111a2dbc73907d2)) (q (w 0xc442db844d0b46 0x27444cc8421066a 0x6a427f89190986 0x80447a806712b6) (w 0x13b219ac8f111de 0x1fc42e58283094e 0x2324117852b102a 0x8041b18667026a)))) (q (q (q (w 0xcd21b1c0430252 0x48c062831d0726 0xf3c48c83f90252 0x256c4ac81a906c6) (w 0xec447788f500ce 0x10c06388f1016e 0x2de10e8345011e 0x1114091c4b70505)) (q (w 0x14bc29585a90fe2 0x5bc1fa82331146 0x8040d480b7126a 0x23c44ac88ef11ea) (w 0x256c1a2808f018e 0x2de0338043043a 0x4d431383e90c55 0x10c149829d0cce))) (q (q (w 0x6a42cd421d8252 0x874033895b066b 0x164c01087ba868b 0x49c033834503f2) (w 0xd160218129016e 0x23c43db82010a75 0x256c0d4821d068a 0x23d4477893500ce)) (q (w 0x84503434592b2 0x14ec0e9436386f6 0x6c601c81b08763 0xf3e0108023083d) (w 0x23cc3c4847f093d 0x108421788c90a7a 0x164c20d88f10506 0x4a409384c3140e))))) (q (q (q (q (w 0xfa610e88ef0086 0x3423f89010391 0xaf413082b911e6 0x23c40be823b04d6) (w 0x20bc14181f90402 0x5940e985210fe2 0x164005803507d2 0x8740d481b1079e)) (q (w 0x23d44ac88ef07f2 0x2dc093884d0986 0x19c4ad81290086 0x1f2a0d8c34509fe) (w 0x256a0e4c5470f1e 0x6c433380670192 0xf3a0d8c95911ea 0x87602c884d07f2))) (q (q (w 0x2c1a9834d1009 0x16dc05b80430006 0x49c10e41b18362 0x19c0948043016e) (w 0xa0a0d8c1b1068a 0x4d43f8858d053a 0x147c3db86670a42 0x16043fb82010352)) (q (w 0x1f4c4118573002a 0x12409481271096 0x10c05b81b1009e 0x1cec4b788a0843b) (w 0x104c1fa84210e96 0x1edc2918597082a 0x8921a2c16f0352 0x8b4209847d03fe)))) (q (q (q (w 0x1fbc2cb85431386 0x130c2908523105e 0x18bc0e8829d0402 0x1d8439b876513fa) (w 0x213403383450e8a 0x10c05b8129024e 0x11ea0ffc16f07aa 0x28ac2ca88bb126e)) (q (w 0xd4c353896f0842 0xc8c30e85bb090a 0xbac4fe83f50402 0x1a8435286a90d5a) (w 0x7fc34f86950d3a 0x49c426837d00ce 0x10c05b81b10252 0x18b20ffc3c907aa))) (q (q (w 0x27f40d482010baa 0x1a8c3aa875d0eb2 0x213403381ff09d6 0x494516837300b6) (w 0x6c41ce82f705da 0x49c10e835f0732 0x7fe0948043016e 0x1b0c4b784211499)) (q (w 0x1ae40d483f506a6 0x1a4435f86c10d8a 0x49451680670d7a 0xd7c0d8839d05da) (w 0x10c05b8127043a 0x1d4a0ffc1ff0252 0x27f435087450192 0xf1413586670282)))))))) (q (q (q (q (q (q (q (w 0xbdc0ff823f01c2 0x28b41ce839906e6 0x2134092806706be 0x2dc0d88129024e) (w 0x11ea070c21d0086 0xfe420f41419176 0x49c42680e105fa 0x10c05b81b10252)) (q (w 0x1d7c064876a81c3 0x219415940c98d4e 0x199c261878f0a8e 0xbdc4fe82a9057e) (w 0x6343dd820502b2 0xe740ca8a2d032e 0xd7c4ba818902ba 0x13c02480e10296))) (q (q (w 0x6c40938125109a 0x19c09480b70086 0x7fc0e8899283ff 0xaa415f86670192) (w 0x6640ca846d13fa 0x8140ac815d032e 0x6340c482f70f76 0xd7c4ba8a2d073a)) (q (w 0x13c07081650296 0x49c42681b10092 0x19c02180b7024a 0x19c408404f8252) (w 0x2f43f240b7809e 0x2c06840c98186 0xa4c39f40d18006 0xa7439f40e186a6)))) (q (q (q (w 0x38433381350c56 0x3861a981290086 0x49605b81a90b36 0x1cdc09282010e75) (w 0x4961a986b906a6 0x151c3c781cf016d 0x57626180e10566 0x73414181650add)) (q (w 0xeca0d8c52709e6 0x7fe11f82390186 0x11fc25088ad0979 0x90c135873d0752) (w 0x1814027871f0986 0x8760948043026e 0x11f423f84ad0e79 0x177c23184bd0842))) (q (q (w 0x199c10e81b10b72 0x1cec39f815d089a 0x38409283c70e6e 0x3861a980b70986) (w 0x13c39483e70e71 0xc341a1412581c2 0x4d4315415d8386 0x10c149829d0cce)) (q (w 0x106a112c73f0252 0x23fc39a8345885e 0x8cc117816502de 0x49409480430136) (w 0x1fbc37783f90e3e 0xf1c11282830a7a 0xf021e4c04f016e 0xc0425684b106ea))))) (q (q (q (q (w 0x4940278905085e 0x106c0b281cc8603 0xea41f4c49d0842 0x1e2429f880308fe) (w 0x9ac18044a78a7a 0x130c253873d09db 0xfe439f873b0e3e 0xf1c11282830dde)) (q (w 0xf2435c804f016e 0x4a402181370c0a 0x108413584ac89ff 0x11f423f840f0e7a) (w 0xfd423d84770706 0xf2435c84ff0e6a 0x14fc29e879f0b7e 0x2dc1e3871f0506))) (q (q (w 0x13c39f873b0e6e 0x10c09b8605044a 0x65447443838252 0x30c0c4815b02b2) (w 0x8721e4c23b0472 0x19c1e482bd112a 0x4d4112873f024a 0x1ae40fc80430252)) (q (w 0x13fe39d83830402 0x26423a802d0b31 0x13f4449802b070a 0x113c22885d30b96) (w 0x1bb4121821d0942 0x80c39b86750e62 0xe0c10086b903fa 0xa1c07783a908fe)))) (q (q (q (w 0x4dc30284ff094e 0x1cec39f86ef07f2 0x2dc1e384c30e3e 0x4d4315804f044a) (w 0x14a2015c0430252 0x8ec09380c3017a 0x10c482873d0056 0x80435c81f90252)) (q (w 0x13b4027873b0706 0xe0c10086b909fe 0x1cec0948043026e 0x2852015c6ef07f2) (w 0x12b425880b50776 0x494021842f0602 0x2dc1e3851e805b 0xae01586670e7e))) (q (q (w 0x1c9c0d4851f0e5d 0x13c05b802b07ce 0xebc2e684a08133 0xaf4135872d08fe) (w 0xc24257421d8486 0x112423b831108fa 0x14fc29e85a90b7e 0xf241fa81f90506)) (q (w 0xfe4033802d0e4a 0x2dc39381a90dd6 0x18a41ed821d053a 0x10c09b8603026a) (w 0x1cac39780990cce 0x494482802b07ce 0xb62618129009e 0x1cb44e181b10bbd)))))) (q (q (q (q (q (w 0x494261821d005a 0x2dc39381a90e56 0xf6c14e81370c06 0x26433381350c52) (w 0xf9c39780430252 0x216a016c04f0056 0x1cb422584670f6e 0x200c2ec89c30982)) (q (w 0x804141853f0a72 0xa741ed802d0d6e 0x26433381350c52 0x1c9c395872f0352) (w 0x384092802b07ce 0x10c094804f016e 0xa5c141402b8986 0x5944a8402d83f6))) (q (q (w 0x13e18688628087 0x218a033c44d0979 0xfd423b40998616 0x1b4c1a486ce816f) (w 0x1c5c1a5873881c3 0x4a61a486dc824b 0x7ee32a80eb0c61 0x195432383490c95)) (q (w 0x89607086dc843b 0xc0636e83530da5 0x145a1c1c79b0e69 0xeee14983859266) (w 0x1d2c00680070b01 0x7a40f2800687cf 0x129e0dd81ae88eb 0x34003814d03b9)))) (q (q (q (w 0x34003814b02c6 0x13409744c382c6 0x3fc41f44ed8166 0x77401b89c089fb) (w 0x4426144ff83be 0x1c00685608987 0x147e32780110c9e 0x1c00680110ff1)) (q (w 0x6f423545298dae 0x14e61a586ce8a5f 0x14c0c4453b8da6 0x275c182453d8042) (w 0x90403885648a87 0x66c0cb81dc8adf 0x164e1a987488b1b 0x1c622cac34b0e39))) (q (q (w 0x13409845998696 0x168e1a589068b37 0x17ba2dbc3530c61 0x10fa2dcc635075e) (w 0x65c0c545a78b4e 0x16ee0ef81dd009a 0x1cea2cdc0c50b35 0x31c42545c18b32)) (q (w 0x245c2d189028b9b 0xebc1a486008ba7 0x177e1a5871a8bab 0x1c622eac7850baa) (w 0x186c3ae45e3915e 0xff423f84830d1a 0x19161a987688c3b 0x4ba327c3f50d7d))))) (q (q (q (q (w 0xd2c385465f804a 0x199e1a587148cc7 0x78233bc2770589 0x940f046998306) (w 0xc3c4d1469d803e 0x12c234fc4ad095e 0x8241ba82e31346 0x132423146a18d3e)) (q (w 0x78401c81ae8d47 0x66c0cb81590b1a 0x16362118462832f 0x11a22abc55709c5) (w 0xd2c32346a5885e 0x1ab621d846c8d4f 0x1112375c1eb08d9 0x13443b847178352))) (q (q (w 0x1b4a391c85d0e7e 0x8e2392c95d0fea 0x1e84262479984d6 0xa42ac479b87ea) (w 0x1eb60e3846a8f43 0x18123e9c26b0961 0x1cf23eac3a50752 0x1f563ea8613074e)) (q (w 0x1fd638f83af0c05 0x15ba402c3af0be1 0xc4447d456f817a 0x3fc080814a900f) (w 0x1f543fa872c9013 0x204610c82388feb 0x1832409c84b0fc9 0x52a40cc737074e)))) (q (q (q (w 0x71c2614837801a 0xe40ee483f88d6 0x8e4036808c9083 0x2ec3244849847e) (w 0xa9c152851e90a7 0x210642081e090ab 0x216e0f881ef0a3d 0x217613b82730a3d)) (q (w 0x572027c04f0685 0xc34258415d85c2 0x2cc411430d872e 0xb5c1fc40ad815a) (w 0x1a5e16a869687f3 0x32222fc40708bd 0x4e451e40c9818e 0x2b605a80ac90d3))) (q (q (w 0x17a2435c4cd11c9 0x131c4e145e98022 0xb961728a1890e7 0x27b2129c4c704a5) (w 0xaac087487587de 0x1636267858c821f 0xc3243cc4d90561 0x14504430d876a)) (q (w 0x122e200848a910f 0x1e9234fc8810d3d 0x131c4b247a5899e 0x222e0b089709113) (w 0x114a335c2e10cd5 0xff451143ff87fe 0x1616265858488a7 0x207a30dc3fd0c35))))))) (q (q (q (q (q (q (w 0x120430e481f87de 0x18761f786868903 0x33e067800501a5 0x1bd2069c1630bd1) (w 0x13344fa45e9899e 0xeee26683ba8d0f 0x104237ac4a908d1 0x105c520489587ea)) (q (w 0x203a456c0291147 0xd2c313480f87b6 0x22ce0de81ae915f 0x23ec0ef88b78082) (w 0xd541e948bd80a6 0x77442088b29183 0x231613082be9167 0x258a463c2e11151))) (q (q (w 0x140c448c9817a 0x234642488cd811a 0x234e202840708d1 0x8fa46cc8b308d5) (w 0x231c21f48db803e 0x3d607a8564887f 0x8fc463c1810d3d 0x238e01e84fe91bb)) (q (w 0x110620d89d70881 0x23963ae84230ee1 0x159605e89f10ac9 0x2122474c3f90831) (w 0x4d451f48ef832a 0x23ce21784ac91e3 0x23d60ff817f0295 0x23de05e80c3060d)))) (q (q (q (w 0x158247dc2230959 0x8ea480c0510096 0x1db2482c4ad0432 0x15ca483c7590846) (w 0x79423a800d0022 0x442d7447583d2 0x15ce3a78007001a 0x27c22a1c543083d)) (q (w 0x23d447b884f017a 0x1cba47ac32100a6 0x1112484c72b08fe 0x1ac06548c39186) (w 0x243e14588509217 0x124e0f084930685 0x8ea489c1f1125d 0x214c2f849198176))) (q (q (w 0x247e0cc884890a7 0x1d3c3a5847f0ea5 0x1fdc23f83e68e9f 0x1c00680110b5e) (w 0x440a8474f8e9e 0x1d4e2018007001a 0x52a490c1810881 0x58c00689238022)) (q (w 0x1dac23f87669257 0x24be23f86c6925b 0x24ce13b81e9057d 0xc222e2c5c50879) (w 0x24c2734309901a 0x24d6013823e901b 0x252a49bc3930199 0xe641ce884d0616))))) (q (q (q (q (w 0x236e01088da9273 0x11b2351c44d0d45 0x10fc23641d583aa 0x2506060823a887f) (w 0x21ca4a2c1810471 0x10424a5c4c70bb6 0x11b2437c86f0846 0x19743e9494d83e2)) (q (w 0x12b431e84b08cbb 0x10de13b84370c7b 0x17d2249c0530925 0x1c304800d0022) (w 0x1c00a494f8c12 0x1d163a28011001a 0x254600880070299 0x4400680070cdd))) (q (q (w 0x149c3e5466f8e22 0x256640187ca8e23 0x81411c453f8a7e 0x25762178a0492b7) (w 0x238623b88e10399 0x119a1d8c1a90761 0x130a202c405080e 0x6840ee446791a6)) (q (w 0x254301496582ca 0x6a43604967814a 0x4400387fa92df 0x243d047fb801a) (w 0x25c35b40098006 0x1fea3d0c9670bf2 0x441f347fb8e66 0x259e1c98a1287cf)))) (q (q (q (w 0x145a388c7110a2d 0x25c60b7807d80fa 0x54a4bcc4c90989 0x264e200818f0422) (w 0x12aa284c8a70a11 0x172c299849f081a 0x1d52206c7910a2e 0x7443e586c102de)) (q (w 0x1bc612686f0914f 0x1f424ccc3530e3d 0x1e8c24f47d18a66 0x268e1eb855c8f47) (w 0xa8243cc25b10f1 0xf5c2af429f853e 0xf644d142a187b2 0x267e0c1899e9347))) (q (q (w 0x1ca20bac01b02e9 0x91c27449ab9332 0x268c25d4247849e 0x118c24c84bc8977) (w 0x1cac48483768933 0x26ce08e864886ef 0x1a5a4dcc5a90889 0x3cc26d49c1863e)) (q (w 0x271607586289387 0x272e22689b912f1 0x18ea2bbc5770a2d 0x186c20843eb87d6) (w 0x273601586868c77 0x1e424e7c1650465 0x27b62a389d18056 0xa4c26682b18562)))))) (q (q (q (w 0x27ce4e686d093e3 0x19ca4fac2a70ce5 0xb0c16282a704ea 0x180a502c13910d2) (w 0x19dc4fa46038fae 0x1c7a504c2c312aa 0x79433948cf919e 0x2816502886903d2)) (q (w 0x3ac3da86290c06 0x1c7c26589af0a2e 0x1adc39582010056 0x1c7c26589848c07) (w 0x27d2508c2430056 0x284415f49f5854a 0x18a450287a1119e 0x804301828b053a))) (q (q (w 0x19244f986b70e56 0xa1c3f981208c07 0x1fce46789f28243 0x11aa2dac5b512f1) (w 0xd2c394870b117a 0x1fcc301871f1332 0x3ac1ed81088c07 0x84c4284109853a)) (w 0x2904236470b842a 0x86c11080e28fe7 0x8860108a4081c7 0x246c3670919)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(4,118761685573767),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948714),(21,95),(22,1414199006162493482),(25,11677712430),(31,13892804747),(33,100615380688935),(34,66498447071048940483936394),(39,8597218683924583137414),(50,1040455772629557383),(51,114852675792886373922201660),(52,116560246309013),(57,1040449725315375251),(60,2028404385074964498368057458114566),(61,788217355561738336),(62,576512432504389670),(68,13355951674954057777226),(70,12081062034),(76,1035947225669755014),(79,2028456387322249112825243281612823),(86,716156463526002742),(91,13651113095330943262770),(92,1040450275608486035),(100,824246153117778006),(103,963870386419859607),(104,963870386017198219),(105,1026919683100868776),(109,96218408771726),(112,113262583488576),(113,851279846114009238),(122,824246703410618515),(131,118208171499662),(132,563003283090956317),(135,8006855301971831169081),(136,968387731083485319),(140,96218677100583),(144,3468258124926862704662),(145,11585118292571765227562),(146,16107815024),(148,1080969470195392576),(160,1878064273109434418),(165,873790146729820294),(166,873792345753075846),(167,873796743799586950),(168,124804368777350),(169,14905419600110310195234),(170,873793445264703622),(171,873797843311214726),(174,132505044328590),(177,107214464712872),(185,74962256293719262833090758),(186,10847144907794660253719),(187,10847144912192706764806),(189,8892127876880121692312),(195,819750800968704134),(196,1035923583082487942),(197,1035927981128999046),(198,1035927981531652230),(203,12416573609),(214,11678351531),(215,11544125578),(216,15975709130773248729130),(224,114852675792886373519163437),(225,16175136972),(226,4685796227187843842207020426387478),(228,21542821935),(234,1085495065290563751),(249,864795044183654568),(251,1080969475833340072),(253,1080950782457413659),(255,7158165463547197513866),(259,12215287987),(260,16443408564),(270,131955221053470),(272,1049465169229701263),(274,131955221332032),(277,130305953980554),(291,123617129618052973334986786),(297,1441220608355999797),(302,2434136757675242939008448914014232),(335,123617277192009961460531234),(336,15053106169082507141186),(337,8117513261617339646090),(344,70373106745400),(347,69823878667341090608521391),(364,1805998431794724930),(370,136905372664009),(377,1468229558850871302),(378,1765467134794194950),(384,16107700288),(386,963883583378350214),(387,7158124910807975280774),(388,1035947225669820618),(390,1121514518809747640),(394,1486230763086635018),(395,1486246156249423882),(397,68916594069877852527411339),(398,8523413684433464967302),(400,113812541137055),(403,1630361895557636173),(410,58827899027503),(415,1040455773166624934),(418,1121528813870399654),(428,1522263958689046546),(430,972895731307430035),(432,117661972979858),(433,8486326528305781686415),(443,13651554451392356335671),(445,8486326528305781686406),(447,100067437764751),(449,16108011622),(450,576512433376870442),(465,122408203798455938494070850),(472,481918148833304614),(473,873796744135131270),(477,563001634830303274),(478,9187505488733100589209),(481,1630361895557480459),(483,6442836011),(484,569510755531297408036413628572),(486,16107815008),(487,127008760782983),(488,15369437304),(495,30226687684108831536201756),(496,37480390175749196260851740),(497,16616688737389691836617105506075492358),(499,1026919682631073906),(500,62479841661587956012512359656968282154),(501,4722803367771655045151),(502,1878064824006098994),(507,194620672491619),(508,227),(511,309519165997517728723721584674),(514,1974501),(516,1121528813870129327),(518,2596448045820012860178166769451063),(526,1085494517078286505),(531,1040432681274695830),(533,931039717589282765553613455448),(534,1621361844068098088),(539,1121523313761747113),(542,1080992019110232232),(543,74962293214230104172232872),(544,9150666051479267508390),(553,2535600816102142132265419658395682),(554,8855306451275415355552),(556,13429788193594314162220),(558,16108069036),(559,15906611372),(563,8892141388229699272872),(570,69521647212432485109850214),(576,569488992394374353920775962668),(580,1711436585998581813),(581,36272091640008665385680948),(582,13724936103172250427444),(584,16443138194),(585,9150634513084380995743),(588,7708226811946787259666526789664825),(589,940873120095347681622732800057),(595,12684976266),(597,1396179110161997862),(605,8215316762599021846871058198306882),(609,8412526042313250930856),(610,28455207006),(621,14351864145614343323654),(622,13892698251),(623,14499438098204019736582),(624,14647012050793696149510),(625,14315123789751604543522),(626,14942159955973048975366),(627,15089733908562725388294),(628,15089887040847405711394),(629,125908511481958),(630,788217906391621767),(631,1950154306767118366),(632,3514655),(633,3547451),(634,932345738918355079),(635,3186967),(637,3449113),(638,87971601784979),(639,7158129430352400441490),(640,20267663407),(641,3383583),(644,19260629034),(645,576512431430516758),(646,70375052664854),(647,14499591230488700059682),(648,14647165183078376472610),(649,14794739135668052885538),(650,38690238431636256012558358),(651,28992077918),(652,788217906391629963),(654,3350823),(655,810742502202261534),(658,20335034462),(659,3547439),(660,864790096045736000),(662,977399330801049742),(663,132502963724459),(665,3547447),(666,11548112178695171801122),(668,113262583357504),(669,13825998912),(670,8486434611399444652175),(671,21140168751),(673,8523413693231168536710),(674,80273610948675),(676,132506990272685),(677,127007485845639),(678,576496490458243110),(680,3547457),(681,3187043),(682,247613398103490317664657686534),(683,12064621012759039246370),(684,7969961822627082592394),(685,3318099),(686,1824012830304206914),(687,1837523629186318402),(688,711649014735487006),(689,9187564043226314367183),(690,828762947488833683),(693,3514703),(695,824250002012627091),(697,1116991675178483832),(699,576512433376804890),(700,3449175),(701,3514711),(703,233653401935910),(704,80273610948722),(706,37783211944483109133058077),(707,13023977843318680387640),(708,3514721),(709,1080944184179867760),(710,1657391190910009447),(713,16108003425),(714,13825441889),(715,3449191),(716,13825359969),(717,968370137823658119),(721,16107815009),(722,3416427),(723,9150634525731381903510),(724,3481963),(727,1116972981198831736),(729,3088753),(730,202868284858462),(731,131951865110556),(732,9150287705671201398812),(733,69520060742900351029821599),(734,1396179110161997846),(735,3449203),(736,1687666),(738,8855486620551492485288),(740,175930249584696),(742,7932924197847889428614),(743,13872496542763753201752),(744,1288077325875011610),(745,1966286),(746,9150666037730405523545),(747,69823804979453883109982342),(749,25569525854),(750,4722929496601989464156),(751,136353267253345),(752,4722911480554212614238),(753,113257818792014),(754,1121528813870399686),(755,28186771550),(756,114852565094406983399596124),(757,70375052664858),(758,1441222253865271325),(762,684627416971264024),(763,1121523865061171369),(769,963870387560489046),(781,2454431560583041301546289728946210),(782,123623216985055448724135946),(786,1035943925054292115),(797,487304456093550977346198510397108112375842),(798,136904768422068),(802,136355548954721),(807,8486321992267675230262),(814,9187523489936128270516),(815,752189109372567687),(817,117661569392726),(819,13825294433),(820,1288081176313192473),(821,1035945575932600514),(823,927840490828922958),(825,963869287847886934),(827,1121502421899878560),(829,3468379729814993911839),(831,131953543487662),(833,16174907497),(835,8389378113),(837,576512435188654105),(839,98967590600828),(843,116009685147786),(844,1040428282691043463),(846,96768768532615),(847,9187577558973266985127),(848,75264487744119317680521383),(849,1657393389933256808),(850,1121528814205984944),(851,113260301656094),(853,113261912268854),(854,136905372336297),(885,132506721837225),(888,576527279065669687),(890,9187564045974489211056),(901,1085473625216540847),(904,70375925596207),(907,1630362445917470767),(913,2031745),(914,1572993),(930,98967590600810),(935,1116991675178483829),(937,124806650757288),(953,136355549659256),(954,2629919),(955,1085473625686253728),(956,2941231),(957,1035933475129811008),(958,113813010866315),(959,1117019159009239136),(960,1117019161626460249),(961,70375052943420),(962,1117024659184681049),(963,4722789856972504293398),(964,3449209),(965,118761685901447),(966,8412692696941886718105),(967,3383599),(968,27717009502),(969,3088695),(970,4722911482202540408888),(971,576514084926357592),(972,1121502422369714342),(973,38689869460746878073749542),(974,131951999328286),(975,3481959),(976,963870386016215063),(977,4722911482203211546680),(978,4464634545523806421080),(979,968389932254576791),(980,127008023109834),(981,12214738998),(982,132503836164269),(983,113813078196363),(984,16106995809),(985,113813010735243),(986,3547423),(987,1360143716006092842),(988,16644964472),(989,8486326530506415587462),(990,28723642462),(991,2482463),(992,1080949679992610877),(993,13892698183),(994,166033168457775),(995,101167351095319),(996,108205613165563492789141574),(997,20267753519),(998,1360182755581583390),(999,968374535870169230),(1000,15975425339125202829350),(1001,1121523865061171383),(1002,136349643120727),(1003,1288082823433150489),(1004,4722659249834531635226),(1005,725165861937872960),(1006,1044962122311065775),(1007,559606930624056423382736355374),(1008,1121523864993988761),(1009,932341340871843994),(1010,963850593868234838),(1011,6715330993792620085294),(1012,15200693644016407478328),(1013,3579091739248066830396),(1014,1085473625417785504),(1015,3449143),(1016,3416379),(1017,8892366571509669748870),(1018,136353804386393),(1019,80273610948732),(1020,864771402066083904),(1021,98967590600800),(1022,247613398103490327562007412770),(1023,909832687375204416),(1024,1040432131049119914),(1025,3481903),(1026,5829855740962542395422),(1027,113811198828619),(1028,873790147602374790),(1029,716150962276384814),(1030,1012654900665982928595003260938),(1031,129662017083155134676664349),(1032,1103483076057931942),(1033,6752183951195412414550),(1034,3383607),(1035,131953609941046),(1036,83569997979735),(1037,1292563883072208918),(1038,2810143),(1039,396364600662286361),(1040,2170465440988832225689917827907618),(1041,819735405792378934),(1042,70375052795942),(1043,869295344068010132),(1044,869298093920985248),(1045,1040432131183337622),(1046,1117010367546597430),(1047,3416445),(1048,1121530462063755417),(1049,1116998272918749241),(1050,932333094467485835),(1051,564559297457987292910505312390),(1052,869293696008290350),(1053,932341891634380959),(1054,1747451636638908482),(1055,72846193198358316763701416),(1056,96768768655499),(1057,23689814054),(1058,118761685434515),(1059,1121515066820534441),(1060,101167352152230),(1061,7932924192900087103622),(1062,14430003350),(1063,932341340804694166),(1064,1085473625686343855),(1065,6752219982737719935000),(1066,7121294485151041167390),(1067,2066283061724846440470),(1068,127008023109774),(1069,8892199937224012447774),(1070,9187347845151808798750),(1071,1040432130981970062),(1072,932353986195079302),(1073,1035945575462789254),(1074,10469515325),(1075,15503745190),(1076,106115020071065),(1077,21475860545),(1078,711631969956159518),(1079,108204690571634287585837086),(1080,63228831621216),(1081,14020088512500852293692),(1082,157236001693727),(1083,423364206046470166),(1084,11806461196059701379097),(1085,96218408665226),(1086,869295345141883022),(1087,1035914786183626779),(1088,16711983288),(1089,132505715417264),(1090,1121502422705299616),(1091,127005875232903),(1092,4612231017210527285304),(1093,72846340898429289400500397),(1094,16174678121),(1095,113647919167122581708537912),(1096,11585118287070046167066),(1097,3383667),(1098,13208386729564038815782),(1099,113647919167122581708767288),(1100,132506721845357),(1101,132503567728809),(1102,118211392684167),(1103,1695939),(1104,16107061345),(1105,1049448126799470726),(1106,131955757424726),(1107,166041692323887),(1108,15906472108),(1109,113809588076679),(1110,128106460790951),(1111,113260167438364),(1112,7261870236196289693586831184281622),(1113,130303940485286),(1114,13872496542762679066649),(1115,15906463915),(1116,1116979576859156510),(1117,3416435),(1119,166033436827686),(1120,120959836307539),(1121,13356528204426441932842),(1122,869298094457921712),(1123,75264635363083714307678375),(1124,828762948898119827),(1125,1630414672786972770),(1126,8486313020257289437351),(1128,69520023853918002529812648),(1129,16175112368),(1130,113810661818503),(1131,13651153631026661179442),(1132,132502963740838),(1133,101167351849095),(1134,75264635363083714307678358),(1135,977398780709625990),(1136,35063091961341453690814502),(1137,7158129430351393734795),(1138,1117019159747502185),(1139,1116976274834137143),(1140,15571148998),(1141,1085473625417785500),(1142,1116988373153439787),(1143,828762948831158441),(1144,869295895300268189),(1145,1121530463808970936),(1146,7637780809464249835658),(1147,58639654547857848767987850),(1148,87421510336535),(1149,1121523863249158325),(1150,932333094467453063),(1151,9150310227517561577527),(1152,7637740263321761865758),(1153,16106913871),(1154,9187523484988258820246),(1155,1117019159076413545),(1156,117655865303126),(1157,6715326496793754263686),(1158,131951596675096),(1159,1085473625417834557),(1160,7084261359569871495198),(1161,1085473625686335657),(1162,1666395090623021111),(1163,16107814990),(1164,968375087236792473),(1165,118211393175753),(1166,7121240445803802927134),(1167,1049439880529477801),(1168,74962256293718160435437736),(1169,564559297457987292910505246854),(1170,103915594293390),(1171,8486322025257252274310),(1172,1414193508939915290),(1173,8412526040113757872262),(1174,131949516464240),(1175,9150404784419448447030),(1176,13355960682153647882282),(1177,1121502422705234089),(1178,896317493198766215),(1179,65591568229887283272237190),(1180,8412710711340798935190),(1181,1396207697464320022),(1182,114852675792884724251983932),(1183,9150449786876590481433),(1184,968375087236792467),(1185,13208954238095219023970),(1186,1040432681274720431),(1187,864776898751234109),(1188,118211594215559),(1189,4612231017210527318076),(1190,132506721984681),(1191,810742502202212376),(1192,68915929865476964667949194),(1193,1035929630799093894),(1194,106115020226720),(1195,927841586380546102),(1196,28522143791),(1197,828762948898177171),(1198,75264524642109965081100456),(1199,828762948696940713),(1200,1288077324264357913),(1201,828762948898046099),(1202,96768767647783),(1203,574474002033404908086943563927),(1204,13356005721448725102666),(1205,136905372786864),(1206,869298094524833945),(1207,100059182391339),(1208,4722830405312002252842),(1209,1288081172555079702),(1210,1040449725517127830),(1211,932353986195153054),(1212,233104854622302),(1213,6715331001493094449206),(1214,27918336094),(1215,4722929486155689426973),(1216,21140340830),(1217,576512432705716250),(1218,4722789852024635015190),(1219,118761685926023),(1220,13893189767),(1221,1121530462130856089),(1222,69521204589670402503540930),(1223,12987485179385918242908),(1224,8486331036855090659496),(1225,14905496164052754554914),(1226,16107552814),(1227,106114684551229),(1229,1044962122311065769),(1230,70126220951341723301773506),(1231,1040455772629491847),(1232,1121530463808970968),(1233,14942425704640249831490),(1234,74961333870937287085834423),(1235,16107618358),(1236,65289816507437976481112214),(1237,16107880534),(1238,11437373169657520209951),(1239,576512433376870426),(1240,1040450275608510671),(1241,10552501467349848342554),(1242,1612380482799722594),(1243,1121530462130938039),(1244,1914089222441812010),(1245,9187564044322335940742),(1246,8486466158039527440518),(1247,9187564043225576104141),(1248,950373334453117079),(1249,117570471080879848473903110),(1250,963856087935868955),(1251,157236471259165),(1252,106115221422141),(1253,4612194984015730294826),(1254,1024065),(1255,1396207697397170198),(1256,3383424),(1257,869298094457725081),(1258,118211594076231),(1259,127008761258150),(1260,1085494518957662409),(1261,16174129257),(1262,9187564041576107311298),(1263,111838699131638170830815282),(1264,136354006221005),(1265,972895730301067417),(1266,9150404751430072582169),(1267,68915893012521213693763723),(1268,16175136971),(1269,118761685434439),(1270,2629760),(1271,106390195055573523063570461),(1272,8389140536),(1274,7896075762190894997590),(1275,16175128777),(1276,1666447868389384242),(1277,1666447872617250931),(1278,1026942224498704541),(1279,972895730300870791),(1280,1121502422705299632),(1281,8117544791762399715482),(1282,7896075754493575372886),(1283,100616455241874),(1284,75263528346765709658005590),(1285,175934276632641),(1286,75264524651118265860980930),(1287,9187505488733838868674),(1289,70126220951343373106135234),(1291,127008023109837),(1293,83021718601759),(1294,4722888963654916227154),(1295,1612416766616059942),(1298,1639378441600868396),(1299,8117513262166759915663),(1300,1044962122311327951),(1304,113813010899083),(1305,15089733908563597942790),(1306,87421443268750),(1307,792729753228722314),(1308,1044962122311000233),(1309,113812742463647),(1312,1049465169229701254),(1313,1040428282691272873),(1314,29058523178),(1316,16107421726),(1320,20268245039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2384413,get4 s2384413 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2384413 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145a45ec47d13f1 0x27b415a48cf8056 0xa6614c84e29333 0x24a2301c6030e5d) (w 0x1a1c39749ed8fe2 0x10b6216841093e7 0x27ce368802b13e5 0x11ac441833305d5)) (q (w 0xfdc24384768667 0x139c272859102a6 0x16f40b6816700be 0x8b2441c2010956) (w 0x270a127c24f02ce 0x9fc08e49c381e2 0x28464e184e293f3 0x74c14d816d02ce))) (q (q (w 0x149c4c18283005a 0x277a50ac51709e6 0x28cc27285911326 0x20940b7816d1106) (w 0x13cc299892901e2 0x69c2f385bf0a2e 0x80450a81a90346 0x1c8433886490996)) (q (w 0x13c450a89f90dd2 0x132c39582010f7a 0x1c84374802b0e3e 0x180c34d86b70ce2) (w 0x1e2441c6490e5e 0x68c0d3816d02ce 0x1fd414e858480f3 0xac09a81370c52)))) (q (q (q (w 0x5b405445858e3e 0x90c27b81cd130a 0xa2c14d82c109c6 0x25f43f8802d0506) (w 0x1c9a054c5170a4e 0x1c8403180a90352 0x14cc12781170ce2 0x1c7c265802b0a2e)) (q (w 0x10341fb40a98402 0xb0427182430aa6 0x6a40d1828b052e 0x22d405489831252) (w 0x172c1bb8479049e 0x1e443f888bb0a66 0x8042c2897d0a2e 0x1c84396872b1212))) (q (q (w 0x180c34d86b70ce2 0x132c01589f31106 0xb02054c72f0e3e 0x7bc4fa867304e6) (w 0xe120e6ca0903e2 0x80439383778352 0xac38f84cb0e56 0x4d40e689aa870b)) (q (w 0x2a41c2829d0c52 0x1cbc301869b0d6e 0xa1a054c9f31106 0x1f120e6c1a90a7e) (w 0xac41242878a4a 0x11dc246847a870b 0x154c2e383f7081b 0x11da23cc4e309d2))))) (q (q (q (q (w 0x163c0a983f70906 0x13de0d487b6891b 0xcca29fc7a10c91 0x1394246433386e6) (w 0xfae26c83ea8aa7 0x47c0478a51047d 0xa4c0e482b28b0b 0x116c50641c989b2)) (q (w 0xa0a22dc46b08da 0x1a741d9458f8352 0x60421382391082 0x1a7c10c86a08c07) (w 0x9ec51284448d37 0x1a764208a3684f7 0x266a35bc0af0fc9 0x16b422c4721833e))) (q (q (w 0x25f42d2844888b3 0x86c11c47e587ea 0x5e44244825842a 0x594047823e9107) (w 0x2642484c1d3023e 0x266e135842f03da 0x177a094c1290d9d 0x74a2efc3f3074a)) (q (w 0x1d8a3dfc11f0f7e 0xe323cdc2ef0f36 0x1a624efc2c9059a 0x92415a469980a2) (w 0x71c0df86a493f3 0x282628686408d4b 0x283628387ef139d 0x165242dc85b0f39)))) (q (q (q (w 0x177c457c8af07b6 0x1afc21786c28bbf 0x28860f886ac9433 0x131411f880314a1) (w 0x1ce2512c08f1447 0x27942fc4a2b8992 0x24fc2fd49e591ce 0x26c2f848e791ce)) (q (w 0x254249fc37d0f42 0x21d24a8c163001a 0x1d2c1f3481d903a 0x8ae020822a87cf) (w 0x1d6a516c14b0471 0x1cf23cdc76d0f36 0x28942864a2f8696 0x28de1d0855e944b))) (q (q (w 0x127251ec17d1091 0x11a21fec40107fa 0x90c11f4a3f832a 0x291e0e882b502ca) (w 0x1062525c42f0961 0x28b2526c2d705a2 0x23b43b14a2d829e 0x293e219846c91db)) (q (w 0x1bc2055c4f90155 0x135c3c144d389a6 0x13e6284811c89af 0x1c6a378c201135d) (w 0x162a529c6b5049a 0x295600680070022 0x8c23e6c7cd0ca5 0x1f252bc165011e)))))) (q (q (q (q (q (w 0x14d412f407d8352 0x11a60e384688a6b 0x1c6a0dcc1b912a1 0x5bc44a479b8f36) (w 0x296e0b284aa94b3 0x22424e3c9c70c69 0x1dc431a865901d6 0x297e265859494bb)) (q (w 0x135626a84cb0ed5 0x145a530c1a90ebd 0x2462531c1a90362 0x14124d4c0bb1352) (w 0x1d2452a49ed93da 0x18041d7871a8e93 0x1dc252ac3f30696 0x18d2532c615075e))) (q (q (w 0xf6c318463587b6 0x18d43b84a678ed6 0x17562ea83f28c6b 0xf9a534c2670fd9) (w 0x20944244a6b9112 0x44c1bc808a94db 0xf44069408b821a 0x149c0e587cc821b)) (q (w 0xbe44bb41138a2e 0x86424782390782 0x23cc217865d0fa6 0x129420c437984d6) (w 0x105c2364419872e 0x7bc1e2839b094b 0x1eb45004a6f93b2 0xd4c3c24a7183de)))) (q (q (q (w 0xe6a53ac0d714e7 0xa944624a7782e6 0x57c22a81f50276 0x1f4c16b8a0e83eb) (w 0xb5e2178563137e 0x23163478a6b0ae5 0x1d8a4dfc2a713cd 0x3f41e949e794ba)) (q (w 0x9ac482865c94bb 0x29e61358a2294d7 0x1cb43fa88890e55 0xcfc1514a7b8e5e) (w 0x169c23642a387f2 0xb9c06981ef0546 0xc2c1e2837305d2 0x1c403a839d0732))) (q (q (w 0x1c650382410016 0xa8e2b983af1189 0x29bc1ad84a50739 0xfe406b82a303de) (w 0x35c13080710486 0xe6c1b6888a85d3 0xa8c014894903de 0x213417481890b4e)) (q (w 0x90c1308a7b00e2 0x286c53c81cb144a 0x1d9a151c0d70d16 0x168a174c76b1112) (w 0x13ac53b436d8546 0x102c1b6837385fa 0x29e415188a507f2 0x23321b6c68b1436))))) (q (q (q (q (w 0x7d611d823f03ea 0x1914252c35305d1 0x29e453a81f50486 0x72c15180d71436) (w 0x6a43b241f586da 0x26c44e087a88547 0x102c17e84eb02e6 0x61440941738882)) (q (w 0x102c1b9436d940e 0xd8c46a837a86e7 0x56c51e44eb940e 0x21240cc894c9117) (w 0x7d4466c15b04ce 0xd4c53081d2929b 0x5944a685170a4e 0x7d4133815b1092))) (q (q (w 0xba6174876883eb 0xe6a4a6c2671115 0x1c49149c185fa 0x1fa2003c00d02c6) (w 0xc2c1e241638f22 0x58a185c399073a 0x65415f439d8846 0x15021e2c2391322)) (q (w 0xb5c1bc47e9901e 0x44e0fa811285af 0x7ec318829d0399 0x25b41a9876b0ebe) (w 0x21a41538748839b 0x18c43f4889083eb 0x1dac3af81f503f6 0x21a4153874483f7)))) (q (q (q (w 0x7341a981fa86f3 0x9c1c988de839b 0x1fa64e289b283f7 0xb5c3e9896714d5) (w 0xfa216bc5e5085e 0x1e4428b85cb0a4e 0x6a416b861308fe 0x182430a86110c1a)) (q (w 0xb5e1fc81cb0bfe 0x21243a2816500f9 0x21a44b6807d854e 0xf6c3e5862e87d3) (w 0x17fe28b87970a4e 0x17fc31b80eb0bd5 0x44c16b83e90bd7 0x73448642d79116))) (q (q (w 0x736445811305ae 0x123216bc0af12c5 0x10bc3e9448d83fa 0x13c429389088bff) (w 0x18340d487bd0a2e 0xd6c4d446098226 0x279a31bc0bb0732 0x1fc4448480f9302)) (q (w 0x18a439789c50a0a 0x203c1d287e90e4e 0x222c30483e90c6e 0xfa60e6839f0bfe) (w 0x18de33f82231401 0x212420b89770b45 0x39a407c1cb0c6e 0x1a2448c08d042e))))))) (q (q (q (q (q (q (w 0x24641cc80e506e2 0x203c25740698176 0xfa40e6839f0fa6 0xe6403a889081cb) (w 0xe9445280bb1232 0x3941cf8645121a 0x39608981cd07d2 0x73644086a11091)) (q (w 0x8fc014807506f5 0x2ec48c839b0732 0x1fa41d289c687d3 0x1fa646889908d43) (w 0x25b4145837706f1 0xdde0e5899103f2 0xde60ca8a1b047d 0xdde1bb8139058a))) (q (q (w 0xdda2f0c44d0bc1 0xafa1bbc60901ca 0xafa407c1ef0f5a 0x56c0ac82a906f2) (w 0x1d7c49680b686f3 0x11fc03340b78ece 0x1d5c3ae87590eaa 0xb0406f8a2280cf)) (q (w 0x1fa410c8215136e 0x3940e583791322 0x1a821bcc3770c12 0x13c42f5839f07d2) (w 0x3940e583790f7a 0xb12072c3770c12 0x17c409c886910b6 0x26da1bbc0e50226)))) (q (q (q (w 0x12fc32c847d131e 0x185c1ed829d1296 0x1e442c185d906ee 0x396072865b0cae) (w 0x11fc3c885cb112d 0x90c0f781130c26 0x18441338261129e 0x9ac08982690c2a)) (q (w 0x12341ff437781ca 0x11fc4a584bd1346 0x25f445d87910bb2 0x54c1ff84ba86f3) (w 0x1224226837887d3 0x108c21483e9052e 0xeac2e585d9093e 0xddc30788890f22))) (q (q (w 0x181c121861108fe 0x9ac30985fd0be6 0x99c130894f0366 0x44c07282690c2a) (w 0x44e1a4871481cb 0x1e442c185df0cc5 0x1e5c1a98a668367 0xddc1d289aa86ef)) (q (w 0xfa64218a5486f3 0x4d4478807d0581 0xdd41c983c080fb 0x23cc2f289f714d6) (w 0xffe1fc85ff085e 0xb4e169831f1459 0xcf402482d11459 0x7fa246c2d30682))))) (q (q (q (q (w 0x1234009800b14a2 0x221c28b81b30a4e 0xffc072894d00fa 0x1f40638a2280fb) (w 0x7c43f4407d81ca 0x6ce09a88f1058a 0x7fe27580c30919 0x7fc1ffc8af0f2d)) (q (w 0x86446489b7073e 0x6cc1e488eb0fd2 0x16e2246c0e50396 0x295425dca6507b6) (w 0x177e3c8858307fe 0x1fa4464848d03fe 0x3940e581b311d6 0xe9c394407d80fa))) (q (q (w 0x206439341b38c1e 0x123607b883483ff 0x17ae2f783a70c51 0x1152303c7f506ed) (w 0x4d447882c511de 0x182603e80e50396 0xf2433f8215057d 0x29cc1bb43c9839a)) (q (w 0x12b21e4c3c90c53 0x6ca331c65d0c6e 0x105c1b7841906a6 0x12bc31b88490412) (w 0x72c3318377073e 0xdbe03e860907f2 0xe6c0b282fd07d1 0x1fd41ed80c7047e)))) (q (q (q (w 0xddc1cf8a650b72 0x1f430480e506de 0x72c03e86090792 0x85c413407d81ca) (w 0x2d42b2823b011a 0x39403e8217826e 0x7bc23482c280fb 0x164039884a86df)) (q (w 0x6242b74037806e 0x22243fb4073800a 0x18d21e4c5810b5e 0x1e443cb85cb111e) (w 0x4d415e87f507d3 0x90c134826b01ca 0xec02c441980fa 0xd6c49c897507a6))) (q (q (w 0xd7c41b405985ce 0x4c402c830b14de 0x221c1fc80711012 0x234c20c80c7109a) (w 0x9ac13482610396 0x39403e82bd04ce 0xfe41b985de80b3 0x4d402c8607018e)) (q (w 0x39403e826904d6 0x14f4296800880b3 0x1c42ef89531292 0x31c13382610396) (w 0x39409a80590832 0x18a403e826904d6 0x9ac13480e5026a 0xa9c3bb405980fa)))))) (q (q (q (q (q (w 0x90c3fa888880e3 0xaf6347857307ce 0x31c1b680f70255 0x3d403882bd06fa) (w 0x99c135826904c2 0x23140f783e8857b 0x9ac13382610fea 0xc2e03e824304d2)) (q (w 0x31c0958037025d 0x1f415e830a806f 0x39402c8887006e 0xa9c46242bd8396) (w 0x3dc09680350116 0xddc045c0f50792 0x221c01b87f5057a 0x98412180e50396))) (q (q (w 0x1f4133826b04d2 0xebc3ca403780b2 0x1c44a785730e9e 0x99c13482610486) (w 0xc2c03e826b00b2 0x1cc1b1812e825b 0x23f42d14073818e 0x4b4303808b0186)) (q (w 0x16401b80730fea 0x98412180e50396 0x1f4133826b04d2 0x1660298900806f) (w 0x24fa039c1431325 0x1d0423a407d844e 0x39616e866a8117 0x10da096c2651209)))) (q (q (q (w 0x10ec4cd414382b6 0xb761f7867a857b 0x116a03cc14700f1 0xfc4286414782c2) (w 0xc2e135865c82c3 0xcca1b6c8810d35 0x2dc3ab433391a6 0x6f44a840b78ed2)) (q (w 0x56c133891e8793 0x113439b43ef8b4e 0x127422984bc87e3 0x9543c4882f07ba) (w 0x22242f3897d1296 0x6c212ac47f053a 0x6a444485170486 0x6c601b873f0e6e))) (q (q (w 0x1cec09a862b053a 0x1f5439e80370e7e 0xf7601b871f026e 0x181220cc2690b09) (w 0x10de28b87b50cd2 0x145c40187b50832 0x1c7c3258037098a 0x1cb21eec03707ba)) (q (w 0x106632c86130d16 0x4d4315829d14c5 0x1cdc39f83dd04d6 0x9ac2c24453806e) (w 0x1ef427884c51006 0xdc1ee84530c96 0x85e134821687bb 0x6c2229c88b08a9))))) (q (q (q (q (w 0x22220d8c2c10516 0x85c3fa81b10486 0xdc39e873b0e7e 0xea43ca41b187ba) (w 0x253c3a785730ce6 0x58c44488e4842f 0x90c133821688b7 0x11d61f884bc88d3)) (q (w 0x192a296c2a50ff5 0x6c401b871f086e 0x1ce423f8474886f 0x176401b84758e7e) (w 0x9a4160828b0f22 0xdc39e83dd086e 0x159401b873a8acb 0x15be27889728acb))) (q (q (w 0x38c3de862b011e 0x29a432587fb054a 0x9a416082c5037e 0xf742b28437006e) (w 0x67418541b18362 0x72c22a443782b6 0xf7413582c5086e 0xaf425645658362)) (q (w 0x161613582150446 0x1614185842f0fd1 0x221416284370aca 0xf740e581b104d6) (w 0xc2e226858c8363 0x1d921eec9df0dd1 0x22a423544378f96 0x56c44189948acb)))) (q (q (q (w 0x173a2d1c2670362 0x113423f858d0b66 0x1cec39c87370e6a 0x16be1bc85a78e7e) (w 0x1ca432a868b0c1d 0x169c2d7813506a6 0x16c418545a78fea 0x1cfc39c87370e6a)) (q (w 0x169c4b683790f22 0x90c25245a78f72 0x1cea252c2690fea 0x12942d7c73f1112) (w 0x1ee413487f50486 0x168c1fc89210b4e 0x241a252c1b1132a 0x18aa22dc16308b6))) (q (q (w 0x1cec39c860504aa 0xde437686750e7e 0xddc39e42558fea 0x4dc12ac7f504aa) (w 0x1dfc3514377826a 0xde439f87390e6e 0x253a2d3c7910b62 0x215415282a70d16)) (q (w 0xddc2d3813913ea 0x60453643778f72 0x6c44ca83770b4f 0xdde25282b90b46) (w 0x12960c088670c05 0x168e13488510065 0x1cb21f4c3e90b5d 0x4d429e83e90f36)))))))) (q (q (q (q (q (q (q (w 0x58a1f4c1650fea 0x77c1f48419111a 0x234c26181bd03ba 0x7b4121826108d6) (w 0x1fd4489803310a2 0xfa60d883770b46 0x774469852f0985 0x21440c081ed04c2)) (q (w 0x6c448983e90066 0x10fc23543e986ee 0x10fe23581c70833 0xfa415c88eb0576) (w 0x5e434e452f86ee 0xa94153853d8986 0x169c15d88d30a5e 0xfa415c81b10066))) (q (q (w 0x23ac21f42b986ee 0x90c13082168577 0xb0210bc1e503d2 0x100c3a982b704c2) (w 0xade0f281e91242 0x1ef4325856f0c55 0x23c05a87b906f2 0x9a416082a901c6)) (q (w 0x24f2071c1e504aa 0x1cf43b887630c6a 0x1e4417485d908b6 0x6ec40087f50516) (w 0xb14154824304d2 0x38e07189550586 0x15cc3a787a50115 0x85c16082a50e92)))) (q (q (q (w 0x7940f480e30fea 0xe943d24217856e 0x1fec2b9874f0116 0x274c502886903ea) (w 0x7a40f282b7042e 0x9a423441f581c6 0x255416182c5054e 0x6c44ca80e303ea)) (q (w 0x116c17440e38572 0x7b44aa846683eb 0xb0a10bca690066 0x38c10b81ef0f5a) (w 0x1cba071c1b10572 0x20a20d8c73f074a 0xaec4284217854e 0x66434e425583da))) (q (q (w 0x1cda15bc46d0832 0x1cd439e873f0bc2 0x8e215cc0370e72 0xae401942bb936a) (w 0xba623a873a8573 0x1cfc23f877f0f45 0xdde39d87390e7a 0xb7e16882df1349)) (q (w 0x22c3a2830b0e91 0x21bc328430b83d2 0x79418543798caa 0x72c41c87490b6a) (w 0xfc2185c1e503d2 0x16c41c1858d06a6 0x143432d43838f22 0x2dc04780c70706))))) (q (q (q (q (w 0x22521f4c97d1176 0x1dbc3b2875d11ca 0xfa450381650706 0x38c0fc8205016e) (w 0x165c4be88bb0616 0x14341bc430b8bce 0x8e404780c702ca 0xae418583798476)) (q (w 0xc2e07185e70b2e 0x109428885670629 0x110c1a881a50356 0x272c2d885a908c6) (w 0x25e4226834d0416 0x1d8c2b983f50f22 0x1d343b887690eb6 0x794185876d0d12))) (q (q (w 0x104a0d5c2b903d2 0x59411b807513aa 0x23610a8849011a 0x179c2cb842306f2) (w 0xd940b2863a8417 0x7e40fe8a1d0472 0x12f4227845107ea 0x24b43af80b71296)) (q (w 0x82c3b386810df6 0x176445d859700ce 0xa2c3c8897d0bce 0x165c04682ba80cf) (w 0x1d7447283f50bce 0x2363b7876b0eca 0x59420884250ff9 0x121419381a514da)))) (q (q (q (w 0x12f42608445090e 0xfd42ec879f0b52 0x1d8c3c88979089a 0x1c0c3a687690eb6) (w 0x234033876d0d12 0x6ac07182bf0516 0x18441d7837680cf 0x172c24f81f508fe)) (q (w 0x29941bb408d8f22 0x7d41348423011a 0x1e043c280670486 0x19c134824303ea) (w 0x16e431540678f72 0x6ae0ad8882811b 0x7d615381e5057d 0xcfc1b9819902e5))) (q (q (w 0x176c17441739452 0xdc39f862b053a 0xfe4490420b8066 0x19c4a6820b0573) (w 0xa7407582848417 0xa0421485528577 0x47424f81a70346 0x24c04887cb039e)) (q (w 0x1ed42e588bb0486 0x25f4512850d0a4e 0x68e23f85170f22 0x19d439c86050e76) (w 0x1cfc32587310dda 0x19c20581350272 0xba601980370416 0x3d409580f71025)))))) (q (q (q (q (q (w 0xc2e1be8887018e 0x1d0c3b081a30c19 0xcc388867d0dee 0x68c38887648347) (w 0xfe40b9821d0e72 0x82c18580370816 0x114c134803301c6 0x180a0d1c06705d2)) (q (w 0xae4105c26703d2 0x68c033818110ce 0x149c28040678f72 0x68e01980370a2e) (w 0x22cc11a83ef08d9 0x7b42358255046b 0x95607180670346 0xadc2a4823503e9))) (q (q (w 0x68c071825503da 0xf2423540e380ce 0x219c105860304c2 0x234c071818103ba) (w 0x19e03381a303da 0xb12071c95f1321 0x27ac20741a383d2 0x18344b983f5011e)) (q (w 0xe7c04685f10c22 0x11ec0218414811b 0xe641cd835505da 0xb6c16a82de8087) (w 0x10e1fa80428417 0x1e0a11ac0c11089 0x9563cb82a1053e 0x27ec3dd426784b2)))) (q (q (q (w 0x1b4423f80bb0732 0xe941cf86e30dbe 0x10e05d804284d3 0xa7e1208075140d) (w 0xd4c36e86870ed5 0xc8418342b780ce 0xb6e05d86b68573 0xe7c1d2839913e5)) (q (w 0x3fc064884a85bf 0x1ac16d85f48193 0x23c285885285b7 0xc2e02584dc85d3) (w 0x213a193c0470f9d 0x1043be4351817a 0x1b6c02185fa86e7 0x17ea1bbc6d90dbe))) (q (q (w 0x2222134c3af04d2 0x964251426784ce 0xde6241848109d2 0x1b6436d83f51439) (w 0x1cac133872e8707 0x99e1c483dd0ce2 0x95637f868504a9 0x1dbc3b2804314c9)) (q (w 0x108446140438eba 0x1b6c24e83f50352 0x172c2df85a504d2 0x1e4423f85e712fa) (w 0xcc36c86df0dc6 0x143425c865a84d3 0x1e5c12d88790f2a 0x185212dc7910a8e))))) (q (q (q (q (w 0x23c05d825b0d0e 0xa8c498876484b7 0x96a1eec75d0ede 0xdec0478267018e) (w 0x15ec1e983550c4a 0x1e442e583fd0f7a 0x95212dc79707aa 0x58c24e825908fe)) (q (w 0xc441ee89e90842 0xadc13483fd04b6 0x25f42d287910b96 0x299212ac0670066) (w 0x8d41bd80bb0d0e 0x9541cf83a513e6 0x95615b806704d2 0x96e21089e907a5))) (q (q (w 0xf5450e849d06aa 0x1e443cb83f50b96 0x1b8c23f86d90db6 0xb7c1aa838284cf) (w 0xebc4f985fb0176 0x1b8c23f8267074a 0xadc34380bb8dbe 0xd7c4f9426780ce)) (q (w 0x12c17687f7070e 0x16541aa8341067a 0xf543de857b07a6 0x12741bc845884d3) (w 0x110c2248421036e 0xcac134831113d2 0x1e5c1fa85cb0b4a 0x1dbc3b2879112fa)))) (q (q (q (w 0x1d443ae868d0e0e 0x95405d846104ce 0x10a05dc067056e 0x179c13385970b7e) (w 0x2ec1cf83a513e6 0x125c50e404380ce 0x1844306808d07ea 0x165c3de84f10f02)) (q (w 0x1882046c3af0bce 0xffa05dc6e307b6 0x1fe20dbc0fd007e 0x1e0a12ac7f70d0e) (w 0x3ec3cb80bb10ca 0x1a20dbc1b704aa 0x2341bb813d1416 0x165c2df82df06aa))) (q (q (w 0x1e442f382e90a8e 0x27cc1d7839f01d2 0x40407e8067074a 0xa4c12183ea80d3) (w 0x1fdc3fc8561047a 0x32416d814f0296 0x27cc105823500d2 0x6dc1cf83a5075e)) (q (w 0x21ea021c04300ce 0x107a034c17f00a2 0x14c15c408d87f2 0xb5416883968193) (w 0x4f602484dc81fb 0x2e42ac8151067d 0xaec31340b985fa 0x1c8444541b78c8e))))))) (q (q (q (q (q (q (w 0x23c12185bc8417 0x1f603e853e847b 0x27fa059c0b311f9 0x10bc509425585fe) (w 0x9a620289dc84cf 0x10bc20d81950d59 0x239c35742b992ba 0x8c00f839a8577)) (q (w 0xb6e015850c8047 0x712174c02b0f79 0x7c433b41c584a2 0x19bc1a587fa86ef) (w 0xfac417849a86f3 0xdee015897d0f2e 0x17221c1c02b12e1 0x9bc48c43dd849a))) (q (q (w 0x9dc423867687d3 0xfbe1a4873e87d7 0x1e5a1f8c3f10e71 0x9d40d143fd8056) (w 0xac40d811a8347 0x100e3e086dc87ff 0x1e0a1f9c02b07e5 0xac29244158056)) (q (w 0x1c34265871c8833 0xfc61f8873e8847 0x1b0c214c02b09a5 0xfbe1f7871c887f) (w 0x114e26a8a2b0e7d 0x25422cc02b0f0d 0x119e2f1871a88b7 0x90412181f90fb1)))) (q (q (q (w 0x46a120c181084e 0xac08f411b8056 0xe1e0158386823f 0xe2a08ec02b0239) (w 0xac1c6438b8056 0xe260158388871b 0x21da19cc02b0671 0xac3f544698056)) (q (w 0x1206015888888eb 0x2612241c02b12e5 0xac3ca44978056 0x134e01585e68937) (w 0x131226ac02b12f9 0xac4c144c58056 0x142e015850a8a03 0xeea019c02b0065))) (q (q (w 0xac50e43bb8056 0x144601585dc8a1b 0x26ba28bc02b1295 0xac4bc45258056) (w 0x14fe01589ca8a5f 0x4822a4c02b1429 0xac3f241218056 0xa1e01582868aa7)) (q (w 0x15da2acc02b1411 0xac4ef456f8056 0x15de0158a548ae7 0x135a2c6c02b0ba9) (w 0xac37844d78056 0x13e601584f88b47 0xe7201bc02b006d 0xac3df439d8056))))) (q (q (q (q (w 0x16be01589ee8b4f 0x25fa0b1c02b02c5 0xac03345b38056 0x10e015804280cf) (w 0x1dba015c02b056d 0x10ec2fb42b78996 0x16e62bd838a8b6b 0x1f63d0807d0c7d)) (q (w 0x99e2f282d104cd 0xd0c168c0291269 0xa7431645cf91b6 0x176e010818a8bab) (w 0x169414184b30e2d 0x6a43e585210fe2 0x9cc26144b387ea 0x843f9452184ee))) (q (q (w 0x77a010c1dd03be 0x157a110c1dd0442 0x204425743ad875a 0x1dd408e45dd84ca) (w 0x178610289408bbf 0x1cea1aec0c106b9 0x3ac08e45e386a6 0x179e04884e68bcb)) (q (w 0x23ca284c509023d 0x15522fac2651022 0x15522fbc36500c6 0xf8a02ec36b00ba) (w 0x17c018801b031e 0x47c08e81d1039e 0x17e10787b50a4e 0xaca1b5c35f12e9)))) (q (q (q (w 0x17e2a882b500be 0xf8e2a88527148d 0xf9e13a827107cd 0x13522aac7d300cd) (w 0x2c4714603905e 0x18260d485008c0f 0x53a309c097023d 0x11fc371414f8096)) (q (w 0x189e0c0841e8c4b 0x6ba314c81d0719 0x80416e463b86e6 0x5bc10088e085bb) (w 0x19762178a4c8c8f 0xab215dc9e50575 0x80411942ad8496 0x19a62b583388cc7))) (q (q (w 0x10bc335ca4d1339 0x19c6074811c8cdf 0x21ea339c3110671 0x30c503467b80a6) (w 0x16fc2694685800a 0x294c367468788ee 0x1a6e2bd838c8d17 0x233a350c6030979)) (q (w 0x13c408e405f80be 0x135235bc2e90d47 0x210402b43ed87da 0xad20bcc87d02f2) (w 0x23ea15ac2ab0e4a 0x16a426246f18436 0x113426486a08dff 0x77c2ed81dc8d43)))))) (q (q (q (q (q (w 0x7de0ad81f68bb7 0x16ba114c2290859 0x3ac27c45878b0e 0x16be30184c089f3) (w 0xba2301c0eb0d6d 0xbbe17785b98b72 0x14422d7c2930b5d 0xd3c41e451188fe)) (q (w 0x1c461e7885e869f 0x11221d4c3a9103d 0x266432044498dfe 0x21d432b46ff8e4a) (w 0x2564262471f8d8a 0x1cb621486b88e43 0x13a280c2010a01 0x23d4001803f0f9e))) (q (q (w 0x10f201fc05304ca 0x734256815b061e 0xa3c508811c861f 0x1ed405082450492) (w 0x233c16d8999082a 0xaca21ec2ab0e4a 0x92c22d45df8bbe 0x18a6052862888b7)) (q (w 0x1a1a069c1e701a5 0x21c439a468787ea 0x1d0639282e88e5f 0x218a3a7c11f0c81) (w 0x25c16d47598726 0x26dc06f813a8eb7 0x1db61d887368277 0x1b9a3baca5f006d)))) (q (q (q (w 0x197437e46e7913e 0xe9c04d838a8cbb 0x1f8c035812e8dfb 0x22b4236406b80a6) (w 0x155404c83428eef 0xc029803f0133 0x1df6033826b11ea 0x1e0e06f89370685)) (q (w 0x8fc11d842706d9 0x7321b6c06704d6 0xafc53688c70446 0x1e16033826b094a) (w 0x2623bec0c70ef9 0xb4c2e2404f809e 0x13c4a087830aaa 0x73411188850efa))) (q (q (w 0x8dc0c088c703b2 0x7a4033826b004a 0x9c1b9814c809f 0x53a013c1e30686) (w 0xc3c4338027003e 0x212403685dd0432 0x19c135804f0f32 0x9e1b689170f0a)) (q (w 0x12b4027c4170685 0xf0204cc06704d6 0xdd41a1885905f2 0x13c2aa414d81be) (w 0x221404c814d009f 0x38c0ca892b037e 0x94033826b1102 0x11a4325414f846e))))) (q (q (q (q (w 0xb140a68098837f 0x53c033826b009e 0x26440cc863c809f 0x8dc033826b009e) (w 0x19c31b8098809f 0x94027815b0312 0x26613581cc809f 0x5f422a8127037d)) (q (w 0x5360b2808f04d6 0xf1434f82230131 0xcc01b826b029a 0x13e033804f046e) (w 0x26615185090cb5 0x9ac500867f1091 0x9ac536804f00ce 0xca027c04f00ce))) (q (q (w 0x13c11f8165070a 0xdc386806704d6 0x9e22980270066 0x1a1409387590685) (w 0x192c1e38508809f 0x221402780990996 0x26dc479808f104a 0x1b424884ad0872)) (q (w 0x9c1358799047e 0x264407810c8133 0x9c24a826b0f32 0x98441282c08133) (w 0x26604c8722829b 0x53416281ef0219 0x13c16d864a829b 0x26dc2568439029a)))) (q (q (q (w 0x1b4047849111e6 0x12541358799047e 0x9c04c8067006e 0x86447984ea809f) (w 0x1b61358237040a 0x266066839310c1 0x49c063815d0781 0xd0204cc0df0132)) (q (w 0x2c05e805513d2 0x17fc479848f0132 0x8ec07182bd004a 0x264202ac26b00da) (w 0x280410a822311e6 0x24aa02ac26b00aa 0x8ec4c880250d4a 0x1b43d6810c80db))) (q (q (w 0x9ac44084951402 0x2640f780068133 0xb1204cc26b1102 0x26402a88850b0a) (w 0x1c8c033405584d6 0xcc02780550133 0x13e01388cd004e 0x13c3868423006d)) (q (w 0x2234208404f8066 0x134c1fa81650b2e 0x1c4c500871914da 0x108c033826b094a) (w 0x9c027871503da 0x19e135809880ab 0xa9411d803f0275 0x214438586f10446))))))))) (q (q (q (q (q (q (q (q (w 0x7b403384a5058a 0x2144469883f0132 0x14f201fc1ed00ce 0x234c01f815b02b2) (w 0x9c027805503da 0xfe1aa8386804f 0x1b6c36c86870dbd 0x10ec375404f8e4a)) (q (w 0x19e1d283f280ab 0xb5a0a6c4070791 0x3c303414f84c6 0x10e268804282b7) (w 0x145207ec0fd1319 0x132c2d9417d899a 0x66616685f68313 0xdea0dfc4d10b0d))) (q (q (w 0x1c9415941cd89b2 0x140c2a381d98556 0x12540214205823e 0x8fe267839c8087) (w 0x16ba130c4c70a21 0x7a40bc4263899a 0xb4e488863e82f3 0xb5e2eb83cf10b1)) (q (w 0x9a0e0c29b0381 0xd34013430f8696 0x434003823886db 0x264135849507a2) (w 0xdb41878738821b 0xdb44b5899086db 0x1d921bac09904d6 0x23ac1ba81f90762)))) (q (q (q (w 0x280414581cb026a 0x2641b6826b058a 0xec43e385a686eb 0xdd432d87650546) (w 0x2641358a010516 0x1bc4356806c8547 0xf4411d80251376 0x9ac500836d092a)) (q (w 0x132c01b40258132 0x940fc876c806f 0x264500828b0396 0x960b282a3006e) (w 0xaf42ff81fb11d1 0x9c19b823b01c6 0xde1b6809904d6 0x108439a872f0821))) (q (q (w 0x864096873b11e6 0x148c2cb8037046e 0x5940e5826b03a2 0xdb40f781f1021a) (w 0xcdc3ba8099004a 0x12cc20c4025804e 0x1cec2fa87350f96 0x1e640fc826b1092)) (q (w 0x9404c836d0e7e 0x961878737061e 0x26201bc7ad0219 0x8ea036c36d14e2) (w 0x1c2c071c2230276 0x7b416288510552 0x26413580250066 0x432096c06d06da))))) (q (q (q (q (w 0x236c09682a502f2 0xcc4288027066e 0x264135836d004a 0xa94071402780da) (w 0x77c43e89510e16 0x12541e8806d004e 0xcc0f682c510a2 0x264135836d004a)) (q (w 0xf041738564804f 0x8ec21c89b7018e 0x254438586f10446 0x12541e881df124a) (w 0x4d4475813710a2 0xcc0f682c5004e 0xdb404c826b004a 0x8ec385803680db))) (q (q (w 0x4d4475806d024e 0x7b442882c5004e 0xdb413580250066 0x22bc1fe40258132) (w 0xde0ca8a4e804f 0x61a036c139042d 0x28fc20d4037806e 0x94424d40998866)) (q (w 0x28e40ce8a4281c7 0x140058056821b 0x181404a850a824f 0xf8c467412d8d72) (w 0x5e616986588277 0x1dc20c3c093023d 0xa4c0e641958852 0x34e0f580d2833b)))) (q (q (q (w 0x1fe20e6c0511139 0x21ea0f8c10101fe 0x233a0fdc05311aa 0x1b7c10082330a66) (w 0x7c4427808f0e4a 0xd4433d81650d5e 0x4f40fd81f10ff2 0x213c06f87e283e3)) (q (w 0x27cc01280a883f7 0x9ae1dc8398846f 0x246a151c2a107e5 0xf7a154c2f70f5e) (w 0x273432d42bd865e 0xc3e19182d885a7 0x1ea41a1803b0171 0xcb4221436d8f16))) (q (q (w 0x63c2084325864a 0x71c3fd41938326 0x193c36041c78436 0xcb63e586da8437) (w 0xdd636d87250e41 0x1a4019437b804a 0xdee01287f906f6 0x1ce439b872f0111)) (q (w 0x9439289988113 0xe7600f88aa870b 0x4ee01287250275 0x1cfa034c00300d1) (w 0x270c4b043b1939a 0x173c1218384878b 0xe16001800506f6 0x1d921e3c57b0711)))))) (q (q (q (q (q (w 0x290442043c98996 0x6ec0d7846d0006 0x21440f686ad0bb6 0x106c0cf844087a3) (w 0x1c3a98344833f 0xf7e0298858800f 0xa9e15282a70021 0xf8e0dd86a50441)) (q (w 0x11141dd84710915 0x13cc29785a9005a 0xa4c3508369119e 0x208422682630656) (w 0x15442e482490656 0xa4c3508369119e 0x1c6a203c44d04c6 0x23b40d0883b145e))) (q (q (w 0x10440f686448823 0x104632c88ed0e7a 0x104439284150dc1 0xadc39d441184fe) (w 0x1cec15b8720882f 0xb1220cc6a90ec2 0x21ac3b743e787ce 0x9f411744238a8e)) (q (w 0x233c29980950a16 0x3de07b85188867 0x1b7a0bdc17b03c1 0x7541a242b38566) (w 0x105c3014439885e 0xd0a21dc6570c66 0x7b4234c1e10eee 0x3a41a888a28917)))) (q (q (q (w 0xa42b7858108de 0x7840d08373116e 0xd041a1841703be 0xaca014c41900a6) (w 0x233c2a8802903da 0xa7420b84190ece 0x178c21d876f0c66 0x7b445040298b82)) (q (w 0xace137823a83bf 0x77e20c81df0dbd 0xeb21a8c2131055 0x4e40d144178bce) (w 0xadc4e884228877 0x5fc0c080428847 0x2144152802882ff 0x8840de814d0a42))) (q (q (w 0x11b402a896b08d6 0x10643a583530ece 0x108c36f802503be 0x1563eb86108053) (w 0x8860f088ad0685 0xcf405c83310f19 0x18ca152c8ad1482 0x6f41f381390bca)) (q (w 0x1c043a582a503ba 0x884028804b08d6 0x15420c802508da 0x124c32b871f0e56) (w 0x16641a9876708da 0x77c01286c50052 0xba427884230dbe 0xd3a014c2b70832))))) (q (q (q (q (w 0x146149847507ae 0x129a02aca57025d 0x1bc416041df9082 0xa439d422184e6) (w 0xa9625b84768053 0xfe40c0846b033d 0xade0128693094a 0x1a4c0c082350a85)) (q (w 0x184c3684235804a 0x8d4029833f0c82 0x12a42fd88cf0f6a 0x60439282b704de) (w 0x12941fc83cf0fba 0x6bc0aa80250d26 0x75c01c83cf1166 0x1a4c1fc81810d9a))) (q (q (w 0x1ed43a74155804a 0xd042a188cf0f9e 0xf40208a07011e 0x55443d80030016) (w 0x1a4c1fc81810e4a 0x11c2ac4155804a 0x554047885f0e4a 0x19020ebc0250d26)) (q (w 0x2f436885fb0752 0x75c0ab80c1015e 0x1b8422081e70a52 0x77431382ed0d9a) (w 0xfe4388810d0302 0x436012869302aa 0x9439280bd0ab1 0x12c07040bd811e)))) (q (q (q (w 0x12543ef80bd0ff2 0x1c442058227021a 0x1a4c0aa885f07f2 0x1d6c36840bd804a) (w 0x1b3c029833f0c82 0x67c13785fb069a 0x20ac10980d30dba 0x217c0ee80bd084e)) (q (w 0x1b5c39283f902aa 0x2f601286930302 0x145a069c47f0051 0x11fc35040e1853a) (w 0x132414e8524821b 0x12ac4b2828282ab 0x55e100853309e6 0x15220cfc2010775))) (q (q (w 0x6a427c41d78352 0x8d6019861f0d82 0x6a415bc3c90e6d 0x1fec265868e8663) (w 0x1cd4265875c869b 0x1edc3bc8a58869f 0x1ae426586c88753 0xae21e4c725004a)) (q (w 0x191a1f3c02507f2 0xa41fa84ad08fa 0x72c1f3834f056e 0xf24392872304e6) (w 0xea401444198662 0xd3c20c84210753 0xadc19881cb07ce 0xf9e39283c90e46))))))) (q (q (q (q (q (q (w 0x108421783a9069d 0xf2439182b70662 0xadc44c84448753 0x16ac29387b68833) (w 0xd3c0f783f50832 0xfe451082b9069a 0xadc19881cb004a 0xf9c39287230792)) (q (w 0xade22980290752 0xb2416686290c85 0x9dc139834c8663 0x226c475434f8e4a) (w 0xf260f684528753 0xcc0f680250041 0x1c8c4b58725056e 0x1c9415b803303da))) (q (q (w 0x179407589ec8043 0x86010845287cf 0x12bc2da82230699 0x7b4391834f057e) (w 0x1c9415b803308a6 0x11aa1a6c0210376 0x21444998273029a 0x1c9422981ed069a)) (q (w 0x8439182b70066 0x6f437a8850869b 0xadc01987250376 0x861a680210e46) (w 0xd3c012896b07a1 0x1c9415b80330042 0xcc1e484530e46 0xb6c010c725056e)))) (q (q (q (w 0xb6e0108414856f 0x10520bcc1790dfd 0xd3601086dd0806 0xaba1a7c0210d6d) (w 0x27f452e42af8042 0x287c25843c9863e 0x100e402865887a3 0x12821f9c02107e5)) (q (w 0x8425144158042 0x108e010849c8833 0x1302220c021093d 0x8423144538042) (w 0x11be01084bc88c7 0x116223ac021097d 0x841fe44598042 0x123e010849687fb))) (q (q (w 0x10aa248c02113a1 0x84467442b8042 0x125e01084d28927 0xba224dc02109a9) (w 0x8426242e98042 0x127e010850c893b 0x154a250c0210a91 0x8414344a38042)) (q (w 0x5860108160850f 0x15da252c02113f1 0x842c644a78042 0x12b6010854c8953) (w 0x58a258c0210b45 0x844cc41638042 0xae010802a8967 0xe0a120c0210481))))) (q (q (q (q (w 0x840e243838042 0x12de01085ec838b 0x116a25ec0210a01 0x84177445b8042) (w 0x1126010844885df 0x19a25fc0210c05 0x8428540678042 0x131601085b88983)) (q (w 0xfb2013c021004d 0x842ef43ed8042 0x70601081c0898f 0x1822158c0210561) (w 0x8407144c98042 0xa8e01082a281c7 0x17a096c0210259 0x84203405f8042))) (q (q (w 0x10ce0108432880f 0x75a24cc0210931 0x8439041d78042 0x132e1d886d28043) (w 0x4c0028a0f0171 0x4d407b40b98016 0x133e3f78496899b 0xa410081550e7d)) (q (w 0x166c31580e90e72 0x4bc09a80250d72 0x12f2026c04d018a 0x7b427f80290342) (w 0x9435c86ef009a 0x208a026c59b01d2 0x133c11940c58b9a 0x5562de8028825f)))) (q (q (q (w 0x41c183810111f2 0x1346100848e897b 0x134e24e83f51371 0x940f687f31081) (w 0x11c423744d58006 0x135436c83bb0526 0x16a422283f50eba 0x1174248849d0bb2)) (q (w 0x68422581af035a 0xb9c1b04471837a 0x6f422f88a907a6 0x6bc26cc03d0016) (w 0xa4c23744eb837a 0x1d9426a847f0db6 0x6b40d7844b08ba 0x11c424885d9037a))) (q (q (w 0x18340c3865289f3 0x157c1f4832709ce 0x80410183d70d82 0x1cdc1dd826303f2) (w 0x1d9419184d50db6 0x1bdc3a188a908ba 0xf401781ad0cfa 0xba427881bd035e)) (q (w 0x8ac22581a109d6 0x61e23884f90ec6 0x53423285dd1241 0x82c0f08a070726) (w 0xfe40c087dd0c4e 0x6f40d680390016 0x80e121890e829b 0x14cc27984ab0506)))))) (q (q (q (q (q (w 0x67e0cf86c6864f 0xa4c24885d908dd 0x7560ea841a87d3 0x67e0cf847f07d1) (w 0x1dc410087d10925 0x124a0cfc19f0d92 0x1b243718201064e 0x90c48786e0864f)) (q (w 0x80425588d70506 0x1104101846e87d3 0xfa449786c70d5e 0x13cc3c485bf0bb2) (w 0x124c24b84910a66 0x21040b2819f064e 0x10e40ea842108ca 0x13641e9814d06aa))) (q (q (w 0x684225845f08ba 0xf40c383f90456 0x45201ec1bd035a 0xf40d74087810e) (w 0x18ea01ec029037a 0x1c5a01ec03d037a 0x536328865310da 0xd64507830f0ae1)) (q (w 0x200c24e4187846e 0x6b62bd82e8833f 0x13a0dec2430965 0x13220eac6af0402) (w 0x62436442038402 0x8ae30f86b9073e 0xc3e4b581ed0571 0x11ba070c3db01c1)))) (q (q (q (w 0xaf623f8873057a 0x1b22193c9cd0d91 0x270403e43e993e2 0x90c22c407d811e) (w 0x104620882828873 0x124a22cc0e90961 0x84019445d948a 0xa4614882b088bf)) (q (w 0x170c2d082290819 0x914124851309d2 0x114e22b84528453 0x5d611781750459) (w 0x115e13882750019 0x1152232c1a30a3d 0xefc13c81390286 0x1abc35f87a90782))) (q (q (w 0x25bc22681c909a6 0x1a4417382e10d82 0x8ac35c86c908c2 0x1ea44f041438632) (w 0x3ec41141c98572 0x3941c783c907a6 0xcf44c483f90392 0x1acc17083e50632)) (q (w 0x108a0e4c22b0d7a 0x283c363892f0d06 0x1e241cf86bd0d66 0x25bc251438f892e) (w 0x1afc1c783090622 0x7260e581c90d82 0x1574184c59f0855 0x125c19583d70f12))))) (q (q (q (q (w 0xae4363892f07fa 0xe7c35886bb0816 0x7241fc86c30d72 0x20f20e4c1cb0d86) (w 0x14c178863f078a 0x286410d8943081e 0x1a440e18421085e 0x1ad43d586c30392)) (q (w 0xcac35886610d76 0xba427884970b2e 0xef42fc8a0f0152 0xff41eb86b30d7a) (w 0x1ae41a5839f0d72 0xd5c1b4849e8387 0x70e0e186c885e3 0x108c10681c10c35))) (q (q (w 0xf84497848108ee 0x1aec35f821b05e2 0x8ac08186b10cc2 0x1ae41cf83fd0656) (w 0x20bc24b85bf0f12 0x83636086c70936 0x1aec4d1892f0611 0x1e24178c6c70d62)) (q (w 0x118436483fd092e 0x269c35c840b073e 0xd9424f43098386 0x86c1c783e106d2) (w 0x1aec1a986c30612 0xcac11581030d62 0x40e1cf86b907fa 0x40c05483090419)))) (q (q (q (w 0x50c4ab41038386 0x1aaa0a1c6b90206 0x1a4435c81430392 0x27c08e41438d92) (w 0x1b2417683d70716 0xd2c35a8319067a 0xc8c35886610d76 0x15e41fe81030c7e)) (q (w 0x2a417484f1092e 0x18fa04fc6b9073e 0x70e17484f10ce2 0x1ad418c8a030679) (w 0x27c1f281c30696 0x27e08186b90456 0x27c35c81110d55 0xe4c51d41118286))) (q (q (w 0xd2c3f386b50262 0x25ec0a181cb0d72 0x446115809f0222 0x1f9c056897b0261) (w 0xf0409980f709da 0xb8435c822b0222 0x27c0e5810305ce 0x854103409f8286)) (q (w 0x268410f8006815b 0x3de0f581e71496 0xba2081c24d055d 0x99c17241118d36) (w 0x251c37141318cde 0x10142c9414390ca 0x72612182b08387 0x1cca0f5c0690085)))))))) (q (q (q (q (q (q (q (w 0xec3d341c38386 0x83600f806f0ac2 0x83c0e8816904b9 0x12cc16d81b51006) (w 0x33422e80d7093a 0x89c3288043041a 0xcc00f86390c9a 0x94320806f00b2)) (q (w 0x6d40c78556819b 0x73c0e8801d05e6 0x15e4401820f071a 0x125c24e84b305b6) (w 0x190431c864d06aa 0x23c324840b004a 0xec06687a90066 0x7c02c83370ac2))) (q (q (w 0x1f0c1c6401f80de 0x192c00f84970af2 0x3363248355011e 0x192c1ca801f0685) (w 0xc6c19e401f819a 0xada066c1c30552 0x7e00f8169811e 0x7c037839d01a9)) (q (w 0x74608f8652836b 0x24520d8c1b10ee1 0x125c2df835510da 0x7c31f86510052) (w 0xe541c882d506da 0x8e200fc169036a 0xb541d984b30486 0x7c061869706f6)))) (q (q (q (w 0x7e00f813d00de 0xbb41aa808f0221 0x7e00f83950152 0xcf2061c1a90705) (w 0x229a00fc3cb003e 0xedc1cb41118a4e 0x70c00783c905ee 0xc06a801f0196)) (q (w 0x26fa06ac5d3004a 0x6d64b6813d8386 0x4e4106c2750fd9 0x6d40388456842b) (w 0x32c09c80d5042a 0x32e0e180250006 0x3560e1806d0985 0x110420c847f0361))) (q (q (w 0x6d60e182ea8363 0x4210ac1c30f19 0x70c00640118386 0x87e0e18a0e801b) (w 0xef2115c1c313f9 0x70c26142398386 0x99e0e1895084bb 0x1a0dcc1c30371)) (q (w 0x70c15340078386 0xaa60e183c8854f 0x61a05cc1c30171 0x70c07b41878386) (w 0x55e0ab802881ef 0xcd40e1c2010051 0xabe01286b9053a 0xac639b81ed08bd))))) (q (q (q (q (w 0xcd426d82950531 0x80c10080ef01da 0x1cfa076c16702da 0x3be39b8033055e) (w 0x2554162889b0ff5 0x3bc315813500e2 0xb140cb825c81df 0x4d4038816792aa)) (q (w 0x71e0e3846a852b 0x9435c81570925 0x3bc39f8299853a 0x3bc14a862b0486) (w 0xa2c0ab42af8562 0x11b421785da82af 0x124c0ab88ff0d5a 0xafc16280250d72))) (q (q (w 0x55e15880ef055e 0x94356896b0315 0x1fc40e1828285ab 0xb5447f82310a56) (w 0x210401c88f902ca 0x6840d7800302b6 0xb1401286b902ae 0xabc15f828b01de)) (q (w 0x23fc14c40398562 0x6ec2ed873f0812 0xb1415f803902b2 0x3bc14a862b055e) (w 0xe601286b90562 0x125c3f7805501b5 0x1ce202ac0250d72 0x15601c805500f6)))) (q (q (q (w 0x1f8c03dc0390799 0x13425e405580aa 0x9435c86ef020e 0x201c223404d80a6) (w 0x8c40b281e30342 0x169402680a90136 0xfc424b849b0fde 0x4dc30280250d72)) (q (w 0x122c39b805300aa 0x13603d802500a6 0x8ca02ac0391205 0xa0c47c81a10232) (w 0x12c43f784f301d2 0xa7410084970926 0x18ac39f80250d72 0xa40e5880b026a))) (q (q (w 0xa2c24c405580aa 0x16c42ec82430582 0x1cfc39c83f10922 0xe4026873d00aa) (w 0x1fec21088fa80f7 0xb040f481e508c6 0x12442d8807b058a 0x15401c873907e2)) (q (w 0x14b2026c04d0486 0x85c16282c103d2 0x18ac075812c80ab 0x9e413b87fb042e) (w 0xa203dc02504e6 0x154145862b07ce 0x9435c807b0582 0xada02ac04d0c96)))))) (q (q (q (q (q (w 0x3be302807b812a 0x13432586b904e2 0x265c0864107804a 0x1fec0f2873f0052) (w 0x1cf439b8739020e 0x9d4077410780aa 0x1ae4026864b020e 0x272408640ef804a)) (q (w 0x1cf4077873f0052 0x15639b873900aa 0xb0c1628197038d 0xada02ac05503da) (w 0x179431540ef814a 0xadc04a86050fb6 0x1ae415582e909e2 0x13402a864b004a))) (q (q (w 0xcac02e80d8809b 0x3660ec864080bb 0x4e4036886908c9 0xcc0d48448820f) (w 0x11a2086c2cf0596 0x59a08cc1ed00a6 0x464198412d842e 0x7c4e04157844e)) (q (w 0x71438141599362 0xf4c18c83f9043e 0x7c06f85fd1216 0xbf411382c7011e) (w 0x151206fc159073e 0x37c42c804b06d6 0x1c0c21081be81bf 0x188c352836f0e0e)))) (q (q (q (w 0x2554096824304ba 0x37c02a82c3058a 0xccc1cf82fd083a 0x1ba41ef82c702b2) (w 0x1560f6869902ae 0x1b9406fc66905d1 0xb2c164810d00aa 0xb2c16480de80ab)) (q (w 0x87c0ac40df8dca 0x36c0c1880882af 0xb1c047884f02b7 0x60e06f810d00a6) (w 0x188a0adc2c702b5 0x1c0c099824d096e 0x1b2c0fd80dd1496 0x4343f1884f00aa))) (q (q (w 0x92c49d40dd81be 0x37406885fd10f6 0x1544299815b109e 0x14c0c185730afa) (w 0x43402a86cb044e 0x1c1a068c37d01be 0x15cc2be855110d6 0x1b2c0688643014a)) (q (w 0x285c10a40d180aa 0x56e0ac82c701bb 0x1ba40ad845b0bf9 0x15436580df01a2) (w 0x1541ef864280ab 0x37c08680d10dd2 0x10ec43480d480ab 0xd2c37240d183da))))) (q (q (q (q (w 0x15602a86f681ab 0xf6235803d0bb5 0x16a420789db0885 0xb2424b849d0b2e) (w 0x15437982cf0596 0x25a438340558dee 0xb2c37b849d0b52 0x15602a86fb059e)) (q (w 0xb3416481ad070d 0x14c09d869481bf 0x94365834b0dca 0x1ac406380f90f9e) (w 0x13d42a2413b80aa 0x15435880f5091a 0x15ec1d3838681eb 0x3d409982e90bfa))) (q (q (w 0x4ec37482cd0592 0x50424d40d581aa 0x35606a86ec81eb 0xa416682cf01e9) (w 0xacc099c1f901eb 0xe9c38185fd016a 0x15435880df074a 0x9414886ca816b)) (q (w 0x8ec12180550d62 0x2d437480c70266 0x15435880d50c46 0xadc32140b58dda) (w 0x1f22063c08f016a 0x3d424b81f90b2e 0xb3c16486f3018e 0x1bda063c0550d62)))) (q (q (q (w 0x10e206ac1cb021a 0x4cc4158945011e 0x9436580b50c86 0x35434a80550d62) (w 0x2444064055818e 0x6ec133409180aa 0x31e21486c8816b 0x1da2060c0c106d5)) (q (w 0x1dac36e86c307ba 0x2840b888b081ab 0xce426f82f481bf 0xba415b856b0142) (w 0x256c42440f580aa 0x5641dc8172821b 0x1954074834e8267 0x72446e413b81fe))) (q (q (w 0xe640c380b68283 0xd9c1be874700b6 0x1d5c1fa847708f6 0x22ec0fc875f06d6) (w 0xecc03a81250936 0xa4002800b0026 0x5c4272405b80aa 0x2944d6823300e6)) (q (w 0x8ac513407380aa 0x189c490843510f6 0x4c10587dd0302 0x2da0adc3f90016) (w 0x56c24d88bb0282 0xa4c19a8033069a 0xecc0fc875f0dba 0x1dac002800b0026))))))) (q (q (q (q (q (w 0x50603a813b024a 0x7dc43a8a0d0d39 0x81c0af8655014a 0xcc42781410d86) (w 0x7e436e8293066a 0x1400580130766 0x1ca409d81250ebe 0x2320a0c76b00b6)) (q (w 0x3bc32a408d85da 0x1b0c394813b109e 0x84c15f867f004a 0x50401280ad040e) (w 0x4c1d9812500b6 0x1d7a02dc0050016 0xcec43d40ad8042 0x1da2092c6270302))) (q (q (w 0x25c30782b3125a 0x19541fa849f056e 0xa4415875f0eae 0xd7c394807506aa) (w 0x1d6037813b109e 0x195403a80ef0d85 0x1ca4037813b109e 0x2b4019406f86be)) (q (w 0x1272037c06f00eb 0x59409740ad8afe 0x213c029808f10f6 0x80403a813b0016) (w 0xadc32a412f8052 0x5f20a0c12f011e 0x864103415b812a 0x92c0ad405b80b6)))) (q (q (q (w 0x50403b807f0c1e 0x4bc32a80290dba 0x1bc3b5822700b6 0x134401441418276) (w 0x1dc03f860f012a 0x4ec037822700b6 0x19da0adc12f0caa 0x1d240f489330216)) (q (w 0x90c128876903ea 0x20c03f860f02b6 0x16c037813b00ee 0x16e03a8141044e) (w 0x2e41cb833b124d 0x6bc1e98319043e 0x1da418681f50456 0x1430780cf04a2))) (q (q (w 0x4ec037800b0026 0x1d40a0812f044e 0xa9a002c24300b6 0x1409c896d0346) (w 0x13440a080750486 0x16014805b011e 0x195400284bf0c61 0x273436e4005825e)) (q (w 0x14361876b004a 0x17c01940058ba6 0x214022401380aa 0x16e0588398808b) (w 0x138202fc0550745 0x154000406f80aa 0x1d602a84e48003 0x187203bc05509cd))))) (q (q (q (w 0x1541f0407f80aa 0x21602a82d88107 0x136a05cc0550abd 0x15426f40cf80aa) (w 0x4be02a8a328217 0x268a09dc0550c35 0x154150414180aa 0x57e02a84a082b7)) (q (w 0x1e20bec0551385 0x1541d6407980aa 0x61e02a843c8307 0xa8a0cbc055146d) (w 0x15420341ad80aa 0x14602a8050835f 0x75a0dfc055082d 0x15415e41c380aa))) (q (w 0x3b602a80ec838b 0xca02ac05500b9 0x2c065405d839a 0x71e01282de8197) (w 0x73a01bc0370319 0x4740c6c1d904fe 0x124c27885510a4e 0x1c98e82)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(2,16107331696),(3,9187564043223227007144),(4,118761685573767),(6,98967590600843),(8,98967590600851),(9,783681315106209823),(10,80273610948714),(15,14161666199),(16,876591),(17,118761685377159),(18,1581239),(19,113260167438424),(20,114),(21,136355549470817),(22,1414199006162493482),(25,1425454),(27,1085467577432727686),(28,132504104460384),(30,8892366571509669814440),(31,1540347076943732806),(33,1035928528602734689),(34,544758000112454044295042850954),(38,12953444448),(39,1035933475196633138),(40,14315236406134125035585),(42,381132868187880378040126409080066522824710),(44,932341339932188702),(45,972895731106128019),(46,118211392626734),(47,14942407690241203429452),(50,1040455772629557383),(51,1585333595798208599),(52,113811735830663),(53,932341340871843987),(54,869290946961055897),(55,1787947744971800582),(56,1085473624679514269),(57,421969577030705656456758333513648002187274),(58,1823976541990764550),(59,1841990940500246534),(60,3689596540762116677671),(61,3691241497),(62,69823436008529866393845783),(63,15090724729618878947338),(65,4575242941375634309148),(66,220458792943692),(67,66498779238556251163148428),(68,13356523699727839789130),(69,8486371567602402451558),(70,15503507527),(72,15089589791725851959306),(76,1085497268072366249),(79,119309226369078),(84,14362787926),(85,118477903405421912725274630),(86,7181033510),(89,932333094467477639),(90,103915929821352),(91,13651707639209487368242),(92,224307083640908),(93,864776896872423488),(94,127005874454574),(96,1040449725315604627),(97,58830784749615),(98,7932816104309470052406),(99,100063880618049),(100,7637740263871517638790),(101,869281600038428811),(102,7933054828628852359307),(103,1751918947952836614),(104,1085473624813707417),(105,8389599349),(106,11807033231835982643312),(108,1441257444478517278),(109,96218408771726),(110,8523373161384345354393),(111,7261870236196289693586831184224263),(112,563016481593106461),(113,544999332492271641),(114,126458200187085),(118,284758551490908693119778439197),(119,5838921759),(122,2069018729138242771878410778198026),(123,9187564043225642967215),(126,8486475169637500305608),(129,1441218405574606903),(131,7121231429258632699934),(132,563003283090956317),(133,1769933346462318598),(134,101167352037523),(135,8006855301971831169081),(136,238059703943215),(137,113257281831009),(140,8892262994765956898975),(141,157232243359766),(142,19193389082),(143,19193389078),(144,270239069467000854),(145,11585118292571765227562),(146,69823804943422887134879882),(147,113260302065807),(148,1080977173152276544),(150,869291496851112093),(151,1841990941372801030),(152,9187564043226314358990),(153,8855477611153751400601),(157,299613227610234533879222730786),(158,869298643206905995),(160,1824026575273467997),(161,12886179901),(163,9187564032778806100141),(165,873790146729820294),(166,109416272889029816995930142),(167,100617461899411),(168,124804368777350),(169,14905419600110310195234),(170,170428060852246),(171,9187518998432672481474),(172,127008090284239),(173,1837537374155579485),(174,132505044328590),(175,309515234996202488384910016543),(176,5301854230),(177,66527433523256),(179,869291496851210400),(180,1237023),(185,9150666051479267893455),(186,767611684168065468537604784168),(187,10847144912192706764806),(188,1116998272919257118),(189,72844237739893265418879118),(190,1751918948825391110),(191,824254950284402785),(193,15052993577442018426905),(195,450395700556218399),(196,68725987016733),(197,1035927981128999046),(198,1441317911376814107),(201,1612345298024603689),(202,136347763875895),(203,15052993577442018517068),(204,247616118444883903609112182790),(206,4612231007314788229151),(207,303),(209,869290946692645017),(213,101167352111273),(214,15054128499942016950360),(215,2535598340221989752000130786426914),(216,113648177592672550789120056),(217,8855401009271242760281),(218,116561924391106),(219,94908277609961269970452530),(220,98967926169768),(222,1515585),(223,16617317561419300461217300369379508230),(224,1711436585663029293),(225,309517352276616300267565236255),(226,7707625170971705351060910934294556),(227,7748456752161313529945),(228,105557478727711),(232,157240766840854),(234,8486367065098192576576),(239,851277098341720230),(245,8486434619646318420065),(248,932350687727312960),(249,864795044183654568),(255,117657945587801),(257,517972784711065626),(258,35738154688534),(260,16443408564),(261,127008761110697),(262,1085473624411078809),(266,977399330331181209),(269,1035927977571672118),(270,131955221053470),(271,1121515618656944322),(272,1121523863517569184),(274,131955221332032),(276,276899572657911084732245871725231149004965029429477410),(277,121509458231453),(282,819750800162471967),(283,1753174),(284,1121515617918664857),(286,1396217599444803639),(287,544997684231733304),(288,69822218379288215059660826),(291,123617129618052973334986786),(295,11437526291494759424041),(297,1441220608355999797),(298,972895730904850567),(301,1085488470569468009),(304,563016481593196636),(305,68726725247041),(308,1121528812595151042),(309,1121514518809354390),(317,7383693401798483610300882081964076),(323,6912663599),(335,116010759012502),(338,111830250518345513156714546),(340,7748564866045060554891),(342,1441187618913443865),(346,21475369016),(347,253974),(348,9187564043226314096814),(349,1116998272919207993),(360,109413756493959),(361,10603733022),(363,8523413693780991590574),(365,532540),(366,517961789661962271),(370,136905372664009),(372,428),(375,463919145969901590),(376,511825889608668849076150633836966855770166),(384,16107700288),(386,963883583378350214),(387,7158124910807975280774),(389,13892968587),(391,9187564043226314186934),(394,1486230763086635018),(395,1486246156249423882),(398,8523413684433464967302),(400,113812541137055),(402,199018786078797),(403,12214345782),(406,166039141220399),(410,58827899027503),(412,183623744045126),(415,1040455773166624934),(418,1121528813870399654),(423,253978),(424,8523229028602338467990),(428,1522263958689046546),(430,972895731307700371),(432,117661972979858),(433,8486326528305781686415),(437,1040449725315334291),(439,1085495066498539680),(441,13892935819),(442,12885426223),(443,1121528811319795872),(444,113261778665640),(447,100067437764751),(449,56628540203050),(450,13893034119),(451,1540279456911474758),(452,1540279456911474710),(453,1540279456911376406),(468,1085473624880914588),(472,786497),(477,68723839221802),(481,1630361895557480459),(483,1932092624492707862),(487,127008760782983),(488,108208048306936699987476518),(494,1441220608355999799),(497,616566985941785177053134708909),(500,100059920662582),(501,1121515067424448672),(502,63779392602162),(503,13825441905),(504,16107020384),(505,193520556802136),(507,194620672491619),(508,227),(510,6510313560),(511,2066283055127776673814),(513,9150296712870456139806),(516,1121528813870129327),(518,921139219441970303187357696050),(520,94909826965273894141018139),(522,1693419988130136120),(524,1693419987324829752),(529,1693419988130267224),(531,1040432681274695830),(532,8120705079),(533,113652309244507547402813528),(534,891425031574052344718489354278),(537,274750367286419481),(539,20267892783),(543,1080963974248136769),(544,1693419988130267192),(548,58830449360938),(553,14020088496555383291949),(556,85219869163575),(559,1425515),(563,136353267228750),(567,1711436585663037500),(570,1711436585662906428),(572,4125806661722910743014263376384913609589063714),(576,563016481593032760),(577,157232243384342),(580,1711436585998581813),(583,30790016974870),(584,413),(585,432),(587,420),(589,416),(590,424),(591,63779392733266),(594,175926222970921),(595,12987624833859011223644),(596,106394622792125097779667036),(597,1396179110161997862),(598,35738154819622),(600,63225945579546),(601,532536),(605,9150287705671201431641),(608,2080587798),(610,48384350666774),(611,35738154688538),(613,1572960),(614,869290946021531787),(615,311),(617,517973337956999210),(619,7583834172),(622,13892698251),(625,14315123789751604543522),(628,15089887040847405711394),(631,1950154306767118366),(632,3514655),(633,3547451),(635,1360145918250639407),(637,3449113),(638,87971601784979),(641,3383583),(647,14499591230488700059682),(651,563016481593065532),(652,788217906391629963),(654,3350823),(655,810742502202261534),(659,3547439),(665,3547447),(666,2434136759790973803798492227059736),(668,113262583357504),(669,13825998912),(671,563012083009732650),(677,127007485845639),(680,3547457),(685,3318099),(689,9187564043226314367183),(693,3514703),(700,3449175),(701,3514711),(708,3514721),(709,1080944184179867760),(711,1414189110893363247),(714,13825441889),(715,3449191),(722,3416427),(731,131951865110556),(733,69520060742900351029821599),(734,1396179110161997846),(735,3449203),(740,175930249584696),(744,1288077325875011610),(745,1966286),(746,1035913684591624253),(747,69823804979453883109982342),(749,8486322025807343861928),(752,968375087236817043),(754,19193389085),(756,114852565094406983399596124),(757,7895909108658951888924),(786,864757656761294912),(787,1040455772025577647),(794,1116978477548707933),(814,136904701403248),(815,752189109372567687),(817,1396179110094749718),(819,13825294433),(821,8560329705974331457736),(825,183632065585222),(837,9150512907648506642489),(849,28789956634),(851,113260301656094),(853,113261912268854),(854,136905372336297),(883,1597518),(894,12618009843414642122777),(918,100063679086657),(919,126451555524704),(930,98967590600810),(953,136355549659256),(957,1035933475129811008),(959,1117019159009239136),(960,1117019161626460249),(964,3449209),(967,3383599),(969,3088695),(974,131951999328286),(975,3481959),(984,16106995809),(985,113813010735243),(986,3547423),(993,13892698183),(994,166033168457775),(997,20267753519),(998,166037934030878),(1006,1044962122311065775),(1008,1121523864993988761),(1009,932341340871843994),(1015,3449143),(1016,3416379),(1018,136353804386393),(1019,80273610948732),(1020,864771402066083904),(1023,909832687375204416),(1034,3383607),(1035,131953609941046),(1041,819735405792378934),(1046,1117010367546597430),(1047,3416445),(1048,1121530462063755417),(1049,1116998272918749241),(1062,14430003350),(1063,932341340804694166),(1067,2066283061724846440470),(1068,127008023109774),(1070,9187347845151808798750),(1071,1040432130981970062),(1075,15503745190),(1076,106115020071065),(1077,21475860545),(1078,711631969956159518),(1082,157236001693727),(1085,96218408665226),(1087,1035914786183626779),(1094,16174678121),(1097,3383667),(1098,13208386729564038815782),(1103,1695939),(1107,166041692323887),(1114,13872496542762679066649),(1116,1116979576859156510),(1117,3416435),(1118,1666466566462398514),(1119,166033436827686),(1120,120959836307539),(1125,1630414672786972770),(1131,13651153631026661179442),(1132,132502963740838),(1147,58639654547857848767987850),(1158,131951596675096),(1166,7121240445803802927134),(1168,74962256293718160435437736),(1172,1414193508939915290),(1185,13208954238095219023970),(1194,106115020226720),(1204,13356005721448725102666),(1205,136905372786864),(1210,1040449725517127830),(1219,118761685926023),(1220,13893189767),(1221,1121530462130856089),(1231,1040455772629491847),(1235,16107618358),(1238,11437373169657520209951),(1246,8486466158039527440518),(1254,1024065),(1255,1396207697397170198),(1259,127008761258150),(1260,1085494518957662409),(1265,972895730301067417),(1266,1116992773347090489),(1268,16175136971),(1275,16175128777),(1283,100616455241874),(1291,127008023109837),(1296,136905372475561),(1300,1044962122311327951),(1302,7158165463545855164550),(1304,113813010899083),(1306,87421443268750),(1309,113812742463647),(1316,16107421726),(1317,1121528813870317752),(1325,1396207701423751223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2384413 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x73618f8a3108bd 0x144140838108f5 0xfdc0b2873703a6 0x1fc0be8591140e) (w 0x1d0c33e82370146 0xa4c102808f098e 0x151c449878f0a06 0x14601286db10d6)) (q (w 0xbf44ba835b0199 0x194c102808f00a2 0x1b6c14983410092 0x2c00781cd0eca) (w 0xcc2058025005e 0x14618f80291462 0x1f3408f808f06c5 0xba424984f10a4e))) (q (q (w 0x14400580490096 0x12c4357405189ba 0x3360a182da8147 0x1b0436d83dd0ec5) (w 0xd8415441cd8eca 0x124a005c00b001e 0x73e01981118222 0x4420e9c0510616)) (q (w 0x14400183f90bae 0x8d2088c30b0066 0xba43e684f110ea 0x3409e808683af) (w 0x7cc08a400d83de 0xaa40058371001a 0xd4185800f0456 0x75a005c11109ba)))) (q (q (q (w 0x264235800b033e 0xbe408880a90092 0xc18581d3063a 0x2e26e83f900a2) (w 0x13c45248875134d 0x982006c04905d2 0x1ae4363807f02b6 0x21d433086bb0d92)) (q (w 0x108a007c2e909e2 0x192c45c8659074a 0x112c24885cb001e 0xae420d800b0842) (w 0xfe40e9800d006e 0xc2c01780030052 0x44405484dd0092 0x2e18f87b300a2))) (q (q (w 0xf1a006c08f0409 0x38c24782e908e6 0x8ba007c2510136 0xbe126841508e6) (w 0xf0a01ac0f712d5 0xc414240378626 0x16fc11440318506 0x12cc1fa828f0f3e)) (q (w 0x273416d849d092e 0x1a043a3875f0852 0x33c27140498eae 0x21e32f80c880a3) (w 0x106a04cc9cd0fed 0x133c0b1842114b6 0x109a067c25107f2 0x59411640e386a2))))) (q (q (q (q (w 0x68415f81dd0486 0x150449482890516 0x3de35182010a62 0x2aa088c9cd0e39) (w 0xc0c20f40ab8216 0x9442404115830a 0x61643d8032827b 0x7840f1819b0371)) (q (w 0xd7c07d83d28337 0x50e0a184b0833f 0xca0dcc39f02b1 0x151c0c641d3850e) (w 0x63624985270922 0x2cc27e800b0029 0x2ce09b834b0e2a 0x12bc1f582230e89))) (q (q (w 0x32c31741d78582 0x23c0588483002a 0xfb41aa8399130e 0xa417484f10402) (w 0xee413c883108fa 0x2cc32980250d82 0x2c4065801483b3 0x1d92058c399130e)) (q (w 0x22ec058835511ae 0x9436082010936 0x2cc32985e50c5e 0x7643b184930f6a) (w 0x18bc07580f68163 0x9436081ed01a2 0xc5a065c0b30ca6 0x3d4050806f0ace)))) (q (q (q (w 0xd3c0b080f101e6 0x19f406582d70e2a 0x2cc32980250d82 0x85419183f906fa) (w 0x1be20586f90162 0xfe43af81330225 0x32c0e9406f80de 0x94360806f0eaa)) (q (w 0x212037c0290f62 0x14d429b829b08a6 0x84423a408584be 0x63c1d08085041e) (w 0x16f4119806707e6 0x140c41787ef0b06 0x21d410085050a0e 0x35c15587430cfa))) (q (q (w 0x9436080a50eca 0x1bc39380b30ca6 0x9416e86c0810b 0x1bc39380b30ca6) (w 0x1d8c03681d68163 0xe2c019839f074a 0x1c9c052801d02da 0x194c01286c100de)) (q (w 0x13a200ec1390166 0x4bc494829b052e 0x8cc0c7815b003a 0x141c3f887ef0af2) (w 0x2c412188750a0a 0x1d94084862f010a 0x2943a1867d0402 0x94360806f0e4e)))))) (q (q (q (q (q (w 0x7601480b30ca6 0x1be1af80bf0731 0xc004802310f5 0x1b0403d86528007) (w 0x2600e80250c1a 0xea401a818b02f5 0x1c541a4875f03da 0x2c26680470a32)) (q (w 0x2403780150202 0x7fc1d787630006 0x743068025073e 0x1d7c20487548007) (w 0x1c54001834905de 0x28ec32940098e4e 0x2426282b705da 0x1834393809b0006))) (q (q (w 0x2601286c1003a 0xf2011c1ed0f61 0x7b41fc80250ac6 0x243d886671442) (w 0x1d7c44681628013 0x9443aa8023047e 0x1b0400e860d0ec6 0x33c0018009004a)) (q (w 0x243b180030052 0x94360801d0c1a 0x1be450b81568007 0x90c17683d08013) (w 0x23c00f8231072e 0xd7c17f8014803f 0x8e00583990736 0x125c2998597003d)))) (q (q (q (w 0x5200fc0230926 0x18bc1ea8989033e 0x87c18c818907fa 0x5bc37c801f073e) (w 0xc01980090eaa 0x1d9400580250d82 0x27a421788a68013 0xbb419e83530ebe)) (q (w 0x124c2bd85270dfa 0xcc30686c105d2 0x2401287270006 0x20a004c667003a) (w 0xfcc1b4832b0972 0x4843c48583116a 0x46c03c85070a06 0xebc128885707fe))) (q (q (w 0x6402a4015812a 0x1fbc2c1823107e6 0x944283850309f6 0x5407981d1075e) (w 0xc01987430cfa 0x194c04a80090ec6 0x7430680250d82 0x5640a81548007)) (q (w 0x542e580d31169 0x3e4095808f0eca 0x1b041288003026a 0x18340048763004a) (w 0x1d92001c62f003a 0x243b183af0312 0xe00e860d0006 0xe22004c1e70065))))) (q (q (q (q (w 0x1e243f78579005e 0x6601286aa802b 0x248200ec28b08b1 0x1e4c255401f8416) (w 0x198a011c4210832 0x142c5402f814a 0xf61698640806b 0xde2023c025134d)) (q (w 0x21a403681390346 0x1b60cd842680ab 0x1e61a480670e35 0x1b203bc0770b21) (w 0x1cfa036c18101c6 0x902041c6b907ba 0x49c503400d801a 0x1b60c0808f00da))) (q (q (w 0x1c72042c1b9046d 0x1b3c38d86b507ba 0x2c60a5833e8137 0x2ce20f8165117d) (w 0x28a41cf81650045 0x8da011c159067e 0x2fe1cf83a502b2 0x12b2065c1c90065)) (q (w 0x6b2067c25702ee 0x153c2c48347037e 0x42c28d80cf0b92 0x24e14980930122) (w 0xd3a063c9cd018d 0x27343b840cf831a 0x35e00f803281a7 0x1d8a00ac0a50029)))) (q (q (q (w 0x22fc39b40e3917e 0x160c29380e300ce 0x59401984910926 0x10c44eb82370fba) (w 0x1c22071c3f913b2 0x3d638286ef033a 0x20a080c0ef0d8d 0x151c2c1810100ce)) (q (w 0x276407182370922 0xedc4f1408387f2 0x38e17d83b10952 0x1e603380790ed1) (w 0x1cf439f85e90e71 0x38c11b80790e6e 0x1e624885830bb2 0xd2439e85e90e7d))) (q (q (w 0x176404d80d5039a 0x20c03c84910a8e 0xf5406680f50456 0x6e00d80aa80f3) (w 0x47a041c395053d 0xce42b687b500da 0xbb404183d30622 0x34313818101d2)) (q (w 0x24c00d400d822e 0x340198161117e 0xd3c14980f301e2 0x1c6c39e87630ee2) (w 0xfe4205874d0d12 0xdf42498527044e 0x217c020887a801b 0x6c01d80568037))))))) (q (q (q (q (q (q (w 0x5fc074808307a6 0x45408b834f0c4e 0x19cc1e9401b87f2 0x3a417680830e1a) (w 0xd3c31381810036 0xfe400680cf0066 0x36174856b00f2 0x3cc03f81970359)) (q (w 0x1cf43b8834f068e 0x160c3a686890e36 0x6e17484f10922 0x90c31382d10609) (w 0x6c06781b10066 0x3411b866b0842 0x27dc1fc84910b96 0x1a240c386c6801b))) (q (q (w 0x34063800d0e9a 0x6e00f80ca801b 0x10fa00fc00d07f2 0x1a2c15a403b8692) (w 0x1cb424885470076 0x36006801f0ee6 0x2f200fc83305b9 0xee24985270f96)) (q (w 0x8ac31080e10dc5 0xf54033823713b2 0xeac0d640418d9a 0x5d202bc3470172) (w 0x91c22084ab0322 0x7040e180570a3a 0x1abc371820108fe 0x176424b87ef0076)))) (q (q (q (w 0x1b3c24885830b96 0x199436a86e10db6 0x3600686d30816 0x8da01dc1a50505) (w 0x3040a5406d90ea 0x1e6032800b067e 0xf4a03fc9cd0ec9 0x49417680e9007e)) (q (w 0x15ec0058627069e 0x19c1ea80cb05d2 0x34c2488583074a 0x3444f8079046e) (w 0x1674215403f87f2 0xcbc0a9850f00be 0x145c0e0846f04b2 0xa4c23f85c904a6))) (q (q (w 0x1cdc33a87310e7e 0x227c03c8237007e 0x154423083f90816 0x12442ec85cb0926) (w 0x8a01fc00d01a6 0x17e0ac809f049a 0xe9400a82f10d91 0x125c230840b00ce)) (q (w 0x8dc24885cb0b06 0x1ae2041c3f900be 0x17c11b8083003e 0x341fc80d3007e) (w 0x6e1fc801b003f 0x125c1d28015102d 0x20cc10089ac802b 0x6c08080150d72))))) (q (q (q (q (w 0x5cc11b84970fde 0x5600683f9003e 0x6e0c0810d1459 0x11fc07d825b0845) (w 0xe1c1aa86e30176 0xff402080b305da 0x149c2c185cb0af6 0x124c24882e9074a)) (q (w 0x19403c87f9046e 0x1b3400583f9017a 0x37415d401f8db6 0x1ed403681590046) (w 0x1b3400683f90926 0x7c00a86af0dc2 0x5436986e1001a 0x7e0e18032801b))) (q (q (w 0xa400a800d0601 0x564e68436801b 0x1daa011c4930a4e 0x7ac2ca403f939a) (w 0x31c34687510026 0x1112009c00d0ee2 0x4a020c1a508a2 0x7ac0194013939a)) (q (w 0x4e00983b080bf 0x16b42e3827b0819 0x16fc146828f09d2 0x9f408e4065892e) (w 0xa3c27485c7081a 0x16fc17484f1051a 0x1b8a036c2db092e 0xbb44f140798026)))) (q (q (q (w 0x91c0c786af0826 0x5040ad85fb02a6 0xe7c1d283af046e 0xa6c09d84410846) (w 0x11bc24483d907ae 0x11fc36a866504c2 0x165c24885d90b96 0x66428b4083892e)) (q (w 0x4ea049c0f304fa 0x71c1f9842307ae 0x5c04984c1011e 0x19940418043089e) (w 0x172c2c186d90daa 0x12442ec847f0382 0x71200bc35503fa 0x3ac13e851706ca))) (q (q (w 0x1b6c0ea8017023a 0x11fc027877b093e 0x1b8403c84910bb2 0x4c17484f10daa) (w 0x1a4019400d801a 0x3600680288027 0xb9200bc2650bc1 0x9b40d54043876a)) (q (w 0x1e61a5811080d3 0xeec3ae40838762 0x19f429f868c8127 0x1ae204dc1450292) (w 0x1cda00cc0250032 0x1cc433a804d003e 0x17ca00fc73f0402 0x2ae340861901a2)))))) (q (q (q (q (q (w 0x6da059c34b003d 0x13cc100871d00aa 0x69c03b40558926 0x70c0af847707ee) (w 0x19b4387871d08ce 0xcc24b85bf0402 0x28404a860100aa 0x2cc2058117013a)) (q (w 0xe6202ac029056e 0x9e41dc8831117a 0x29404a82370c02 0x2cc15b8201011e) (w 0xa402a84970b7e 0x54405840558032 0x1dc1fc83ce80ef 0x213442c800b06d6))) (q (q (w 0x15404780a5046e 0x34440b4077856e 0x179430f87cb0066 0x45c03e86b90d82) (w 0x124c29382e909e2 0x1dc0128055013e 0xc3a02ac029056e 0x1cda03bc02507f2)) (q (w 0xcc01080038006 0x4b4434808a8043 0x45c43f860b0272 0xd9c1ac407d80aa) (w 0xfd4045c47b08ee 0x254097857500fa 0x125c2df80a50142 0xadc04d820101e2)))) (q (q (q (w 0x15c406f800080fb 0x1cc23e836706b2 0xfd4020847b08ee 0x1d5c340876b016e) (w 0x165c3f7820100fa 0x126c2d284970b7e 0xa407880f300aa 0x47402380210006)) (q (w 0xc52000c2e909e2 0x34430540218652 0x15d404583f510fe 0x28404a80ab025e) (w 0x1542308117014a 0xadc07880eb0402 0x400184970b7e 0x1ce00081ed01ee))) (q (q (w 0xa0426980210891 0x2442b485750116 0x3cc24b85bf012e 0x1aac19b82b701e2) (w 0x3ac30f80d10bf2 0x9410d86610d7e 0xba4278811d00aa 0xa4000800300e6)) (q (w 0x8601281ce8003 0x1ae2000c00100aa 0xa40008025003e 0x7e2ea875c8003) (w 0x176a02ac0ed117d 0x250c0f688d903b6 0xff41cf879d07d6 0xcc24b8597004a))))) (q (q (q (q (w 0xf4a039c0010ca2 0x1cc1ea84b51196 0x11dc23d88b906aa 0x125c2df865107ea) (w 0x432d849b0b4a 0x185c08385f080e7 0x196445c80e1116a 0x1dc3ce407d8cb6)) (q (w 0x172c019807300fa 0x804001864b0922 0xfd415240738002 0x13ba045c651029a) (w 0x1cc00084930396 0x212039c0e90006 0xba42c483fd00ce 0x1ce039802880cf))) (q (q (w 0xcc145891d0585 0x1cc01482030962 0x1ce000864b0006 0x14c035808701b5) (w 0x8f4160406b8fc6 0x163c074828b0256 0x14cc042c2010406 0xcc001849309e6)) (q (w 0x1cc014800b00d6 0x6a41c1865080e7 0xb0400e812a810f 0x12ac1198243011e) (w 0x4524401d8402 0x2c03580208123 0x8601280010c7e 0x4ac047808d0989)))) (q (q (q (w 0x20b42a5882301fe 0x1dc04f8159046e 0x11c0b280210052 0x1ac0018033015a) (w 0x1cc000863f0016 0x11e2e98021804a 0x1c4434820d0a3d 0x38445a86170be2)) (q (w 0x12442e586591172 0x884003406b8cb6 0x1e1bb842f06de 0x59a02dc35f00b5) (w 0x1ac325407183da 0x16ec162406b8002 0xb0a039c02503da 0x5940f6807303be))) (q (q (w 0x1ac042801d0066 0x124c27985330006 0x11b41f1885c811b 0x940f682c50586) (w 0xcc045858e813b 0x432d8201013a 0x255405a82c28117 0xca039c1ed00e6)) (q (w 0xddc0458073010a 0x13cc2df85a5011a 0x124c24b849b0a66 0x6ec0ee40738006) (w 0x5940f680710586 0x13cc042801d0066 0x1ac00184930a66 0x1e0238073000e)))))))) (q (q (q (q (q (q (q (w 0x76249852700a9 0xe600080390c95 0x62003c0070051 0x1e02003c0070042) (w 0x95200cc39f02b2 0x1dac2c58189073e 0x2c1a980050c62 0x1dac0d98188800b)) (q (w 0x4dc00285b706a6 0x160038091026a 0x18ac026801d0065 0x4d400287310cea) (w 0x174c00380030122 0x100c09e40058052 0x129a00ec5f10cb2 0x134a010c0270976))) (q (q (w 0x1ab42ed81a10246 0xcc23b81ed00fa 0x94043886d0402 0x172c24984f30ca2) (w 0x196c24b85bf0922 0x400280030052 0x1360128118808f 0xcc19a84f7003d)) (q (w 0x140018201009a 0x149c0038047026a 0x3f200fc0290926 0xfd4021847b06aa) (w 0x1561cf862d0bd6 0x13cc141829d0b29 0x176a035c2010926 0xcc0f680250752)))) (q (q (q (w 0x152038c1a10352 0x16fc013820100d6 0x840388029092e 0x4dc09a82e90b12) (w 0x14003801f008e 0x643fa401f8006 0x4e400e80288033 0x196403383db0c2e)) (q (w 0x400f865b000e 0x1a9c002801f00ee 0x3c2f7401d8002 0x80c19a8237020a) (w 0xfe410080330bae 0x18d4014854b009a 0xc012801907fa 0x4dc002801f0816))) (q (q (w 0x1dc003801d026a 0x82001c01f000a 0xc03b82e90b12 0x4d409b801f000a) (w 0x1401c8007003a 0x160c080328007 0xca007c04b0065 0xc1c019401980a6)) (q (w 0x7e1908032803b 0xca010c0590065 0x23dc0194027909e 0x11e42f80328073) (w 0xca025c1f10065 0x324019404d933e 0x15606d803280a7 0xca02cc0690065))))) (q (q (q (q (w 0x954062401b8036 0xe7c1d380a900de 0x187c364800b0312 0x1c09b85f9026a) (w 0xc35c80010c7e 0xc35c86ab004a 0xe1808001804a 0xa3c3e2867908f1)) (q (w 0x1294259820f0402 0x149c248854709ae 0x1e24b85bf0926 0x9620083fb08ed) (w 0x9424a89cd000d 0x1e10084970b7e 0x149c00087c50db1 0xa4c06c40338926))) (q (q (w 0x3bc32d40678cb6 0x10cc1564069939a 0x151c32d86150496 0x12c320406b8922) (w 0x1c607f802680df 0x89c000800d02f1 0x1de04c87f880e7 0x1aa02dc3b900b5)) (q (w 0x1ec037406b939a 0x1dc02d806b0bf6 0x2c039800100ba 0x121c0c784e280b7) (w 0x174401789ad02fa 0x1b6c3bd81d50082 0x89c33286e300de 0x169424985330f6a)))) (q (q (q (w 0x16fc10080250936 0x1942017c069092e 0x29c1198171056e 0x16c0548201005e) (w 0x124c29982270002 0x1e433a8186805f 0x125c2df8201004a 0x40178225043a)) (q (w 0x3a407c8142805f 0x23c4e7405b8002 0x640058027030a 0xc441ea88c080bb) (w 0xd24088406988f6 0x14cc02e82250092 0x804017805b0926 0x1a413140498002))) (q (q (w 0xfc439f872f0112 0x16c02e82250092 0x16fc24985330002 0xbc24d85a5092e) (w 0x16c02e402f8402 0x2a443a80668093 0x40c20884b080b7 0x124c27984910a8e)) (q (w 0xcc017405d8402 0x1d7c00381cc8067 0x12442a382270002 0x24a003c033005e) (w 0x19e10081a909ee 0x149c0178033000e 0x243408740078926 0x1cfa017c1590266)))))) (q (q (q (q (q (w 0x1e433a8739035e 0x125c2df8201004a 0x16a019c245049a 0x89c0008033005e) (w 0x1ed4248854707f2 0x12cc125807f0926 0x4a2001c0070006 0x1e08b86d300de)) (q (w 0x122017c9cd07dd 0xbc10084930a66 0xc0008007007e 0xc00083748007) (w 0xc2498527002a 0x419640038052 0x6402a8026800f 0x28d40268052802b))) (q (q (w 0x8a2013c0190016 0x13cc1fa80650076 0x126c2d285970926 0x125c2df8201004a) (w 0x30c36c402f8492 0x23c00a40338db6 0x5625585bd02ca 0xee3708625009d)) (q (w 0xec02e82930329 0xee000800d0402 0x254054826b0bf5 0x89c2de89ad011e) (w 0x3c41ac403f8402 0x54c04a855b0982 0xfc0c9853510ea 0x121c020847b06aa)))) (q (q (q (w 0x1dec3718641090a 0x199436d804f0db2 0x165c24985330f6a 0x9424a849b0b4a) (w 0xfe24b85bf0402 0x2734346802f0eb9 0xfc017c07f0966 0x14201fc49508c2)) (q (w 0x5c40b58061006e 0x5425585bd0d9e 0x1b6c37180410cca 0x18c03a40158002) (w 0x80411380a30062 0x60a018c0010cca 0xc425c83fd064a 0x13a42ce842d02e2))) (q (q (w 0x64c29a81530a1e 0x121c020847b002a 0x13c36c877b0dc6 0x118433286db0da6) (w 0x165c24984f30a66 0x9424a849b0b4a 0xfc24b85bf0402 0xbc00080030076)) (q (w 0xec24a800308c2 0x19c1438754802b 0x124c29380150066 0x240a340158002) (w 0x5600a80288013 0x14e2012c0e504d1 0x3432086d30096 0x27340ca802f8002))))) (q (q (q (q (w 0x2fc215402f805e 0x13a42d080570d9e 0x80423f824f0382 0x54205800308c2) (w 0x12442ec85cb0b06 0xb436a86650a66 0x1b8c24984f30352 0x1b8436980290002)) (q (w 0x42488547039a 0x34a016c02f044e 0x1ffa016c02d0852 0x25ac1bf834b13d2) (w 0x10bc11383f9068a 0x1b4c0018015005a 0xc641a0402f8002 0x1f8411c81310063))) (q (q (w 0x292c4b5861506fe 0x273425982430496 0x10bc230865d044e 0xc1fc8345005e) (w 0x1aba001c02d002a 0x560018001064e 0x18fc32c805f0c95 0xb6000800d0006)) (q (w 0x103a017c003134d 0x1cd4397877f0f86 0x64017802b0e72 0xa424b8597005a) (w 0xfa401389e48057 0xfe406b86af0c7e 0xac000800d0006 0x11c1b981848007)))) (q (q (q (w 0x1094036400d800a 0x1b8c3bd8968804f 0xfd4013402b8db6 0x1d943a8875d112a) (w 0x26c0b2802b139a 0x40058035030a 0x125c2cb8385092a 0xd04188849b0b4a)) (q (w 0xd2001c003005e 0xc00784cb06a6 0xf401783850002 0x1c400e40038002) (w 0x7c00c800b0072 0xbc1c280030033 0xe1400c40038052 0x3c0de801a8033))) (q (q (w 0x1405e8867001a 0xc0178005870a 0x87c1ae81b48007 0x204073400d8086) (w 0x262c0a780af0412 0x26f2007c26f0472 0x2c00e815d001a 0x540098003005a)) (q (w 0x5a4503401b8062 0x2c00980210296 0x8ac0224013802a 0x17ba00ec2e301f6) (w 0xadc27880970bca 0xe9c0c4401f85d2 0x192c2f8865b0c2e 0x4fc11b801d003e))))))) (q (q (w 0x4134800f001a 0x5c008400b8016 0x2c17380250012 0xb402c801b0026) (w 0xcdc37380150006 0x5400280150032 0x149c01180070007 0x20c001c0030926)) (q (w 0x4001853a800b 0xa 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h29 h31 h55 h59 h95 h109 h112 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have good : Claims4 f s2384413 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u29 Z1248 29),(R u34 (R u18 Z2561 18) 34),Z3928⟩,⟨Z489,(R u29 Z1464 29),Z2968,Z4009⟩,⟨(R u109 Z659 109),Z1791,Z3458,(R Z4098 u121 121)⟩,⟨Z961,Z2174,Z3756,Z961⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1331 82),Z2647,Z3946⟩,⟨Z529,Z1515,(R Z3094 u59 59),Z4027⟩,⟨(R (R Z750 u7 7) u31 31),(R Z1901 u117 117),Z3538,Z4116⟩,⟨Z1023,Z2224,Z3800,Z1023⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),Z2699,Z3966⟩,⟨Z554,(R (R Z1655 u95 95) u128 128),(R Z3201 u61 61),(R Z4045 u117 117)⟩,⟨(R (R Z829 u72 72) u112 112),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3595,Z4142⟩,⟨(R u82 Z1114 82),(R Z2271 u112 112),Z3841,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1421,Z2859,Z3983⟩,⟨Z610,(R u98 Z1735 98),Z3321,Z4077⟩,⟨(R u82 Z912 82),(R Z2114 u121 121),Z3642,(R (R Z4159 u117 117) u121 121)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2354 u45 45),Z3880,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1286 u93 93) u121 121),(R u98 (R u82 Z2587 82) 98),Z3933⟩,⟨(R Z506 u66 66),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2978,Z4013⟩,⟨(R (R Z695 u6 6) u16 16),Z1796,Z3464,(R Z4102 u126 126)⟩,⟨Z966,(R Z2193 u59 59),Z3762,Z966⟩⟩,⟨⟨(R u65 Z130 65),Z1343,Z2665,Z3950⟩,⟨Z534,(R (R Z1551 u93 93) u126 126),Z3117,(R Z4031 u121 121)⟩,⟨Z761,(R u34 Z1911 34),Z3572,Z4120⟩,⟨(R u29 Z1038 29),Z2233,Z3806,(R u29 Z1038 29)⟩⟩,⟨⟨Z341,Z1399,(R (R Z2726 u55 55) u61 61),Z3970⟩,⟨Z558,(R u34 (R u1 Z1663 1) 34),(R u63 Z3266 63),(R Z4049 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2019 40),Z3615,Z4146⟩,⟨Z1126,(R u125 (R u109 Z2310 109) 125),Z3854,Z1126⟩⟩,⟨⟨(R u65 Z440 65),Z1426,(R (R Z2907 u119 119) u128 128),Z3991⟩,⟨Z618,(R u98 Z1742 98),Z3328,Z4081⟩,⟨Z924,(R u34 Z2134 34),Z3670,Z4163⟩,⟨Z1213,(R u63 Z2390 63),Z3884,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1303 18),(R (R Z2616 u55 55) u59 59),(R Z3937 u121 121)⟩,⟨Z513,(R u29 Z1503 29),(R (R Z3013 u121 121) u126 126),Z4017⟩,⟨Z720,Z1852,Z3489,Z4107⟩,⟨(R u18 Z974 18),Z2200,Z3774,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1366 u31 31) u59 59),Z2679,Z3957⟩,⟨Z542,(R (R Z1629 u16 16) u31 31),(R (R Z3122 u123 123) u128 128),Z4036⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1937 98),Z3578,(R Z4133 u112 112)⟩,⟨(R (R Z1075 u93 93) u117 117),Z2252,Z3826,(R (R Z1075 u93 93) u117 117)⟩⟩,⟨⟨Z345,Z1404,Z2762,Z3975⟩,⟨Z562,(R u98 (R u65 Z1689 65) 98),(R u63 Z3270 63),Z4068⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u8 Z2027 8) 40),Z3619,(R Z4151 u126 126)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u125 (R u109 Z2322 109) 125),Z3861,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z449 65),Z1432,Z2921,Z3995⟩,⟨(R u29 Z630 29),Z1766,Z3337,Z4090⟩,⟨Z937,(R u98 Z2152 98),Z3703,(R Z4167 u126 126)⟩,⟨Z1226,(R u63 Z2402 63),Z3919,Z1226⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u82 Z1323 82),(R (R Z2641 u119 119) u123 123),Z3941⟩,⟨Z521,(R u29 Z1508 29),Z3086,Z4022⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u109 Z1880 109),Z3496,(R Z4111 u121 121)⟩,⟨(R u82 Z1000 82),(R (R Z2219 u111 111) u123 123),Z3789,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1389 u95 95) u123 123),Z2690,Z3961⟩,⟨Z547,Z1644,Z3196,(R Z4041 u112 112)⟩,⟨Z815,(R (R Z1984 u7 7) u55 55),Z3589,(R Z4137 u112 112)⟩,⟨(R u82 Z1103 82),Z2259,Z3832,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z349 u72 72),Z1412,Z2779,Z3979⟩,⟨(R Z588 u16 16),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u63 Z3274 63),Z4073⟩,⟨(R u82 Z906 82),(R Z2086 u45 45),Z3635,(R Z4155 u121 121)⟩,⟨Z1161,Z2343,Z3873,Z1161⟩⟩,⟨⟨Z460,Z1439,(R (R Z2935 u59 59) u61 61),Z4005⟩,⟨(R u109 Z648 109),Z1778,Z3424,(R Z4094 u117 117)⟩,⟨Z948,(R u98 Z2161 98),Z3719,Z948⟩,⟨Z1235,(R (R Z2539 u117 117) u121 121),Z3923,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u29 Z1254 29),(R u98 (R u82 Z2577 82) 98),Z3929⟩,⟨Z491,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2969,Z4010⟩,⟨Z671,Z1792,Z3460,Z4099⟩,⟨Z962,Z2181,Z3758,Z962⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1332 82),Z2652,Z3947⟩,⟨Z530,Z1516,(R Z3096 u59 59),Z4028⟩,⟨Z751,Z1905,Z3539,Z4117⟩,⟨(R u29 Z1025 29),Z2226,Z3801,(R u29 Z1025 29)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1394,(R (R Z2721 u55 55) u61 61),Z3967⟩,⟨Z555,(R (R Z1656 u95 95) u128 128),(R u63 Z3235 63),Z4046⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3596,(R Z4143 u117 117)⟩,⟨(R u82 Z1115 82),(R Z2274 u112 112),Z3847,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1423,(R (R Z2881 u24 24) u55 55),Z3984⟩,⟨(R Z612 u68 68),(R u98 Z1736 98),Z3323,(R Z4078 u126 126)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2117,Z3644,(R Z4160 u117 117)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u109 Z2362 109),Z3881,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1288,Z2594,Z3934⟩,⟨(R Z509 u66 66),Z1500,Z2989,Z4014⟩,⟨Z709,(R u98 Z1827 98),Z3465,Z4103⟩,⟨Z967,(R Z2195 u59 59),Z3763,Z967⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1349,(R Z2670 u36 36),(R Z3952 u112 112)⟩,⟨Z536,Z1606,(R (R Z3118 u123 123) u128 128),Z4032⟩,⟨(R (R Z773 u95 95) u111 111),(R u40 (R u34 Z1916 34) 40),Z3574,(R Z4121 u121 121)⟩,⟨(R u29 Z1043 29),Z2235,Z3809,(R u29 Z1043 29)⟩⟩,⟨⟨Z342,Z1400,Z2753,(R Z3972 u112 112)⟩,⟨Z559,(R u34 (R u1 Z1666 1) 34),(R u63 Z3267 63),Z4065⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 (R u8 Z2020 8) 40),Z3616,(R Z4148 u121 121)⟩,⟨Z1129,(R u125 (R u109 Z2319 109) 125),Z3858,Z1129⟩⟩,⟨⟨(R u65 Z443 65),Z1427,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3992⟩,⟨(R u29 Z621 29),(R u98 (R Z1745 u66 66) 98),Z3331,Z4082⟩,⟨Z926,(R u34 Z2135 34),Z3686,(R Z4164 u126 126)⟩,⟨Z1215,(R u63 Z2392 63),Z3885,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1316 82),(R (R Z2619 u55 55) u59 59),Z3938⟩,⟨Z517,(R u29 Z1504 29),(R (R Z3016 u121 121) u126 126),Z4019⟩,⟨Z721,Z1868,Z3491,Z4108⟩,⟨(R u18 Z985 18),Z2205,Z3784,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1367 u31 31) u59 59),Z2680,(R Z3958 u121 121)⟩,⟨Z543,(R (R (R Z1630 u16 16) u24 24) u31 31),Z3192,Z4037⟩,⟨Z804,(R u98 Z1948 98),Z3579,(R Z4134 u112 112)⟩,⟨Z1076,Z2253,Z3828,Z1076⟩⟩,⟨⟨Z346,Z1407,Z2767,(R Z3976 u117 117)⟩,⟨Z563,(R u98 (R u65 Z1692 65) 98),(R u63 Z3271 63),(R Z4070 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u8 Z2031 8) 40),Z3620,(R Z4152 u126 126)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R u109 Z2324 109) u111 111),Z3864,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z450 65),Z1433,Z2922,Z3996⟩,⟨(R u29 Z632 29),(R Z1769 u36 36),Z3339,Z4091⟩,⟨Z938,(R u98 Z2154 98),Z3704,Z938⟩,⟨(R Z1229 u72 72),(R Z2458 u16 16),Z3920,(R Z1229 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1325 82),(R (R Z2642 u119 119) u123 123),Z3942⟩,⟨Z522,(R u29 Z1509 29),Z3087,Z4023⟩,⟨(R (R Z747 u16 16) u31 31),Z1882,Z3500,Z4112⟩,⟨(R u82 Z1007 82),(R (R Z2221 u111 111) u123 123),Z3792,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1390 u95 95) u123 123),Z2691,Z3962⟩,⟨Z548,Z1646,(R Z3198 u61 61),Z4042⟩,⟨(R (R Z825 u72 72) u112 112),Z1997,Z3591,(R (R Z4138 u112 112) u121 121)⟩,⟨(R u82 Z1107 82),Z2265,Z3833,(R u82 Z1107 82)⟩⟩,⟨⟨Z406,Z1413,Z2795,(R Z3980 u126 126)⟩,⟨Z594,(R u98 Z1730 98),Z3317,(R Z4074 u117 117)⟩,⟨(R u82 Z907 82),(R u109 Z2091 109),Z3637,Z4156⟩,⟨Z1167,Z2345,Z3874,Z1167⟩⟩,⟨⟨Z472,(R u29 Z1452 29),(R (R Z2938 u59 59) u61 61),Z4006⟩,⟨(R u109 Z651 109),Z1780,Z3434,Z4095⟩,⟨Z950,Z2166,Z3722,Z950⟩,⟨(R u29 Z1236 29),(R u34 (R u18 Z2551 18) 34),Z3925,(R u29 Z1236 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1264,(R u98 (R u82 Z2583 82) 98),(R Z3931 u112 112)⟩,⟨Z492,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2971,(R Z4011 u121 121)⟩,⟨Z681,Z1794,Z3462,Z4100⟩,⟨Z963,Z2183,Z3759,Z963⟩⟩,⟨⟨(R u65 Z128 65),Z1337,Z2654,Z3948⟩,⟨Z531,Z1538,Z3111,(R Z4029 u117 117)⟩,⟨Z752,(R u40 (R u34 Z1906 34) 40),Z3540,Z4118⟩,⟨(R u29 Z1032 29),Z2229,Z3803,(R u29 Z1032 29)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1395,(R (R Z2722 u55 55) u61 61),Z3968⟩,⟨Z556,(R (R Z1657 u95 95) u128 128),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4047 u121 121)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2010 u111 111) u119 119),Z3613,(R Z4144 u117 117)⟩,⟨(R u82 Z1119 82),(R Z2275 u112 112),Z3848,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1424,Z2898,Z3987⟩,⟨Z614,(R u98 Z1737 98),Z3325,Z4079⟩,⟨Z917,(R u34 Z2122 34),Z3661,(R (R Z4161 u117 117) u126 126)⟩,⟨Z1210,(R u109 Z2364 109),Z3882,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1290 18),Z2598,(R Z3935 u117 117)⟩,⟨(R Z510 u66 66),(R u29 Z1501 29),Z2991,(R Z4015 u126 126)⟩,⟨Z718,(R u98 Z1828 98),Z3467,(R Z4105 u112 112)⟩,⟨Z969,(R Z2196 u59 59),Z3765,Z969⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),(R (R Z1363 u31 31) u59 59),(R Z2673 u36 36),Z3955⟩,⟨Z539,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z3119 u123 123) u128 128),(R Z4033 u126 126)⟩,⟨(R (R Z774 u95 95) u111 111),(R u40 (R u34 Z1917 34) 40),Z3575,Z4122⟩,⟨(R (R Z1071 u93 93) u117 117),Z2236,Z3817,(R (R Z1071 u93 93) u117 117)⟩⟩,⟨⟨Z343,Z1401,Z2755,Z3973⟩,⟨Z560,(R u34 (R u1 Z1668 1) 34),(R u63 Z3268 63),Z4066⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 (R u8 Z2021 8) 40),Z3617,Z4149⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u109 Z2320 109),Z3859,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z446 65),Z1429,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3993⟩,⟨(R u29 Z624 29),Z1746,Z3333,(R Z4085 u112 112)⟩,⟨Z934,(R u98 Z2145 98),Z3688,(R Z4165 u121 121)⟩,⟨Z1217,(R u63 Z2399 63),Z3886,Z1217⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1319 82),(R (R Z2620 u55 55) u59 59),(R Z3939 u126 126)⟩,⟨Z518,(R u29 Z1506 29),Z3071,Z4020⟩,⟨Z722,(R Z1874 u45 45),Z3493,(R Z4109 u117 117)⟩,⟨(R u82 Z997 82),Z2211,Z3786,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1375,Z2681,Z3959⟩,⟨Z544,(R (R (R Z1631 u16 16) u24 24) u31 31),Z3194,Z4038⟩,⟨Z806,(R Z1955 u104 104),Z3582,(R Z4135 u112 112)⟩,⟨(R u18 Z1081 18),Z2257,Z3829,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z347 u72 72),Z1410,Z2768,Z3977⟩,⟨Z564,(R u98 (R u65 Z1694 65) 98),(R u63 Z3272 63),Z4071⟩,⟨(R u82 Z902 82),Z2064,Z3632,(R Z4153 u117 117)⟩,⟨Z1156,Z2329,Z3866,Z1156⟩⟩,⟨⟨(R u65 Z452 65),Z1437,(R (R Z2933 u59 59) u61 61),(R Z3999 u112 112)⟩,⟨Z645,(R Z1770 u36 36),Z3341,Z4092⟩,⟨Z940,(R u98 Z2157 98),Z3706,Z940⟩,⟨(R Z1231 u72 72),Z2499,Z3921,(R Z1231 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1328 82),(R (R Z2645 u119 119) u123 123),Z3943⟩,⟨Z524,(R u29 Z1510 29),(R Z3092 u59 59),(R Z4025 u112 112)⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R u109 Z1887 109),Z3506,(R Z4113 u126 126)⟩,⟨(R u82 Z1009 82),(R (R Z2222 u111 111) u123 123),Z3794,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1391 u123 123),Z2696,Z3963⟩,⟨Z550,Z1649,(R Z3199 u61 61),Z4043⟩,⟨(R (R Z827 u72 72) u112 112),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3593,(R Z4139 u112 112)⟩,⟨(R u82 Z1109 82),Z2269,Z3835,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1418,(R (R Z2801 u117 117) u126 126),Z3981⟩,⟨Z597,(R u98 Z1731 98),Z3318,Z4075⟩,⟨(R u82 Z909 82),Z2094,Z3639,(R Z4157 u126 126)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2348,Z3875,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z478,(R u29 Z1453 29),Z2965,(R Z4007 u117 117)⟩,⟨(R u109 Z653 109),Z1789,Z3439,Z4096⟩,⟨Z952,Z2170,Z3724,Z952⟩,⟨(R u29 Z1242 29),(R u34 (R u18 Z2557 18) 34),Z3926,(R u29 Z1242 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1283 u93 93) u121 121),(R u98 (R u82 Z2586 82) 98),Z3932⟩,⟨Z504,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2972,(R Z4012 u121 121)⟩,⟨(R Z694 u16 16),Z1795,Z3463,(R Z4101 u126 126)⟩,⟨Z964,(R Z2191 u59 59),Z3760,Z964⟩⟩,⟨⟨(R u65 Z129 65),Z1341,Z2656,Z3949⟩,⟨Z532,Z1540,Z3112,Z4030⟩,⟨Z755,(R u34 Z1910 34),Z3543,(R Z4119 u117 117)⟩,⟨(R u29 Z1037 29),Z2230,Z3805,(R u29 Z1037 29)⟩⟩,⟨⟨Z340,Z1398,(R (R Z2724 u55 55) u61 61),Z3969⟩,⟨Z557,Z1659,(R u63 Z3265 63),Z4048⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2013 40),Z3614,Z4145⟩,⟨(R u82 Z1120 82),(R u125 (R u109 Z2308 109) 125),Z3849,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z434 65),Z1425,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3988⟩,⟨(R Z615 u68 68),(R u98 Z1739 98),Z3327,Z4080⟩,⟨Z922,(R u34 Z2125 34),Z3665,(R Z4162 u121 121)⟩,⟨Z1212,(R u63 Z2388 63),Z3883,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1299 18),(R (R Z2615 u55 55) u59 59),Z3936⟩,⟨Z512,(R u29 Z1502 29),Z3007,(R Z4016 u126 126)⟩,⟨Z719,(R u98 Z1839 98),Z3488,Z4106⟩,⟨(R u18 Z972 18),Z2198,Z3773,(R u18 Z972 18)⟩⟩,⟨⟨Z194,(R (R Z1364 u31 31) u59 59),Z2678,(R Z3956 u117 117)⟩,⟨Z541,(R (R Z1628 u24 24) u31 31),(R (R Z3120 u123 123) u128 128),Z4035⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1922 34),Z3577,(R Z4123 u126 126)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2242,Z3823,(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨Z344,Z1403,Z2761,Z3974⟩,⟨Z561,(R u34 (R u1 Z1669 1) 34),(R u63 Z3269 63),Z4067⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 (R u8 Z2026 8) 40),Z3618,Z4150⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u125 (R u109 Z2321 109) 125),Z3860,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z447 65),Z1430,(R (R Z2911 u104 104) u128 128),Z3994⟩,⟨(R u29 Z626 29),Z1763,Z3335,(R Z4086 u112 112)⟩,⟨Z935,(R u98 Z2151 98),Z3697,(R (R Z4166 u121 121) u126 126)⟩,⟨Z1223,(R u63 Z2401 63),Z3918,Z1223⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1322 82),Z2630,Z3940⟩,⟨Z519,(R u29 Z1507 29),Z3085,Z4021⟩,⟨Z724,(R Z1877 u45 45),Z3495,Z4110⟩,⟨(R u82 Z998 82),(R (R Z2217 u111 111) u123 123),Z3787,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1381,Z2682,(R Z3960 u126 126)⟩,⟨Z545,Z1643,Z3195,Z4039⟩,⟨Z809,Z1958,Z3585,(R (R Z4136 u112 112) u117 117)⟩,⟨(R u18 Z1083 18),Z2258,Z3830,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z348 u72 72),Z1411,Z2773,(R Z3978 u121 121)⟩,⟨Z565,(R u98 (R u65 Z1695 65) 98),(R u63 Z3273 63),Z4072⟩,⟨(R u82 Z903 82),Z2067,Z3633,Z4154⟩,⟨Z1158,Z2341,Z3868,Z1158⟩⟩,⟨⟨Z455,Z1438,(R (R Z2934 u59 59) u61 61),(R Z4000 u112 112)⟩,⟨Z646,Z1777,Z3422,(R Z4093 u117 117)⟩,⟨Z941,(R u98 Z2160 98),Z3716,Z941⟩,⟨(R Z1234 u72 72),Z2511,Z3922,(R Z1234 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1329 82),(R (R Z2646 u119 119) u123 123),Z3944⟩,⟨Z525,Z1513,(R Z3093 u59 59),Z4026⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),(R u109 Z1893 109),Z3536,(R Z4115 u112 112)⟩,⟨(R u82 Z1011 82),Z2223,Z3799,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1392 u95 95) u123 123),Z2697,Z3964⟩,⟨Z551,(R (R Z1654 u95 95) u128 128),(R Z3200 u61 61),Z4044⟩,⟨(R (R Z828 u72 72) u112 112),(R (R Z2006 u104 104) u111 111),Z3594,(R (R Z4140 u112 112) u126 126)⟩,⟨(R u82 Z1113 82),(R Z2270 u112 112),Z3837,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1420,(R (R Z2804 u117 117) u126 126),Z3982⟩,⟨Z598,(R u98 Z1732 98),Z3319,(R Z4076 u121 121)⟩,⟨(R u82 Z910 82),(R u109 Z2103 109),Z3641,(R Z4158 u117 117)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2351 u45 45),Z3879,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z486,(R u29 Z1455 29),Z2966,(R Z4008 u117 117)⟩,⟨(R u109 Z657 109),Z1790,Z3456,(R Z4097 u121 121)⟩,⟨Z960,Z2172,Z3745,Z960⟩,⟨(R u29 Z1247 29),(R u34 (R u18 Z2560 18) 34),Z3927,(R u29 Z1247 29)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
