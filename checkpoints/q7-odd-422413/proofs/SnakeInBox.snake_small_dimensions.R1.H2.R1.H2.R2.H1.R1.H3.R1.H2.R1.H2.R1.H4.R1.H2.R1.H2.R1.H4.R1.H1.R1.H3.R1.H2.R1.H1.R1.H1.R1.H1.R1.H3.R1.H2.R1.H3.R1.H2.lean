import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1335374) (lf 90119) (lf 90119)) (lf 6715398561535624495238) (lf 7047159881) (lf 13724918087123332661300)) (node (node (lf 43432789794827) (lf 15435874382) (lf 43432789794827) (lf 43432789794827)) (lf 35737416622121) (lf 63228026183699) (lf 3211559)) (node (lf 100615582834823) (lf 1396146674501730326) (lf 136903762043033) (lf 3391835)) (node (lf 846764701413179532) (lf 103916399599773) (lf 1612345848116297766) (lf 102264245534736))) (node (node (node (lf 11208302727) (lf 11677491246) (lf 11208302727) (lf 11208302727)) (lf 11879653513) (lf 12175256454401242972170) (lf 13872496542763149099064)) (node (node (lf 6493974569610265067656) (lf 16242221170) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 864788446912512144) (lf 1089990970819895442) (lf 3473719)) (node (lf 119307280490633) (lf 66524816023605) (lf 14698561738) (lf 3424615)) (node (lf 4362346527) (lf 1499311) (lf 8121032777) (lf 10201186328))) (node (node (node (lf 900812294652502150) (lf 15369420854) (lf 900812294652502150) (lf 900812294652502150)) (lf 6862972516324592599178) (lf 14027432077) (lf 3195139)) (node (lf 14161191059) (lf 133603213631667) (lf 48934106587159) (lf 3506497)) (node (lf 32437673615379) (lf 106115288604825) (lf 778271) (lf 3539313)) (node (lf 417827) (lf 581699) (lf 15168258218) (lf 10469621788))) (node (node (node (lf 86321394720907) (lf 119859653066816) (lf 86321394720907) (lf 86321394720907)) (lf 15906218125) (lf 663631) (lf 3277079)) (node (lf 30238247673875) (lf 12685058227) (lf 5973401673) (lf 3342667)) (node (lf 981886983818403986) (lf 103916399648939) (lf 13060754226330580041762) (lf 3219847)) (node (lf 1876149) (lf 56630687948871) (lf 1666395641519816786) (lf 14362001438)))) (node (node (node (node (lf 1204359) (lf 14631067738) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 13490512009) (lf 16443662549)) (node (node (lf 43433863536647) (lf 14362124374) (lf 43433863536647) (lf 43433863536647)) (lf 4362477613) (lf 133605092925651) (lf 3244331)) (node (lf 118209782145159) (lf 12416639127) (lf 977398781112287384) (lf 3318163)) (node (lf 17044242358287) (lf 12953559221) (lf 128108608413863) (lf 119856431841296))) (node (node (node (lf 13355835527) (lf 11677769774) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 14698504331) (lf 136905573990584)) (node (node (lf 7674638256168252850312) (lf 136355683172466) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225878454323) (lf 7852433491) (lf 3309881)) (node (lf 7969714099905612644488) (lf 94298575369917379513745432) (lf 120410617757850) (lf 3309929)) (node (lf 2214797329) (lf 35738222010401) (lf 136904835915945) (lf 15369175064))) (node (node (node (lf 5033287691) (lf 105565599039546) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 44535523139599) (lf 3293443)) (node (lf 12013756563) (lf 8929061901273753084066) (lf 12617996333166656897046) (lf 3195205)) (node (lf 50031738740763) (lf 9150418326558640242840) (lf 6376054863) (lf 3539315)) (node (lf 1466531) (lf 630857) (lf 1941709) (lf 15369207836))) (node (node (node (lf 95118293082253) (lf 133053792796736) (lf 95118293082253) (lf 95118293082253)) (lf 26941189349391) (lf 663625) (lf 3440927)) (node (lf 47832447000599) (lf 12416622741) (lf 66526426882073) (lf 3490127)) (node (lf 51129505521691) (lf 846779546229620890) (lf 827491) (lf 3408255)) (node (lf 56628540153895) (lf 98531217821732469624815622) (lf 134706483716307) (lf 15435874334)))) (node (node (node (node (lf 1335443) (lf 15436374118) (lf 1335443) (lf 1335443)) (lf 3825606697) (lf 15638143177) (lf 9150688575524852891828)) (node (node (lf 96216999387271) (lf 136353804124246) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783081) (lf 133604958691475) (lf 3457327)) (node (lf 31338296188951) (lf 35737953558581) (lf 51133398278171) (lf 3490145)) (node (lf 10551960965571011592206) (lf 12685058205) (lf 127558852591782) (lf 85772107743256))) (node (node (node (lf 84122371432583) (lf 136351119769646) (lf 84122371432583) (lf 84122371432583)) (lf 10994466657705893576714) (lf 6241755211) (lf 16376496316)) (node (lf 3422740499) (lf 63225878437907) (lf 14564368595) (lf 3178813)) (node (lf 7969822190145161560200) (lf 136901614297269) (lf 6241869853) (lf 3309933)) (node (lf 88521223381137) (lf 1441187618913452064) (lf 1117020815994978472) (lf 10469228572))) (node (node (node (lf 11476770955) (lf 12483076154) (lf 11476770955) (lf 11476770955)) (lf 11879686315) (lf 12322848423588720623630) (lf 3482023)) (node (lf 86321931657363) (lf 1482805) (lf 118761685926086) (lf 3342661)) (node (lf 102814874558611) (lf 33539064422427) (lf 6241853473) (lf 3342709)) (node (lf 434217) (lf 1876169) (lf 202317388120144) (lf 286750))) (node (node (node (lf 918828891648401546) (lf 14630469699) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899417102) (lf 14027391120) (lf 3293473)) (node (lf 30238650327047) (lf 9002857885867424759956) (lf 8120901705) (lf 3342675)) (node (lf 103914386186389) (lf 35738222026781) (lf 1876195) (lf 3539327)) (node (lf 88859811084653856798556166) (lf 127008023044231) (lf 134156727894226) (lf 11678277678)))) (node (node (node (node (lf 2617368583) (lf 16644333688) (lf 2617368583) (lf 2617368583)) (lf 12416524455) (lf 1663051) (lf 1693419988130267224)) (node (node (lf 97316511015053) (lf 133055537627226) (lf 97316511015053) (lf 97316511015053)) (lf 106114751733905) (lf 133605361344659) (lf 3309875)) (node (lf 119307280507029) (lf 66524816023607) (lf 12765570287955625000986) (lf 3260771)) (node (lf 2214846493) (lf 1581239) (lf 7047274569) (lf 95667712540696))) (node (node (node (lf 110511187370119) (lf 12214452278) (lf 110511187370119) (lf 110511187370119)) (lf 12550774955) (lf 14027432139) (lf 16376496316)) (node (lf 5570453523) (lf 133602945179827) (lf 16443416725) (lf 3350935)) (node (lf 32437673631771) (lf 136901614297241) (lf 6376087631) (lf 3441009)) (node (lf 105563922071704) (lf 12953559217) (lf 15839543498) (lf 100066027552796))) (node (node (node (lf 13624270987) (lf 136351925076026) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 5436465229) (lf 3211535)) (node (lf 954862087250813074) (lf 4094107701) (lf 118211594469526) (lf 3342663)) (node (lf 120409073885339) (lf 1414163272302936090) (lf 1585318752055656480) (lf 3449251)) (node (lf 1482915) (lf 1630279) (lf 1990771) (lf 12482723870))) (node (node (node (lf 25840603766799) (lf 14362001486) (lf 25840603766799) (lf 25840603766799)) (lf 792729753094504590) (lf 63228026200147) (lf 3260709)) (node (lf 84023517438318590189256710) (lf 31339772698647) (lf 136903762043093) (lf 3490135)) (node (lf 720662262378037388) (lf 11658617006051033448476) (lf 1892455) (lf 9663963152)) (node (lf 127005875314855) (lf 5436416071) (lf 2007157) (lf 12483584058))))) (node (node (node (node (node (lf 286727) (lf 14362001443) (lf 286727) (lf 286727)) (lf 8486285992611741450374) (lf 14027399367) (lf 16712114419)) (node (node (lf 43433863536651) (lf 16241279054) (lf 43433863536651) (lf 43433863536651)) (lf 3288719401) (lf 102157552558725185994768402) (lf 3309863)) (node (lf 118207768879239) (lf 1396146124410372118) (lf 136903762026649) (lf 3490139)) (node (lf 18144022454295) (lf 12685107373) (lf 1612345848116068390) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 11677581358) (lf 13355786375) (lf 13355786375)) (lf 15637815465) (lf 14698520779) (lf 136905641238745)) (node (node (lf 7674566190327676371080) (lf 16643981413) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 1744981) (lf 3522871)) (node (lf 119309428007061) (lf 35737953443865) (lf 120410617757850) (lf 3457383)) (node (lf 2214830105) (lf 105565600006318) (lf 8121032745) (lf 117657945423896))) (node (node (node (lf 1138699) (lf 126456051843126) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 15906480269) (lf 3227907)) (node (lf 10403111059) (lf 133602945163411) (lf 48934106488855) (lf 3522881)) (node (lf 50029859659795) (lf 136902151184553) (lf 6376087639) (lf 3391859)) (node (lf 811043) (lf 614467) (lf 1941613) (lf 117658213859356))) (node (node (node (lf 95117487743115) (lf 12885729344) (lf 95117487743115) (lf 95117487743115)) (lf 8707709976289488486540) (lf 5436465169) (lf 3293463)) (node (lf 17044108140551) (lf 12148170901) (lf 8120901719) (lf 3359055)) (node (lf 981886983818403978) (lf 103916399648923) (lf 13060808269526108487714) (lf 3416479)) (node (lf 1026919682631073954) (lf 47834057990151) (lf 1666395641519816754) (lf 14630469662)))) (node (node (node (node (lf 1335431) (lf 1335397) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 14564335817) (lf 16443662517)) (node (node (lf 43433863667727) (lf 15369683030) (lf 43433863667727) (lf 43433863667727)) (lf 4362477609) (lf 118211795902611) (lf 3309867)) (node (lf 819738705199775878) (lf 12282290327) (lf 1117012018828214424) (lf 3375457)) (node (lf 10551960966121102983190) (lf 106115557073053) (lf 127558852821190) (lf 9664503824))) (node (node (node (lf 11208417415) (lf 15369355310) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 119860459298954) (lf 136904768684216)) (node (lf 7674638256168252833928) (lf 32439284424723) (lf 6241853525) (lf 3359035)) (node (lf 7969822190145161576596) (lf 94300641405253634983526424) (lf 120410617757850) (lf 3342697)) (node (lf 4362346521) (lf 35738221944865) (lf 136904835670185) (lf 126454038577176))) (node (node (node (lf 2885902347) (lf 12482887738) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 44535523106831) (lf 3326211)) (node (lf 14161240211) (lf 8929043885775664726162) (lf 12617996333166656798742) (lf 3227973)) (node (lf 50031738707987) (lf 1531963) (lf 6376054815) (lf 3178869)) (node (lf 1859747) (lf 11953940565911115726914) (lf 1941677) (lf 126454307012636))) (node (node (node (lf 112710479126669) (lf 136352327729216) (lf 112710479126669) (lf 112710479126669)) (lf 26941189316623) (lf 663569) (lf 3473695)) (node (lf 30238650327059) (lf 16443187381) (lf 8120901717) (lf 3539279)) (node (lf 51131384602653) (lf 1548349) (lf 860261) (lf 3441023)) (node (lf 30239724199943) (lf 127008023060679) (lf 134706483716275) (lf 16241279006)))) (node (node (node (node (lf 89070240874630) (lf 16241279011) (lf 89070240874630) (lf 89070240874630)) (lf 7046832169) (lf 14564270217) (lf 2039929)) (node (node (lf 95667109314694) (lf 14630559834) (lf 95667109314694) (lf 95667109314694)) (lf 97318524493969) (lf 133605361377491) (lf 3506479)) (node (lf 48932092846103) (lf 66524279136309) (lf 51133398212635) (lf 3514795)) (node (lf 1318945) (lf 12684992669) (lf 127008761233574) (lf 10200793112))) (node (node (node (lf 92918464454791) (lf 102266795671606) (lf 92918464454791) (lf 92918464454791)) (lf 10994520700901422022666) (lf 6241787981) (lf 1999036)) (node (lf 5570224147) (lf 92487031301390908245950482) (lf 16443416787) (lf 3277117)) (node (lf 1269787) (lf 106115288719513) (lf 6241820701) (lf 3342701)) (node (lf 106113677893785) (lf 1441187618913386528) (lf 15906660555) (lf 10469269532))) (node (node (node (lf 13624254603) (lf 15369453626) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 12322848423588720590862) (lf 3514795)) (node (lf 117108257235091) (lf 3825639475) (lf 972895731106496662) (lf 3162439)) (node (lf 120407060603027) (lf 32439015923739) (lf 6241787937) (lf 3252619)) (node (lf 10773348927599370633250) (lf 1745101) (lf 202317388120112) (lf 1335326))) (node (node (node (lf 918828892453707914) (lf 15435874371) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899384334) (lf 1728595) (lf 3178789)) (node (lf 47830836371463) (lf 1499191) (lf 5973286937) (lf 3359063)) (node (lf 103914386186381) (lf 33539064504349) (lf 1908965) (lf 83572547584016)) (node (lf 88859811120682653817520134) (lf 117661167575174) (lf 134156727894194) (lf 12214255651)))) (node (node (node (node (lf 4764852231) (lf 100067235512366) (lf 4764852231) (lf 4764852231)) (lf 11342766217) (lf 50033081294923) (lf 1693419988130267192)) (node (node (lf 97316510998665) (lf 136354072559706) (lf 97316510998665) (lf 97316510998665)) (lf 864788446912544936) (lf 1089990970954121427) (lf 3359031)) (node (lf 101715094462601) (lf 66524279136297) (lf 12765570287955624935450) (lf 3309923)) (node (lf 35736342749209) (lf 1581231) (lf 7047274537) (lf 100065759117336))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 11611234443) (lf 15906480331) (lf 3129438)) (node (lf 10134659219) (lf 102816485367955) (lf 1098997070630109332) (lf 3375425)) (node (lf 50029859676187) (lf 106115288703129) (lf 778331) (lf 3457393)) (node (lf 1335331) (lf 12953526449) (lf 15839543466) (lf 102265050841116))) (node (node (node (lf 11476885643) (lf 12885450816) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 5436465229) (lf 3326223)) (node (lf 954862087519248530) (lf 7852204085) (lf 1777753) (lf 3162443)) (node (lf 120409073868947) (lf 1414162721943142426) (lf 1585318752055590944) (lf 3473785)) (node (lf 1417385) (lf 47834058006599) (lf 64329148555347) (lf 12885426206))) (node (node (node (lf 43432789811215) (lf 14630469710) (lf 43432789811215) (lf 43432789811215)) (lf 1450033) (lf 63228026216531) (lf 3309861)) (node (lf 84023517546404981246148614) (lf 30239992635415) (lf 119311441764505) (lf 3539287)) (node (lf 846764701413228692) (lf 11658630518499183001628) (lf 57731273482311) (lf 10939924496)) (node (lf 127004935774343) (lf 5973286983) (lf 66528306159701) (lf 12885426211))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362632278) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322021408760414342) (lf 14564270279) (lf 136905641320661)) (node (node (lf 25840603750407) (lf 16643981390) (lf 25840603750407) (lf 25840603750407)) (lf 4362477615) (lf 102158438020455122562727954) (lf 3326247)) (node (lf 118209782161559) (lf 101717107957911) (lf 136903761928345) (lf 3244381)) (node (lf 18144022454287) (lf 12685107357) (lf 1612345298024710182) (lf 9664315408))) (node (node (node (lf 10134610055) (lf 117659421818926) (lf 10134610055) (lf 10134610055)) (lf 15637881001) (lf 120410282221707) (lf 136905574121688)) (node (node (lf 7674638247921714299016) (lf 133056342933606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439284441139) (lf 5973385299) (lf 3211577)) (node (lf 119309428007049) (lf 66524816023593) (lf 14698561690) (lf 3539303)) (node (lf 2214830097) (lf 1581121) (lf 108807751456828358694338600) (lf 119856968712216))) (node (node (node (lf 1812062219) (lf 133053121708086) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 1062963875027697804) (lf 3260675)) (node (lf 12013723795) (lf 133603213598867) (lf 12617996333166656897094) (lf 3547567)) (node (lf 32437673615371) (lf 136902151184537) (lf 6376087631) (lf 3424627)) (node (lf 1368227) (lf 680003) (lf 7315497005) (lf 119857237147676))) (node (node (node (lf 95118293049483) (lf 15369502784) (lf 95118293049483) (lf 95118293049483)) (lf 1433647) (lf 5436465169) (lf 3244315)) (node (lf 30238650343447) (lf 16443154611) (lf 5973401625) (lf 3440975)) (node (lf 981886983751221386) (lf 12550824107) (lf 16309346531) (lf 3359103)) (node (lf 1368103) (lf 98530627489893313900199942) (lf 1666395641519685682) (lf 827422)))) (node (node (node (node (lf 1204363) (lf 1876131) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 15638077641) (lf 16712114389)) (node (node (lf 81605370651179753903570950) (lf 126458199326806) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 4362477585) (lf 133605361361107) (lf 3359023)) (node (lf 963870385950048390) (lf 828762948696850582) (lf 1794139) (lf 3440993)) (node (lf 10551960966121102983182) (lf 12953559213) (lf 127558852821158) (lf 126453501706256))) (node (node (node (lf 13355901063) (lf 126455514972206) (lf 13355901063) (lf 13355901063)) (lf 32438747504683) (lf 1679437) (lf 16443613373)) (node (lf 1204243) (lf 63225878470707) (lf 7852466261) (lf 3391803)) (node (lf 7969822186296669536392) (lf 94300641436780481642561560) (lf 6241869909) (lf 3178861)) (node (lf 4362346513) (lf 35737953509409) (lf 1117020816129425608) (lf 133051108442136))) (node (node (node (lf 5033385995) (lf 117660227125306) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 43435743043599) (lf 3350935)) (node (lf 14161436819) (lf 8929061900174174208146) (lf 12617996332616565440534) (lf 3260741)) (node (lf 50031738707979) (lf 33539064487979) (lf 6375989279) (lf 3277173)) (node (lf 434211) (lf 1679561) (lf 15906480301) (lf 133051376877596))) (node (node (node (lf 112711552868493) (lf 639043) (lf 112711552868493) (lf 112711552868493)) (lf 25841409253391) (lf 14027423944) (lf 3490079)) (node (lf 47830836371475) (lf 16443220149) (lf 5973385241) (lf 3162451)) (node (lf 103914654638235) (lf 35738222026805) (lf 893029) (lf 3473791)) (node (lf 56628540203047) (lf 118210990497927) (lf 134706483585203) (lf 16643981342)))) (node (node (node (node (lf 1105927) (lf 16241680498) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 15638012041) (lf 66528306077785)) (node (node (lf 1187857) (lf 15369715802) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 120410953375891) (lf 3522863)) (node (lf 84122774184073) (lf 35737953558569) (lf 50033349713947) (lf 3539297)) (node (lf 18144022470681) (lf 7084401006900703232156) (lf 1908841) (lf 10200834072))) (node (node (node (lf 110510650499207) (lf 105565330604086) (lf 110510650499207) (lf 110510650499207)) (lf 11745468587) (lf 7315529805) (lf 1933500)) (node (lf 3422773267) (lf 92487031319405306755432466) (lf 14295916693) (lf 3309885)) (node (lf 17044376608787) (lf 101717107875993) (lf 6241755165) (lf 3285391)) (node (lf 106113677893777) (lf 1441187618644951072) (lf 15906660523) (lf 10940022812))) (node (node (node (lf 10403045515) (lf 126456320278586) (lf 10403045515) (lf 10403045515)) (lf 11611234445) (lf 12322848423038629232654) (lf 3547567)) (node (lf 99516339658901) (lf 4094074931) (lf 118761685926038) (lf 3211591)) (node (lf 102814874558603) (lf 1414163272303001642) (lf 5973352481) (lf 3375481)) (node (lf 1384611) (lf 1876181) (lf 202317387923504) (lf 11677319198))) (node (node (node (lf 1171471) (lf 16241279043) (lf 1171471) (lf 1171471)) (lf 1360112928808026126) (lf 50033618231379) (lf 3195173)) (node (lf 47832447049751) (lf 31339772796967) (lf 8120901657) (lf 3424599)) (node (lf 103914386137229) (lf 33539064438813) (lf 1941733) (lf 85771570872336)) (node (lf 127005338443943) (lf 126457260597382) (lf 134156727763122) (lf 12215148598)))) (node (node (node (node (lf 2617434119) (lf 102266258800686) (lf 2617434119) (lf 2617434119)) (lf 15637749927) (lf 50033081278475) (lf 1693419988130136120)) (node (node (lf 114908697043081) (lf 15435874405) (lf 114908697043081) (lf 114908697043081)) (lf 797232803100295312) (lf 981902380739747986) (lf 3408183)) (node (lf 119307280507017) (lf 66524279136281) (lf 12765570287405265141786) (lf 3342691)) (node (lf 2214846489) (lf 1532087) (lf 66527500755017) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 119858981978166) (lf 110511187435657) (lf 110511187435657)) (lf 11745452171) (lf 13758980237) (lf 3162371)) (node (lf 10403094675) (lf 133603213615283) (lf 1761367) (lf 3440961)) (node (lf 32437539397651) (lf 136902151184565) (lf 778327) (lf 3482023)) (node (lf 319523) (lf 106115288670369) (lf 15839346858) (lf 105563585773596))) (node (node (node (lf 13624369291) (lf 12885540928) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 5436465225) (lf 3162391)) (node (lf 1237015) (lf 7852236853) (lf 5973401685) (lf 3244363)) (node (lf 120409073868939) (lf 12685107379) (lf 1585318751787155488) (lf 3539321)) (node (lf 1482921) (lf 56630151028807) (lf 64329148424243) (lf 548894))) (node (node (node (lf 43433863553039) (lf 827470) (lf 43433863553039) (lf 43433863553039)) (lf 35737416622125) (lf 50033618214931) (lf 3326245)) (node (lf 100615582834835) (lf 1396146674501828646) (lf 136903762043081) (lf 3211609)) (node (lf 846764701413228684) (lf 103916399665309) (lf 57731273482279) (lf 95667175669776)) (node (lf 127005338427527) (lf 5973352521) (lf 66528306159669) (lf 12886237248))))) (node (node (node (node (node (lf 1138823) (lf 14630469667) (lf 1138823) (lf 1138823)) (lf 8486322024707295297670) (lf 15638012103) (lf 136905641320629)) (node (node (lf 43432789794823) (lf 119861129461846) (lf 43432789794823) (lf 43432789794823)) (lf 3288719377) (lf 120410953392339) (lf 3162411)) (node (lf 118209782145171) (lf 12416639143) (lf 1117012018962530504) (lf 3342685)) (node (lf 18144022421519) (lf 106115557138589) (lf 128108608643271) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 119858445107246) (lf 11208351879) (lf 11208351879)) (lf 15637749897) (lf 13758980235) (lf 136905574121656)) (node (node (lf 7674638256168252850316) (lf 136354877866086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225610018867) (lf 6241820755) (lf 3277113)) (node (lf 6789122479188201341064) (lf 66524816023577) (lf 14698496154) (lf 3211625)) (node (lf 4362346525) (lf 35738222010417) (lf 136904835915977) (lf 10201374744))) (node (node (node (lf 2885804043) (lf 136351656640566) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 44535523139655) (lf 3285391)) (node (lf 14161207443) (lf 6863008549520194945170) (lf 103366625961301253300994070) (lf 3178821)) (node (lf 50029859659787) (lf 136901614182553) (lf 6376087583) (lf 3506547)) (node (lf 1400995) (lf 811075) (lf 1639370194458083372) (lf 10469810204))) (node (node (node (lf 112710479093899) (lf 126456722931776) (lf 112710479093899) (lf 112710479093899)) (lf 26941189349415) (lf 663629) (lf 3359007)) (node (lf 47830836387863) (lf 12685090997) (lf 66526426882121) (lf 3457359)) (node (lf 1286173) (lf 12550758555) (lf 1089997568963535010) (lf 3383707)) (node (lf 30239724216359) (lf 98531217785703672605851654) (lf 1666395090623021106) (lf 1875998)))) (node (node (node (node (lf 1335435) (lf 15435874339) (lf 1335435) (lf 1335435)) (lf 7046766631) (lf 14027399305) (lf 16712114357)) (node (node (lf 96216999387275) (lf 133055269191766) (lf 96216999387275) (lf 96216999387275)) (lf 97318524526737) (lf 120410819158163) (lf 3440943)) (node (lf 1253401) (lf 1515577) (lf 51133398278219) (lf 3473761)) (node (lf 10551960966121102950414) (lf 12953559197) (lf 1044962122311188646) (lf 133050571571216))) (node (node (node (lf 13356032135) (lf 133052584837166) (lf 13356032135) (lf 13356032135)) (lf 32438747488267) (lf 5436448843) (lf 1999084)) (node (lf 1812127763) (lf 63225610002451) (lf 7852499029) (lf 3522875)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 6241869901) (lf 3244397)) (node (lf 87045020344130017658339344) (lf 1441187618913452080) (lf 1049465172316979368) (lf 136349643374616))) (node (node (node (lf 10403029131) (lf 119859250413626) (lf 10403029131) (lf 10403029131)) (lf 7315365933) (lf 12322848423588720623686) (lf 3449251)) (node (lf 7748434236364146507923) (lf 8929061901273685835922) (lf 119311441748167) (lf 3293509)) (node (lf 85232590957988797898440714) (lf 33539064487963) (lf 6241853521) (lf 3309941)) (node (lf 368681) (lf 1745097) (lf 7047094321) (lf 136349911810076))) (node (node (node (lf 112711552966797) (lf 14362001475) (lf 112711552966797) (lf 112711552966797)) (lf 1360113478899417126) (lf 14027423888) (lf 3522847)) (node (lf 47832446984211) (lf 16443154581) (lf 66526426865689) (lf 3293523)) (node (lf 86322065875085) (lf 35738222026797) (lf 958565) (lf 3506559)) (node (lf 88858040197222780681601030) (lf 127007083520135) (lf 133605898215603) (lf 11677319203)))) (node (node (node (node (lf 1543626759) (lf 16643981347) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 8560262142083443769480) (lf 66527500640313)) (node (node (lf 26940249612303) (lf 126458467762266) (lf 26940249612303) (lf 26940249612303)) (lf 106114751766673) (lf 133605092909203) (lf 3277107)) (node (lf 101715094462613) (lf 35737953558553) (lf 12765570287955625001034) (lf 3162467)) (node (lf 35736342749213) (lf 1581243) (lf 8121032807) (lf 10939990040))) (node (node (node (lf 92919001325703) (lf 12214362166) (lf 92919001325703) (lf 92919001325703)) (lf 102815948431499) (lf 7315628109) (lf 16376496316)) (node (lf 5570256915) (lf 100617462112403) (lf 16443449557) (lf 3326269)) (node (lf 17044376608779) (lf 136901614297257) (lf 12839352759550854397980) (lf 3375473)) (node (lf 106113677861009) (lf 12953559225) (lf 15906463915) (lf 95667980976156))) (node (node (node (lf 11476787339) (lf 133053390143546) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 1712209) (lf 3383707)) (node (lf 117108525703317) (lf 7852171315) (lf 118761685827734) (lf 3293511)) (node (lf 120407060603019) (lf 1414163272303001626) (lf 1585318752055656528) (lf 3424633)) (node (lf 1417379) (lf 125358554317000) (lf 202317119488048) (lf 12214255646))) (node (node (node (lf 17043571204107) (lf 16643981379) (lf 17043571204107) (lf 17043571204107)) (lf 11745452175) (lf 63227757764691) (lf 3227941)) (node (lf 47832446984199) (lf 31339772796951) (lf 103972048106303450790821912) (lf 3473751)) (node (lf 6936696433977169445004) (lf 35738221977629) (lf 2007269) (lf 9663922192)) (node (lf 100616656707719) (lf 1646665) (lf 133605831098546) (lf 12482723875)))) (node (node (node (node (lf 4764917767) (lf 105564793733166) (lf 4764917767) (lf 4764917767)) (lf 12416589993) (lf 12175202411205714526218) (lf 1693419987324829752)) (node (node (lf 114910844559497) (lf 16241279077) (lf 114910844559497) (lf 114910844559497)) (lf 864788446912544912) (lf 1089988771796639890) (lf 3424567)) (node (lf 101715094446217) (lf 35737953542169) (lf 120410684874907) (lf 3359079)) (node (lf 2214846481) (lf 1532079) (lf 66527500754985) (lf 105563317338136))) (node (node (node (lf 900812294115631238) (lf 12214640694) (lf 900812294115631238) (lf 900812294115631238)) (lf 12550758539) (lf 15906513101) (lf 3187075)) (node (lf 12013707411) (lf 133602810945683) (lf 48934106587207) (lf 3473729)) (node (lf 50031738724379) (lf 136901614280857) (lf 778319) (lf 3506545)) (node (lf 352291) (lf 869298094524989600) (lf 129757540335786) (lf 10469531676))) (node (node (node (lf 13624500363) (lf 117660629778496) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 5436465225) (lf 3211543)) (node (lf 17044108140563) (lf 12416622771) (lf 66526426882133) (lf 3293515)) (node (lf 837755303000948874) (lf 12685107355) (lf 1859683) (lf 3187075)) (node (lf 1482925) (lf 56630687899719) (lf 63228563054643) (lf 639006))) (node (node (node (lf 25840603750411) (lf 1876046) (lf 25840603750411) (lf 25840603750411)) (lf 3288719405) (lf 63227757748243) (lf 3162407)) (node (lf 118207768879251) (lf 1396146674501828630) (lf 119311441666201) (lf 3359067)) (node (lf 846763051944411276) (lf 12685107381) (lf 1612345848116297798) (lf 100065222246416)) (node (lf 127005875298439) (lf 7047094345) (lf 13724904574675183108148) (lf 639011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207a455c56d0b8d 0x1e0a456c287051a 0x22b6456877d050a 0x221429c8461089d) (w 0x14fc22745399136 0x15fa458c461115f 0x1602459c3c1078e 0x1c7a45ac1bd0386)) (q (w 0x1d9c33348b78ece 0x1a3a45cc6bb0ccf 0x13d43d548bb8eb2 0x22fe3b386ba917b) (w 0x684460c1490315 0x226c3f688590a76 0x1b0e32a86c29187 0x1d5a45ec8bd114d))) (q (q (w 0x231e35e88c58eb2 0x1ce63ab87590e71 0xf5a464c5650b15 0x1d9c34648cb89fe) (w 0x1d5c3ac870c8d1b 0x15042ae47578aba 0x165c30c48cd8342 0x225c0a48854919f)) (q (w 0x234e333870a91a3 0x195e32b87650c75 0x1d9246ac7670ea9 0x18ec38588d78ece) (w 0x1d5246dc55d11b3 0x1d9c35548b7916e 0x1e36235878c8d57 0x1c8a46ec46b0eed)))) (q (q (q (w 0x235c3aa48df8ca2 0x1a6a470c63b11af 0x8742d848d591aa 0x23963b3873691c7) (w 0x1cba473c6550cdd 0x171c33b88e98ea6 0x171c47486ca91d7 0x7b413745c78796)) (q (w 0x23b6346873691d3 0x18ea477c2850769 0x19543b848f18ede 0x1f12337c66f0c76) (w 0x135a479c3b106e2 0x14f444348f58206 0x5240c648f78a76 0x23ee30b85d691f3))) (q (q (w 0x1c2c39b83b50aba 0xb1400948fd8d76 0xc6417e48ff8392 0xa0c2d185d29203) (w 0x100c20584d69207 0x1c7e472871e920b 0x18c2472c2df058d 0x1aea483c25304ae)) (q (w 0xe3c0be49098d56 0x2436280862a9217 0x1f52487c6030be9 0x201400949118736) (w 0x24561c787da9227 0x1b0448bc7130e21 0x246e39e86e69233 0x1a4c374c7130dd1))))) (q (q (q (q (w 0x193e327869e923b 0x1bfa469c8d30ab5 0x247e38586ff8ece 0x4a356c7630d59) (w 0x1ff400948099012 0x1fe63fc80128ffb 0x19f41e5864d0da1 0x248e3b5863a9243)) (q (w 0x1342465c4fb1195 0x24641d949258926 0x24a63288690924f 0x5860b1800d02c1) (w 0x14fc3ef854b10f1 0xf5c406801282c7 0x1a6e3b3869a901b 0x18ba46ac8d50601))) (q (q (w 0x1bd2495c5750aee 0x1d9c379492d8eb2 0x19a2498c755125f 0x19543a049338c9e) (w 0x1fd400949358bae 0x24de39e876c8feb 0x9cc348c63b0d22 0x24ee32a86949273)) (q (w 0x224249ec92d0dc9 0x24fe42f883b0632 0x250641d84e3108d 0x19b24a1c92f0e15) (w 0x1404314466d8ca6 0x1a943b08674928b 0x1c442ad494783a6 0x191c34b46538ca6)))) (q (q (q (w 0x78a323c679056a 0xf2a402c88b100a 0x193433e49498d8e 0x31c292464d83a6) (w 0x252e30186288cfb 0x4a4a6c49509a9 0x23ac0e9494f8192 0x254630185f291d7)) (q (w 0x1b8a4a9c5650b75 0x255638586e38ece 0x19aa380c7630e01 0x237c37b49579236) (w 0x1a7e45d869e92b3 0x22ee411854d0fa9 0x18ec1d988bf0ec9 0x21541b887ca917f))) (q (q (w 0x256e2cb85828f97 0xcae45189470655 0x4a4a3c7f10025 0xe4c0bf48019002) (w 0x13ec24584d492bb 0x80e0e2820292bf 0x63a3b7c7130edd 0x15dc31349618cde)) (q (w 0x194439d49638ae6 0x259e02e85bc92cb 0x25a641284e31061 0x25ae129825f0b79) (w 0x1ce62e887390c3d 0xd260ed81df0691 0x2823a2c7590e89 0x134a4b6c05100ae)))))) (q (q (q (q (q (w 0x7b444b496f890e 0x1d8c34e4971907a 0x89420b49738e86 0x25de3aa861e92eb) (w 0x25e61d8890906ad 0x18f234fc69f04e9 0x14339897b8ebe 0x165430d497d83a6)) (q (w 0x26062fd861c92ff 0x1d0a4c1c4f50c39 0x18f400247438ec6 0xc643d7463d8c7e) (w 0x24241ac463f862e 0x206c18c881e8ec7 0x195632a86ae930b 0x1abe2a0853f0fbd))) (q (q (w 0x16124c1c31d1305 0x15c42b3498783da 0x1742e045678396 0x15f417e498980b6) (w 0x15c02c85c09317 0x194632886be931b 0x25e24c7c5f90c5d 0x194439d497986e2)) (q (w 0x26461b586328ca3 0xc643ed49938bf2 0x265e25b8610932b 0x266646580ff09a5) (w 0x74c376875f0ce5 0x26762fc86329337 0x18ba4cfc15b0a49 0xd5a4d0c63505da)))) (q (q (q (w 0x170c31a49a3855a 0x23b64768270934b 0x1b6a376c75f0dd9 0x183431946db8ebe) (w 0x26a618e886a934f 0x1c824d5c4930a55 0x12dc1eb49ad8eb2 0x26c620283d6935f)) (q (w 0xa7a4d9c2e10729 0x18aa14fc2a103b6 0x8942d742a18b2a 0x14aa4dac6250c52) (w 0x23b42ea49b78852 0x1a5649a869491db 0x1b1a3cbc7970025 0x1b1e1e5800512f6))) (q (q (w 0x24d615282ab12f9 0x25ee032838b02ed 0x189a0eac1d50025 0x24840e949b98b2a) (w 0x26ee1b586349243 0x15624dec40507e5 0x1c4c39f4927924e 0x26fe24984d48e7f)) (q (w 0x23d24e0c4230a4d 0x123429249c39196 0x18941128628938b 0x136420284d4938f) (w 0x191e32381d29393 0x272e2a580e70315 0x235e31d88d70c39 0x1da24e6c8d90ab1))))) (q (q (q (q (w 0x107436349cf8e02 0x15942f849d18836 0x275612f862e93a7 0x18bc173825f03c5) (w 0x18624ebc629138e 0x17c44ecc5950bf2 0x250c2ae49db8b16 0x11d436349dd8996)) (q (w 0x4e40c5447588fa 0x13d43ab861e93bf 0x121c21547578b2e 0x247c2ac49e187ae) (w 0x1ae4370491f8a32 0x278e002841f0c96 0x1c424f2c5c90b71 0x11a42e847118e7e))) (q (q (w 0x2554227473f8b32 0x24cc17f49e78aba 0x27ae23085d093d3 0x15724f6c45d0ab9) (w 0x1d943b3870b08c2 0x85c10149ef8c76 0x27ce0ce879893e3 0x1dbe31d876f0df1)) (q (w 0x19bc46049f58996 0x1da63b4863a93ef 0x27e63ea89f71039 0x14c44fdc3850f6d) (w 0xf2a4ffc63313fb 0x280622c86d18da2 0x2744342844f0d72 0x11f42cf859d03de)))) (q (q (q (w 0x1b9c262857f0b0a 0x1d6439e86f50e42 0x17c43b5876d0abe 0x1fbc41086090c76) (w 0x7be1f084a31052 0x49a373c12b0f31 0x18242f84a038062 0x27e2503c565140b)) (q (w 0x27e63ea8547033a 0x15fc31d89370e45 0x4143cc47238b2e 0x165c2308738926f) (w 0x42c16089f88e73 0x13ec2fa8799018a 0x136426880dd096e 0x282e26d89b49413))) (q (q (w 0x283607481ab13b9 0x26d40ce85030f31 0x151441587d513de 0x282e302882b1416) (w 0x11842e8871f0afd 0x1c4c37c471f8b2e 0x27d607a89f48df3 0xf842a2881b0faa)) (q (w 0x3cc0438190941f 0x1f540a481ef0cde 0xbcc160881d0a8a 0x7be30485f5141e) (w 0x2846418882512d2 0xd6c509c6550ee1 0x282c508435b8c76 0x209c41183f51412))))))) (q (q (q (q (q (q (w 0xfd42684a09905a 0x28262908a089417 0x7be41881ef1045 0x20b42d985f10c0a) (w 0x17c43028969104e 0x1492508c8250b66 0x282c5088429129e 0x1fc42f885f7096e)) (q (w 0x1f524a7ca090b66 0x1b143514a098332 0x18ec17f87710d47 0x2846074831d0d8b) (w 0x2856268802d09a9 0x136250bc1ab1399 0xc741ec881b0212 0x1e6441887390e3e))) (q (q (w 0x136c27d84f91046 0x283c411471f942a 0x39c4fc4739905a 0x26d428187990faa) (w 0x1ce416081ef1056 0x157c38f88250bea 0x20b44a786090be2 0x26d44b441ef8b86)) (q (w 0x1c7c41581ef09b6 0x253c30485f10abe 0x1484413882d0b86 0x7bc2d98a0483df) (w 0xb06351830283df 0x282a0f7ca0703dd 0x29c3be471f942a 0x1d404b819304f6)))) (q (q (q (w 0x1ce619b862a812f 0x233a3bec4610ba9 0x17241eb48e191c2 0x7be41581ef129f) (w 0x1f524fcc4db0aad 0x12cc4da4a078342 0x20ac2e483d70962 0x1db431d4a0b83de)) (q (w 0x283e39d873d0edb 0x14ec41184610ba2 0x282c41885970b86 0x25c2294a0b905a) (w 0x1cdc372855d0baa 0x1bd43b387590e16 0x118429e84c50de6 0x1bce07a818a812f))) (q (q (w 0x282c413848d129d 0x15fa37ac82b03de 0x8643154a0b8b2e 0x163250cc5a90b1a) (w 0x17ca50dc5a903f2 0x18ca50ec6070572 0x180c1eb84b113ae 0x1b2c1e549d78b92)) (q (w 0x20ac4eb81ee8d97 0x23642ab49d78fe2 0x20ac4a748d988c2 0x163401783f2943f) (w 0x1bdc2624a218b16 0x164c39d83d90e7a 0x16542d8821d0ba2 0x25a441184611442))))) (q (q (q (q (w 0x20ac50f8489104a 0x15940f784730b86 0x1cee29d89d70dea 0x1cf62c588e30b25) (w 0x10fc22180971045 0x1234412896907ae 0x170c39d88270926 0x1cf41ec81ef08e6)) (q (w 0x20ac37a856513ae 0x7be301862e812f 0x3fc37ac9f30fa9 0x7ba39dc7f10026) (w 0x108c29048e3812e 0x27ce10e85ae93af 0x142a50fc1490a35 0x288e26884d9020a))) (q (q (w 0x17c2367c6cf0795 0x233c2bf85f90abe 0x1d9c3ac87550e42 0x18ec2cb87650ed6) (w 0x233a390c53b105a 0x136c32b8755131e 0x20c404b853b0e3e 0x1c823acc82d11c6)) (q (w 0x20b44b4882307c2 0x275c41288271062 0xf5c4eb88270eb2 0x171a390c8e31056) (w 0x27ec40e4759849a 0x18a23b2c1490276 0x1c4c38147678a06 0x1c4e509863a8e07)))) (q (q (q (w 0x1c823b5c0f505fd 0x1c8c41647218c12 0x27ee470882c8e47 0xd5a509c0d70975) (w 0x25c31747138e26 0x10aa390c721144b 0x289e2dd85b900be 0x207c4c28327126d)) (q (w 0x261607a881a926f 0x273e31d89cf0a31 0x902514c3e11161 0x18621b0c36104a6) (w 0x20c451089690b2a 0x17c1b086349457 0x254c2b285f70b72 0xd863f880970e42))) (q (q (w 0xed2390c07b0319 0x72416647f1862e 0x8060e28200859b 0x1842103c1c5040d) (w 0x72416546118aee 0x9060e382408597 0xb3a102c1c50409 0x72416442cf8392)) (q (w 0xb1e0e482c68593 0x16ba2d6c5730b59 0x15cc2d845af8ae6 0x23960e488e48b63) (w 0x265a516c3a51159 0x6fc11849978aee 0x17fe2b785fe8463 0x10821f4c3c107d1)))))) (q (q (q (q (q (w 0xf0c20f44218786 0x8ce0df8232883f 0x18022d2c56b0b49 0x70415a46018ade) (w 0xace0e082b2856b 0x120a242c3c50909 0x6f40f94483878a 0x7c60de81f083e7)) (q (w 0xf921f3c3c107cd 0x70c2b043e58782 0x158e0e185628ac3 0x25724afc0ff12bd) (w 0x151c460495d80de 0xcae40b832a9183 0x27724f1c3c313c5 0xf0c4e849dd8a7a))) (q (q (w 0x279e29f89e693a3 0x247a23ac3c508e9 0x1394506491f8a76 0x19263248004941b) (w 0x12325c64b0009 0x190c00246418c82 0x1632280048c87 0x74a322c67303a5)) (q (w 0x19dc0e946738cea 0x19de33c81d28ceb 0xf2a0e9c67b03a5 0x1b341e546798d92) (w 0x18ee3b8863a8797 0x1b4a33dc75f0e2d 0x1d7c32e46c98ebe 0x19fe3af867e8cbb)))) (q (q (q (w 0x1902343c75f0d0d 0x1d8433946418ec2 0x19e63b086788ce7 0x19d2321c7530c85) (w 0x1d4c36546758ea6 0x1b3639a87188d97 0x19da002c7350009 0x1cd41e546778e6a)) (q (w 0x198e38486628797 0x1b5a338c7090ce1 0x1c2436f46d38e12 0x1b7e38486ee8daf) (w 0x1b3a324c7090c91 0x1ae432d46cf8e12 0x1a1635c86848cb7 0x192a35bc6b90d6d))) (q (q (w 0x714009464b8d72 0x7660ec8012838b 0x4a0e5c1cb0025 0x71c00941bb8376) (w 0x7260e48012838f 0x4a0ebc1d70025 0x1f4c00946b99016 0x1c2640880128ddf)) (q (w 0x4a38bc8150025 0x206400947198f6a 0x4e3bd80128e6b 0x78a005c00b03c5) (w 0x440f1400f801e 0x78e1e385608023 0x78a2b0c3c70ac5 0x15a42b041e38ad2))))) (q (q (q (q (w 0x158e2a586f28ac3 0x27d2379c05b12cd 0x7fc16347538a96 0xc1618288e48ebf) (w 0x722010c0210405 0xec23b0c00f0016 0x195c35d477186e2 0x1ed650785d48ef7)) (q (w 0x1a623e9c6510ba9 0x24c4264480b8c92 0x12cc2fb461d8c3a 0xf6439e48118be6) (w 0xf8c1ed86c6902b 0x24c6066849c9033 0xed23e9c7d30765 0x231c30f49678ef6))) (q (q (w 0x192c37848c7876a 0x44005894693eb 0xe644c24a2f801e 0xfc44a349859222) (w 0x28ce08284d49463 0x4cc51ac4730a49 0x23c4336818a946f 0x1876074861c9473)) (q (w 0x20ac19e8343145d 0x1dee3bd83b09477 0x1b9a51ec3850c65 0x207c1878937064e) (w 0x24de39e882c8dcf 0x132251fc0dd09ad 0x11428e4a4181d2 0xc7430e4a4388a2)))) (q (q (q (w 0xf8c1ed89d08c3b 0x291e2fc85e0948b 0x30c4a34a498abe 0x24da525c4d5142a) (w 0x24de41583d907c2 0x1494061805d128d 0x121c26a8a150a42 0x172c1738a2e949b)) (q (w 0x271c314862f0c66 0xf9a527c82b0c1a 0x149a528c64b0db2 0x18343174a538266) (w 0x295e20c852094ab 0x1ba4266844f08e6 0x296649188f1125a 0x175a52dc47309a9))) (q (q (w 0x184252ec3b50ca2 0x2f406c4a5f85da 0x136206cc18102fa 0x297c31a4a618052) (w 0x18245124a5f8c5e 0x20bc512c82b07ae 0x23142b28a2a94c7 0xfa2515c82f1246)) (q (w 0x6c33c8a658daa 0x186445884510b42 0x248c47888c50dd2 0x109c5184a6788c2) (w 0x159424b85b90e7a 0x27ec515809706c2 0x298c41788311056 0x28c62e4862e9457)))))))) (q (q (q (q (q (q (q (w 0x28c23b2c7650fa9 0x28ae5318a2b0bf2 0x27f41c982410b75 0x18bc31a87b70bd2) (w 0x20ac5174a638a62 0x29a60d38926945f 0x298c2f484270b71 0x27f431a4a638c5e)) (q (w 0x20b42b2893693fb 0xd8423984c507c2 0x2744521864a926f 0x1c6c0f185e70162) (w 0x14bc29686cf0da2 0x155c1f083db07c6 0x1ba448b84c50992 0x23c449687450e02))) (q (q (w 0x20a423089230ed2 0x11ec41187ef1042 0x155a535c8251487 0x245c2628517088e) (w 0x1da4478892d0e02 0x6c1f444479246 0x29be22888b114db 0x9141ac4a7188c2)) (q (w 0x18cc0e9881d06d6 0x20a42fc85fd13fe 0x143c2f049ff8fde 0x29c428981e313fe) (w 0x19e436786d50e36 0x17542cb85a30b42 0x14bc41088290ba2 0x18ec32a84610a5a)))) (q (q (q (w 0x23c437489230e8a 0x1b9a4ffc6570e6e 0x18d425c88d7071e 0x170c3178a5f131e) (w 0x12f441885d913fe 0x29ac41185310f6e 0x1d963b2863094d7 0x29ae4118a6b11b1)) (q (w 0x28aa223c47b088d 0x207a515c82714d6 0xdac1c786e70762 0x18bc52f86350972) (w 0x12e629887b71062 0x1b0c25c85c313fd 0x154441885d90c76 0x12e641884e312d2))) (q (q (w 0x11400d864b0db1 0x22c42288a710902 0x1b9e23085170a36 0x21c229801f0321) (w 0x120428a89d10faa 0x1b3c38d81e30bc2 0x18542cb86e70836 0x1fbc41088290ba2)) (q (w 0x239c27584e309e2 0x1c0449187450c76 0x1cdc47886e90ed2 0x18d2240c4610cae) (w 0x1edc40f86e7871e 0x29ae3ea81990342 0x11842ad84810b86 0x29c641188f1122e))))) (q (q (q (q (w 0x29c2539c55f0bcd 0x20c441388230972 0x245c535855a94e3 0x118404b8a6b91e2) (w 0x29d6538882f1046 0x20bc5128a6306c1 0x284a531c82f012e 0x29d2509c6090912)) (q (w 0x209c5158a7114c6 0x298e26d88d89457 0x20c426d8a4313fd 0x12dc52f4a439046) (w 0x290c2e18a718c5e 0x25c4174a438bb2 0xd64115895294eb 0x18ec53386550a26))) (q (q (w 0x14b429788211052 0x17e41b589fb0af2 0x27f43178635103a 0xf4c28384bd14ea) (w 0x298c521882f144a 0x28ac26d88231062 0x1b5453649fb904e 0x153c33c8451089e)) (q (w 0x6ac3cc4a2589e2 0x11ec2878a249457 0x17f419085e111ae 0x1b3c38d81d303c6) (w 0x165c2d185a10512 0x1ba423085d10baa 0x2594491874511e2 0x290e296852f0eda)))) (q (q (q (w 0x27ea531c8cd0fa9 0x22b447e4a678a1a 0x1e640d981b1103e 0x157429884f50f6e) (w 0x1342536c1930ab6 0xfac2f08a7588e6 0x165c30a882d03c6 0x1c6c455824d0bae)) (q (w 0x20a436586cf0e5e 0x93626d83f71042 0x22c428b83d914e9 0x136c230824d0836) (w 0x1ba4418896909d6 0x299c49187450e06 0x23c448b865714da 0x259446c848108c2))) (q (q (w 0x12e2126c8310eda 0x195c478891714da 0x136c126883108c2 0x13244c2881e8903) (w 0x170c4ff8a4308f6 0xf3c37c85d914be 0x23c448b8a6d14ce 0x120412684610cae)) (q (w 0x20a441087ef1062 0x1206531881e849b 0x135c26880c70941 0x27fe1e783eb0973) (w 0x162a521c4730a31 0x299e2b28a6387d6 0x17442ca8597105a 0x118453ac76d12ca)))))) (q (q (q (q (q (w 0x146253bc5c3012e 0x134423985e90eca 0x157c2b2872307b2 0xf3451387690e02) (w 0x195c48b8a6d13f6 0x118426d850d11e2 0x934417896914ee 0xf3451347659062)) (q (w 0x23d61f888f494ef 0x25a3b2c76511b1 0x29d62e1854f14ea 0xaca53cc5650b71) (w 0x9141ac83550296 0xecc190831903a6 0x18ec36186550762 0x207440f8a2f0412))) (q (q (w 0xdac1c9838f0722 0x1fbc53a863513fa 0x25a42a885310f6e 0x1a5c367824d105e) (w 0x20a441884f10796 0x1d94296852f1042 0x165453380968d2f 0x25e41685c30ba2)) (q (w 0x10641e688151161 0x25c2b285b9144e 0x1184286882b105a 0x187c16d85fe812f) (w 0x25c2cb88cf102b 0x27ec1fb83cb0e9a 0x1ba448b896514da 0x23c43b68657118a)))) (q (q (q (w 0x208441484611246 0x14b4297850d1062 0x1a5c126882f0eca 0x27ee24485f0812f) (w 0x27ea533c1f90b21 0x205430c49fb8c12 0x29b61c783be902b 0x143e262850f1161)) (q (w 0xf8441788c91059 0xf2c3a688150b2a 0x1ba428783d907b6 0x248c478892d118a) (w 0x14b429788211052 0x1d944188097104a 0x135a04bc697049a 0xfac2c8424d820a))) (q (q (w 0x1d9630585f28d2f 0x10c42274a758572 0x5c3254a7b8866 0x29f6229844f0092) (w 0xf6c26284cb08fe 0x14dc38287070d96 0x2a060c387d494ff 0x2cc2428a7d0de1)) (q (w 0x149a541c4c50996 0x2a1e0ab8a858852 0x9ec1d68a6d103d 0x2a2e21b8a898baa) (w 0xc3c50487b714fe 0x11843f788211052 0x282453f4a8d8326 0x29fe3f788211052))))) (q (q (q (q (w 0x172c547c391145d 0x7e42fc898f0c66 0x177417f881b0b22 0x11441ec8a810992) (w 0x14d42188a7b0f6e 0x235c30f859514fe 0x24b431d86a3151a 0x25943748923118a)) (q (w 0x23c448b855d0eda 0x4bc3cc45dd88c2 0x187c06e8111061e 0x165420a84110992) (w 0x24dc4ed858b08e6 0x20bc541856507b2 0x24b43f788210bba 0x64c3748923118a))) (q (q (w 0x118447889170aba 0x25c418882512d2 0x1b2c38285368bbb 0x17762ee882c8e0b) (w 0x1c8c26285db1505 0x17742bc83e1119e 0x25c41887ef1042 0x24b42308969104a)) (q (w 0x23c43748923118a 0x13244c284808bb7 0x24b448b85db094e 0x25a4230892311e2) (w 0x2e42414481904a 0x292a05cc5e30bc2 0x149421484231196 0x251a2edc82b0a42)))) (q (q (q (w 0x1484293849502ae 0x1c8e1c3800e8bbb 0x114c22780490841 0x261621e80a2926f) (w 0x28243db8a8b0e09 0x235c30c830f0b42 0x248c46288211052 0x15740c9876d12ca)) (q (w 0x29ba4edc8f1122e 0xa240e985970da6 0x1c141c78431103e 0x168c2d08a090f6e) (w 0x18cc2e185d10baa 0x276c2fc85fd131e 0x1ba43f788211052 0x11842ae876d12ca))) (q (q (w 0x2a22369c8f1122e 0x297c3db830f0b86 0x1b4c25185331302 0x1764230855d0326) (w 0x231424084bd1062 0x259447889171246 0x1bd2369c0970eda 0x136437ac73b0206)) (q (w 0x11842ae844f07b2 0x1484292841900ba 0x245c369882f0926 0x209c24088f10dd2) (w 0xfac4e146d3812e 0x108c21483d7128e 0x12544a3473b9056 0x108c41585db1386))))))) (q (q (q (q (q (q (w 0x41f449db8852 0x1b5436e8421126e 0x13c433c86cb144a 0x1772000c54f09d6) (w 0x29ec3db83d91386 0x1cec000842d0a6a 0x20a441585db092a 0x13d43cc84bd1042)) (q (w 0x209c26d882d149a 0x20c436988f10dd2 0x1d62000c0970902 0x12062e885d7086e) (w 0x208441485dd8b2e 0xf6426b46cb9062 0x259436580008dbb 0x153c27584f10eda))) (q (q (w 0x1caa000c8310da6 0x446c46cb8c9a 0xf5c2ca8a628da7 0x16e42e185c90ba2) (w 0x17442e18a5e8eb3 0x1d642af85e10c2a 0x11cc24a84870e76 0x13d43cc882b0bb6)) (q (w 0x176e4b4882f1062 0x10a445886f50db9 0x17442e185b90832 0x176c41685670b2e) (w 0x25c413896909b6 0x248c3a288310da6 0x156c3b689650dd2 0x118400088f1122e)))) (q (q (q (w 0xf6452b88b08bb7 0x55c4d5473b89a2 0x22c40cc84190f6e 0x134437a83d90faa) (w 0x156c2ed849309aa 0x118447886e9122e 0x209c4b484db0002 0x2a12000c6d3012e)) (q (w 0x101c2c6409782ba 0xd7c31a45db8b26 0x1b4e1b88a6886bf 0x62a4b4c3f109ad) (w 0xaf42f949ab91a6 0x1aec1da4a098c16 0x149c065849e944b 0x10ac006849c9497))) (q (q (w 0x295e1f084c4949b 0x1494534c4730bc9 0x29fe20c852694df 0x4bc09880bb01b5) (w 0x19d434482308177 0x24dc36d894881b7 0x13841f084311503 0x2a0e25584611452)) (q (w 0x23c2544c2b10bc9 0xbc10046538ca6 0x1e62545c58d0b16 0x13f426b4a8d868a) (w 0xc1c5454a9187d6 0xc1e2c68a190c56 0x148450cc42307ad 0x26f420284cf09f2))))) (q (q (q (q (w 0x162c2c6802f060e 0xc1e1878626805f 0x2a4e23f80ed0999 0x2a5627e84f907ad) (w 0x61c2ae8a830ab5 0x246c1f08a5908a6 0x118447889170eda 0x2a0e02d824094b3)) (q (w 0x25a2531c5a714c5 0x125426841098212 0x10a41eb894707d6 0x28824a3c82b0846) (w 0xf5a54bc58b080a 0x2a0a54cc5050a06 0x2924312436786ce 0xf5c25f85a7005e))) (q (q (w 0xbe20c8423089e 0x18aa524ca4b0a41 0x169c40f819d151a 0xbc1eb88cd0aba) (w 0x20ac4128a490846 0xac2c8402f905e 0xf5c4b483f10b4e 0x251e4158423128e)) (q (w 0x25ac525c2e7145d 0x17e43198629138e 0x251c3ac855f0bc2 0x20ac017873b08e6) (w 0xbe2308a4f105e 0x1cee2e5896b0c69 0x18ac3078347145d 0x1e6424085950c4a)))) (q (q (q (w 0x157425584e509c2 0x1d6641088290ab6 0x246c4b28917005d 0x248c3b688f10e8a) (w 0x253c31a402f8002 0x1e641c785050a06 0x207c0cc819d0f6e 0x23c448b88cd0aba)) (q (w 0x136c000882b08c2 0x1892017c02f128f 0x12042ca857b148e 0x1bd42ae855b09da) (w 0x134426b879908e6 0x113c1ec83dd13b6 0x208441484190852 0xd9c2e046f588c2))) (q (q (w 0x209437a85270e76 0x1d14410882914b2 0x1db44b2891b1246 0x441388f1122e) (w 0x1bd61a2862a86cf 0x20b42b3894706cd 0x209c3ea882f005e 0xd9e0a98524805f)) (q (w 0x1b9a413c9bb0761 0xcc431346e78b86 0x108c4f2496b8c1e 0x172c1c186349377) (w 0x183c1bf863293b7 0x1e64506881a93cb 0x28ec1a38337103e 0x17241af4a0d945e)))))) (q (q (q (q (q (w 0x192c370435f9382 0x114c49b8081010e 0x178249bc3e11526 0x162a52cc9230e8a) (w 0x29f42664a838b2a 0x2d44e883e308c2 0x1fbc2bc81e30bce 0x1b3c38d86d108f6)) (q (w 0x2a3641088290836 0x2a6e2e583930c69 0x1c6c31281e3148d 0xf6c24086cf0b2a) (w 0x2a6c3ac85510a1e 0x14bc29685310f6e 0x11ec2bc88211052 0x1374546450f88c2))) (q (q (w 0x111c28c851709c2 0x1be438187450a1e 0x248c38587370dd2 0x423d865711e2) (w 0x2a3a223c82f005e 0x209a287c633138e 0x195c1eb86bb0b92 0x1e642c881ab07d6)) (q (w 0x28ec1a38219103e 0x28bc2d4862b061e 0x1edc54d850f0c1e 0x145e4158531149e) (w 0xf5c2ca860d0c49 0x29ac2e185c90ba2 0x1cdc286882b13fe 0x111c41285170cae)))) (q (q (q (w 0x111e2308001005e 0x18ac4b58337145d 0x170c2e585d10b2a 0x1ce62d487388a2f) (w 0x74c16a898b0bc5 0x207c0d582890762 0xc3c1a383430f32 0x206c36785950c56)) (q (w 0x145c39f85d50ba2 0x1fbc41088290b86 0x8c41ac42098412 0x1cb420e85130d0e) (w 0x17441ee88ab1162 0xa2431585950902 0x20a41d883b3061e 0x1184296852f1042))) (q (q (w 0x120601d812e883b 0x281c20e4517868e 0x20741b5838f103e 0x118410489fd0c6a) (w 0x143c2fc860f145e 0x14b429887b71536 0x1cdc35d80010a5e 0x193c47886e90cae)) (q (w 0x1da435689230e8a 0x111c416882f005e 0x207c1a38a2a805f 0x18ac3078a3b145e) (w 0x172c2e885950c4a 0x118453542098b86 0x1184385855b0412 0x432b8737005e))))) (q (q (q (q (w 0x82620c85be805f 0xbe3ea8947005d 0x10763b7847b14ad 0x101454b84cf06c1) (w 0x18c21b0c8c90aca 0x3940c544478b86 0x16fe21d85208a1f 0x20ac54a85c903dd)) (q (w 0x28323acc02f0002 0x7bc31985cb05ce 0x189c1b0882d07c2 0x2094471841108c2) (w 0xbc00086030eb2 0x1d6603480a086c3 0x7bc319825f1495 0xd8430189c70c52))) (q (q (w 0x17ca000c001005e 0x16ba017c5f11262 0x95c12043618446 0xf3c30689b48edf) (w 0x179c16b86008f6f 0x172c31842d78bc2 0x206e2728a408fdf 0xf9a40eca5507ad)) (q (w 0xf9e26484c5003e 0x1b52410c0d3019d 0xa2c32648278cf2 0x7a42c048298512) (w 0x3d40c7459f8b3e 0xf341e985069057 0x20b607a88c08a0f 0x179a471c2e1058d)))) (q (q (q (w 0x1b3c3a749318546 0x251e388855c8e9f 0xd9a4c5c1ff0b21 0x12c425049b58932) (w 0x162c208873c93fb 0x16a41a3862a940f 0x16a419b8626941b 0x187c2e783b49457)) (q (w 0x245c46286bb0aba 0x173e47889230cae 0x1322388c7110bad 0x11ec2624a2f88f6) (w 0x29061c381769477 0x18a2000c0011045 0x182c31848238c1e 0x292e32a8358948f))) (q (q (w 0x16c2527c3430c55 0x1c252ac4110446 0x4fc28c4a57887a 0x2a362b2873c94d7) (w 0x31e01580c70389 0x2a3e32286870465 0x211a54bc1a10fad 0x15942e04a9d864e)) (q (w 0x5040a2864a953f 0x9f414086449543 0x50c0a3864884fb 0x1b4e29886d29547) (w 0x2a961b6831f0761 0x2104008800f0fe9 0x2aa6192864c954f 0x17c2553c00b154d))))))))) (q (q (q (q (q (q (q (q (w 0x1594555c4b70962 0x2abe258849c955b 0x278a558c2e10c65 0x32c29049e38092) (w 0x1d3c40a4ab38a4e 0x20564208aa68e9f 0x231a553c19d0fad 0x160a463c2850b2e)) (q (w 0x60245bc61f116e 0x18d205ec17d017a 0x20e255ac25904ba 0x10441eb4ab788c2) (w 0xcec1a088149573 0x4ec2a3818c9577 0x6960d287b0957b 0xc0255fc5c30ba9))) (q (q (w 0x17e418785e112e6 0x135a560c6250c56 0x9ca561c4d1018e 0x1d8c1d946958d2a) (w 0x2b164fe84d68ec7 0xb1a563c0c50391 0x2b262fb85f105ca 0x136426a840507e9)) (q (w 0x2b3624985f69597 0x124c2f882e50bed 0x2b46123897c959f 0x124c56782c70bed) (w 0x164c10e8200959f 0x1dbc2dc4ad38b16 0xfac1eb476f8b82 0x2b5e15685e495ab)))) (q (q (q (w 0xf92343c6870c89 0x1792413c3c1104e 0x24ec1374ad98e86 0x2b7615682fc95b7) (w 0x25f23f8c2850fe1 0x135a1e3c3c70ad2 0x78a56fc411080e 0x136c36e4ae183da)) (q (w 0x9c01485928dbb 0x2b962ca85d295c7 0xf5a573c3eb09ad 0x1a040f94ae9938a) (w 0x172c3b04aeb8c82 0xb7c2b983650b76 0x18a44e3862511ca 0x17cc1ae863295db))) (q (q (w 0x2ae43134aef8c06 0x2bbc16388e503c2 0x17cc2f880cd15da 0xe0c31841e18c06) (w 0xb7c2b987610b96 0x18a44e3862511ca 0x239455581e091cb 0x17cc2f880cd1462)) (q (w 0x10ec2e041e18c06 0x22c3bb48e58b76 0x1e43c2407d80fa 0x2518c07d0fbe) (w 0x11942eb48bb9176 0x2ae604589609557 0x1e0a576c0f50991 0x1f82577c7db033e))))) (q (q (q (q (w 0x4e43e04af18116 0x1142579c84b0fbe 0xa1442e4af588c2 0x17442e9846115ef) (w 0x217404587da95f3 0x3c005871695f7 0x2c3fc4afd9142 0x3a57fc853001e)) (q (w 0x1f9c0054b018fce 0x2c0c58086ee9607 0x2bfe0088afe9603 0x2c063f380111601) (w 0x2c00780110ff9 0x176c1f94b0390ca 0x2c1e2b28592960b 0x2c2643383e110bd))) (q (q (w 0x16ea585c5650b19 0x2aa586c2350b96 0x13d43d2406d80da 0x14c43dd4b0f9136) (w 0x2c4e24b8aca9623 0x1ca58ac6030c61 0x2c5e05080a90882 0x11be23783cd08e1)) (q (w 0x174a238c4610ab5 0x2c6e1428b198b2e 0x113a58ec03d0251 0x57a227c4c5127a) (w 0x24f6290852500ba 0xfd258fc1590a49 0x2c8625084b90012 0x1dda591c3910c65)))) (q (q (q (w 0x10144644b25835a 0x246c4584b278822 0x1f8c20c85450eda 0x15942e489bb14f2) (w 0x2cae2d4858c9653 0x76c11a85b11515 0x1434594842a965b 0x1f8a594c7df07b2)) (q (w 0x2ca602f8b290a4a 0x2ca2597c2530c69 0x902594c0cd0192 0xb1c2d881db0742) (w 0x10ac1e9802f0c16 0x1bbc1f783f11442 0x2cc62b2805f1652 0xf5c502c48d1409))) (q (q (w 0xfbc59884231667 0x15943f38b290dde 0x12721b2c36500be 0x1bba24ec3f30012) (w 0x1272594c3f1092e 0x1bba24ec3d70846 0xf341f78a270932 0x17dc4088b29093a)) (q (w 0x1f9c2db805f06ca 0x10a437743658aca 0x16de526849d8932 0x22b422a891d04e5) (w 0xb1c052839700fa 0x1064006898d00a6 0x1bbc0648524858f 0x7d43ea82c70856)))))) (q (q (q (q (q (w 0x172c580821703f2 0x16dc2f885f705ca 0x10242ed816303ca 0xf3c20183eb07de) (w 0x23942dd87df07b2 0x2ccc163c56506ca 0x15943f3836511ca 0x1c4fd83f28b6f)) (q (w 0xb1c1eb85b70856 0x15943f3836511ca 0x253c2b289fa858f 0xd961638a790fce) (w 0x174422f845b0e9d 0x1bdc49789650eaa 0x4b43c984e9098a 0x17c41128473096a))) (q (q (w 0x128c55686090b62 0x1654011802d129e 0xd943f08a2107e6 0x1f743f387e30a8a) (w 0xf642b285d90fca 0x29e42e187ed0fbe 0x28144a74365858e 0x15941638a790fce)) (q (w 0x9ec052436586ca 0x128e13a826f1462 0x1ddc03e846308a5 0x29d4545407d814a) (w 0x1ba403e82171602 0x1443ea84a30d26 0x1f7c1ec898d047a 0x17041158a7904ae)))) (q (q (q (w 0x10242038403058e 0x176c0f283eb02c6 0x14a2028c56506ca 0x1f624c85f70192) (w 0x4b43c984e90c39 0x17dc23980c70182 0x7d43eb876f058a 0x182c580821903f2)) (q (w 0x15942e08a7904ae 0x1bbc03e802f0bf2 0x176c3f0816300a2 0x10141f583ef0812) (w 0x1fb41638365079e 0xae40f040518aca 0x241c4a9407d8be6 0xae450d8b010b96))) (q (q (w 0x159430181e10be6 0x2c02028c051018f 0x8f411d8ad314ea 0x15942c9821d000e) (w 0x90210cc0511192 0x33415e86ef03fa 0xaf630585f10be6 0x164c10e82571602)) (q (w 0x86402888c90aca 0x164c0ef82bc858f 0xaf610c80510aca 0x2b4a1b2c75f0ddd) (w 0x164c1b280090586 0xb1c53b85b086cb 0x17dc24c85f30c06 0x8e410c823506ca))))) (q (q (q (q (w 0x164c10e82bd1602 0xb1e02888c90aca 0x1a3439b8aab0fbd 0x2943bb828704de) (w 0x103420a86ef15c6 0x17cc30185b1058e 0x8d411c87d506ca 0xaf4580825104aa)) (q (w 0x7942ca822b0432 0x23242b28593043a 0x1d442ff421980a2 0x186c13f864d09de) (w 0x1d542e989030c3e 0xbf4350869b12ca 0xac0968793063a 0x1f943e8826515a6))) (q (q (w 0x9563eb859303ca 0x9ec23280a50eed 0x195c39b85d30ba2 0x14c3f187df0a8a) (w 0x7f4377849d131a 0xb7c17182550faa 0x17c42f982a30572 0x103420a82d10c16)) (q (w 0x1fb42d88a071602 0x17643f380c70b96 0x23242c9821d0b2a 0x16ec2e185c100a2) (w 0x2c02063c5650432 0x87415f81fd8b96 0x16ec02888c90b26 0x31e06385650432)))) (q (q (q (w 0x31c2f9860b03f9 0x164c10e82190b76 0x1462b280511192 0x135a063c05d02c9) (w 0x18ac3f641fd8616 0x8761c986388433 0x1eba12ac40d0b61 0x1e8a15cc4e309ca)) (q (w 0x13d43c942bd89ea 0x17b406682cc858f 0xaf444842df85ca 0x139443c42b98572) (w 0x101c38f42bd8f42 0xe1c580436589a2 0xa9436243ef8716 0x110c03844638626))) (q (q (w 0xd0c19e8b0080e3 0x14602887ea8887 0xa343da44658fd2 0x6560ca850e893b) (w 0x2c92251c409007d 0x26942ea44e98342 0x13be23086570e6e 0x20e2287c60b1645)) (q (w 0x14a613d86af09de 0x18d22dbc08b1071 0x269c1eb45ed8b92 0x187621f86348be3) (w 0xbc2349c0d50261 0xee429442f18bf2 0x18cc21f89ae8773 0x295a294c40b0c6a))))))) (q (q (q (q (q (q (w 0xe641dc46a180a6 0x1bde2b989f28773 0x2bba199c3331575 0x151c50f44e989d2) (w 0x1d7e00887608e3f 0x28ba3b0c54b15d9 0x13ec50947b58a86 0x1c862a687208fab)) (q (w 0x2a4a2a3c54711f1 0x152c41547dd8a96 0x20ae2a088f08a97 0x1eda1e3c1c3078d) (w 0x151420e43d587aa 0x113e2a4844e883b 0x13ba2a2c54d126d 0x14f440d44ef8a7e))) (q (q (w 0x1ede2a18a3a8a7b 0x11c240dc53f15e9 0x14ec36944718a7e 0x236629f88d88da7) (w 0x2bfa47cc371117d 0x94530485390a6 0x241e12789209207 0x158248ec3e10b05)) (q (w 0xfd426b49378e3a 0x26be1f087de929f 0x27ce2c685db0b61 0xca633986a50651) (w 0x16ec2dc805f0481 0x1a9636585a480bf 0x1fb21efc3df08e9 0x11d62ca85970c4e)))) (q (q (q (w 0x1b2e45285971151 0x1352502cb050b25 0x10540204a078966 0x287e23d85e09427) (w 0x72a517c1b50f61 0x15c4005800f0022 0x71600881c48ae3 0x1aca51dc07b1071)) (q (w 0x124c50a4a4d8cee 0x4dc09a864a94af 0x4de071864a826b 0x28ca530c1590a4d) (w 0x20a43684a3388e6 0x2a4e202850a94ef 0x1bba555c2870eed 0xd0c3134abb8186))) (q (q (w 0x2bbe15682fe95db 0x189c576833d0ae1 0xcc419b857095db 0x3c008879695eb) (w 0x1e5e3d4800b0f52 0x71a4eac9d50c65 0x200257fc0110016 0x21fc008800f0016)) (q (w 0x22040f6883890ff 0x2c9609c87c4960b 0x2c92594c6030c4d 0x3943d14b258292) (w 0x5243d84b3181ea 0x39c41d4b33827e 0x2bf2598cb310f36 0x2b6c31d4afd8022))))) (q (q (q (q (w 0x2cd6249852495b7 0x2cde1f0808b08a9 0x2b4259cc0f50601 0x2cee139826f008e) (w 0x64c17e830f077d 0xd44491818d0c9e 0x4e40ca4b3d86d6 0x2cfe45585d2832b)) (q (w 0xec25a0c2850765 0xc0a0cdc3170336 0x2d160578b438556 0x15bc10682db03a5) (w 0x3fc08181c6968f 0x293e2d48a4e9693 0x1c19f83310215 0x11ec56b4b4b801a))) (q (q (w 0x58c09c871295af 0x15cc3124b4d8fc2 0x88414d45738aee 0x259a2bbc0a70146) (w 0xf8422949678632 0x2d462308878969f 0x6843f04b538baa 0x2d5e357865696ab)) (q (w 0x9bc13980470465 0x27b627889ec96b3 0x9bc138801903e5 0x2d6e00e81f083e7) (w 0x119c5aec2491155 0x2aa25afc5d70ba6 0xecc477836f06da 0xc4c3264aa9850a)))) (q (q (q (w 0x2bc443c4b618636 0x21e25b1c27115e3 0x10a44894b659036 0x2d9620c8b6496cf) (w 0xf5a5a9c5c316a5 0x19fc0f94b698bb6 0x2d740f94b6b8c8a 0x1b4436786850e62)) (q (w 0x168c2d084eb086e 0x175c2ea855d0ab6 0x1afc3608965122e 0x1a1624c899e83e7) (w 0x267e322867f03e1 0xfca2e3c4370b8d 0x164e2ed859315c6 0x18f24cdc99b0905))) (q (q (w 0x7d45954ae3828a 0x292e525863a9657 0x2db62a081a10ef5 0x1b1435d81830761) (w 0x28e25b7c6570e26 0x1c4a5b8c71305ee 0x1f8444388f70292 0x181c19e862891ef)) (q (w 0x2dd6078863c96e7 0x2dde1c883931009 0x25fa5bcc6030c65 0x172454c497f8bf2) (w 0x176a5bec9c716f7 0x2dfe44681f50aca 0x1d6c4b28b510ba1 0xf5c5bf85970c36)))))) (q (q (q (q (q (w 0x1d6e2e1888b0b92 0x20125bfc46714ed 0x224449f875b0b96 0x17e430186090c16) (w 0x2242305c6330c6a 0x1d6e2fc86031306 0x180c44882b911ad 0x1b125c0c6af0bf2)) (q (w 0x16cc2f94b83869e 0x149c4434b858c5e 0x1dea5c3c1330292 0x2e2e1b58b898d5e) (w 0x2dec0f74b8d90be 0xc3c49f86030c52 0x182e305888b171a 0x62c5c3875b1709))) (q (q (w 0x1aec35e8667118a 0x2e0431946bd8d5e 0x2cc435e819b06d6 0x1f8441d87a3062e) (w 0x66e42f860b109a 0x22fa305c53114d5 0x9ec42f86bd8d5e 0x2dee25486008eb7)) (q (w 0x18f25c0c67f0c89 0xd6c07580f1008e 0x2e160a488c10a8e 0xa4c3c3846b0939) (w 0x18d42e1825d100a 0x259c44886330c1e 0xdac13d883b0d5e 0x2a6224ec75b10be)))) (q (q (q (w 0x24fc5c386290876 0x222c5b78713061e 0x20ec44782ad10be 0x4cc537443b8c5e) (w 0x23dc3b487130e86 0xab43f0843b0bf2 0x1abc426883b111e 0x9e40f282fc8877)) (q (w 0x191403a822b062a 0x5245c2854706b6 0x18ec35188f10cda 0x79418a8adc8eb7) (w 0x1d40238279078e 0x63407580f10456 0x14940998a3906b6 0x1794239875b110e))) (q (q (w 0x1d0c33686a30bc6 0x21bc3b488f10c76 0x223c15688031112 0xdbc1b686330bf2) (w 0x1abc24e843b06d6 0x1f8442f883b109a 0x94c2dd449d8336 0x223c1568b4c8eb7)) (q (w 0x29be42f83711076 0x2dba5a6c13906ad 0x217c41d884d127e 0x2df45bb4b6f8546) (w 0x2dbc30181ef0c66 0x1f8444586af0876 0x24fc4bc443b893a 0x26ca4bcc13910be))))) (q (q (q (q (w 0x180c0f7863304be 0x10ec3e18a6f12f2 0x213424e82a30fc2 0x18e40d880708877) (w 0x77c172817b02fe 0xb2400680c9017e 0x98403842c9859e 0x2fc0bd817f0362)) (q (w 0xb7c564800d0192 0xb2431986350bd6 0xdac1b887c300e3 0x217c426849d0876) (w 0xab40cd888e84c3 0x66e41d884d0546 0x1b12164c5f914d1 0x1e8c598831702c6))) (q (q (w 0x1f8442f883b04c2 0x217c3f081a10336 0x5360a6835a82c7 0x194a0b1c39b02c5) (w 0xe34402419b8a62 0x10ee2e58b1484c3 0x18f404280f1031d 0x9f43368141028a)) (q (w 0x2db445f882b16e2 0xc445b6449d8342 0x15842c2449d893a 0x19ec32e80f9003e) (w 0x2b7415282ab04fa 0x16160f682fd0602 0x1a8c1558b450e25 0x79c17e45eb8c76)))) (q (q (q (w 0x50457146398636 0x2dd2415c6450cbb 0x15842c0497981d6 0x7ac0f389349367) (w 0x167a534c22d045e 0xaac49a864b126e 0x24de36f84828b3f 0x2224437849d0fc1)) (q (w 0x20ec42f86af1006 0x16042af81e0893b 0x7b430186270b2a 0x29be41d8923135a) (w 0x58c412849d1099 0x2b8e2b281e0893b 0x2dec2f34b45911a 0x1d440f18b6f8bc6))) (q (q (w 0x1914326867b16e3 0x2dde18a831116eb 0x17fa5bdcae3111d 0x13d44c18a17095e) (w 0x193403f87510b0a 0x9bc00b8281126a 0xc0456e834d04ea 0x1a8c46289ad1202)) (q (w 0x7b431d89231276 0x21e22c2c36d06de 0xa0443cc9350106 0xd3413a826f002e) (w 0x222443789010602 0x163250bc36f1006 0x2df62b285f312fe 0x165430f80710571)))))))) (q (q (q (q (q (q (q (w 0xdac2b28b7d0b1a 0x213424e83710f86 0x79449f889110be 0x24ec35188c5142e) (w 0x1614446863b1246 0x217c24e8891127e 0x20ec0b188250d5e 0x21bc4448803109a)) (q (w 0x1924117814c80e3 0x179c2fd80b30906 0x1b7c3b487430bc6 0x191433d81e3029b) (w 0x2b7431c81eb03a6 0xab431d86c50d46 0x21bc2c28071111e 0x209441d88031112))) (q (q (w 0xdb41b786af02c6 0x224442f884d093a 0x26742f24071927e 0x8bc00b86490166) (w 0xe9c0e9826f04e6 0xab456e8303062a 0x24ec3518b79111e 0x7b43b4863b0e86)) (q (w 0x1abc401888910de 0x16161b6836f06d6 0xab41b78b7705f9 0x285e0f38b74927f) (w 0x18ec3a186a3127e 0x2de444782ad0ed2 0x1abc40188890b0a 0x184c1b6836f06d6)))) (q (q (q (w 0x213442f849d00e2 0x1c60b188251076 0x1f8224ec1890fc1 0xe3c2c2c7c30272) (w 0xefc0d985848f87 0xc743d187c30b0b 0x9ec24e8301061e 0x7b41ac826f04ea)) (q (w 0x7e00f895a927f 0x2dde2b085970b01 0x7c1808b610e3a 0x24fc117822d0b3e) (w 0x7b4401888910de 0xc4c00f897c8b3f 0xbf4181822f045a 0x222443783550c72))) (q (q (w 0x167a00fc1ed1006 0x1a8c4d6801f055a 0x248c2f586ad1276 0x7e0f687690c76) (w 0x1612130c38904c1 0x9ec18087c3061e 0xd6413a826f093a 0x7ec24c8b668b0b)) (q (w 0x201428e85db110e 0x23942e5841907ae 0x8ac1a98953153e 0x17e44c187a30b0a) (w 0x17dc2f9881108e6 0x1c0c44582a30eca 0x159449188c511e2 0x1a8c3b486ad1276))))) (q (q (q (q (w 0x161600f888d0c76 0x19142cfc9790fc1 0x8bc11687658626 0xd5431c82fd0606) (w 0x200c444886f0b0a 0x18ec35187690d5a 0xa8c17a8b7c8b0b 0x2b9217ac1e5111a)) (q (w 0x254c3d1c58d0b86 0x1f0e11582670aca 0x16140f282f506aa 0x1da4356801f111a) (w 0x195c39b8923118a 0x2b743b283028b0b 0x18e4401888910de 0x17f42f14765855a))) (q (q (w 0x204638d81d303c6 0x204432481410fc1 0x8bc116876503d6 0xab44d183550c72) (w 0x1d0c3518585111e 0x7c3b4863b0d5a 0x2134401888910de 0x1abc0b188251076)) (q (w 0x17fa00fc89100e2 0x158427586cd0e9a 0x26b42c0861b0c3e 0x2143f04585918a) (w 0x1b360c887e08bff 0x20923b2caa10fc1 0x9bc13f88790bfe 0x200c444886f04ea)))) (q (q (q (w 0x58c412883b109a 0x98421d88048bff 0x10ee537833d0686 0x12741158b650b81) (w 0xab44d183550606 0x1a8c21d888f0ace 0x1da431d86e90d5a 0x20ec2bc81ed11e2)) (q (w 0x9842d48aec8877 0x10ec5a24261871a 0x58c41286af00e2 0x266a43cc01f109a) (w 0x178c2f382db0952 0x14345b285c10abe 0x1274139828311ee 0x222456e85eb0606))) (q (q (w 0x23c437487131006 0x18ec351893b0e86 0x1ab41aa822d0456 0x2bb22f5c2ad0ed2) (w 0x1cc42e58b5f0b2a 0x2dc13086490c62 0x157c2f185e70bf2 0x16ea130c80310de)) (q (w 0x7ac13382610f46 0x8ac11785eb03ca 0x1ab43a1873706aa 0xab43b486570e26) (w 0x10ec4468879111e 0x2094357883b109a 0x7e038801f02c6 0x986042807f0c91)))))) (q (q (q (q (q (w 0x1614137824b16c1 0x158438e82a5069a 0x10ee4d681ed0b02 0x1616125822d04dd) (w 0x200c44485970875 0x9843f0443b8bb2 0x2224437831b03a6 0x10ec44845eb9006)) (q (w 0x1e8e2ec8b768877 0x21e61ad849d04e9 0xbf45b0871d0f45 0x1a8c4d685850876) (w 0x224431d89231276 0x7b435788031112 0xcf41a188048877 0x157c2c085951652))) (q (q (w 0x248c4d681e10b96 0x1abc426843b162a 0x7b400f836b00e2 0x10ee0b188251076) (w 0x1e8e31d893b10f1 0x19143d1822f0b3d 0x167e18186390626 0x24ec351858515ba)) (q (w 0x222443788910c76 0xf9243cc2ad1006 0x1184234872d0d92 0xf962c185d716be) (w 0x2cec35380e10659 0x5c1f2859b0cee 0x38616c81ed04e6 0x9ec1348b3d0fc1)))) (q (q (q (w 0x2b7418187a301c2 0x1a8c4d687370b0a 0x248c32b866d1276 0x21e430988f10c76) (w 0x7b421d888f055a 0x2134401888910de 0x1abc0b188251076 0x38600f8071074a)) (q (w 0x17e430d82130bfd 0x248c46285650be6 0x58c412826f0546 0x9d42f5863b1276) (w 0x161415282ab069a 0x223c448863b1276 0x7c070888d10f2 0x20ec0b188250d5e))) (q (q (w 0x167c17e4213909a 0x222443785850426 0x58c412883b1006 0x18ec351893b003e) (w 0x84e42686af1122 0xf5c155c6090c65 0x1f840a488871376 0xd6c44585650bb6)) (q (w 0xbd43e1888d06d6 0x1cdc49188c5111a 0x260a17ac1e50cae 0x1c7407c864d05ba) (w 0x53432481e3028a 0x9c412588110cc6 0x2224437849d015e 0x24ec3b487431006))))) (q (q (q (q (w 0xd6c49188c50c76 0x92c5b1434d855a 0x4f42fd848287cb 0xdec2f185e7027e) (w 0x1b7c38e86b303c6 0xf944088b610cee 0x22241a68b8308c6 0x1da43a183a51006)) (q (w 0xab41ad863b1276 0x17f4326413d911e 0x2cc0f185e50e3a 0x1da43a18811029a) (w 0x9b440886490d9a 0x4f4117822d06a2 0x79c17a888f055a 0x19b43a1821303d6))) (q (q (w 0x21bc44888f10ed2 0x20ec42688031112 0x1c43578163104a 0x2dea09ec0e1003e) (w 0x4f20a6c83b055a 0x84e070888d15c6 0x23217ac71d16e1 0x11ac396801712f2)) (q (w 0x9cc2eb8b5f08c2 0x196c3268211042a 0xb643d1822f05ea 0x21bc2c282fd0606) (w 0x1da43a188031112 0x1cdc31d86a31276 0x6dc1df434d8cae 0x1e1c3f08b31068a)))) (q (q (q (w 0x1274138827b050e 0x200c437876487cb 0x174c1ff85a48877 0x118e125824f0baa) (w 0x2e0c16c843b05e9 0xdac41d835b07ca 0x18ec49d87430c26 0xf964468769029a)) (q (w 0x192c16c80b315dd 0x178c2f281e30e3a 0x8bc1168b7505ba 0xd340f581e707ca) (w 0x1a8c0a68213111e 0x21bc3b4863b0e86 0x20ec42688031112 0x184c446801f0d5e))) (q (q (w 0x4f40b1882501c2 0x18245b4401f80e2 0x2cc43f040718aca 0x4f62b28a0481c3) (w 0x53619883371009 0x58e33c86fd09ed 0x84e00f83a11049 0x23aa19bc0fd1225)) (q (w 0xed458c8467064a 0x1cdc47e836f06da 0xd3632b88bf0d76 0x252c594841106c1) (w 0xf9601e812c86c3 0x1046357836b117d 0x223221dc56514e9 0x21344018889069a))))))) (q (q (q (q (q (q (w 0x217c14288910d5e 0x2d440f9434d8426 0x222443786bb0d1a 0x7ce2bc801f05e6) (w 0x18d431985c900e1 0x7e40f983b306d6 0x10ec142888b100a 0x2cbc4a94071803e)) (q (w 0x1c644880710b96 0x13ac52c84a70ab1 0x1c7436881e30bf6 0x23f4554846708d2) (w 0x223c32b86bb0e16 0xa141a6857900e2 0x2134401888910de 0x2244109885f0d5e))) (q (q (w 0x7ce142841080e3 0x17a1a6c85f0426 0x159c32b873716a6 0x18d2208c6af16f2) (w 0x994208849d8b96 0x10142c84411850a 0x183454c81f90a12 0x25ac313862b100a)) (q (w 0x17c20a6c14d1116 0x18d42e4814d0b4e 0x104424e801f1116 0x84c42f8071069a) (w 0x169c282862a80e3 0x2d54038414d8672 0x22c2a3407190be 0xad640582b48427)))) (q (q (q (w 0x53e3218665029d 0xad21a6c08b1109 0x158a15ac1c1016a 0xde2208c0f513d2) (w 0xf844c3449d949a 0x1616188864489ef 0x167e0408087029d 0x17ae1eb85ab0c55)) (q (w 0xf6c270845d13b9 0x457d89608be3 0x1a2c11945ff8fb6 0x196e20a803e8c37) (w 0x198e23584610f09 0x2a8a332c5a90b21 0x16dc3eb4677810a 0x18fc54e879a8b6f))) (q (q (w 0x18fc4d4879e8d1b 0x2cc407487928c7f 0x22c0c746a7897a 0x22fa366c0e70d67) (w 0x3c57f46fd850a 0x183c19f86288e5b 0x1c0c26085188ecb 0x1e8e50785d68f0f)) (q (w 0x2a2a3e1c1ed1271 0xf643db4805842e 0x23c43c38a389017 0x14442644787939a) (w 0x23c44e68a390df2 0x20ee23386c68a23 0x1df243cc8a115f9 0x10a42de488b850a))))) (q (q (q (q (w 0x22fe1428afa911b 0x1b4247bc8930e09 0x1e1a299c5350a66 0x15ac30c49138292) (w 0xc643bd49398ade 0x20f23bdc7ed0fae 0x20ea443c88701ea 0x13843c386530286)) (q (w 0x10bc28d483b89ba 0x14bc3b486530e02 0x1c06034817c885f 0x59249fc03b0141) (w 0x20ca4bec0070012 0x1ac0bc49838292 0x1c061c98700930f 0x31e22280bd018d))) (q (q (w 0x5ea4cdc0d5024d 0x20024d4c0d50722 0x26ca4f4c15702a6 0xcd424049b38cf6) (w 0x197e32f80fa8903 0x2c52348c69104e9 0x4aa507c5cb0726 0xb4c1954a4d81aa)) (q (w 0x29be14289668657 0xc0a015c02b025d 0x31c0be469f8d3e 0x29d61568712818f) (w 0x18a254ec03b024d 0x2472554c33f0c0e 0x138c30f491d83da 0xc644424ae58632)))) (q (q (q (w 0x4438c4aed9072 0x214a38cc00f0016 0x4aa57ec3930722 0x179a281c50301ae) (w 0x23e257fc2ad08f6 0x1a413148f9834e 0x2cbe29686d09653 0x27aa010c21b0041)) (q (w 0x15c2541c3d91506 0xf542f54b3d868e 0x20ee41d89cc8bd7 0x1b1a5a2c6070c4d) (w 0x10bc3684b5188ee 0x2140c381890c96 0xf7c2654b5380fe 0x6643de43df8992))) (q (q (w 0x202e26d880a96bf 0x1cb25b1c409025d 0x6643dd425184a2 0x145628a85e696cb) (w 0x234e29888d31579 0x1dd60cc819f0ee9 0x6963ba81a50eed 0x1dd6425808b0fb1)) (q (w 0x277a55ec2870f09 0x170c4764b678332 0x6743cf48ed8456 0x6ac3c94b698342) (w 0x39c2884b718342 0xe44581451189ca 0x3c005880896ef 0x6643c848098022)))))) (q (q (q (q (w 0x68c3d84791833a 0x22120d1c7910f26 0x2baa3c8c7a109ea 0x175c13985a3037a) (w 0x52442c4aeb850e 0x22544044b7b9136 0xcc619888229013 0x29e244ac3d90b21)) (q (w 0x1e4a5beca9f04ae 0x1dca0d4c19f0352 0x6a60d48777033a 0x1dce0da8297077d) (w 0x25425c1c38710f1 0x2bcc51c49518ebe 0x12bc3a74b859572 0x98c1de8180970f))) (q (q (w 0x1dca1dec38b00ca 0x1940bf47738716 0x5fe1de805b0716 0x1c8a1dec3d30a15) (w 0x2c0e2450b8716 0x195c4bb41c5801e 0x1dd40a4887a8e47 0x25de0c7818b0116)) (q (w 0x13623f7c38d0fdd 0x1c8a549c4d51526 0x281c3084b8d8b2e 0x11a45c34997932e) (w 0x2734470875508ce 0x281e2cb865711b6 0xa725c3c4610f41 0x142c1df4b8f84ba)))) (q (q (q (w 0x4ec4274b918366 0x2baa5c9c7bb0277 0xa1c2eb4aeb803a 0x1e8a5cac59708d6) (w 0x50457547a38b2e 0x25840c68273028a 0x67c03c828708d6 0x24ec5ca88f10cda)) (q (w 0x2bae32b863b0e6e 0x213238cc7c90e31 0x1023e4c79d09ca 0x10605080a7081e) (w 0x22b2207c2271425 0x6f45a348ad84ca 0x1a9e17986a69427 0x2d3a57ec38515f9))) (q (q (w 0x14ec3054b478a92 0x2d3e2a08b668c17 0x27b259bc549166d 0x15ac352453f8a7e) (w 0x171e2b685c68d4b 0x1b324f6c1c114d1 0x21c447b45498a92 0x15062a089aa8d9b)) (q (w 0x24d20e7c1cf08c5 0x153455c44638382 0x14ee29d88d28a9b 0x1d3a1efc54307bd) (w 0x5439272 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,117660227911766),(16,126455515504777),(21,65288783413198209518993543),(23,9003105606939157643476),(32,435805674616520401644369838214),(40,15503081502),(47,1062973769357050028),(54,62871706577759590912499848),(56,117660630597718),(62,1121530463943147701),(75,14698373259),(92,916177787583101432530488442964),(93,534854176828936409132123234440),(94,846764701413171340),(99,4787188471190629277661340588286092),(108,64080005226082965445083276),(109,247603725590029681966163705866),(112,963870386016665623),(132,1040450275608289415),(154,123615100178952994481725446),(155,1012654900665982928595003260938),(157,8043618117555973234715),(158,1094501717406695558),(166,1121523314298642585),(167,1825580289944514897476308764278790),(176,119859250954395),(177,2434136767347830231678982132613144),(191,71333744633736622551236747),(202,86441664356074460052430873),(205,423388398120861725),(209,10470228001),(210,10470162465),(212,10201727009),(221,80273610948643),(226,1026919682631073959),(227,94018043199622),(228,98416089710726),(229,124804368777350),(231,13578425000093626638381),(233,14905419600110310195234),(234,92918531571846),(235,95117554827398),(236,99515601338502),(240,136905506963638),(241,23757373539),(247,16712098028),(248,10847144907794660253702),(249,103908211286048),(254,972895730301067431),(256,819750800968704134),(257,1035923583082487942),(258,1035927981128999046),(259,1035927981531652230),(260,129757540073547),(265,86441553765684210439553055),(268,1044953873154768926),(270,134156257697949),(280,1342097980676988938),(281,1342104577746755594),(288,837765199746654346),(294,972895730301067417),(296,1026919682966642856),(298,136355079921832),(304,122406174417886809864421391),(318,117269494144196338226946082),(335,105564995960976),(336,136903694680169),(341,16309199036),(345,11289920813158069854226),(346,282270278373146871828672757766),(348,136353804386393),(350,117657945448526),(352,1950088878576943126),(355,83571004612638),(356,1666466566462398514),(357,1089971177462849682),(358,1089973376486105234),(359,1089973376620322962),(363,112443752355270242096283730),(367,134704335896755),(376,6936804533563976482933),(378,123324084731801904936812594),(386,837771247530205330),(387,136905574121529),(404,2028399433919380983149711151349784),(405,614054529363309102048473317400),(408,136903694672053),(409,869296444452053046),(411,64684283546847403920375894),(420,1116994424628682904),(422,1116958681439920143),(429,423370803921633306),(431,14698520763),(432,1121529913314574513),(434,1049465171511795922),(435,120410617389203),(476,12953460790),(478,1117012018358452376),(483,29922832695026112912244742),(485,14794739153262386675778),(490,136904634466517),(495,465523393786755840861655188370248951742470),(498,65289410679054060817121425),(499,6937391252185562137352696987500616),(500,12027736550504451858438),(503,869298643206905886),(519,128103306305670),(520,26296202859679909463449626),(526,4243215057748501389391),(527,1486230763086635018),(528,1486237360156401674),(535,423388397919535130),(541,133606166421685),(545,1121502422503882782),(547,16376103021),(551,26599578134329822517215302),(561,2028404386284037923462673126735878),(562,7651246110),(567,1712272),(568,193520221151264),(570,1098979471195430942),(576,65288746528717261354746001),(577,12470404365078758055954),(578,12470512453668838203410),(590,247606446115881701997610811420),(593,896308694488260742),(604,8929206035155875692742),(628,12886081569),(631,12617113648),(635,108202661326189092844003375),(641,75263491412736369298186390),(643,136354006221005),(645,8412584596254762442891),(647,16308936861),(648,3468397761254389964825),(650,111829881506892948152139803),(651,75263602025646816876478609),(660,125358889902268),(665,15052993575241854238749),(668,12323542053800389460038),(669,3357667726979594690574),(670,1540278906819895321),(671,1585333594590093344),(672,3394561215127013769238),(673,7626485626920758319577906935300162),(674,3813882065300684681442640847924237334619635743),(675,10551947470165694996494),(676,86441406191725022686732313),(677,10551929453568162258958),(678,355810211233259542),(688,23757471843),(689,10551929453568162258970),(691,16242229475),(696,124806650757288),(697,16711983320),(699,515041091202301341315915432076),(706,960671696029278924051612762146),(713,1040455773099180175),(719,14955417426364607916704153666395979791),(722,13282196222757367775272),(726,136355080093896),(727,128108541313192),(728,136355079848104),(731,100059182391311),(735,130306826453197),(739,4021809089018348453932),(743,4464535452585558474784),(749,127008761258150),(750,7464226346766851400811507423445058),(757,75264118800224048507191465),(758,1679548),(760,391856603189739542),(767,7084333402320972021782),(768,1675405039931916340),(773,1558295504352665629),(776,1117027414004367540),(781,1819486138248028170),(782,14027432124),(796,11437526291494759424041),(797,3539038),(798,14351864145614343323654),(799,1116998270905163831),(800,14499438098204019736582),(801,14647012050793696149510),(802,14315123789751604543522),(803,2312442300355490579888528234397714),(804,14942159955973048975366),(805,15089733908562725388294),(806,15089887040847405711394),(807,3449143),(808,3023169),(809,51683221176352),(810,3547451),(811,3383390),(813,1049431081818857606),(814,117570471193471488694116358),(815,118477903405421912725274630),(817,1179729),(818,1121523314097201318),(819,3383583),(822,3514655),(823,2351198),(824,3318049),(825,14499591230488700059682),(826,14647165183078376472610),(827,1002758937318736161087940681743),(828,14499591248083033849922),(829,3187043),(830,120406859243667),(831,3186983),(834,133605361148051),(835,11031603344631304355874),(838,1116992773347090489),(840,423364206314962958),(841,65288783476248604570755208),(842,3837283081693209870350),(843,1044962121573015718),(845,3383607),(847,16624574905800796888285198),(848,111611974123661),(849,3547447),(850,297137347494716228791800496162),(851,83568722632727),(853,3383611),(854,3416379),(855,95),(857,86441664446142054620454934),(859,3350845),(860,80273610948709),(862,35738154827808),(865,3547457),(866,423369154989801494),(867,2028448957264014187361744988487686),(868,3187015),(869,1117025763930816617),(870,65889888668765151050661916),(871,14942313105852063088706),(872,15052993570294320398402),(873,3357703773920434716701),(875,3318091),(877,3187019),(878,118207567044679),(879,3318099),(881,3383631),(883,12953297005),(884,3514703),(886,3187027),(887,80273610948638),(889,15838961803),(890,1121523865061171353),(891,128108541313191),(892,3514711),(894,423374103127646240),(895,3383643),(896,779210707002671249),(897,3514715),(898,247616118703174372530829410332),(900,1035908187906162790),(904,194070782279728),(905,423371354281492506),(907,1089951383434608754),(908,810742502202245148),(911,12765561280205473407007),(912,10551893412126692425745),(913,544992735825428536),(918,1026919682631098536),(922,1116972981198831736),(924,1121523315305275561),(925,1654957),(926,9150625517433353994438),(927,202317388111945),(929,3416435),(930,3449203),(937,396364600662482975),(939,36573806496004065898790937),(940,53199119357155448965939336),(941,129757540229293),(943,1026919683100868776),(944,12617969311018801094687),(945,19647258443765338347929626),(946,136903694655641),(947,1121530461929537689),(948,3407966),(949,11437373169657520209951),(950,3473502),(951,1017924578943811722),(952,11806208973589243494429),(953,869295894763380881),(954,102258474082319),(957,74960115854323942236094494),(958,202317387915312),(963,28413151371728745157353498),(966,126453501706321),(968,136349643120718),(971,810742502202212376),(977,544992186069549104),(986,12618090910408166268950),(987,12618090910408166268998),(993,3800452647788931833870),(996,963872585039945786),(997,8486340029205837258813),(1001,3984857043629607616544),(1002,1094492921246490777),(1006,12618090908207934595091),(1015,16376144045),(1016,11806208971389616259097),(1018,819735405792378934),(1020,837749804301860922),(1022,864771402066083904),(1024,80273610948686),(1026,70126220951324129169359015),(1028,981883686357368922),(1029,12618550336945597931607),(1030,7822338331537795268742),(1032,67133518578307852587661242631723483170),(1034,819754099772031030),(1036,16617114724944771795730637837180223498),(1037,183623744045070),(1038,1121526064889823432),(1040,64383048328715367900954771),(1041,136903694680245),(1043,247614002861602096447494873094),(1044,15089887047994768236578),(1045,16616688732437931716369072554770653190),(1046,86441553801713007995387935),(1053,136128567063532873066531780894740145324038),(1065,837768498281513018),(1084,1089970077414260850),(1087,98967590600782),(1091,8043744286519219970071),(1093,1657384041802375215),(1094,129757070311563),(1098,127558852329543),(1109,200118431744044),(1110,105562780344367),(1111,1504246261309063238),(1112,183623744045126),(1113,196819561537603),(1114,196819561537571),(1115,36573843430029008950460454),(1116,2629919),(1117,1425454),(1118,1117019161626460249),(1119,105556404985871),(1120,10551947470165694996502),(1121,86447346669393527330840598),(1122,3449209),(1123,36573806468974221797482528),(1124,133606233923782),(1125,1026940026482163865),(1126,1585315452715278367),(1127,1693419988130259032),(1128,8486484160886587252763),(1130,1697887849535553558),(1131,544999332895195192),(1132,6174736463),(1133,51682952740896),(1134,9664339998),(1135,3481959),(1136,544999333499224152),(1137,851282596369686674),(1138,15168282794),(1139,3547423),(1140,11142297321521979711530),(1141,32946918275615548856664098),(1142,8744526850458294542350),(1143,1441187618644942880),(1144,3506270),(1145,792347517355601883927392223264),(1146,1040450275608043655),(1148,423374103060545565),(1149,13577348622738778431536),(1150,124523823955754992506634272),(1151,1094477525801844870),(1152,11437526296992653131814),(1153,118211594018951),(1154,118211527385238),(1155,18112759891526742782501747786997104674),(1156,2629947),(1157,869282699550081164),(1158,1121523864993988761),(1159,136905506832562),(1160,12952387614),(1161,28413151371728746969301023),(1162,103914385440798),(1163,3514721),(1164,2892097),(1165,3481935),(1166,108202698242195238399959087),(1167,3394610785512663023642),(1168,2028448957264014187371642338213922),(1169,3440734),(1170,1094495120471548102),(1171,28413151358205853526523936),(1172,3481903),(1173,229),(1174,3449175),(1175,3383639),(1176,1666430276136091730),(1177,2547999),(1179,14942268070955837972498),(1180,206716307021912),(1181,3547439),(1182,986403779598581906),(1183,53198971783200660266270860),(1184,1117010367546597430),(1185,2892119),(1186,1121530462063755417),(1187,1661879945452453920),(1188,14315123807345938333762),(1189,136905506881720),(1190,986407080079573139),(1191,8486475169636828758150),(1192,75264598415575460902961320),(1193,133606502359210),(1194,2892111),(1195,2744607),(1196,2941271),(1197,1612355193964904486),(1198,923333041904107668),(1199,118211795427475),(1200,423355959239426062),(1201,16711983288),(1202,3481969),(1203,4464535439940503601184),(1204,1040450275608019079),(1205,136904768413877),(1206,6494024117452704669832),(1207,8080646800016091431062),(1208,8486484158686758821927),(1209,3039543),(1210,65289669010057027776749704),(1211,708167595791018674157917560854),(1212,117570471175457090184601610),(1213,58337054090517623562469515),(1214,119859250946183),(1215,1693488165703065656),(1216,13872496542212319518776),(1217,6863008500583537827867),(1218,62871706699349633019265160),(1219,7563885732483294199953),(1220,15167873163),(1221,1044962120432017543),(1222,15167774859),(1223,1933429),(1224,1998909),(1225,958525),(1226,864757652734271518),(1227,9150688575523980214422),(1228,68916704763853643288092819),(1229,55617266144289887205113992),(1230,1540213),(1231,2069053383298060412922936460328966),(1232,1933493),(1233,11585073225236054728730),(1234,1540205),(1235,16711852220),(1236,815239504021635225),(1238,3449191),(1239,56630687883294),(1240,1026940026280837319),(1241,14353179240691772743718),(1242,133605360902291),(1243,120410617364619),(1244,136905573728361),(1245,15168397517),(1246,119311374540934),(1247,1094495120471548054),(1248,14698520730),(1249,8412683683694915035271),(1250,133605361361050),(1251,136905573990569),(1252,118211594494102),(1253,10551929440923711389721),(1254,51683221241888),(1255,423388948615282714),(1256,2028466290842674116885172300431366),(1257,134156727935186),(1258,1999021),(1259,14698561741),(1260,1693488165703065688),(1261,1532077),(1262,3247018814125625311254),(1263,86441664356061815668711446),(1264,68916704768357243251392650),(1265,23576857725373137717157894),(1266,16711639221),(1267,3246987288378746650656),(1268,986374640459890766),(1269,202317388120143),(1270,247607957310063223079140941863),(1271,51682952732704),(1272,1035925232752582790),(1273,1117019716348870822),(1274,12507189738243388162054),(1275,3468397745861227175958),(1276,1585386372155015248),(1277,133605831139541),(1278,1089990971155439762),(1279,8929264583050610270409),(1280,123314123327853821952589890),(1281,55616491349509745386070151),(1282,1040455773099180166),(1283,299615947693400734286924496928),(1284,133605830910133),(1285,1612355193965133894),(1286,1121523315305160857),(1287,136905506529437),(1288,4464535452035131523097),(1289,1819518574713471015),(1290,118761685926023),(1291,4125801216374008824438940949409328858124312610),(1292,1026941125792456904),(1293,1121523315976364201),(1294,1121529913046130869),(1295,13651113095330339184727),(1296,1044962122311319752),(1297,74961333870937287085834423),(1298,1855518784363036704),(1299,129757540466892),(1300,1504258906229694538),(1301,1121530463137489065),(1302,95667175825457),(1303,869283248499572764),(1304,9664061455),(1305,972895729294188627),(1306,14698102867),(1307,14697521179),(1308,423355959239458838),(1309,819684821075894287),(1310,16376094877),(1311,118761685827607),(1312,58337349238422802915295372),(1313,12766097210211606159386),(1314,2028466291749552967052931537059858),(1315,133606502006965),(1316,1089991520709935306),(1317,423371354281426970),(1318,65288783476248604570755222),(1319,1121523315305357481),(1320,2068998919981883390543564107759622),(1321,14698496027),(1322,136355079987377),(1323,1094495120471548039),(1324,522480785271013458),(1325,118761685434451),(1326,3837283091039662768160),(1327,136355684122836),(1328,120410080764061),(1329,1121523315976626377),(1330,14462706768234112671750),(1331,1044962120432017577),(1333,104575551798932480008347677),(1334,869295894964732061),(1335,4464535439940503592992),(1336,136355684122841),(1337,1666456664415027250),(1338,4243174508307478405146),(1339,2028448957264014187378789700739106),(1340,133606502359242),(1341,12322848430735546228806),(1342,67963555842068352477073370509482319890),(1343,14698102859),(1344,454633859463090455976202208202782331682882),(1345,13577844094016214917191),(1346,14698102923),(1347,14698127499),(1348,13651113095329265180691),(1349,8560329705972183711912),(1350,9150679562278284099782),(1351,247605539200120032794440384522),(1352,1121523315238314134),(1353,9150553451042148909206),(1354,1121521666105204940),(1355,100059920646177),(1356,1121521666105114777),(1357,1417373),(1358,55616823422429918951276689),(1359,133606166577322),(1360,123615100291544634567647238),(1361,122407096840658888262115334),(1362,11806208973589042167833),(1363,100059182276633),(1364,1121529912375025817),(1365,79168125919262),(1366,133606166700245),(1367,981904030141407378),(1368,16376045747),(1369,14698496147),(1370,1450157),(1371,12214476854),(1373,698140964632444958),(1374,79170072092719),(1375,202326044966960),(1376,5050894460773731803735194545209366),(1377,972895730300936330),(1378,73148055835491134084399250),(1379,98416425255046),(1380,8966135548799832473746),(1381,1035946125889290374),(1382,1094498968963571890),(1383,73450582456316567458594962),(1384,16616688737389691836617105506075492358),(1385,8523413684433464967302),(1386,8523422700980582056135),(1387,111829918476942290041921591),(1388,1878064824006098994),(1389,423364756406353958),(1390,11437499272096421175334),(1391,128107534688406),(1392,1594328697606103079),(1393,136905507004598),(1394,13872496536164938293303),(1395,1040450275608436886),(1396,8966144560948097646746),(1397,299609901699058930108837650449),(1398,1116992768381034553),(1399,11437499272096421175318),(1400,117653515919375),(1401,102265051004955),(1402,1121521114201645228),(1403,105558351159343),(1404,1657430223237218351),(1405,105557411618831),(1406,103915124400186),(1407,111829881506892948957519927),(1408,98967590600734),(1409,864790096045736000),(1410,1035927975088218151),(1411,133606166544550),(1412,8486466149785069477952),(1413,133606233923750),(1414,15168037037),(1415,1117012564556595289),(1416,837755298839748666),(1417,8966153565944704819334),(1418,136905507045564),(1419,435806883542358030672054009992),(1420,1657391190574424112),(1421,13577348633185682464815),(1422,65289410570967669760229521),(1423,120410617634973),(1424,599232500292505206097327055048),(1425,16376045725),(1426,981870484633411611),(1427,133606166700233),(1428,71333560125763489681875089),(1429,1121523315976298665),(1430,74961924229792541808369835),(1431,123314123368391715955736642),(1432,963870386016215063),(1433,85768014356507),(1434,133605361377434),(1435,100949106358957323512569887),(1436,11437373169657520111647),(1437,3367548648892260790728930442054176270729756678),(1438,9187500967539676381337),(1439,13578443005694298161196),(1440,1441187618913378336),(1441,11437247068317056942099),(1442,1121529913448792245),(1443,12322888959833724805134),(1444,968367938397724810),(1445,1121498024188764299),(1446,11584825526706189361181),(1447,1288061931101593622),(1448,156546505898354161178027518096747805097990),(1449,1115165221218165782682487604346712626802343951),(1450,117653516066849),(1451,413),(1452,91284893901607603404111910),(1453,10847144907794660253719),(1454,200118431744043),(1455,864776894657339423),(1456,123617129618052973334986786),(1457,65289410746625098329038998),(1458,837755296490463263),(1460,105563317084191),(1461,411078048925814595148352666896638757109794),(1462,35738154893343),(1463,112443752355270242096021554),(1464,10201079841),(1465,1121529912375124149),(1466,61479228978961837655872615892151238690),(1467,7084400999203316408384),(1468,16712097980),(1469,9150566947541339070491),(1470,133606166577325),(1471,2028448958775171461897076169121826),(1472,10884029392041627942946),(1473,73147133381172415805235314),(1474,56220806419595459647758358),(1475,10201210904),(1476,35738154893344),(1477,103908211359776),(1478,544992186069614648),(1479,1067450430144184464),(1480,564558995374124356240726499467),(1481,8043618171433854951451),(1482,1657391190238421009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b1229dc1990a75 0x1cb23a7c9030052 0x26bc3f4425784ae 0x39e07389de90e3) (w 0x2132469c387077d 0x39c3f6484d89c6 0x22443d788590f9e 0x23de1ec8a3e81cf)) (q (w 0x16662cd85991241 0x296a490c4930a41 0x19bc073493589b6 0x19be426885881cf) (w 0x21365998b250fc5 0x25324d5c299077d 0x11845a34107820e 0x231e19388c6935f))) (q (q (w 0x28fe5b48b710fb5 0x9d2101c21b0405 0x1e7210dc26f117e 0x21720d5c8490356) (w 0x1e8c3f448bf9612 0x29a6230885c94b7 0x2c6a55cc9ef10b9 0x11844404447888e)) (q (w 0x1cdc2fc8446958b 0x111e1b5865711c2 0x1bf219bc105066d 0x11a45974447888e) (w 0x15742ac864b165f 0x15da5b3c4f501be 0x1ef40d880610e02 0x15742ac84570a62)))) (q (q (q (w 0x2c4136835a972f 0x13c44138b5312b6 0x1e7c5cb84e309d6 0x84c03a808516ce) (w 0x19b44d687830a8e 0x248c575842f0e16 0x5244fb865711e2 0x219c42487db10c2)) (q (w 0x442d88630ff6 0x251c2eb4aeb8086 0xc842b68906928f 0x119c45988b5064a) (w 0x23f44d688ef1636 0x248c37e86bb0e6e 0x13c42cb82850cae 0x23f2223c44709d6))) (q (q (w 0x111c56282850cae 0xe641798aeb1167 0x241e542839d0002 0x135a562c52d0bb9) (w 0xf7456280dd13f2 0x118422983d91612 0x52457d885d0322 0x1cdc33686e90fb6)) (q (w 0x218432b88f10e16 0x216c43188671092 0x118452d43dd8002 0xa140d089f98fbe) (w 0x241c542800107ba 0x15721eec39d0732 0x3ec2718913165e 0x2d9c32580050cc2))))) (q (q (q (q (w 0x19b42a3808500fe 0x195c478842f0e16 0x253207dc14913ee 0x1c43cf8907820a) (w 0x2ae426d84e309ea 0xbcc3ed80fb10c2 0x1fec431885b0002 0xe643fe80ad1092)) (q (w 0x1c045bb817a90b7 0xe4c0bb494d8076 0xcbc19a801100d2 0x1ef4068894d024e) (w 0x13a43ed80fd0332 0x1ff442d8193147e 0xf741ce839910ca 0x3440d88126866b))) (q (q (w 0x111e223800090b7 0x203c17980fb0fd1 0x2b442a889d10e6 0x6c43d540fb912e) (w 0x1e34477817b064e 0x236c35d836b0f96 0x149406086570dfa 0x22f448380708f1b)) (q (w 0x3ec3c684db09c6 0xe7422387090732 0x3ee000833507ba 0x1c040bd83910021) (w 0x216c223c0d10076 0x13a43f387b101fa 0x1c8c18786ef147e 0x1e8c2aa85970326)))) (q (q (q (w 0x3ec0d381a10fd2 0xe641ee8335050a 0x157c2e040fb8002 0x41426b83d90afe) (w 0x138c27a80710f3e 0x248c4d68ab909b6 0x17402d88670b2e 0x138c26a8070866b)) (q (w 0x32c55c83dd89b6 0xcd619a87fd0186 0x29c2bb82590c6d 0x1e8c58c84570b86) (w 0xca22bfc6570e6e 0x17e42bf828304fe 0xbcc39188e105b6 0x43c2cb87fb10c6))) (q (q (w 0x195c39b8b950f06 0x1462194c8670002 0x138c2a880711466 0x23c4381832909b6) (w 0x1ef40ab88610326 0x15451f87db0332 0xca619a8133009e 0x58442d82030619)) (q (w 0x80e06180c9147e 0x54c2bfcb5f0fb5 0x2e5410187828e13 0x195c3918737061e) (w 0x30c06583dd0e12 0x165c19a83290ffa 0x2101c00110ce 0xe7407d82031166)))))) (q (q (q (q (q (w 0xa144fc43298732 0x80c19481a10002 0x607d8399073a 0x17d207dc1b10e01) (w 0x6843d842038912 0x1bba194c57f034e 0x6843ef43358342 0x6843f443dd90ba)) (q (w 0xcd43fe457f90ce 0x61d08000866b 0x20c43f6834d0a8d 0x23c4336889b10b2) (w 0xd36000839d150a 0x1cc40e9859b167d 0x5242a3842f04c2 0x228c43b88170fda))) (q (q (w 0x19b432b8737015a 0x1bf41b6836f11e2 0x21ac418828510b2 0x28a444247098732) (w 0x149420c84951122 0x1ba4384889b1566 0xe741a6873511e2 0xd361d08001114e)) (q (w 0x11a425282d314ed 0xec44e6842f0e26 0x23e409f819b0c16 0x195c35d83710a62) (w 0x166209fc8f10e06 0xecc2eb836f06da 0x1bfc5218aca8b33 0x11c42a0870b01ba)))) (q (q (q (w 0x25942cc454188c2 0x166633386bb0cd6 0x1c0c4e689350a31 0x21c4e8460b91e2) (w 0x1bfe1d088308caf 0x224451c80f31075 0x1c264518877102e 0x182e51c80dd0c15)) (q (w 0x1c242a0c5411109 0x1fb43e7889b0a62 0x4cc000815502ba 0x236a384c34d0086) (w 0x1b1a398c46909c2 0x244c07980ed0a5a 0x226c21787ed1186 0x4cc4518877102e))) (q (q (w 0x1cc4478866d0086 0xa2c195478390b2 0x1c4c5b6832b8512 0x1f3c4e5837111f2) (w 0x19b43c181570fda 0x2164099889111e2 0x182e30587ec8f07 0x1e0c09985410fd9)) (q (w 0xe64435834d0e12 0x1506000889b05e6 0x221423085990425 0x228c43b8817050a) (w 0x1bfc3f6889b10b2 0x226c2a0852d0a5e 0xe644358709114e 0xdc437e45418002))))) (q (q (q (q (w 0x15040ab86ff0f9e 0x4435870910b2 0x22422a0c34d0732 0x14c430585998f0e) (w 0x56c3f687cf1136 0x150439a813302a2 0xaca0adc34d0002 0x292c1ad847b06da)) (q (w 0x192c02480470a3a 0x14b436786d10d32 0x230c2cc854701e6 0x1cc433687030fda) (w 0x205c44888f1085e 0x2b409988a310ee 0xbcc565889b10b2 0x32c061839910d6))) (q (q (w 0x56c1a685410e6a 0x43c19542b38002 0x39c47c8b6d0e26 0x21643e783710fda) (w 0x56c15981531596 0x150439a80c30196 0xe64000886b05e6 0x1fb2073c34d0266)) (q (w 0x21ac073815b8342 0x253a000c3990002 0x39e25083cf0962 0xace0e081c30bcd) (w 0x160a073c0e71595 0x10241fa432b87f2 0xb961728ab0869b 0x17da1cac2e70729)))) (q (q (q (w 0x2c0a2a0c0c90196 0x11fc5a845998342 0x1a6659b88848c17 0x80a37fc0090e9d) (w 0x125c2fb42038c12 0x1a9c07042c38586 0x1a9e56a892481c3 0x1dea31fc63f1069)) (q (w 0x9426b47098d5e 0x52428c47318052 0x68443045198d5e 0x65c3e247358fc6) (w 0x7b4348474f8fc6 0x31418246918d5e 0x194e3578652860b 0x270a3bdc46110f5))) (q (q (w 0x3fc094478387da 0x11843ef478781a2 0x1f2e14283ae8f1b 0x20d23f3cb3306ad) (w 0x20c657d88670d22 0x20ee42481a10fb1 0x5da332c1f50cc9 0x1abc4e74865822e)) (q (w 0xd8610f836090e7 0x62a43bc57112a1 0x1abc0c7418b8d5e 0x131635784c4831f) (w 0x15622aec6af0ab9 0x1abc0c645598d5e 0x6463578190831b 0x156a28dc6af0a35))))))) (q (q (q (q (q (q (w 0x1abc2ab455b8d5e 0x132e35784ca8aaf 0x1322266c6af0999 0x1abc28e44c98d5e) (w 0x131e35784c68a3b 0x1142448c6af11f9 0x1abc22944518d5e 0x1156357845488a7)) (q (w 0x2732459c6af12c1 0x1abc49348bd8d5e 0x23e635789de9187 0x1b123abc6af0ead) (w 0x1abc50846c58d5e 0x235e35788d691fb 0x248a31dc6af0c75 0x1abc3b449078d5e))) (q (q (w 0x23c635788f08ed3 0x29f23b6c6af0ed9 0x1abc1ad49238d5e 0x24963578a3886b7) (w 0x2a02493c6af14f5 0x1abc1f349358d5e 0x236e35788da87cf 0x29624a6c6af14d5)) (q (w 0x1abc470494f8d5e 0x1c4e357871291c3 0x259a0cac6af0329 0x1abc0cd49518d5e) (w 0x25863578ada8337 0x1f0a489c6af1225 0x1abc2ff47c38d5e 0x10be357842e8bff)))) (q (q (q (w 0x14424b3c6af1495 0x1abc53745118d5e 0x1bf635786fc9387 0x281a4e5c6af14e9) (w 0x1abc5c649cd8d5e 0x1c8e3578722939f 0x25da4efc6af1709 0x1abc4a349778d5e)) (q (w 0x63578000928f 0x173a4f7c6af13dd 0x1abc3d145cf8d5e 0x27de35789f68f47) (w 0x4fa359c6af0d65 0xb04392413f8d5e 0x27e637c84ca8d5f 0x38659880e10fad))) (q (q (w 0x1bfa503c07b031d 0x23dc2294025804a 0x13b427986d08dff 0x28461ec845291ef) (w 0x28ce22981e51129 0x2d0451cc3a11175 0x225644a84529487 0x6e2525c08b1105)) (q (w 0x175252cc0a500d2 0x1c2c39b855b086e 0x22c2294a5b88ce 0xc341ce82de94d7) (w 0x14bc2ad42df8c52 0x10e42364a6f88b2 0x255e4ab881a94eb 0x192a53bc1390319))))) (q (q (q (q (w 0x6843f54a7b81be 0x199c385855c94fb 0x2a1635984611503 0x129e25380b70d8d) (w 0x2b42558c20d04dd 0x2bc025801d041a 0x63c0c6827304e2 0x2be16c88e71276)) (q (w 0x1a9252cca590151 0x2ac45b546a5842a 0xed405783b29563 0x1bdc16f40af8d86) (w 0x135c26a862b080e 0xeba203c5010672 0x19240e9831106da 0x79c0f5822d045e))) (q (q (w 0x1b0c49d827304e2 0x155c5ab870a8def 0x292c0c84ab989c6 0x1fac06e88f10cda) (w 0xe6c4344ac58266 0x1dcc14c887895a3 0x45408b80d50142 0x2b44562882e95ab)) (q (w 0xd0419d8878958b 0x1a456dca6d15a3 0xe1c277888295d7 0x2bac13d829910f2) (w 0x24fa575c7cd00d2 0xe2c1c388790532 0x1f345758ad502ee 0x2b5633688f0927f)))) (q (q (q (w 0x3545204aeb8322 0x2b6c04c829910f2 0xe2c43287728133 0x2b1449f809900d2) (w 0x6643d6878f0f9a 0x64c3f5819d033e 0x5f204cca7d10d2 0x29b2432c0690716)) (q (w 0x35443c893f8532 0x2e0a520c86515a2 0x290409381770076 0x21e2520c86515a2) (w 0x2b4406a81751356 0x26c469887882eb 0x29040ba81270076 0x1e3c3e6886515a2))) (q (q (w 0x64c3f5819f0332 0x5d604c8a7d10d2 0x5bc1df809b024d 0x7b445b416f82e6) (w 0x138c45286cb07c2 0x20bc44788830b22 0x2443988029004e 0x2ac02a82550e2e)) (q (w 0x47c06881230142 0xd140c088a9061e 0xa5c034838b0ee6 0x9561cc884503b6) (w 0xe1c0b88a9d10f1 0x3540c046cb95a2 0x1b2c1df829910f2 0x1f3412a8ad102de)))))) (q (q (q (q (q (w 0x64c0cf81990f1e 0x5d404c8a7d10d2 0x6743f540998fd6 0x16f204cc0990f5a) (w 0x2554229416f887e 0x21ca0bac4610aba 0x4e4208425588f6 0x11ec28e46cb855a)) (q (w 0x1e3e17386328e2f 0x632432c60f0c52 0x20d243cc6eb11ce 0xd62074c79f01d2) (w 0x18fa1acc24f0492 0xab4181463f8d1a 0x22961cf88ba8d1b 0x114224dcb210935))) (q (q (w 0x149420c813310f2 0x2d5c51248798a42 0x234e03c818c9153 0x289a4aac47b0999) (w 0x29724d5c5b90872 0x100c2c54a25850a 0x25943b64a219442 0x2976576885c9483)) (q (w 0x1db4454896511f5 0x29f637c84cc91f7 0x64254ecad90ed1 0x11342664ac58116) (w 0x7a266c51d0322 0x217c1cb8ad98732 0x2b640384adb96aa 0x2b66068817880e3)))) (q (q (q (w 0xa6a576c5870c49 0x2d12584c1dd03be 0x9c1034b1b867a 0x2bc657888249643) (w 0x7a597ca991295 0x2bc31d4b31872e 0x21bc401888915e2 0x217c14287e115b6)) (q (w 0xb2a401c8251662 0x11ac2ad40cd819a 0x2096230855c88d7 0x7e00f839f1005) (w 0x2182401c6e911e1 0x124363485f91e6 0x253438f80b3094a 0x63400b8703085e))) (q (q (w 0x4e449288f10cda 0xff632988bd07fa 0x1922363ca0b10cd 0x22c440d80450036) (w 0x137427086d08e3f 0x23ce22f8a0090df 0xf844a6c9f911e1 0x65e0cb877093f3)) (q (w 0x2182500c4190b81 0xc64424474f8e9e 0x75414d4a0b90b2 0x1d3c42f41d583ae) (w 0xb0431d429b909e 0x1d3e156835a8583 0x20a2137c28504dd 0x1944445485f86da))))) (q (q (q (q (w 0x1d6e3ad86348ca3 0xdac31a85c30ef9 0x220c5ab86bd0e6e 0x1c7c0e9477d8132) (w 0x204c44f88750622 0x19144bc86c48e3f 0x1c7c1d8836d069e 0x5140a085270832)) (q (w 0x204c44f88750266 0x2d5c35d87eb0132 0x74a38fc8f10dd2 0x118c324835706da) (w 0x63407580f10102 0x18ec32a88e7124a 0x52438f889895e3 0x227c43a888315e2))) (q (q (w 0x21143f580991026 0xa14144882f0742 0x1c7e42b877d0516 0xc541b7882b0319) (w 0x1af447380f10622 0x1df631d88b31152 0x25e41ab836d0c89 0x19742c24af18312)) (q (w 0x118c57889250d8a 0x21c2c2c63b0caa 0x1df41b783150102 0x2d5c35d83b3076a) (w 0xf5c5688b628efb 0x121c54d81b309ae 0x270429287cd1196 0x63444c81330272)))) (q (q (q (w 0x239c3d6888f0426 0x18ec06e80e501ea 0x211404c88a10a9a 0x22ec3f5808b0732) (w 0x1c7c43488830736 0x10e44c2471f90ae 0x19f6061867c8f5b 0x27da3e6ca1109ad)) (q (w 0x22c40d484581ca 0x19463288b4090af 0x1dba441c1b11639 0xf343c1488f8ace) (w 0xcde08083368f07 0x1d5a44cc15102ed 0x26c4315475788c2 0x1152450c6270c1a))) (q (q (w 0x106452949858116 0x1fa40ce87aa9363 0x24b451a84c89423 0xf844aa4a35920e) (w 0x5be21c816e92ab 0x1282568c2850fb5 0x12ce4fe86290966 0x1fa2578c4270b79)) (q (w 0x103453a4b1d8116 0x64c05084e8881b 0x1c031804094eb 0x2cc614288a88083) (w 0x1502599cad50a8d 0xffc3524b378aca 0x2cfe099817887ff 0x233a5a2c1b90155)))))))) (q (q (q (q (q (q (q (w 0x138c2ac4b5189c6 0x2d56243852496a7 0xefa12bc57504ad 0x1c7a2bac2990682) (w 0x6dc2ba4b5f872e 0x1060ed80408aeb 0x144206dc1bf01b5 0xf142534511833a)) (q (w 0xf161e2860a894f 0x4fa1e7c3cf08d9 0x1aec1d9413f834e 0x20d3c18f0cce) (w 0xf443c1460b8c26 0xf3e1e983ce87a3 0x2a203c105080d 0x15c23c1c3410676))) (q (q (w 0x63a5b1c38306fe 0x26543eb495792ae 0x2d9e53f8450932b 0x1fb43f4887112b5) (w 0x2c9409d4b6b8fc2 0x10602a80408277 0x20f25b6c3050be9 0x6025bbc7a501ca)) (q (w 0x5860b28161009e 0x4b409581b7007d 0x4b618e88d6807f 0x1f7c43d81491095) (w 0x125c16285f69707 0x2e3602a8164970b 0xca215ac2d30569 0x21aa169c19302fa)))) (q (q (q (w 0x26543f64b9582b6 0x282e5058832972f 0x1e7a1fec53107f9 0x2174433886b0eae) (w 0x2e66336818c8eaf 0x2e6e5bc825f03dd 0x1dde3ed828d0eed 0x216a5ceca810319)) (q (w 0x11843e04b9f81fe 0x2e8e46587869743 0x1e844428791118d 0x200c40d47919102) (w 0x33e07f80ce918f 0x17d20b0c16102f5 0x1312162c499058a 0x95c2e0449987c2))) (q (q (w 0x3d43f442578b72 0x2a6437a4ba59086 0x1f6303807c974f 0x2b1c06181cb0bed) (w 0x285421484d50a4a 0x24d2303c9210926 0x2ea645784310786 0x243a357c6af0b01)) (q (w 0x36a5d5c0cb0192 0xd5c1aa804b048a 0x1ec41b887e6975b 0x285455d84d48fcf) (w 0xa3c1498b009577 0x22660688898975f 0x135c26a858905bd 0x4a216fc1050672))))) (q (q (q (q (w 0x2e4a174c12f05d2 0x180c4e34b25964a 0x1f041b8885c9727 0x20e4390877e9763) (w 0x249447880f50cda 0x2ece1ec8a6a8e43 0x1ab44d1899315ad 0x260c41e49938e86)) (q (w 0x2ed65c988769307 0xa7a5dbc2850ba9 0x1e3a12dc25b0146 0x1384299429f85d6) (w 0x2c4a175c55b119a 0x20c348478f8012 0x3bc5a14b13845e 0x85410685809687))) (q (q (w 0x1d6e2e5875a9773 0x2e4c2b982e710ed 0x1352173cb791296 0x176a2b9c48909f6) (w 0x15941f58b271586 0x2b0e27188da9297 0x2eee07f81030ff9 0x240a5dec6e908a9)) (q (w 0x2e6c1734bbf8926 0x16e447685c085cf 0x196e113865a91db 0x2ab65568b2707ad) (w 0x2c9e23d81490a39 0x4a25e0ca410bad 0x287c44444b18962 0x15bc2b48893113e)))) (q (q (q (w 0xa143d1857e9113 0xcbc4cd415b82b6 0x12c625a84b0865f 0x236a4a3c285128d) (w 0xd324cdc28511f6 0x89c2d8434d8046 0x24644124a1f882a 0x2db43144bc391de)) (q (w 0x2db6244860509aa 0x156a576caed09a1 0x2a9441547118e22 0x1c7e1cf871e9057) (w 0xa0614083231151 0x14725e2ca7f1035 0x2ba5e3c9250166 0x204c142863b1496))) (q (q (w 0x264417889f10ea 0x2f1a04ccb5f10d2 0x204e47887030286 0x26638f80990fd5) (w 0xbfa38fc43511d5 0x1a8c0728925069e 0x3b426647eb8c76 0x130c22944cd88fa)) (q (w 0x23da417c9ef08c2 0x85c2c8486994f6 0xd3c36248758446 0x207a44fc9251712) (w 0x64240fc3990742 0x1bfc50348eb8292 0x2c1c04c407b80f6 0x22bc2a9851a8dff)))))) (q (q (q (q (q (w 0x14b429789489497 0x14bc22c855694f7 0x7860f08098960f 0x242e03081571215) (w 0x10643d0808b118d 0x231e1cd87990f26 0x262447c921111d 0x231c4474acd959a)) (q (w 0x223e48583970736 0xab43a78a371539 0x181e5568606918f 0x1dbc20c88570f41) (w 0x1ba43a285e30abe 0xab43cc88f1120e 0x17e42f686070132 0x242c447838f0c66))) (q (q (w 0x1e743c981a30352 0x1e6c3d4839b072e 0x64c5b8879f0732 0x1dfe51d877e8c0f) (w 0xf7e347892d07bd 0x2623ccc00715a5 0x157c2ef85f78bee 0x20142c645df88e6)) (q (w 0xdcc15483568f53 0xdce1cb805e8553 0x20162e486230c5d 0x23aa42bc90f0131) (w 0x2a542f5488f8116 0xe6c45d45eb92c6 0x242e5cc88f091d7 0x4c23c7c78f0131)))) (q (q (q (w 0x16c650f85b1044a 0x117c2eb83ad0e45 0xeb65ab87370b42 0x62409a85f10a65) (w 0x22c4854135810e 0xa4c2cc8bae88bf 0x152c4c14599851e 0x1686478866d0e42)) (q (w 0x6fc0e081bd0d3d 0x13360a184cc8383 0x29ac34fca4508a1 0xc445d6490b8116) (w 0xb02487c211055a 0xb063a782ad04da 0x28c24a9c9530131 0x159403e4963852e))) (q (q (w 0x178c2af805e80fb 0x16542e186270bf2 0x9943c68bc10baa 0x4aa313c9070e8a) (w 0x7c3d080d50a02 0x4ae06e80f501ca 0x1cac32281cf06a9 0x197410681ed04da)) (q (w 0xb0457783031542 0x21b443e87ff0256 0xb44313808b010a 0x16dc156833d0c26) (w 0x193c3ba8b570e6e 0xe5c31d8655120e 0x251400f412b8732 0xb043d080f50c1e))))) (q (q (q (q (w 0x1f043ef8af3032a 0x189a0cac5b70eea 0x2d5c39b85b7055a 0x19b40ca808b0eea) (w 0xe6419e839711e2 0x1e3455f412b8256 0x1cdc1c4860f0c62 0xe5c4ef419596ae)) (q (w 0x65404587a101ca 0x4ac0c981b5036e 0x258c13d83990b6e 0x1fb2095ca310132) (w 0x124c04c4195858e 0xb362ec82cc858f 0x26215fc2bf0131 0x17d404c433d8be6))) (q (q (w 0x15962b280988927 0x2622f9c5d90c21 0x17bc04c45f591fe 0x17a62f480988bdf) (w 0x1282165c5d90595 0x180c04c44a18bb2 0x182630480988c07 0x262244c4890131)) (q (w 0x124404c448d891a 0x127e2ec849e8923 0xb3a24bc4970131 0x181404c42cf8bb2) (w 0x159e2ec85668c0b 0x262308c9c50131 0x176452f41ef83de 0x12e62ec84b88c4f)))) (q (q (q (w 0x262395c9fb0131 0x1f5404c48c99192 0x23fe53c80988fab 0x29224b1c5d913fd) (w 0xbc04c49c58bb2 0x27ee2ec8a70805f 0x2624ffca8d0131 0x2b3c04c49b5936a)) (q (w 0x28de5748098943f 0x26251dca570131 0x2b2404c4a45962a 0x295e59a80989493) (w 0x262504ca090131 0x10ec04c4a5f96f2 0x287650e80988877 0x262538cae30131))) (q (q (w 0x1a1404c4a79953e 0x2a365be80988d0b 0x2624cbc5d9132d 0xb0c04c49d393a6) (w 0x80e10180988587 0x39a012c5d90049 0x150404c40e78bb2 0x248649080988a83)) (q (w 0x262507ca0f0131 0xd8404c46a78d4e 0x126e2ec849a86c3 0x26254fcb730131) (w 0x2c2c04c4abf965e 0x2b3e58d80989593 0x27f2259c5d90965 0x2e6c04c49fd8bb2))))))) (q (q (q (q (q (q (w 0x2ba65d5809895c7 0x26243bc8770131 0x143c04c4b0b976a 0x2c565c980988a1f) (w 0x26258dcb850131 0xaac04c42c5858a 0x252e4a580988557 0x262597cb370131)) (q (w 0x17644444aad955a 0xb9e17380989113 0x26259acb6d0131 0x15cc04c49bf937e) (w 0x3362ec80cc8ae7 0x26259bcbbf0131 0x291c04c413d827a 0x2aa65548098948f))) (q (q (w 0x4aa03ec07d0131 0x14141f240998bb2 0xb7e16f890c8257 0xf9619c84070a02) (w 0xa3e149828f001d 0x5f2149c4e31135 0x174a282c0bd02ca 0x2dfa1ffc5d507fe)) (q (w 0x173410e45d988d2 0x2d7e4f7884a843b 0x6425b6c2ad0d89 0x6643eb4b71810e) (w 0xfc40fd859096e7 0xef61e683bc96f3 0x27125bec9ef1071 0x2825bfc3d30846)))) (q (q (q (w 0xee41df40338066 0x2e1649689068773 0x12438b4b938f6a 0x2e6e09080a29733) (w 0x15262a484e51501 0xcca540caa70f35 0x20d41c783b91536 0x1ee2199c193152e)) (q (w 0xcce540833316e6 0x1f0a1dcc4231241 0x2b743ec407980f2 0x2d6c17e4a819672) (w 0xd040074a9785fe 0x67c0094aa78676 0x2d6e27189ce8027 0x1f12160c2c115d5))) (q (q (w 0xa0c1394b738332 0x61c4bc864503ce 0xdec12582709757 0x178a5d6c35105b2) (w 0x8b4509c1e31426 0x1c6c35a8bad06aa 0x5040f681eb0c92 0x1b141818145030a)) (q (w 0x1a8c49d82ad0582 0x241c3a2863b0caa 0x2b7457085e28d6b 0x2eac38d82d905ba) (w 0x1d3c116822f0c92 0x3c407581831396 0x24ec35187450d6a 0x60e156863b120e))))) (q (q (q (q (w 0x1f1c3df87bb11d6 0xccc1d281990f66 0x174a16ec3970732 0x2d0414286bf12ca) (w 0x287c2a08a568d6b 0x20e423089e68a83 0xb1c19984d907b2 0x28ec26d89210832)) (q (w 0xccc49287d68f67 0x149409987b301ba 0x12dc50c47b3858e 0x13644df8493080a) (w 0x1ecc3fa80c30192 0x2104490852500ba 0x249c49a40c3858e 0x138447886530dd2))) (q (q (w 0x20dc41f88db09ba 0x30c00f850d0666 0xccc4f7440588c2 0x1014061801f0986) (w 0x11dc257894e880b 0x1ece1998b7c88ef 0x11ec1f347bf89b6 0x85416c849c87cf)) (q (w 0x23bc5a08947049e 0x1c5436184611116 0x856412870f12ca 0x241a3e3c4e113a1) (w 0xdc09348378e8a 0x6ac3e48b5e806f 0x1e6c27287b28357 0x1f2618c83b08f37)))) (q (q (q (w 0x210631d86c3075d 0xed24a7c2490465 0x138c2e749199232 0x176432949e78632) (w 0xdce1cd83729433 0x132203cc28700f1 0x1f843f684e3170a 0x2b862ca85d6943f)) (q (w 0x14e029805d02f1 0x21aa53eca7d11e1 0x6cc0bc4b7d9586 0x4e00986ee9757) (w 0x2eb63ec819d0f39 0x14e0c980530651 0x14663c085190f11 0x2ebe3ed8b971661))) (q (q (w 0x131e2ae8943098d 0x5540ab838f02c1 0x19c5d549438366 0x4644a1892b1196) (w 0xe64003810b021a 0x6cc1108a6c9287 0xe64003810b0236 0x142e495850a976b)) (q (w 0x194030839b0539 0x2ed45c8850b02ee 0x1c08581b30236 0x2a9a285c92b0732) (w 0x6cc285813112f6 0x250c1cc80070216 0x1940be450b9256 0x2c1413940658366)))))) (q (q (q (q (q (w 0x18ec374893b08a6 0x105c1ec83eb11e2 0x19c237866307ae 0xa4445d8a3102fa) (w 0x19400785750446 0x6cc08683bf04f6 0x35408a81171286 0x1c085850b01ae)) (q (w 0x1961c7892b0732 0x19e3eb83331165 0x105e57587c30fd1 0x2bac37484530fbd) (w 0x105c2c883d911e2 0x28c4331839900ce 0x142e1df827b1176 0xefc1118291042e))) (q (q (w 0x4cc0d983410aea 0x142c08b817e842f 0x4cc0d9829d171e 0x37410b80070402) (w 0x45c0b0417f8732 0xefc1cd817e8523 0x5541c781b30522 0x1c085806502ae)) (q (w 0x258c546417f8732 0x105c237844507ae 0x4c434980d7001e 0x9ec027817f0cb6) (w 0x19c14883bf171e 0x6cc09988bb1462 0x43402e82170736 0x55c0aa80dd071e)))) (q (q (q (w 0x1c085894300ca 0x28202ec92b0732 0x582033c11b0776 0x19c3b9800f01aa) (w 0x13c02a81b300ba 0x55c0aa838f042e 0xe64003810b00ca 0xf5a02ac92b01ba)) (q (w 0x24ac465405d9256 0x19e495899880cb 0x1cf2086c92b13c1 0x24ac008417f9256) (w 0x3e495800e8023 0x2072005c92b0015 0x24ac54a42179256 0xa764958a988523))) (q (q (w 0x1d7a1ddc92b13fd 0x24ac51b43d79256 0x11be4958528882f 0x1a9a285c92b0e59) (w 0x24ac55f45299256 0x94649582508d4f 0x22820e2c92b0389 0x24ac3c1472d9256)) (q (w 0x1d7e4958ba68e7b 0x2c2a3c1c92b10ed 0x24ac556481d9256 0xa3e495828e90ef) (w 0x2e8a223c92b088d 0x24ac55348a19256 0x2dc4fa84849197 0xf844fc8a7d094a))))) (q (q (q (q (w 0x22cc4928045010e 0x121634f8452816f 0x1fb4252c4db05cd 0xbe617c88a88d3f) (w 0x1db2495c15302f5 0x91c54748df91be 0x25ee2b285409287 0xf0c1e086e91161)) (q (w 0x15021e0c8f110da 0x2d321cfc565073e 0x43429243c386e2 0x51c0c6486d8846) (w 0x37c09b49998102 0x12dc31b41378782 0x63445c83b4896f 0x149c559815e9173))) (q (q (w 0x27d658e8b0493c3 0x20824ffc497038d 0x129c264448b8916 0x2ce402282b49043) (w 0x1a8c2b1854b0606 0x22a215ac3c111ce 0x11aa3bbc7db0eee 0x28620d6c1ad1232)) (q (w 0x14c4235c3c10756 0x2466144828b093a 0x1594564897f0679 0xbfc18082a303ca) (w 0x21da4bfc64f118a 0x28662b289bf1376 0x28de02e887715cd 0x27fe26a896913fd)))) (q (q (q (w 0x1bfc0ff81e10775 0x159400383f11296 0x17c0fa850a9297 0x282c31041f5965a) (w 0x1b8c46283550a72 0x1c54385870d0caa 0x17b4331836b0aba 0x296472822b014a)) (q (w 0x29229cc3cd1659 0x894093819304ee 0x142c1cd82270446 0x2b242ca853900be) (w 0x2fc1ec85f903ea 0x13644e982a3057e 0x125c58d82c30bee 0x27fc0e383bd09b6))) (q (q (w 0x10e421e842703de 0x23942e488ff0832 0x1cac50c8a37079a 0x2cc2052c94b0aca) (w 0x20fc05741c794ba 0x22c13981bd05f2 0x1db4494863b0a9a 0xa145cb81f58782)) (q (w 0xe940e3c1c71662 0x224041863c844b 0x19dc0c542278782 0x294215fc3c1031e) (w 0x138402281430036 0x2e4c459892514fa 0x27aa161c3c108f6 0xef62e1862d1372))))))))) (q (q (q (q (q (q (q (q (w 0x17221ec3931651 0x18142494539885a 0x188646f85808927 0x1fb22aec4e30ab9) (w 0x25e453d462d9586 0x22f4336845d1332 0x19de1e088f111b6 0x1154320845d14c9)) (q (w 0x22cc37480f108a2 0x206222ac3c111e2 0x24cc0c548198782 0x2b7c34b48df85fe) (w 0x200e4018a6a8d2f 0x236a499c5a916f1 0x194a225c94d0896 0x7c422c83e1124e))) (q (q (w 0x1924325868310de 0x22cc0a280870896 0x23c4374854d124a 0xdac1aa49b98782) (w 0x2dfc247805c93a7 0x117c475448f8a4a 0x23c4374848493ff 0x28de1c785749433)) (q (w 0x33a528c0ff09a9 0xf0432140cf892e 0x161e08004892f 0x192a321c3c10c91) (w 0xf042ee46498782 0x192e1e087048bbb 0x1b3a1e5c3c10795 0xf044a446cf8782)))) (q (q (q (w 0x1b461e086d08e0b 0x18f233cc3c10cf1 0xf04320463d8782 0x248e1e089228c83) (w 0x24d22a2c3c10a89 0xf0455149358782 0x29961e08aa09293 0x2cea2a1c3c10a85)) (q (w 0xf041304a8d8782 0x25e61e0897884c3 0x1972231c3c108c5 0xf042e3465d8782) (w 0x27b61e089ec8b8f 0x53a299c3c10a65 0xf042cf414f8782 0x27361e089cc8b3f))) (q (q (w 0x2ba09fc3c1027d 0xf0447b40af8782 0x1bde1e086f691ef 0x1df22c2c3c10b09) (w 0xf040b1477d8782 0x21be1e0886e82c7 0xff2479c3c111e5 0xf042ec43fd8782)) (q (w 0xbae1e082ea8bb3 0x29ea415c3c11055 0xf044344a7b8782 0x4d61e0813490d3) (w 0x2da0c1c3c10305 0x59c09d40b78782 0x15600680548277 0xff21e0c19d0a91))))) (q (q (q (q (w 0xd4413843fd8332 0x6342a4c3b306a3 0x18ec33686c31276 0x4e44b34a8f91e2) (w 0x21244e58834952b 0x138426e864a9533 0x246c32988cd124e 0x2a865ab870b0eda)) (q (w 0x1eb2195c59d0655 0x1b744ad459d8062 0xfc44c5495b939e 0x248c493886e9317) (w 0x129a551c0ef0986 0x167a553c3f90866 0x2ab64aa83e10fba 0xd5e1aa804b06ad))) (q (q (w 0x2afe38982f71249 0x2b7e442831d0f41 0x2922573c63d0c89 0xe4c0c04a498aca) (w 0x15c412b4b0b80d2 0x21e62308878963b 0x1ed4594c55104a9 0x23c23dac187030a)) (q (w 0x2232596c3e1177a 0x165410c488d847a 0x2f04448830f09b6 0x8665ab88a913de) (w 0x209416c84010d49 0x1aec38583b3076a 0x175448a89a48d4b 0x2d5c29887370f62)))) (q (q (q (w 0x237a448c78d0ca6 0xc76156831d01ca 0x24264d189090f91 0x194a4d2c97914f5) (w 0x1ba422c84510862 0x7341bc4b3b91e2 0x14bc47b88690d6e 0x1b2438241cd81c6)) (q (w 0x114c22883e90836 0x7342ad870b0dc6 0x44c1da83b10512 0x26642a3818f01c6) (w 0x13cc27686c311ce 0x27aa071c4610a76 0xa2c14485a50b8e 0x175412786a4839b))) (q (q (w 0x7341d983798bae 0xfa433380030d76 0x144c3648727031a 0x29bc2ad87050cf2) (w 0x1c543a0845308a2 0x13cc27680e30dd6 0x37c321400388c2 0x13b427985c681c7)) (q (w 0x1d04412855b1116 0x22c14280af0e2a 0x52442441cd88c2 0x18f453d441b90c2) (w 0x114400d83fb0a8f 0x26640a18513115e 0x144e320865e87f7 0x169638284eb1179)))))) (q (q (q (q (q (w 0x25e433b84eb0e09 0x197e478866d1332 0x18ea33cc45f1175 0x3942a646b7815e) (w 0x40c01882e88dc7 0x2d3606b805c8e4f 0x1fb25b2cb650fb1 0x4b25bcc7af033a)) (q (w 0x6745bc8195133a 0x68c1c783990666 0x2cd627c8b34825b 0xc0a5bcc64f120d) (w 0x4461568add0222 0x2c0430285ab00b9 0xa4454f86290c56 0x1ba42ca88948b57))) (q (q (w 0x16ba44ac8f11782 0x16ac56783cd00a2 0x22522d5cb010886 0x24ec508827303ca) (w 0x16ac04c863b0f86 0x2c041df827b0f1a 0x1f7c1cc833307de 0x110c0c981a31222)) (q (w 0x110c49f812d033a 0x64c09681a90346 0x2cd406c43ef833a 0x12d427c8aba8b57) (w 0x5f40c080d90082 0x77c1c58069052e 0x4b40d481a307de 0x60a020c193033a)))) (q (q (q (w 0x4b61cc8333074a 0xd0e14c8343077d 0x22ec1cb812d0f39 0x1e4c3ca87a70736) (w 0x1f42d743ef82ce 0x7745678a9f09fa 0x13e602081a307de 0x13e43cb838f0685)) (q (w 0x1040d181a90326 0xe2c03485aa89f3 0xfbc27c81df072e 0x1040d181a90326) (w 0xe641a4877287df 0x233c25488728693 0x119c00d8827030a 0xcac2aa855308c2))) (q (q (w 0x165c3d185830f86 0x26b45ab875503da 0x170c47f432b920e 0x118440d85d50832) (w 0xcac3d587a10116 0x2d5c47887370dd2 0x9ec3d287a7097a 0xe1c1df82951176)) (q (w 0xccc3d7893f0f2e 0x64c30387930732 0x68c0d483ef0692 0x17a42e0432b8082) (w 0x18454982410856 0x18cc06c80dd00d6 0x1e943d0888f053e 0xe6c45d82ab0692))))) (q (q (q (q (w 0x23c4336879d071e 0x6a43038193072e 0x1041f787930346 0xe5c5d640d98656) (w 0x1e9c09688ea853f 0x3640d181670f2a 0x10614f80410f26 0x178c31e856f0c89)) (q (w 0x6fc156822d045e 0x74a096c3c701b3 0x1594545429f84c2 0xb043ba8aea8657) (w 0xfbe4bc8aea8693 0x2032215ca370081 0x232c39e806b120a 0x45c3ac80a10152))) (q (q (w 0xefc0b080d7023e 0x3445858010822f 0x5f40308092823f 0x45c0918731171a) (w 0xefc19d811f02c2 0x104215838f0736 0x48c39841178326 0x47e03481d70302)) (q (w 0x6ec1cd81831175 0x214c00585410d72 0xe9458088cb0ae2 0x10ac0b383990666) (w 0x64c1c783bf0676 0x47c3ac41bb8082 0x5f208fc1d70062 0x6ec034811f02ae)))) (q (q (q (w 0x64c1c783bf0082 0x47c068892a823f 0x45c0c98041071e 0x40c5014117872e) (w 0x2e7c04d80bc823f 0x76403081808137 0xcec06a811f0136 0x26c277887e8137)) (q (w 0x9ec21581930082 0x26e1c78117052e 0x2f638c81991601 0x194092846f00d9) (w 0x100c2e6805c80db 0x18c4b680ab04c6 0x135426881d70236 0x154446b4063942a))) (q (q (w 0x18cc59288730bf2 0x45e23982c716e6 0x3fc182820300c5 0x1b416e811709aa) (w 0xefc1a287cf061e 0x2f40c98397052e 0x66404d80410aea 0x256c06e830080c7)) (q (w 0x1a8c4d6846503da 0x265a036c63b120e 0xab4362863301ba 0xe64199830f00da) (w 0xa5c1df83450fda 0xe5c5b2839b1176 0x1042ba80bd0326 0xedc031c0630136))))))) (q (q (q (q (q (q (w 0x45e1c6806280db 0x238a08dc5011629 0x2ec098820301a6 0x14c41dc87e281a7) (w 0x1e345ab870b0aae 0xe6406984db00ca 0x2c041cb803b0f62 0x45c031809b0326)) (q (w 0x2ea092c04100da 0x21342ab8b5509b6 0x272c385813302d2 0x1ec41b5878d16ae) (w 0x2c041cb8b650076 0x45c031809b0326 0xccc092804100da 0x1b604d82dd0732))) (q (q (w 0x2c841038007162d 0xdca05dc5ad0452 0x2ec08bc5c90aca 0x34c08d84ff00ca) (w 0xa6401d83410736 0xe640c9838d017a 0x1b4031809b0082 0xe241df4063872e)) (q (w 0x104031833b0326 0x2ee1c4806280db 0x2d5c39b8ba10ba9 0x2ec16e8a470b86) (w 0x26c13d80630332 0x14043b2409b80da 0x157c4f987e88177 0x17e42e185e31632)))) (q (q (q (w 0xccc15686330c6a 0x1fa205ec7ed0732 0x291c2e180511632 0xbbc08f40d38712) (w 0x34c05e86330402 0x2d5c48387370e8a 0x1f641c480bb0fda 0x1b413d82950136)) (q (w 0xcec0ee83990326 0x18e1cb804100c6 0x7ac322865d07dd 0x9cc117822d03ce) (w 0x1e0431d893b04e2 0x1b60cf878b0ef2 0x2b42f182cf05e1 0x191438e863d03c6))) (q (q (w 0x79c0f589ed0c9a 0x9cc117822d00a2 0x241c49d874504e2 0x1f443ec87e90c76) (w 0xccc3e1806d0fca 0x28c445d406d85a2 0xe6445d839700da 0xe1c1df827b01aa)) (q (w 0x10419d8063034a 0x2a036c39b0326 0xde081873d006e 0x10407f80550025) (w 0x25f202ac063034a 0x8841df409b872e 0x19a05ec341024e 0x4403788a10946))))) (q (q (q (q (w 0x15400980cb017a 0x5ec0c0804f0136 0x18c0d280410326 0x18c0d2838f00da) (w 0x55c0a98012809f 0x1a842934013834a 0xe2c01b80131756 0x18c0d280410326)) (q (w 0x172033c04f00da 0x4a401c802312de 0x40c01b806f00ca 0x19c0bd81810026) (w 0x6940208193009e 0x172009c06d00c6 0x8c32d403787d6 0x152011c12f09ae))) (q (q (w 0x149a01cc0410206 0x29042ea404f884a 0x237455586350b86 0x6941c7839b1176) (w 0x16fc032405580c6 0x1752033c9bf058e 0x48c1df827b0cc6 0x29ac55e406d8b86)) (q (w 0xf6428c85530baa 0x1b426a84d708e6 0x1cdc374870300ce 0x18d42e18b5711e2) (w 0xe5c3c081830072 0x1de43c581930026 0x59c1d28055033e 0xe6c45d83990666)))) (q (q (q (w 0x10403181a5071e 0x1433080f88027 0x2a422080a0800b 0x13a42ce80648073) (w 0x4c0c98921147e 0x1dba020cb371476 0x9c00385910ace 0x104481851f0052)) (q (w 0x1ac051809102b2 0xc40c9832900ca 0x295400984e9147e 0x19403580ab0a02) (w 0x28fc01881930652 0x1944e0801309d2 0x2a014c013147e 0x2ac0be821f04b2))) (q (q (w 0x2c1f689748083 0x156035806900ba 0x154031c7310145 0x1c9c094812f01ae) (w 0x13a408180310052 0x4c0c98a3f0652 0x64c01880628053 0x4c51f801309d2)) (q (w 0x19e0098a3e80c7 0x4bc09480d700a9 0x40c27480310e4e 0x4c0c9806300ce) (w 0x239202ac0130652 0x96418682410bde 0xe740b285050082 0x2c240138009000e)))))) (q (q (q (q (q (w 0x64c05180910156 0x106274832900d6 0x15fa031c0750f85 0x1041998063014a) (w 0x40c0148903004a 0x24445d80ab04f6 0x1ac0c980310146 0x4c274832900ca)) (q (w 0x960098a3f00aa 0x28fa014c01309d1 0xa600980290062 0x94421f87ad0b79) (w 0xe4393812f043e 0x35c39883d100ba 0x28fc01481030252 0x4c27480250652))) (q (q (w 0x10fc31740298326 0x9451f802900ca 0x1d5430c40398026 0x7ec2c7859516ae) (w 0xa42808b9509b6 0x13642f48013147e 0x2c470857f07e2 0x17e417685f30726)) (q (w 0x136c08183290072 0xa427d8501172a 0x19430e8013147e 0x4c51f8029004a) (w 0x12540a98522804b 0xca424a83668053 0x55c29340398026 0xca40128039066a)))) (q (q (q (w 0x10a419a40418026 0x10400980250072 0x1064e4805c8073 0x1564e583a916d9) (w 0xf4c2208ad90941 0x12841e9846c80c7 0x1e1c065844680db 0x1b603680a480df)) (q (w 0x2461c98391001d 0x64c267806f00d9 0xfd401c84e90652 0x28fc0828403004a) (w 0x27ec052406d8026 0x13540328501087e 0x4c51f810500da 0x1b6201802507ea))) (q (q (w 0x128204dc43f08d9 0xb9a031c0630196 0x15c44d540bd8a02 0x1d9404d8a9b141a) (w 0x15941e7862681a7 0x941fa80d31356 0x4c51f83290806 0x34e201809b0072)) (q (w 0x1ba43a28515115d 0x8ac47889070e9e 0xab4069806502de 0x26c4d5855f0aca) (w 0x100c1fa806d0666 0x28fc22b802507b2 0xf7401c87351076 0x263c46b406d8026))))) (q (q (q (q (w 0x94000409b8632 0x34e0098a3f0a02 0x34c31785e902fd 0x1364031809b0666) (w 0x13fc26d83290326 0x10fc27d8501172a 0x18e0098a3f00ca 0x2e34420827b14e9)) (q (w 0x5840bc831906d6 0x41407f81190666 0xe40c98063023a 0x14045ca806d0652) (w 0x4c51f80650882 0x26e24484d080c7 0x135c06e8b3f00a9 0x26e06b809b0326))) (q (q (w 0x1f2c13d82791175 0xdac5c6805b1082 0x2d5c35d816102f2 0xdbc0f5846281a7) (w 0xebc45d856b041e 0x10c13d828f1782 0x28404783a281f3 0x34c06a811501f2)) (q (w 0x18441d8a3f0326 0x2d5c35d84e90652 0xc6418081e50d8a 0x1a8c19980dd172a) (w 0x1a4a069c4570c76 0x27e147809f1696 0x16c13c89530409 0x4542368179087e)))) (q (q (q (w 0x27c050803b007a 0x18451f8193011e 0x34a047c4e90652 0xcd451f824d05ce) (w 0x18c25c84d7004a 0x27e01c806d0026 0x27a050c05b14f1 0x9419a80610136)) (q (w 0xccc41d84e90652 0x28fc0368063049a 0x3fc26b409b8026 0x28fc03680630136) (w 0x32c26a40638026 0x64c3c3809d02f2 0x207a036c0d101fe 0xfd45978a991006))) (q (q (w 0xf7422b802507b2 0x18c3ed80390836 0x6041b5817909fe 0x3440c980650882) (w 0x13640098329147e 0x19422081790196 0x64c07f80d100da 0x4c2748329147e)) (q (w 0x18dc06a85f280db 0x288c54c836b02c2 0x106c194819313fa 0x140427f87db0072) (w 0x15fa04dc013147e 0x29d413d87a312a6 0xb4c0908b8d00b6 0x18451f819302c2)))))))) (q (q (q (q (q (q (q (w 0x118a02dc4e90652 0xbdc336824516e2 0x1c4c4b38bc10422 0x165c4e7833311e2) (w 0xeec5ca857f0002 0x115c04d805b06d6 0xe420d88631076 0x10c1ee80630fb6)) (q (w 0x136c012806d066a 0x10fc2808b9509fe 0x60098a3f00ca 0x200c45d823d02dd) (w 0x115c032800107b2 0x18c3ed83dd147e 0x4c012806d066a 0x36c10683028003))) (q (q (w 0x91c31d82d90d46 0xab41a4874f16da 0x37408283331532 0x106c43184a109aa) (w 0x23fc00987db0072 0xfd402e8439087e 0x18c41d8a3f0806 0x9403683350086)) (q (w 0x280202dc0010026 0x147445d8565047a 0x23c4575870315f6 0x1f6c01c841b0e6a) (w 0x94036833500c6 0x11cc26b80dd0026 0x26e02d800109a2 0x17045ca855f0d8d)))) (q (q (q (w 0x8f420c844d011e 0x26b457d851d1176 0x23c44838aeb0e06 0x134406e84730136) (w 0xe420d873509ae 0xcd41ee80630fb6 0x16c126802500da 0x12e40098a3f0002)) (q (w 0xf3c01c800100b6 0xfd403784d28003 0x109c1e683351692 0x64c2dc8a270b76) (w 0x4c2748329004a 0x16c2e189ea80b7 0x1cdc5ca85670b2e 0x4c1ee857f16ae))) (q (q (w 0x189a02dc03900ce 0x16c27d80650b92 0x3fc3c7405b80ce 0x1b62e4844480c7) (w 0x13a40308065084e 0x1c04007406f8026 0x28c174821f171a 0xfd4204812f0156)) (q (w 0x40c9806f09ae 0x18c19a80610072 0x16c194802500ce 0x22ea037c01309d2) (w 0x9ec14780750f86 0x35408a80ab0146 0xec048408f80c2 0x6045c6809b8146))))) (q (q (q (q (w 0x414199808f02f2 0x15fc19a806100de 0x4012819309d2 0x18c01c80130652) (w 0x243202dc06700b6 0x2db418784b306ca 0x39c06e81050666 0x126a031c501004a)) (q (w 0x3444af8acb1106 0xca4012806301fe 0x4c51f850109d2 0x174065898680c7) (w 0x3fc068895f09aa 0x4c031883a80cf 0x1404173803900b6 0x16e02d8013147e))) (q (q (w 0x15da031c4ff1105 0x272c19983a10126 0xdac012819304be 0x1c0c525406f8026) (w 0x111420c88f10dd2 0xf741ec8b2f00de 0x32c41d873509b2 0x1ac0bc81810266)) (q (w 0x4c0c9806300ba 0x3fc00680010072 0x13a4068805b12be 0x18e00983290026) (w 0x1be45d83a10665 0x22ea047c33905bd 0x60c053809d8b32 0xb4c0c08b8d01aa)))) (q (q (q (w 0x218c20d8a9906d6 0x40c987db0ff6 0x1840b380391076 0xca40128063066a) (w 0x27e199801309d2 0x60426a80d70941 0x272c02a836b01ba 0x2440be40558326)) (q (w 0xccc04f80550266 0xe40c98a0d011e 0x18c19a80611076 0x4c2748329004a) (w 0x7400240cb80b6 0x2bbc0a4814b037a 0xab418c80551202 0x43c25e8333013e))) (q (q (w 0xcd403080431076 0x13a4194802500c6 0xe439a863b0d46 0x2440b040058026) (w 0x120426a84a101ae 0xca401c8193020a 0x94031833509d2 0x145ca401d8026)) (q (w 0x1600e80130196 0x64c0bc80530141 0x18c19a806100b6 0x4c2748329004a) (w 0x15c53c401d800a 0x64c08a80a300b2 0xcd4030805b0002 0x14274802500c6)))))) (q (q (q (q (q (w 0x160098329003a 0xec055821f025d 0x40c980050122 0x94031833500c2) (w 0x16009832909d2 0x3c02e825d018d 0x28c053803b007a 0x35c00282d3171a)) (q (w 0xcd4030801d01aa 0x4c0c9832909d2 0x18c0008039004a 0x6045c68b9a800b) (w 0x13a4194819305a6 0xcd403080390002 0x13a4194802500c6 0x1b200ec013000a))) (q (q (w 0x164274832900c2 0x13ec27f805d0002 0x140128063066a 0x18400e809b0026) (w 0x18c19484e9066a 0x401280130326 0x5f2000c013147e 0x40c9815500c2)) (q (w 0x54406880ce800b 0x401283350bea 0x760098329147e 0xca427483850009) (w 0x16000801d0026 0x7606a837d02ed 0xe7401cc2cb06d1 0xcd40aa8237007b)))) (q (q (q (w 0x77c03483811132 0x28fc00080250326 0x1400984e90652 0x400e803c8087) (w 0x3400283850326 0x4c51f832902aa 0x16000823f0002 0x1419a815115b1)) (q (w 0x28fc00080250326 0x122a002c0130652 0xec02e80110576 0x54407f80d11106) (w 0x1ac19a80651142 0x13a4021800500c2 0x4c0c98a3f0652 0x1e82000c001004a))) (q (q (w 0x18ac48684db13de 0x7ba002c30f0002 0xb840bb40118b92 0xf5c064895c8027) (w 0x760e480bf056e 0x8c2012c2850d6d 0x190c322868b0c72 0xaa4023837512f2)) (q (w 0x3c4075874f1396 0xab45a78a770272 0x10e2398a9c807b 0x1c2c4fb8a6f0cbd) (w 0x21c532405396ae 0x15e11685c680ab 0x2e456e857d03c5 0x1c74299852f093a))))) (q (q (q (q (w 0x74c32686df0d9e 0x16e0a1892480b3 0x18e07684c31245 0x22ea034c6030fdd) (w 0x954430406d8cca 0xa8c2ef40918836 0x26e0f684f70606 0xeca04fc44b1165)) (q (w 0x25fc38640a186de 0x2fe54288ba8157 0x6c02284331041 0x22cc45e86f907f2) (w 0x236c478894d124a 0x31e5c988071126 0x236c43e87ff154d 0x11400d809f117a))) (q (q (w 0x1be426489251166 0x29ea00dc94d11e2 0x1edc1fc83e70d92 0x23c445e88db0df2) (w 0x1f7c20e87e28197 0x2532067c7e10fd2 0x2cb2069c01b10e2 0xf14040818d009a)) (q (w 0x246c493845d0932 0x236c07988e7125a 0x18ec483876d117a 0x1a0a06ac3e113f2) (w 0x63206bc1f10c86 0x19b4217871713c6 0x243a073c8f10e06 0x3fe57780f9874e)))) (q (q (q (w 0x1904040814515d5 0xc0c18d81f10d02 0x18ec35182ad15de 0x41619f8a4c8207) (w 0x1512087c0f50d19 0x11c423083e1124e 0x1fb45cb85ce822b 0x3cc32441198fb6)) (q (w 0xb0c217886f01da 0x35441c411b8196 0x3d441f80f50fe6 0x4764f7888081ab) (w 0x236a08fc0d501a5 0x35408e412188d2 0x6143ed40d381a6 0xab43a783550756))) (q (q (w 0x47625689d081ab 0x48e0df81bd04e9 0x260c08d8b991665 0xacc47887031066) (w 0x49623d87690e86 0xacc09280f50585 0x11ec3b487431112 0x25043d94125803e)) (q (w 0x20cc1fe87b8824f 0x3d4443883f0fe6 0x4a65928071124a 0x211a0a5c4e31399) (w 0x546421883f139a 0x20e209fc13f0f61 0xa720a9c0f5080a 0x2b5450341558022))))))) (q (q (q (q (q (w 0x5de05b888482cb 0x1c720bccb81152d 0x228a0bec5610c92 0x112428d417f9272) (w 0xe8433c41818ca6 0x20cc29f865e8307 0x245c537885110b2 0x136c03d419f91e2)) (q (w 0x696129850480f7 0x3d40ddc0a500e1 0x266c51c41d781ba 0x212c42c81d988c2) (w 0x80e0a4818283bf 0x1b6c102c41f1025 0xdbc08d86450a26 0x2141938321064a))) (q (q (w 0x1bf44fb842f00fe 0xe8445d80251662 0x80c43e87ff110a 0x46e0a482f30af2) (w 0x81e43d81d91135 0x246208dc1df0236 0x67c5c486c5054e 0x20cc50584eb12a2)) (q (w 0x1fdc5af884b10b2 0x25e4322420f90a2 0xdbc1b680470516 0xd6c3be8b3313ee) (w 0x205c42382ad0e26 0x19da10fc1491146 0x582029c05309e2 0x258c03384a1096a)))) (q (q (q (w 0x2742033c1b109aa 0x27ac2b586151512 0x11cc45882b30b8e 0xa2426b84d507b2) (w 0x1d0c04380dd00e2 0x13ac47d86e90e6e 0x194c56184db09e2 0x2d5c3b48b3313ee)) (q (w 0x87c23089ef11e2 0x6b403b89a482c3 0x19c3c2828d1172 0x1c426d84f101ba) (w 0x237c3d0836b1762 0xc7448489e70b9e 0x221441c8a5d055a 0x5240b0887d0ffe))) (q (q (w 0x19a03bc11b041e 0x1e2406e816186d6 0x1b145c4829b00e2 0x1b0c14684db161e) (w 0x27bc156831913ce 0x226c41e863b12a2 0x46c03b887b109e 0xffc29685c680ef)) (q (w 0x11a438a87410ab2 0x46e1428b9d015e 0x6b642c8a0b0b9d 0x20d203bc1a100ed) (w 0x21744fb818300a6 0x106c43088630ff6 0x14b4242420f9092 0x456d84610f6a))))) (q (q (q (w 0x1c0c31d88e7099a 0x1ba437c800115b6 0x1fec42e809111e2 0x21840008adb10c6) (w 0x1de03b886b041e 0x175a029c05313ed 0x1b3a10fc4610d4a 0x1b42110c1d30a5a)) (q (w 0x80c42c422990be 0x1ba41fd422f910a 0x23c44f7865311ce 0x1fdc23081830c76) (w 0x9820c1c20310a2 0xdbc0e986d7040a 0x1bf403f8321064a 0xe8421788bb1662))) (q (w 0x1ffc4258b831666 0x81c117818310fa 0x11c41fd88248307 0x19a438686e50316) (w 0x282c23081d712fe 0x21443fb88591066 0x20580ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761313),(1,1338183563734736998349938679302619980615589902),(2,1121523864992948248),(5,98967590600839),(7,98967590600843),(8,16711786610),(9,54710497992602620552970380),(13,396364598112149526),(14,61964200569817425712857222),(15,14362787926),(16,126455515504777),(17,576945348234175100076168495248),(18,30225543778783187941187598),(20,986406529451401363),(21,65288783413198209518993543),(23,9003029041347177382002),(25,53198971783196262018416775),(27,1040449725651321031),(28,465521978768795551508016021619),(30,3501638993826645102545021019842754498693160989),(31,4381495708741934918596408827347078),(32,968390482211733654),(33,116006262300722),(39,120410281820299),(40,15503081502),(41,2454419177555686444891673930760223),(42,123615579906890551015989263),(43,32946660057238310064873515),(44,152224739475679311638027094829729661597552062561652884324531634210),(45,409845160357314579),(46,14228750536),(47,1062973769357050028),(49,8296332498741585417643786171047959),(50,119311441690777),(51,314457132879365124629724708932414736572531),(52,136902151086194),(54,1121523314097201198),(55,3624255521),(56,14362820694),(59,74961924193759347010854943),(60,463901001343295505),(61,6775032974305175844178465715904529),(62,136904701288562),(71,9187518998982964994201),(72,539799892430474062016878739487),(75,14698373259),(76,75262753529471965063405583),(77,7261870192064704909931283600498710),(78,7084360469553904730145),(79,3247018813573319352342),(80,11806208973588706730016),(82,127008022642802),(85,106696226521751309313826838),(87,8782530966035846037480816169443342),(91,2312449737668424247267662166745110),(92,916177787583101432530488442964),(93,136903627546777),(94,136903627317362),(95,6419863297850989600790),(97,986406528108871734),(99,65890700316498841330507798),(101,284757040333796326963105349664),(102,950359589014364275),(103,8486484176280622923806),(105,69519949760646349320355871),(106,6369152019280504376591205026504719),(107,252553672137058329290067755014),(108,503637012683250568798615480422418822086662),(109,30225064158939170161885194),(112,117659959230487),(113,122404993754203550075928582),(115,19109498354107240118662188037251940358),(116,7084369463005371957271),(124,6368961371981203983421693099384878),(125,779209057533894801),(127,52178486666291514608776151920183459862),(129,1349351631349145734466019032249844137680060422),(130,75263602079690012673384598),(131,986407080079843475),(132,1040450275608289415),(134,7933050323380293140618),(135,93695994163116321102151711),(136,93695994037013331371630617),(138,479174403896110726671852304943934895030303),(139,1040444226817851506),(140,9150449851749856706590),(141,735674194212534658100877514257021222267533715658214948878),(142,19441987904646748472609581715368853510),(143,569507428439282448180212662303),(144,5906178080),(145,166029410197518),(146,36225803781362843976263949142540419103),(147,136353804632118),(148,65894353213230434427863071),(149,75263048690874751508447377),(150,4125794401421121043079227024865435404541706246),(154,16617236426830032391763301351223943183),(155,15089589791725851959306),(157,981886975428763675),(158,1040449172807925874),(159,47151796723648583902183454),(165,4464625532826792157216),(166,1121523314298642585),(167,222846737750257574251306500102),(168,74961887138098725475762208),(169,8080493622094966546455),(170,136903761535090),(173,74961887183116028508233761),(176,314457132879365124024191869952776882511933),(177,297135835857889432578000748568),(178,355801964828868625),(183,14027432106),(186,396360202615783438),(187,41208502040766292378196437046239944726),(188,421967084667289578646179748031015021772834),(190,4206303523861793161222),(191,206724829847640),(192,104575478007445985117290511),(193,74961444434293286563479583),(197,1288047087694594070),(198,1288047087694594062),(199,1288047087694561294),(200,1288046537603203086),(202,136349643120670),(203,11806208973589243486237),(205,50033148035101),(207,41209840848156351547838317052777717783),(209,10470228001),(210,539798078562381533123894673546),(211,19647258394216945615552526),(212,10201727009),(213,963875885857046586),(214,614076294787898617485360316448),(221,1040433778571231318),(224,247723820377620494),(226,98967590600871),(227,9150449851748313325600),(228,98416089710726),(229,124804368777350),(230,2028436574538152893335889426767897),(231,13578425000093626638381),(233,14905419600110310195234),(234,7084346957105823039622),(235,8523233494260357783575),(236,824225257564413984),(239,9150422830700305006624),(240,136904365752434),(241,23757373539),(247,16712040562),(248,10847144907794660253702),(249,103908211286048),(250,55009039670789640770813983),(254,972895730301067431),(256,819750800968704134),(257,6751918201978455588895),(258,337598493865989963994413083241329297981471),(260,129757540073547),(263,65893541556457649928929311),(265,86441553765684210439553055),(266,2028458861690764544676235009327132),(267,136905037021384),(268,2951834871901439918110),(269,1360192643736616998),(270,134154177323165),(271,68462706006793751221031839225776193568),(272,2028471244718340748745637368234018),(274,1116992767508471840),(275,14351922699557398528015),(276,2028448957264014182872991519875106),(280,1342097980676988938),(281,1342104577746755594),(294,972895730301067417),(298,517964540790104090),(299,124258371403944),(301,515041091312990820105259696264),(304,14942074387581001416719),(311,1360122824748253222),(318,117269494144196338226946082),(320,292759817054060569),(328,136903762043084),(329,1117012560395837527),(334,136903761952921),(335,2028369720335754596056372753874959),(336,136903694680169),(341,14295728242),(345,203417369329699),(346,71946777681972486200700469567958466566),(348,136353804386393),(350,117657945448526),(351,1002817873374779577945752330262),(352,34758794277445106609111062),(354,1098998718152204402),(355,120410953375858),(356,1666466566462398514),(358,837768498751094899),(363,112443752355270242096283730),(370,1482931),(371,16711876722),(373,8276094658303894024842268803063837),(378,123324084731801904936812594),(380,2398324453952643661847),(387,136905574121529),(404,12886179873),(405,8560329681782390980722),(407,55315034689386229911437448),(408,136903694672053),(409,12214255649),(410,864771402066083873),(411,824242854582894678),(414,134155586650226),(417,9187347846800874930321),(420,56219293610941029929926678),(422,15436669065),(424,91276150149420264703877134),(427,1414163272303001611),(428,1414190210337841178),(431,14698520763),(432,1121522762932101234),(434,1049465171511795922),(444,560846487607654410305440867245820192505888),(458,7084401006901038776476),(463,8523382168581922218098),(470,4464508426040528871457),(478,13577925164862258217039),(480,3210093800229515288601),(481,11584848044704326213661),(482,2332724718724998253256490438705158),(483,29922832695026112912244742),(485,1805998431794724936),(488,118210990121095),(490,136904634466517),(494,12885540897),(495,412439344547089440561368749610893110755334),(498,136903627563161),(500,12027736550504451858438),(509,3724613747799608054975243769990684050920300571),(510,3689758674745876013085),(515,1121522765482352793),(518,15638077643),(519,128103306305670),(520,26296202859679909463449626),(523,986400482003206258),(525,8043645209524696244251),(528,1486237360156401674),(535,50032946708506),(541,127005875413106),(542,8707655931444491165841),(545,1121502422503882782),(551,26599578134329822517215302),(552,1504246261309063182),(553,1504246261309030414),(554,138849496507191171376971297960972481839114),(559,355810211233259546),(561,247605841542286926641138581510),(565,247615816250272963348421550114),(568,193520221151264),(570,1098979471195430942),(571,517967839459205205),(577,12470404365078758055954),(578,55497297290311987246705503494408912910),(582,120410819158130),(583,8080637784566539640947),(584,117112149532786),(585,1121513419297931378),(587,1787947744971800582),(589,69521278381151396816289907),(591,963886882650996851),(592,981901281160478835),(594,16711041113),(595,2028471242300489109506482273075206),(600,7859263322892843270280),(601,9187460449436949430387),(603,129756936446140),(604,8043753311868605218931),(610,1540279456911474758),(611,26599578134329821912891414),(612,1540279456911474710),(613,1540279456911376406),(614,856757880895007686586643243027),(628,12886081569),(631,12617113648),(635,108202661326189092844003375),(641,75263491412736369298186390),(643,136354006221005),(645,98967590625448),(647,12147990642),(648,50033617788953),(651,75263602025646816876478609),(660,69823546729544850863652978),(665,1837523629790265373),(668,14228717645),(669,409871548636438542),(670,1540278906819895321),(671,1585333594590093344),(672,8338914727845095194738),(673,930967483754975380807849967688),(675,247616118740013794389351546886),(676,6491118808599484406086204083363854),(677,10551929453568162258958),(678,355810211233259542),(683,193520221225040),(684,193520221224992),(685,193520221159456),(686,1585333595127021600),(688,23757471843),(689,10551929453568162258970),(690,15504007282),(691,15436898419),(696,124806650757288),(697,968391028141899890),(698,869298093518168209),(699,515041091202301341315915432076),(703,126456722931745),(706,1115125743146102711470055765401584230054576134),(713,1040455773099180175),(719,1825612476385536330874805383479311),(720,539798078894301289120163684366),(722,117270269065095413030780960),(728,74961997971732838896312468),(731,100059182391311),(739,490943492311810092),(743,544983937785987104),(748,30226244908197420007301154),(749,127008761258150),(750,911160442720562915138123464776),(757,9187514494832843620521),(758,1679548),(759,124808731189362),(760,391856603189739542),(761,1117027411990839411),(762,842271545871089778),(763,124258908258418),(767,864786790261981206),(768,1675405039931916340),(769,16712114290),(770,136905641074802),(772,16443416690),(773,126456119214201),(776,120410818691186),(781,1819486138248028170),(784,57181517660198),(790,1116940541712662558),(796,11437526291494759424041),(797,432),(798,1751918947952836614),(799,1116998272919207993),(800,1769933346462318598),(801,1823976541990764550),(802,14315123789751604543522),(803,2312442300355490579888528234397714),(804,1841990940500246534),(805,30226576990133590396829724),(806,15089887040847405711394),(807,3449143),(808,3984852540029980237856),(809,6174670880),(810,3547451),(811,16617195854583186365523331486006263823),(814,14351832620417824284678),(817,1179729),(819,3383583),(822,3514655),(823,1117010367815032890),(824,3318049),(825,14499591230488700059682),(826,14647165183078376472610),(827,2028466292051599846406918072688663),(829,3187043),(830,14698078355),(831,3186983),(834,120409073803378),(835,11031603344631304355874),(840,463901001343385614),(842,3837283081693209870350),(843,1040449724912812182),(844,827018904071132626927080562719),(845,3383607),(847,65978348806174),(849,3547447),(851,1121508469750571122),(853,3383611),(854,3416379),(855,31435871780642546117820438),(857,10551893420373096783894),(858,3984965130020664500256),(862,35738154827808),(865,3547457),(866,30790016974870),(869,284752505349182113926925770781),(870,65889888668765151050661916),(871,1824012830304206920),(872,1837523629186318408),(873,3357703773920434716701),(878,118207567044679),(881,2914833287466285522969),(883,12953297005),(884,3514703),(886,3187027),(887,80273610948638),(889,15838961803),(890,1121523865061171353),(891,71946493673768975580257750110984880142),(892,3514711),(894,35738154819616),(895,127006881923186),(897,3514715),(898,1747451636638908488),(900,9150404751430273728542),(904,468424944150511648),(905,32989308665882),(907,12765664862997775466522),(911,32946918298133546993516578),(912,6715263409007521685530),(913,66527433523256),(917,124259244089458),(918,1121523864255914168),(922,119859653066785),(924,1121523315305275561),(925,1654957),(927,202317388111945),(929,3416435),(930,3449203),(935,517946396431958042),(937,396364600662482975),(939,74961887183155610859798560),(941,1851565),(943,1121523864255864985),(944,12617969311018801094687),(945,19647258443765338347929626),(946,136903694655641),(947,1121530461929537689),(948,416),(949,11437373169657520209951),(950,424),(951,1017924578943811722),(952,11806208973589243494429),(953,869295894763380881),(954,102258474082319),(955,864770297050693662),(957,14630469713),(958,2028436574538595664740951072702495),(959,819734300642762767),(961,1121495274805854322),(966,663582),(968,74961887002970943901786144),(972,8523413684433464967307),(973,100065759387702),(980,8560329705972183736494),(985,12214534198),(987,12618090910408166268998),(991,14564114486),(993,463901001410535438),(995,16617195866965004942089304557700136966),(996,11806461178467179749408),(997,1441187618913452079),(998,100953275899617767240359950),(1001,3984857043629607616544),(1002,968391028410359922),(1006,12618090908207934595091),(1011,94906432633762691772989470),(1013,18438295717155610491609113),(1016,11806208971389616259097),(1018,819735405792378934),(1020,837749804301860922),(1022,864771402066083904),(1024,80273610948686),(1025,360331405596942367),(1026,136904835801293),(1028,981883686357368922),(1029,12618550336945597931607),(1032,67133518578307852587661242631723483170),(1034,819754099772031030),(1036,2028456387322359838346022978994186),(1037,183623744045070),(1038,1121515066552057970),(1039,12281446446),(1041,136903694680245),(1042,193519952715808),(1044,15089887047994768236578),(1045,3568255355512842314900971159197495528282857478),(1046,86441553801713007995387935),(1047,12322816897838418681870),(1048,8486367065094702358570),(1051,371),(1053,105565598990369),(1056,35738154893360),(1058,3357573164031870754841),(1062,119857236893723),(1065,837768498281513018),(1067,136903291977842),(1069,55616380669045303061651592),(1074,16711876789),(1076,2028461336663004930983957629059078),(1078,8080642289818521518218),(1079,1837523629521952844),(1082,127006882013353),(1083,127008157302898),(1084,8080619703639388446734),(1087,98967590600782),(1091,8043744286519219970071),(1092,1666451723256750181),(1093,1657384041802375215),(1094,129757070352523),(1095,86441553765684210439544854),(1096,409862753684291614),(1103,19647221536770239666315286),(1106,1531950),(1108,35737886392352),(1109,200118431744044),(1110,105562780344367),(1111,1504246261309063238),(1112,183623744045126),(1113,17594266599438),(1114,196819561537571),(1115,36573843430029008950460454),(1116,19647110820264355939172366),(1117,1425454),(1118,6174736416),(1119,1035945574924869696),(1120,10551947470165694996502),(1121,3394597262067920928800),(1122,3449209),(1123,8080196385067437056042),(1124,127558852591730),(1126,1585315452715278367),(1128,8486484160886587252763),(1129,10551749296938616569873),(1130,1697887849535553558),(1131,66528238829624),(1132,6174736463),(1133,5906235424),(1134,9664339998),(1135,16926990841650492131721238),(1138,15168282794),(1139,3547423),(1140,11142297321521979711530),(1141,1581102),(1142,8338838092425132892174),(1143,1441187618644942880),(1144,428),(1145,1837523629186359375),(1146,1040450275608043655),(1147,1837523629521862681),(1148,10551803340134145040406),(1149,4464512930189375045664),(1150,544983387359035417),(1152,11437526296992653131814),(1155,420),(1157,454633859402235799525011484633345714020370),(1158,1121523864993988761),(1160,12952387614),(1161,3394610784961363705887),(1162,103914385440798),(1163,3514721),(1165,3481935),(1166,108202698242195238399959087),(1167,3394610785512663023642),(1168,120410953302130),(1170,17594266632214),(1171,1504253408134668358),(1172,3481903),(1174,3449175),(1175,3383639),(1176,1666430276136091730),(1177,1121523315238051975),(1178,6774572422831445352318307389734982),(1179,14942268070955837972498),(1181,3547439),(1182,986403779598581906),(1185,247606446115881701447854997514),(1186,1121530462063755417),(1187,3837319128083622912032),(1188,14942272545964605792262),(1189,127008022519922),(1191,1342132616232787978),(1192,544971292731113504),(1193,129757875617906),(1194,103367400792108542871592982),(1195,2914918847612801171470),(1196,2941271),(1200,26391433527334),(1201,8523377665534265466995),(1202,3481969),(1204,1040450275608019079),(1205,136904768413877),(1208,8486484158686758821927),(1209,3039543),(1211,86446239720557494717898774),(1212,14351814606019314769930),(1213,8523382168582190710898),(1216,13872496542212319518776),(1217,8043618185727237677083),(1218,12322780866295170981919),(1220,15167873163),(1221,1044962121572868231),(1222,15167774859),(1223,1933429),(1224,1998909),(1225,126034759855837443466387482),(1226,864791192133902366),(1228,10551947481160811274251),(1229,544979539739402272),(1230,1540213),(1231,2069053383298060412922936460328966),(1232,1933493),(1233,11585073225236054728730),(1235,16711852220),(1236,815239504021635225),(1238,3449191),(1239,1504258906229694478),(1240,14697455643),(1241,14353179240691772743718),(1242,120407060537458),(1243,120410617364619),(1244,136127403725285994049282505562781470867474),(1245,15168397517),(1246,119311374540934),(1247,986407080079573106),(1248,14698520730),(1249,544971292731105312),(1250,986405980367044723),(1251,136905573990569),(1253,517946946456313882),(1254,4464625532826792165408),(1255,66527366414392),(1256,2028466290842674116885172300431366),(1257,1414234190802993194),(1258,1999021),(1259,14698561741),(1260,1693488165703065688),(1261,1532077),(1262,3247018814125625311254),(1263,6862891382802493988886),(1264,986399381552070794),(1265,23576857725373137717157894),(1266,16711639221),(1267,544983388030165024),(1268,986374640459890766),(1269,202317388120143),(1271,5906227232),(1272,1035925232752582790),(1273,1117019716348870822),(1274,8486321985116822626319),(1275,409860003831472150),(1276,463919145969901590),(1279,869238160939540506),(1282,1040455773099180166),(1284,124257364779122),(1285,9150449853955188408377),(1286,1121523315305160857),(1287,136900808777842),(1289,8195009662498524279108251458830375),(1291,4125801216374008824438940949409328858124312610),(1292,2028466291749552971558727704526862),(1293,1121523315976364201),(1294,1121520564311597170),(1295,1117010360835227670),(1296,1044962122311319761),(1298,3837283091039662759968),(1300,1504258906229694538),(1301,1121530463137489065),(1302,95667175825457),(1303,869283248499572764),(1304,9664061455),(1305,100953866267447237009530894),(1306,986372986695770134),(1308,1499182),(1310,16376094877),(1311,12886147105),(1312,369),(1313,1441252490435067936),(1314,136905036890226),(1316,8523341620242357043314),(1319,1121523315305357481),(1320,972895731106128019),(1321,14698496027),(1323,120410952908914),(1324,515041091276092816812334497928),(1325,226504563097632),(1326,1116998272918601785),(1327,16711647346),(1328,120410080764061),(1329,1121523315976626377),(1330,15089702383366206349318),(1331,1044962120432017577),(1332,12885565504),(1333,12322785372643577421855),(1334,869295894964732061),(1335,1585317101915709472),(1336,136904701296754),(1337,1666456664415027250),(1338,7084342435913606955041),(1339,10551803340134145040398),(1341,1747451637243011144),(1342,47834259308566),(1343,14698102859),(1344,93698613726890970654892070),(1345,13577844094016214917191),(1346,3246982767184114343958),(1347,14698127499),(1348,13651113095329265180691),(1349,8560329705972183711912),(1350,411077715827796721407849408258558233034758),(1351,19647221500737044600840206),(1352,1121523315238314134),(1354,270248416054075421),(1355,767611684168065468537604784168),(1357,1417373),(1358,63779392602162),(1359,1121515067424546930),(1360,16617175579601525328585055278362517532),(1361,55497297295264351977437296352259489815),(1362,11806208973589042167833),(1364,1121515066619011186),(1365,79168125919262),(1366,3813583975953095399874167421898407295639011343),(1367,981904030141407378),(1368,411078048925822023393198867443441444667426),(1369,14698496147),(1370,1450157),(1371,12214476854),(1372,66526628208720),(1375,18136064266755552825303066),(1376,5050894460773731803735194545209366),(1377,66526292607008),(1378,10551893420373029634070),(1379,98416425255046),(1380,127558852329586),(1382,1017933926738837618),(1384,105556404985886),(1385,8523413684433464967302),(1387,111829918476942290041921591),(1389,14362001441),(1390,11437499272096421175334),(1391,1116976275706552375),(1392,202325776531504),(1393,16711524466),(1394,13872496536164938293303),(1395,247603725516224686323537100806),(1396,136899600736370),(1397,17044175241230),(1398,75264635322574959376261330),(1399,11437499272096421175318),(1400,129756130787467),(1401,102265051004955),(1402,1121521114201645228),(1403,105558351159343),(1404,1657430223237218351),(1405,105557411618831),(1406,103915124400186),(1407,111829881506892948957519927),(1408,98967590600734),(1409,864790096045736000),(1410,1035927975088218151),(1411,1585317102519705677),(1412,105565264421038),(1414,15168037037),(1415,1117012564556595289),(1416,837755298839748666),(1417,3800385095994014294027),(1418,136903694557298),(1419,435806883542358030672054009992),(1420,1657391190574424112),(1421,1017931725836279922),(1422,111062755410088),(1423,120410617634973),(1425,16376045725),(1426,981886983817388059),(1427,104576326557677776622018591),(1428,4243161013453393764378),(1429,1121523315976298665),(1431,127003996086386),(1432,35737886384160),(1433,409860003831472142),(1436,11437373169657520111647),(1437,43435876941838),(1438,9187500967539676381337),(1440,1441187618913378336),(1441,11437373171306787553299),(1442,515041091276016255618669183112),(1443,12322888959833724805134),(1446,918844285683703957),(1448,1693419988130259031),(1449,1585333595462623264),(1450,120410953392282),(1451,413),(1452,91284893901607603404111910),(1453,66527366406200),(1454,200118431744043),(1455,102260487438368),(1456,123617129618052973334986786),(1457,124807254859944),(1459,12323411414224139313166),(1460,105563317084191),(1461,13208985775941825642526),(1462,517946396499173398),(1463,112443752355270242096021554),(1466,61479228978961837655872615892151238690),(1467,8043600154838469697559),(1468,311),(1469,9150566947541339070491),(1470,9150449799522517778464),(1471,120410886217843),(1473,119859250315291),(1474,343),(1475,10201210904),(1476,35738154893344),(1477,103908211359776),(1481,517963990832963606),(1482,136352327729185),(1483,1116998272918429726),(1490,1035927976699158551),(1492,6774572423738361095973112252006470),(1494,102264782405665),(1495,9150449851747105243166),(1496,864776895597092923),(1497,12323321301549594304543),(1499,1657384041869484079),(1500,1612345298024603689),(1501,7932964726946336424000),(1504,6979977264),(1505,3246982777081329737760),(1506,1504322682400399374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ea103c1d7108d 0x37423082071586 0x1dc0c1820513ee 0x212c0eb89f68377) (w 0x1dc0c181bb1072 0x1b341ec892680ef 0x1c406e837109ae 0x1ba426d84f109d6)) (q (w 0x279c329889f1712 0xc6442788f113de 0x21ec44d883d0ef6 0x174a03bc18300ee) (w 0x21aa0c1c56b0ada 0x68403bc077041e 0x176c5a685b08377 0x81643b85651592))) (q (q (w 0x71411585cb12a5 0x10ec0f281f904de 0x20440c84ca83f3 0x155c2968a19030e) (w 0x1c2c23084e3160e 0x1be438184cd16ae 0x2b6c31d88e711e2 0x218c3fd885d0002)) (q (w 0x1dc0dd886b10c2 0x6ee321868a80ef 0x1ba403d42078462 0x18ec47888db11ce) (w 0x20444b98a9680f7 0x2a1c3fa420f8d06 0x8be4b484d5092a 0x8de543886d0a4d)))) (q (q (q (w 0xbfc10780b3126d 0x185402c82d50bca 0xa2414585c713d6 0x13ac39b86a30e86) (w 0x2b0c4a88b8909e2 0x2d5c31d87690ca6 0x1fdc42889c3035a 0x282c419846110b2)) (q (w 0x1dc286857903be 0x22c51c40599096 0x77e39b821e835b 0x205c2bc836f16ae) (w 0x192c09c8358841f 0x100425584370b8e 0x245c2eb8471104a 0x1afc36086ab12ca))) (q (q (w 0x83c52187d30d76 0x83e23088a30a1a 0x76410782851471 0x2e220ecc05900ee) (w 0x1d0c07c8b7506da 0xa14144828b0caa 0xab43be863b0ed2 0x83e4518817108e)) (q (w 0x1b5446387f30ce5 0x20404383e901b6 0xdb43258b3b124e 0x185c30a8b89032e) (w 0xa2c2e389eb0ad6 0x1aec39b86e90512 0x2b0c27884eb11f6 0x266c3298b5711e2))))) (q (q (q (q (w 0x764107846113de 0x16403b850d0af2 0x2cc2fd8a8881b7 0x197431e86d1124a) (w 0xdbc3a186450c9a 0x119c234808500fe 0x1bf43b48321064a 0x2ce598899b004a)) (q (w 0x25a434b89e9046d 0xf0c0f280dd0f82 0x1a6c3558add15de 0x267405c41d9855a) (w 0x78c54b869d0e86 0x191433d867f0dda 0xa24145836b06da 0x76435d83b50f92))) (q (q (w 0x173c03884db09d6 0x20e452e82ad13ce 0x221405988bb0742 0x15e406d887d0ffe) (w 0x16602c80770a1a 0x36e0d680251471 0x2bc20c86eb1035 0x1dd40d6c28511da)) (q (w 0x76623087f710a2 0x1c40eb80ab0ab9 0xe841cf88331416 0x216423081d91176) (w 0x2ae02c856500ee 0x6b20ecc4e3013d 0x22c451881708c2 0x83e3958528835b)))) (q (q (q (w 0x83c03884e313dd 0x1dc2b289bb10ee 0x15941d088bb035a 0x21c2c241ad80b2) (w 0x22cc144828b0102 0x2840ef420f8efa 0x83c42340a18d76 0x54c0ec88a3102e)) (q (w 0x1dc0d6854100e2 0x2ae05580590aca 0x295a0d6c08b0049 0x252c5668ac71312) (w 0x8120ecc565014a 0x26ec3d081b103f2 0x18ec1938bb11276 0x266c33188a90d7a))) (q (q (w 0x22ec14288850aca 0x2ac42580770742 0x279c03841b180b2 0x22140d888390a82) (w 0x1dc02c85650156 0x2ae529845e80b3 0x200a0d8c4950ff9 0x77e40f824d07b2)) (q (w 0x2eec26a89690361 0x20d401e87bd150e 0x1c432a879f03be 0x136c27a866d0c9e) (w 0x23c44838b7d0c76 0x218c3fd807713de 0x2174534886b1092 0x2df4038403d80b2)))))) (q (q (q (q (q (w 0x164534807703b2 0xabc2cf403d807a 0x12345978a4880b3 0x137c40c41b18c22) (w 0x14942398a7d0992 0x2b1409981450282 0x76647886f90cda 0x764099845b16cd)) (q (w 0x23c4374866d158a 0x77e0d0803c83b3 0x8120fcc0310961 0x8162b281ff1376) (w 0x2acc29081f90669 0x114406e8419138a 0x1fec0c98afb03b2 0x1ba42748a3f10c6))) (q (q (w 0x456d885d11e2 0xf8c23f810283b3 0xccc07a87530ec2 0x23c437c81d9103e) (w 0x15e442e8a8714d2 0xca442487fb00ee 0x21ac0008adb09c6 0x1d820ecc03d03be)) (q (w 0xccc5248473170a 0x2a1c4da8335040a 0x28fc194819300ee 0xf40008adb09c6) (w 0xf60ec81df10d6 0x1de42584610ca5 0x2ce43e87ff0165 0x76629983771051)))) (q (q (q (w 0x77e21b8a83124d 0x7e62b5856d13d5 0x4e41b88abf032d 0x295a0cbcb570d76) (w 0x63a102c9250266 0x295c038421f81e2 0x24940998a34847b 0x9060de826e847f)) (q (w 0x15645980551249 0x15407880eb0c91 0x9461a98302849b 0x228c40b81ad1109) (w 0x1fdc3ba802484a7 0x197413e425d90a2 0x97e0c685490246 0x24943fb80591095))) (q (q (w 0x59c5b686c51166 0xfe4159854680b3 0x2ccc3db847b00fe 0x241c3a288f10df2) (w 0x2a52131c8db117a 0x224c322427586e2 0x278a146c1490cba 0x95459380ed0862)) (q (w 0x14bc3684255802e 0x1974040818c851f 0x2e241b6864512f2 0x3e4144828b01e2) (w 0xe84423877d041e 0x228c44282531176 0x23c43368859102e 0x177207cc63b0caa))))) (q (q (q (q (w 0xa5639b84eb09e2 0x21445ab807713de 0x215407c884b08c2 0x11840594077807a) (w 0xdb44cf40b39336 0x2404144828b01e2 0xab44a8820f0f92 0x220444e880f1086)) (q (w 0x241c3278b570d76 0x14fc27585dc8533 0x7e423089ef08e2 0x11ac2ec85dc8537) (w 0x173c1b684eb09e2 0x20e452e89510f92 0x165c45a829b10fa 0x2cc45d83a10532))) (q (q (w 0x1cdc38586bb01f2 0x1dc48389ad16ae 0x93c38f4077807a 0xc941d38b190bae) (w 0x81a059c5970642 0x91402380170562 0x29dc1e181bf04d2 0x23c4336827511f2)) (q (w 0x217207cc63b0caa 0x1c2c433886b0536 0x9d601e8b570e6e 0xa6c425407780ee) (w 0x1cdc385885510b2 0xfec238429996ae 0xf414c42a988c2 0xa340f489008533)))) (q (q (q (w 0x92c1b6834f01e2 0x254418c87c9113e 0x2d5c35d8149100e 0x14e20f4c9070c9e) (w 0xcdc382857307a2 0x13ac2788b0f00e2 0x5432e89cd09c6 0x224c403860b000e)) (q (w 0x226c44b81e91306 0x1dc01e82990292 0x273452b866e802b 0xf442a885910a2) (w 0x1a6445341e980ee 0x5da125c8f10dd2 0x22ec1d0884701ea 0x229c40b850d0496))) (q (q (w 0x294c20c8a5700e2 0xe840a841778266 0x235c190825f1176 0x13141fc864b095e) (w 0x3d4079852508e6 0x5fc51a84330312 0x1c42718ac316a6 0x1aec09c850d14ae)) (q (w 0x19b45ab87550e16 0x18ec49d88f10df2 0x5409981e902ee 0xec200ac03d00ee) (w 0x3d411e4139861e 0x5de3ba818c82a3 0xe8445d845f1109 0x7a61298a3882ff))))))) (q (q (q (q (q (q (w 0x20414582890b09 0x3c4442823d8efa 0x5fc42389251666 0x5445188171136) (w 0x1ffc059417f8532 0x2d04477888110fa 0x2d5c39b86bb08be 0x5fc01e8a390497)) (q (w 0x14c44b4253802a 0xa6c0fc880f1086 0x14e5ab87370e16 0x22a427584f10451) (w 0x1ffc4e6842f1712 0x220443d8a5d10fa 0x1dc01e825300a6 0x14e00a829902fe))) (q (q (w 0xe840f4824b1175 0x273a0bfc015007a 0x3d403889bf09b6 0x216442a88331416) (w 0x7a606e8077007a 0xb1c49084230081 0x1f3c03887af0faa 0x211c0cb80f501ca)) (q (w 0x12dc020422981ba 0x14841b584230b66 0x30c2a089bf0f92 0x20fc0a54041858e) (w 0x1040388563174a 0x1dc02981e90452 0x19b406e8b570d76 0xf40bf892511e2)))) (q (q (q (w 0x2d42cf4015802a 0x194a020c6c51166 0x14e5ab89ef052a 0x177200ac01504e9) (w 0x5203bc3c90866 0x139c1d640b58342 0x2d1a0a5c00115b6 0x27e4374818714d2)) (q (w 0x21ac271886711e2 0xf4000885d15b6 0x236a00ac015016a 0x183402e40b589b6) (w 0xc3c5c5863282ff 0x142a0c3c0150c52 0x17242c385bb0eb6 0x183c306805d0972))) (q (q (w 0x542d485a7030e 0xa2426e85c6830f 0x156c2f889eb0bae 0x1c845c1818911b6) (w 0x1c2c33183a10b42 0x2f020f4cb570e6e 0x61c03881e9145a 0x17b20c3c6630b2a)) (q (w 0xc3c0f4cb8906d6 0x1834315896300ba 0x8a600a81870c4a 0x16444f87f70551) (w 0x236c3bf8b830312 0xe8409485a10e42 0x1ba43a28a2d1112 0x241c454870b0cda))))) (q (q (q (q (w 0x8a40388b5711e2 0x198c0c3862b061e 0x48c0574059802a 0x2d402c41299276) (w 0x5843d040598cc6 0x21144e580dd0f82 0x2e0c0b0c9f7032e 0x61e3bd84611096)) (q (w 0xc7c32688f70235 0x46e14288b90646 0x46c03a8ab514b1 0x2e0c43f87a10486) (w 0x1184233887d0ffe 0x16a422b85790c26 0x16400a88bb0ef6 0x42404783a1081e))) (q (q (w 0x1640c38ab70662 0x153c065411b802a 0x19b412e89130426 0x118409240cb91e2) (w 0x1dec06588bb0742 0x241c3a288890af2 0x46e08d80cb80e2 0x1f0410e8b2310fd)) (q (w 0x212c14282910da6 0x136c2d4877b08c2 0x541d088bb0c46 0x21145c3421d8236) (w 0x8a63df8b5f0ef6 0x136c00a8501043a 0x98c3bd421d8236 0x1efc1d088bb04ba)))) (q (q (q (w 0x3d407980ed1112 0x1c448380c70e8a 0x31e08d84db043a 0x21a431e8a7b0ab1) (w 0x199c48b88c101be 0x1aec360807f010a 0x1ffc5c187a11172 0xa14477887d1096)) (q (w 0x22ec08dc46108d2 0x54047877b0742 0x174216862b061e 0x31c312860d12c6) (w 0x61c55b40c7802a 0x882063c059018e 0x61e3b188c3045a 0x1b4423c852d123d))) (q (q (w 0xc7c0c3836f0c9a 0x2e0c3d0811b0646 0xa1443e884b0ffe 0x1dec230846708d2) (w 0x14041d088bb09b6 0x14041148015018e 0x32c00a80c709b6 0x1e740018214818f)) (q (w 0xe04588510fee 0x135c30683090c51 0x246c22983d90972 0x14ec00182130cd6) (w 0x23c25e85790c26 0x90c0e640038116 0x201c44988090f4a 0x23c19887390006)))))) (q (q (q (q (q (w 0x1c44326828e8007 0x13cc2768323063e 0x251c51282850486 0x21f43ff87a110fe) (w 0xcc439c800310f6 0x1b0c4774003811e 0x2332065ca6b0dd6 0x199c48b897710d2)) (q (w 0x1aec360807f010a 0x1e8414288ef1172 0x10b406587ff1706 0x183425c805d07b2) (w 0x16543158625061e 0x23c4b180030ad6 0x2d72001c3a11176 0x1e8409b8ab10e66))) (q (q (w 0x4a4045807f0ffe 0x2edc2b582d9049e 0xa144a388ef1682 0x25944bb8291085a) (w 0x1c3c361893b11ce 0x140426d88cd0e2a 0xc1d088bb011f 0x39a001c2f30af2)) (q (w 0x29ac159887b1706 0x1ba446d84c30982 0x3b407989070e8a 0x1c4478866d12ee) (w 0x1e72001c0031472 0x2bf406e80e500ce 0x1ba458883fb0316 0x2d7c47886530cda)))) (q (q (q (w 0x21443fb884f1066 0x1c1c59d85368197 0x83c12684ab0312 0x201c44988db0ca6) (w 0x4ec4c181450292 0x268411a850a81cf 0x135c2e1858904f2 0x1d406e827b0ba2)) (q (w 0x2ccc4fb8bc10e6e 0x3ce2d4859516ae 0x2dda094ca4103f1 0x1f141b580dd00ce) (w 0x20f40cb89cb041e 0x39c09480f3100e 0x32e00185a90196 0xc3c30681e900b9))) (q (q (w 0x258c065862b0c4a 0x32e00a8059018e 0x212c5c181611071 0x31c00180cb10f6) (w 0xc1d1801500b2 0x31c05a8015018e 0x20cc154856280b3 0x2cca05ac7f7109e)) (q (w 0x1fcc2668b270cae 0x1c0c37c866d107a 0x39c2b140cb91e2 0x2d5c38580b50196) (w 0x137447886e90cda 0x21ea05ac8db09c2 0x1d1444480b5024a 0xc02c8071120e))))) (q (q (q (q (w 0xe2bc8015018e 0x212a02cc28b0769 0x4414840b588c2 0x165418340c785ce) (w 0x14041b586b50236 0xb9c52f85c31176 0x119c30181ef0742 0x1f0428787828197)) (q (w 0x3ce489853115c6 0x2d423080cb00e2 0x32e3018a2b0ef6 0x14ec3dd8afd14bd) (w 0xb9a08dc84f0eea 0x80c079408f811e 0x282079c6031456 0x3cc403887b16ae))) (q (q (w 0x46c142808f00e2 0x28ac1d088bb0196 0x180c2bc861305e6 0x23e00a800314e2) (w 0x87a02cc31500b1 0x97451c40cb810e 0xa7a08dc20301e7 0x2a9406f828106de)) (q (w 0xf9445d87a11682 0x27dc59986bb0742 0x46c43e87ff16ae 0x1eda06fc01501e6) (w 0x95440c864910de 0x14b4024801701da 0x2c9c4fb8b33085e 0x1be407981491226)))) (q (q (q (w 0x1d1415988f10e06 0x1d14444847b120e 0x12606f8071120e 0x21ec403889301b5) (w 0x1e82024c04901b7 0x441738511053a 0x3cc06380710406 0x12606d8049002a)) (q (w 0x58c1ea83f70935 0x1c406e80e509aa 0x158c26d84ab124a 0x2d7c1548a6f08e2) (w 0x1fdc427884b1066 0x2d5c385861310a2 0x36e47886e90cda 0xacc05683f713a1))) (q (q (w 0x11cc250849b115e 0xf5426b84d507b2 0x118409489ef09b6 0x1c0c37481810a5a) (w 0x524483874511e2 0x2ccc00b80dd002a 0x11c57340df93ee 0x1d3c075836d06de)) (q (w 0x1ffc41c80591346 0x52400b80df10fa 0x2d5c35d89f71666 0x63206fc63b0caa) (w 0x20f4065823d01ce 0x201c449877b10f6 0x20e2073c8f10cda 0x137407682b30f8e)))))))) (q (q (q (q (q (q (q (w 0x11ec07a871701a6 0x37c00b80711112 0x39c4fb8b330292 0x241c381874501b6) (w 0x124047801511e2 0x36e25289ee811f 0x12943d940df9096 0x31c03889f701ea)) (q (w 0x8f43e640e781be 0x136c37480dd110e 0x236c478820f01e2 0x224c3bd887b107a) (w 0x23c06f80e7100e 0xa42024c049002a 0x7f42c8408f8846 0x29ac46683d909b6))) (q (q (w 0x1cea06fc6eb0e2a 0x201414840e78852 0x72c073857081db 0x3b408481070662) (w 0xa142a440e78b52 0x1b0c49d88e7031a 0x22c079846101be 0x21e206fc3a11176)) (q (w 0x1d6c12b800f021a 0x3b407383311376 0x22c06f85a70b52 0x5402483a11176) (w 0x22c417854c801f 0x23c437483a11176 0x21fa007c00f00e2 0x39c076875b0662)))) (q (q (q (w 0x1cb453340df8b52 0x1bcc43f8af50b92 0x25ac21485270e76 0x41c0478ab281cf) (w 0x39c50d8256811f 0x25ac04788010852 0x21fa047c0df1316 0x183c54d85b31436)) (q (w 0x269c3198635138a 0x1aec521836b1762 0x54007808f16ae 0xb9a007c0f30092) (w 0x287412b842310ee 0x13a047c5651436 0x3c047404f82ae 0x2a3a007c049002a))) (q (q (w 0xe8445d808b050a 0x20bc45940df81e6 0x2a82073c8f10dd2 0x1c2c23081f905d6) (w 0x19241f08b570e6e 0x1f7407380870102 0x3b647886f907c2 0x20ac0e980e31249)) (q (w 0x1fc191836d06de 0x2cc437e87a1010a 0xe8445d8407004a 0x1aec3ff887d002a) (w 0xb5a071c84b16ae 0x6c3a5847309ba 0x4cc0c4865d0a4a 0x241c3a287ff1096))))) (q (q (q (q (w 0x2a7415883c681e7 0x2be41e2859b0bc2 0x18cc2e185f90e7e 0xdac1b6836f0c6a) (w 0x1bf4042807f14b6 0xe8445d8025050a 0x1cdc3a280e300e2 0x212c3ff8b57120e)) (q (w 0x3c06f888110fa 0x206443784c6801f 0x21c0a0818914ca 0xdac52f40878102) (w 0x22ec071c6fd01bf 0x3e00780150742 0xbaa020c0411249 0x2ab432483c508b2))) (q (q (w 0x13843ee8a7d0102 0x3d42a585630196 0x212c419811f07c2 0x1c2c42887f710aa) (w 0x23c437c866d16ae 0x26e42b48b6e820f 0x50410683110ea2 0x158c087876b00aa)) (q (w 0x23c433682ad01ea 0x15648387450c9e 0x2d5c39b83790d79 0x7942398ac08213) (w 0x2a442c884d101ba 0xe52086c5a707d6 0x172c31489c715fa 0x17410b860d134e)))) (q (q (q (w 0x9dc019850a8237 0x57c0b9816d0ff2 0x26842de8ab30e76 0x108c4e085ed111a) (w 0x157c086811b0b92 0x46e4dd811a8067 0x42413d803314c6 0x1ec12e87811176)) (q (w 0x20cc5af80b509b6 0x3c30987f71096 0xce00a85790092 0x172c31481710729) (w 0x269c5aa84870976 0x1ee02e82170c1a 0x15c2084c9bb14c6 0x2a6c33e81cb1266))) (q (q (w 0x3e43dc822f150e 0x28408487bf10ca 0x184c41c87f30f7e 0x28600a8b570af2) (w 0x11cc57689d70521 0x157c2f185e70bf2 0x26ec148810881f3 0x28415680f90213)) (q (w 0x3c01989070e8a 0x77a019c0150092 0x249404385e10abe 0x106445884c3097e) (w 0x27542fc860d138a 0x11c45068765102a 0x2adc3cd84dd01ce 0x20cc3f987bf0f66)))))) (q (q (q (q (q (w 0x1cdc3858839107e 0x1d1447886e916ae 0x1eea043c071120e 0x1e0409a885301f6) (w 0x5942388a0d0eca 0x21443fb884b0356 0x136c0998b570e16 0x28603880150036)) (q (w 0x64188864905e9 0x43c44f8141037a 0x158c02280a1055a 0x1d1404380f50a96) (w 0x23c4483866d0c9e 0x184c2bc803300e2 0xce0078049002a 0x1bc44f5857b0171))) (q (q (w 0x192c41485c7124e 0x22a43b8836d06de 0xfdc18785f91712 0x205402e85eb138e) (w 0x159c2868b0d1376 0x23c437487370d76 0x210c25e89070e8a 0x21941ea87f3107e)) (q (w 0x1efc5ab870b08e2 0x6b423888bb0956 0x20fc41987f30f66 0x21e5ab870b1072) (w 0x1e740ec80e50081 0xc3c1a38b891152 0x26ec1fb88530bd6 0x2144286811b161a)))) (q (q (q (w 0x1c2c23888650fee 0x136c45d801516ae 0x21c4258b5f04ba 0x12400780330ace) (w 0x2cec3254041802a 0x27bc238823d0956 0x2d5c385850d0252 0x23c433680cb032e)) (q (w 0x165400240a187ee 0x203c56e8581062e 0x26b432781bd0386 0x28403d40b9920e) (w 0x159c00a89bb0522 0x2e243f587a08143 0x21fc2f5830f068e 0x2a6c4dd829110ca))) (q (q (w 0x2e405081970f82 0x3c02480870082 0x10600a80330ace 0x210c41c87f301d9) (w 0x3fc2e285d2810f 0x2c142be83c710de 0x154079888110fa 0x83400c83110c92)) (q (w 0x227c0228141037a 0x3d42a58563021e 0x1c40698107010e 0x19b432786550082) (w 0x23c4483863b0e6e 0x54309803316ae 0xce00780490a1a 0xcc007897b0091))))) (q (q (q (q (w 0xdac09c83bc8083 0x1b0c4b28a5f03de 0x136c41287150e1e 0x8fa02ac83905ce) (w 0x1c402a80f5094a 0xcc00780490082 0x54c05b4041802a 0x20e43f980c300e2)) (q (w 0x35a02ac50d1086 0x29c2043c20d037a 0x25dc47540a18732 0x23aa05bc8f10cda) (w 0x45c01b40c38a9a 0xe6c3958ad30eb6 0x34e1cc894b0aca 0xa4c43d839b017d))) (q (q (w 0x27c42540bf93ee 0x1c407a80bf0cde 0x27fa04fc0a101a6 0x27c050c8391306) (w 0x84c475409f8732 0x22ea05fc8f10cda 0x14041cd84d71766 0xe6405f8b770ef6)) (q (w 0x2fe06e88f10dd2 0xdac0d980670045 0xd14280890d0f82 0x2e0c3d083fd1396) (w 0x2fc43d887d0ffe 0x37407a80e500e2 0x12ca011c09f016e 0x13544b4803f0182)))) (q (q (q (w 0x136c5488345149e 0x39433b80710f3a 0x212c06180dd01ea 0x8c42887f7109e) (w 0x640814023813e 0x2dec5c18141100e 0x24944fb89770606 0x193c478866d1166)) (q (w 0x8c201fc2ad120e 0x91c478866d0426 0x11c24b86891396 0x6fc07580f11666) (w 0x204205bc1490e9e 0x21f41fe837b03a2 0x190c35880b7110a 0x6fc123804712f2))) (q (q (w 0x524599874f1396 0x241c3a28579074a 0x2de07880eb055a 0x1b441f484eb02e9) (w 0x117c59d8a650db2 0x14fc1cd88bb0116 0x226c403889310f6 0xfc07a80f1016e)) (q (w 0x27c5ab870b0af2 0x29ec2d2403f8046 0x26640cf805b0c7a 0x212c29f8a6f0196) (w 0x21443fb8859109e 0x1c2c3368023007e 0x8e1cc8b5711e2 0x2ada01fc3990141))))))) (q (q (q (q (q (q (w 0x8c01f405b8732 0x91c02382068047 0x272c0c6803f837e 0x27e07880eb0e9e) (w 0x514370842108a9 0x48c22f8b3b14ca 0x18ec49d88eb0116 0x3ac07a850d0af2)) (q (w 0x29fc4c240a181e2 0x136c5af40b787b2 0x117c09980b709ae 0x23c4374839b1176) (w 0x3d403880a101ba 0x121c01b40a18046 0x19401bc4d509ae 0x28605080c2816f))) (q (q (w 0x63411682611021 0x1d14478866d0e9e 0xab4483864f0c72 0x18cc4d485f2817f) (w 0x2bcc5aa838f0366 0xe6c45d80bf0266 0x3ac07280710f42 0x2214011857901ea)) (q (w 0x2843ff884b10fa 0x15d44d4887e817f 0x90c0f88a31071e 0x19040d986450d02) (w 0xc4c56f80190c7a 0x4cc0a08af30636 0x24943628303008a 0x241c32780bf1166)))) (q (q (q (w 0x21f442587ff055a 0x2fe2bc80a1110a 0x34e06180c183ae 0x8fa06bc39912f5) (w 0x81403840ed89c6 0x304069888501da 0x135205fc023017e 0xd1428089450592)) (q (w 0x50404383028183 0x1e82043c2ad15de 0x3d407280710182 0x30642582ad01ba) (w 0xefc1a1809910fd 0x1dcc0da835506d6 0x640438a3104da 0xc0c0228af3061e))) (q (q (w 0x304459892515de 0x1954050884b055a 0x241c31d864f0e8a 0x26fa00cc0bf0af2) (w 0x39403887a10a02 0x21fa043c0dd01ea 0x2a7c50683450ee6 0x277c26d82bd1462)) (q (w 0x35c038823f1166 0xe6c45d80a1010e 0x6601180bf0032 0x10941cd80ab1175) (w 0xdc26a84950fea 0xe643df883912d2 0xe64011812701ba 0x6441c80c30032))))) (q (q (q (q (w 0x8dc3dc40378732 0x239c0c68a770266 0x22ec2db8a6b0dd6 0x2a4426b83d90736) (w 0x21e02d83991072 0x130c03189270da1 0x236c37484dd09c2 0x21c03888f10ca6)) (q (w 0x20fc41c802301ba 0x16c3df87f31066 0x30c00c8399006e 0x661cc80191072) (w 0x21da011c6050ecd 0x140437a40378a0e 0x88c20680a880b7 0x16344f985270062))) (q (q (w 0x362031ca050b26 0x241c3a2827103c6 0xefa043c63b1276 0x28613d826713a6) (w 0x21c0f182db0bc5 0x79c532871d0142 0xc3c0e0810f03d6 0x50432787450caa)) (q (w 0x241c31d86c5030a 0x64c2bc82ad0692 0x2b6c1cc833301ea 0x129a043c0190002) (w 0xf6c1f187610862 0x23c437c875311b2 0x17e454e40ab809a 0x53c31482af017f)))) (q (q (q (w 0x19bc25f83e3068a 0x1340558a6b09b6 0xd2447886e91036 0x1dd42308199175a) (w 0x21c42887f71096 0x2b6c1cc833301ea 0x2862061c0190002 0x2d45c9814309ba)) (q (w 0x21443fb884b0eea 0x3d404380c30692 0x456d83990666 0x284a043c8eb0032) (w 0x299411686430e3a 0x272c1ab83550282 0x19544838745055a 0x30e0f581bd0c76))) (q (q (w 0x30c160818506a1 0x195449d81930142 0x3d4362830f0c76 0x241c327810f055a) (w 0xe64199800115b6 0x2b4c20a802a8187 0x1d841ec82b91192 0xc3c2fb847314fa)) (q (w 0x79418183010546 0x26ec01b805d0bb6 0x241c37c864f14e2 0xccc07a819311e2) (w 0x6c42b2800115b6 0xae1cc80870032 0x10641ec87990edd 0x2e0c3bd881b14d6)))))) (q (q (q (q (q (w 0xde45d81850292 0xbc27189d90655 0xe3c15588850aea 0x6743e087a114e2) (w 0x2bac5628a310332 0x1d5433686e9006e 0xccc07a8b5711e2 0x640008adb0732)) (q (w 0xac04385651176 0x1ba45e2402f8736 0x3d4575813311e2 0x242c26e80aa806f) (w 0x2bac37481431036 0x2d4043c0f511e2 0xac427884b0eea 0x456d83990666))) (q (q (w 0x6401787f710a2 0x43a00cc39b1176 0x2b6c19980c303da 0x118a015c3990002) (w 0x120a017c28304fe 0x2ae2f385e30952 0x194a05ac473017d 0xfa03bc46700ee)) (q (w 0x5c4e5874f01d6 0x1b84210881a807f 0x3040918b3b14ca 0x23c4374818901e2) (w 0x18ec49d89070e8a 0x2c1418140bf828a 0x10c43c40c38a9a 0xf1c18982db110a)))) (q (q (q (w 0x1f0c56e822d0422 0x2ac0f181ed0d22 0x299405f871d0de2 0x5140a081890246) (w 0x143431d893b0e8a 0xab406180f501e2 0xe6c45d89070c9e 0x2212021c3990032)) (q (w 0xa5c31c887f0132 0xc3c16c83bf0c8a 0x25e456e81b70aea 0x1e1403f836b045a) (w 0x1ffc43e8b050f42 0x234c0c689cb0e9e 0x30c072804308be 0x23c433688bb0732))) (q (q (w 0x641cd89070c9e 0x9ec5364043855a 0x2ddc18781b70f86 0xc0c56e87890312) (w 0x2344592897100f2 0x193c45d83990292 0x1e61568019120e 0x228c44d83fd06f5)) (q (w 0x26431c812c8133 0x2b7435882d90182 0x6fc116826d0c7a 0x1d3c07580f100fe) (w 0x117c492818d1396 0xe94156804300f2 0x193c478866d1176 0x10e1cd89070e8a))))) (q (q (q (q (w 0xbe1a9802f11d1 0x214061888110fa 0x5140a888b30a9a 0x24ec483864f0266) (w 0x1943d040798c76 0x1c44df82c713ae 0x24942b180dd01ca 0x23c4336807908be)) (q (w 0x2dec2ca805a80cb 0xa342b083130b02 0x8b4141871d05fa 0x1a443e18a6506a6) (w 0x624078888716ee 0x234448389ad0c9e 0x201c1cc801912e2 0x214017405b8292))) (q (q (w 0x224c02d88b30606 0x5240a288d112e2 0x24ec483864f0732 0x1e82017c0190c76) (w 0x70c0be405b817a 0x16042cb888480f3 0x26b44408b0500b6 0x1c403c845f120e)) (q (w 0x3ac07880e500fe 0xbc492818d0ac6 0x22ec1cc804300ca 0x641cd88f10cda) (w 0x20e42db8bc4805f 0x10e45d81331306 0x20e202dc4f10241 0x1ba4021806588be)))) (q (q (q (w 0xe6c1cc88bb11e2 0x2de4015402f805e 0x2202015c39b1176 0x6447886e9178a) (w 0x1a42021c1850266 0x10c04cc1ed04a2 0xccc56d80f5030a 0xe6c483864f1176)) (q (w 0x10e1cc802f0002 0x16045dc85970659 0xa9413080790d52 0x2c1418183011686) (w 0xe641d288810ffe 0x2b1448389ad0c9e 0x1fc04288f10cda 0x10c055c0f515d6))) (q (q (w 0x674015839b1176 0xccc0008adb0032 0xba021c399005e 0x264475402b8056) (w 0x2b6c07a818511a2 0x241c32780430666 0x641cc802f0002 0xe6c05588ba8087)) (q (w 0x2b6c00c802b0086 0x6741cc83330002 0x190c30d402b805e 0x1a443e1804b048a) (w 0xbe07580f10312 0x19b442a87f702ee 0xe64419801911e2 0x1da021c8eb0056))))))))) (q (q (q (q (q (q (q (q (w 0x206a025cb570e6e 0x136040818d009a 0xaa440d8b3b0841 0x1345ab870b0312) (w 0x1de478866d0dd2 0x22cc040c77511d5 0x26ba021c02b0086 0x456d884b0102)) (q (w 0x215447886e90086 0x196200cc02b0032 0x282015c08d0c82 0x18ec32a86c5061e) (w 0x175437387b08087 0x1cdc46e8aab0336 0x7e45d4408196ae 0x1374230847107c2))) (q (q (w 0xd3426b408d89c2 0x2343c98071025e 0x1f7c4f784db0226 0x23c448b86e90fd2) (w 0xc3c06e8b570e6e 0x2b7415683030a1a 0x7b43ec863b0d46 0x1cfa04cc0190fd2)) (q (w 0xa6c0b1805f0b86 0x44c2968aa30eb6 0xe6c3c689ef08e2 0x1ba43f487d10fca) (w 0x1f8c5378b570e6e 0x643ef88f1122e 0x1a8c1818add0132 0x1fa40f6863b055a)))) (q (q (q (w 0x642b389110fb2 0x2663c6862c80bf 0x2622050c49514a1 0x1484293847314e6) (w 0x2ae05086ef0852 0x1b3c408827f1121 0x23d405587e314de 0x65402d863900e2)) (q (w 0x15e41d287ed0132 0x1f6415687d10fca 0x241c3a2863b0d46 0x11c44f784ab09b6) (w 0x643ef88f1122e 0x2fe3ad8b00817b 0x241c3a2886501f2 0x1bd40218ae08183))) (q (q (w 0x139455187930606 0x23c437487d10fca 0x2d5c39b863b0d46 0x2a6c580404389b6) (w 0x1f8c0cd88650f62 0x293c02180710182 0x27bc23884db017a 0x1f64156805f0f1a)) (q (w 0x1f7c48888f1122e 0x1f9402940438032 0x1c1202fc0510fd2 0x16c4e684eb0096) (w 0x3dc04d8a7c8097 0x13dc5898b4300f2 0x18ec35181ed07c2 0x1a7a02dc907135a))))) (q (q (q (q (w 0x1e343ef89ef00be 0x1f5c021805f8032 0x2aa021c0190732 0x14c03887e911ea) (w 0x136c3f287ed0132 0x241c3a287df13de 0x2d449e40798f1a 0x179a04cc0a1128a)) (q (w 0x24d438d84bf03c6 0x1c404684e10d9e 0x1f8c03c83450132 0x6cc3d8819b0a6a) (w 0x245c37484db0fca 0x1d145ab873711e2 0x1e3432984ab120e 0x26600c87df13de))) (q (q (w 0x6d43258aab14b5 0x180204dc7e502ce 0x37454e8aef05b6 0xf6426884d708e6) (w 0x14d41e589350e9a 0xab43f2809b0f62 0x23c437484db16ae 0x194c255863b0d46)) (q (w 0x28bc040409b93de 0xe6c45d809b0336 0x139427984f500e2 0xab43c680990f26) (w 0x643ef89ef0fb2 0x822021c05f0086 0x994100405f8b86 0x26611a88ba8103)))) (q (q (q (w 0x24a04dc2650745 0x994545409384ca 0x2ae1328ad28143 0x17fa05ac2650aed) (w 0x9944f840bd84ca 0x8613280208183 0x22ea061cb2b1175 0x99458440d3961a)) (q (w 0x36613281d481af 0x1ea2076c26504b5 0x223445d40f384ca 0x40e0008ada81f7) (w 0x26b447581ed16d5 0x643f48001120e 0xa7415041078086 0x1f7c1878793123a))) (q (q (w 0x45bf8add0222 0x1fa40f687d90206 0x11d4310410f8032 0x784034855f0886) (w 0x7b408780698c06 0x1a8c3f4839911d6 0x10c48389ad0c76 0x18ca087c019020e)) (q (w 0x264c2fc884d122a 0x1f8c08183a515ae 0x23ac0f680690223 0x241c3a287690732) (w 0x643f487d9021e 0x2042034c1070086 0x6bc277867104fe 0x1f943e88167122a)))))) (q (q (q (q (q (w 0x1c4a083c9070e8a 0x13ba087c16b02d2 0x1ec448a8107050e 0x18e43ef88d9021e) (w 0xe9431d88fd0d46 0x1f6415688eb0af2 0x64271806900a2 0x643f680430206)) (q (w 0x18cc3078b00820f 0xe9448a8a9b0686 0x169c0bf8628821f 0xd143af829d0227) (w 0x6a408781a2822f 0x1d140888b7f022e 0x40c989070ed2 0x1a43ec810700a2))) (q (q (w 0x1592021c0190086 0x1f5a034c55f15fe 0x6600c83990086 0x1e345ad810300a5) (w 0x1fa43f687e50fbe 0xbcc00c8015172e 0x12c4d689b28087 0x27a025c597120e)) (q (w 0x2bbc12686e100ee 0x217406d89ef009a 0x239c43187fb1092 0x23c4374863b0d46) (w 0xd92026c0430032 0x14e31586290592 0x14c00f882d0229 0x36c4f782ad09b6)))) (q (q (q (w 0xbcc026830f10ba 0x219c3fd87db1092 0x2d5c38587690e86 0x1be4374863b11ce) (w 0x136021801911e2 0x1de5078aa91039 0x11cc03b85210121 0x29f420c84db0aa2)) (q (w 0xf7445f8a2913f2 0x40c5b4832901ea 0x23c4374804d0002 0x10c00c87db10ce) (w 0x6401987d8809b 0x27e00c80328123 0x2c0426a82c9138d 0x136c07f886501ba))) (q (q (w 0x1f7c3c689ef0432 0x1d0c356809f0fca 0x10c31d86a30ed2 0x244156856701a6) (w 0x2a8c4aa4091809a 0x1e344f78471011a 0x1f443f287e90fbe 0xbcc048801f013e)) (q (w 0x2d5c39b870b009a 0x23647886f90dd2 0x6e07a84a50035 0x7c00d80db0fbd) (w 0x10c179808d018e 0x41428b8b008037 0x170c06a85d4811b 0x10642e085b90456))))) (q (q (q (q (w 0x1f7c3c68a29135e 0x40c02685670342 0x1cdc3b486ad1076 0x15fc47886e916ae) (w 0x1da026c0190036 0xca4026807782aa 0x10c00c801b147e 0x6fc07b8a8c8037)) (q (w 0x7b447483031686 0x23a40238942809b 0x2463fb88550f86 0xdbc026880f16e9) (w 0x2cc416c8091055a 0x1aec14286fd00b2 0x18ec351893b16ae 0x7a026c9070e8a))) (q (q (w 0x136c551830f00a6 0x27bc23882fd0606 0x217453482ad03da 0x21243fd886310ce) (w 0x2d5c38582f30032 0x23c4374863b0d46 0x178a029c9070e8a 0x19d206ac56f0ad2)) (q (w 0x22ac048872f0172 0x174c2b6824f086a 0x1cdc00285951782 0xa1431d893b16ae) (w 0x247443e409185b2 0x7c026856b113a 0x1bf402c8b310122 0x1aec30982f30fe2)))) (q (q (q (w 0x14c48389ad16ae 0x14e07b863c809b 0x2124433805b10b9 0x7c071805b8032) (w 0x6c179804d018e 0x2c40dd404d8086 0x5c0df82470466 0x2b7417e8301008e)) (q (w 0x5e0f687c311d2 0xdbc56e836d142d 0x5c42a880f055a 0x362048c2850f96) (w 0x2dd2058c13101a2 0x26ba05cc355045a 0x64433885d15f6 0x1f2a06cc8f10dd2))) (q (q (w 0x28a200bc285002e 0x17e425888b00be 0x35418180530c89 0x17c1568b43045a) (w 0x8ac00b83150622 0x1f0c4748047037e 0x14e142856703da 0xea418a83110171)) (q (w 0x203c44e82ad0122 0x10c309805310aa 0x1cdc35d80d90206 0x1954351893b16ae) (w 0x1d1447886e90c76 0x134081801b120e 0x6427b83dc80a7 0x17e0818907135a))))))) (q (q (q (q (q (q (w 0x222c048c5c303dd 0x2d5c39b805f1102 0x7842af810300b6 0x134029804305e6) (w 0x6404d401b8036 0x138c08c404385e6 0xf43ec404d8fda 0x1e403340538032)) (q (w 0x136c0ca80dd0f62 0x1ddc362836b06e2 0x26543ed87090232 0x6c01e82f30fda) (w 0x6c02982ad0032 0xbcc026801e80a7 0x14c00c801b007a 0x82c0de8178809b))) (q (q (w 0x22a456e836f06da 0x35431d86a31712 0x14e15689070e8a 0x1904339836f06ad) (w 0x17f454081f10d02 0x1a8c07b80ef0b46 0x1b1439188d70d5a 0x138c15687690c76)) (q (w 0x265402681030af2 0x1f6c3ec82f30fda 0x6c01e87e50fa2 0x1143a7404d8032) (w 0x1bdc0e9826d0c86 0xdbc1b68add0c72 0x210435180f701de 0xab431d86c50206)))) (q (q (q (w 0x1f443f28b31050a 0x1fb44ca87d90fb6 0x6c01e82f30032 0xf4028804d0032) (w 0x1ef201ec01b0032 0x42400f86cb1646 0x64424801b05e6 0x1e7a022c03d0c1e)) (q (w 0x237c00f80e50176 0xbcc022841b0822 0x6442482ad007a 0x136c4f7885c808b) (w 0x1141878823009b 0x6406180d31606 0x1492022c01b007a 0x11cc00f84110266))) (q (q (w 0xbcc41b85e701f2 0x2124156801b007a 0x2cca02dc55f0032 0x218420d88df007e) (w 0x6442482ad00b6 0x17e40268628807f 0xab401e88370bc6 0xc3c2af80191092)) (q (w 0x26c3ed8045007e 0x1d9201fc2f30032 0x14c3ec4045853a 0x26c01f8579013e) (w 0x13617980190036 0x27c58080450f25 0x26c06980c31376 0xbcc00c803d0036))))) (q (q (q (q (w 0x6c00c800280b7 0x136c4f787de8007 0x16c0018b011046 0x34c026830f062e) (w 0xf400d809b0186 0xe01f82f30032 0x64148810d00f5 0x1b2026c01b007a)) (q (w 0x1cec0e5857107e2 0x3ec4d089e10052 0x26c02685c90846 0xbcc00c803d0036) (w 0x172c10b40298abe 0x27c01f404d8b4e 0x17e2bc805280b7 0x2834315804d0ae1))) (q (q (w 0xc5c3c98045053a 0x16c3ec805f061e 0x6c04d802916fe 0xfc1798019007a) (w 0x44c31540298006 0xc5c0294045853a 0x1362bc80bb0f26 0x16a402983170009)) (q (w 0x2a6c09f40058af2 0x1f4402680050ae2 0x2c8a002c7e30fca 0x202c506404d8c1e) (w 0x2a6c2b8405380da 0x14f43c9804d00a6 0x1d1c32a86f90fce 0x7c034847b0e92)))) (q (q (q (w 0x1f643f182ad000a 0xfc001802900b6 0x6401e801b0136 0x684580400385e6) (w 0x34c194804d1606 0xf400c80430186 0x2cf2002c0030036 0x45bf80451536)) (q (w 0x26421e4029809a 0x1be402985710b96 0xa439a80690e8e 0x28fc194804d013a) (w 0xf400c883b09d2 0x26c00181030036 0xe1798019000a 0x6c0018a710079))) (q (q (w 0x6fc120400385e6 0x12d4068849e800b 0x194200dc52502f6 0x1f6c3ef80df0122) (w 0xf624884928053 0x2cc45ab87370165 0x1f943ed87e90dfa 0x6400a87ed0fa2)) (q (w 0x10e55782e6807f 0x1360e581c90679 0x6441a80330fad 0x14e51c80338006) (w 0x1f5c024804100a9 0x1060018019106a 0x1c2024c0531472 0x37426d83d909ae)))))) (q (q (q (q (q (w 0x2f44f7880301ce 0x6457d885d0fb6 0x14e024801914d2 0x86202aca3304e5) (w 0x1f7c02dc461050a 0x640248053001e 0xa401f40338066 0x104029800f00a2)) (q (w 0x3e00c80490066 0x56c019c00300dd 0x543ed800f0f1a 0xcc007403f8032) (w 0x258423b80568067 0x16442c581e50abe 0x2241e284c507b2 0x10dc2ca80550106))) (q (q (w 0xcc142888b1782 0x1cdc494891b0df2 0x1db4478814b1572 0x1f443ec805116ae) (w 0x1f7c00c87db0fca 0x3c08184e30f1a 0xfc00c80150fda 0x840608a74802b)) (q (w 0x1cd423989b6807f 0x1be41f0895514fa 0x4a020c10311e2 0x37418682cd05c6) (w 0x26244c6803f0082 0x15fc19483dd0326 0xc1998a3f0672 0x18400c83350ace)))) (q (q (q (w 0x4e00c8329066a 0x7dc0e28ab514e9 0xa74186806b004e 0xc4197812f059a) (w 0xca40c980130202 0xccc00c8a3f0672 0x4e00a8003001e 0xec02e801d0619)) (q (w 0x140c42d812b0042 0x2400680fd01a2 0xce419481930026 0x3c1998019147e) (w 0x4e01980150006 0x4c51f80110d4d 0xccc00c8a3f0672 0x4600a8003001e))) (q (q (w 0x4e007801909d1 0x2b1440d89b10e69 0xf743ed8afb111e 0x24c200ec0191076) (w 0x86502830d0abe 0x86c11585c915e1 0x1cd423d802103ca 0x64c281805d009e)) (q (w 0x24a401983390002 0x40c48387450eda 0x440018333029a 0x3c1948a3f002a) (w 0x2f02013c0130032 0x1644142859508c2 0x9c06e830b003a 0x1db448d8033066a))))) (q (q (q (q (w 0xfcc1ee88f10cda 0x440018333029a 0x6451f8013002a 0x1cd200ec00f0002) (w 0x84064847b091e 0x40c19c8001061a 0x28fc001833301fa 0x9642f640218032)) (q (w 0x8ac0b780b5014e 0x1ac01081e50436 0x3f4049850300ba 0xca40c9801d001a) (w 0x1db449480330672 0xccc0a689070e8a 0x4c00a80110006 0x760078019147e))) (q (q (w 0xc4186832f0599 0x64c00481ff0202 0x4400e80030666 0x28fc19c83290026) (w 0xc00783330032 0x8ec0d2401d802a 0x1f44728a1b0a16 0xccc0c9808f0aca)) (q (w 0x8c02e806b0006 0xca419c801d029a 0x440018333147e 0x4c00c800f002a) (w 0xa007c34b0007 0x22940014011872e 0x561bf80028027 0xa00cc2390005)))) (q (q (q (w 0x574001401d8bea 0x8e0ac80028043 0xa013c3630005 0xe14001403386d2) (w 0x1060078232807f 0xa024c39d0005 0xe0c001404f86ba 0x15e04b800280a7)) (q (w 0xa02fc35f0005 0x2794001406793b6 0x1b658f800280d3 0xa037c00f16b1) (w 0x1a1400140719412 0x1ee5b1800280f3 0xa03ec00f0c8d 0xb1400140839636))) (q (q (w 0x24651e8002811f 0xa04bc00f129d 0x3c15a409994c2 0xe01c80028137) (w 0x2972007c00f005d 0x1a8c59c809b0196 0x20c4009402f81ea 0x23a44fa4039844a)) (q (w 0x26e142826f04e2 0x20d4007c00f0319 0x27605e8afb10ce 0x2bec007c00f1165) (w 0x19b404e8bae813f 0x27611281bf11e2 0x1f6c478866d013d 0x4441a88670ff6)))))))) (q (q (w 0x26c009409f8026 0xc0568a8c8137 0x16404d822b04da 0x2cc416c836b0d76) (w 0x18ec05780850dfa 0x60c3b68929000a 0x27c5ab8737050a 0xa140fa88390026)) (q (w 0x1ba04dc013013e 0x164037c2470d0e 0x1fa43eb81ed11d2 0x24a400286bb0136) (w 0x1bf459882d90eda 0x1cdc04f82850306 0x2c01316ae 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761313),(1,56826228947471803238989939),(2,8486322028004957380640),(5,98967590600839),(7,708132834340446129927930241038),(8,193),(9,46),(10,1548469),(11,6491138687271034067381513261342767),(12,1417387),(13,542282421675042377043832676467),(14,98415552807026),(15,14362787926),(16,14698111115),(17,14698127515),(18,30225543778783187941187598),(19,12685041819),(20,9187343302511129002014),(21,193128923104871765245213884422),(23,589416584438427735152052024296547075489823),(25,103366039781530),(27,8080065760886765379598),(28,74961887183172102393249824),(30,1121513417150193778),(31,1548445),(32,163830185680906),(33,9187460451088028811378),(34,1121523314499977369),(36,183),(37,4464625532826791755808),(38,1098958582689349746),(39,1548467),(40,15503081502),(41,1548461),(42,6775072593529606585026371066912782),(43,1794187),(44,1441187618577784864),(45,355820107844550686),(46,14228750536),(47,1794253),(49,41210753665565929937455884942554898577),(50,6714858063050825785370),(51,173),(52,2039989),(54,14698561693),(55,50180385232885341968731618868463976482),(56,15168086130),(59,136899735003250),(60,14698045554),(61,15235260584),(62,282280554021248159845097685010),(64,819747502366441519),(65,124259243548786),(67,16617195862011128980187915335732813838),(70,5050854833395951128523527764975646),(71,134155116634226),(72,1999005),(73,78624343506991),(75,163834547757066),(76,14698496157),(78,74961887183172102393258016),(80,8560329705972183662639),(82,127008022642802),(85,8523413684433464639535),(88,294035870223991316621945486165033194930223),(90,515041091128460313579010228271),(91,8523382168583398432918),(93,136903627546777),(95,124256894910494),(99,16711868530),(102,950359589014364275),(103,8486484176280622923806),(107,105565264420911),(112,117659959230487),(116,7084369463005371957271),(118,515041091312986309357598736431),(121,8560329705972183736367),(129,704545),(142,19441987904646748472609581715368853510),(145,166029410197518),(158,1040449172807925874),(165,544978990520606753),(170,136903761535090),(198,1288047087694594062),(199,1288047087694561294),(200,1288046537603203086),(211,19647258394216945615552526),(227,9150449851748313325600),(229,124804368777350),(231,13578425000093626638381),(233,14905419600110310195234),(240,136904365752434),(241,23757373539),(249,103908211286048),(269,1360192643736616998),(274,1116992767508471840),(275,14351922699557398528015),(288,1360122824748253219),(304,14942074387581001416719),(311,1360122824748253222),(318,117269494144196338226946082),(334,136903761952921),(348,136353804386393),(351,1002817873374779577945752330262),(370,1482931),(380,2398324453952643661847),(404,12886179873),(409,12214255649),(410,864771402066083873),(432,1121522762932101234),(480,3210093800229515288601),(494,12885540897),(495,412439344547089440561368749610893110755334),(523,986400482003206258),(551,26599578134329822517215302),(559,355810211233259546),(578,55497297290311987246705503494408912910),(610,1540279456911474758),(613,1540279456911376406),(628,12886081569),(673,930967483754975380807849967688),(677,10551929453568162258958),(678,355810211233259542),(686,1585333595127021600),(688,23757471843),(690,15504007282),(691,15436898419),(696,124806650757288),(703,126456722931745),(731,100059182391311),(759,124808731189362),(769,16712114290),(772,16443416690),(797,432),(799,1116998272919207993),(801,1823976541990764550),(802,14315123789751604543522),(804,1841990940500246534),(807,3449143),(819,3383583),(822,3514655),(842,3837283081693209870350),(855,31435871780642546117820438),(857,10551893420373096783894),(878,118207567044679),(881,2914833287466285522969),(884,3514703),(892,3514711),(894,35738154819616),(895,127006881923186),(922,119859653066785),(930,3449203),(939,74961887183155610859798560),(941,1851565),(944,12617969311018801094687),(950,424),(966,663582),(968,74961887002970943901786144),(1025,360331405596942367),(1032,67133518578307852587661242631723483170),(1038,1121515066552057970),(1067,136903291977842),(1069,55616380669045303061651592),(1082,127006882013353),(1093,1657384041802375215),(1110,105562780344367),(1111,1504246261309063238),(1113,17594266599438),(1115,36573843430029008950460454),(1119,1035945574924869696),(1122,3449209),(1130,1697887849535553558),(1139,3547423),(1140,11142297321521979711530),(1143,1441187618644942880),(1144,428),(1145,1837523629186359375),(1155,420),(1170,17594266632214),(1172,3481903),(1174,3449175),(1175,3383639),(1181,3547439),(1188,14942272545964605792262),(1189,127008022519922),(1192,544971292731113504),(1194,103367400792108542871592982),(1195,2914918847612801171470),(1196,2941271),(1200,26391433527334),(1212,14351814606019314769930),(1216,13872496542212319518776),(1223,1933429),(1224,1998909),(1228,10551947481160811274251),(1246,119311374540934),(1248,14698520730),(1249,544971292731105312),(1262,3247018814125625311254),(1271,5906227232),(1286,1121523315305160857),(1292,2028466291749552971558727704526862),(1295,1117010360835227670),(1296,1044962122311319761),(1304,9664061455),(1311,12886147105),(1312,369),(1314,136905036890226),(1326,1116998272918601785),(1327,16711647346),(1332,12885565504),(1336,136904701296754),(1341,1747451637243011144),(1342,47834259308566),(1346,3246982767184114343958),(1347,14698127499),(1350,411077715827796721407849408258558233034758),(1364,1121515066619011186),(1372,66526628208720),(1380,127558852329586),(1384,105556404985886),(1394,13872496536164938293303),(1396,136899600736370),(1397,17044175241230),(1403,105558351159343),(1405,105557411618831),(1409,864790096045736000),(1410,1035927975088218151),(1418,136903694557298),(1419,435806883542358030672054009992),(1420,1657391190574424112),(1422,111062755410088),(1428,4243161013453393764378),(1432,35737886384160),(1440,1441187618913378336),(1442,515041091276016255618669183112),(1448,1693419988130259031),(1451,413),(1456,123617129618052973334986786),(1481,517963990832963606),(1482,136352327729185),(1483,1116998272918429726),(1504,6979977264),(1505,3246982777081329737760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x26e41a85b70049 0x27e153831105f9 0x40c07a895507b9 0x1cd42bf88f10df2) (w 0x4194803f0036 0x216a053c193147e 0xcc001803b018a 0x5c115830f017e)) (q (w 0x159c05387db04de 0x1db44948b570d76 0x28fc27489070c9e 0x15fc0f68329007e) (w 0x4400280130666 0x28fc01f801a8007 0x1600081930652 0x23c43368123001d))) (q (q (w 0xc02007c76d1252 0x27c4a8827d12f2 0x2bec52e887d0ffe 0x1fc04589070c9e) (w 0x6e008857e802f 0xe600982690071 0x4401c809d12c1 0x3e009800f03da)) (q (w 0x3c43389c3114d 0xc03480110026 0xc54037826e801f 0xe614286fd11de) (w 0x1f943f487db03da 0xb44008800f0fa2 0x24a45ab86bb0006 0x26a007c0130eda)))) (q (q (q (w 0x1fcc41f87d70022 0x2582007c013001e 0x24a4138406f83da 0xb94019409b8eda) (w 0x2b42001c003002a 0xc115806f014e 0x6c00883330026 0x91c0204003801e)) (q (w 0x4457d821b1682 0x2c143ff82610d16 0x24a4075818d00fe 0x1db4492866d0d76) (w 0x4c22f88f116ae 0xe2007c0030266 0x1aec494864f013e 0x1f445ab876d120e))) (q (q (w 0x7b400887db0fca 0x3e009800f0fd2 0x4c3eb813300c9 0x1fea007c00f0006) (w 0x2a3200dc1bf0482 0x1bf402c82f90622 0x21f442e8af711de 0x22c042892501d6)) (q (w 0x24ec00d8b570d76 0x73c0e9401b8c76 0x9ac4a840398e52 0x22c42e8885002e) (w 0x2c0c0298032802f 0x140426a8a0d019a 0x16617c82728083 0x1f7c009805b0fb5))))) (q (q (q (q (w 0x270405b405b8022 0x24ec142805880cb 0x16c009863b1166 0x2044153864480b3) (w 0x23ca037c28304fe 0xbec2ea85e708f2 0x1bc04d8273012e 0x192438d868b03c6)) (q (w 0x21844cc894912f2 0x1d14099879f00ca 0x239c06e80eb01e2 0x117c37187371276) (w 0x2d5c31d88b3120e 0x218c3fd85790026 0x21ac42e805b0022 0x196007801100b2))) (q (q (w 0x199c3858a690ab9 0x21ac032801f0a96 0x5c02d801100b2 0x5e009805b0022) (w 0x283402080191605 0x4cc3cf85010176 0x22cc22f86e301ba 0x2c7200cc0130022)) (q (w 0x1e7c0348067141a 0x255c1e084db0832 0x7c07a8a69150a 0x4402c885d0032) (w 0x5c009805b001e 0x11402f887a8033 0xc4401c87a1057e 0x6241878315062e)))) (q (q (q (w 0x2cc437e873711ce 0x15e45ab863b0036 0x1ffc43e86130022 0x6457d80130116) (w 0x3c0088013002e 0x1fcc012400f80b6 0x4c0088835107e 0x3c3eb80130b6e)) (q (w 0x5e2da8032801f 0x27bc40180dd0db9 0x3a00cc4610a9a 0x8c194400f8092) (w 0xdc0814005800a 0x23cc50c401b801e 0x1c6c0f185e1095a 0x29f41f186430c92))) (q (q (w 0x2e4c0a181470e8a 0x2184575890708f6 0x2bec3fd88630036 0x40c07a801310ba) (w 0xccc00881a1001e 0x3a00dc579001e 0x2bec5754005800a 0x40c19981a101ea)) (q (w 0xc0998013001e 0x6e02480110036 0x3cc07688750ae1 0xabc08e40258152) (w 0x179c26288af07ee 0x157c1ec83f30bc2 0x11ec04080a10b22 0x1d1447886f90dd2)))))) (q (q (q (q (q (w 0x1840584037920e 0x9405a80a9137a 0xe600081930026 0x28842af898f0bc1) (w 0x6c3f1847b0002 0x3c08189070e8a 0xd1c01d80388083 0x401b81dd03b6)) (q (w 0xca427487e50fa2 0x10403a87e3147e 0x18ec49d80550112 0x222c2e188f10dd2) (w 0x2f042ca8b570e6e 0x1e3400282850206 0x3c00983330fbe 0x23201bc01b0fb6))) (q (q (w 0x1ac012829d005a 0x2a405180d701da 0x64c02080370062 0x170c51f832909d2) (w 0x1d45ab87371116 0x1ba431d893b00aa 0x145e0859511e2 0x1f6c142878d001e)) (q (w 0x96009801b0fbe 0x3bc53d82270909 0x52c2718ab91302 0x943f68b97143e) (w 0x23c45ab86e90eaa 0xccc00287e308f6 0x1f4400781030002 0x1f7c00987db0fca)))) (q (q (q (w 0x16024801b0f1a 0x8c3f18b29019d 0x9608180010266 0xca401280490005) (w 0x44002801b001e 0x29a427289dc8007 0x12f445f879f01d2 0x23c02b81ca800b)) (q (w 0x14242098b16801f 0x14c03d881d06c2 0x6e3018633002a 0x6c01f80170c61) (w 0x13400e8093007a 0x78453880c70026 0x18ca00bc0030c06 0x340218857009e))) (q (q (w 0x78400780c7002e 0x6e2006c0030c06 0x3400186030122 0x22b44c881a6801b) (w 0x28fc01486031462 0x18ca007c0030026 0x840218857004e 0x180c0068ae90396)) (q (w 0x7c002800f03c2 0x29c406380e1147e 0x17bc019400d8006 0x18c42d985b50a56) (w 0x102c5a240178c06 0x1ec40e807306c2 0x5c00a8053007e 0xc4e08417006a))))) (q (q (q (q (w 0xc52f4007800e 0x560018857009e 0x10c00381331249 0x3c0068009002a) (w 0x31c00f80e1000a 0x28fc0148a7103c2 0x1602480030026 0x4c2b283eb0155)) (q (w 0x8943ab40078006 0x172402e80070013 0x4c31986350c12 0x42a003c0030c7e) (w 0x362b280a50106 0x343ab81f3000d 0x28fc002863f0006 0x252c00440078026))) (q (q (w 0x1431f8013000e 0x63a003c003147e 0x1bec473802f0b6e 0x2ac0f283d90996) (w 0x4c2b28051027a 0x1e42004c01f0006 0x28fc31f87571786 0x1acc30f8884801b)) (q (w 0x1bec49788e70eaa 0x1bfc2ca83d90996 0x1d6c00581fb1592 0x1594028800900e2) (w 0x7c07082b9001a 0x18fc0018013000e 0x440248a3f000a 0x1ec2e58a44800b)))) (q (q (q (w 0xc5548b15103a 0xc0f08155000a 0x640094007800a 0x3d42718a848013) (w 0x4c42e8009003e 0x21ac41a800300a2 0x71c0094009800e 0x2600380090017)) (q (w 0x21ac43381ed0095 0x4c0018863106a 0x2a004c0070012 0x1e0248009000e) (w 0x26002800300ed 0x18c03c81fb0669 0x64c0028023150e 0xca400484e90002))) (q (q (w 0x160018565000e 0x2c0c00280870e69 0x1c41ee8a6915f6 0xc00985650eb6) (w 0x218c3fd80070206 0x29a445f844e800b 0x264239841907ba 0x40c271800100da)) (q (w 0x1c1948009172a 0x2e46a861e8003 0x1f447381430321 0x15842c086af0e4a) (w 0xc4c18d8b610e3a 0x150c2548760801b 0x1a3c462892d16a2 0x1a54139846908ce))))))) (q (q (q (w 0x2c001800d04fe 0x138c00981ed0b2e 0x25643b0400d81ea 0x9842b0847d0b02) (w 0xc5b081d30e3a 0x7b400583130636 0x23a2007c0f50026 0x175c124843507be)) (q (w 0x3c13f8a411632 0x165c006808500fe 0x1cd400984e301ea 0x218c002857f0002) (w 0x245ca81030ff6 0xccc0d080070652 0x11c0154001800e 0xf8449d827311d2))) (q (q (w 0x22dc3ae80f701de 0x7b42cb8ae50016 0x1fa45cb828509c6 0x43e887db00a2) (w 0xca40098009172a 0xccc27480950006 0x4402480070206 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h55 h56 h59 h61 h79 h95 h97 h103 h110 h112 h117 h125 h126
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3994 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,Z964,(R u34 Z1813 34),(R Z2991 u62 62)⟩,⟨⟨Z315,(R Z4108 u103 103),Z315,Z315⟩,Z1187,Z2083,Z3500⟩,⟨Z546,(R (R Z1366 u31 31) u59 59),Z2259,Z3735⟩,⟨(R Z723 u110 110),Z1534,(R (R Z2616 u55 55) u59 59),Z3902⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1008 82),(R Z1877 u53 53),(R Z3097 u64 64)⟩,⟨⟨Z400,Z4148,Z400,Z400⟩,(R Z1233 u120 120),(R Z2115 u97 97),Z3577⟩,⟨Z606,Z1407,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3787⟩,⟨(R u48 Z787 48),(R u127 (R u95 Z1597 95) 127),(R u56 Z2664 56),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4043,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1070,(R u98 Z1944 98),Z3319⟩,⟨(R u65 Z441 65),Z1274,Z2174,Z3618⟩,⟨Z630,Z1437,(R u63 (R u48 Z2392 48) 63),Z3832⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1663 1) 34),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z275,Z4069,Z275,Z275⟩,(R u82 Z1121 82),(R u56 (R u48 Z2019 48) 56),Z3427⟩,⟨Z515,(R u82 Z1319 82),(R u48 Z2228 48),Z3670⟩,⟨(R Z667 u79 79),Z1478,(R Z2511 u53 53),Z3868⟩,⟨(R u82 Z914 82),Z1763,(R (R Z2933 u59 59) u61 61),(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u98 Z1829 98),(R u126 Z2997 126)⟩,⟨⟨Z319,Z4116,Z319,Z319⟩,(R u56 Z1197 56),Z2093,Z3521⟩,⟨Z558,(R u95 Z1373 95),(R Z2271 u112 112),Z3756⟩,⟨Z735,(R u126 Z1539 126),Z2630,Z3908⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,(R u117 Z1898 117),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z404,Z4165,Z404,Z404⟩,Z1242,(R u34 Z2125 34),Z3586⟩,⟨Z613,Z1415,(R (R Z2327 u110 110) u125 125),Z3799⟩,⟨(R u48 Z795 48),Z1618,Z2682,Z3933⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4050,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),Z1962,Z3325⟩,⟨(R u65 Z449 65),Z1283,(R Z2193 u59 59),Z3633⟩,⟨Z634,Z1444,(R u63 Z2399 63),Z3841⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1719 34),(R u126 (R u117 Z2787 117) 126),Z3954⟩⟩,⟨⟨⟨Z287,Z4076,Z287,Z287⟩,Z1132,(R u56 (R u48 Z2028 48) 56),Z3463⟩,⟨Z522,(R u82 Z1328 82),Z2233,Z3686⟩,⟨Z675,(R Z1498 u125 125),(R u34 (R u18 Z2551 18) 34),Z3882⟩,⟨Z926,Z1770,Z2946,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z981 18),(R u98 Z1839 98),Z3015⟩,⟨⟨Z332,Z4122,Z332,Z332⟩,Z1213,Z2100,Z3540⟩,⟨Z571,Z1395,Z2283,Z3762⟩,⟨(R Z750 u31 31),(R u126 Z1545 126),(R (R Z2645 u119 119) u123 123),Z3918⟩⟩,⟨⟨⟨Z172,Z4032,Z172,Z172⟩,(R Z1046 u53 53),(R u34 Z1910 34),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨(R u1 Z420 1),Z1254,(R u98 Z2145 98),Z3598⟩,⟨Z617,Z1424,(R u48 Z2333 48),Z3816⟩,⟨Z814,(R (R Z1629 u31 31) u64 64),(R Z2699 u120 120),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4057,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1103 82),(R Z1982 u55 55),Z3335⟩,⟨Z486,Z1288,(R (R Z2217 u111 111) u123 123),Z3641⟩,⟨Z650,Z1455,(R u48 Z2448 48),Z3849⟩,⟨(R u18 Z891 18),(R u98 Z1737 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4083,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3473⟩,⟨Z529,Z1337,(R u48 Z2240 48),Z3706⟩,⟨Z703,Z1503,(R u98 (R u82 Z2577 82) 98),Z3886⟩,⟨Z940,Z1792,(R (R Z2959 u123 123) u125 125),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4014,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z998 82),Z1852,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z382,Z4130,Z382,Z382⟩,Z1225,Z2109,Z3560⟩,⟨Z595,Z1401,(R Z2299 u61 61),Z3771⟩,⟨(R u48 Z781 48),(R u127 (R u95 Z1586 95) 127),(R u56 Z2653 56),Z3922⟩⟩,⟨⟨⟨Z176,(R Z4038 u103 103),Z176,Z176⟩,(R u117 Z1058 117),(R u98 Z1932 98),(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨(R u1 Z426 1),Z1265,(R u98 Z2163 98),Z3613⟩,⟨Z621,Z1430,(R u48 Z2384 48),Z3828⟩,⟨(R (R Z826 u79 79) u112 112),(R u95 Z1634 95),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3944⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4063,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),(R u48 Z2013 48),Z3384⟩,⟨(R Z509 u66 66),(R u18 Z1299 18),(R (R Z2222 u111 111) u123 123),Z3651⟩,⟨Z654,(R (R Z1471 u31 31) u61 61),(R (R u48 Z2458 48) u64 64),Z3861⟩,⟨(R u82 Z903 82),Z1746,Z2912,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z308,(R Z4103 u103 103),Z308,Z308⟩,(R Z1178 u119 119),Z2070,Z3493⟩,⟨Z534,Z1349,Z2252,Z3722⟩,⟨(R Z719 u110 110),(R Z1525 u62 62),Z2594,Z3898⟩,⟨Z952,(R u34 Z1800 34),Z2965,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3995,(R u1 Z10 1),(R u1 Z10 1)⟩,Z966,(R u98 Z1826 98),(R u126 Z2992 126)⟩,⟨⟨Z316,(R Z4111 u103 103),Z316,Z316⟩,(R u56 Z1189 56),Z2086,Z3505⟩,⟨Z547,(R (R Z1367 u31 31) u59 59),Z2265,Z3739⟩,⟨Z725,(R u126 Z1535 126),(R (R Z2619 u55 55) u59 59),Z3903⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4022 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1009 82),(R u117 Z1886 117),Z3111⟩,⟨⟨Z401,Z4149,Z401,Z401⟩,Z1235,Z2117,Z3579⟩,⟨Z607,Z1411,(R (R Z2324 u110 110) u111 111),Z3789⟩,⟨(R u48 Z790 48),(R u95 (R Z1600 u79 79) 95),(R u56 Z2665 56),Z3929⟩⟩,⟨⟨⟨Z194,Z4044,Z194,Z194⟩,Z1076,(R u98 Z1950 98),Z3321⟩,⟨(R u65 Z443 65),Z1277,Z2179,Z3619⟩,⟨Z631,Z1438,(R u63 Z2394 63),Z3835⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1666 1) 34),Z2753,Z3950⟩⟩,⟨⟨⟨Z276,Z4071,Z276,Z276⟩,Z1126,(R u48 Z2020 48),Z3428⟩,⟨Z517,(R u82 Z1322 82),(R u48 Z2229 48),Z3680⟩,⟨(R Z668 u79 79),Z1479,(R Z2513 u53 53),Z3875⟩,⟨(R u82 (R Z916 u66 66) 82),Z1764,(R (R Z2934 u59 59) u61 61),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z971 18),(R u98 Z1836 98),(R u126 Z2998 126)⟩,⟨⟨Z320,Z4117,Z320,Z320⟩,(R u56 Z1200 56),Z2094,Z3524⟩,⟨(R Z559 u79 79),(R u95 Z1384 95),(R Z2275 u112 112),Z3758⟩,⟨(R Z747 u31 31),Z1540,(R (R Z2641 u119 119) u123 123),Z3910⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4027,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,(R (R Z1900 u97 97) u103 103),(R (R Z3122 u123 123) u128 128)⟩,⟨Z405,Z1247,(R u34 Z2128 34),Z3589⟩,⟨Z614,Z1418,(R (R Z2328 u111 111) u125 125),Z3800⟩,⟨(R u48 Z796 48),Z1620,Z2693,Z3934⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4053 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),Z1965,Z3327⟩,⟨(R u65 Z450 65),Z1285,(R Z2195 u59 59),Z3635⟩,⟨Z637,Z1447,(R u63 Z2401 63),Z3842⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R Z1729 u2 2) 34),(R u126 (R u117 Z2788 117) 126),Z3955⟩⟩,⟨⟨⟨Z288,Z4077,Z288,Z288⟩,Z1135,(R u56 (R u48 Z2031 48) 56),Z3464⟩,⟨Z524,(R u82 Z1329 82),(R u48 Z2235 48),Z3688⟩,⟨Z687,Z1500,(R u34 (R u18 Z2557 18) 34),Z3883⟩,⟨Z934,Z1780,Z2947,(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4011,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z983 18),(R u98 Z1840 98),Z3071⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4125,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1214,Z2102,Z3542⟩,⟨Z575,Z1398,Z2285,Z3763⟩,⟨Z777,(R u126 Z1546 126),(R (R Z2646 u119 119) u123 123),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z173,Z4034,Z173,Z173⟩,(R Z1048 u53 53),(R u34 Z1916 34),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨(R u1 Z421 1),Z1259,(R u98 Z2151 98),Z3602⟩,⟨Z618,Z1426,(R u48 Z2342 48),Z3817⟩,⟨Z815,(R (R Z1630 u31 31) u64 64),(R u117 Z2732 117),Z3941⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4058,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),(R Z1983 u55 55),Z3337⟩,⟨Z489,(R u18 Z1290 18),(R Z2218 u111 111),Z3642⟩,⟨Z651,Z1464,(R u48 Z2450 48),Z3854⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4091,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2064,Z3488⟩,⟨Z530,Z1341,(R u48 Z2241 48),Z3716⟩,⟨Z705,Z1506,(R u98 (R u82 Z2583 82) 98),Z3895⟩,⟨Z941,(R (R Z1794 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4017,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z999 82),Z1854,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z391,Z4131,Z391,Z391⟩,(R Z1230 u120 120),(R Z2111 u97 97),Z3572⟩,⟨Z599,Z1403,(R Z2300 u61 61),Z3773⟩,⟨Z783,(R u127 (R u95 Z1588 95) 127),(R u56 Z2654 56),Z3923⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,(R u117 Z1059 117),(R u98 Z1937 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z434 65),Z1267,(R Z2166 u110 110),Z3614⟩,⟨Z622,Z1432,(R u63 (R u48 Z2385 48) 63),Z3829⟩,⟨Z830,(R u95 Z1637 95),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3945⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4065,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),(R u56 Z2014 56),Z3390⟩,⟨(R Z510 u66 66),(R u18 Z1303 18),Z2223,Z3661⟩,⟨Z663,(R (R Z1473 u31 31) u61 61),(R (R u48 Z2459 48) u64 64),Z3862⟩,⟨(R u82 Z906 82),Z1751,Z2920,(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z309,(R Z4104 u103 103),Z309,Z309⟩,Z1182,Z2076,Z3495⟩,⟨Z536,Z1355,Z2253,Z3724⟩,⟨(R Z720 u110 110),(R Z1526 u62 62),Z2597,Z3899⟩,⟨Z953,(R u34 Z1801 34),Z2968,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3996,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z967,(R u98 Z1827 98),Z2994⟩,⟨⟨Z317,(R Z4112 u103 103),Z317,Z317⟩,(R u56 Z1191 56),Z2089,Z3506⟩,⟨Z548,Z1370,Z2269,Z3745⟩,⟨Z726,(R u126 Z1536 126),(R (R Z2620 u55 55) u59 59),(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4023,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1011 82),Z1887,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z402,Z4155,Z402,Z402⟩,Z1236,(R u34 Z2119 34),Z3582⟩,⟨Z611,Z1412,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3792⟩,⟨(R u48 Z792 48),Z1606,Z2671,Z3930⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4047,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),(R Z1955 u110 110),Z3323⟩,⟨(R u65 Z446 65),Z1280,(R Z2191 u59 59),Z3620⟩,⟨Z632,Z1439,(R u63 Z2396 63),Z3837⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1668 1) 34),(R u56 Z2769 56),Z3951⟩⟩,⟨⟨⟨Z281,Z4072,Z281,Z281⟩,Z1129,(R u56 Z2021 56),Z3445⟩,⟨Z518,(R u82 Z1323 82),(R u48 Z2230 48),Z3683⟩,⟨(R Z670 u79 79),(R u95 Z1484 95),(R u117 Z2525 117),Z3880⟩,⟨Z917,Z1768,(R (R Z2935 u59 59) u61 61),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4004,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),(R u98 Z1837 98),(R u126 Z3003 126)⟩,⟨⟨Z322,Z4118,Z322,Z322⟩,(R u56 Z1202 56),Z2096,Z3536⟩,⟨(R Z564 u79 79),(R Z1391 u123 123),Z2276,Z3760⟩,⟨(R Z748 u31 31),(R u126 Z1541 126),(R (R Z2642 u119 119) u123 123),Z3912⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,Z1905,(R u126 Z3221 126)⟩,⟨Z406,Z1248,(R u34 Z2131 34),Z3591⟩,⟨Z615,Z1420,(R u48 Z2330 48),Z3810⟩,⟨(R u48 Z797 48),Z1623,(R Z2694 u120 120),Z3937⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4054,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),Z1971,Z3328⟩,⟨(R u65 Z452 65),Z1286,(R Z2196 u59 59),Z3637⟩,⟨Z638,Z1452,(R u63 Z2402 63),Z3847⟩,⟨(R u18 Z887 18),(R u98 Z1735 98),(R u126 Z2799 126),Z3958⟩⟩,⟨⟨⟨Z289,(R Z4079 u103 103),Z289,Z289⟩,Z1141,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3465⟩,⟨Z525,(R u82 Z1332 82),(R u48 Z2236 48),Z3697⟩,⟨Z700,Z1501,(R u34 (R u18 Z2560 18) 34),Z3884⟩,⟨Z935,Z1781,Z2948,(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4012,Z88,Z88⟩,(R u18 Z985 18),(R u98 Z1841 98),Z3085⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,Z1216,Z2103,Z3543⟩,⟨Z593,Z1399,Z2294,Z3764⟩,⟨Z778,Z1547,Z2647,Z3920⟩⟩,⟨⟨⟨Z174,Z4035,Z174,Z174⟩,(R u117 Z1053 117),(R u34 Z1917 34),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨(R u1 Z423 1),Z1260,(R u98 Z2152 98),Z3603⟩,⟨Z619,Z1428,(R u48 Z2344 48),Z3823⟩,⟨Z817,(R (R Z1631 u31 31) u64 64),(R u117 Z2733 117),Z3942⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4059,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1108 82),(R Z1984 u55 55),Z3339⟩,⟨Z497,(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),Z3644⟩,⟨Z652,(R (R Z1469 u31 31) u61 61),(R u48 Z2453 48),Z3858⟩,⟨(R u82 Z901 82),(R u98 Z1742 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z300,Z4097,Z300,Z300⟩,(R (R Z1155 u31 31) u55 55),Z2065,Z3489⟩,⟨Z531,Z1343,(R u48 Z2242 48),Z3719⟩,⟨Z714,Z1508,(R u98 (R u82 Z2586 82) 98),Z3896⟩,⟨Z950,(R (R Z1795 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4018,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1000 82),Z1867,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z392,Z4141,Z392,Z392⟩,(R Z1231 u120 120),(R Z2112 u97 97),Z3574⟩,⟨Z600,Z1404,(R Z2302 u61 61),Z3774⟩,⟨(R u48 Z784 48),(R u127 (R u95 Z1592 95) 127),Z2655,Z3924⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,(R u117 Z1065 117),(R u98 Z1938 98),Z3317⟩,⟨(R u65 Z437 65),Z1268,Z2170,Z3616⟩,⟨Z624,Z1433,(R u63 (R u48 Z2388 48) 63),Z3830⟩,⟨(R u18 (R u1 Z833 1) 18),Z1649,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3946⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4067 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),(R u48 Z2016 48),Z3422⟩,⟨Z512,(R u18 Z1306 18),(R u48 Z2224 48),Z3665⟩,⟨Z664,(R u95 Z1474 95),(R (R u48 Z2460 48) u64 64),Z3864⟩,⟨(R u82 Z907 82),Z1752,Z2922,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z310,(R Z4106 u103 103),Z310,Z310⟩,Z1184,Z2077,Z3496⟩,⟨Z541,(R (R Z1363 u31 31) u59 59),Z2257,Z3726⟩,⟨(R Z721 u110 110),Z1532,Z2598,Z3900⟩,⟨Z962,(R u34 Z1810 34),Z2969,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3997,(R u65 Z24 65),(R u65 Z24 65)⟩,Z969,(R u98 Z1828 98),Z2995⟩,⟨⟨Z318,Z4114,Z318,Z318⟩,(R u56 Z1192 56),Z2091,Z3517⟩,⟨Z554,(R u95 Z1372 95),(R Z2270 u112 112),Z3749⟩,⟨Z729,Z1538,Z2623,Z3907⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4024,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1012 82),(R u117 Z1888 117),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z403,Z4156,Z403,Z403⟩,Z1239,(R u34 Z2122 34),Z3585⟩,⟨Z612,Z1413,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3794⟩,⟨(R u48 Z793 48),Z1617,Z2681,Z3932⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),Z1959,Z3324⟩,⟨(R u65 Z447 65),Z1282,Z2192,Z3632⟩,⟨Z633,Z1440,(R u63 Z2398 63),Z3840⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1669 1) 34),(R (R Z2778 u53 53) u62 62),Z3953⟩⟩,⟨⟨⟨Z282,Z4073,Z282,Z282⟩,Z1130,(R u56 (R u48 Z2025 48) 56),Z3460⟩,⟨Z519,(R u82 Z1325 82),Z2231,Z3684⟩,⟨Z671,(R u95 Z1487 95),(R Z2538 u97 97),Z3881⟩,⟨Z922,Z1769,(R (R Z2938 u59 59) u61 61),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4005,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z974 18),(R u98 Z1838 98),(R u126 Z3004 126)⟩,⟨⟨Z329,Z4121,Z329,Z329⟩,Z1211,Z2097,Z3539⟩,⟨Z565,Z1394,Z2281,Z3761⟩,⟨(R Z749 u31 31),(R u126 Z1542 126),(R Z2644 u123 123),Z3915⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4031,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1037,(R u34 Z1906 34),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨(R u1 Z417 1),Z1251,(R u34 Z2134 34),Z3596⟩,⟨Z616,Z1423,(R u48 Z2331 48),Z3813⟩,⟨Z798,(R (R Z1628 u31 31) u64 64),(R Z2696 u120 120),Z3938⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4055,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1094 18),(R Z1979 u55 55),Z3333⟩,⟨Z455,Z1287,Z2198,Z3639⟩,⟨Z643,Z1453,(R u48 Z2446 48),Z3848⟩,⟨(R u18 Z890 18),(R u98 Z1736 98),(R u56 Z2878 56),Z3959⟩⟩,⟨⟨⟨Z293,Z4081,Z293,Z293⟩,(R (R Z1151 u31 31) u55 55),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3467⟩,⟨Z528,(R u82 Z1334 82),Z2239,Z3704⟩,⟨Z702,Z1502,(R u34 (R u18 Z2561 18) 34),Z3885⟩,⟨Z938,Z1782,Z2958,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4013,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z997 82),Z1850,Z3091⟩,⟨⟨Z361,Z4127,Z361,Z361⟩,Z1222,Z2106,Z3559⟩,⟨Z594,Z1400,(R Z2297 u61 61),Z3765⟩,⟨Z780,(R u127 (R u95 Z1583 95) 127),(R u56 Z2652 56),Z3921⟩⟩,⟨⟨⟨Z175,Z4036,Z175,Z175⟩,Z1057,(R u34 Z1922 34),(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨(R u1 Z424 1),Z1264,(R u98 Z2157 98),Z3604⟩,⟨Z620,Z1429,(R Z2354 u62 62),Z3826⟩,⟨Z820,(R u95 Z1633 95),(R u117 Z2736 117),Z3943⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z2011,Z3341⟩,⟨Z498,(R u18 Z1297 18),(R (R Z2221 u111 111) u123 123),Z3649⟩,⟨Z653,(R (R Z1470 u31 31) u61 61),(R (R u48 Z2456 48) u64 64),Z3860⟩,⟨(R u82 Z902 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z302,Z4099,Z302,Z302⟩,(R u95 Z1169 95),Z2067,Z3491⟩,⟨Z532,Z1344,Z2247,Z3721⟩,⟨Z718,Z1512,(R u98 (R u82 Z2587 82) 98),(R Z3897 u79 79)⟩,⟨Z951,Z1799,(R (R Z2964 u123 123) u125 125),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4019,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1007 82),(R Z1875 u53 53),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z398,Z4147,Z398,Z398⟩,(R Z1232 u120 120),(R Z2114 u97 97),Z3575⟩,⟨Z605,Z1406,Z2320,Z3784⟩,⟨(R u48 Z786 48),(R u127 (R u95 Z1594 95) 127),Z2656,Z3925⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4042,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u117 Z1069 117),(R u98 Z1943 98),Z3318⟩,⟨(R u65 Z440 65),Z1271,Z2172,Z3617⟩,⟨Z628,Z1436,(R u63 (R u48 Z2390 48) 63),Z3831⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1658 u128 128),(R (R u117 Z2751 117) u125 125),Z3947⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4068,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),(R u56 Z2017 56),Z3424⟩,⟨Z513,(R u82 Z1316 82),Z2226,Z3668⟩,⟨(R Z665 u79 79),(R u95 Z1476 95),Z2488,Z3866⟩,⟨(R u82 Z910 82),Z1754,Z2932,(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨Z314,(R Z4107 u103 103),Z314,Z314⟩,(R u56 Z1186 56),Z2080,Z3498⟩,⟨Z542,(R (R Z1364 u31 31) u59 59),Z2258,Z3733⟩,⟨(R Z722 u110 110),(R u126 Z1533 126),(R (R Z2615 u55 55) u59 59),Z3901⟩,⟨Z963,(R u34 Z1811 34),(R Z2990 u62 62),(R Z3993 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
