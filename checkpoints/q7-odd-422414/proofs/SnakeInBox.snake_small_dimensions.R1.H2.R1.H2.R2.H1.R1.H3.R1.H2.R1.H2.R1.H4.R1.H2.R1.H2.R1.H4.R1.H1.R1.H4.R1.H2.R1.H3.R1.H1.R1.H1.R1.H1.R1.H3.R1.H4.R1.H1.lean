import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2424878 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11584834533905444192282) (lf 139104060407996) (lf 141838208024582)) (node (lf 47832446984211) (lf 14564270217) (lf 3440987) (lf 47832446984211)) (node (lf 11342766215) (lf 118761685827734) (lf 105563585773596) (lf 11342766215)) (node (lf 1089971177462849682) (lf 139104127393965) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 7305658333200028598407) (lf 68723839311901) (lf 3350935) (lf 7305658333200028598407)) (node (lf 10330428896601853558792) (lf 15906611405) (lf 3285391) (lf 10330428896601853558792)) (node (lf 3959791659) (lf 12765570287405265141786) (lf 138550948364346) (lf 3959791659)) (node (lf 1499191) (lf 134706483585203) (lf 1499191) (lf 1499191))) (node (node (lf 7453250302387237781643) (lf 4362592315) (lf 3408183) (lf 7453250302387237781643)) (node (lf 102814874558603) (lf 63227757748243) (lf 3342709) (lf 102814874558603)) (node (lf 1450155) (lf 995415378645057692) (lf 138555109113976) (lf 1450155)) (node (lf 35737953558581) (lf 136905641320661) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 5570224147) (lf 1745101) (lf 3293509) (lf 5570224147)) (node (lf 1286297) (lf 14832836821) (lf 3441023) (lf 1286297)) (node (lf 11879653521) (lf 860201) (lf 11879653521) (lf 11879653521)) (node (lf 101717107875993) (lf 136905641107641) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 9799024774) (lf 102816351084699) (lf 210015311609918) (lf 9799024774)) (node (lf 14429659287) (lf 6107521035) (lf 3318163) (lf 14429659287)) (node (lf 1384489) (lf 12691900403601361141784) (lf 138548935098396) (lf 1384489)) (node (lf 4094074931) (lf 7047094321) (lf 4094074931) (lf 4094074931))) (node (node (lf 1138699) (lf 106115557187757) (lf 3547567) (lf 1138699)) (node (lf 14564139161) (lf 1504253957957566478) (lf 3457393) (lf 14564139161)) (node (lf 12550758539) (lf 120960977617050) (lf 133053792796736) (lf 12550758539)) (node (lf 11437260579666835947542) (lf 134156727763122) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 1171471) (lf 96718788228421268288241712) (lf 3522871) (lf 1171471)) (node (lf 14698111115) (lf 133605092909203) (lf 3449251) (lf 14698111115)) (node (lf 1400975) (lf 6376087639) (lf 1400975) (lf 1400975)) (node (lf 66524816023607) (lf 139104933028053) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 14161207443) (lf 712775) (lf 3408207) (lf 14161207443)) (node (lf 1581209) (lf 16443416725) (lf 83572547584016) (lf 1581209)) (node (lf 63225878470707) (lf 16644907208) (lf 63225878470707) (lf 63225878470707)) (node (lf 136902151184565) (lf 1121530463204868280) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 10134560903) (lf 103366643761306) (lf 1056889) (lf 10134560903)) (node (lf 14429642899) (lf 14631395466) (lf 3424615) (lf 14429642899)) (node (lf 12416524455) (lf 119311441666201) (lf 136351656640566) (lf 12416524455)) (node (lf 12416622771) (lf 1657395038596497456) (lf 12416622771) (lf 12416622771))) (node (node (lf 2885902347) (lf 139100906021037) (lf 3490073) (lf 2885902347)) (node (lf 32437539397651) (lf 663625) (lf 3359091) (lf 32437539397651)) (node (lf 12684992683) (lf 1810525) (lf 1753174) (lf 12684992683)) (node (lf 101717107957911) (lf 68727329415253) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 1187983) (lf 11806492703664571351088) (lf 3473723) (lf 1187983)) (node (lf 33537051025429) (lf 1089988771796639890) (lf 3375485) (lf 33537051025429)) (node (lf 4362477613) (lf 7047241799) (lf 4362477613) (lf 4362477613)) (node (lf 66524816023577) (lf 1135041812513849524) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 954848893111279762) (lf 14362935495) (lf 3359063) (lf 954848893111279762)) (node (lf 1417385) (lf 12617996333166656798742) (lf 119856431841296) (lf 1417385)) (node (lf 133602945179827) (lf 199018853187626) (lf 133602945179827) (lf 133602945179827)) (node (lf 9150449853405433594008) (lf 14020102025498824900700) (lf 9150449853405433594008) (lf 9150449853405433594008)))) (node (node (node (lf 13355835527) (lf 35738222026781) (lf 3187075) (lf 13355835527)) (node (lf 14429905047) (lf 6241787981) (lf 3359083) (lf 14429905047)) (node (lf 12416524425) (lf 1794139) (lf 119859250413626) (lf 12416524425)) (node (lf 16443187381) (lf 64329148424243) (lf 16443187381) (lf 16443187381))) (node (node (lf 10403045515) (lf 139101174472861) (lf 3162411) (lf 10403045515)) (node (lf 10537361547) (lf 14027391120) (lf 3506547) (lf 10537361547)) (node (lf 12684992653) (lf 139103053766861) (lf 2031736) (lf 12684992653)) (node (lf 101167352135830) (lf 13724918087124272185396) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 10035389090457605750796) (lf 106115490054320) (lf 3473729) (lf 10035389090457605750796)) (node (lf 1269911) (lf 7852499029) (lf 3539325) (lf 1269911)) (node (lf 4362477585) (lf 196819158614054) (lf 4362477585) (lf 4362477585)) (node (lf 136901614297269) (lf 13872528070710125199416) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 47830433718291) (lf 99135754527527676485877768) (lf 3490135) (lf 47830433718291)) (node (lf 1368103) (lf 119311441649815) (lf 117657945423896) (lf 1368103)) (node (lf 133602945163411) (lf 1024109) (lf 133602945163411) (lf 133602945163411)) (node (lf 1531963) (lf 139104664395965) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 1138823) (lf 103916399648939) (lf 1056863) (lf 1138823)) (node (lf 47832446984199) (lf 1663051) (lf 3473755) (lf 47832446984199)) (node (lf 100616656707719) (lf 118211594469526) (lf 117658213859356) (lf 100616656707719)) (node (lf 1089973376486105234) (lf 16913375404) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 13745036271623) (lf 68723570810909) (lf 3449251) (lf 13745036271623)) (node (lf 10330573028832560988180) (lf 8707854109071898132620) (lf 3375473) (lf 10330573028832560988180)) (node (lf 3959775243) (lf 121510733439131) (lf 117660629778496) (lf 3959775243)) (node (lf 34638441930803) (lf 16376553682) (lf 34638441930803) (lf 34638441930803))) (node (node (lf 15944059559947) (lf 4362592311) (lf 3424567) (lf 15944059559947)) (node (lf 12550627475) (lf 133605092925651) (lf 3375481) (lf 12550627475)) (node (lf 1450151) (lf 1135028616763703452) (lf 1450151) (lf 1450151)) (node (lf 31339772813337) (lf 136905641320629) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 5570256915) (lf 14228750536) (lf 3342661) (lf 5570256915)) (node (lf 1286289) (lf 16443449557) (lf 3473791) (lf 1286289)) (node (lf 864788446778294416) (lf 8121032777) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 136901614297257) (lf 136905574121688) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 1105927) (lf 846779546229620890) (lf 8658067577) (lf 1105927)) (node (lf 100615582834823) (lf 614411) (lf 3514795) (lf 100615582834823)) (node (lf 3288670247) (lf 136903762043093) (lf 105565330604086) (lf 3288670247)) (node (lf 7852171315) (lf 1657395038865129552) (lf 7852171315) (lf 7852171315))) (node (node (lf 1812062219) (lf 139101174472891) (lf 3383707) (lf 1812062219)) (node (lf 119309428007049) (lf 1504253957957533710) (lf 3482023) (lf 119309428007049)) (node (lf 102266125508746) (lf 120960977551514) (lf 136352327729216) (lf 102266125508746)) (node (lf 11437260579666835849238) (lf 16309174450) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 1140973579) (lf 11806492703664705601592) (lf 3359035) (lf 1140973579)) (node (lf 14698373275) (lf 133605361344659) (lf 3473785) (lf 14698373275)) (node (lf 1368207) (lf 778331) (lf 1368207) (lf 1368207)) (node (lf 31339772715033) (lf 139104933028021) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 12013756563) (lf 581639) (lf 3440975) (lf 12013756563)) (node (lf 1581201) (lf 1761367) (lf 100065222246416) (lf 1581201)) (node (lf 11289668611578937106450) (lf 15638003880) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 106115288604825) (lf 136904768684216) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 13355786375) (lf 102816283967642) (lf 8658034753) (lf 13355786375)) (node (lf 118209782145171) (lf 1679437) (lf 3457383) (lf 118209782145171)) (node (lf 15637749927) (lf 136903762043033) (lf 138550679928886) (lf 15637749927)) (node (lf 12685058227) (lf 1990771) (lf 12685058227) (lf 12685058227))) (node (node (lf 5033517067) (lf 139100906021021) (lf 3178789) (lf 5033517067)) (node (lf 32437539397643) (lf 663569) (lf 3391859) (lf 32437539397643)) (node (lf 15906218155) (lf 68725718605853) (lf 138552827412566) (lf 15906218155)) (node (lf 100617327796375) (lf 68727329415221) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 1171595) (lf 12953559225) (lf 3522875) (lf 1171595)) (node (lf 10537361549) (lf 1089990970819895442) (lf 3391869) (lf 10537361549)) (node (lf 3288702993) (lf 196819561496646) (lf 3288702993) (lf 3288702993)) (node (lf 66524279021593) (lf 1135043461982617780) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 954862087519248530) (lf 13423403142) (lf 3408215) (lf 954862087519248530)) (node (lf 1482921) (lf 12617996332616565440534) (lf 1179664) (lf 1482921)) (node (lf 133603213615283) (lf 199018852991018) (lf 133603213615283) (lf 133603213615283)) (node (lf 9150418326558640242840) (lf 14020102025498824900668) (lf 9150418326558640242840) (lf 9150418326558640242840)))) (node (node (node (lf 11208417415) (lf 68723839311931) (lf 3260675) (lf 11208417415)) (node (lf 118209782145159) (lf 7315628109) (lf 3391851) (lf 118209782145159)) (node (lf 15637881001) (lf 12765570287955625001034) (lf 1523770) (lf 15637881001)) (node (lf 16443220149) (lf 1666395641519816786) (lf 16443220149) (lf 16443220149))) (node (node (lf 13624270987) (lf 7084401006900703232156) (lf 3309867) (lf 13624270987)) (node (lf 12550643867) (lf 1728595) (lf 3539315) (lf 12550643867)) (node (lf 15906349229) (lf 139103053766813) (lf 2064508) (lf 15906349229)) (node (lf 101167352037526) (lf 13724936101522781667380) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10035389090457605750792) (lf 178126521466952) (lf 3522881) (lf 10035389090457605750792)) (node (lf 1269903) (lf 14564368595) (lf 3359103) (lf 1269903)) (node (lf 12953460909) (lf 1908841) (lf 12953460909) (lf 12953460909)) (node (lf 106115288719529) (lf 13872528070710125068344) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 30238247673863) (lf 14564270279) (lf 3178841) (lf 30238247673863)) (node (lf 3691323431) (lf 118211661586583) (lf 1245208) (lf 3691323431)) (node (lf 133603213598867) (lf 892973) (lf 133603213598867) (lf 133603213598867)) (node (lf 33539064422427) (lf 139104597410012) (lf 33539064422427) (lf 33539064422427))))) (node (node (node (node (lf 1204359) (lf 103916399648923) (lf 1056831) (lf 1204359)) (node (lf 10268893331) (lf 6107537483) (lf 3490139) (lf 10268893331)) (node (lf 12282290311) (lf 1777753) (lf 1277980) (lf 12282290311)) (node (lf 1089973376620322962) (lf 15906472108) (lf 1089973376620322962) (lf 1089973376620322962))) (node (node (lf 92918464454791) (lf 68723570745373) (lf 3482023) (lf 92918464454791)) (node (lf 12416393367) (lf 6376005707) (lf 3408241) (lf 12416393367)) (node (lf 1342104577746755594) (lf 120960977617098) (lf 119859653066816) (lf 1342104577746755594)) (node (lf 34638441930791) (lf 16376553650) (lf 34638441930791) (lf 34638441930791))) (node (node (lf 24740957921293) (lf 4228341815) (lf 3473719) (lf 24740957921293)) (node (lf 14698111123) (lf 133605361377491) (lf 3408249) (lf 14698111123)) (node (lf 11476983951) (lf 1135028616763637916) (lf 11476983951) (lf 11476983951)) (node (lf 35737953558569) (lf 139104664576213) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 10403094675) (lf 1630279) (lf 3490121) (lf 10403094675)) (node (lf 1581213) (lf 14564368533) (lf 3506559) (lf 1581213)) (node (lf 1466419) (lf 8121032745) (lf 1466419) (lf 1466419)) (node (lf 136901614297241) (lf 136905574121656) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 1543626759) (lf 103366643826858) (lf 1056893) (lf 1543626759)) (node (lf 118207768879239) (lf 120410282221707) (lf 3359079) (lf 118207768879239)) (node (lf 7046766631) (lf 119311441764505) (lf 119858981978166) (lf 7046766631)) (node (lf 7852204085) (lf 1657395038865129520) (lf 7852204085) (lf 7852204085))) (node (node (lf 2885804043) (lf 139100906021045) (lf 3490065) (lf 2885804043)) (node (lf 7969822186296669536392) (lf 1504253957554880526) (lf 3506545) (lf 7969822186296669536392)) (node (lf 1417261) (lf 990912328639266970) (lf 138551351017536) (lf 1417261)) (node (lf 11437260579116744491030) (lf 2007157) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 1140973575) (lf 11806492703664705601584) (lf 3391803) (lf 1140973575)) (node (lf 120409073868947) (lf 1089990970954121427) (lf 3539321) (lf 120409073868947)) (node (lf 96768433111182) (lf 778327) (lf 96768433111182) (lf 96768433111182)) (node (lf 66524279136281) (lf 1135043461982863540) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 14161240211) (lf 5839052807) (lf 3457359) (lf 14161240211)) (node (lf 105563586494608) (lf 12617996333166656897094) (lf 105562780467216) (lf 105563586494608)) (node (lf 102816619602099) (lf 7315677259) (lf 102816619602099) (lf 102816619602099)) (node (lf 136902151184553) (lf 1121530463204868280) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 10134610055) (lf 1548349) (lf 1056833) (lf 10134610055)) (node (lf 12282159239) (lf 6241755211) (lf 3506535) (lf 12282159239)) (node (lf 12416589993) (lf 977398781112287384) (lf 105565599039546) (lf 12416589993)) (node (lf 16443154611) (lf 64329148555347) (lf 16443154611) (lf 16443154611))) (node (node (lf 9597722763) (lf 139101174472885) (lf 3309861) (lf 9597722763)) (node (lf 50029725442059) (lf 5436416017) (lf 3424627) (lf 50029725442059)) (node (lf 12685025453) (lf 68725718556701) (lf 1785946) (lf 12685025453)) (node (lf 828762948696850582) (lf 68727597867093) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 1171591) (lf 12953559217) (lf 3350935) (lf 1171591)) (node (lf 14832345243) (lf 7852433491) (lf 3416479) (lf 14832345243)) (node (lf 4362477609) (lf 196819561496614) (lf 4362477609) (lf 4362477609)) (node (lf 106115288719541) (lf 2039929) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 1237015) (lf 5973352521) (lf 3424599) (lf 1237015)) (node (lf 1482925) (lf 119311441748167) (lf 100065759117336) (lf 1482925)) (node (lf 102816619585683) (lf 199018181902378) (lf 102816619585683) (lf 102816619585683)) (node (lf 9150449853405433495704) (lf 14020102025498824769596) (lf 9150449853405433495704) (lf 9150449853405433495704)))) (node (node (node (lf 13355901063) (lf 68723570860085) (lf 3293443) (lf 13355901063)) (node (lf 7896026202252887867526) (lf 14832738507) (lf 3457387) (lf 7896026202252887867526)) (node (lf 8560118009301034123400) (lf 12765570287955625000986) (lf 133053390143546) (lf 8560118009301034123400)) (node (lf 16443154581) (lf 1666395641519816754) (lf 16443154581) (lf 16443154581))) (node (node (lf 11476885643) (lf 9298010295745849426076) (lf 3277107) (lf 11476885643)) (node (lf 14698127515) (lf 63227757764691) (lf 3178869) (lf 14698127515)) (node (lf 8707709976289488486540) (lf 139103053717661) (lf 136355683172466) (lf 8707709976289488486540)) (node (lf 100617260679318) (lf 13724936103172250435636) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 1204243) (lf 1679561) (lf 3547567) (lf 1204243)) (node (lf 1237135) (lf 14832804051) (lf 3383707) (lf 1237135)) (node (lf 11879686289) (lf 991337) (lf 11879686289) (lf 11879686289)) (node (lf 106115288719513) (lf 13872528070709319761976) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 47830433718279) (lf 15638012103) (lf 3359067) (lf 47830433718279)) (node (lf 3691307015) (lf 118761685926086) (lf 136349643374616) (lf 3691307015)) (node (lf 837769598330101906) (lf 8389501005) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 11584834534455804051498) (lf 139104597409980) (lf 11584834534455804051498) (lf 11584834534455804051498))))) (node (node (node (node (lf 1204363) (lf 103916399583387) (lf 778303) (lf 1204363)) (node (lf 12282175639) (lf 745547) (lf 3539291) (lf 12282175639)) (node (lf 100066833784966) (lf 66526426882073) (lf 133051376877596) (lf 100066833784966)) (node (lf 1482805) (lf 7315726417) (lf 1482805) (lf 1482805))) (node (node (lf 900812294652559497) (lf 106115557187765) (lf 3514795) (lf 900812294652559497)) (node (lf 14563877015) (lf 1504253957957566534) (lf 3441009) (lf 14563877015)) (node (lf 12550774955) (lf 990912328639266970) (lf 1572928) (lf 12550774955)) (node (lf 11437260579666835947558) (lf 134156727763122) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 774704907479523466) (lf 1581121) (lf 3506487) (lf 774704907479523466)) (node (lf 12550627467) (lf 120410953375891) (lf 3424633) (lf 12550627467)) (node (lf 1400999) (lf 1135028616360984732) (lf 1400999) (lf 1400999)) (node (lf 35737953558553) (lf 139104664576181) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 12013723795) (lf 598087) (lf 3359055) (lf 12013723795)) (node (lf 1253521) (lf 16443482325) (lf 3539327) (lf 1253521)) (node (lf 32439284441139) (lf 136904835670185) (lf 32439284441139) (lf 32439284441139)) (node (lf 106115288703129) (lf 136905573990584) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 4764852231) (lf 103366643826842) (lf 8658067521) (lf 4764852231)) (node (lf 12282159251) (lf 13691871370) (lf 3408231) (lf 12282159251)) (node (lf 11879653543) (lf 136903762043081) (lf 1490998) (lf 11879653543)) (node (lf 7852171285) (lf 1657395038864932912) (lf 7852171285) (lf 7852171285))) (node (node (lf 5033287691) (lf 103916399599773) (lf 3473689) (lf 5033287691)) (node (lf 1269787) (lf 663629) (lf 3539313) (lf 1269787)) (node (lf 4094009387) (lf 120410617757850) (lf 119861129461846) (lf 4094009387)) (node (lf 101717107957927) (lf 68727597867123) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 9731956871) (lf 11806492703664705568816) (lf 3440955) (lf 9731956871)) (node (lf 8043618171440365453450) (lf 981902380739747986) (lf 3187075) (lf 8043618171440365453450)) (node (lf 1450033) (lf 942179) (lf 1450033) (lf 1450033)) (node (lf 66524279119897) (lf 1117027414004367540) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 14161436819) (lf 118210990497927) (lf 3490127) (lf 14161436819)) (node (lf 160532187676712) (lf 12617996333166656897046) (lf 117657408552976) (lf 160532187676712)) (node (lf 100617462112403) (lf 199018853187658) (lf 100617462112403) (lf 100617462112403)) (node (lf 7084382990303170461848) (lf 2072701) (lf 7084382990303170461848) (lf 7084382990303170461848)))) (node (node (node (lf 11208351879) (lf 35738222026805) (lf 3162371) (lf 11208351879)) (node (lf 14429642887) (lf 7315497035) (lf 3539303) (lf 14429642887)) (node (lf 15637815465) (lf 1117012018828214424) (lf 117660227125306) (lf 15637815465)) (node (lf 12685090997) (lf 64329148555315) (lf 12685090997) (lf 12685090997))) (node (node (lf 10403029131) (lf 139101174472877) (lf 3326245) (lf 10403029131)) (node (lf 50031738724379) (lf 14027423888) (lf 3473779) (lf 50031738724379)) (node (lf 15906250925) (lf 139103053766869) (lf 1982578) (lf 15906250925)) (node (lf 101167352135846) (lf 68727597867061) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 1187857) (lf 12953526449) (lf 3375425) (lf 1187857)) (node (lf 14832607389) (lf 7852466261) (lf 3473789) (lf 14832607389)) (node (lf 3288670225) (lf 196819561267238) (lf 3288670225) (lf 3288670225)) (node (lf 101717107974297) (lf 13872528070710125199448) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 30238247673875) (lf 7047094345) (lf 3473751) (lf 30238247673875)) (node (lf 12081004712) (lf 119311441748119) (lf 105563317338136) (lf 12081004712)) (node (lf 133603213631667) (lf 1941613) (lf 133603213631667) (lf 133603213631667)) (node (lf 9150449853405299277976) (lf 14020102025498287898684) (lf 9150449853405299277976) (lf 9150449853405299277976)))) (node (node (node (lf 13356032135) (lf 68723570860061) (lf 3326211) (lf 13356032135)) (node (lf 31337759301641) (lf 15906480331) (lf 3506539) (lf 31337759301641)) (node (lf 1400875) (lf 12765570287955624935450) (lf 136351925076026) (lf 1400875)) (node (lf 9002857885867424759956) (lf 1666395090623021106) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 13624500363) (lf 9298023808193998979228) (lf 3359031) (lf 13624500363)) (node (lf 102814874558611) (lf 63228026216531) (lf 3309941) (lf 102814874558611)) (node (lf 11879669927) (lf 139103053652125) (lf 138554706460786) (lf 11879669927)) (node (lf 1515577) (lf 139104933028083) (lf 1515577) (lf 1515577))) (node (node (lf 3422740499) (lf 1745097) (lf 3178821) (lf 3422740499)) (node (lf 10335993998) (lf 16443416787) (lf 3408255) (lf 10335993998)) (node (lf 12953460905) (lf 860233) (lf 12953460905) (lf 12953460905)) (node (lf 136902151184567) (lf 136905641238745) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 47832447000599) (lf 15638143177) (lf 3391835) (lf 47832447000599)) (node (lf 12282306727) (lf 118761685926038) (lf 102265050841116) (lf 12282306727)) (node (lf 1089973376620331187) (lf 8389500973) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 11584834534455804051482) (lf 139104597278908) (lf 11584834534455804051482) (lf 11584834534455804051482))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12322a1c2c505f9 0xd7429c454589ba 0x152626e84568a8f 0x131a22dc42908b5) (w 0x1324253454b8992 0xc4413144c7898e 0x153e1ae83d68a9b 0x154621584db0811)) (q (w 0x130a2a9c4dd09b5 0x137422545558a8a 0x118424484348897 0x124a2abc25b01de) (w 0x156e1ac8559884a 0x10242a9c5530985 0x128a2afc54f0abb 0x158e26d856189ba))) (q (q (w 0x10b22b2c2a304c5 0x1394204442d8916 0x23604683008acf 0x37a2b4c17b0011) (w 0x86c124456b8132 0x15b60cc83d28493 0x5f2246c5610919 0x4cc1fe456f8322)) (q (w 0x112c22b45718262 0x79e0f380f68897 0x932215c42b09a1 0x12ac23645738482) (w 0x11be245846e88db 0x11f2211c4230885 0x1354226444389ba 0x11f622184d0889b)))) (q (q (q (w 0x79a270c4e10811 0xc342a641e783d6 0xc361a6853083d7 0x111a21fc4dd087d) (w 0x132423a4427884e 0x11c626e847088eb 0x11d4235454d8986 0x15de19c82628aeb)) (q (w 0x14e22bcc4d509a5 0x15ee28785270392 0x15f60af815b01ed 0x10da2bfc45f04b5) (w 0xf9a210c0ef0842 0x8ac1074437877e 0x160e06580de8b03 0x222c2c1290011))) (q (q (w 0x37a2c3c0c70186 0x162e063858980a6 0x149c2c6c2430a1d 0x164622684408b1f) (w 0x119a2c9c3bf0749 0x135423f459589ba 0x14aa2cbc47308ff 0x14e22ccc411082a)) (q (w 0x156423b459b8822 0x167e178859d86ae 0x142610d82190a11 0x1024126854909b5) (w 0x149415f8528849b 0x14a61ae835689b7 0x832272c48b09c9 0x6e22a4c22702da))))) (q (q (q (q (w 0x109425445a182ea 0x14ec19985348b47 0x137424c45a58a0a 0x7d407981f08b4f) (w 0x3c407a81f283e3 0x12d626484b483eb 0x12c224cc5610931 0xa7414744dd89ba)) (q (w 0x12c22d4c329065e 0x130c1ee442b8856 0xe3c24c83728963 0x6440cb820e8933) (w 0x13162bc84c48b57 0x112e125844b03fd 0x105a2d6c34b0a69 0x421985af899e))) (q (q (w 0x135425945b181de 0xe7426e84c28b67 0x12cc26a848e89bb 0x2259c39f06b2) (w 0x129220bc419082e 0x16440d644198af2 0x222c8c16903fa 0x72427e45b5818a)) (q (w 0x32c19444fd838e 0x10a621484528b6f 0x1112229c07501bd 0x84c28d45b9884a) (w 0x16f60b285bb82d2 0x7342dfc0e909f5 0x170629c81a10af6 0x119a2e1c35d07b9)))) (q (q (q (w 0x109422c44678ac2 0x11661d683fa884b 0x101c20182190895 0x109621284a88897) (w 0x12a61d6821507fd 0xc9419bc3370aed 0xe6c1bb84588ac3 0x1276255849c88b3)) (q (w 0xf3a249c5b90925 0x12ae20083fb0336 0x126a2bbc16903fd 0x10a40fe449b89aa) (w 0x171617384008b73 0xfda2e1c4030b85 0x73429545c786f2 0x172613d82728a57))) (q (q (w 0xcba2e5c30305fe 0xde41c745cd858a 0x124626484908b9f 0xc0a264c21f0a01) (w 0x98a280c01b003e 0x31406f45d185c2 0xa7614e83288ba7 0xdba2eac1310299)) (q (w 0x124c0d5445988b2 0x6440f741ab86ae 0xf9c08d836a8927 0x12741b945d787c6) (w 0x42d7845e8bb3 0x66c1e9445f84b6 0x5dc0de45af87f2 0x17760bb82128bb7)))))) (q (q (q (q (q (w 0xd122efc2290421 0x2321a1c34304c2 0xc3c1f1408d83d6 0x46c1f3434586ce) (w 0xa74197411b87c6 0x17860bb83aa853b 0xf6a2f1c16f0371 0xebc2a9c4090aa6)) (q (w 0xc6c23f84de8bcb 0xa2422f45e78812 0xde41b74285850a 0x6540cd820c8513) (w 0x17a60bb83a488bf 0x11e2213c42708f1 0x1022272c40909ca 0x135426f45eb89be))) (q (q (w 0xfc4269c40909a6 0x118e231825a87e3 0xd741a9855507b9 0x11e6245847889ab) (w 0x112226fc42909cd 0x6a4273844988ba 0x7417f445d8812 0x87c0ff401d85fa)) (q (w 0x7413982fc8bdb 0x10222f8c3050bdf 0xd741a945638ac6 0x17d60ed81b68be7) (w 0xfea2fbc0690371 0x44c1b545f9877e 0xfd22fdc3eb0227 0x118412d45fd875a)))) (q (q (q (w 0x1186245848484b7 0x12160ff84df0811 0xa9a26fc21504b1 0x3e41aa45ff84d2) (w 0x180e13282aa8c03 0x16ba302c1df07cd 0x10442a745af85ce 0x92612082488a9f)) (q (w 0x220ec41d0001 0x106c000441f883e 0x106e21980ee8003 0x9e2077c43501dd) (w 0x139c204427988ca 0x102627184088867 0x9e2218c48b0861 0x133c21c42798916))) (q (q (w 0x62508000886b 0x96a20ec4890839 0x115420f425b8912 0x9262078248883f) (w 0x11a221cc2870bfd 0x2dc2f6445588fe 0x12260d8856e88cb 0x17aa245c2190495)) (q (w 0xa1c2f344a188fe 0x138e2a88456899f 0xab2273c563071d 0xb7c1d545e78aea) (w 0x4ec1c245ed874a 0x11f418f45ff87fe 0xccc05b83f70c0f 0x158c1c54609843e))))) (q (q (q (q (w 0x182e03482ce8ac7 0xe9a271c4e3049d 0x264180460d8576 0x184609085568c1f) (w 0x184e0bc808f0371 0x139a30ac22b0801 0x9ac15544e786f2 0x115418d426b809a)) (q (w 0x123e2bc848e8c2f 0x186618e859705dd 0x136626c845b04a1 0xfd423283990639) (w 0xe2c23382a68733 0x183e132860e88cb 0xdf61bf837d0aad 0x9321bfc5ff07f5))) (q (q (w 0x2dc1cc45ff8436 0x10941c843998666 0x994181461b849e 0x187e04482fe8c3b) (w 0x188619e833f04c5 0xc0417e806905a5 0xf1416183a28c47 0x18961e383a4878b)) (q (w 0xa9c017800d083d 0x994180400d8556 0xa6c14a836e805f 0xa6e1158210852b) (w 0x84c10881930301 0x3060608210883f 0x6e2313c457049d 0x9a4176462980d6)))) (q (q (q (w 0x18b613482f08c57 0x6da317c28f0655 0x12a4125463182ee 0x77c12c44a98aa6) (w 0xaec14184588c67 0x60a22cc3290656 0x18d60de81bb0322 0x37c18080490c05)) (q (w 0xc3c18582628c07 0x18e610d824a8c6f 0xf922b9c21b0ae5 0x60231dc3cb03b2) (w 0x18f6106821100d6 0x10d620d84350249 0x18fe27084b50735 0xf42320c1750379))) (q (q (w 0xafc31546438336 0xc92272c4e50c57 0x17e214fc2a1053e 0xa7c31b43258672) (w 0x5dc1074645858a 0xf0c0b983a68c8f 0x18dc32283248c93 0x19160658210864b)) (q (w 0x17e41fe82330681 0x8a412c464b877e 0xe6610f83988c9b 0xf92327c11706d5) (w 0xf242eb4651875a 0x6fc1f4465384be 0xebc1fa43e9875a 0x195e12f83408cab))))))) (q (q (q (q (q (q (w 0x19660a881550841 0x196e12d84bf0771 0xb0e16183c10745 0x5f232ec2c905fd) (w 0x10f40b5465f8326 0x10f616d82d282d7 0xe1225cc4790971 0xafc177466184c2)) (q (w 0x198e2b4820e85df 0x165e18d859705e5 0x127a332c165036d 0x4dc1fe466788de) (w 0xd601a80468cd3 0xf92335c2e307a1 0x23c0c1466d8336 0xf62337c1b70376))) (q (q (w 0x1a400446718af6 0x4a410846738036 0x14460e885108ceb 0xdf233bc21f07ed) (w 0x173a1b1c36306ca 0x64c1094365884a 0xb6c1d144258422 0xb6c167467985c6)) (q (w 0x182e16d860a8cf7 0x18aa33ec4710961 0x83a2f3c2690bce 0x15541ab467f82f6) (w 0xf0c1d2455587ba 0x1ac106468182e6 0xa5c1c546838422 0x125423782af054e)))) (q (q (q (w 0x13ea14bc5450946 0x1a160e3857b0626 0x9e0558119004d 0x2ae17e86730601) (w 0xca2343c2890a75 0x174a344c26305c2 0x64c11f45d38122 0x84a346c1350d17)) (q (w 0x19c004468f8366 0xe8c0ca817c8d23 0x95c07646938756 0xb1c2e5469583ca) (w 0x15406e80090d2f 0x1a6618685ad00a6 0xfac2e085470355 0x101c07c81070222))) (q (q (w 0x129c2a583d88357 0x151c1fe8391075a 0xfac1c285390b82 0xacc12a825702b6) (w 0x394075834709e6 0x14da253c14f0806 0x6a40b283ab0b76 0x93c22b843f0b77)) (q (w 0x53c2538527038e 0xca401f81ab029a 0x97412f827d065e 0x99413982fb05f2) (w 0x13ec03a84070806 0x37c04c850f0112 0x16b42e980090192 0x5320d5c30d0d32))))) (q (q (q (q (w 0xacc07c8391029e 0x149c1ad80eb09e6 0x6fc2e081c707d6 0x110425281ad0352) (w 0x100c2de839f0b66 0x22427d8075080e 0x1a6406f80990a1e 0x149a17cc34f061a)) (q (w 0x6fc0e3821504b2 0x112421481a903fa 0x146c0b4839f0976 0xbe408f81410252) (w 0xbf429b82bb069e 0x13ec03a84070a86 0x37c04c850f0112 0x16b42e980090192))) (q (q (w 0x6ae0d5830d0d32 0x170c26684490b75 0xfc31b85390b82 0xc1417b832f053a) (w 0x1d404c850f0356 0x101c00480c901be 0xc342d686990ba6 0x14dc16283aa807f)) (q (w 0xeaa0d5c16502d2 0x71e16283a3032a 0xf2c2d185cf0a75 0xb8c1ce8317096e) (w 0x1c217cc403075a 0x9bc17c819f05ca 0xc3404b830305fe 0x48c09785b085cb)))) (q (q (q (w 0x12ec214820103fe 0xd3c17282bb073e 0x61c0e38537030a 0x56c0af825701ee) (w 0x3ec0a6814f04aa 0x6a40d3807701f2 0x68400585d3080e 0x13cc15980e909f6)) (q (w 0x6ac225852701d6 0x146c05780bd0a0a 0xfc04b80df0196 0x3ee2d68699061a) (w 0xc0c1ff826f066d 0xe7c1ce82bb075a 0x5f41d54185869e 0xa220e3c2c5038e))) (q (q (w 0x168c24e838f054a 0x87c1bc81ff08a2 0x8ea152c4070806 0x100409a82550796) (w 0x98414f84ab07f6 0x14ec2b08337051e 0x534137814f054a 0x2bc00185010606)) (q (w 0x146c0d580bd0a0a 0x6840e38537069e 0xfc04b80df0196 0x16b418686990ba6) (w 0x57c1e580f68477 0x14ec12c83ff02b6 0x85410c821f0a4e 0x3ec0ff81bf0b82)))))) (q (q (q (q (q (w 0xe7c25d84490852 0xd3c11d82bb0646 0x6840d581c70a6e 0x146c05785d3080e) (w 0x37c05e85050196 0x1a64186803f012e 0x112c29340fb8b5a 0x5340b281bf04ae)) (q (w 0x143c08281bd0376 0x32c28d80af01f6 0x25c06f80bd0a0a 0x16b434c830d007e) (w 0x9bc054831681f7 0xc0c17f82e307c2 0x6ec0c182c50746 0x14ea11dc097037a))) (q (q (w 0xdc40c2828f86f2 0x1144227849d096a 0x6ac29b8201069e 0x4c411d850f038e) (w 0x47c0a3812b01ea 0x2bc065851b01f6 0xfc001809701be 0x16b418686990ba6)) (q (w 0x4a420f403f880e 0xa7413d868881f7 0x15ca0c2c30305fe 0x143a0d5c15906ca) (w 0x3242da41c78d0a 0x84c11381808477 0x7540c142a58422 0xd02172c1bd0376)))) (q (q (q (w 0xbe61ff83fd0542 0x69a17dc3a5040a 0x9f4180430d82d2 0x642e4432f84fe) (w 0xba1b2c30305fe 0xcbc1b4402f860a 0x31403480de86d3 0x107e1df83a28807)) (q (w 0x10fe04a808f0011 0x27600180070139 0x6ec0db80950d21 0x129626283f28897) (w 0x9140b3821d03f9 0x10c02285b082cf 0x1161df85e88087 0xe4210ec2690555))) (q (q (w 0x10341c544a78566 0x86c2dc84328957 0x49420e843a898b 0xddc1988614824b) (w 0x47c0578373063e 0x8ac203820d041e 0x1336098812a8877 0x5322a1c0cb0425)) (q (w 0x16141084107820e 0x173c23382a88ac3 0x171a233c2b3050e 0x1366110833309b2) (w 0x101414386070b8d 0x13741ec4573880e 0x101425283d889bb 0x16b609380f6894b))))) (q (q (q (q (w 0x119e203840508cd 0x12961bc835d0949 0x15b61d285ed0ad9 0x149a2dac0550011) (w 0x30c06f45b981d2 0xf62042c0850b77 0x14c2da45bd86ba 0x1726054861e8b87)) (q (w 0x8322e9c1050011 0x8c431e4607832e 0x1a1616e82ce8c3f 0xc822e2c5c5079d) (w 0xa841c24689850e 0x15c434cc3ff07fa 0x100409983848ae3 0x10062b8826105ce))) (q (q (w 0x1a6e2dc82410a35 0x21234ec1bd02ea 0x6bc34d8213028a 0x15406f40858d3a) (w 0x2142e180de8d37 0x2942dc82430a1e 0x181e0c88606810b 0x1a7608a81110299)) (q (w 0xf3234fc0e90b1d 0x136429a43cd8b8a 0xf341fe853b0a0a 0x21c20280cb0bb6) (w 0x4d409b80e10a36 0x6fc082814d029e 0x75c04285b90482 0x146a26cc69f03ca)))) (q (q (q (w 0x90426c85c58b0e 0x14a226cc0850b72 0x9a4156846b0922 0x101c07c83650a2e) (w 0x79428f8049010e 0x6f42dc82410d3e 0x3140368519050e 0x1a7c04380c300d6)) (q (w 0x16e4120808509b2 0x136402a80530012 0x3162218320810b 0x7840eb808501ed) (w 0x75c0f085ad0d3e 0x16e4120851b0d3e 0x2403685ca810b 0x9042e241d78132))) (q (q (w 0x9cc18041e18a4e 0xa1c06284c289b3 0xeb429c853507b6 0x2bc2038405074a) (w 0x6fc18282db05a6 0xaec0d780c9000e 0xacc1438464818b 0xddc29a84f30a8e)) (q (w 0xc0413280f7027a 0xf42038405018a 0x77c08880c9006e 0x94c075825703aa) (w 0xde04c81d703c2 0xde01b80990b95 0x95c07b815d01d9 0x644062c69d029a)))))))) (q (q (q (q (q (q (q (w 0xf405c8037037a 0x26404281d70072 0x1bc0a581bc806f 0x264029800906ca) (w 0x6f201bc0370ad6 0x2140fb81050322 0x154095814c8073 0xc07881150222)) (q (w 0xb8c13783168173 0xb141d182ff0606 0xc02a80df019e 0xb9404280e5000a) (w 0x1404c80b90072 0xe601b8105006e 0xc04010830f004d 0x4cc15c8564827b))) (q (q (w 0x534161812b0522 0xb0c14885648257 0x4ac0b182b9026e 0x35405e80d304de) (w 0x37c00180ed027a 0xf841d140d380aa 0x38c069412b85fe 0x37c09582c5019e)) (q (w 0x77c08280550c6a 0xc00280b90072 0xde0428099006e 0x146c01cc2450a1d) (w 0xa1c15340b9806e 0x41a09ec2b301a7 0x65c10541638d3a 0x41c12b81ef0322)))) (q (q (q (w 0x2409481d78d3a 0x21404b809901b2 0x13ca0f0c5c30172 0x3da0f7c58f01d6) (w 0x824062424582ba 0x2408281bd0322 0x37c06380bb03de 0x2e404285c303c2)) (q (w 0x6f40a28212818b 0x52410841e182ea 0x90c276825303df 0x37c02881e109d6) (w 0x2e406280c30122 0x78604b869a818b 0x78400482c70b51 0x37a172c1290196))) (q (q (w 0x78400480910292 0xf6e05c812906ef 0x6f2276c37908c9 0x2140764517820a) (w 0x3da28cc0c500ae 0x9a2b2c1e903da 0x9e18080210502 0x126c18f843b0b49)) (q (w 0xa1c153846908fe 0x99429a82b3080e 0x9e02b8147004e 0xc7c19883ff0b49) (w 0x31221dc40708c2 0x2405c82e5004e 0x36406182090a32 0x4a41ed80af01b6))))) (q (q (q (q (w 0x2ec1bb40278172 0x9e05c8129004e 0x31c029856b03ad 0x2ec07641d78006) (w 0x31402b800903c2 0x21405c802703ae 0x154082814c80af 0xd4415343778012)) (q (w 0x12b423682890716 0xc6c21d8483093e 0x14ec2d2828706f2 0x14d420384050566) (w 0x7cc0c083e105f6 0x181c10682bb05b6 0x32c280801f0156 0x78434e814d015e))) (q (q (w 0x94c07280c500aa 0x75c02b825706ee 0x2ae01380850172 0x2ac0b180db0421) (w 0x15c12b825306ee 0x21405c802703ae 0x2ae1b280de80af 0x15c04880b90186)) (q (w 0x58e0378212818b 0x9c02b80c3018a 0x185c15640278172 0x101c30c4057880e) (w 0x3161df83fc8173 0x8320ebc1410c0d 0xeb430641f3845a 0xa1c159849886cb)))) (q (q (q (w 0x90c2924377880a 0x90c28943db8a1a 0x1b41d3443b8a5a 0x13c0a644698cfe) (w 0x44a027c1610202 0xf941f3810184fe 0xb8c12f85fa8227 0xae224cc11307a2)) (q (w 0xb4a15bc2b704ba 0xd741c642b9877e 0xbb42ba82a6893f 0x14361158258895b) (w 0xa1c18f451383da 0x188c00282728a33 0x1034276457585a6 0x10341bc856289db))) (q (q (w 0x17ee0ef81b68ac7 0x156e1a7855b0811 0x13ea303c1df07d5 0x185e29c860d860e) (w 0x6541d0806f0305 0x188e12085268c33 0x77c34dc6170a61 0x13cc237813c8d3f)) (q (w 0x99407c8357092a 0xd7401b83010376 0xc1430b85390a62 0x15cc29d4037880e) (w 0x85411b85a5027b 0x50c0ca825901ee 0x18140dd81b901fe 0x3ac06c803703be)))))) (q (q (q (q (q (w 0xde057830501ca 0xda2b9c195036d 0x14d4311803903f2 0x1a7e013869e806f) (w 0x36411d81050376 0xde3118039006e 0x962215c42b07e5 0x9f42f746a18286)) (q (w 0xb1c00446a385fa 0x15ac0f082ff00a6 0x123c1aa46a58132 0x9a415984ec891f) (w 0x14c420384f30a76 0x8dc09c80410506 0x23c0cd800901ee 0x50c0a380df04b2))) (q (q (w 0x3ac07f81050296 0x1a6c303835b0c0a 0xc1401c80370d4a 0xf041a344ed8c46) (w 0x60c194829d077e 0x6dc04781950c32 0x181407284ed0376 0x7e401b86a50d36)) (q (w 0x77c18280390c46 0xe418286a50d36 0x22276c0370c46 0xbfc0dc805300de) (w 0x181e04c856b03c2 0x1a9606f814b0375 0x175612a85d50479 0xefc2ea857d04b1)))) (q (q (q (w 0x1a9e0d981950306 0xf061e082cf0755 0x1264350c19b0d41 0x39435381b70782) (w 0x1a9404780dd03f2 0xdc303869b0c0a 0x188c27680390d3e 0x8dc07b43c1860a)) (q (w 0xf2c0a1825909db 0x1a9c0db80ff0782 0x7e4352808f01ba 0x181c34d860501ca) (w 0xe431180370d3e 0x8dc12c4037860a 0x50c0db43c182b6 0xdc12085b88c0f))) (q (q (w 0xbbc25c839e806f 0x161c2b544b9857e 0xbf413e83ea8b73 0x168604785a08d3f) (w 0x16ec00480c701bd 0xc141f5869a8b77 0x84409486908d4b 0xbdc30546a9841e)) (q (w 0x183630685308c17 0x19522e7c40d0b9d 0x10342e346558816 0xbbe1a482ee8b8f) (w 0x10e228bc09b0a2d 0xd2c31544398696 0x71e12381c68c57 0x139234fc30f0d3d))))) (q (q (q (q (w 0x10540d544e58696 0x157e208855e8357 0x165a2f2c40b0bc9 0x9042ff45978692) (w 0x131612084c48bff 0x11a2256c34d0959 0x1c07d446982f6 0x133e1a584ce81f7)) (q (w 0x17fa2f3c34d0bcd 0x103c26245ff881e 0x1aae0fa864c898b 0xf4e2f683d30749) (w 0x532356c1050c69 0x12422944cd899a 0x75411a82588d5f 0x1ace0ea82588d63))) (q (q (w 0x172a2f1c08f0bc5 0x9c0dc800900de 0x1ade00a81ba8d6b 0x52e0a580dd0375) (w 0x126235cc03903be 0x7e433780ff09da 0x13b60cd803903be 0x14c413482b30959)) (q (w 0x19cc020828309e6 0x6cc06c83ab0576 0x10601c80370132 0x8ec2d2813d0a69) (w 0x10406f813d815e 0x8f40a381050272 0x66c27683bf0baa 0x1ae410a803903f2)))) (q (q (q (w 0xc52020c0e501d6 0x3cc04c866f0cf2 0x9fc089836b0376 0x10409cc60507ca) (w 0xe40ef81f901d2 0x6ea020c0390c66 0x104293419b8226 0x167431540418482)) (q (w 0x101c2cf424184d2 0xbb41ca8352895b 0x152c23a84910a9e 0xacc13482ab08d6) (w 0x13cc29c85370a62 0x12401b84070a8e 0xd7433e82f08557 0xe56203840504d2))) (q (q (w 0xa9c1c5836d09a9 0x13cc29882b304d2 0x130c26585950b46 0x101c202835d07ba) (w 0x3ac02080370a72 0x11ae3118027037e 0x6ec12c80dd0999 0x188c01c81f908d6)) (q (w 0xa9c1b685f288d7 0x168c23685590716 0xacc13482f108ee 0x10142a385390a62) (w 0x13cc0208037080e 0xf406f856b00ea 0x3ac2358053029a 0x3da1b6c6230072))))))) (q (q (q (q (q (q (w 0xd742a0438b8bc6 0x1356202855488d7 0x3ac276c2b309e5 0x1c35a45558c46) (w 0xaf4231459d811e 0x9e429b800d05da 0x27c309846f08f2 0x12b40df8495052e)) (q (w 0x14c413484d506ae 0x101429c854709f6 0x17401c8037080e 0x41407c80410b3a) (w 0x188c074803906da 0x8ec2b5400d8aaa 0x1ad416d805305a6 0x41404c85cb0602))) (q (q (w 0x8ec12f82d280bb 0x172c02e856b04e6 0x2429880530132 0x3401c836d020a) (w 0x1d411d80de80bb 0x9a412084ad0a6a 0xbac2a385370556 0x10407c803700ba)) (q (w 0x3ac01c836d020a 0xb542bf405d8c46 0x105c13c82ed07ae 0x1f404f84790986) (w 0x12542a2829700f2 0xa429484ad09aa 0x151c27d800904d2 0x3e401b8407080a)))) (q (q (q (w 0x3a4020800d0aaa 0xe41b681050c46 0x3da014c0410a72 0x96410a813d0782) (w 0x2640dc856b02e2 0xdb408280ff004e 0xe402e862301ca 0x24014853100a6)) (q (w 0xe41b68105001a 0xa6026805a801b 0xe2c020c5d30895 0x1760b8860680b7) (w 0x5c41e18113036d 0x56c0ea80f680f3 0x3401c8623022a 0x27e047862880fb))) (q (q (w 0x4f62e586190225 0x50c0db86a70271 0x37c043800703f2 0x14c06480e50072) (w 0x14e403e800d0c46 0x4e606c81ba800f 0x1f401c800700b5 0x34311815f02b6)) (q (w 0x14d41778530800f 0xd6c31d405b8a6e 0x168c05c83910b4a 0x14c423b80b7057e) (w 0x14dc02d85350a0a 0x15540a78037080a 0x1e404c8075000e 0x56c07b80e50072))))) (q (q (q (q (w 0x188c03e800d02be 0x65407b40078a72 0x6e429c811300b7 0x56c0af80070376) (w 0x3401c807d0c46 0xe40a181ba800f 0x1e60068257001a 0x188a03ec09f01bd)) (q (w 0x18b4298407980f2 0xe442518471080e 0x340a78037080a 0x1e404c80750aaa) (w 0x1e003835d0072 0x6e2006c28706e9 0x5dc2b64037804e 0xd3c24783f28073))) (q (q (w 0xdf203cc40506f2 0x6bc106409f856a 0x5b407b40b9829a 0x9060ad864c835f) (w 0x89c2a4813f04b1 0x7b40af825884f3 0xa5e16283a283db 0xaae2e384190b9d)) (q (w 0x82a177c1770419 0x6bc0dc436d817e 0xff200dc01b0206 0x101426e437d879a) (w 0xc0c13d85d08717 0xc8c16743cd85fe 0xdf433083ce880f 0x6660cc83cf8d32)))) (q (q (q (w 0x1ada20cc1410a19 0x5d41064017802e 0xebc1ae80788897 0xf3c09b837c80f3) (w 0x11c61018258826f 0x102e20584d30ca9 0x134418e836507e9 0xd962b3855108c2)) (q (w 0x123e1f2866b07d5 0xe720d4c1690351 0xb7c00e442b8856 0x83a1e8c66b07a2) (w 0x49c3414495845a 0x13561ad8650895b 0x14d226ec3bf07c9 0x8ac1064549850e))) (q (q (w 0x15b611583fc8aab 0x612186c0070619 0x10342044185858a 0x1c242457f800e) (w 0x16760b98624890b 0x102271c1c909c5 0xacc273459f8b42 0x15741ec45d1881a)) (q (w 0xee432c84c08abb 0x22c0dd45d3831a 0x178e0ac84a68bab 0x1344303c03f0aa1) (w 0xb3a311c3f30c33 0xf9a2f6c3ab0bda 0x17f2314c3c303d2 0x1c2a845fd8662)))))) (q (q (q (q (q (w 0x18b616a83bc8c57 0x10ca2bbc0070aed 0x181c22b464d807e 0xefc1ff424b8496) (w 0x195620885bc8ca3 0xe7a1f6c36707d9 0x5f2316c39d0c5a 0xd3c1cf466180de)) (q (w 0x137413f864e8cd7 0x9fc310464f886e 0x19f621b84dd0ca2 0xf2c1b5827f07cd) (w 0x5c4312463b8c76 0xf7416b83ba8d07 0x130431642d787b2 0x64c0cb81b68777))) (q (q (w 0x1ad607f866e8d4f 0x8fa060c1290181 0x8fe10782130262 0x1ade131836707d5) (w 0xf94170827f0629 0x144427a46b987ce 0x14ac27b44f589fa 0xba403944f789fa)) (q (w 0x594242406580ca 0xba6001827280e7 0x121227ec2770cb5 0x5cc107448582d2) (w 0xe94037856e82e7 0xd3c25945118746 0x194c35b44b384d2 0xcb6198832c8a57)))) (q (q (q (w 0xf3a32dc3c307c9 0x16f428f46bb8456 0x3d411a86988b7b 0x1a9e353866e8d7b) (w 0x152c1f8838707ad 0xd9c18a438789c2 0xd9e26e84370cf2 0x6ec181801f0b95)) (q (w 0xfc62a884b0803f 0xe8a258c6690d31 0x19a61df84370c16 0xbfc181827b062d) (w 0x1afe1ae83f084f7 0x192360c4990cdd 0x26401b4065833a 0x67600381fe806f))) (q (q (w 0x7f20ffc0070401 0xd3410e41fd800e 0x34e1a580d28403 0x127a10ec4150bc5) (w 0x90c271434d8822 0xe660038398893f 0x14620d4c0070351 0x75413c434b8696)) (q (w 0xd261a484b884f3 0x139a24fc413093d 0x98431744b9881a 0xb462d482d105ba) (w 0xfca271c13301ed 0x15e419a83d706c6 0x17ac20581cf0a96 0x1c10f85e509c2))))) (q (q (q (q (w 0x74c04f41cf875e 0xe341c883b7076a 0x179a04fc3d707ba 0x129a19ac5350a92) (w 0x1aea1b1c4090b46 0x8ac1be829b0266 0x8a411380f68267 0xf5e1bc834c876f)) (q (w 0xfc2159c2b30401 0x5321f8c60d0a8e 0x6dc0dd820301ba 0x96407980ff0cde) (w 0x10aa101c1db02be 0xde41a780f90cca 0x153a03cc079075e 0x82a205c34d098e))) (q (q (w 0x4e4108442b8366 0x16ec06c842a8273 0x112c2e18139020a 0x1c28d82570282) (w 0x12e41d783868273 0x53c09c85370a76 0x3a434d80e50b4a 0xe1e0ba80088273)) (q (w 0x14c06d80550416 0x146a105c1270172 0x82c1f8842b800e 0x1acc12c81bf01ee) (w 0x14e407482030272 0x83409f81b68273 0xde41d7840a827f 0x1a6c0a7853b0a6e)))) (q (q (q (w 0x161404581b48417 0x83c1068279019a 0x56c07b851b035e 0x128c1eb408b84b2) (w 0x22c00385510a76 0x53c09c82030416 0x832045c53904b2 0xe2c28d8165024e)) (q (w 0x17942a3834f000e 0x3dc29d8537075e 0x77434d81d5037e 0x22e101808b0a72) (w 0x146a000c00102d5 0x14dc27d8505039e 0x14e434d83b70a76 0x22c10180e501d2))) (q (q (w 0xf4c13c86308117 0x15f201cc1770072 0x176045825700ba 0x146c00383f10a71) (w 0x9640df81dd019b 0x176045805d0072 0x22e04580390855 0x3bc14c82b504b5)) (q (w 0x74c2e3856302a6 0x3ac27984fb013e 0x154426184d10946 0x157c0c6853b076a) (w 0x1a6c10a835d07e2 0x3a402e808b0a72 0x22e30081b680bb 0x14ec1d785470ab9))))))))) (q (q (q (q (q (q (q (q (w 0x16e204fc5370a72 0x6ec020810500a6 0x26401b802702ea 0x4e607f80f6806f) (w 0x9040dc81bb02da 0x5ac0df809e82d7 0x5ae02e80370132 0x5aa0e7c48d06b1)) (q (w 0x50c31a40398072 0x15f402e816f0132 0x2640dc416b8072 0x5ae02e816b02df) (w 0x1e600380790a39 0x6cc037861d06ad 0x64c337818301f2 0x12441ae816f0307))) (q (q (w 0x1e610a807909c2 0x138424881830115 0x11ac290834f000e 0xd7c2ab408b8a7e) (w 0x1a9c07c835506c2 0xecc1d882950242 0x12741f983f706e2 0xde41a784d10ab2)) (q (w 0x14f428f862b0afe 0x96410a808b00f2 0x1e60b5805d0072 0xd3408580330869) (w 0x168c1aa836f06e2 0x132c0c485450b4e 0x4b42de838b0986 0xd741bc834f094a)))) (q (q (q (w 0x148428e80f7075e 0x7540ed809f000e 0x14e403c81bf0072 0x1e601c842a8067) (w 0x39410a85a50b8d 0x8541f983ad052e 0xde41a6814f04b2 0x128c268853b00ba)) (q (w 0x1e601980790aa2 0x141201cc0390a35 0xde407285a50cee 0x13441ec83ad052e) (w 0xe400385510986 0x1e40df803300ba 0xce29c853b06ba 0xe60ed80f30d69))) (q (q (w 0x4cc27180db0171 0x143435981db06fa 0x3640da405d8456 0x4dc0d7849504f2) (w 0x17412b815b02be 0x3da02ec0330456 0x18940a381270bea 0x8ac02e817705de)) (q (w 0x53c1b1405d8066 0x13cc11a86b30a8e 0xf04075842b01ee 0x1e602e80390066) (w 0x10a410a811f03f9 0x10cc12c8165029a 0x57c07f85f500a6 0x10ac28d80f70082))))) (q (q (q (q (w 0x1a0c30983c100ba 0x33203cc03300f2 0x1e40ee81bf00ba 0x50c2b9869880f3) (w 0x174215408b84b2 0x1afc0df83c0813f 0x75404540cd81ee 0xe406680f5046a)) (q (w 0xcc04f853900ba 0x3fc04c81ba8117 0x1a0c29c80cd03b6 0x17403c808b0856) (w 0x183c1a940338066 0x1c1a784e10922 0xc1428d85470a6e 0x22e02e80790066))) (q (q (w 0xb1413280d30a69 0x3ac17f830109da 0x1c2b3846f0132 0x17404583050a36) (w 0xd2a019c03300f2 0x1bc31a405d816e 0x1440764079837a 0x27e1c3820e8117)) (q (w 0x1492066c33b0651 0x14c2b540d98d12 0x4b622a80d28217 0xb4c12f82db09b1) (w 0x4de15f866a8267 0x12a2099c1330b95 0x27a0a3c55108ae 0x1bc2fb409f8cea)))) (q (q (q (w 0x1ac03683aa82d7 0x5be102825880d7 0x98a0c1c1290425 0xb241d541898d3e) (w 0x1a740fb417982f2 0x24e049869683a7 0x19720eac2e50425 0x124c1d241db8122)) (q (w 0xea20eec3e70236 0x142a101c2dd05ce 0x12841a5420b89ee 0x6400a830084bf) (w 0x2642b5830104e6 0x660038638802b 0x171a131c03f0941 0x13441b9834b03f6))) (q (q (w 0x159c2a8849d08c2 0xde420680070afe 0x171a0fdc287007e 0x1a42139c5250436) (w 0x1cc1b242b5812e 0x17fa039c03f000e 0xfc12f42db807e 0x9ce269827284bf)) (q (w 0xcc4139833103f5 0x7ee01f840d000e 0x1ce10f80b700e5 0x7ee0fd80e50685) (w 0xd2a0bec2c902f9 0x18aa139c5c708fa 0x7a40be42e7807e 0x18141f383a3074a)))))) (q (q (q (q (q (w 0x7ee0fd853a82fb 0x133a144c2870511 0x264349434d800e 0x2321aac1db05fe) (w 0xba4180408d84de 0x5600a8099019e 0x14d202ec05d0a09 0xcc41aa82bb069a)) (q (w 0x195a067c59903f2 0x5942c942e984ba 0xd2c2438429033a 0x542b783a4833b) (w 0xba421b83bf03b6 0x560fd80cf03f2 0x1a8c1d282c90911 0x7e400a8621065e))) (q (q (w 0x33c1df83e3086e 0x133c29a401583f6 0x166c067c5ef0576 0x76e17480070662) (w 0x76e0ed80e50029 0x540ed83bf02f9 0x17200ac1fb03f2 0x1c19885eb08fe)) (q (w 0x14d42cc805d807e 0x59422e850e82fb 0xf341d380750132 0x133c2a982bb075a) (w 0x76e01f80070662 0x7ac29c84fb03a2 0x166400a83050a4e 0x14d40fd817d067e)))) (q (q (q (w 0x76c0e6850e82fb 0x76e01f85390066 0x13ea02ec59b00b9 0x188419f831103b6) (w 0x54182859b00ba 0x17629a81fb02fa 0x85428280b70339 0x1741df82e105f2)) (q (w 0x14d419881fb002a 0x17418781fb0c42 0x3043314015802a 0x17405f800880bb) (w 0x2ec0f0405d8182 0x2fc06b805c817f 0x30600a83430a36 0x17ba0bec5850425))) (q (q (w 0x14ea0cec2dd05c2 0x5428d41db881a 0x7ae01f849e802b 0x133c15d85f10d7d) (w 0xfc2cc85390af6 0x163c19882e90a6a 0x8cc05f805c83f3 0x17600a80c103f2)) (q (w 0x3a42cd8317019d 0x33e02e8331033a 0x8ac34c84b10d55 0x39417480ce833b) (w 0x10642aa40cf80ba 0xc5c2f783a1004e 0x33c0ce83c505d2 0x3a4060805d002a))))) (q (q (q (q (w 0x17602e80e500ba 0x193a045c08b01bd 0x182c04540cf822a 0xe8c17d85d70626) (w 0xba41df8015078a 0x175a08ac0c100ba 0x15b4150863705d2 0x1741df8015022a)) (q (w 0x29419741158182 0x18dc1f1867d03ba 0x188419f83bf0466 0x138c06a829a814b) (w 0x19f41a280a503d2 0xcf4119864b0c42 0x1741df8115067e 0xbba02ec0c1002a))) (q (q (w 0x16bc0048647007a 0x540bb85e90a2e 0xf602e817900ba 0x17401e80450029) (w 0xfc17640158182 0x11601f831e807b 0xc6a02ec03f0639 0xfc17840a5807e)) (q (w 0x45601f82f28183 0xaa20bcc03f0641 0xfc15341dd807e 0x7ee01f82ac83f3) (w 0x1192153c03f08b9 0xfc2a942a9807e 0xba601f84e0855b 0x159a176c03f0bd5)))) (q (q (q (w 0xfc20442ef807e 0xbce01f839885e3 0x9aa17dc03f0c11 0xfc301426b807e) (w 0xc6e01f84c48623 0x156a18ec03f0ac5 0xfc31f431f807e 0xcf601f85d08643)) (q (w 0x12e219fc03f0afd 0xfc1264345807e 0xd3601f8484849b 0xca1aac03f0d7d) (w 0xfc06c4033807e 0xfe01f814681b3 0x18f20a3c4790181 0xd5e286822b03d2))) (q (q (w 0x144c1ab81e90b59 0x15cc1f343578a1a 0xcbc1b5436183b2 0xd8e0ba836c865f) (w 0x6ec0dc8105070d 0x8be117836286cb 0x6e21b1c68d0299 0x199c1b8436d83c6)) (q (w 0x3c4083436f8566 0x10da083c68b0d1a 0x5e2192c669064a 0x1054293437d857e) (w 0x82e27a820a8717 0xb321ccc6a307c5 0x105a166c3c90aea 0x181c313402b8056))))))) (q (q (q (q (q (q (w 0xe9e19b83fe8743 0x14121d4c2bf0229 0xe2c293851b0916 0x1404a8634875f) (w 0xed62d182f08763 0x452039c33300e5 0x176417843b788f2 0xf2605d8210878b)) (q (w 0x196a1e6c1970cd9 0x103431143d783d2 0x1bc0c043d986f2 0x10260f680f687e3) (w 0x49c34c8195079e 0x3d41e586988817 0x10ce23782ee8833 0x101a1e2c2870789))) (q (q (w 0x83e10783ab00d6 0xb74191806d059d 0x101e26d80d8859f 0x10e221ac61907ed) (w 0xabc23144398866 0xb140c042af8562 0xe2c1264181858e 0xbba10cc2470432)) (q (w 0x10d20a3c269028e 0x89420d42478436 0x166c01942238446 0x8962d783288067) (w 0xac606084270351 0xee2194c27f06d5 0x86c12383f305b2 0x2321dcc60709a2)))) (q (q (q (w 0x8cc1e4408d84ba 0x14c41a485348467 0x11c40a643498a6e 0x9a41d443c98afa) (w 0xfce04a83868753 0xd2629b834f0691 0x6c40b680dd0791 0x8cc07640dd8366)) (q (w 0x3dc08b8161091e 0x14c0a6809f026a 0x5b40bb80dd0252 0x21c00181b30362) (w 0x1a9206ec3f3018e 0xb7c169411786b6 0x8ce21e83e7026b 0x33e08780cf0cdd))) (q (q (w 0xb7e08885ab01ed 0xf02060c07f0181 0xf2c35e43c983be 0xf5c08085fa8797) (w 0x6ea080c1710c52 0x77c2fd817181ba 0x177409882de87af 0x5dc0dc81bd0c8e)) (q (w 0x75606581d48263 0x6da16fc0f50c3d 0x25406f417182e2 0x109e06583f380aa) (w 0x40c21ac1e302e1 0x24e00280928207 0x122a00cc40f0031 0x1c10c443d800e))))) (q (q (q (q (w 0x91e00382468433 0x83a20ac4150c35 0xf7c16642038406 0xfe209803e841f) (w 0x91a166c41106a9 0x76431d4247881e 0x83e1df820e86ab 0x33a1e4c3c90065)) (q (w 0x33e079803303be 0x103e1e4835501ed 0x77c04c81bb021e 0x8dc09c44118066) (w 0x6ec20886330d62 0x14c401981df0132 0xe209cc40d0a76 0x104601981df06ce))) (q (q (w 0x1044209c3cb01ed 0xcc29d83c901d2 0x4e6206813905d6 0xf2408781af027d) (w 0x5c429d850d0456 0xcc0ef840d0272 0x9fc1928314821f 0x137433c81bb014e)) (q (w 0x3dc01c80ff086e 0x29e01981df0782 0x29a09cc0f306a9 0xcc0ef86b10a1a) (w 0x33c2078032814f 0x50c0b840cf814e 0xcc0ef80a7019e 0xd8419483e4814f)))) (q (q (q (w 0x77c3608039032a 0xcc1eb85fb014e 0x15f426686328073 0x4041eb81df002e) (w 0x19c00480330072 0xcc0ef85fb0376 0xcc0ef8612802f 0xe600b81050012)) (q (w 0xe424c86a10225 0xcc0ef80a7002e 0x113423f82f2802f 0x1c17382ed09a2) (w 0x146c29b85350a0a 0x394053810f0a76 0x6e409e81ba8073 0xc01981df0132))) (q (q (w 0x1cc2824067802e 0x39429d851b0a6a 0xe6053810f0072 0xaec30285fd064d) (w 0x1d40a38115060a 0x7e4024828301be 0x11b426884750402 0x9a4178860705d2)) (q (w 0x1414298821f000e 0xcc29d851b09da 0x5c06480a7021e 0x5e072803900ce) (w 0x3da01cc4330565 0x5c412080ff04f2 0x3ac01981df002e 0xce0e682ac802f)))))) (q (q (q (q (q (w 0x19e164817b0755 0xf1201dc03b0521 0x1ce0ed8535051e 0x19442fc813b01ed) (w 0x14e42a38670814f 0x4ec2fc40c98b36 0x13b40ee40cf8ca2 0x43e0ac824c8203)) (q (w 0xfe2bd803f0a71 0x142427f82210a41 0xf6134803c8277 0x17ca09ec28703b9) (w 0x12aa09fc269069e 0xefc08d419586f2 0xe2c13184068237 0x73608d80f68373))) (q (q (w 0x77613680fd06b1 0x10dc08d819701ed 0x14441f3411b8ca2 0xb741918340832f) (w 0x46a0efc3ff0746 0x89c0b940cf819e 0x5ce0f285d48237 0x1a1a0fcc42903f9)) (q (w 0x17c0004201869e 0x1ab202fc18b0003 0x1a4098418b800a 0x5dc2f085ed00da) (w 0xec01a82a280db 0x13b40d584f2806b 0x37434d83488077 0x1624109807502ca)))) (q (q (q (w 0x2ec09485dd01c2 0x8bc07b41ab806e 0x1a6c1b681d9028a 0xcd40ba85a10c82) (w 0x12400485310a6e 0xdc09880df00aa 0x2ec07083190356 0x10ac0d5843f0856)) (q (w 0x165a070c58f0632 0x161a02bc0570d5e 0xd8a0bac1bd020a 0x31c04f82130366) (w 0x10fc04a80530252 0x37a0d5c0e107de 0x8fc2d581b5028a 0x5d20dac3870426))) (q (q (w 0xfbc07081b5070e 0x2bc13941b58356 0x37c29382210666 0x6d60d581b500aa) (w 0xfbc18c85a500ad 0x141c14382bf04d2 0x15e01b85030262 0xe7c01683b30001)) (q (w 0x7ec00681150736 0x11b424e8475096a 0xd3c0bc84830902 0x176c28382bf050e) (w 0x2bc2c3800b020a 0x6d4281826900ae 0x1c01b81ab0b16 0x163c07085270486))))) (q (q (q (q (w 0x18c02240018856 0x12c2218125014a 0xddc09784a3009a 0xa1c15585cf08ce) (w 0x1694003837909e6 0x3ac276831901ca 0x53c022c00107de 0x34c1a88288809b)) (q (w 0x3ac276846d093a 0x8c05040578002 0x344111841700f6 0x2941fb8063016a) (w 0x10bc24184d70696 0x143c022815700ae 0xa1c1bc84f30a0a 0x3942d280eb080a))) (q (q (w 0xc6400083ef002e 0xb4031812480f7 0xd2c0528373001e 0x110c2d38153027a) (w 0x128c27980450b2a 0xa1c1bc81950552 0x3942d28405000e 0xfbc07584ed0632)) (q (w 0x137c1fb400f8002 0x6fc1bc805709ae 0x1694202800f00f6 0xc6400083ef01ca) (w 0x16fc000400f809a 0x8c0144001801e 0x8e26083b8801f 0xdc418d8659072e)))) (q (q (q (w 0xcfc24e837902ce 0x86c1ec864d0852 0x19640114029800e 0x13f41c64023800e) (w 0xdc418d8029072e 0xcfc24e85a302ce 0xf6416c864d0852 0x91c14c80070436)) (q (w 0x9dc308402986f2 0xe340e282990052 0xcfc2d18249068a 0xf6416c864d08b6) (w 0xde412380070436 0xb641af84628053 0x91c003821b07b2 0xa52022c51f06f2))) (q (q (w 0xcfc24e8045069e 0xde40118659048e 0xc72011c51f081a 0xa432c8023055e) (w 0x86c1ec82d9081a 0x147c1bc8247000e 0x8c0e080188047 0x1c206864d08b6)) (q (w 0xc1c1ca40238a3e 0xc1c060402983a2 0xf3c07f8434808b 0x1a64106845f035e) (w 0x15e08f814c809b 0xa22031c43301a5 0xa5c00a407b869e 0x2960cc86988143)))))))) (q (q (q (q (q (q (q (w 0x9c205ac0db03dd 0x1854010838504ba 0x82403582030012 0xca035c0df0456) (w 0x143c27d8539072a 0x1a6c03580750b36 0x46405a814d0252 0x3dc1d683bf0222)) (q (w 0x6fc29881e70d32 0x5c2ce822b04b2 0x1944167841e8067 0x1ac07481f480d7) (w 0x5c01981270bbe 0x1a62019c22b04b2 0x57c0ad80f7078e 0x1a62019c22b0066))) (q (q (w 0x50422f406b8456 0x57c07b806b016b 0x9641ab80a480d7 0xcc115801700d6) (w 0x1ac09382de80d7 0x67a019c0170066 0x3540ef406b83d2 0xefc06286510542)) (q (w 0x8ac14d84190c7a 0xe2c00b81db0b36 0x5fc037841e814b 0x166c0ed822b0cbe) (w 0x3060c9838b002e 0x14da068c3ab0a6d 0xf1c35e40d58b26 0x4462b2838a81c3)))) (q (q (q (w 0x3da08cc6370a55 0x49c05241258832 0x4be072838a814b 0x14c40a680db0621) (w 0xc3403a807f01f2 0x12dc224846d0352 0x13ec00b850f0976 0xe72098c38b01d2)) (q (w 0xeb41f08131069e 0x56c27683c1037e 0x5c287816901d6 0xe9c17c413d8716) (w 0x1fc298830f0616 0x12ec09884490352 0xf040df812f0a1e 0x13b400b80e909f6))) (q (q (w 0xe2c075859b02b6 0x1fc13482b08263 0xff41c086370a62 0x6fc2cd80170a1e) (w 0x13ec182838b0782 0xd4a0a9c38b01d2 0x6a4222855904d2 0xaec17e853100fe)) (q (w 0xdac1a7827d073e 0x4c40a983e306b6 0x143c29b8169027a 0x13ec1e081bf0a36) (w 0x166c00b81ed01d2 0x5c0cb41318716 0x15ba09ec3bf0716 0xbe41d283a30596))))) (q (q (q (q (w 0xefc328813d05c2 0x166c09780170262 0x114a097c38b0782 0x10a40d481ff015e) (w 0xd3c1ce84bb0892 0x5a42b88149075a 0x47c27180c50a6e 0x3d41e081bf025e)) (q (w 0x146c00b850f03da 0x7b4092838b0b36 0x3da062c38b0b36 0x7b406283cb014a) (w 0xe2a052c38b0b36 0x10142c840c58b7e 0x12fc0e183bc824b 0x99c03a825b0352))) (q (q (w 0xd6c1a982650606 0xfbc08c83e50526 0x108c228855907aa 0x3141cf82d50576) (w 0x113c25a839d075a 0x14dc2bb834f02d2 0x44410a80c10b26 0x8d411b859b01ee)) (q (w 0xdd2097c38b014a 0x105c091c1230516 0x6a40e1862d097a 0x14c40ee82c100fe) (w 0x12d41cf80c5025e 0x113c2ac849d0846 0x8541f7857708a2 0x14dc1a7816907aa)))) (q (q (q (w 0x2942cd80c10b26 0x4840fc84ba825f 0x105c25e841b0c5a 0xf5410a83ef01fa) (w 0x14dc1a781690212 0x30411b80f70b26 0x4bc05880b3046a 0x29411c859b0a0a)) (q (w 0x77420b41318716 0x112409084970836 0x85409881ad024a 0x10141a781690212) (w 0x2cc06085930a6e 0x4bc062807f0162 0x166c07b82390a0a 0xe2c0528235046e))) (q (q (w 0xcdc18283ec8167 0x10c42d984590146 0x11142238441093a 0x2cc0c6818f0352) (w 0x164c29b834f0222 0x2dc29a80af0182 0x141409780c500fe 0x8dc2cd80f70472)) (q (w 0x28e1c580a5046a 0x11240d481c30165 0x3042c985370976 0x2942cd80c500fe) (w 0xe741d680a28167 0x14dc1a781690166 0x2942cd80c10b26 0xb1c14680088147)))))) (q (q (q (q (q (w 0x78419c829d0656 0x14d405185310232 0x3dc09780af016e 0x8dc2cd81110a0a) (w 0xe2c05282350472 0xe2c00b850e8147 0x294115851b0146 0x892051c1db0716)) (q (w 0x150a052c2970302 0xbba059c5a900de 0xed41c840b78146 0xb1429b40c18146) (w 0x4261e18536818b 0x14da088c3c70a6d 0x15a429b4119874a 0x4be051824e824b))) (q (q (w 0xb4a098c0a304a1 0xefc29b413d8726 0x55e05183dc82a7 0xe3a0b3c2cb0a6d) (w 0x28c1fa417f8146 0x5de0bb85368303 0x14da0bdc17b0a6d 0x28c153418d8b9a)) (q (w 0x65e2ed8536831f 0x19320ccc0a30c0d 0x28c174419f8146 0x6d605182ec8357) (w 0x133a0dec0a305e1 0x28c17d41db8146 0x77e161853683bb 0xb9a0f3c0a309c9)))) (q (q (q (w 0xe4c31a41e98146 0x7d6340853683df 0x3ea0fcc3930549 0xe4c32140fb8726) (w 0x4ae09585368407 0x14da110c0a3063d 0x28c19042238cfe 0x8d62348536844b)) (q (w 0x14da11bc3d30a6d 0xe4c1e842398c62 0x9263248536847f 0x14da0c2c1850a6d) (w 0x28c126424f8b3a 0x94605182d6849b 0x14da12dc0a30699 0xe4c03c425d86ce))) (q (q (w 0x4ce1c9813280f3 0xec200ac0150a6d 0xe4c16842638726 0x9b605183a084cf) (w 0x14da138c41f0a6d 0x18a429b4273864a 0x9e6051843c84ef 0x102a0a3c0a3028d)) (q (w 0x28c21c427d8726 0x8ce1c9823284ff 0x4d201cc0a30071 0xe4c0dc41358726) (w 0x7360e685368373 0x43a053c0a70a6d 0x28c125410f8146 0x19e03385368497))))) (q (q (q (q (w 0x97a08dc11b0a6d 0xe4c0c5425f8146 0x33e06785368317 0x14da144c39307e1) (w 0xe4c026406d80da 0x18e0518062809b 0x14da050c0a10a6d 0x29429b40a381c2)) (q (w 0x3862a3821c814b 0x1400385bb0a35 0x9b4293428b811e 0x115a149c28b002e) (w 0x30c2e283af03d2 0x1400b80df01c6 0xa4c0ac84f3011e 0x6fc14580170a4e))) (q (q (w 0x22a03ec08f00fa 0x146c2e28127045e 0x7a60478005002e 0x13cc293815904d9) (w 0x3dc0f48007037e 0x52c0f281e303b2 0x14600b807d00a2 0x163c000850d0a75)) (q (w 0x5e423f81b5004e 0x32c05785350a92 0xaec0a1810500fb 0x10ea0a1c1e10a02) (w 0x13c20a5c3db0002 0x36413680d302b2 0x34e05b846f08c2 0x4c03280ad037e)))) (q (q (q (w 0x23418085d704ca 0x2bc076814b0626 0x18dc35b401389da 0x7d4151806581ee) (w 0x8cc023838303be 0xc14880050482 0x11c12b807c808f 0x25c05f83430026)) (q (w 0xaec15b81e10196 0x3dc093814c8027 0x8ac1e581ed0afa 0x194c15c85d6808f) (w 0x11c0768313011a 0x78406580bf000a 0x3b2046c14300aa 0x4a056c01702e6))) (q (q (w 0x2fc0a180ad011a 0x80c05a82588027 0x11c18583e1047e 0xf92023c0550286) (w 0x2360af8257065e 0x824103806b0811 0x11c046814d024e 0xc4c1858071012e)) (q (w 0x78402a8143000a 0x15f40b74047817e 0x11c0fa80d10256 0x4c00e831301da) (w 0x4e04b80bf03c2 0xc5c17a82810041 0x97c29a402184f6 0x14d4000853a808f))))))) (q (q (q (q (q (q (w 0x1c62d2804700d7 0x5c01082e3033a 0x14d4096805c8043 0x4d4088857c80bb) (w 0x1742d2819d0a1a 0x9942768005004e 0x8418082ff0576 0x50c00980e9002e)) (q (w 0x15404b80bf015e 0x1f202ec1e10196 0x67409a81110afa 0xaec02e80470b4a) (w 0x5c074802105fe 0x25c05780bf000a 0x50c0f080cb00aa 0x4f408c40218026))) (q (q (w 0xffc1bf820504c2 0x1741d680c880bb 0xcc40cc84c3000a 0xfc293405d8b4a) (w 0x169402e801d060a 0x163c05780470662 0xc0413280d2807f 0x17240df80a90576)) (q (w 0x3b401f81bb006e 0x2fc27680130042 0x7840658097015e 0x8240e940138286) (w 0x860dd85170322 0x16c13686990295 0x534027814f02ba 0x3da01bc2050412)))) (q (q (q (w 0x574136814b045a 0x534106804f029e 0x93c09a827a807f 0x11e07b86990802) (w 0x14023405d8296 0x47c002805d00e6 0x11c012811c808f 0xfc0a08127040e)) (q (w 0x7c41058527006e 0x78406583690042 0x4c07580e70286 0xbfa010c055012e) (w 0x7201bc3df041e 0xdc09a811d07c2 0x76002869901aa 0x7201bc14b00e5))) (q (q (w 0x3dc181802504de 0x1a6406a8419026a 0x5040938207006e 0x3da002c005023e) (w 0x13c0ae832f079a 0x32c002814d041a 0x154075814303c2 0x1604b80130042)) (q (w 0x16c07b81d707c9 0x534027815d065e 0x50c0f080050412 0x8402a80970026) (w 0x824122814c800b 0x6ec28b810303b2 0x50c0098021000a 0x1602a809703c2))))) (q (q (q (q (w 0x492009c2430a4d 0x8ac2c0812904fa 0x158200ec0050536 0x17040c740218446) (w 0x162c03a806b0a1e 0x8dc0b28125014a 0x5c002811b0042 0x15241004025803a)) (q (w 0xfe0de849d006f 0xb940fc80fb0165 0x1ac01f4047802e 0x9401fc01d008e) (w 0x11e00e806a804b 0x31415a828d0311 0x11c0ea8185031a 0xfc01281df004e))) (q (q (w 0xa341a385b6808f 0x140c680c50012 0x16e0cc84d0809f 0x53408983ad0302) (w 0xe0c03280350b0a 0x854114825304aa 0x46c15b80050042 0x13c2d2853b002a)) (q (w 0x11c07281df00ce 0x7401280eb007e 0x960028586803b 0x14004401d803a) (w 0x5240b185ca806b 0x1401a809101be 0xfe40504035804a 0x3142db80d7020e)))) (q (q (q (w 0x3ec029801d000a 0x4a410882130216 0x149a01fc025006a 0x11e0a5814f049a) (w 0x6b4285810f09d5 0x53407c81ab0846 0x52c08380e3008e 0x162c03a8053003a)) (q (w 0x8541098165007e 0xd408581290422 0x4c2002c005004a 0x92a01fc4af08b6) (w 0x9cc10585270b1a 0x22400e80f70d3a 0x14c10a842501f6 0x14118810b0b16))) (q (q (w 0x9401a81290422 0x960b08244800b 0xd60f085890011 0xeba023c6590775) (w 0x74019404f8af6 0xaf416c82248067 0x196035807280bb 0x272033c0c701f5)) (q (w 0x14b2039c58b01d2 0x171a03ec13b0992 0x26c0c5405b80b6 0x2362a681568113) (w 0x1452048c3b7016d 0xf6203ec07d0276 0x14e406a853b043e 0x5a408c83ad0caa)))))) (q (q (q (w 0x152204bc00702ca 0x15c0ff409b858e 0x40202bc0af01b6 0x78402480090136) (w 0x15c22985890156 0x3e403a807f0a62 0x11bc04b81a7031e 0x6ac211854b016e)) (q (w 0x1c287819f0852 0x3a4075850509f6 0x15e00b851b01ca 0x25e1a2864500d5) (w 0x15c003814f0679 0x26e07584f30a36 0x53c12a8141012d 0x159408e40978a76))) (q (q (w 0x3dc0ca835b0a8e 0x46c00881270b46 0x99c004814d08ee 0xaec0348673022a) (w 0x1cc06585a901be 0x5c00e853104d2 0x14d4035827e8023 0x14c403f80970022)) (w 0x143c276809b003a 0x3a427d80eb002e 0x698a76 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8389353535),(2,1761467),(3,516155),(6,199018182041642),(7,10035389090458142646279),(8,542276074777667961439000330262),(9,12885418039),(10,121510666362994),(11,1581239),(12,1441220604597854264),(13,6899911046515666509959),(14,14429987003),(15,968389380955103382),(16,846779544618713202),(17,9150422798818158846007),(18,12081045649),(19,14429921343),(20,4464503914743648690198),(21,1751915099662180358),(23,118207567044679),(25,16980123835),(26,118207835979922),(27,199028517847155),(28,47832916697102),(29,79173226340411),(30,188022394642514),(31,1661864000654606384),(32,101167351873674),(33,15717511525130361974661126),(34,12618117929805699014681),(35,7504798598752878612132987496972337),(38,76471494908670757267914867),(39,96723216019024289165705278),(40,16711606419),(43,106115355770936),(45,68725651259452),(46,4243192540849809039422),(47,35363220289262872636243974),(49,50033148346430),(50,16913219626),(51,102816552149107),(52,138551418273848),(53,16913219647),(54,981902379061796978),(56,138553096110106),(57,963876435680215179),(60,7785363769252576936051),(61,199019994177627),(62,1135012671697158205),(66,12416393279),(68,968376186748067955),(69,864776900698112150),(70,1544801199621603384),(72,391858252256100374),(73,120410953146515),(77,106115355353144),(79,846779546565034118),(81,139101174407282),(83,9335174018562608398450),(89,8080516170883926220938),(91,3506238),(92,56826413437437686773530766),(96,57179973861424),(98,120410953375858),(102,1139531116342124698),(103,1139547609688113266),(106,139104932479090),(110,1121499123834839191),(112,202326783041553),(119,222104838832168),(125,842273196212314227),(129,1121499123834757255),(132,136905640812658),(139,963871485528449113),(140,16376021106),(141,869297544567668850),(145,199018181779467),(149,9187446938088378646642),(151,1441187619047669808),(153,8043748772530420236403),(155,1666395090153300018),(156,139104932520117),(159,196820702486615),(163,48384350601238),(169,139104933027954),(171,1693419987324829752),(179,120410684416114),(181,116010826260627),(184,1121499123901980838),(186,842273747578871958),(187,102816619585650),(188,1558295504352788506),(189,102816350888050),(190,842270997189116038),(191,202317387923504),(193,102816283836555),(203,842273746773524594),(204,3383358),(205,1121530459983372438),(207,3539006),(212,11437499272096421175318),(213,3440702),(215,842273747646120104),(218,3407934),(220,65893541236683384688197658),(222,3473470),(227,977399328853729337),(230,9335174016363585175666),(231,202866472566822),(237,50583642456126),(238,4612172457219889520669),(243,517963990832963646),(245,66524816007216),(246,136902151209129),(247,6863013045421294633075),(249,1139513522210095274),(250,136901748498546),(253,183623408467982),(254,1414163272303001642),(256,199028517003338),(268,35738087718941),(270,202317119365137),(272,63226616725542),(282,1098981675721973874),(284,842274297670320242),(285,14698111110),(288,106115422945453),(291,563009333223759931),(292,1121511768487010418),(293,35738289143864),(294,35738289143856),(296,931043344219167655751412285492),(301,517946946456313882),(302,76473745533045489326555250),(305,837770147146031219),(307,8080637759277235257459),(309,183623810686983),(310,35738289111088),(312,139104932741234),(315,1121515067424546930),(316,1441187618846343197),(322,3357685765020355543046),(324,950359589014364275),(327,2064493),(335,130306826453197),(358,66526359568440),(365,68723839295536),(390,11437499272096421175334),(398,68726456713278),(406,986403780672307293),(418,68724845953072),(434,842274297670189194),(439,3984938120516319977486),(446,12765664862997775466522),(447,139104597278924),(451,842273747645841542),(460,1121530462131118290),(468,1540294300586926102),(471,11806781000567619043384),(480,139101174431917),(492,68727261872188),(500,1121523865060548665),(505,12282183815),(513,120410684416142),(521,1139547607875813544),(522,3837283091040065486896),(524,139104932561077),(526,222652312666118),(528,224853617901608),(529,3449143),(530,102816485294234),(531,120409074098311),(532,3547451),(533,1523775),(534,3514641),(543,12282159242),(548,3547447),(557,3547457),(560,3514715),(565,138555109113961),(566,3481935),(567,3514703),(572,3514711),(575,3416411),(582,3023207),(584,3449191),(589,3416427),(590,3481963),(598,103366643785875),(601,517961791406751782),(602,3449203),(618,136901546647657),(630,1179729),(660,196820702117926),(673,120409074057386),(675,2031721),(676,1785931),(701,136352328237113),(705,120409073827982),(706,102815814008966),(707,12550627462),(709,12550586507),(711,12886392895),(719,102816686727306),(720,102816686727315),(721,3481969),(724,120410617364618),(728,1918659564040838266886),(730,9799065738),(736,16643465271),(737,1196175),(741,118211594076294),(745,36272091640008664647409713),(779,136349643120727),(800,842273746773524627),(816,950361788171845811),(829,981904030141407378),(834,995415378779332754),(839,6899906535768877908119),(842,9187311815255613735056),(845,136353804386393),(846,101716235460750),(852,846779544618852486),(860,9187577548526832779416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2424878,get4 s2424878 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2424878 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xdba01cc03909e5 0x2cc0b3811f069e 0x14c401c806b0b52 0x13cc147809b003a) (w 0x36c024853b01d6 0x1a402980550012 0x107402580588073 0xdec08680ef0086)) (q (w 0x6a40bf830d00ee 0x128c0c380a3001e 0x30407b842d0846 0x56c05b81ab0332) (w 0x1c276814f02be 0xe4019851b00ae 0x3ac28284fb09e6 0x5c28780e501d2))) (q (q (w 0xf040af8412801f 0x5c28785c1037e 0x9ac20e4039801e 0xc4058812101de) (w 0x96410a825b03fa 0x13cc0e581c30072 0x3a407584ed09f6 0x3c0df80e50a0a)) (q (w 0x67c21480b708de 0x5c2878169000e 0x9c2018c0330a36 0x28c01cc0d50cc2) (w 0xcc2e08031002e 0xc600780170a1e 0x13b41ec84d50639 0xce28d8007043e)))) (q (q (q (w 0x92411a80cb0cf5 0x89c08d82770212 0xcc00e824101ee 0x3ac018853b037e) (w 0x143c2e080e50a0a 0x73a021c00f002e 0x53c1a2817f034a 0x9a412c828f09da)) (q (w 0x14c407b834f044e 0x14ec0df801d0482 0x5c28780eb0062 0x6fc0198043001e) (w 0x14142e080310a76 0x5c28780eb01ca 0xaec2d44033801e 0x69406584b300ce))) (q (q (w 0x10e287806b0346 0x14d406580670b51 0x10c04882bb057e 0x74298807f04d2) (w 0x3c2e081ed047a 0x3cc01880f101ca 0x13ec00b850f0066 0x45c18e404381d2)) (q (w 0x59c0044049828e 0x32c00885a900aa 0x1cc276804900d6 0x74298807f0086) (w 0x3c40af81ed047a 0x170427d803301e6 0x143c07280e901d6 0x14ec00781bf002e))))) (q (q (q (q (w 0xb642e9400f8062 0xf6402d824b049a 0x76400d81708023 0x162c1b2401b81ea) (w 0x6c08180f6803b 0xc60dc85228037 0x100a019c0050855 0x7421540438292)) (q (w 0x1262cf842a803b 0x740d9842b0306 0x12c06380408097 0x161a025c42b0b42) (w 0x10ac00e8057812a 0x874246813e80b3 0x149c1ae802909d2 0xfc10e4029801e))) (q (q (w 0x13e4277835d03a2 0x9435482150052 0x14c0a68539029e 0x5b402c80490252) (w 0x12c0b88239036e 0x1d4019842b0a4e 0x3c00e8087012a 0x9602b842a803b)) (q (w 0x17a014c5870855 0x4dc0fd839b005a 0x1c143834f001a 0xafc134800f0026) (w 0x1204236849d096a 0x2bc143837d0906 0x5e2003c0290016 0xea4239847f050e)))) (q (q (q (w 0x14d405782bf000e 0x5d2003c42b0196 0x10ac012800702ee 0x7dc0ae8694800f) (w 0x81434e814d009a 0x14cc0ba816d0412 0x1540828001032e 0x1c004843f0a5e)) (q (w 0x31c06580c30176 0x21400780270856 0x1e1f98001803a 0x5f2005c00101bd) (w 0x10ac005808f0362 0x2e00e80070002 0x14c21f86410011 0x2621580070016))) (q (q (w 0x14c1c380010425 0x6003842b0016 0x2c00081450011 0x4007858e8003) (w 0x5e4015847a8003 0x1e142830903f6 0x67a004c001016d 0x6bc0f9400b8002)) (q (w 0x40cc400d81ee 0x76000812e8027 0x6d2012c0010355 0x40de40278002) (w 0xae00081da8053 0xc72016c00103cd 0x411040338002 0x12600082cc807f)))))) (q (q (q (q (q (w 0x9b2025c0010829 0x41d7404d8002 0x15e000814680a7 0x92a02cc00107b1) (w 0x4031405b8002 0x18e000809080bf 0x4202ec00100b9 0x401840118002)) (q (w 0x6000804e8063 0xbe024802f0a51 0x1502024c07d04b5 0x6fc02940238046) (w 0x1a619d8504809f 0x1ae29d821b0021 0x8a039c1d104f1 0x6fc01740778392))) (q (q (w 0x4cc03c816b01f2 0x12a017c0890b96 0x1304128404b82b2 0x55400e40798842) (w 0xd6c1f4401d838a 0x86c01980590032 0x3fc17b81ba8067 0x33c053827103c6)) (q (w 0xdfc14f83fa80b3 0xe741cf83ad0576 0x21615d832c80fb 0x1f2022c08d0089) (w 0x85c03c407d82d2 0x16c261815502a2 0x1e60e4801303d6 0x12e276804b09e5)))) (q (q (q (w 0x14c427d869b0089 0x9425a807c808b 0x1f419d800080fb 0x4c22b81a1069e) (w 0x11a000c00f0a36 0x1a402982190382 0xf541a7807d0676 0x115c00785270002)) (q (w 0x9425a81690026 0x16c2000c51b07de 0x3f40308151042e 0xc340d4804d00b6) (w 0x115c00e800b0892 0x15ec091801d8026 0x12d40d0834f073e 0x5a4013849b004a))) (q (q (w 0x740e38398808f 0x48c29882bb075a 0xd3c09b839f073a 0x429380470a6a) (w 0x9425a81a1001e 0x146c0b480270936 0x2bc05e80488003 0xa0c042401d801e)) (q (w 0xd3c1008247073e 0x74293828f0a76 0x126c01284b5001e 0x428d8169004e) (w 0x9c24d8001006e 0x14b403d85248003 0xe40c98418803b 0x9e00081a101aa))))) (q (q (q (q (w 0x149a01bc35d00f1 0xdc29c4039801e 0x428d83ef0072 0x11ac03c4027804e) (w 0x403b80230032 0x149c28d801308ae 0x1aa00cc00f004e 0xf54013851b0002)) (q (w 0x33a000c0390032 0xd200cc67b0d0a 0x4cc04c80930476 0xba011c0890132) (w 0x1244000850f0126 0x8c0288539004a 0x8e000850f0132 0x185c27d81d102ad))) (q (q (w 0x3842a384f301ce 0x3c29380278a72 0x14c400984c30946 0x13c1f5402f8046) (w 0xca01ac00f019a 0xd429d82db0712 0x14d418282bb0476 0x1d41d4805700c6)) (q (w 0x3e41ad81ef04c6 0x9a41a7803f06a6 0x115c00785270a36 0x124400484790026) (w 0x144000850f004a 0x143c0118531005e 0x4e402c40238002 0x314095801e804b)))) (q (q (q (w 0xcec191808a803f 0x66c0f281e3014e 0x1ae4053402f82a6 0xbc04381b104ba) (w 0x9c408c806f0032 0x13ea017c1530272 0x38c073850500e6 0x168c22d80e109e6)) (q (w 0x146c29c80290016 0x1aa005c00f0a4e 0x3c293851b005e 0x143c011800b07aa) (w 0x38c01d402f8002 0xa3c2a481dd0a0a 0x5429a80250a76 0x5404c801e802b))) (q (q (w 0x149c28d800b005e 0x8c000850f001e 0x2e03a80628003 0x16a200ac01904e1) (w 0x109410980fb0512 0x32c00040198002 0x8e0638000803f 0x2012c0bb0001)) (q (w 0x844000402f8186 0xd609380008067 0x201bc1290001 0x8c4000403982f6) (w 0xfe0fa80008077 0x2023c4ad0001 0x27c00040498172 0x1462c58000809f))))))) (q (q (q (q (q (w 0x2029c5a10001 0x5c40004057884e 0x18606e800080b3 0x2034c06d0001) (w 0x1614000406b8a86 0x86010800080db 0x2002c0050001 0xe1c000406780ce)) (q (w 0x6e00d800080df 0x2039c68f0001 0x3400040758b06 0x3fc02c40018076) (w 0x47c032400d83c6 0x3dc0ec805880cb 0x1de0068035028a 0x1b601a801b00d9))) (q (q (w 0x11e07b803b008d 0x16a400c804304cd 0x660028067003e 0x151c02580e70089) (w 0x14e4293857b04d2 0x14298850f001e 0x128c26180268087 0x5c29380050a62)) (q (w 0xf2009c0430026 0xec15d81cd060a 0x14ea013c03f04e2 0x8410a80270022) (w 0xf5400484790032 0x149c00f85310026 0x2a00cc005001e 0x1542d480750576)))) (q (q (q (w 0x7c13480190006 0x1a001c0050a62 0x1fc040827500ba 0xac23784610106) (w 0x241a7806300be 0x14d428782bf005a 0xe408c400784d2 0xc0038153002a)) (q (w 0x4c1ea80050a62 0x85400885268013 0x1c0328033001e 0x4c1ea80050a62) (w 0x1e00180090a76 0x1c057802500e1 0x1d2001c0030012 0x1e01b8077087e))) (q (q (w 0x1ac030805100dd 0xca003c057000e 0x4e4023806d0002 0x60098003001a) (w 0x170c036807301bd 0x16c0df805300b2 0x13c01a801a8013 0x7400482150066)) (q (w 0x1a4014849d002e 0xc0098007000a 0x14c02040018002 0x53c2da80488013) (w 0xc402d804d042a 0x8c0578017000a 0x1b403481bf005e 0x4011802f0012))))) (w 0x4c0018007000a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h48 h59 h61 h79 h80 h95 h97 h112 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u120 := (R u127 (R u119 (R u87 Z2841 87) 119) 127)
  have u117 := (R u127 (R u119 (R u87 Z2847 87) 119) 127)
  have u115 := (R u127 (R u119 (R u87 Z2850 87) 119) 127)
  have u103 := (R u127 (R u119 (R u87 Z2852 87) 119) 127)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u51 := (R (R (R Z4135 u48 48) u112 112) u115 115)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2424878 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1473 u61 61),(R (R Z3227 u125 125) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z528,(R u98 Z1840 98),Z3737,Z528⟩,⟨(R u87 Z949 87),(R (R Z2221 u111 111) u123 123),Z3946,(R u87 Z949 87)⟩,⟨(R Z1285 u81 81),Z2799,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z139,Z1516,Z3328,Z139⟩,⟨(R Z586 u16 16),(R u98 Z1948 98),Z3823,(R Z586 u16 16)⟩,⟨(R u53 Z1032 53),(R Z2302 u61 61),Z4064,(R u53 Z1032 53)⟩,⟨Z1341,Z2948,Z1341,Z1341⟩⟩,⟨⟨Z244,(R u63 Z1557 63),Z3574,Z244⟩,⟨Z652,Z2080,Z3849,Z652⟩,⟨(R u119 (R u87 Z1159 87) 119),(R Z2377 u112 112),Z4167,(R u119 (R u87 Z1159 87) 119)⟩,⟨Z1395,Z2994,Z1395,Z1395⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1739 98),Z3639,(R u1 Z421 1)⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z2154 98),Z3883,(R u80 (R u79 Z804 79) 80)⟩,⟨(R u87 Z1214 87),(R u56 (R u51 Z2654 51) 56),(R u87 Z1214 87),(R u87 Z1214 87)⟩,⟨Z1428,Z3113,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1490,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u79 Z545 79),(R u39 Z1867 39),Z3756,(R u79 Z545 79)⟩,⟨Z970,(R Z2249 u48 48),Z3960,Z970⟩,⟨(R u18 Z1293 18),(R u56 Z2878 56),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨Z194,Z1528,Z3339,Z194⟩,⟨(R u80 Z610 80),(R (R u39 Z1982 39) u55 55),Z3829,(R u80 Z610 80)⟩,⟨(R u87 Z1063 87),(R (R Z2325 u111 111) u125 125),Z4076,(R u87 Z1063 87)⟩,⟨(R Z1364 u59 59),(R (R Z2962 u113 113) u123 123),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨Z300,Z1628,Z3579,Z300⟩,⟨(R u79 Z659 79),Z2106,Z3861,(R u79 Z659 79)⟩,⟨(R u119 (R u87 Z1171 87) 119),(R u63 Z2394 63),(R u119 (R u87 Z1171 87) 119),(R u119 (R u87 Z1171 87) 119)⟩,⟨Z1401,Z3003,Z1401,Z1401⟩⟩,⟨⟨(R u65 Z447 65),(R u51 (R u39 Z1763 39) 51),Z3682,(R u65 Z447 65)⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z2163 98),Z3895,(R u80 (R u79 Z809 79) 80)⟩,⟨Z1248,(R (R (R Z2694 u114 114) u115 115) u120 120),Z1248,Z1248⟩,⟨Z1433,(R Z3121 u123 123),Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1497 u95 95) u125 125),(R u63 (R u56 Z3269 56) 63),(R u65 Z116 65)⟩,⟨(R u79 Z551 79),(R (R (R Z1904 u97 97) u103 103) u117 117),Z3787,(R u79 Z551 79)⟩,⟨(R u82 Z998 82),Z2258,Z4048,(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),(R u56 (R Z2884 u55 55) 56),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1535,Z3437,(R u1 Z211 1)⟩,⟨Z624,(R u56 (R u39 Z2017 39) 56),Z3833,Z624⟩,⟨(R u82 Z1107 82),Z2329,(R (R Z4115 u48 48) u112 112),(R u82 Z1107 82)⟩,⟨Z1370,Z2971,Z1370,Z1370⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z1632 u16 16),Z3594,(R u87 (R u79 Z334 79) 87)⟩,⟨Z677,(R Z2114 u97 97),Z3873,Z677⟩,⟨(R u56 Z1197 56),(R u51 Z2597 51),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1413,(R Z3016 u114 114),Z1413,Z1413⟩⟩,⟨⟨(R Z507 u66 66),(R (R (R Z1793 u97 97) u103 103) u115 115),Z3716,(R Z507 u66 66)⟩,⟨(R u82 Z906 82),(R Z2195 u59 59),Z3908,(R u82 Z906 82)⟩,⟨Z1265,(R (R (R u53 Z2722 53) u55 55) u61 61),Z1265,Z1265⟩,⟨Z1443,(R Z3198 u61 61),Z1443,Z1443⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1503,Z3318,(R u65 Z127 65)⟩,⟨(R u79 Z557 79),(R u34 Z1916 34),Z3801,(R u79 Z557 79)⟩,⟨(R u82 Z1010 82),Z2276,Z4055,(R u82 Z1010 82)⟩,⟨(R u82 Z1329 82),Z2922,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1542,Z3517,(R u65 Z231 65)⟩,⟨(R u79 Z646 79),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3840,(R u79 Z646 79)⟩,⟨(R u82 Z1119 82),Z2363,(R (R Z4139 u48 48) u112 112),(R u82 Z1119 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2989 u50 50),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z1654 u95 95) u128 128),Z3617,(R Z377 u16 16)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 Z2134 34),Z3879,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u56 Z1202 56),(R (R (R u51 Z2620 51) u55 55) u59 59),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1424,(R Z3093 u59 59),Z1424,Z1424⟩⟩,⟨⟨Z516,Z1824,Z3722,Z516⟩,⟨Z917,Z2205,Z3929,Z917⟩,⟨Z1277,(R u56 (R u53 Z2755 53) 56),Z1277,Z1277⟩,⟨Z1447,Z3222,Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1478,(R u63 Z3235 63),(R u65 Z24 65)⟩,⟨Z532,Z1852,Z3738,Z532⟩,⟨Z951,(R (R Z2222 u111 111) u123 123),Z3950,Z951⟩,⟨(R Z1286 u81 81),(R (R (R Z2801 u114 114) u117 117) u120 120),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨Z146,Z1519,Z3333,Z146⟩,⟨(R Z588 u16 16),Z1955,Z3826,(R Z588 u16 16)⟩,⟨(R u53 Z1043 53),Z2309,Z4068,(R u53 Z1043 53)⟩,⟨Z1342,(R (R (R Z2959 u113 113) u123 123) u125 125),Z1342,Z1342⟩⟩,⟨⟨Z249,(R u63 Z1560 63),Z3575,Z249⟩,⟨(R u79 Z656 79),Z2093,Z3858,(R u79 Z656 79)⟩,⟨(R u119 (R u87 Z1162 87) 119),(R Z2378 u112 112),(R u119 (R u87 Z1162 87) 119),(R u119 (R u87 Z1162 87) 119)⟩,⟨Z1397,Z2995,Z1397,Z1397⟩⟩,⟨⟨(R u1 Z424 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3641,(R u1 Z424 1)⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z2157 98),Z3884,(R u80 (R u79 Z805 79) 80)⟩,⟨(R Z1234 u120 120),(R u56 Z2664 56),(R Z1234 u120 120),(R Z1234 u120 120)⟩,⟨Z1429,(R (R Z3118 u123 123) u128 128),Z1429,Z1429⟩⟩⟩,⟨⟨⟨Z88,(R Z1494 u95 95),(R u63 Z3265 63),Z88⟩,⟨Z546,(R u53 (R u39 Z1868 39) 53),Z3763,Z546⟩,⟨(R u18 Z971 18),Z2252,Z4035,(R u18 Z971 18)⟩,⟨(R u18 Z1297 18),(R u56 (R Z2880 u55 55) 56),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1530,Z3341,(R u1 Z205 1)⟩,⟨Z611,(R (R u39 Z1983 39) u55 55),Z3830,Z611⟩,⟨(R (R Z1074 u81 81) u117 117),(R (R Z2326 u111 111) u125 125),Z4077,(R (R Z1074 u81 81) u117 117)⟩,⟨(R Z1366 u59 59),(R (R (R Z2964 u113 113) u123 123) u125 125),(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨(R u39 Z304 39),(R Z1629 u16 16),Z3589,(R u39 Z304 39)⟩,⟨(R u79 Z660 79),Z2109,Z3862,(R u79 Z660 79)⟩,⟨(R u119 (R u87 Z1174 87) 119),(R u63 (R u39 Z2396 39) 63),(R u119 (R u87 Z1174 87) 119),(R u119 (R u87 Z1174 87) 119)⟩,⟨Z1402,Z3004,Z1402,Z1402⟩⟩,⟨⟨(R u65 Z449 65),(R u51 (R u39 Z1765 39) 51),Z3683,(R u65 Z449 65)⟩,⟨(R u80 (R u79 Z811 79) 80),Z2170,Z3901,(R u80 (R u79 Z811 79) 80)⟩,⟨(R Z1256 u17 17),(R (R (R Z2696 u114 114) u115 115) u120 120),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1437,(R (R Z3122 u123 123) u128 128),Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1499 u95 95) u125 125),(R u63 Z3271 63),(R u65 Z118 65)⟩,⟨Z554,Z1905,Z3789,Z554⟩,⟨(R u82 Z1000 82),Z2259,Z4049,(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),Z2912,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1536,Z3488,(R u1 Z213 1)⟩,⟨Z626,(R u56 (R u39 Z2021 39) 56),Z3835,Z626⟩,⟨(R u82 Z1109 82),Z2339,Z4123,(R u82 Z1109 82)⟩,⟨Z1381,Z2972,Z1381,Z1381⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R u80 Z1644 80),Z3596,(R u87 (R u79 Z340 79) 87)⟩,⟨(R u80 Z699 80),(R Z2115 u97 97),Z3874,(R u80 Z699 80)⟩,⟨(R u56 Z1198 56),(R (R (R u51 Z2615 51) u55 55) u59 59),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z1414,(R Z3017 u114 114),Z1414,Z1414⟩⟩,⟨⟨(R Z510 u66 66),(R (R (R Z1795 u97 97) u103 103) u115 115),Z3718,(R Z510 u66 66)⟩,⟨(R u82 Z907 82),(R Z2196 u59 59),(R (R Z3909 u48 48) u112 112),(R u82 Z907 82)⟩,⟨Z1268,(R (R (R u53 Z2724 53) u55 55) u61 61),Z1268,Z1268⟩,⟨Z1444,(R Z3199 u61 61),Z1444,Z1444⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1504,Z3323,(R u65 Z128 65)⟩,⟨Z558,(R u34 Z1922 34),Z3803,Z558⟩,⟨(R u82 Z1011 82),(R Z2297 u61 61),(R (R Z4056 u48 48) u112 112),(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1547,Z3524,(R u65 Z233 65)⟩,⟨(R u79 Z647 79),Z2064,Z3841,(R u79 Z647 79)⟩,⟨(R u82 Z1120 82),Z2365,(R (R Z4140 u48 48) u112 112),(R u82 Z1120 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2990 u50 50),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z378 u16 16),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3619,(R Z378 u16 16)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z2145 98),Z3880,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u87 Z1210 87),Z2647,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z1425,(R Z3094 u59 59),Z1425,Z1425⟩⟩,⟨⟨Z520,(R u98 Z1827 98),Z3725,Z520⟩,⟨(R u51 Z926 51),Z2211,(R (R Z3931 u48 48) u112 112),(R u51 Z926 51)⟩,⟨Z1280,(R u56 (R u53 Z2757 53) 56),Z1280,Z1280⟩,⟨Z1455,(R (R Z3224 u125 125) u128 128),Z1455,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1479,(R u63 Z3236 63),(R u65 Z25 65)⟩,⟨(R u79 Z539 79),(R u39 Z1854 39),Z3739,(R u79 Z539 79)⟩,⟨(R u87 Z960 87),Z2223,(R (R Z3952 u48 48) u112 112),(R u87 Z960 87)⟩,⟨(R Z1287 u81 81),(R (R (R Z2802 u114 114) u117 117) u120 120),(R Z1287 u81 81),(R Z1287 u81 81)⟩⟩,⟨⟨Z173,Z1520,Z3335,Z173⟩,⟨(R u80 Z597 80),(R u39 Z1960 39),Z3827,(R u80 Z597 80)⟩,⟨(R (R Z1044 u17 17) u23 23),(R (R Z2323 u111 111) u125 125),Z4069,(R (R Z1044 u17 17) u23 23)⟩,⟨Z1346,(R (R (R Z2960 u113 113) u123 123) u125 125),Z1346,Z1346⟩⟩,⟨⟨Z261,(R u63 Z1566 63),Z3577,Z261⟩,⟨(R u79 Z657 79),Z2102,Z3859,(R u79 Z657 79)⟩,⟨(R u87 Z1167 87),(R Z2379 u112 112),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1399,Z2997,Z1399,Z1399⟩⟩,⟨⟨(R u65 Z437 65),Z1746,Z3658,(R u65 Z437 65)⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z2158 98),Z3885,(R u80 (R u79 Z806 79) 80)⟩,⟨Z1235,(R u56 Z2665 56),Z1235,Z1235⟩,⟨Z1430,(R (R Z3119 u123 123) u128 128),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1495 u95 95) u125 125),(R u63 (R u56 Z3266 56) 63),(R u1 Z99 1)⟩,⟨Z547,Z1887,Z3784,Z547⟩,⟨(R u18 Z974 18),Z2253,Z4040,(R u18 Z974 18)⟩,⟨(R u18 Z1303 18),(R u56 (R Z2881 u55 55) 56),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1533,Z3397,(R u1 Z206 1)⟩,⟨Z615,(R (R u39 Z1984 39) u55 55),Z3831,Z615⟩,⟨Z1076,(R Z2327 u125 125),Z4078,Z1076⟩,⟨(R Z1367 u59 59),Z2965,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u39 Z307 39),(R Z1630 u16 16),Z3591,(R u39 Z307 39)⟩,⟨Z663,(R Z2111 u97 97),Z3864,Z663⟩,⟨(R (R u87 Z1176 87) u95 95),(R u63 (R u39 Z2399 39) 63),(R (R u87 Z1176 87) u95 95),(R (R u87 Z1176 87) u95 95)⟩,⟨Z1404,(R Z3013 u114 114),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z450 65),(R u51 Z1766 51),Z3684,(R u65 Z450 65)⟩,⟨(R (R u80 Z829 80) u112 112),(R Z2191 u59 59),Z3903,(R (R u80 Z829 80) u112 112)⟩,⟨Z1262,(R u53 Z2706 53),Z1262,Z1262⟩,⟨Z1438,(R Z3123 u128 128),Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1500,(R u63 (R u56 Z3273 56) 63),(R u65 Z125 65)⟩,⟨(R u79 Z555 79),(R u34 Z1910 34),Z3791,(R u79 Z555 79)⟩,⟨(R u82 Z1007 82),(R Z2271 u112 112),Z4050,(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),Z2920,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1539,Z3495,(R u65 Z221 65)⟩,⟨Z627,(R u56 Z2030 56),Z3837,Z627⟩,⟨(R u82 Z1113 82),Z2348,(R (R Z4124 u48 48) u112 112),(R u82 Z1113 82)⟩,⟨(R Z1388 u95 95),Z2977,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R u80 Z1646 80),Z3613,(R u87 (R u79 Z343 79) 87)⟩,⟨(R u80 Z701 80),(R u34 Z2125 34),Z3875,(R u80 Z701 80)⟩,⟨(R u56 Z1200 56),(R (R (R u51 Z2616 51) u55 55) u59 59),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1421,Z3071,Z1421,Z1421⟩⟩,⟨⟨Z512,(R u34 Z1810 34),Z3719,Z512⟩,⟨(R u82 Z910 82),Z2198,Z3923,(R u82 Z910 82)⟩,⟨Z1273,(R (R (R u53 Z2726 53) u55 55) u61 61),Z1273,Z1273⟩,⟨Z1445,(R Z3200 u61 61),Z1445,Z1445⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1507,Z3325,(R u65 Z129 65)⟩,⟨Z562,(R u98 Z1936 98),Z3806,Z562⟩,⟨Z1021,(R Z2299 u61 61),Z4062,Z1021⟩,⟨(R u82 Z1334 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1551,Z3559,(R u65 Z237 65)⟩,⟨(R u79 Z648 79),Z2067,Z3842,(R u79 Z648 79)⟩,⟨Z1126,Z2374,Z4165,Z1126⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2991 u50 50),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z406,(R u98 Z1735 98),Z3620,Z406⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z2148 98),Z3881,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u87 Z1211 87),(R u56 (R u51 Z2652 51) 56),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1426,(R Z3096 u59 59),Z1426,Z1426⟩⟩,⟨⟨Z521,(R u98 Z1828 98),Z3733,Z521⟩,⟨(R u51 Z937 51),(R (R Z2217 u111 111) u123 123),Z3938,(R u51 Z937 51)⟩,⟨(R Z1282 u81 81),(R u56 Z2767 56),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z1469 u61 61),(R (R Z3225 u125 125) u128 128),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1481,(R u63 Z3246 63),(R u65 Z28 65)⟩,⟨(R u79 Z544 79),(R u53 (R u39 Z1866 39) 53),Z3741,(R u79 Z544 79)⟩,⟨(R (R Z967 u81 81) u115 115),Z2233,Z3958,(R (R Z967 u81 81) u115 115)⟩,⟨Z1288,(R u56 Z2871 56),Z1288,Z1288⟩⟩,⟨⟨(R Z193 u66 66),Z1527,Z3337,(R Z193 u66 66)⟩,⟨(R u80 Z598 80),(R (R u39 Z1979 39) u55 55),Z3828,(R u80 Z598 80)⟩,⟨(R u87 Z1051 87),(R Z2324 u111 111),(R (R Z4070 u48 48) u112 112),(R u87 Z1051 87)⟩,⟨(R Z1363 u59 59),(R (R Z2961 u123 123) u125 125),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R Z294 u66 66),Z1606,Z3578,(R Z294 u66 66)⟩,⟨(R u79 Z658 79),Z2103,Z3860,(R u79 Z658 79)⟩,⟨(R u119 (R u87 Z1168 87) 119),(R Z2381 u112 112),(R u119 (R u87 Z1168 87) 119),(R u119 (R u87 Z1168 87) 119)⟩,⟨Z1400,Z2998,Z1400,Z1400⟩⟩,⟨⟨(R u65 Z446 65),(R u51 (R u39 Z1752 39) 51),Z3680,(R u65 Z446 65)⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z2160 98),Z3886,(R u80 (R u79 Z808 79) 80)⟩,⟨Z1236,Z2693,Z1236,Z1236⟩,⟨Z1432,(R (R Z3120 u123 123) u128 128),Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1496 u95 95) u125 125),(R u63 Z3268 63),(R u1 Z101 1)⟩,⟨(R u79 Z550 79),(R (R (R Z1901 u97 97) u103 103) u117 117),Z3786,(R u79 Z550 79)⟩,⟨(R u82 Z997 82),Z2257,(R (R Z4041 u48 48) u112 112),(R u82 Z997 82)⟩,⟨(R u18 Z1308 18),(R u56 (R Z2883 u55 55) 56),(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1534,Z3436,(R u1 Z207 1)⟩,⟨Z618,(R u56 (R u39 Z2014 39) 56),Z3832,Z618⟩,⟨(R u18 Z1081 18),(R (R Z2328 u111 111) u125 125),Z4114,(R u18 Z1081 18)⟩,⟨Z1369,Z2966,Z1369,Z1369⟩⟩,⟨⟨(R u87 Z332 87),(R Z1631 u16 16),Z3593,(R u87 Z332 87)⟩,⟨Z669,(R Z2112 u97 97),Z3866,Z669⟩,⟨Z1182,(R u53 (R u51 Z2499 51) 53),Z1182,Z1182⟩,⟨Z1410,(R Z3015 u114 114),Z1410,Z1410⟩⟩,⟨⟨(R u65 Z452 65),Z1781,Z3686,(R u65 Z452 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2193 u59 59),Z3907,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1264,(R (R (R u53 Z2721 53) u55 55) u61 61),Z1264,Z1264⟩,⟨Z1441,Z3177,Z1441,Z1441⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1501,Z3317,(R u65 Z126 65)⟩,⟨(R u79 Z556 79),(R u34 Z1911 34),Z3792,(R u79 Z556 79)⟩,⟨(R u82 Z1009 82),(R Z2275 u112 112),Z4054,(R u82 Z1009 82)⟩,⟨(R u82 Z1325 82),Z2921,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1541,Z3496,(R u65 Z225 65)⟩,⟨Z628,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3839,Z628⟩,⟨(R u82 Z1115 82),Z2361,(R (R Z4138 u48 48) u112 112),(R u82 Z1115 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2978,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z353,(R u80 Z1649 80),Z3614,Z353⟩,⟨(R u80 Z713 80),(R u34 Z2131 34),Z3877,(R u80 Z713 80)⟩,⟨(R u56 Z1201 56),(R (R (R u51 Z2619 51) u55 55) u59 59),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z1423,(R Z3092 u59 59),Z1423,Z1423⟩⟩,⟨⟨Z515,(R u34 Z1811 34),Z3721,Z515⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2200,Z3925,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1274,Z2753,Z1274,Z1274⟩,⟨Z1446,(R Z3201 u61 61),Z1446,Z1446⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1510,Z3327,(R u65 Z130 65)⟩,⟨Z573,(R u98 Z1937 98),Z3808,Z573⟩,⟨Z1023,(R Z2300 u61 61),Z4063,Z1023⟩,⟨Z1337,(R (R Z2938 u59 59) u61 61),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z239 65),Z1552,Z3572,(R u65 Z239 65)⟩,⟨Z650,Z2076,Z3848,Z650⟩,⟨(R u87 Z1156 87),Z2375,Z4166,(R u87 Z1156 87)⟩,⟨Z1394,Z2992,Z1394,Z1394⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1736 98),Z3632,(R u1 Z420 1)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z2151 98),Z3882,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u87 Z1213 87),(R u56 (R u51 Z2653 51) 56),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z1427,Z3111,Z1427,Z1427⟩⟩,⟨⟨Z522,(R u98 Z1839 98),Z3735,Z522⟩,⟨(R u87 Z948 87),(R (R Z2219 u111 111) u123 123),Z3945,(R u87 Z948 87)⟩,⟨(R Z1283 u81 81),(R u56 Z2768 56),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z1470 u61 61),(R (R Z3226 u125 125) u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
