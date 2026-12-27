import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2082322 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107044960) (lf 90119) (lf 90119)) (lf 15637881001) (lf 16309199059) (lf 3277117)) (node (lf 43433863553039) (lf 132503030800529) (lf 1585320401054597152) (lf 3309941)) (node (lf 30238650327047) (lf 101717107974297) (lf 1974385) (lf 15369207836)) (node (lf 53330676293661) (lf 13423403142) (lf 14020088509751603462204) (lf 12214337590))) (node (node (node (lf 2617434119) (lf 133057014022256) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 14564368533) (lf 3162443)) (node (lf 82208726765350394861289480) (lf 133602945163411) (lf 1612345848116297766) (lf 85771570872336)) (node (lf 119307280507017) (lf 103366643826858) (lf 64329148424243) (lf 827422)) (node (lf 827437) (lf 1663051) (lf 3260681) (lf 12483035194))) (node (node (lf 110512261177481) (lf 11142049619144025096206) (lf 53332287348761) (lf 3211609)) (node (lf 7674638256168252850316) (lf 12685090997) (lf 108807751488355205353373736) (lf 133050571571216)) (node (lf 32437673615371) (lf 103916399665309) (lf 112434676543674628493180980) (lf 639011)) (node (lf 56628540137479) (lf 14027432077) (lf 3473695) (lf 16241279040))) (node (node (lf 13624500363) (lf 35737416622097) (lf 14765670602) (lf 3424615)) (node (lf 14161207443) (lf 101167352037526) (lf 15235375275) (lf 131951596797976)) (node (lf 8117414157133615890572) (lf 1679561) (lf 136905574121656) (lf 1335420)) (node (lf 8486322021408760414342) (lf 62128917192783) (lf 3506479) (lf 15435874382)))) (node (node (node (node (lf 1204359) (lf 15436914790) (lf 1204359) (lf 1204359)) (lf 10994520700901422022666) (lf 5973385299) (lf 3440961)) (node (lf 43432789794823) (lf 1080961229026295952) (lf 1089997568963535010) (lf 3424633)) (node (lf 100615582834835) (lf 136901614297241) (lf 1657386792527921200) (lf 136349911810076)) (node (lf 10805805208) (lf 7047028807) (lf 3227907) (lf 12214599734))) (node (node (node (lf 10134610055) (lf 16241361010) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 9003002018649834406036) (lf 3440975)) (node (lf 88520417992845) (lf 8929061900174174208146) (lf 127558852821190) (lf 95667175669776)) (node (lf 119307280490633) (lf 103366643826858) (lf 134706483585203) (lf 16241279006)) (node (lf 1482915) (lf 1679437) (lf 3490065) (lf 131953878499386))) (node (node (lf 1812045835) (lf 1360112928808026126) (lf 53332287332377) (lf 3408225)) (node (lf 1812111379) (lf 16443154581) (lf 136904835915977) (lf 10200793112)) (node (lf 51131384569883) (lf 35738222010417) (lf 136905641074869) (lf 786467)) (node (lf 96218610196615) (lf 8707854109071898132620) (lf 3195173) (lf 704579))) (node (node (lf 95118293049483) (lf 62126769446957) (lf 68725987057741) (lf 3211625)) (node (lf 99516339658901) (lf 66524279136309) (lf 129757540335786) (lf 10469228572)) (node (lf 1288046537603203086) (lf 1876173) (lf 1024115) (lf 11677491246)) (node (lf 7046766631) (lf 53331750395921) (lf 3162419) (lf 1015886)))) (node (node (node (node (lf 1335443) (lf 16643981413) (lf 1335443) (lf 1335443)) (lf 102815948431499) (lf 5973385237) (lf 3547567)) (node (lf 96216999387271) (lf 102816619602099) (lf 958565) (lf 3539321)) (node (lf 1253401) (lf 1116994424628740264) (lf 132506789224625) (lf 11677319198)) (node (lf 319523) (lf 14027399367) (lf 3326211) (lf 131953610063926))) (node (node (lf 13355901063) (lf 11611234445) (lf 1540279456911474710) (lf 3162451)) (node (lf 97317584773263) (lf 4094107701) (lf 127008761233574) (lf 9664225296)) (node (lf 7969822190145161576596) (lf 35738222026781) (lf 134156727763122) (lf 11678277678)) (node (lf 1482925) (lf 7315529805) (lf 3522841) (lf 548928))) (node (node (lf 2885902347) (lf 96768768688294) (lf 103972048106303450790821912) (lf 3514795)) (node (lf 5570224147) (lf 1396146674501828630) (lf 132506789159081) (lf 102264782405656)) (node (lf 121508719763613) (lf 1441187618913386528) (lf 1693419988130267224) (lf 1876131)) (node (lf 127004935774343) (lf 12322785372643846045710) (lf 3162407) (lf 16107044931))) (node (node (lf 112710479126669) (lf 91880723694654925561987088) (lf 14832803997) (lf 3309933)) (node (lf 1237015) (lf 66524279136297) (lf 68727060930605) (lf 100066027552796)) (node (lf 35736342749213) (lf 47834058006599) (lf 8389566557) (lf 11677769774)) (node (lf 3825541129) (lf 132505178579089) (lf 3359031) (lf 15435874390)))) (node (node (node (node (lf 4764803079) (lf 131956831289446) (lf 4764803079) (lf 4764803079)) (lf 12550791339) (lf 14564368595) (lf 3260741)) (node (lf 95667109314694) (lf 133603213615283) (lf 2007269) (lf 3391869)) (node (lf 84122774184073) (lf 4094124059) (lf 132506722107568) (lf 548894)) (node (lf 1368227) (lf 15638077641) (lf 3514795) (lf 12482773050))) (node (node (lf 9740205152083657170950) (lf 15906349229) (lf 53332287348821) (lf 3424599)) (node (lf 114909770817673) (lf 12416622771) (lf 62129454243881) (lf 9664503824)) (node (lf 17044376608787) (lf 35738221912093) (lf 68727597867123) (lf 12483584058)) (node (lf 1368103) (lf 15906480331) (lf 3391773) (lf 827456))) (node (node (lf 11476770955) (lf 96218677297294) (lf 119311240331416) (lf 3260771)) (node (lf 10134659219) (lf 101717107957911) (lf 9150666052578913616040) (lf 10201251864)) (node (lf 990879889489035404) (lf 680003) (lf 136905641238745) (lf 16241680498)) (node (lf 127005875298439) (lf 1712209) (lf 3326251) (lf 704590))) (node (node (lf 17043571204107) (lf 97318524493969) (lf 53332555800609) (lf 3482023)) (node (lf 47832447000599) (lf 35737953443865) (lf 16175177901) (lf 10469621788)) (node (lf 35736342749201) (lf 47834057990151) (lf 8389369917) (lf 133052584837166)) (node (lf 15637749927) (lf 1728595) (lf 3522871) (lf 1015894))))) (node (node (node (node (node (lf 286739) (lf 16241279072) (lf 286739) (lf 286739)) (lf 15637749897) (lf 16309182611) (lf 3350935)) (node (lf 25840603750411) (lf 797232803100295312) (lf 1859683) (lf 3342709)) (node (lf 47830836371463) (lf 136901614297269) (lf 62129722499121) (lf 126454307012636)) (node (lf 53330676293657) (lf 1646665) (lf 3162371) (lf 12214362166))) (node (node (node (lf 4765048839) (lf 136355548954736) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 16443482325) (lf 3244363)) (node (lf 82209907429036952849072140) (lf 133603213598867) (lf 1612345848116068390) (lf 9663922192)) (node (lf 101715631349909) (lf 103366643826858) (lf 7718199347) (lf 1875998)) (node (lf 10773348927599370633250) (lf 1486229663507824650) (lf 3326217) (lf 12483076154))) (node (node (lf 900812294115631238) (lf 1360113478899417126) (lf 66526426882121) (lf 3244381)) (node (lf 7674638256168252850312) (lf 16443187381) (lf 136905372803303) (lf 136349106503696)) (node (lf 10404224881745549475850) (lf 103916399599773) (lf 136905641320661) (lf 1335374)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 3490079) (lf 16643981376))) (node (node (lf 909820592747806859) (lf 62126769446959) (lf 1810525) (lf 3457383)) (node (lf 14161436819) (lf 100617260679318) (lf 15839543498) (lf 133051108442136)) (node (lf 1288047087694594070) (lf 1745097) (lf 136905573990584) (lf 100067235512366)) (node (lf 1384489) (lf 53331750412305) (lf 3522863) (lf 16107044942)))) (node (node (node (node (lf 1335431) (lf 16108003440) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 6241820755) (lf 3473729)) (node (lf 43433863667727) (lf 1080961228892078224) (lf 827491) (lf 3449251)) (node (lf 100615582834823) (lf 136901614280857) (lf 1657386792527724592) (lf 10469998620)) (node (lf 10805805200) (lf 5436416009) (lf 3260675) (lf 12214640694))) (node (node (node (lf 11208351879) (lf 16644014200) (lf 11208351879) (lf 11208351879)) (lf 4094009357) (lf 48934106587159) (lf 3457359)) (node (lf 114908697059469) (lf 1482805) (lf 127558852821158) (lf 100065222246416)) (node (lf 119307817394313) (lf 12550815914) (lf 133605898215603) (lf 16643981342)) (node (lf 1417385) (lf 6241755211) (lf 3375385) (lf 133053390143546))) (node (node (lf 1812062219) (lf 97318524510375) (lf 66526963769417) (lf 3440993)) (node (lf 3422724115) (lf 1499191) (lf 136904835915945) (lf 10939990040)) (node (lf 51131384569869) (lf 35737953509409) (lf 1103514964915290292) (lf 1335392)) (node (lf 127005338443943) (lf 44535523139655) (lf 3260709) (lf 786499))) (node (node (lf 112710479093899) (lf 35737416572945) (lf 53332555702301) (lf 3309929)) (node (lf 117108525703317) (lf 35737953558569) (lf 15168258218) (lf 10469269532)) (node (lf 1318945) (lf 1876181) (lf 1024059) (lf 11677581358)) (node (lf 3825606697) (lf 62128917192777) (lf 3277107) (lf 786518)))) (node (node (node (node (lf 89070240874630) (lf 16644874360) (lf 89070240874630) (lf 89070240874630)) (lf 12550774955) (lf 7852499029) (lf 3178821)) (node (lf 79174434898054) (lf 100617462112403) (lf 1876195) (lf 3187075)) (node (lf 84628054252200188107210772) (lf 1531963) (lf 132506990739664) (lf 12214255646)) (node (lf 352291) (lf 14564270279) (lf 3350935) (lf 133053121708086))) (node (node (lf 13356032135) (lf 15906218155) (lf 1540279456911376406) (lf 3277139)) (node (lf 114910844559503) (lf 4094074901) (lf 1908841) (lf 9664315408)) (node (lf 7969822186296669536392) (lf 68723839311931) (lf 1099011914909499570) (lf 12214255651)) (node (lf 1876141) (lf 6241755149) (lf 3162395) (lf 639040))) (node (node (lf 5033385995) (lf 792729753094504590) (lf 136903762026649) (lf 3539297)) (node (lf 3422773267) (lf 1396146674501730326) (lf 136904835670185) (lf 10201071640)) (node (lf 121508719730837) (lf 1441187618644951072) (lf 1693419988130267192) (lf 15436374118)) (node (lf 100617059360903) (lf 1504246261309063182) (lf 3309863) (lf 16241279043))) (node (node (lf 112711552966797) (lf 91882494582086001678942224) (lf 14832738461) (lf 3285391)) (node (lf 17044108140563) (lf 66524279136281) (lf 13429734148748914294828) (lf 102265050841116)) (node (lf 53328528793629) (lf 56630151028807) (lf 8389566525) (lf 15369355310)) (node (lf 11879653543) (lf 132505178546321) (lf 3424567) (lf 16107044950)))) (node (node (node (node (lf 1543626759) (lf 133056342933606) (lf 1543626759) (lf 1543626759)) (lf 11745452171) (lf 16443416787) (lf 3293509)) (node (lf 1187857) (lf 133602810945683) (lf 1892455) (lf 3416479)) (node (lf 119307280507029) (lf 3959840795) (lf 1990771) (lf 639006)) (node (lf 1400995) (lf 14027399305) (lf 3547567) (lf 12482797626))) (node (node (lf 84122371432583) (lf 15906218125) (lf 66526426882133) (lf 3473751)) (node (lf 6493974569610265067656) (lf 12685058227) (lf 66528037642313) (lf 15369109520)) (node (lf 17044376608779) (lf 68723839311917) (lf 68727597867093) (lf 524323)) (node (lf 56628540153895) (lf 13758980237) (lf 3359007) (lf 1876032))) (node (node (lf 13624254603) (lf 1450033) (lf 1810643) (lf 3309923)) (node (lf 12013707411) (lf 100617327796375) (lf 15906660555) (lf 10201333784)) (node (lf 990895282853224596) (lf 811075) (lf 136905641107641) (lf 16643981347)) (node (lf 6715398561535624495238) (lf 53331750412365) (lf 3359023) (lf 786510))) (node (node (lf 17043571204103) (lf 132503030849705) (lf 1585320401323098192) (lf 3506545)) (node (lf 30238650327059) (lf 66524816023593) (lf 15906480301) (lf 10469687324)) (node (lf 53328528793617) (lf 98531217821732469624815622) (lf 68727329366109) (lf 136351119769646)) (node (lf 12416589993) (lf 63227757764691) (lf 3178809) (lf 827488))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981408) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8560118009301034123400) (lf 133055135768722) (lf 3375425)) (node (lf 43432789794827) (lf 1080961229026328744) (lf 13060808269526108487714) (lf 3252619)) (node (lf 47832447049751) (lf 101717107875993) (lf 62129454063665) (lf 131951865233436)) (node (lf 53330676293649) (lf 5436416071) (lf 3187075) (lf 12214452278))) (node (node (node (lf 11208302727) (lf 16107143280) (lf 11208302727) (lf 11208302727)) (lf 7315234859) (lf 14832803989) (lf 3342667)) (node (lf 82209907429036952849072136) (lf 6863008549520194945170) (lf 1612345298024710182) (lf 9663963152)) (node (lf 119307817394325) (lf 12617998514) (lf 134706483716307) (lf 15435874334)) (node (lf 1384611) (lf 1679563) (lf 3293455) (lf 15369453626))) (node (node (lf 900812294652502150) (lf 1360113478899417102) (lf 66526426882073) (lf 3318163)) (node (lf 7674638256168252833928) (lf 12685058197) (lf 132506789404873) (lf 9664692240)) (node (lf 1286173) (lf 103916332548268) (lf 136905641320629) (lf 704547)) (node (lf 88859811120682653817520134) (lf 14832738445) (lf 3522847) (lf 1015872))) (node (node (lf 86321394720907) (lf 62125695688721) (lf 68725987057749) (lf 3506535)) (node (lf 945853788350218387) (lf 1515577) (lf 15839543466) (lf 136349643374616)) (node (lf 1288047087694594062) (lf 1876169) (lf 1121530463204868280) (lf 102266258800686)) (node (lf 3288670247) (lf 62127843434513) (lf 3211569) (lf 16241279054)))) (node (node (node (node (lf 1204363) (lf 16241279077) (lf 1204363) (lf 1204363)) (lf 96218878664843) (lf 7852433491) (lf 3506497)) (node (lf 81604190059559036492267526) (lf 1466419) (lf 860261) (lf 3473785)) (node (lf 83573018345606) (lf 136901614182553) (lf 1657386792259289136) (lf 286750)) (node (lf 10805772432) (lf 7047159881) (lf 3285391) (lf 15369420854))) (node (node (lf 13355835527) (lf 11879686315) (lf 48934106488855) (lf 3490127)) (node (lf 88520417992841) (lf 3557187605) (lf 1044962122311188646) (lf 102264245534736)) (node (lf 6789122479188201341064) (lf 1548349) (lf 134156727894226) (lf 1015838)) (node (lf 1482921) (lf 7315497035) (lf 3424537) (lf 136351925076026))) (node (node (lf 2885804043) (lf 96218744414351) (lf 53332287234073) (lf 3473761)) (node (lf 1812127763) (lf 31339772698647) (lf 136905372803273) (lf 95667712540696)) (node (lf 85837127663781805736280084) (lf 1441187618913452080) (lf 1117027413064843444) (lf 1876003)) (node (lf 100616656707719) (lf 44535523106831) (lf 3309861) (lf 1876035))) (node (node (lf 112711552835723) (lf 62126769446953) (lf 68725987057693) (lf 3342697)) (node (lf 954862087250813074) (lf 35737953558553) (lf 1941613) (lf 10940022812)) (node (lf 18144022470681) (lf 125358554317000) (lf 942139) (lf 11677646894)) (node (lf 3288670217) (lf 53331750363153) (lf 3309875) (lf 827478)))) (node (node (node (node (lf 1105927) (lf 1015909) (lf 1105927) (lf 1105927)) (lf 11611234443) (lf 6241820693) (lf 3195205)) (node (lf 95667176464522) (lf 133602945179827) (lf 1908965) (lf 3219847)) (node (lf 84628054252200188107210760) (lf 4094124083) (lf 132506990739632) (lf 12482723870)) (node (lf 417827) (lf 15638012103) (lf 3449251) (lf 136351656640566))) (node (node (lf 7305658333200028598407) (lf 12685025453) (lf 1540278906820018198) (lf 3342675)) (node (lf 97317584773261) (lf 7852236853) (lf 66528037642343) (lf 9664380944)) (node (lf 7969822190145161576584) (lf 35738221977629) (lf 133605831098546) (lf 12215148598)) (node (lf 1876149) (lf 14027432139) (lf 3244315) (lf 704576))) (node (node (lf 5033517067) (lf 96768768688270) (lf 136903761928345) (lf 3162467)) (node (lf 5570256915) (lf 1396146124410372118) (lf 8855486620552901755048) (lf 10201096216)) (node (lf 121508719730829) (lf 581699) (lf 1693419988130136120) (lf 16107462768)) (node (lf 127005875364007) (lf 1504246261309030414) (lf 3162411) (lf 16643981379))) (node (node (lf 918828891648401546) (lf 97318524526737) (lf 121510263619740) (lf 3375473)) (node (lf 30238650343447) (lf 35737953542169) (lf 13429788191944442740780) (lf 10469507100)) (node (lf 35736342749209) (lf 56630687899719) (lf 8389501021) (lf 126455514972206)) (node (lf 12416524455) (lf 131955422757064) (lf 3473719) (lf 16241279062)))) (node (node (node (node (lf 2617368583) (lf 136354877866086) (lf 2617368583) (lf 2617368583)) (lf 12550758539) (lf 14832836821) (lf 3342661)) (node (lf 26940249612303) (lf 102816619585683) (lf 57731273252903) (lf 3383707)) (node (lf 101715631349911) (lf 3959775259) (lf 7852679251) (lf 704542)) (node (lf 1466531) (lf 15638143177) (lf 3383707) (lf 12482887738))) (node (node (lf 92919001391241) (lf 1433647) (lf 53332287348809) (lf 3490135)) (node (lf 7674566190327676371080) (lf 12148170901) (lf 108807456308923179341512744) (lf 126453501706256)) (node (lf 32437673631771) (lf 68723839311901) (lf 68727597867061) (lf 1335360)) (node (lf 30239724199943) (lf 14832771277) (lf 3408159) (lf 15435874368))) (node (node (lf 11476787339) (lf 35737416622125) (lf 1810635) (lf 3342691)) (node (lf 14161191059) (lf 101167352135846) (lf 15906660523) (lf 15369175064)) (node (lf 990895282853224588) (lf 696397) (lf 136904835801273) (lf 16644333688)) (node (lf 8486322024707362447522) (lf 62127843434573) (lf 3440943) (lf 827470))) (node (node (lf 25840603766799) (lf 132503030849681) (lf 1585320401323098144) (lf 3539313)) (node (lf 47830836371475) (lf 66524816023577) (lf 132507057627309) (lf 10469769244)) (node (lf 53330676293663) (lf 127007083520135) (lf 68727329235005) (lf 11677958190)) (node (lf 11879653513) (lf 47834460741651) (lf 3211577) (lf 1876064))))) (node (node (node (node (node (lf 1138823) (lf 1015904) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 1744981) (lf 3408193)) (node (lf 25840603750407) (lf 1080961229026328720) (lf 16309346531) (lf 3375481)) (node (lf 47832446984199) (lf 136901614297257) (lf 1657386792527921232) (lf 133051376877596)) (node (lf 88521223381137) (lf 5973286983) (lf 3195139) (lf 12214517814))) (node (node (node (lf 13355786375) (lf 136355683172466) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 16443416725) (lf 3359055)) (node (lf 79724190736521) (lf 8929043885775664726162) (lf 128108608643239) (lf 10939924496)) (node (lf 101715094446217) (lf 12617998506) (lf 134706483716275) (lf 16107044894)) (node (lf 1417379) (lf 1663115) (lf 3457297) (lf 126456320278586))) (node (node (lf 1138699) (lf 1360113478899384334) (lf 66526963769429) (lf 3375457)) (node (lf 1204243) (lf 16443220149) (lf 132506789404841) (lf 85772107743256)) (node (lf 33537051025421) (lf 103915929829532) (lf 134706483601589) (lf 1335382)) (node (lf 100617059377319) (lf 15906480269) (lf 3178789) (lf 639043))) (node (node (lf 95117487743115) (lf 35737416605713) (lf 53332555767837) (lf 3539303)) (node (lf 86321931657363) (lf 35737953558581) (lf 15839346858) (lf 10201563160)) (node (lf 1288047087694561294) (lf 1745101) (lf 136904768684216) (lf 11677466670)) (node (lf 3825541159) (lf 62128917192781) (lf 3309873) (lf 16643981390)))) (node (node (node (node (lf 1335435) (lf 16242221170) (lf 1335435) (lf 1335435)) (lf 11745468587) (lf 6241853525) (lf 3522881)) (node (lf 96216999387275) (lf 92487031319405306755432466) (lf 893029) (lf 3506553)) (node (lf 100065692762246) (lf 833265998702641304) (lf 132507057856689) (lf 1335326)) (node (lf 1335331) (lf 5973286921) (lf 3293443) (lf 126456051843126))) (node (node (lf 11208417415) (lf 12684992683) (lf 1540279456911474758) (lf 3539279)) (node (lf 114908697059465) (lf 7852171315) (lf 127558852591782) (lf 9664200720)) (node (lf 7969714099905612644488) (lf 35738222026805) (lf 134156727894194) (lf 11677319203)) (node (lf 1876137) (lf 6241787981) (lf 3490073) (lf 12483264570))) (node (node (lf 5033287691) (lf 792729753094504590) (lf 66526963769369) (lf 3490145)) (node (lf 3422740499) (lf 1396146674501828646) (lf 136905372803241) (lf 100065759117336)) (node (lf 103914654638221) (lf 1441187618913452064) (lf 2039929) (lf 1335397)) (node (lf 127005875314855) (lf 1504246261309063238) (lf 3326245) (lf 15435874371))) (node (node (lf 95118293082253) (lf 62126769446929) (lf 12839492372788570325020) (lf 3244397)) (node (lf 954862087519248530) (lf 66524816023607) (lf 68727060930637) (lf 95667980976156)) (node (lf 18144022470673) (lf 1630279) (lf 207816020082746) (lf 11677728814)) (node (lf 7046832169) (lf 62128917192721) (lf 3326259) (lf 1876054)))) (node (node (node (node (lf 1006706695) (lf 1876092) (lf 1006706695) (lf 1006706695)) (lf 102816082649227) (lf 7852433429) (lf 3227973)) (node (lf 95667176464518) (lf 102816485367955) (lf 1941733) (lf 3342715)) (node (lf 88520954929301) (lf 4094124075) (lf 132506990543024) (lf 524318)) (node (lf 811043) (lf 14564335817) (lf 3482023) (lf 12214829110))) (node (node (lf 9740205152083120300038) (lf 15906250925) (lf 1777753) (lf 3359063)) (node (lf 114909770817677) (lf 7852171285) (lf 62129454243913) (lf 9664462864)) (node (lf 7969822190145161560200) (lf 68723839311925) (lf 2007157) (lf 12482723875)) (node (lf 1026919682631073954) (lf 14832738507) (lf 3326235) (lf 786496))) (node (node (lf 9597722763) (lf 96768768655502) (lf 136354006204616) (lf 3228003)) (node (lf 5570453523) (lf 101717107957927) (lf 9150634525732254580904) (lf 10201186328)) (node (lf 846764701413179532) (lf 614467) (lf 1693419987324829752) (lf 16241279011)) (node (lf 127005338427527) (lf 1504245711217672206) (lf 3309867) (lf 1015875))) (node (node (lf 1171471) (lf 132503030849709) (lf 53332555800657) (lf 3457393)) (node (lf 47830836387863) (lf 66524816023605) (lf 16175177933) (lf 10469531676)) (node (lf 53328528793625) (lf 56630687948871) (lf 8389500989) (lf 131953073193006)) (node (lf 11342766217) (lf 114912656949392) (lf 3506487) (lf 16643981398)))) (node (node (node (node (lf 4764852231) (lf 15436054630) (lf 4764852231) (lf 4764852231)) (lf 6862972516324592599178) (lf 16443449557) (lf 3342663)) (node (lf 44533509398543) (lf 133603213631667) (lf 1612345848116297798) (lf 83572547584016)) (node (lf 119307817394327) (lf 103916399648939) (lf 7852679219) (lf 786462)) (node (lf 1859747) (lf 15638012041) (lf 3211529) (lf 12482953274))) (node (node (lf 110511187435657) (lf 26941189316623) (lf 66526963769431) (lf 3539287)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 108807751456828358694338600) (lf 131951059927056)) (node (lf 32437673615379) (lf 95509714816837451367415836) (lf 112434528969722038816768052) (lf 1335363)) (node (lf 56628540203047) (lf 15906513101) (lf 3440927) (lf 16107044928))) (node (node (lf 13624270987) (lf 35737416622121) (lf 1728715) (lf 3359079)) (node (lf 12013723795) (lf 101167352135830) (lf 15906463915) (lf 126454038577176)) (node (lf 990895282651824268) (lf 11953940565911115726914) (lf 136905574121688) (lf 1015843)) (node (lf 8486285992611741450374) (lf 53331750412361) (lf 3457327) (lf 1876046))) (node (node (lf 43432789811215) (lf 132503030833297) (lf 1585320401323032608) (lf 3277173)) (node (lf 47832446984211) (lf 94300641405253634983526424) (lf 1080994217999302828) (lf 10469810204)) (node (lf 53328528777233) (lf 15436677319) (lf 68726792364093) (lf 102266795671606)) (node (lf 15637815465) (lf 12470512450370236071954) (lf 3277113) (lf 15435874400))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b6132826f0ecd 0x20b435482630d5d 0x20be1f083ce905b 0x197a418c39706d9) (w 0x1a742dd48338d3a 0x58c41ac6050b77 0x20e634585dc906f 0x1a3241dc69d0c09)) (q (w 0x1a3633185530b2e 0xd4c307c59b0c1d 0xd4c2cc860c907b 0x1a2c344483f8b86) (w 0x154c421c6091083 0x211e24384a8908b 0x192a424c69d0bb5 0x2136344884b8d16))) (q (q (w 0x1202427c5550902 0x12d42a8485182fa 0x21562dd864690a7 0x1a74343485782ce) (w 0x1654344855490b3 0x217634e864690b7 0x127c42fc8330d0d 0x1732430c4b510a6)) (q (w 0xd7c0d1861b0c8a 0x21962cb866290c7 0x20ec2ed4867894a 0x21a642c85f09077) (w 0x19d2435c1f909b1 0xf241b6486d8d3a 0x21c6426855490df 0x1712439c6470901)))) (q (q (q (w 0x21de0b288758b36 0x13d430b86850cdd 0x19442d444f586be 0x19be10c82588b53) (w 0xc9a43cc1bf0485 0x21f6122887b840e 0xb7a2edc59d0bb6 0x74c170487f853e)) (q (w 0x212433a48818216 0x221613183529107 0x221e2ef86790b81 0x222638882190e29) (w 0x222e0be81790d6d 0x22360ce82a30025 0xb3a2f4c6930bd1 0xb0c2a6488f85de))) (q (q (w 0x141c436865e9123 0x225602f84e69127 0x83c13b84f904aa 0x5dc07a8166912f) (w 0x226e15c82a49133 0x227626181d50955 0xd4444fc83502cd 0x228e3a380129143)) (q (w 0x193a452c4370865 0x22a630688a78ca2 0x19e431548ab88fe 0x18b6328862c915b) (w 0x16542f948af8bc2 0x22ce42a847e9163 0x4a45ac7610025 0x1d2c009473d8e7a))))) (q (q (q (q (w 0x1ce639c80128e97 0x91c45bc5970bbd 0x1d4400948b98c16 0x22ee34e85f08ea3) (w 0x181245ec8430aa9 0x230616988bf9176 0xb4c461c5990bed 0x1a2c31c48c58b86)) (q (w 0x10cc464c5bf118f 0x233634e86369197 0xb52467c8b10b7d 0x4a468c5c31186) (w 0x166c2f147358e6a 0x178e46386288b37 0x1fda469c3d50866 0x23563da878705de))) (q (q (w 0x1e5246bc1d505c5 0x23663c48787087e 0x1a6246dc8cd0c8d 0x16642e146998d36) (w 0x170e0fc81b68b33 0x1e243db82ef1009 0x17f434a85c891bb 0x16342f545fd8346)) (q (w 0x6da2c6c5cb051e 0xd7a3a3c7ef0e8e 0x1d840db48df8c26 0x164c2e74761902e) (w 0x15142e145938346 0x6642b185670932 0x173e24c852e8b87 0xd42470c8490c8d)))) (q (q (q (w 0x85c3a548e39152 0x86412848e58ede 0x23a610c84e691cf 0xd42475c48709c9) (w 0x1a7431348ed9172 0xf54478c64711df 0x207c261882491e7 0x23de45685c091eb)) (q (w 0x23e63f984c30fe1 0x17ca47dc8650c75 0x54c07745f39072 0x1c720a9c2c5084a) (w 0x18e42e0843302ce 0x17742ef85950b2e 0x177e4658166884b 0x20e638e88d30e35))) (q (q (w 0x962469c1d5095d 0xa7c38a48fd83aa 0x1cb42b4856b0e52 0xccc198870a91ff) (w 0x1bbc19e877c9203 0x20fe41f81669207 0x18ac21983d50fb1 0x17042ca85970c72)) (q (w 0x165641c81670b7e 0xc9a2fec5fd05fd 0x1cc40094839842e 0x1d0e3a18012920b) (w 0x562483c2bd01dd 0x1264296490988e6 0x85c12a490b8926 0x91c4438166921b)))))) (q (q (q (q (q (w 0x77e0cc81de921f 0x145c28a839909ad 0x1c9409e87029223 0x12642b049138f4e) (w 0xa7416f4915892a 0xe7428c49178212 0x165c33b4919872e 0x1db421f877a9237)) (q (w 0x8bc11c84e6923b 0x125c1df84fe923f 0x248e13083529243 0x2ea441c8830a11) (w 0xc42492c05900ba 0x1c9a493c1ab0362 0xb0419249298a2e 0x18141a7492b8572))) (q (q (w 0x24be2f98248925b 0x171c498c6930b05 0x154a499c1a3000a 0x14e439549358966) (w 0x24e617787c4926f 0xd4249bc9370e59 0x1249dc2451076 0xb422c1c5850b06)) (q (w 0x155a2c2c59d0be2 0xd3a2cec2d310d2 0xc943028869865a 0xbb417786e4927b) (w 0x7760cc81dc927f 0x25063b182ef0ecd 0x15524a1c32d10f5 0x6fc252494585e6)))) (q (q (q (w 0x67c2498488928f 0x17402f84ea8913 0x252e17783529293 0x1eca4a6c3310f65) (w 0x21b4313494f84de 0x19dc2cb860a90db 0x19de17787168b2f 0xb424a8c8830489)) (q (w 0x254e1a788bf917e 0x2556117823504a9 0x10124abc1f304a9 0x1a4c31849598836) (w 0x256e259849e8c63 0xc92310c6930c41 0x98435f486990d2 0x8f4131895d8eee))) (q (q (w 0x2576416895c92bf 0x1f0a4b0c8cd0ce9 0x1a2c330496385e6 0x220e44182468cc3) (w 0x189a4b2c41d06d9 0x7fc26b485990b2 0x90a26bc5130a2e 0xb0c2a545f38be6)) (q (w 0x15524b3c55f0ace 0x6ac1434969888a 0xa3419542878512 0x25ae25985668513) (w 0x157c2b1820109a9 0x25be45b824492db 0xb7c4b8c1f503bd 0x1b2e365801292e7))))) (q (q (q (q (w 0x184a4bac8b105a1 0x24c61af80051262 0x15324bbc5310fc9 0x6940094979858e) (w 0x25ee14f82e2834b 0xcaa4bec4b30ac1 0xb1c1a3497f853e 0x260e1c983809303)) (q (w 0x1202471c8e308f9 0x194433d498587de 0x2626220847c930f 0x262e2af82010ac5) (w 0x26363b1807d0d55 0x147c2c6c58d0345 0xf1405f498f855e 0x23242184991877a))) (q (q (w 0x215423e499382c6 0x265e07b8162932b 0xb7a4ccc29f0a69 0x121c29642938526) (w 0xb4446781669337 0x267e19e834e933b 0x146245ec8bd069d 0x236c24049a18986)) (q (w 0x12cc28c49a38866 0xd4c2ab825b134b 0xb1c19149a785fa 0x215424049a9857e) (w 0xf8c4d6c1651357 0x4f40b149af80fe 0x3dc22088ca9363 0x255c12c49b3932e)))) (q (q (q (w 0x261e4c3864e92af 0xfae25b83eb0a0d 0x150c0db84f909b1 0xe9c27549b58a8e) (w 0xa924dcc487136f 0x14b429a821d0a8e 0x3439884871372 0x26ee0be87669373)) (q (w 0x26f624088f1079d 0x230e16888c30c79 0x6da467c8cf05a1 0x262c4b682b909f2) (w 0xb9416849bf8ac6 0x199424f84b30ac2 0x10cc31e86510bee 0x1b324e0c28d0ec6))) (q (q (w 0xddc4e0845301f2 0x120c4df84370eda 0x1cc42a1852d0a62 0x27063ba87630ee6) (w 0x212e31c884b08f9 0x414377843302e6 0x118c2388377123a 0x11843b6876f0e22)) (q (w 0x26e43ba876b1382 0x23240b349b98ec6 0x26ac0b149c18862 0x27161f085069387) (w 0x4144e3c8cb02c5 0x272e03280629393 0x12aa4e6c21d12fd 0xf7c24049cf898e))))))) (q (q (q (q (q (q (w 0x1d942b5877c93a3 0x27560b986ee93a7 0x26e64dc89cd13a5 0x26e24ebc15f0ddd) (w 0x137419549b9874e 0x274c446853513b3 0x27762b5876493b7 0x11824dcc9b913b5)) (q (w 0x150c29889bf083a 0xb824dfc7730e62 0x1c424edc1cd060a 0x18741af49df9376) (w 0x266414f89d88c3b 0x11f24ecc76313a6 0x1184231847113aa 0x10cc31b869d0c8e))) (q (q (w 0x24744ec8711020a 0x1dbc3b5876d06ee 0x274a4dfc775137e 0x25042aa49d59332) (w 0x18dc34e86871283 0x27543b181050866 0x1dac3888377123a 0x150c3bd876d0ede)) (q (w 0x26fc26d852d0a6e 0x7444e749bf8eea 0x12aa4eac1b709fe 0x6ac4da84a90066) (w 0x121c296854713aa 0x1cc44dc89bf06ce 0x120c27549b58ee6 0x11f442e85f09373)))) (q (q (q (w 0x1dc0b345f185a2 0x224e449849e937f 0x276607c81831345 0x278625a83e11125) (w 0x22324f1c6510c79 0x183c4cf49e5843a 0x18442fc49e78ca6 0x279e4f3847c8bf3)) (q (w 0x27a621986790c75 0x27ae283898708f5 0xf84417886d0a0d 0x27b62fc82d490db) (w 0x5ac12d80c10d51 0x142a04ec077013a 0x26ec23e49ef87c2 0x27ce21b847c93e3))) (q (q (w 0xb7c4fac02f03bd 0x27a433149f785ba 0x3c4252843713d3 0xb7416f81b90b86) (w 0x27e62a281b7060e 0xb7416f81ad13e9 0x27ee259889293eb 0xdb41e183b908c1)) (q (w 0x10ba4dac773136a 0xf841bb850712c2 0x142c04e83d492c3 0x191c33a86290902) (w 0x18dc31c869d0d16 0x27ea04ec3e1085e 0xc3432d8567090a 0x151430d81b70c8a))))) (q (q (q (q (w 0x10e44b686cd06be 0x58a31bc43d0882 0x1a4c3094639820a 0xdb2309c35f0caa) (w 0x27fe27b89fd8802 0x27421b86371239 0xf1c3b583e106ee 0x1da41d483bf09f6)) (q (w 0x1dcc3b887310e5e 0x26d41fc84ed0a36 0x18de3b687770eea 0x150430d86450d01) (w 0x18dc4fe4a0186be 0x127a31bc9b50ee6 0x7ec1704a03896a 0x18de31b876e940b))) (q (q (w 0x281e32588c70861 0x26d43b989ff0c6d 0x12ac0fa85668c6f 0x13ec0db4a098996) (w 0x282e20d854506da 0x28362438a090ac6 0x283e26581cf0955 0x28462a282950a5d)) (q (w 0x10e430bc61706bd 0x275a509c685087a 0x11b429782bd0576 0x132c4f58a0b036e) (w 0x2741b784a90966 0x18dc24383f909da 0x1cc43b989b50efa 0xc2c0db49d787c2)))) (q (q (q (w 0x11045048a0d0d9a 0x13ec1e389d7086e 0xdb43b7876b077e 0x1cc4200845b0eda) (w 0x18dc24389b50ee6 0xcc1c049d78eee 0x28362548a0b8956 0x21ae254886b0961)) (q (w 0xefc1e3809d0ed5 0x10043b6891d06da 0x1ddc4da83f909da 0x121c4eb886b06de) (w 0x2763b787730c6e 0x27231bc4c30abd 0x2764da877313fe 0x13524dac3a109cd))) (q (q (w 0xa5429849d783f2 0x236c23d49ff8a8a 0x5ec1384a158866 0x19d423f850d02fa) (w 0x197c278869d0c8e 0x159c259849f1126 0x19140f1830d0bce 0x1b342a2861b036e)) (q (w 0x110421c896d06be 0x1da450a8437087a 0x1ddc3b987710e62 0x118c23042718eea) (w 0x1d9410982710bcf 0x1ddc1f081050ad6 0x14c2138c77506ee 0x277414f821313f2)))))) (q (q (q (q (q (w 0x120c1bb82710ec6 0x138c273876b0e22 0xea439883a50ede 0x2743b6877306da) (w 0xd7a138c77d0eea 0x19141b9861b8c36 0x68c24185cd093e 0x14ec29e81eb0a5a)) (q (w 0x214c2ab850d0a6e 0x194434786650cf6 0x27ac23d84f10c9e 0x15321b9c3e1096a) (w 0x193e2968535057e 0x27e632388510ecd 0x13d250bc59706a1 0x143422584470452))) (q (q (w 0x1da433a89f90a0e 0x154227ac4b50ee2 0x15ec23d49f9909a 0x197c34e864709ea) (w 0xf8424f89e110c2 0x1c4448e848306ee 0xe943b784e30ed6 0x9c43bd84b50eda)) (q (w 0xea43ba809d0eee 0x145a138c77306da 0x7a426044f587e2 0x59a0f4c49f094a) (w 0x171630880f10b8a 0x1fc1e988f108fd 0x277250cc3e302f6 0x6dc2a285310532)))) (q (q (q (w 0x144c28b84cf045a 0x5924eec7730e62 0x18ae31586790b82 0x1df44ee83bd08c1) (w 0x12024eec3a509ce 0x5ec03f8a1b91e6 0xfc421f83770d52 0x1dbc3b5871107b2)) (q (w 0x27743bd84d70eda 0x2743b9836d04e2 0x5dc4d142718eea 0x114c36689dd81ee) (w 0x1ddc4b683e1086e 0x28763ba83770ee6 0x1944289866512b5 0x10cc4d1863d07b2))) (q (q (w 0x114c36680f702ee 0x414168463d886e 0x1d9414f876312b7 0x19e42fa828d0ad6) (w 0x12cc172849f0cc6 0x287431e855f0ac6 0x1dbc3b5871106ee 0x14c4241877d0eda)) (q (w 0x1dd404e85430a5a 0x2164429463d84e2 0x13bc4f54663905e 0x1dd4501877690b3) (w 0xdcc1f088589407 0x15ec4304373896a 0xdce1bb837313c2 0x1cbc3b487770efa))))) (q (q (q (q (w 0x1dd429684830ee2 0x197e42e865e8af7 0x12cc4dd849f0902 0x1d8a42cc7750a2a) (w 0x6dc4d18295020a 0x2164140827f1376 0x135c1ec83f70e22 0xddc3b7891d0af6)) (q (w 0xd9c3b987310ed6 0x14c43b6877b0eea 0x9c431e852d0906 0xe84271457b813a) (w 0xddc1b986630906 0xe844dd89bc86e7 0x6da331c71109c6 0x120c42c828104fe))) (q (q (w 0xf641fb87110cc6 0xddc1b9877709ae 0x1cc439787690ed6 0x24743ba87730ee2) (w 0x14dc2a3877d0ede 0xd9c3bd876d0af6 0x9c631e809d04e2 0xdb21b9c377105d)) (q (w 0x12cc2a844d7874a 0x15ee3bd8a0d123a 0x20bc313869d0d0e 0xdbc3bb83a10ed6) (w 0x1202313c77310d6 0x192c4dd851707b2 0x1a240db868b045a 0x24742bd8711098e)))) (q (q (q (w 0x1cc415f8773141a 0x14dc3b785430c4e 0x138c47585350a5a 0x135c138809d090e) (w 0x9c424384e30ee6 0x130c2894271813a 0x189e17e88bc8af7 0xf5231ec07f02c9)) (q (w 0xbb41a9466386de 0xb7c01782dc8d13 0x1cc606d89068d3b 0x76a154c19d0551) (w 0x12642a541db8332 0xa9e0ce82a68a97 0x78210fc19b043d 0x67415241e18332))) (q (q (w 0x216624c8890854b 0x13522a6c4990a99 0x125426c44d5892a 0x13fe24b84fe89b3) (w 0x25e242ec19d1135 0x123425e48618846 0x15062488540897b 0xe8a1bdc35506f5)) (q (w 0x64c10443a386ae 0x12fe24684be8413 0x14fa260c48d0981 0x654147453f8922) (w 0x13ce24784f2851f 0x7121ffc35907fd 0x6440e141c58322 0x65e0cb84848387)))))))) (q (q (q (q (q (q (q (w 0x263a242c10b13b5 0x11044ec48918922 0x241e00589d49137 0x122c7c58f0009) (w 0x161c00245918b22 0x16262c480048b0f 0x68a002c58b0009 0x17240d1458b8b8e)) (q (w 0x17262e581a28b8f 0xd7a0d1c5cd0345 0x18641af45cb8c2a 0x15be34b856e86bf) (w 0x16b22dcc69b0b71 0x19e42d345ad8d16 0x16be32885ae8b4f 0x19522d8c6110b61))) (q (q (w 0x1a4c2d945cd8d26 0x174634985d08b67 0x161a2eac6930ba9 0x1a542e345878d2a) (w 0x172e34a85ca8b8f 0x1622308c6850cad 0x1a1430b45898d0a 0x185e33986588c2b)) (q (w 0x122d0c6730b41 0x19cc2e440058ce6 0xd7e339835e8b93 0x163a2d2c6450b49) (w 0x191430d458f8c8a 0x168e30185a28c33 0x17622dbc6030b6d 0x180c2f745d98c06)))) (q (q (q (w 0x164630185908bdf 0x4a0ccc1990025 0x67c00941a98352 0x63e0c78012833f) (w 0x4a0cdc19b0025 0x69c009419d833a 0x180e39f8012834f 0x4a30dc74f0025)) (q (w 0x1d4c00946458e1e 0x19563ac80128ca3 0x4a32bc7550025 0x1d7400946598dda) (w 0x4e35380128ce7 0x6da005c00b036d 0x440db400f801e 0x122c1ad81968023))) (q (q (w 0x6de24c8860832f 0x26ba245c1951121 0x5dc4d9467982f6 0x1a2e24b89068d0b) (w 0x27f2349c8fb093d 0x138a34ac2710ee6 0x7641524697874a 0x1dcc1d289fc8d37)) (q (w 0x121c27186a784e2 0x3c005819c8ddb 0x1cfe1e185168e1f 0xd423a7c22f068d) (w 0x163c2f647538c1e 0x16fc42085568eab 0x1d762f183d68eb3 0x106e297841b0a69))))) (q (q (q (q (w 0x1642315c62b07ad 0x21860b3810301fa 0x18da448c33b0b25 0xccc50b48fb8a86) (w 0x440058904920f 0x129c16e4979801e 0x3ac0ad498f8ac2 0x26ce27684e2935f)) (q (w 0x13ac4eac23309fd 0x19ae30c866a93b3 0x13ce27986190ce1 0x19c63bc85690ef9) (w 0x16ec4208605134d 0x18b41e749db8b7e 0x13c4277886293c3 0x2876172899e942f))) (q (q (w 0x143250fc4f90a29 0xc92510c3530b2e 0x12cc2894a23851a 0x25e63b98978944b) (w 0x10ba513c18111c5 0xd3c3b34a2991b6 0x28b606a85909457 0xc92517c183069d)) (q (w 0xe6428a4a31857e 0x121c3274a338a2e 0x28de24384e2946b 0x28e61d783ab079d) (w 0xf3c027801b0b21 0x3441ff4a3b87aa 0x18d251ec42f0866 0x10cc06883ff1476)))) (q (q (q (w 0x131442340d1885e 0xe0c1af4a3f813a 0x28f41fc863304e2 0x1de43b48771085e) (w 0x24161be89048707 0x11be30a864308dd 0xe8a321c4f70d2d 0x1a5e1ea83cf009e)) (q (w 0x211c51f84c50dd9 0xd3c454847c8ddb 0x28d41b18270947f 0x11c2c14a418ee6) (w 0x29161d384609487 0x1a5c523ca3b0c49 0x27410e89049493 0x292e2438a3709d6))) (q (q (w 0xe941d389050d29 0x15ac20187651496 0x1bb6376877d1482 0x274119836109fd) (w 0x24162438a3709d6 0x19c43768a4108be 0x21440828a068ddb 0x12c41ca84aa9483)) (q (w 0x281e503847c9497 0x27d62a6885913e9 0xa7c298827106c6 0x274e33886ed13a6) (w 0x120c26d8a25093d 0x1dcc13883630c9e 0xdcc1e7877707b2 0x22b443284610742)))))) (q (q (q (q (q (w 0x1d8c08284330c76 0x19c448e871113a6 0x1db4376877506ee 0x14c40db83248ee7) (w 0x1df42b58765053e 0x231c32589f093a7 0x289a4f8c1050866 0x27c43b14a258662)) (q (w 0x118c48e876d13a6 0xddc33887730e22 0x1dce3b686ed0eea 0x144a4e9c57108f9) (w 0x26ec259848107b2 0x120c26e8a03093e 0xa7c4fa832b0a5e 0x25024ddc7750ef6))) (q (q (w 0x231c325847d0ae2 0x1dec4ef88cd0d0e 0x15ac3b287111376 0x219433884010efa) (w 0x10bc463864b0c76 0xddc48e877307f2 0x1bb63b686ed0eea 0xcac19382bb054d)) (q (w 0x1dee45981628ee7 0xc9a4a0c88d0655 0x39c07249bb843a 0x27d61bb842e93e3) (w 0x1dd2501c3f9085d 0x84c27f4a27908e 0x141a526c4eb09c6 0x1dba527c3dd09de)))) (q (q (q (w 0xa7c16e46ed8dda 0x4dc06c80ee94a3 0x11c41b640d9826a 0xf0c4ea4a5388e6) (w 0x237a4eac4e309d6 0x295634b86218c42 0xdcc21e83770756 0x12fa207c40f07c2)) (q (w 0xcc0ed44bf8cd6 0x158a335c4ab0952 0xb942b04a57886e 0x13341b64a5986a6) (w 0x119421c847a94b7 0x12a41c98a0c94bb 0x1154229836c94bf 0x10741de883094c3))) (q (q (w 0x298e0fd89789063 0x12fa532c333069d 0x141c285838d03de 0x12fe44f834e871b) (w 0x227e1b1839912cd 0xb8a533c5910c49 0xc0c2b14a69853a 0xd04148832494d7)) (q (w 0x29be183856694db 0x241c2864a718996 0x13540d6854a920f 0x1b3407c876294e7) (w 0x146253ac307061a 0xc44c14a7787b2 0x29ee2438a5e94f3 0x19aa535c54514d5))))) (q (q (q (q (w 0x1a9c4824a7d9412 0x100c29a46a78992 0x2a0614f832494ff 0x219424f848309c5) (w 0x1dd41bb842f0c76 0x1a541fc83a5146e 0xe74541c271013a 0x1db433884370966)) (q (w 0x1b344ee8710950b 0x2a1e21b827108aa 0x15d434b83eb0c41 0xdcc23d8a5d0756) (w 0x231c456891b0c96 0x2a1c1fc842f0c76 0x1dbc3b4877107c2 0x29ec3ba8377086e))) (q (q (w 0x1db433886ed150a 0x1b3407b8710950f 0x10cc1fc827108aa 0x14c2544c437085e) (w 0x1202545c5450532 0x2a3621b89df93be 0x1b342a2818314b1 0xa0422a876712f2)) (q (w 0x1aa404e84f904b6 0xf641f185130a32 0x231c307864b151a 0x2a1c3bb8a890c7e) (w 0x1bb453d877506ee 0x2a143b686710ede 0x29ee52e80d094b3 0x1a5a52cca590ef9)))) (q (q (q (w 0x25e2542c62506ba 0xddc5134a878616 0x10f430a4a2786de 0x289c34b83830c46) (w 0x2a2628d87690ee2 0x289c54484770705 0xff45234a898a36 0x23341c18697085e)) (q (w 0x27ac32384ef11de 0x1cbc3b4847b142a 0x5f404649eb87c2 0x11fc2d2801d030a) (w 0x20cc453865b0946 0x224c33a867b032e 0x13c52a84ef149e 0x1da43b8837307aa))) (q (q (w 0x27ac21c843d07c2 0x184c0cb408d86ee 0x19d424f8a4f0b4b 0x184e31488ef0cc2) (w 0x10e4309808d0ecd 0x1dd41bb89eb087a 0x1da43b885010d4e 0x1db4259877d0a36)) (q (w 0x84c5438562811b 0x110427385250d9a 0x9c404e8643074a 0x133c26686951506) (w 0x29ea138c76d0966 0x23bc46688a7081e 0xddc28386750cf6 0xf8404687750aea))))))) (q (q (q (q (q (q (w 0x1db413887770d4e 0x1cbc3b487710966 0x1df42b587650a36 0xff453383a2811b) (w 0x10bc027801b06ba 0x233441783d501a2 0x11ec50a864711de 0x1bc05d404f87c2)) (q (w 0x240c01f818704e3 0xc343b3882d12f2 0x15142c0856704b6 0x1a64285855f0a6e) (w 0x1df432686491236 0x184e0be8710881f 0x184c34a840f08fd 0x295403b83a909de))) (q (q (w 0x10f41f0877107aa 0x110436687670872 0x1cbc28d8a27009e 0x2343be876d0ed2) (w 0x1bb43388a590ede 0x1934309847e881f 0xf843b3840f115a 0x84c4da440f8ede)) (q (w 0x23bc4bc83cf09f2 0x11ec50a864714ea 0x146427c8a628c27 0x8d419146498a26) (w 0x84c27285150a4e 0x1b34186897909f2 0x19241ec86130882 0x1ddc2af85670a8a)))) (q (q (q (w 0x1d943b68a27081e 0x2964046877d0ad6 0x103e37686710ede 0xe841f589050ee9) (w 0x22b448d882f14aa 0xf8428087690ee2 0xb9c528876287d7 0xd3c0dc859305ca)) (q (w 0x1d9c25c84a504d2 0x141c285838d032e 0x186433086750cb6 0x11e431488ef0c3a) (w 0x18ec1c18a89087a 0x1dc41f083eb0c16 0x146c2a7872f0ed2 0x15d42bc856b0eca))) (q (q (w 0x1db4513846908ca 0x2964046877d081e 0xe3633886ed0ede 0xe0c463864b13bd) (w 0x18bc3078a2a8707 0xe0c21e847914aa 0x1514172864907b2 0xe343bb855f0ace)) (q (w 0x1194234876d144e 0x1df4046840f0af2 0x19c428d87690ee2 0x23652c876f0dda) (w 0x162a1c1c29f13ed 0xdb21c6c1970b9a 0x8cc10f43eb89ee 0x133c26181de881f))))) (q (q (q (q (w 0x13e413f851688f3 0x184e425842e8973 0x19262b3830914f9 0x196e0b2813b10c1) (w 0x59a338c2c70649 0x213423e469581e2 0x9a413685928d4f 0x9b629082d084d3)) (q (w 0x14fa290c10502cd 0x2592366c6190d02 0x150c29646ed876e 0x1d8e200852c8e5f) (w 0x22323b2c2a30655 0x261c24047719376 0x10fc24047758a0e 0x1df64fc84808eef))) (q (q (w 0x212e265830d0acd 0x1432426c1051325 0xfbc4c28861930e 0x240e29c88bc9127) (w 0x1daa482c88d0649 0x3d44ce408d811a 0x25961e185128ed7 0x15844bcc41f0a95)) (q (w 0xeee1dd8074930f 0x662435c48710d5 0x279a4dac02f01c2 0x11b447149df88da) (w 0xbf43ca49e7867a 0x27e6329847e93d7 0x13aa513c2190655 0x229c4c24a2b890e)))) (q (q (q (w 0x293e2b5877e948f 0x296622782fd147d 0x1642531c341001d 0xd3a533c13f0282) (w 0x162a53ac2f7066e 0x68a53dc25d04be 0xcaa541c25d04be 0x1cd2543c3270576)) (q (w 0x2c3c68011001e 0x107c20c852c9513 0x2a3e0fc8250951b 0xc9a548c09104ad) (w 0x121c5464a938432 0x2a5e13b8254952b 0x177a54cc8db10a1 0x23c41e945df81ee))) (q (q (w 0x2a263c68a889537 0x128a54ec2a30649 0x78242fc55710be 0xf843c24a9f83f2) (w 0x28dc24389d89543 0x2a8e1ce836c93b3 0x2a962438a9514be 0x2a9e14c85450a5d)) (q (w 0x11f2554c1cb04a1 0x15ac2a04aab8c8e 0xabc2f68681051e 0xf3c1d685068bdb) (w 0x19d4332862d07ba 0xa7c40143ad9066 0x1a062b585690f42 0x91a0bfc17f0dd1)))))) (q (q (q (q (q (w 0x29cc4b64aad8372 0x166c556496792ce 0x12cc0dc859c92db 0x24422cec4a90962) (w 0xfda539c1ab04ee 0xaec1a34aaf876a 0x230646083529563 0x24ca559c0df0339)) (q (w 0x7541704ab58446 0xccc192879e956f 0x66412c4ab9865a 0xbb44604abb8336) (w 0x12c40fc81da9183 0xf0c27f41db8952 0x13ac20784e2957b 0xb541038288881f))) (q (q (w 0x2afe48a88128513 0x1a22560c5d50b15 0x20ec121468984c6 0x2b0e11c84fe9077) (w 0x2b16015802d0961 0x12aa563c1bf0ffd 0xcec4314ac98986 0xfae48c83ea9597)) (q (w 0x21740da8aa30ac1 0xee42754aa3854a 0x15ac41243b989ca 0x15ac3f44acd8f52) (w 0x2b462b587c4959f 0x2542569c56b0d89 0x25843de495184c6 0x25443da87b70f66)))) (q (q (q (w 0x6fc212824892a3 0x1c9c40c8377020a 0x25443f187f30f22 0x2fc062807702d6) (w 0x5cc1f18594884b 0x1c9c40c808106ee 0x1fcc40087050d7e 0x22c35145958fc6)) (q (w 0x1f435949618102 0x254456ac9610e36 0x47c08d81570b2a 0x109404a803501e2) (w 0xf1c04e845906fe 0x10dc1fc84e309da 0x14b4546836d0966 0x7fc101849513ae))) (q (q (w 0xf5204ec39d09aa 0xf94286411b86ee 0xc7c1d2809c884b 0x81c10c821d13ca) (w 0xa9424a8a8d06da 0x38c1ce84d5035a 0x1dd204ec52f0a5a 0x5641a3459587c2)) (q (w 0x254656387888eeb 0x2a6e1f08a9b0901 0x2a341ce83b906d9 0x98c41f4ac7892a) (w 0x2b661bb85de95af 0x1aba56dc1050861 0x2b763db871702f6 0x13a204ec09d158d))))) (q (q (q (q (w 0xc3438784fb0426 0xd841b483a508b2 0x117c52644e98572 0x158442e8a8d09d2) (w 0x14bc29680e3013a 0x1c4c181da813b 0x246c28444e9843e 0x4f437c49838c9a)) (q (w 0x1c12563c79d0e36 0x2b7e3d48727027a 0x1e8438f813d0df9 0x2b865638adf0b2a) (w 0x2b8e3d0856b100d 0x260c572c46d08f9 0x260e2ca87e90df2 0x260c47c884d0e4d))) (q (q (w 0x21362598ae115c6 0x1e143c885950f11 0x9c096816b109a 0x95c258825b0062) (w 0x86c0ce8ac503ae 0xa6415e815f09d2 0x132c22c870f0576 0x13ec1b084b30aba)) (q (w 0x297c24b84ed078e 0x116c51b89d909d6 0x38c1fc849b08be 0x2a3421b852f0a5a) (w 0x138c1df83f489d3 0x2741cb852d08be 0x3d441f409d89d2 0x24640fd856089d3)))) (q (q (q (w 0x125c387836d09a6 0x138c2758aa70426 0x274321845f1546 0x14bc29680e3151a) (w 0x157627c84e4813b 0x14b22cac1051339 0x217410984eb08be 0x262c2b182b90e1e)) (q (w 0x38c04e855f092a 0xf4a04ec52f0a5a 0xddc1eb484d87c2 0x1eca4c1c7e31032) (w 0x141c28483e104c6 0x2a360c086e89317 0xee42728ac3064d 0x1ecc04587169547))) (q (q (w 0x175e2c785d69587 0x203c007800b0ca9 0x3c005873895c3 0x66412847398f4a) (w 0x2b9e007800b0336 0x2b9a39cc0110e71 0x82c1934ae78022 0x2bae3918ae715d3)) (q (w 0x1c8c005800f0c89 0x1cf2576c7230022 0x1eec005800f0022 0x74c08582e295df) (w 0x14bc20d885895e3 0x1a9e353855490b3 0x2bce195822f0649 0x7d415c82d70621))))))))) (q (q (q (q (q (q (q (q (w 0x2bde525838095eb 0x1ed257cc4870961 0x12aa57dc7bd06ee 0xb041914afd890e) (w 0x7ec0fa825095ff 0x2c0e1b784b09603 0x962582c8330941 0x25541934b07841e)) (q (w 0xae457f4b098416 0xf8c1f787e295ff 0x2c3610084aa9617 0x2c3e36285390d81) (w 0x1d2588c05d064d 0x2c4e0ab815b078a 0x2c561b284951419 0x2c0258bc5310f81))) (q (q (w 0x223442c4b198432 0x95a58dc00d0012 0x2a4258ecac503ae 0x66c5768b1f8392) (w 0x662590c20b042e 0x9541288091011e 0x2441274b219642 0x95a591c2790392)) (q (w 0x2bb2592c029005e 0x2c945594b278466 0x2ca617082dd164b 0x2cae13d827715d9) (w 0x2cb62b582130e29 0x8dc0d581b115d5 0x83c2ae4aeb8472 0x158c1ce89d6965f)))) (q (q (q (w 0x275c2b34b318ac2 0x2cc42a5841f06c6 0x2cce1b383f693af 0x11fa338c2bf0ce1) (w 0xa045764b3587c2 0x178c1e74b3784fe 0x6401c45e3885e 0x29424083d5071e)) (q (w 0x106c1b64b3987c6 0x1ca438a86430532 0x1cb439185690ad6 0x2cf626185149677) (w 0x1b2259fc56d0e51 0xfcc1b64b419136 0x20f612d883c9687 0x211a5a2c56b0e29))) (q (q (w 0x103a5a3c39d0726 0x73c0e582a5001a 0x14d42a289e515da 0x12aa5a4c4870a5a) (w 0x72c57b4b4b8996 0x1842438aed043e 0x19ac1ca8380969b 0xa845a681ab041e)) (q (w 0xe5624380090536 0x14b42a388ff0549 0xdf41d2836d0802 0x121c39183950c8a) (w 0xf845a0439580c2 0x109c38f81330e2e 0xdb455284010a5a 0xdbc2438723074a))))) (q (q (q (q (w 0x804393871d0e36 0xc45768a0d098e 0x84c389837d004e 0xe5414c829f111a) (w 0x19121cac061090e 0x106c26b837d0806 0x1c8c03083950a6a 0xe9c3224395890e)) (q (w 0x22bc1234b418806 0xdf45a0864e969b 0x2d3e243872306c6 0x13625a8c0090701) (w 0x1a2c50681ab0aba 0x14b42a38b510c8a 0xdb427283a70802 0x1c8c1ca83b9169e))) (q (q (w 0x151c3454395890e 0x2d3e1b384010a5a 0x188c21d84430c29 0x23bc4668697085e) (w 0x1a8c1f285070cea 0x193c0ff83f9017e 0xf1c1df872709b2 0x2d3c1b683a90c86)) (q (w 0xe042598ac5004e 0x1c64391871d141a 0x1cac38d836f0e42 0x13ac51b823309da) (w 0x2fa21dc487072a 0x9241218ad504b6 0xf541f1871e8887 0x141e05f86a312c2)))) (q (q (q (w 0x1c544b0c56b0e59 0xe54275821d169f 0x100c3274395890e 0xd8c1be83950c8a) (w 0xe5624387230876 0x13ac1198a0915d9 0xe4c1be8b41146e 0x10ee1ca8545090e)) (q (w 0xee451b84cb164d 0x10ec1b684d7141a 0x15142a184870e46 0xcc5a4443b872a) (w 0x8cc57684cb0956 0xe941ca8487146e 0x150c391836d0772 0x2c9e24383950a8a))) (q (q (w 0x2c9c1be888d1689 0x1cb4243843b0a6a 0x121c5538b448877 0x2c1c22f840e964f) (w 0x272207c4870a5a 0x2c9c576840f053e 0x2b140198a0d0996 0x14bc071864506fa)) (q (w 0x121c396843b0a5a 0x8544db4033872a 0x283c57684870066 0xdf62438395052a) (w 0x282453e8aeb15d9 0xee41b683930992 0x151415289e509ca 0x1c24387230a86)))))) (q (q (q (q (q (w 0xdf41ca8033001a 0xe54243837d013a 0x141c457844286fb 0x248438881f303ee) (w 0x8cc10d805915da 0xe4e0dc871b040e 0xcc0038b4109d5 0x103e243837d0a6a)) (q (w 0x28dc4a4836f0725 0x2bb426584ab00c2 0x1514019840f042a 0x121c1ca837d0a5e) (w 0xdb448c8a088727 0x12ac0f9839309ee 0x85451b8aed0996 0x106c2a2840f00c2))) (q (q (w 0xe54019837d0a5e 0xdb2019c4870e46 0x27621bec4f7098a 0x15141be84d906c2) (w 0x2bb414a852f0836 0x86c10a8a3703b6 0x7e4391800700c2 0xcc42384870962)) (q (w 0x38c0eb864480c3 0x2a9c296852f043e 0x75c10f42158a8a 0x14bc07182990c8a) (w 0x29ec12143938a5a 0xb3c067828f0bd2 0x1a442cd85f905a6 0x1c3438b82ef0aa6)))) (q (q (q (w 0x1c4410f83130e42 0x6e442384b30a36 0x1cac29b82ab040e 0x193c4da82df0e26) (w 0xafc16187230a8e 0x1840d882150726 0x18624380330962 0x18411e856b1111)) (q (w 0x1a6c32240618e5a 0x1845968aec842b 0x211c24384b103f2 0xa840ed40618066) (w 0x85625882150012 0xa92030c0610e59 0x87e0d881d515d6 0x1a8c56a82651105))) (q (q (w 0x12cc10a8949017e 0xcc25881b9108e 0x121c03084e509da 0xbc456042158e22) (w 0xb3c026820905d2 0x166c2fc8243048e 0x1a8c13285090cfa 0x1c4c0ed8ac5017e)) (q (w 0x1c4410a8313053e 0x1534297828d043e 0x13641b18399073e 0x12cc390870d0e56) (w 0x211c25881f90372 0x6c439384ed0066 0x13fc11d82370442 0x121c03084e50772))))) (q (q (q (q (w 0xdb42a18762842b 0xee401988470992 0x854391848700c2 0x157459d8aec842b) (w 0x12c40fc8215098a 0x121c0308033108e 0x2bb414d841a842b 0x7e4391855d06fa)) (q (w 0x139401988470962 0x87e10a848700c2 0x9961b1854310d5 0x193c14dc4c906d9) (w 0x1c8c071852d04ca 0x1841dc8033108e 0x85610f8215090e 0x13242a681b109fd))) (q (q (w 0x854297841b06da 0x18427283b9043e 0x1c8c2438033108e 0x10fc2b3872a8067) (w 0x24743b74061886e 0x1ff421f8abe842b 0x10fc22286da843f 0x1b94220880484cb)) (q (w 0x113c36c42e984ca 0xba43fb82f18fd6 0xdf61cf80be85d3 0xe4e37184411005) (w 0xaa21cac05d04a1 0xaa617082dd01be 0x95a207c43f0f85 0xcc3944395872a)))) (q (q (q (w 0xfaa221c7250877 0xfae2b38561083e 0x141e0ff81f904ad 0xba234dc2970649) (w 0x157a388c4370ace 0x12641b5849508b2 0x85c559436b86ca 0x142a390c325064e)) (q (w 0x191c33a847b0aea 0x15d423d476391de 0x8242ec86249107 0x9142b580550746) (w 0x13c444186530b36 0x822277c50b09de 0x189430a85d90342 0x15423483a30c46))) (q (q (w 0x9142b58a5d08f6 0x19f433d859b114e 0xf541ab837109de 0x6861f0876307a6) (w 0x222c35181850e3d 0x13be10c89a8830b 0x4da278c54906d9 0x22c3c245d981d2)) (q (w 0x19ee1f084808c2b 0x19f6530830b0bb1 0x1d8e1b0836708b1 0x2b7202dc05b0775) (w 0x99417843bb830a 0xbc6008870e84cb 0x193a28fc51f0bd9 0x124436645ed9216))))))) (q (q (q (q (q (q (w 0x193e22089dc8923 0x279a366c9151661 0x6d433e470f8302 0x220e2478a168cfb) (w 0x25604a8007012d 0x296204bc1b314e5 0x2041ea488b8306 0x1c2a48ec37707c6)) (q (w 0x1ce24dac80702e6 0x153429747398f4a 0x121c50549dd8836 0x229c23e49e7908e) (w 0x1fa41f186c49417 0x1a841f186f8941f 0x1dc0dc8256942f 0x125424b851494b3))) (q (q (w 0x1fa41bb881e94e7 0x2bbc10681a694fb 0x1362106c2950542 0x234a26cc4ab1496) (w 0x12d44154ac186de 0xf943ed4add903e 0xee427f4aeb8d6e 0x4455d4b2789ca)) (q (w 0x3c00886729663 0x2d064098b3b8016 0x1fe257bcaf70961 0x9425a2c7f50a72) (w 0x137428a4b49841e 0x2d4e14f885896a3 0xe0e1c181f314a1 0x204c4078539102d)))) (q (q (q (w 0x22d429c8ae096ab 0x2c00780110ce6 0x440cf4b5596aa 0x2d5e249800b001e) (w 0x6625acc29105e1 0x17243004b5b8022 0x4ec09c85908c03 0x245c440864496bb)) (q (w 0x2d8613e825496bf 0xcac193834316b1 0xd04148832096c7 0x2d9604882588643) (w 0xa7c528802f05bd 0x7345ac82de96cf 0xcb4191402f805e 0x42c0994b69851a))) (q (q (w 0xac01482e096d7 0xe641cb856696db 0xa7c148854a96df 0x2dce4a4866e96e3) (w 0x2c9c5bac23709c9 0x2de60ea82dc96ef 0xb7c17081cf16b1 0x2df61ec83d496f7)) (q (w 0x1c6a538c98714e1 0xddc0684b7f86ee 0x128c1bb871c81a3 0x10ea5c0c5670966) (w 0x27cc2b34b838ad2 0xc0c1838b56970b 0x22e645c834c970f 0x1b7400780110d95))))) (q (q (q (q (w 0x218a36ec6dd0016 0x11fc1d9822b03e2 0x28c052835106a6 0x10e42d386050c8e) (w 0x19e42e085bb087a 0x2e2603f83e30c7a 0x7c41c7843910c5 0x214423f83b30456)) (q (w 0x28c052835106a6 0x16ec2d386050c8e 0x71c17040a58b82 0x2c0cd422b860a) (w 0xb040fa838f8022 0x2772431c2e305be 0x2c3a14b8b96ae 0x2e363ef8011001e))) (q (q (w 0x2e3e3f081bf0f09 0x1b625c8c3f106d9 0x1d2a5c9c10501ea 0x2e5600780110016) (w 0x1b4438a80f70f3d 0x1b3c07b8786972f 0x1ff45ca4b939726 0x23864708244972b)) (q (w 0x19425ccc8b10c51 0x202400780110016 0x2e6e0088ae09013 0x22be12288af07a5) (w 0x2e7659a808b10ad 0x1adc1dd826106a1 0x22c1eb4b9f8f6e 0xb4a5d1c3771743)))) (q (q (q (w 0x42c5594ba5820a 0x2ea641d834c974f 0x2e8c25283a11371 0xd2c1694bab86ee) (w 0x21d42fc82470a42 0x22c5d1862f0b36 0xd421a5c1bf020a 0x5d41a74bad84c6)) (q (w 0xbc1704baf85da 0x2ece1e384fe9763 0x200a5dac08b121d 0x2ee64038bb78ad2) (w 0x20fa5ddc56d1005 0x1faa5dec26100fa 0x1a0a5dfc71f020a 0x12542af45ef8bde))) (q (q (w 0x20b43df4bc18932 0x7ec142482d92be 0x2f40fe828492bf 0xb5c12841fd8182) (w 0xc345c64bc38646 0xa7c2984bc58616 0xbb445f8688978f 0x22fe0e482568d13)) (q (w 0x1e7a5e4c07d0e39 0x15a43fa4bcb8ad6 0xe3629e838c979b 0x22425e7c4650c31) (w 0x210c1a64891866e 0x42c5d848438aae 0x2f465e687f89763 0x2f4e13a82790e8d)))))) (q (q (q (q (q (w 0x2f5623484650c39 0x2f3a4e8c44b13a1 0x3ac2024bcf88d2 0x2e9e1d38ba697af) (w 0x2f66255850709b1 0x11fa5edc2170655 0x182c48d850b0aea 0x4c25eec60d114e)) (q (w 0x2f2c3fc4bdf8216 0x2f8610d82549797 0x24325f1c56d0fe9 0x2b1457b490d811e) (w 0x2f9e14c8a2697cb 0x16025f4c1f30cd5 0x187427985930a7a 0x11fc23e83db088e))) (q (q (w 0x229c4e886070d32 0x121c4e74beb8c1a 0x273e0dc81bf0fe2 0x15825f6c4030a61) (w 0x72c5a54bef8986 0x9dc3a34b4b890e 0xe942734bf184f6 0x9bc2124bf389ee)) (q (w 0x2fd60dc82d4884b 0x160a5fbc07704ad 0x23ec1b64bf98202 0x26841f883f314c2) (w 0x24d629b893491f7 0x2a7a5fdc4470c39 0x16ec0b24a9f8056 0x16ec18d816297fb)))) (q (q (q (w 0x16fc18a897497ff 0x2eba4bac31902c6 0x159a600c5bb0c0a 0xc343a34c0394c2) (w 0x23e41f58b3c980b 0x301e3f887ef0fe6 0x128425283890981 0x24641e1836c8713)) (q (w 0xb340b344c18a2e 0x2fe607d8bf89813 0x1292605c1970711 0x104c2a04c0d832e) (w 0x17ce2f9888e981f 0x163a608c25b048d 0xa92609c0870106 0x2e4c38e40e381c6))) (q (q (w 0x305620e84c0854b 0x305e130807d1171 0xb7a60cc8870489 0x121c57b4c1b90b2) (w 0x307e5e78a82983b 0x308618183070e8d 0x1142611c20f09cd 0x139a228c5cb0c82)) (q (w 0x296a2e5c22d046e 0x13f628b851909fa 0x13f4320c3f11685 0x212455682e094b7) (w 0xd44450860501e2 0x2d0e14a89f6955b 0x3096140827f0e8d 0x2adc16e83951649))))) (q (q (q (q (w 0x7fc5384b2583aa 0x172c142895f035a 0x1b3415f89d694e3 0x2ca61ca8b2893af) (w 0x128a4b5c43712d5 0xfcc28c4c278372 0x8bc4754c29898a 0x26be4d7836c9857)) (q (w 0xc2426484550acd 0x29fe1508a7e985b 0x30be0dc80f105c1 0x582618c0e90689) (w 0x7f405e82350252 0x7f61f5851482c3 0xfae3e0888f0f25 0x1fa413080810489))) (q (q (w 0xbbc1a74c338f8a 0x30de3e28797186b 0x22f23aac755051d 0x15f42aa4c398ae2) (w 0x21ca61dc687069e 0x86412a487387c6 0x16ec146893c987b 0x2a2249ec5210b2a)) (q (w 0xc9c0e583410686 0x46c10c878f04a2 0x2a4a61fc78507c6 0xbbc620c34f065a) (w 0x30fc29087171887 0x191c307887511de 0x12cc3ac4c3f8ca6 0x1c6c28c82ef0a42)))) (q (q (q (w 0xf8c58587b30f0a 0x1dc61f848107b2 0x30fe1f187e68eb3 0x14842dd86470902) (w 0x1d64622c7950e56 0x99c0d1475980ee 0xd3c1a882e705d6 0x164c13580a4988f)) (q (w 0x2f3c623833b066e 0x191c302847f17aa 0x30fc623c5210b76 0x1d6c3e1882b0e56) (w 0x10f446c87d51022 0x30f403b8759087e 0x252a3acc18b02d6 0x250c122494b84c2))) (q (q (w 0x183c2cd894386a2 0x1e141f184810ca6 0x1c4c1308c4980fa 0xf8c38d4c4b8f02) (w 0x16ec45385210902 0x26aa626c6050c1a 0x1c5c3d9852107c6 0x313e56a8c4d1296)) (q (w 0x1f46224c4b9896 0x2b2a625cc4b0e56 0x22841f482e705d6 0x2b2e0828c47107e) (w 0x20ac395826100fa 0x1f54408875b0f86 0x10fc21e843911b2 0x5ac3ac808d1896)))))))) (q (q (q (q (q (q (q (w 0x194c19687528eb3 0xf8c10c8481064e 0x1d4e3c0825b0f0a 0x1ec31c8a2d15b5) (w 0x1d0438d861d00f2 0x11a41f183ed0f8e 0x11f4240848d0826 0x210445385570aaa)) (q (w 0x183462685bb119a 0xbbc1a986050c12 0x1fc42b8480945b 0x1c5c3d9810507c6) (w 0x1d4e12d8753145a 0x41441f807f0fd1 0x1f143cb872d05de 0x1e046248712945b))) (q (q (w 0x28b43a9808d189e 0x1fc3f3475384b6 0x1d4c3958c45145b 0x1cac5168aca8ea7) (w 0x20443ad87c31056 0x10f421c88d90faa 0x1d6412d8753087e 0x82c5ac475382d6)) (q (w 0x74c3a8875996c6 0x3c416f82e10456 0x9023a8c91702ce 0xc9c17082070372) (w 0xd440b3832d01e2 0x906307859b10ea 0x146425985710aa1 0x1d343e685889597)))) (q (q (q (w 0x8ac0a18b630b6a 0x40c07e8047042e 0x5940b3875101e2 0x1d0a3a6c1450626) (w 0x71c0e98b63042e 0x12041f187df1652 0x245c3a685bb0c8e 0xf645658b0a8e9b)) (q (w 0x194c348847d0902 0x1d3404682610482 0x46c5c187248f9b 0xf8c240864711de) (w 0x2d7a565c7cd0e36 0x74c10b874300fe 0x2b54046825704aa 0x2b2e48b8acb00ee))) (q (q (w 0x2dec3e082131455 0x1ef42b483a101e2 0x23bc48e83d302ce 0x194c323808d10ea) (w 0xf8c03f84810e9a 0x2b2c3dd87170f66 0x2341308240923b 0x1fc240874d0ca6)) (q (w 0x1f0c39587e707c6 0x74c594474d923a 0xe540e38b62923b 0x247445a8acb842e) (w 0x283c2404c45902e 0x313612086531893 0x3114046807d04c2 0x245c3a687c50e5a))))) (q (q (q (q (w 0x85c1908b8c8e9b 0x1f8c3a1827704f6 0x245c4c2848107c6 0x1fc3a143219102) (w 0x245c41c8b5f0ea2 0x26fc12c47519102 0x7cc115821701e2 0xd4457787170e7a)) (q (w 0x1d441968341046a 0xc84329860f10ea 0xc86440825b122e 0x96407880771141) (w 0x2d8c19681f30456 0x2d8a3a8c2171072 0x1f925afc283045a 0x7cc5288c458ad2))) (q (q (w 0x12041f187df16be 0x96c03e82410ca6 0x23fc16e4c51811a 0x31443918b5f03e6) (w 0x3132628c74d0642 0x96c628872d00fa 0x31363a68321011a 0x2944628c5690f81)) (q (w 0x1eec3e28b5f03e6 0xc863a68321189a 0x19cc0e3821716c5 0x22823a6c91d1652) (w 0x11fc1ea842d0af2 0x18bc32987e707c6 0x234130807d0482 0x10fc395821f0e9a)))) (q (q (q (w 0x22043a886728e9b 0x12ba626c25b122e 0x46c1ea881d06de 0x1f9c0ff81f307c6) (w 0x1f4120862f16be 0x1d3412d8c4d011a 0x87c3e1882b0e56 0x1d4c48b8321087e)) (q (w 0x11f210fc16b0316 0x15f62aa834f0afa 0x16ec42086050c8e 0x1a1c2be474d8b7e) (w 0x17dc45d88a70c0a 0x148452c8ba48afb 0x22f429e828e94b3 0x1419685eb1206))) (q (q (w 0x7414680d3064a 0x18e45d282d10096 0x15f435181050a42 0xc4c35582ef0e9a) (w 0x1b1435286b102d6 0x4a626c43f0d5e 0x2b2e35d891d1596 0x15a4078887f0d81)) (q (w 0x21fe329887502ce 0x2944629c5690d81 0x4c531832498ab 0x2d8c119802f16b2) (w 0x145c28c8c5503f2 0x12041ec83e10d7e 0x1acc56a86bb10fe 0x1aa63518acb0d52)))))) (q (q (q (q (q (w 0x1aec44087510025 0x31523a8c25b122e 0x1aa43a88b5f03e6 0x1aec0b586a30316) (w 0x31343a8c9170d5e 0x87c36286c3087e 0x7ec4958310843f 0x298e62686c290ff)) (q (w 0x2c6c40747538ea6 0x218c4818b571576 0x2e341f1884e90c7 0x9444bd820b16aa) (w 0x93410b88629577 0xc94195832d0686 0xb9455d82d703a6 0x2b8413b882090c7))) (q (q (w 0xcaa534ca6912f6 0x14e453482d70496 0x21044538555130a 0x96c1a986090c1a) (w 0x92e0b5886305ca 0x210445389d30aa9 0x9841a986090c1a 0xb940b5824b011a)) (q (w 0xd0c5e1424b8316 0xb8a29ccae70416 0x44005800f0332 0x291c306486396b2) (w 0x96c13b8353104a 0x14e640b82e50a72 0x20941ec8b5f0a31 0x155c4c284810966)))) (q (q (q (w 0x18243068841114e 0x14e4046826106a6 0x10fc125881710c6 0x92e0c582e502d6) (w 0x2d8c29cc23102bd 0x204c5a089d38686 0x2bba523c18b0496 0x291c3dd8a6993a6)) (q (w 0x2d544274a478316 0x2e3421f8b5307c6 0x2aee1728b4116ae 0x11f423f843f187d) (w 0x48c08e8a469597 0x87c3a98301060a 0x218c4e9818a948f 0xc141808a470d76))) (q (q (w 0x87c08e81230ea6 0x1d4e0478734843f 0x18e423e8149069d 0x22ec2cc88a70c0a) (w 0xd1c5494a478bee 0x2f0e0d681ab1637 0xbbc2be8a2305a1 0xd1c5768a89020a)) (q (w 0x15a43c94c3f887e 0xbbc39a8765189b 0x240c44683ea98ab 0xc9c195832d051a) (w 0x23c0dc8c550afa 0x82c12a82510122 0x2f9c3c943eb84ea 0x1e4a62ac2ef0ad2))))) (q (q (q (q (w 0x1bc419e8be71206 0x1dc0dc866e98af 0x1d3462b8521174a 0x277c374843f0afa) (w 0x10fc1f58c3f18aa 0xc943a7832a87d7 0x96c28c88248e9f 0x155c1a984b30a0a)) (q (w 0x16ec1ec88410c0a 0x14160b189c30b7e 0x148421983cd0901 0x18342dd88cd114e) (w 0xcb461b87e90c0a 0x291c168828d064a 0x1c2c39682ef020a 0x10fc5e183eb0f2e))) (q (q (w 0x148403b8c3c87d7 0x11f412d865310ea 0x20ac23687950e1e 0x2acc06d8132987f) (w 0x24404780ad0ce6 0x61c3a78b411612 0x19cc14b8a2698ab 0x315e61e8091011e)) (q (w 0x11fc2b483e70921 0x220c34c88a70b02 0xd4441186070c1a 0x1d6c3ea825b04fa) (w 0x2f0c62b8c548c0f 0x1c243958c3f086e 0x5ac10f818707d6 0x1e5417582e70c0e)))) (q (q (q (w 0x10f4415833d08da 0x1c243958c3f0872 0x5ac10f818707d6 0x208c59a87e68c0f) (w 0x22ec4538a5904fa 0x267c302860d0b76 0x1e54395846d0c0e 0x5ac1f5882b0e12)) (q (w 0x17b2303c21f030e 0xffc3e08487080e 0x1ecc31a8afb0ad2 0x4e41fc801f16ba) (w 0x148431c8adb0866 0x194c3238875119a 0x10fc236810508fa 0x1f143e186f50f02))) (q (q (w 0x17b639d87b10e2e 0x40c07e813b0b1d 0x22c441c16702ca 0x194c0d188750f0a) (w 0x11f412f825d05ee 0x1bc4236870f13be 0x10fc3c587330f06 0x16242da8142987f)) (q (w 0x20c2dac0d30b13 0x1bdc37581bd18ab 0x2e94168816702c6 0x4143a6857d13be) (w 0x30fe21f8c3f05de 0x1c4c37482ef13bd 0x20fa62bc43f187e 0xaac3f48a830116))))))) (q (q (q (q (q (q (w 0x6f4146858f0e9e 0x2e94168813b0272 0xbbc0828a470a0a 0x1e5c3af870b0e5a) (w 0x10fc62b87d7102a 0x4e460945058626 0x2a0c43a85210c72 0x277c23e82e70ca6)) (q (w 0x1f9a609c46d0e1e 0x316e2908c598116 0xec42c085690a7d 0x2a0c2c986190d06) (w 0x14fe12e82eb05ce 0x191c1a8847f133e 0x16f42dd86990c0a 0x304c21e843918b6))) (q (q (w 0x1e54395846d067a 0x20443ad882b0e12 0x181c04685050faa 0x87c0c3816b0bda) (w 0x9d45ac832a8c0f 0x23c12c8255038e 0x1c0432c8683842e 0x29441ca865498bb)) (q (w 0x31860478b0898bf 0x1d3c14f8ae10caa 0x318c1488a2698c7 0x96c2b48c5f038e) (w 0x220448b8c5d0e1e 0x205c34188b498bb 0x220448b843f18ba 0x204c341867298bb)))) (q (q (q (w 0x1a0e48b888118ba 0x317614f85690e0d 0x221c1244c5f8e9e 0x318e103888782ce) (w 0xb7c19581b901e2 0x22c62e8c6585ba 0x1a0c374808d0df2 0x1d5c406893298bb)) (q (w 0x4e41fc83590a62 0x58c2188083010e 0xc9407882c702ce 0x1952633c2df0e9e) (w 0x6ac24283471376 0x129c5d382e098d3 0x157427389110a2a 0x31a45ac84f90426))) (q (q (w 0xa7c148880f1042 0x8743224ba7922e 0xb7c1958c670216 0x2a0a5d3c917174e) (w 0x15a45d34c678b1e 0x194c3238875119a 0x98c12f825d05ee 0x1c3c4ef847d04b6)) (q (w 0x1a0c0468c5d08da 0xfe45e34ba7887e 0x3c4338843118bb 0x31ae14f82df0e9e) (w 0x20c043813918cd 0xcb40b3816311c6 0x1d3c19280f10556 0x8cc1934c6785be))))) (q (q (q (q (w 0x7644888c6d8472 0x42c24282e116b2 0xd1c1d3891e98df 0x2a8a638c21d064e) (w 0x84c2448c738aba 0x12141708b5903b2 0xa4463888b50216 0x21d44668c6b18ce)) (q (w 0x245c23e86530c8e 0x205c40a87d7011a 0x766396870b0ebe 0xdc44e883df11e5) (w 0x31bc13f8b5891e7 0x209463888b5090a 0x16ec323848107c2 0xa44479861d0cb6))) (q (q (w 0x11ac3f4808b18ca 0x23448b81d908ce 0x20543eb843f0d06 0x1cb4385875f102e) (w 0x27340cc41d9974e 0x209a341ca5116ce 0x245c3418ba78ad2 0x5ac0c381d91056)) (q (w 0x15a41fc8b168d07 0xc9407882c70862 0x2c5e3e282df0e9e 0x2c5c633c29f18a1) (w 0x10fc23e8647119a 0x1f0c3e286f508da 0x5ac3038b178d06 0x2962303c21f030e)))) (q (q (q (w 0x315c37886ef10fe 0x1ba43a6857d0626 0x1bbe172843f13be 0x1bbc18089df18bd) (w 0x1d3a377c43f05ca 0x1bbc2f68c670602 0x315e495874e8ddf 0x41452382d1051a)) (q (w 0x1c2c3e2843f05ca 0x31ae109832698bf 0x194c307834f065a 0x9fc636851698df) (w 0xf643f483e1104a 0x218c3e28c6f0902 0x317c3cb83050602 0x10fc37788170e5a))) (q (q (w 0x296410a46ef85ca 0xb943ca8c5b10fe 0x2e9c14f874e90ff 0x16ec45d887f0602) (w 0x1cac4cf89df0c0a 0x1bbc3e1882b0e12 0x61c30382e5023a 0x2b6a10fc16b043e)) (q (w 0x14dc466853107f2 0xd3c45e88030c0a 0x1c7c192832d1206 0xcec13589328c0f) (w 0xd3c1a98a7501aa 0x278c302863915b6 0x22ec03c807b0b32 0xa3416885950bee)))))) (q (q (q (w 0x1f2c3a487fb0c0e 0x852303c71f020a 0x1dc03e81b90cde 0x16ec45d8521174a) (w 0xc94196834f0c0a 0x165403f87da842b 0x854303487f8e3e 0x201c43f828d0e3e)) (q (w 0x1edc3c488dd100a 0x98403e890e842b 0xb7447280f10372 0xc14242891705be) (w 0xc941a08343172a 0x5ac34086078656 0x8543db871f0d6e 0x87c35b880702d6))) (q (w 0x15a4147487f8316 0x143a785eb0556 0x12c00e8139051a 0x148431c8ba505a2) (w 0x267c30285bb1176 0xc4c3c488dd020a 0x1bf438f87cb0e92 0x2c8070f6e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,74960300718131476735647776),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(23,68915671629080378624761991),(25,16309346334),(39,18943791092408439989870880025708347426),(45,111611974123661),(48,8560117965864955469854),(70,1425454),(74,11678122127),(75,9150670557827942441133),(78,1121530463943147702),(82,214768032062890090241803503869556212477074084810858510),(104,465561775529117575319551556915063255744546),(108,534854176828936409132123234440),(113,950361788171845811),(141,12322888959833724805134),(169,121508719665298),(176,2676388908366093767978904646179397409430421644),(191,702614870398582801),(194,9664208929),(199,80273610948643),(203,23757471843),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,2535581004225035443403865492676622),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,136355885326525),(225,10847144907794660253702),(226,10847144912192706764806),(236,2765546966404210101815172022229576120091025440),(237,8523413684433464967302),(238,1035927981531660455),(239,1035923583082487942),(240,1035927981128999046),(244,7302553858654636807934968194465862),(254,9187564043776204144816),(260,1342104577746755594),(262,601694174053664785228046057536),(266,74960300718098490782384145),(271,74961518225761092307263575),(277,824254950418882710),(288,71948258538071699694848073926311141390),(293,185592715265183081337394107068827556996398634431422481),(306,10201538649),(308,123616834470152191827386402),(310,93696068076206599713513494),(312,53199119357155448965939336),(323,131953275027600),(324,11437823529069696040982),(327,11289920815357093109778),(329,828762948898046099),(333,9187528014429429596364),(338,100065759379479),(339,1089971177462849682),(340,8929061902373466046630),(372,16644243545),(376,1026919683100868776),(400,2765546966404210104291052063798757183610683409),(421,255041945144283820570123296799),(431,14794739153262386675778),(437,16711983256),(441,100949475365906288218857546),(445,12027736550504451858438),(446,70427603743407104456769676),(449,73450729886136926427553966),(452,891425031574052344718489354278),(454,2535600817311252396811032652480546),(455,8412526040113959207050),(457,1089954680358510679),(458,96768768655499),(465,181424519471114),(470,13245271208861257801798),(476,15168282794),(477,1179681),(501,31074396233346440340092485449128878112),(511,1522279351851835410),(519,1116946039875231808),(525,133605831123122),(530,13577312602188029632529),(541,15503081502),(545,7651246110),(552,2434136767347830231678982132613144),(567,307039356319737415769300418588),(572,9187564044322335940742),(578,100616656593031),(580,16242229475),(581,4316799350066922192914),(584,297140974714950986839901093940),(604,132505111208081),(606,13282160193960348811304),(607,19647258430245742634516494),(608,72846193342493848220860592),(618,1080992019110232232),(619,125358554308808),(620,9150666051479267508390),(628,160949132097932079029763121166),(631,134702725243055),(632,9187582055974079889589),(633,277331515718236839119298248748),(634,1085497266327126161),(638,75264524628591471362441389),(639,131957301805228),(642,3793261253209733761631571769942048),(643,128104850071694),(655,1819518576525467666),(656,10551929453568162258958),(668,8117414164281381068948),(671,19083155613149738475282599925326104287671187353715767102529570),(672,13724936101522781667380),(677,134706416484532),(678,136355885252788),(686,132506319167658),(695,224308694499386),(701,1121528814205984976),(702,770036487831918451533405421600),(705,14351864145614343323654),(706,1860017436120989718),(707,14499438098204019736582),(708,163425615864559321056148537350),(709,14315123789751604543522),(710,2312442300355490579888528234397714),(711,14942159955973048975366),(712,15089733908562725388294),(713,15089887040847405711394),(714,26296202859679909463449614),(715,3023169),(716,3514655),(717,3547439),(718,571996609764109550677930729494),(720,3285257),(721,3350793),(722,34458075653734221088358466),(723,3481873),(724,3514641),(726,3449113),(727,3514649),(728,3547417),(729,3186971),(730,163425616491775641710397308934),(731,3350811),(732,3416349),(733,3383583),(737,9187573042176412975271),(738,1950141653927059470),(739,14499591230488700059682),(740,14794739135668052885538),(741,13557440685),(742,3187043),(743,133606032556210),(744,3186983),(746,3186987),(747,11031450212346624032774),(748,65288783476248604570755208),(749,15237857384421594095630),(751,26599578080260235488075790),(753,26599578134329822517215302),(755,14094516317),(756,3186995),(758,74960116133564713131311136),(759,3055923),(760,240188176162094098593387642902),(761,299601136580997818730529767462),(764,3547447),(766,2434136757675242939008448914014232),(768,11695686131284848214050),(769,80273610948675),(771,31074416523183986753965392295859838993),(775,3547457),(776,3252579),(777,29319845722928921512034336),(778,819684822149750799),(779,3285347),(780,14942313105852063088706),(781,80273610948709),(782,15052993570294320398402),(784,12212194982943049449538),(787,36574286084320138514137113),(789,23879015370781403396653070),(790,3514703),(792,3187027),(795,1121530463808970968),(796,10551929453568162258970),(798,10551893412126692425745),(800,1085492868750647441),(801,16175087821),(802,80273610948638),(804,75264192600716640590872729),(807,3579060207452397232153),(808,1035908187906162790),(810,1089951383434608754),(811,1080944184179867760),(812,702641815480746012),(813,8296213655892576140887563882962958),(815,2941281),(816,3449191),(817,1504311682318065678),(821,8560329705972183711912),(823,102816082608270),(824,16443203765),(825,1116972981198831736),(827,66524279136286),(828,3579064710499651502097),(829,12987016787981637378080),(830,75263159357832243644145800),(832,100617327452256),(833,41209861135545523676195329650868281409),(834,3579060201952221806617),(836,279794095952431733781381193750),(837,71637378225854510466957447),(838,1616858794464968760),(841,1544791853705740358),(842,1288112508703596558),(843,12323911273100780077126),(844,3416445),(845,103366643851411),(846,101167352135815),(851,36574286124867380446691360),(852,2085370154294327570870195430123529599545770000),(869,684627416971264024),(870,9187577558973266985127),(878,810742502202212376),(886,1026942225639629000),(887,337591182442604488378960080708509863960608),(903,4612122915974116933661),(904,127555698098265),(912,846779546028138630),(919,1121529913046376658),(920,116560246309013),(922,819735405792378934),(924,837768498281513018),(926,80273610948672),(927,1085489020191482032),(929,80273610948686),(931,98967590600790),(933,80273610948704),(934,710615365946220198338247458848),(935,102816418250908),(936,31074436817974199724525439393102233616),(937,55012581810496695578968118),(938,2312358120432819174024336059219974),(940,68915671624574580175470749),(942,1544778107864006670),(944,98967590600828),(945,14564303000),(946,133603213525139),(949,16926990841650492131713038),(952,1094478076094865542),(953,1089973926376063122),(954,66497893758806968484659340),(955,12987052816778589241376),(957,29319845686869884500394006),(958,36574286156395326617550880),(998,9391672249809487397081784141494723043906035387253715999268878),(1028,1035926881885814886),(1046,1080959577744613423),(1047,12322934001327489499206),(1048,125359158403281),(1049,3383655),(1050,2629919),(1051,1445673074652561430),(1052,103366643802251),(1053,1445681871819456550),(1054,1950155949793017888),(1055,19647110820264355939139598),(1056,3449209),(1057,36573843362462369485094960),(1058,1445722008624889912),(1059,133606233923782),(1060,3383599),(1061,1121523315305160857),(1062,12322934001327489499150),(1063,36574286124865180886564896),(1064,12986944725439260139551),(1065,13872496542763753201752),(1066,2892063),(1067,1589788262728384526),(1068,1117026313418776754),(1069,1896081971361808440),(1070,837771247731761298),(1071,36573843430029008950460454),(1072,1589832797848731696),(1073,68915671624575129729958038),(1074,3481959),(1075,1914086473058533414),(1076,11806758478165328724000),(1077,74962367014717751138255046),(1078,34156139369260888311283782),(1079,584376615431939793531317059724),(1080,1589837196700614712),(1081,15200554014284338954257),(1082,3547423),(1083,1950076232918056974),(1084,11142297321521979711530),(1085,12617998379),(1086,11142680200058073636878),(1087,74961518225761092307648599),(1088,828762948495417479),(1089,8215084017477969459191774877818894),(1090,11806425149669892284448),(1091,14206428078128464511811598),(1092,94012136865822),(1093,4464548965583463874585),(1094,1094477525801844870),(1095,11437526296992653131814),(1096,123617277192009961460531234),(1097,34155991763778151360233489),(1098,129753781756043),(1099,132502896615563),(1100,10551974489564368805902),(1101,29319661219450040407744537),(1102,9187564043226314105007),(1103,9187568545176003158217),(1104,19647258394216945615552526),(1105,80273610948694),(1106,1540350375411367958),(1107,3514721),(1108,2892097),(1109,1445708812874547232),(1110,3481935),(1111,24181431311148993462222862),(1112,3449143),(1113,1292586425543950368),(1114,80273610948732),(1115,3481903),(1116,19647258430254539801411598),(1117,3383607),(1118,36574286084320138514333728),(1119,792729753027199111),(1120,19647073926779507122053142),(1121,1544765462205054998),(1122,1292563883072208918),(1123,3449175),(1124,2810143),(1125,1292581477405999126),(1126,3383639),(1127,1292563883072307222),(1128,1292563332980850710),(1129,1044962120432017583),(1130,136351656362041),(1131,1040432131183337622),(1132,136351656386614),(1133,2892119),(1134,136351656443961),(1135,14315123807345938333762),(1136,1589797059895312398),(1137,29319845722916825407553568),(1139,102816149790886),(1140,129755929600175),(1141,133606502359210),(1142,19647258394225192422604814),(1143,3383631),(1144,2892111),(1145,36573585103549435377614862),(1146,1121524408642306150),(1147,2744607),(1148,1121524407836917846),(1149,616567590700032066020191707281),(1150,1040432130981970062),(1151,12282388510),(1152,85766269542459),(1153,309521584070535900715876286496),(1154,1094478076094529670),(1155,309519165813032273038830600224),(1156,923325895078477964),(1157,16309330130),(1158,842269899086766219),(1159,14508844000472858901004302),(1160,74962293209726508034556072),(1161,1035930179346415643),(1162,16711983288),(1163,842274297670213779),(1164,132505715417264),(1165,3481969),(1166,828762948562706567),(1167,13557538989),(1168,131957301846188),(1169,11806208971939372072977),(1170,6494024117452704669832),(1171,136351858475181),(1172,1062963873080803358),(1173,12550873269),(1174,1855518784631537696),(1175,1400645325454360590),(1176,2028448957264014187361744988487686),(1177,2028404384168011861222355525255174),(1178,1693488165703065656),(1179,136347294523422),(1180,68177841561655),(1181,19647258394225192691040270),(1182,463015871227637802396914278414),(1183,1116976274834137143),(1184,1094477525197865094),(1185,792372905941399324372714651662),(1186,13872496542762075086873),(1187,13208332681418425950255),(1188,15167774859),(1189,96718529974000387191210001),(1190,42885047607325),(1191,62127641862161),(1192,1035927976296177703),(1193,19647258430258388293386262),(1194,103915594293390),(1195,96218677321870),(1196,134706416476306),(1197,11437373169657520209951),(1198,1080959577744744497),(1199,1080965627274182828),(1200,483358),(1201,1116927895785627673),(1202,1085495068377874637),(1203,616567288431679170618536394952),(1204,13872496542762007986201),(1205,136901546549337),(1206,1950150451093954574),(1207,1914056233065988110),(1208,1035929630799093894),(1209,69519986937908557633470598),(1210,18438295717155610491609110),(1211,1098993769745629262),(1212,134706416525492),(1213,1094477526070509718),(1214,136905573728361),(1215,133603213631658),(1216,134702859387036),(1217,100954161410866409458188302),(1218,12987016787981636993041),(1219,9187568547375093317812),(1220,12986944727638752886809),(1221,13577312604388730871855),(1222,6715398548333900587023),(1223,75264635322574957228515506),(1224,8154384215269987958920),(1225,26599578134303431016529942),(1226,1292586425544015904),(1227,10551929440923711389721),(1228,1094498968359362743),(1229,134156727935186),(1230,16926990841650492131688462),(1231,11806479192865420607517),(1232,1121528813870252208),(1233,29319698144468883111936022),(1234,132505111232617),(1235,7626978365443625745080110658355225),(1236,134702725243050),(1237,1292586425275514912),(1238,29319698112917294823981070),(1239,564567156361384615322412359833),(1240,10551803340134145040406),(1241,15168258157),(1242,85770228736031),(1243,15167996043),(1244,13557383267),(1245,12617998475),(1246,29319698112943136233275424),(1247,1288108110657085462),(1248,26599578134303431016497166),(1249,29319698112917294823981078),(1250,13577312604388730871887),(1251,26599578080260235488083990),(1252,26599578080272879938953242),(1253,7453250304036706566283),(1254,133603213631627),(1255,73451135633387870084259879),(1256,12987052816778052313120),(1257,564567155734118747376821969044),(1258,131956563747018),(1259,616567288431679170616388640935),(1260,1094506666350182602),(1261,710650428004830577800832614425),(1262,1117026313418735794),(1263,37782510927659966457446429),(1264,1932088225909260358),(1265,3514711),(1266,1094477525802115206),(1267,133606233923784),(1268,1616840650576674838),(1269,9150404751430072582169),(1270,1950088878576943126),(1271,13577312604388260962352),(1272,7748434238013615292563),(1273,1585386372356341792),(1274,12618036865563303231567),(1275,8486331036855090659496),(1276,1945608371512672288),(1277,70424098443158198967468102),(1278,1094500067938238664),(1279,1121529911972389045),(1280,2515308503280075497729613917339700),(1281,1540347076943732806),(1282,824256049930616982),(1283,29319845722928921511723030),(1284,1121523315976634537),(1285,1932097572630626336),(1286,127558852821192),(1287,79173159493713),(1288,1121529913046130869),(1289,119989577382464785461379138),(1290,29319845722928921377816598),(1291,702640713217220636),(1292,3579082724901046706193),(1293,29319698112943135964528654),(1294,11806749441829015650333),(1295,132506721845421),(1296,34155991687204313848217632),(1297,12617998387),(1298,29319845722916825340444701),(1299,12550815919),(1300,1589819052812550214),(1301,133606166577322),(1302,1116958680366063631),(1303,11806353092076122865689),(1304,134702792401077),(1305,132506990485680),(1306,9150679562278284198098),(1307,133606502359242),(1308,1504253408134668358),(1309,8296332496021207130562548075782162),(1310,103375628089503363965288518),(1311,29319845722916825407619104),(1312,240186967199498103152007634975),(1313,14352192925980401221638),(1314,14765670539),(1315,51675705947773902220299130318660821021),(1316,6774522901905032740218755923238930),(1317,127008761258150),(1318,1080988169074720955),(1319,102266796220470),(1320,1094477526137757862),(1321,125359158263965),(1322,6774572421017909044438524787998786),(1323,136905573728345),(1325,75264524628591469214933137),(1326,12987070831177098764368),(1327,127558852821209),(1328,1121521666105114777),(1329,614074783482955601805514039312),(1330,11806479192865622130720),(1331,123615100291544634567647238),(1332,4624934139773900810036122962001984),(1333,1121529912375042229),(1334,102816619602077),(1335,1121523865061089449),(1336,616567288431683659922297725102),(1337,16175112368),(1338,11806479223652350337056),(1339,132506721845329),(1340,14564253847),(1341,117269494144196338226946082),(1342,126452159406151),(1343,133605830877331),(1344,133603280773303),(1345,122105197422654854925770786),(1346,15054047413157149401158),(1347,12550840490),(1348,819754099772031030),(1349,1121529911972421813),(1350,702614872546091038),(1351,1049435481946013865),(1352,792729752825897095),(1353,12617998511),(1354,133606166700245),(1355,1085463729074946190),(1356,12654903332112488210463),(1357,34155733468823776722681870),(1358,133603280773267),(1359,1049465169229701263),(1360,819717261098623030),(1361,131956563468458),(1362,1094501718346637516),(1363,1121529913046163637),(1364,1040428282691272873),(1365,1855536378965327904),(1366,3732416472773544201412099336036366),(1367,114912589840528),(1368,103915862720668),(1369,98416425255046),(1370,16616688737389691836617105506075492358),(1371,1040432681274695830),(1372,801709458920579133),(1373,337591182442671345302142533950941184655377),(1374,131957301944492),(1375,15369437304),(1376,1044962119425318983),(1377,4295352335),(1378,127008760782983),(1379,102265051004955),(1380,1121528813870399654),(1381,106394622148047674540294161),(1382,16107651184),(1383,639035),(1384,524347),(1385,9664159760),(1386,9664061455),(1387,279794095989311702883513843726),(1388,255042247670909129261354000398),(1389,12617969311018801094687),(1390,1117019159747502185),(1391,1080966175620202523),(1392,8929034874177625145458),(1393,1523808),(1394,12987070831177165439005),(1395,8412526042313250930856),(1396,103366643802285),(1397,79172421288017),(1398,98967590600734),(1399,98967590600768),(1400,824256600088977543),(1401,12550815917),(1402,136351858450599),(1403,127008760971398),(1404,133606166544550),(1405,126449139376192),(1406,133606233923750),(1407,102816753819818),(1408,101716571013289),(1409,127008760971335),(1410,1860043827621675046),(1411,96218878623886),(1412,102816082665614),(1413,131947905556497),(1414,1040455771153047718),(1415,1089950282781990928),(1416,103366643540107),(1417,56825859922511189272297610),(1418,15504023778),(1419,337591182422388929955502857019541187911712),(1420,102816753770665),(1421,842272098110242972),(1422,1040455770549117063),(1423,792729753027223687),(1424,56523923687580200839815198),(1425,788223404620783751),(1426,1040432681274704047),(1427,131956563345578),(1428,828762948562706598),(1429,1085466478122491934),(1430,95119232442398),(1431,132506319184045),(1432,564555066033151200969620537478),(1433,117112015749264),(1434,12987016787981905813536),(1435,1085466478122246174),(1436,3925385817382702699704222881551757502893400078),(1437,9150611980242568675448),(1438,1121528814205984944),(1439,16240828446),(1440,1116991675178483832),(1441,73450729872625577655386280),(1442,133049028091990),(1443,133606166700233),(1444,96768768712870),(1445,1121529913381609641),(1446,1508732266602610702),(1447,1523742),(1448,1085495068780265643),(1449,9150679559526753444023),(1450,9150675030637351862389),(1451,124806650757288),(1452,8412557571359201657000),(1453,68915413320611904489603206),(1454,123615100178952994481725446),(1455,564557181948505953048445821072),(1456,1085463728873414798),(1457,8412557571358597644445),(1458,788223404419457159),(1459,1094477526137757831),(1460,102815746203699),(1461,65288783485251954930679943),(1462,101167351849095),(1463,136903225057464),(1464,1103498469489172659),(1465,1017916331868340363),(1466,124256693625002),(1467,131956563386538),(1468,1040432681274720431),(1469,69823878640316744065187990),(1470,1504317179809021966),(1471,56630687883294),(1472,886440331730425446298011615262),(1473,15503171614),(1474,106394659649572349860872224),(1475,1121521114201645228),(1476,9135466937891663127740337780236323776850680823825),(1477,9150679534237381918888),(1478,98967590600782),(1479,1035927975088218151),(1480,8892357580805304287377),(1481,100065758928919),(1482,98967590600800),(1483,102264782405655),(1484,2744631),(1485,8929251051358054056050),(1486,279803768724178316658479456278),(1487,1441231052038701103),(1488,12322780866295170981919),(1489,100949106358957323512569887),(1490,11437373169657520111647),(1491,136355683213432),(1492,19647258430254539801444390),(1493,7261929633436688400554274112978975),(1494,11806425149670160719904),(1495,11806208974138932191257),(1496,68915671629080378624647303),(1497,131957301543053),(1498,23878056036510077672480790),(1499,16241369184),(1500,1982560),(1501,16241131579),(1502,19647110815760756311769105),(1503,6442901527),(1504,16711983320),(1505,102816082632860),(1506,1121498023584800846),(1507,1099011913835569335),(1508,47282154250255),(1509,1523798),(1510,16241369174),(1511,122408351372412926619615298),(1512,1982550),(1513,810745251450986582),(1514,123315045737123898500644930),(1515,8929174477518729814162),(1516,74962256293718159898493070),(1517,102816284008587),(1518,97020909219052508233990176),(1519,65288783485255803557019783),(1520,96768768458891),(1521,16241049659),(1522,127008760971407),(1523,133603213615279),(1524,70126220951324129169359015),(1525,240212136429497751720461325256733262143466734308573216),(1526,134156727500947),(1527,1121530463808970936),(1528,1085466478122491990),(1529,16174915754),(1530,1396207697397170198),(1531,96768768655375),(1532,117570471175457090184601610),(1533,1010195645752699359689353789506),(1534,1860004240370647054),(1535,15237276345301798739990),(1536,10588723865274101784601),(1537,9187523509178923942041),(1538,9187311813606010724438),(1539,9187307307803333148758),(1540,86440299278989811010232334),(1541,7302553929377092452842147573727270),(1542,13209463093723203682342),(1543,13724936101522781741108),(1544,1360184397399375886),(1545,11419096710951787217634185689855802423732439605277),(1546,8892357585753643548848),(1547,19647258430253989441560593),(1548,1292559484488859662),(1549,9150679559526484951190),(1550,133606166282374),(1551,170157800778040553344717729201773397532706),(1552,1121498024323154006),(1553,129755929501869),(1554,1085466478122246230),(1555,1612380482799722566),(1556,1085494517279621265),(1557,1094504467326804141),(1558,1121523314298642585),(1559,101167350997015),(1560,6973707023961438757013),(1561,1360155260341272593),(1562,11806461178467179749408),(1563,11806735930484136050720),(1564,309521583258879161472656015392),(1565,8357145076113027251948350610014240),(1566,102816149790862),(1567,247751485599961818526485355357382442745887),(1568,11806758476516061282336),(1569,96720965439650360954642464),(1570,16241369166),(1571,93545240256115678594438766042168089456201226023739406),(1572,12987156414414096891936),(1573,41209861130581974130836558617023610897),(1574,133053121798198),(1575,2920966593735045747530067446333457),(1576,16241369152),(1577,133050571661328),(1578,10967307471266657888348481116073746438),(1579,102816753795228),(1580,1116958681439920143),(1581,708176660299664045348728602655),(1582,1099011912292032595),(1584,842269349196734603),(1585,51683312953622706023219214),(1586,463045192032744493306347773966),(1587,842273747645734976),(1588,4908806168973394811247976466497650),(1589,12617998509),(1590,15906332845),(1592,102816418070667),(1593,124257364713642)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082322,get4 s2082322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7c085821d0351 0x1a0448b874f0656 0x1d3a52cc80711cb 0x201c52c83010d02) (w 0x21fc0c3800514b3 0x1e4210fc16b043e 0x18d243fca89099e 0x3541ff81430b6e)) (q (w 0x1aac1f187848b6f 0x1aac137887e98bf 0xd541ac843498df 0x6540c882d498eb) (w 0x31de10c808c8323 0x21fc63ccbdd06a1 0x232637cc5f18de 0x1dc0dc823f04ae))) (q (q (w 0x98449d423f84b6 0x864046898d18f7 0x31da4c6c2070d56 0x26342908c7d95aa) (w 0x864130808c98ff 0x2a0c63b46b98d72 0x237c31883ff0006 0x11a42328385179e)) (q (w 0x11f456d84330902 0xd3c173810518ea 0x13ca001c3510d72 0x11fc11485030762) (w 0x97463b42298b02 0xec40c885928763 0x158c29b822917aa 0xc21b843d0872)))) (q (q (q (w 0xd3c0f582e70d72 0x18143238c7506a2 0x16ec34c88b1118e 0x41463f85bd0b7e) (w 0xc941968569131a 0x133c28c41918656 0xf64128895d03d7 0x96c2b484810006)) (q (w 0x239c4ae400386a2 0xc21b8567099e 0xb541a881b904b6 0x22c446386050c8e) (w 0xe08285bf0b76 0x1dc56a89570119 0xbc40018c7f0a42 0x31aa001c28d122a))) (q (q (w 0xe00183b18686 0x149c551864314c1 0xd0c63785610ace 0xc3c9898d064e) (w 0xe2b48191122a 0x16c229840508c1 0xafc14b815f0ac6 0x6c41a080e90532)) (q (w 0x142458586be80b7 0x10dc2b384b3099e 0xb4423f847d0692 0x16ec458891b0c8e) (w 0x41429085bf0b82 0xbfc307892289e7 0x8642ff8653011a 0x1aac62f85c908fe))))) (q (q (q (q (w 0x78c279878b0e66 0x306429044f38a9e 0x13cc10982f08a07 0x15e42bb832718fa) (w 0xc196833b066e 0xa3448a811100b6 0x10dc555405b8322 0x5ac02d41918b76)) (q (w 0x1c9a284c21f030e 0x23bc2668675084a 0xe841d283cf06da 0x12cc2a1852908c2) (w 0x245421b80610ac6 0x1182318c71b07c6 0x191c1d088cd1406 0x31ea35cc481137a))) (q (q (w 0x81c444832d15aa 0x1ae4318832b064a 0x1c9438d83e306ee 0x1a8c2b48b830e52) (w 0x87c0b583130a12 0x233c31c4509830e 0x4142c24631820a 0xd0c1a78a890c0a)) (q (w 0xda403a4585865a 0x57c118805905e2 0x1ae61468585064e 0x7431c804b0b69) (w 0x23342908ba518ea 0x181408285bb1176 0x16141a78a89032a 0x1ae4192832d0686)))) (q (q (q (w 0x760a2816b0626 0x2bb41a18539064d 0xc2c1868123003a 0x61c10f850905ca) (w 0x656300833e803b 0x159c29384cf164d 0x1f4281433f8ac6 0x109447a450384c2)) (q (w 0x120421b85670966 0x246c45686470236 0x1fc29085c10b76 0x87c0b587e9141e) (w 0x1e5c39681870d8a 0xd0c1924509803a 0xc3409186b90ec2 0x1cb428482e50616))) (q (q (w 0x61c10f816b003a 0x7e44e98b58803b 0x158408f812505c2 0x48e18489150ac6) (w 0x49624289d30015 0x1426193805902bd 0x2344ae8ad51141 0x133c17080f104a2)) (q (w 0xc7c5ac81f903fe 0x674284832d0686 0x25e40758567024a 0xa7c148812316e2) (w 0x245c48a818702d6 0x3c0cd41238612 0x47c085856703f2 0xb7c16e83410686)))))) (q (q (q (q (q (w 0x2454091832b064a 0x7410f8309122e 0x2bb40fc8566824b 0xb741a08343023e) (w 0x49447f832505be 0x7610f801d0612 0x1cc2092c07d1141 0x14e62b181330a86)) (q (w 0x139a2c2c4870771 0xb9c54144fb89f6 0x160424782288b6b 0x1e4443f81fc891f) (w 0x251a2c0c25b04c6 0x133c0fe460186ee 0x159a43fc2810d73 0x11f459a843711ea))) (q (q (w 0x237e2b48728919f 0x158c1fc8437140d 0xdb24a3c5451516 0x8fc4f6498d8752) (w 0x10dc23e88e30ca6 0xa3415f856313a7 0x22c584808c93db 0xd244b74a0380ee)) (q (w 0x59c4ce8a078b82 0x81c10c808d0116 0x8a260cc32d064e 0xf7c1ed84390922) (w 0x191c1a8847f08fa 0x16f42dd86990c0a 0x2345848b1a8453 0x124629080770116)))) (q (q (q (w 0x30644a982e70452 0x41437b86ff0df2 0x123a58dc74f051a 0x10f421c85630a6e) (w 0x31d41a8847d086e 0x1a6446386050c8e 0x123e2de85bf0b76 0x31ca637c23909c9)) (q (w 0x134c26b4c738426 0x14a42308c7305e2 0x158c2b385430a4e 0x14844e9874f122a) (w 0xa3458d833d091e 0x153c28d89470e9e 0x2242c444d7820a 0x2ac419549d3810a))) (q (q (w 0x2c2463bc219064e 0x148403b808b011a 0x1c1c3f2833d091e 0x135e08284d70ad2) (w 0x1c125b2c21916c9 0x6fc131870311f6 0x6e412d8b65011a 0x22c430282d506a2)) (q (w 0x196424885bf0b76 0x1d3c638828d0546 0x2a41e44491820a 0x196401ac3f1006a) (w 0x29840ee837f09aa 0x87408f84550256 0x117c243821909ba 0xcac5f685630ac2))))) (q (q (q (q (w 0xa642a28a8b154e 0x15e43838491035a 0x135c23686f90ad2 0x245400e818b02d6) (w 0x86459143c9843e 0x22c501808d1512 0x196624781668923 0x1184294852b0139)) (q (w 0x3c429c8a61074a 0x1cd401d84910cb2 0x24543a78c710546 0x1e4c378833d08da) (w 0x1352381c7850ad2 0x29840ee837f006a 0x8740cd84550256 0x121c078821909ba))) (q (q (w 0x2fb42b1856108be 0x2a2c55389470656 0x1c0c0d682990a8a 0x1bc423685690f26) (w 0x87c0b589150792 0xbc201ac01d0316 0xd3c380832d18d6 0xb4445d8605133e)) (q (w 0x1e420eec28d020a 0x11fc1ec8aa10972 0xdfe4cf860d114e 0x7743788a8908da) (w 0xc2c18683c98e9e 0x5ac0c5803505ca 0x158a01ac01d043e 0x13941d2852714c2)))) (q (q (q (w 0xc9c1a38239123e 0x159a380c74f122a 0x29841b6870589a6 0x150c2948461074a) (w 0x13c3934aa1922a 0x158c2b08437099e 0x1c045968aed1542 0x1ca438c870d0e9e)) (q (w 0x1c9438d83770ad2 0x10dc3094c7b9706 0x1514545856307f2 0x1c9438d837718f6) (w 0x5ac2b48b830e52 0x184e01a801d043e 0x6fc0ce8b650119 0x1c9463882a30372))) (q (q (w 0x22ec5c18729059e 0x1ba44cf818b0c0a 0xc2c3a7828d0ad2 0x87c0b5861305ca) (w 0x1ba2309c035003a 0x184c3894c7b88da 0xd600e803518f6 0x184e11c82351679)) (q (w 0x31ee2ca8a030fd1 0x22c4ce8a070a41 0x41460c4a07820a 0x6fc1394c7f851a) (w 0x191c16a88cf166a 0x17942df85bb1162 0x280c2e385211142 0x4143af88150442))))))) (q (q (q (q (q (q (w 0x133c3238b8484e7 0x2e7429088250b76 0xc9c10c808d0116 0xb9c1398761068e) (w 0xa3463f895305d6 0x9ce04d81050e9e 0x17961968a231831 0x158c0c8c1910a41)) (q (w 0x233e08282bf13da 0x2342b1808b0321 0xcac1928219058e 0x1fa413985e5119e) (w 0xf7c4d14191820a 0x2282139c371087a 0x864046808b1506 0x8841a3832706e3))) (q (q (w 0x254c17582e70346 0x20543a7828d18fe 0x18c24f6c1050ebe 0xc940d1828d05d6) (w 0x18c619683390292 0x1184511c3a514c1 0xa5c2b18453080a 0x101640b8299057e)) (q (w 0x18c420283710655 0x9cc30c89ed0556 0x644233846b0fd2 0x1c2c3af88150fae) (w 0xa3463d4371820a 0xc2c186874f0ec2 0x5ac0c5837105ca 0x87c00e80350f2e)))) (q (q (q (w 0x275a01ac0350e5a 0x101648a81d516c2 0x1d3c16f811f14d5 0x2daa318c309053e) (w 0x2dc4213819d0076 0x27b618489170ac6 0xb7c163811f0ac5 0x2dae184874f064a)) (q (w 0x23c10b840504b1 0x6e40288248880b 0xc9c511891e970b 0x62c638821313da) (w 0x2dac1488c6916b2 0x245c48a85690c62 0x9fc52d4a238612 0x31a610984fa9833))) (q (q (w 0x29845ac8c7f874a 0x62c45a89ed090a 0x288c5b5829118e2 0xd41848915122e) (w 0x148200ec21f003a 0xf8c03f847f10aa 0x2a9c1198aee806b 0x121c51b8a2b1096)) (q (w 0x12043de83a1086e 0x22b4323811b07a6 0x1fc29085c10b76 0x15a43e087b307c6) (w 0x5ac0c387170d5e 0x62c42ac7810f8a 0x158426787be9903 0x2bbc0468aa1173a))))) (q (q (q (q (w 0x11b438082130432 0xa643d987c50dea 0x320e5018aee9543 0x2a84172830d0b2a) (w 0x1c5c082828d0532 0xc2c4a34aa18f66 0x1f045508c858e9e 0x11b438b81050ad2)) (q (w 0x5ac3c088550dea 0x215600e87c5043e 0x158c0fc867114d1 0xb7408f81170ace) (w 0x319c18487bb05be 0x21543e2821f0316 0x18c43e04117803a 0x215408b81870ad2))) (q (q (w 0x7610f801d0f8a 0x2fd208bc2610249 0x8641958251051a 0x16fc12d808d1162) (w 0x179429088a1022e 0x2efc38f87db00fe 0x1e243db816b0d6e 0x17346064125803a)) (q (w 0x1ffc53d81bf06ee 0x20044cf88fb05ce 0x96c13186610c0a 0x148445085bf0b76) (w 0x1ff43a487fb0116 0x17964018105067a 0xa644a982e50e01 0x1edc37e833d051a)))) (q (q (q (w 0x201c10c85691006 0x23410c832b0e93 0x4142b487db0bca 0x4940c386fd0e3e) (w 0x1edc10f816b0f12 0x62a092c01d100e 0x1adc340871f0c0e 0x7440387b702d6)) (q (w 0x61c4724607824a 0xc2400e88070c0e 0x11f200ec125043e 0x10fc3614125887e) (w 0x181e565847d043f 0x1fee3848a170eed 0x11b44158a0f0eed 0x7f23fdc6070ff6))) (q (q (w 0xf8435f485584b6 0x1952472cb0b0d66 0x109c2964a178ad2 0x10dc1fc8133146a) (w 0xc40138433086a 0x121c57b84b106de 0x12ac2658b94804f 0x26e2534c487154e)) (q (w 0x92425283a1040e 0x26e60df83771746 0x2742e1855914bd 0x12ba550c48714d2) (w 0x15dc2794b0b8996 0xbc4001833b066e 0x31f448a828d0222 0x1e4c01a87e489e7)))))) (q (q (q (q (q (w 0x84c2b484f30532 0xa643604bf588c6 0x2fd4109856909e6 0xd43f444f388c6) (w 0x320427987970d8a 0x544193846302d6 0x148201ac01d0316 0xbbc2f84bf5847e)) (q (w 0x1e5c4158105087e 0x312c04645f18f8a 0x21d429088d90432 0xc9c63e8acb0ca6) (w 0x118c01a818b02a2 0xd4531816b003a 0xc9c11c8ab0806b 0x2632531c21911d2))) (q (q (w 0x158c30e84d30846 0x10e4109800b0ace 0x1c044f28437087a 0x1d043ee8b5d1826) (w 0x18e404580870f8e 0x2c6c19e848f0cb2 0x24542a784630532 0x19624c6c1050ad2)) (q (w 0x1c1c3f2833d0116 0x118c531808d131a 0x2636082856908ba 0xbc45ce887f0f7d) (w 0x1c0410c8213011a 0x26343d987c10532 0x15a448a8463020a 0x98c2608790931b)))) (q (q (q (w 0x24ec20e883104b6 0x864078808d0a72 0x12443808659040e 0xa8c63887350076) (w 0x1e4c3c2833d0532 0x15a44c687810de2 0xd40c3846302d6 0x1e5a531c915003a)) (q (w 0x298c558c7c50322 0xd40c3846302d6 0xfac0464a63803a 0x2c6e2f68313187e) (w 0x280c0468bc31675 0x8a414c852118b6 0x254c2b482e7104e 0x1e543f3833d020a))) (q (q (w 0x1f5440988110e12 0x298c2f685f11636 0x118c0b58035030e 0x1c1201ac28d003a) (w 0x294c14c800b14c2 0x2cb439489e508e6 0x62c0a883270ad2 0x2e022f8c7230e5a)) (q (w 0x17dc43289e3114a 0x1c6c1bb82d50bea 0xf0c12d89288e0b 0x20c4530870f009e) (w 0x1c140788539086e 0x1914444803b037e 0xa64151870118e2 0x1c6c394872506ee))))) (q (q (q (q (w 0x61c37485691706 0x7423183130be2 0x1c3438b872d051a 0xd438987230e32) (w 0x313c621808c809f 0x1ba430781870d46 0xbbc23e89df0ca6 0x1c4c027872b087e)) (q (w 0x5ac01a872d0e2e 0xc9201ac01d08c6 0x238c628404f82a2 0x148403b899104b6) (w 0x5ac23e865310ea 0x11d45588c4d08c6 0x158c21b841d0256 0x62c231816b1516))) (q (q (w 0xc944c0832d08b6 0xd4027874f0362 0x2c6c5d3412b803a 0xfac282808c8a73) (w 0x4ac2f685391056 0x2604298818b02d6 0x116c3a781b1064a 0x4ae00e8035009e)) (q (w 0x4ac39485690e59 0xc940d889810a62 0xd4027845b0e9e 0x145c4ae4035803a) (w 0x1aec178820b0466 0xd4c1ec825b013e 0x22ec453860508fe 0x4142ca82d10bee)))) (q (q (q (w 0x84c544409f851a 0x32040a88327013e 0x74231816b0316 0xd4186830b05ca) (w 0x165464187b2813f 0x2a22095c28d03ba 0x4ac3c086f106fe 0x1e5c63d876083bb)) (q (w 0xa3404f818703ba 0xb9400e846302d6 0x27e01a830d0616 0xc2c04f804f0e9d) (w 0x87a04fc035003a 0x229c046847d00fa 0xb4403b85f704ae 0x2320eec1050b2a))) (q (q (w 0x1aac46c8c4b11ce 0x118c0b5818703ba 0x2bd414682e5003a 0x27c15c831103f6) (w 0x2f0c04641dd806a 0x1e543f385950116 0xc440ee818b0dde 0xb940b5828d0572)) (q (w 0x27e04f8035023a 0x310a0eec04f18ad 0x11f404686530c1e 0xc34395843f189e) (w 0xc9c3518b2d15da 0x118c0b58151030e 0x2bb210fc7170e5a 0xf64393837f8972)))))))) (q (q (q (q (q (q (q (w 0x1cac23f8b35061a 0x1c6c306843f114e 0x62c374899f13be 0x1cb438b8713043e) (w 0xb940ee82b9013e 0x74231816b006a 0x27e2118b70806b 0xb840fc821316b1)) (q (w 0x2afc2b18561023e 0xd404f854f0612 0x87e00e8151064e 0x19cc1f5c43f0641) (w 0x14e644088390026 0x98412086530c0d 0x17b621f86c300fa 0xd40b583210ea1))) (q (q (w 0x17b43e145f1830e 0x23423185f1087e 0xd40a881870a72 0x20aa29cc16b003a) (w 0x14e41f5c6c507d6 0x14e60c3803502d6 0x21c22f6c29f174d 0x10fc125847d161e)) (q (w 0xa44231816b0bda 0x474172801d030e 0x87c14f8539060a 0x2bba2f6c035053a) (w 0xc9c14885ed0426 0x14e4182801d02a2 0x17b601a829d043e 0x1f14362824b1055)))) (q (q (q (w 0x14e408e83050bda 0xa4414e8187043e 0x31a45ac421f806a 0x158408f82e103f2) (w 0x107423a854f157e 0xd404f83090ac6 0x27e00e821f08ba 0x62c01a816b162d)) (q (w 0x20aa125c09f043e 0x17b63778539974e 0xa7c0b5824b023a 0x27c10f818b006a) (w 0x62c5b58b16813f 0x5ac04f804f03ba 0xd204fc035003a 0x1a0a08ec09f11fe))) (q (q (w 0x13c0ee818b1446 0x27c3968717023a 0x1dba01ac01d006a 0x1adc10382190a06) (w 0x5ac0a88187064e 0x7401a871f0f6e 0x1d242f2876e813f 0x62c37e87db0ad2)) (q (w 0x4143db880702d6 0x27e04f80350e3e 0x201c04f86810f11 0x61c35b409f806a) (w 0xd40b58005042a 0xd4403809f0d02 0x26042988bb6813f 0x116c3a783250362))))) (q (q (q (q (w 0xd4403809f009e 0x3e44a9401d803a 0xe7422c403585da 0x13e2b18561083a) (w 0xdb204fc01d0319 0xa0428c411d89a6 0x95210ac4cf03bb 0x92e105821f84ea)) (q (w 0x159c2b0888d12f1 0xbc413c8507117e 0x1b32281c24b122a 0x86412c8b6103ae) (w 0x140c15f82970352 0x2dbc1be45f19072 0x2e4c50388a086fb 0x1b3c36486e104c6))) (q (q (w 0xdb2339c6d70da6 0xa8c076815f00e2 0x1a0e48a845912ce 0x1b5c364808b0ce5) (w 0x1f0434488208ce7 0x1a243f147018f26 0x15a438047058f0a 0x1a22380c08d1726)) (q (w 0x1c5c389872701f2 0x1d4627084608e93 0x1dbe2a184010a5a 0x19cc3b787010e91) (w 0x134c26784cb0d06 0xc9c103808d051a 0x3543a0858890e3 0x31d4218808b0106)))) (q (q (q (w 0x16644f182490c72 0xb542fa85f7116e 0x124454d8790914b 0x1d245c988a50f0a) (w 0x6e433980150626 0x223405a8519040a 0x1184284815f0742 0x14a45b7804101da)) (q (w 0x107c4bc84590546 0xa3438885670ac2 0xc9c103808d028a 0x7404f8c6b05e2) (w 0x226a020c91502d6 0x1f143cb87e907c2 0x21c44128a7d0ce6 0xa3402084cf0996))) (q (q (w 0xbc41938207011a 0x5ac00e809f18d6 0x134c5294041922a 0x275414084c081db) (w 0x3b42b3845916de 0x1174238854b0a4e 0x31ac1788041009e 0x10604f8915003a)) (q (w 0x1f143cb86891049 0x1d245c980ed8e02 0x118426f85170ce6 0x116405a80b70832) (w 0x1584027839d02be 0xa6415e82bf0ac6 0x5ac19382070082 0x27c046828d003a)))))) (q (q (q (q (q (w 0x2e4c13188a08083 0x1b4c36486e10116 0x116419f40b58dae 0x262c2ba8a7c816f) (w 0x22b4323898308fa 0x59c2e085bb1236 0x2fc1d080770bbe 0xd9c20083f508c2)) (q (w 0x1d245c98441016e 0x5ac146832d016a 0x2d43a48b9301da 0x80c26784cb03fe) (w 0xa340b584b309a6 0x2c9a05ac32d011a 0x11642938b6f03ba 0x159c2b0841f12f2))) (q (q (w 0xd0c18f82f1016a 0x1041a08151029e 0x10604f8915003a 0xaf415f804f02bd) (w 0x36c3b782a6816b 0x2d4193815f0d06 0x2b9c26984cb14a6 0x2a4058820b016a)) (q (w 0x245400e85f1064e 0xbc413c8a8e816f 0x2fe1a08343063e 0x82c26780b515cd) (w 0xc9c05b80a90162 0x245400e80bf0be2 0x17c4048819c8153 0x23c12a40b19072)))) (q (q (q (w 0xbc45918279034a 0xa8c0588343063e 0x159c2b082bf12f2 0x27c48a80410152) (w 0x2b0c04587048083 0x1e0456b8790813f 0x1d245c9809f0b2a 0x1b240458594813f)) (q (w 0x27c054c6d70d9e 0x59c1688614813f 0x3e416840b19726 0x21d42fc80b10e26) (w 0x2a422084810ca6 0x27e04f851907b2 0x80404f8b190119 0xb9415c830f03f6))) (q (q (w 0xa3400e816b0082 0x24fc4f586ce8083 0x24fc4b186d2813f 0x2e4c07c86c88153) (w 0x2d61e685948163 0x1eca05bc72b0fce 0x11bc2be8717016a 0xebc05b8557091a)) (q (w 0x11f424083850816 0x1a1c219843118ea 0x17dc45d89e3114e 0x2d605480b105a2) (w 0x44c21888cd0b55 0x59c4e980c901aa 0xbf45c9874d132e 0x1e5c38987850f2a))))) (q (q (q (q (w 0x1ccc3c186cf0f02 0x51402082e9016a 0xa3400e816b0626 0x10400e81888083) (w 0x2d62b486e68083 0xa7c00e84410726 0x3542c440b78082 0xa7c2028502817f)) (q (w 0x15a437140ed8522 0x104101c29f029f 0xbd454142bd803a 0x2f3c450834f067f) (w 0x191c23e84058af2 0x9cc0b385bb0c0a 0x1d5c40687e50116 0xa7c07b85690fa6))) (q (q (w 0xa7c47f8c51011a 0x12c00f8588891b 0x59c218843301aa 0x191c43a88cd132e) (w 0xb8200fc0f70ca6 0x9e40e3891d021a 0xaf42468759060e 0x10414e816b031a)) (q (w 0xaf605b801d06d6 0x22c17280ed0119 0x16c40b3811300ee 0x1054218863f10ea) (w 0x12041d7846f07f6 0x3dc00f827308fa 0x5ac189818d0e5a 0x1fa43af88150fae)))) (q (q (q (w 0xa7c414801d0dce 0x51405b82bd0082 0x3b60458166816f 0x2dc0c442bd81ee) (w 0x53c37340b7803a 0xbf43a682bc829f 0x209c3e087e50e52 0x20921b5c08d0ad2)) (q (w 0x12041ec83e113b6 0x1fa4396801f057a 0x1f5c3e2875f1056 0xba4046814f06d6) (w 0x7e0c4816b028a 0x53e13c81c704ad 0x1d6407b874d137e 0x1f04407872905fa))) (q (q (w 0x80c2b4829f104e 0xe5404888b48407 0x1d6413c81c7029e 0x624101829d102e) (w 0x7c174816b031a 0x74020829f016e 0x281412b401f8626 0x15a43b04041838e)) (q (w 0x636007838e816f 0xbc2101c2630f21 0x248a140c27f0502 0x984307824105ca) (w 0x21d45fa835286d7 0xc04431438f8c1e 0x203a1fdc2df060a 0x242c530448d9216))))))) (q (q (q (q (q (q (w 0x13064078b9a8923 0x24ea26fc8e108fd 0x25da281c2610102 0x15541fc85230a6e) (w 0xa3431f869115b6 0x291c16982d1071e 0x1be408282ef087e 0xe3e38d87850fce)) (q (w 0x27ba284c4b314ed 0xe9c273452984c6 0x14344b584808b57 0x182c306891b114e) (w 0x143613183e106a2 0x3c2f8c19905b9 0x24545d846158016 0x22c63246738612))) (q (q (w 0xf844308b348d07 0x1c0619e88a08d13 0x1a22382c3b10315 0x109c398468984c6) (w 0x4cc2e286528e23 0x5ac1ec80b908fe 0x171661285168173 0x1c4434480b90fe6)) (q (w 0x5ac2b385630966 0x2e638e808b030e 0x1d261318a5b0fe5 0x10dc229870f04b6) (w 0x1fe437d846d0172 0x31b43f587b50fb2 0x7438281870e9e 0x2e60d981b1011a)))) (q (q (q (w 0x234472882d09bd 0x1fcc63685c489bf 0x229c23f8b3507b2 0x1bec236899f0c1a) (w 0x6c43da87d90ff2 0x2cd445488848b8b 0x1fac0b585c48eb3 0x2e41728705030e)) (q (w 0xd0451840b9803a 0xbc40c6832a8e0b 0x248c60482468edf 0x984307859b10ea) (w 0x11461c3845090c3 0x11fc24083ab08ca 0x18bc32983d307aa 0x1ad41d5c3e310c2))) (q (q (w 0x1f643c387f90e3a 0x4443e487ed0f6a 0x2b542a7801d02d6 0x21c600e87eb011a) (w 0x2f32452c2f10e9d 0x1fcc26787470a8a 0x159c2b184b30d12 0x14410448a988da)) (q (w 0x21d40df824902ca 0x194c60385d50b36 0x96c131825d14f6 0x277c387847d05ce) (w 0x1d143f688a9086e 0x22a604587f908da 0x1bec454830b1809 0x1ed43ec87870e3a))))) (q (q (q (q (w 0x61c3f588a98626 0x740b580b910e2 0x21ec26f40b9811a 0x22fe30c8a8290e3) (w 0x2f5428180550b21 0xf4c4e8847f0af2 0x18bc32980fb0202 0x2b5443083e3177a)) (q (w 0x1c7435a87f711aa 0x1ed43ec87870ff2 0x1f243f687450fd6 0xf6c49848e182d6) (w 0x11fc09c813b0202 0x16ec453816502ce 0x181430684470896 0x22c4cf846d13be))) (q (q (w 0x1c743fb88d50df6 0x1ed43ec87870ff2 0x111e3e487ed0e8a 0x112e37f86eb117d) (w 0x23840c384470fd5 0x23400e816b0172 0xf8c43089f88173 0xbdc11181948dd7)) (q (w 0x248c1a8824505f6 0x181237fc60f0b36 0x2fea2edc3530bb6 0x11fc23e8b5d07b6) (w 0x16ec453816513a2 0x187245fc6050c1a 0x1f62470c46b08ce 0x118c23f490b803a)))) (q (q (q (w 0xdac34181230ca6 0xf8c184816b0e3a 0x1ad40c580810fd6 0x23405c801d0f6a) (w 0x18c45e641239216 0x2e400e81870ff2 0x224428141238246 0x176c19382fb040e)) (q (w 0x2ce2281c2610102 0x1d1c30581e30b4e 0xcb41a0834306a2 0x11fc5ea85a30a06) (w 0xdac317865313a2 0x1f240b581110e3a 0x1fac1f187450fda 0x62c13087d90102))) (q (q (w 0xb82281c6b50f6a 0x1fe2305c65312da 0x48c3fb80b90a06 0x25c2281c01d011a) (w 0x306c16f8015090e 0xd4407888bf12f6 0xcf4046808b0e02 0x1a0a318c29f08da)) (q (w 0x97c5f5899f05ca 0xa7c318826304ba 0xcf423685690fea 0x1d143f687c90ff2) (w 0x2742318c08d0fee 0x59430c85bb0c8e 0x22c19a81491506 0x1c720a4c46708d6)))))) (q (q (q (q (q (w 0x140c0c386fb0c62 0x5ac3f587b50fb2 0x76091801d0172 0x201a05cc2610dfd) (w 0x2d641fd41238ad2 0x1bfe08281168a07 0x1adc3d087018666 0x25ba45fc8070f12)) (q (w 0x1fa2485c5c1062e 0x1e143ce86b30e02 0xf8c1398c468e03 0x1ab43d7891d820a) (w 0x1dfc39b879b0f46 0x30cc18b81169253 0x17042b588b70d8a 0x24fe56a81050a42))) (q (q (w 0x24fc4aec56b0f2d 0x22fc56a87011252 0x5ac5a787019796 0x46a45fc01d011a) (w 0x2872494c1bf169a 0x59c2dd848f0c0a 0x414045846d067a 0x1e7438a87af0de6)) (q (w 0x30a44f3493f8efe 0x20944dc88f5103e 0x20a433088b7115a 0x16fc2e0825b04c6) (w 0x1484450856b0ada 0x25844b1c1050116 0x24fc4ae8901159e 0xc5c18a8a06927f)))) (q (q (q (w 0x2340b5893e862b 0xcc44b14967830e 0x1e2438f87a10dfa 0x2340b589670fb6) (w 0x745e588bf030e 0x10fc1778a3e92cf 0x2b6c06b848a92d7 0x97c42088c70aaa)) (q (w 0x20fc2ca85bf04ba 0x22c21f82ef0a42 0x122e082879d0f5a 0x16ec4158605186d) (w 0xe3c04585210ad6 0x24b24b6c48b1202 0x22c2ca897517fe 0x25b43ed88dd0f42))) (q (q (w 0x164c470492d820a 0xbec17b825d12db 0x191c1a7835108fa 0x23cc0b285bb0c0a) (w 0x1bc40458331027a 0x1e143bf879511b2 0x1e2c39987830f12 0x1cb2496cbcb125a)) (q (w 0x1c4c21f82ef13be 0x24b4374872b0e3e 0x5ac4b388bf030e 0x22fe00e8bcb011a) (w 0x22fc496cad10f31 0x15e434448bf803a 0x190c1b649678a1a 0x130c26689f70a4e))))) (q (q (q (q (w 0x150c4b387a9099e 0x2342b385630966 0x259e2b487ab122a 0x10dc08f860b10a1) (w 0x182c4b387ae8c17 0xf8c130830902d6 0x1ab445f879d0102 0x7438a801d011a)) (q (w 0x175e2eb82088103 0x21d4124816500a2 0x97432981b90b36 0x11f4170810301fa) (w 0x10dc08f86590e1e 0x5ac236833d12ce 0x22c3cd87370612 0xf7c470411f811a))) (q (q (w 0x229c32d885108fa 0x79c2fe460b8b32 0xd4c12383350672 0x259e2f0860d06a2) (w 0x61c379811f0f5d 0x2f2c040879d0e2a 0x2e22040c8bf003a 0x1d7c3f486c50632)) (q (w 0xccc19787d7102a 0x2b54184816b155a 0x25be1308ad2823f 0x22c567411f823e) (w 0x25d64808aad12e3 0x25de2678b430ec1 0xf6428b851909f2 0x279a4c0c49b0236)))) (q (q (q (w 0x260440f88f5185a 0x4f40b285c1115a 0x15b438588251052 0x98c567808b0ad6) (w 0x47c0c3897504b6 0x2f2c046830902d6 0x258404088bf003a 0x20600e8ae30102)) (q (w 0x2ff208fc1ff0505 0xd4449d8605063a 0x23841c28a3c863b 0x30ba4c0c5910c6a) (w 0x248c123816705ca 0x194c307859b10ea 0x61c35683e310a2 0x22c0b5870f0de6))) (q (q (w 0x220e43a88829307 0x11f417b86531506 0x61c379846d13be 0x5ac4c182610d5a) (w 0x10fc3d1879b0e6e 0x2e432949838116 0x62c1f1814510a2 0x1e8c39b816b0d5a)) (q (w 0x215c23e40b98116 0x23844c8c0f11317 0xbec0dc859305c2 0x91c19a833905ca) (w 0x2df217dc35106a6 0x191c28c837711de 0x11f433484b3097a 0xd240a485c70aae))))))))) (q (q (q (q (q (q (q (q (w 0x182c34788f3066a 0x98c12d843f0116 0x194a0a4c25f04ba 0x238425ec47d1106) (w 0xd3c17b8a830b26 0x97412f87a90292 0x18342f082fb04c6 0x2e40c386f30c16)) (q (w 0x10fc04588f31306 0x1cdc3cd87a30f3a 0x2e65e5816b0f5a 0x242c0a4c31902c9) (w 0x5ac18e8ad50b8f 0x20405c896f15aa 0x19a600e808d117e 0xcc437c808b0b8d))) (q (q (w 0x3f42b689808663 0x28944d8885108ce 0x1d043ee86f9087e 0x22c04187e70f8e) (w 0x2334453831d010e 0xd44302860d0b76 0x15ac41543318662 0xbdc4b6847c8d1f)) (q (w 0x18342dd834f0c8e 0x23cc09e860b02ca 0x20543af87e90e16 0x1a3c2b5843f0fae) (w 0x97412f890112e2 0x2e433481870662 0x745e5808d02d6 0x745718081117e)))) (q (q (q (w 0x74496801d169e 0x6e417282e0803b 0x159a040c24706a6 0x1e2c2fe40b98986) (w 0xcc60be8aac82d7 0x21f203ec07d04c2 0x45c2e0832d116e 0x5f43c281050a42)) (q (w 0x17f6359826115aa 0x1fa4632829f1889 0x182e046817d0612 0xf642ab8b5f1349) (w 0x214417283050fc6 0x1f9c21f8321130a 0xdac32986910c16 0x1f7c56a86b30bfa))) (q (q (w 0xc860be808d0fb2 0x238430c843908f9 0x164c0d183e907da 0xcd419c82eb014a) (w 0x218408b8bbd0ca6 0x1e142908261020a 0x1f7456a86b30df2 0x5f43ec87c70e82)) (q (w 0xe219ac321011a 0x2842cf83ed03e2 0x4ec08185870146 0x59c2ed8139028e) (w 0x16a42cc832d02ca 0xbea01cc96700fa 0x17042dd88b70c0a 0x21441f688e10cb6))))) (q (q (q (q (w 0xe2050cacb087e 0xb2c088854f0612 0x1f743a087c70fb2 0xe60be808d04c2) (w 0x194c01c80a10fcd 0x1acc37c826106d6 0x1f1c3a087dd15aa 0x23419083350fb2)) (q (w 0x2fc56d403982fa 0x191c43a88cd0c72 0x2d5a050c47d0ca6 0x1c453040bf8616) (w 0x158c1e28a60828f 0xd04382815b02ae 0x2ea0f8c0e90616 0x844116819b0076))) (q (q (w 0xd0c0378327153a 0xc862bc8c3885f7 0x159c22a89e712f1 0x47219ac4c317de) (w 0x150c06180bb0782 0x4762b3856303fe 0x2f41fc83d91481 0x294c1d2807108c2)) (q (w 0x47421b845514c2 0x1f9417d8b8d007a 0x1f7c0f882e50ad2 0x1f8a19cc0770fd2) (w 0xf641f8825b17ba 0x15e405e80bb069e 0x10dc53080a100e2 0x2f145c6803d023a)))) (q (q (q (w 0xce42b487e505f6 0x5f403b80870106 0x5143a087c70626 0x20e3f487df03e2) (w 0x65c3f081bf0711 0x164c2e683350cda 0xb9417382eb14f6 0x9742a787dd0e82)) (q (w 0x1f82050c2630fc6 0x28447d8ba5037e 0x250c12d82630fc6 0x198445b86050fca) (w 0x17042dd85691162 0x1fa404185210b7e 0x1f7c0f887d902fa 0x135c4c6874e8107))) (q (q (w 0x4140be82e5128e 0xa3464240a188da 0x15a43f280a112a6 0x5f43f4846d067a) (w 0x20c37c8785020a 0x23401c87850fb2 0x21c62a4083803a 0x15f40b3863905a2)) (q (w 0xbbc0a287e90e9a 0x20c3f3838f087e 0x1f1c3a08785020a 0xc4c0be808d0fb2) (w 0xf40f980ba8107 0x28614f8bcc810f 0x1cc219ac211064d 0xce609a812d0842)))))) (q (q (q (q (q (w 0xe3e01d810b0d3a 0x2d8c037822d0175 0x63402e808687d3 0x2944192832b0686) (w 0x21e0328a6d053e 0x2a1f6c743188a 0xec2428b6d07d2 0x245c1f683e994da)) (q (w 0x2e321f6c7e90fbe 0xfb41828b630426 0x1f9a1f6ca6d0fbe 0x42c1c783090dde) (w 0x48414280ba871f 0x158c28189f717de 0xcac02c805d035a 0x31c40d882910ce2))) (q (q (w 0xe3c48b87430fbe 0xe404187d907da 0x1f9a090c01d02fa 0x1f641f6812103b2) (w 0x740be80390106 0x10fc4ef87e88243 0x48417283090fce 0x20c3ec83ed0df2)) (q (w 0xe60be801d0072 0x294c4388b6f09f9 0x8b40ae846308e2 0x2c1a183270462) (w 0x22d2041c91503e2 0x63c30d88a3123a 0x5f400987350c06 0x63e08287968243)))) (q (q (q (w 0x5f441688a10006 0x63a001c08d0116 0x96c52988a100b6 0x133c2b381fd08aa) (w 0x2454046808b0006 0x13cc02d400382fa 0xa341038a070f2e 0xc1968325064e)) (q (w 0x5f4046808b0106 0x16e00e891503e2 0xe3e1ea845110a1 0x1ad43c383ab0ff1) (w 0x22c0be87c90fda 0xc9c11881568757 0xcb400143ed8686 0x7c41f680111626))) (q (q (w 0x2454045812101ce 0x444046854f0756 0xcd61a183348843 0x281c0ae84f30f2d) (w 0xc9c146820700b2 0x3c001832d064a 0x16c21081f1066a 0x4442a789150756)) (q (w 0xe4046817d003a 0x294c51988708007 0x8c4116815d08c6 0x6cc1a18c6d064e) (w 0x1e5437f86c280b7 0xbbc2ca442182fa 0x1484177874c88a3 0x312c35586c509af))))) (q (q (q (q (w 0x1baa279c17d087e 0x1b0c41584210af2 0x22c0be84f30f2a 0x1fd44e787468843) (w 0x15a41a087f3182e 0x252c2ed8bdd0af2 0x16c13083e30dd6 0x1e1c3fb88d50ff2)) (q (w 0x7400184210d6a 0xe4046808b02fa 0x4145de86ba8007 0x16c544800b09e7) (w 0x1aea281c17d011a 0x441968105022e 0x39c02d8b131512 0x234045817d0242))) (q (q (w 0x2a24279800e8243 0xeac2818121066a 0x5f4088854f061a 0x24ac172808d0116) (w 0x305c4e787f48243 0x2f742bc85690fe6 0x9841f186eb1296 0x1ad43c387f70ff2)) (q (w 0x24ac09083110842 0x5f400e800305ca 0xe01c808d0116 0x48648a83b10edd) (w 0x20621d5c91503e1 0x6fc10284cb099e 0xa2412442058372 0x250c12d8263040a)))) (q (q (q (w 0x16ec45888b70c0a 0x41429085bf0b82 0x24542c0420582fa 0xac419d816a8513) (w 0xc9c10385db1276 0x1622210c73302fa 0x18142dd816500a2 0x1082281c0fd09e7)) (q (w 0x10863cb854f0512 0x22841a881030a05 0xa24281c17d1276 0x1ccc3c18421065a) (w 0x6ac0f1803d040a 0xc4c08883ab0242 0x1d1a090c1450116 0xa2648a81f10762))) (q (q (w 0x21341ef838906f5 0xb3402988af07ae 0x5940b380cd0b12 0x19842cc862d032e) (w 0x178432e861f0cda 0x24ec12288910bba 0x22c189817d0bb6 0x98c35c87f2859b)) (q (w 0xb321bdc91504b6 0xc9c15382070a36 0x54004808d064a 0xd4407d84f2859b) (w 0xb34196893b1142 0x22c189817d002a 0x39c45142cd811a 0x3c45fc812d008e))))))) (q (q (q (q (q (q (w 0x17842c5859902ce 0xb9c49d82450676 0x5f419385db040e 0xe263a287ed0f92) (w 0xd4407d810109e5 0xe24196893b1142 0x78c01e837b059a 0x1e1c3fc81f10512)) (q (w 0x4843e487ed0e8a 0x22c189817d122a 0x3ee2a78145011a 0x5f41d8893d1511) (w 0x8b43a441218116 0xfb419385db01d6 0x4843f787470686 0x3ec172892b061a))) (q (q (w 0x3ee046808b02fa 0x2a243b0843f09ad 0x4860be83b11682 0x176409684371321) (w 0x43c098428981d2 0xa2401f803b08ae 0x56c14b846308e2 0xa261a080e9064a)) (q (w 0xb9c2818c1f0451 0x1f54408875b1056 0x11442ca8a0704e6 0x22c0be81050a42) (w 0x15e450585e0852f 0xb360be8503048a 0xd242bc85730d4d 0x16240298ba286f7)))) (q (q (q (w 0x5940b381c5019a 0x166c43a88ef0492 0x174423e86530c8e 0x5f45418a7b179e) (w 0x14f445e43898116 0xdec1c483ab85ee 0x23643ca88f3059a 0x1e2c39987830f2e)) (q (w 0xa9c103851b052e 0x5f41928327051a 0x514046808b0626 0x8a214bc0150012) (w 0x20ac5418569179e 0xbbc17388110eb6 0x231c3028c75069e 0x9cc45085bf0b76))) (q (q (w 0x22c0be81050a42 0x194c02888768453 0x2f3c2ea847d0412 0x5f45418a7b0712) (w 0xeac104c25d0116 0x23643ca850311e6 0x1e2c39987830f2e 0x5414b832d0452)) (q (w 0x234045831302fa 0xd242ca4297828a 0x18141928943051a 0x17042dd832d116e) (w 0x22c0be85210452 0xb363b88324854f 0x8245e781031315 0x826045817d1506))))) (q (q (q (q (w 0xb3419685030756 0x1e5447985690f26 0x1ccc3c1879711b2 0x78c14b82a70f16) (w 0x22c189817d0242 0x48607d8145011a 0x4d4075891908ad 0x26743f980f1025a)) (q (w 0x176c146825b04c6 0x11f214bc17d064a 0x3c409a84370642 0x18342dd88a702ce) (w 0xa5c196834f0c0a 0x23543fc8747007a 0xec409087870fee 0x234045817d0512))) (q (q (w 0xe400e800301f6 0xfc452989ae8513 0x98c3f9851907e6 0x1fca14bc17d0bb6) (w 0x14c124884d139e 0x334080858900a2 0x23bc3fa816502ce 0x18142b485bb1092)) (q (w 0x1fe414b832d069e 0x7ec3e487450f0e 0xc4409081af0402 0x3ec14482e51256) (w 0xc4c0be801d0006 0xe40a2808d0116 0xcd450b88b48007 0x2afc0be808316b2)))) (q (q (q (w 0xa7c18489170a9e 0x1a9452180128107 0x2ce406681030d62 0x16642d0816502ce) (w 0x17842fd85ff0b52 0x18bc32982b105fe 0x9042ed893b048a 0x3ee165808b02fa)) (q (w 0x3ec13089bb0025 0x81c04181e3090a 0x153c0458111064e 0x2341848683122e) (w 0x133c42a401382fa 0x1ac435286bf0a06 0xd0c03e850d16b2 0x22c1898013065a))) (q (q (w 0x1a0c2a78abf028a 0x4e0be808d0612 0x21440d18387179d 0xcdc0f183d508fe) (w 0xcec5ac862f0ca6 0x16c1f1836b00fa 0x1fb43a286b50ff2 0x2afc04580130f92)) (q (w 0x5f404686830a9e 0x4a405d40138612 0xcd411689ed0132 0x2d8c5ac806f07da) (w 0xc242a78abf07d2 0x14c5d186508107 0x3c40a18b7b008e 0x5940b385b3019a)))))) (q (q (q (q (q (w 0xac417f85990bf6 0x9142ed862f0bc2 0xc4c0be82411276 0x11e55f82cb0116) (w 0x195c4f684cf130d 0x11c12d8263124a 0x153c0888327040e 0xc24341829f122e)) (q (w 0xf40f181ab02fa 0x3ee0458330808f 0x294c3ba8bd708c1 0x2ec062805f16de) (w 0x3ec12d81a500ca 0xa7c48b8a6d065a 0x2afc1f4817d0d06 0xf40d583090a9e))) (q (q (w 0x2f45b78a528243 0x228c032805d02ba 0xf40908327008e 0x1a0c00983e90106) (w 0x153c1848abf122e 0x29b40a2808d02fa 0x10fc3e686ba8027 0x5f45a08b590506)) (q (w 0xfac109804794da 0x20e192832702fa 0x984090cc530d89 0xa7c04182e50bb6) (w 0x20e0be808d064a 0x22c0be80470d05 0x11e5368761011a 0x11c55d8b5318a5)))) (q (q (q (w 0x20c1a18b570ec2 0x29b4046808b02fa 0x1b0c21f86a8808f 0x181a041c25b04c2) (w 0x90407d86530af2 0xc1448b83eb0106 0x234045817d008e 0x1f44488bd4808f)) (q (w 0x78c18289d108fe 0xf8c1b587470ca6 0x1ad43fb87f900b6 0x11c3e487ed0e8a) (w 0x29b4046808b02fa 0xe400e80030026 0x15e40928826808f 0x90407d86530ad2))) (q (q (w 0x202a02dc08b02fa 0x84c5ac808394e6 0xa7c02d825b04c6 0x22d2094c17d0d06) (w 0x205c3b083e9066a 0x2d8a0a1c91714da 0x4a412d82630106 0x1a0c14f814300b6)) (q (w 0x15a4410408382fa 0x84c2b48ae08253 0x28cc529815c8287 0x1d84412806f18da) (w 0x96c1318143102e 0xc9c2ed829f053a 0x29b4045817d064a 0x50e046808305ca))))) (q (q (q (q (w 0x10fc5a98b551179 0xcb41a18b4116ae 0x23404182e50286 0x285a041ca6d02fa) (w 0x16e02d825b124a 0xc9c02d89bb1169 0x16e0be8683053e 0x2034104860f14e9)) (q (w 0x15a432987570fa6 0x19406283d910a2 0x2e9c479843f142e 0x96c0a2808b02fa) (w 0xdb407587748287 0x3141f883f314a6 0x50c45a882500ca 0xcb407d825b04c6))) (q (q (w 0x245c341829f00b6 0x78c01e8305090a 0x5f404181ab035e 0x29b4165808d0626) (w 0x5f4050868280b7 0xa5c1cc8a528107 0x8b40ae8127018a 0x2d8c1a1806f07da)) (q (w 0x20c17283050e8e 0x11c02d87ef0ff2 0x740018a6d0026 0xe01c808d0116) (w 0x79c0b586eb0d41 0x64c111833d0af2 0x9141a882470562 0x4e045817d0bb6)))) (q (q (q (w 0x414236833d091d 0x11e0be86ab0d42 0x9841a8832d0025 0x22dc2a7817d008e) (w 0x4e2dd86050b82 0x248c05282b106a1 0x1f5c3af881504c2 0x22c0be86c5141e)) (q (w 0x259a023c5bb0c0a 0x11b4130847f114e 0x1ccc37886ab18be 0x5f400985210f16) (w 0x11fa009c54f0116 0x1aac62f80a30296 0x281c2d488a70de2 0x5f4122893b0bc2))) (q (q (w 0x984362405b8116 0xa34103805b0107 0x16e0468325064e 0xcb40be818f1141) (w 0x22c02d80830143 0x4e088808d0026 0x317c4cf846d1155 0x5f43a7812b0de2)) (q (w 0x9842ca86aa80b7 0x5f419285db051a 0x1aac2dd85208107 0x2841a782610c0a) (w 0xc3402d8083065a 0x5f400982e50616 0xe3a009c08d0116 0x18bc329846b08ce)))))))) (q (q (q (w 0x1bec1f188610dd6 0x1f243f686b50f0e 0x22c0be81110026 0x153c0018039011a) (w 0x245410988a48027 0x11b4383405b864e 0x5f450388cf0ad2 0x16c14c8c4d051a)) (q (w 0x16e1938207064a 0x78c01e82050841 0x22c02d81ad0356 0xb9c225405b8222) (w 0xd3c236846908ca 0x231c302848f18ea 0x9cc45085bf0b76 0x22c0be81050a42))) (w 0x1c0c22e891e8107 0x28648a817d114a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,56523702241070825488261151),(2,74960300718131476735647776),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,5050783035896503616318870550749215),(14,11678261401),(15,842271547414290519),(19,56829527459095542152224500393842499606),(23,68915671629080378624761991),(25,16309346334),(26,26296534923593984359268377),(28,56523702223025639378133023),(32,824254950418858126),(35,5821408120459623069452438788759583),(39,1121530462466408600),(45,1526506254087380528930887094692270667342842364341919277087),(48,8560117965864955469854),(62,455617246392228427711555821585),(64,6491118844266153468700924303376398),(65,2776693250961597851023286621901743996684066847),(67,40379925224401644252973288423624417419),(70,1425454),(74,11678122127),(75,9150670557827942441133),(78,1121530463943147702),(79,1116992773347090489),(80,12505145363465984756589930112857267942109925005558034492473375),(84,136349642858551),(88,819738700904062999),(90,10201489432),(91,98967590600819),(92,1121528813870317752),(95,9187500967539139477657),(104,465561775529117575319551556915063255744546),(108,534854176828936409132123234440),(113,950361788171845811),(118,10551893420373096783894),(125,3732416482445651811172275261399071),(139,19647258389713345988182033),(141,12322888959833724805134),(142,41377150558905140597599624695525785736),(143,1049436031634735248),(144,16241524752),(145,942176),(146,12987052816778924843040),(148,133057014112368),(163,75264044963675718752018573),(164,10551812362176873881614),(167,824254950418817166),(169,121508719665298),(176,2676388908366093767978904646179397409430421644),(191,702614870398582801),(194,9664208929),(198,1026919682631098536),(200,22746704601111984218793524746451686616404993507359),(202,2515266397298923014271456770277404),(203,23757471843),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,2535581004225035443403865492676622),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,136355885326525),(225,10847144907794660253702),(226,10847144912192706764806),(236,2765546966404210101815172022229576120091025440),(237,8523413684433464967302),(238,1085495067505139857),(239,1035923583082487942),(240,1035927981128999046),(244,7302553858654636807934968194465862),(245,1121528812326486185),(248,75264044828580924540297369),(254,9187564043776204144816),(257,8855256846250518388783),(260,421290309159732227141520951097693808348018952438085788946910685683740),(262,601694174053664785228046057536),(266,1121528812326428817),(271,788225053955334286),(276,5030277768370287083861044227334175),(277,824254950418882710),(287,3288653839),(293,842269349196734606),(306,10201538649),(308,123616834470152191827386402),(310,93696068076206599713513494),(312,53199119357155448965939336),(313,3579060206902842753046),(320,8892357563211104788625),(323,131953275027600),(327,11289920815357093109778),(329,828762948898046099),(333,9187528014429429596364),(338,100065759379479),(340,8929061902373466046630),(350,86441406191725022686732313),(358,133603280773254),(372,16644243545),(376,1026919683100868776),(381,601695382758055909280707649678),(394,1764765249691197754224179316785183),(398,160950341171325654495018606606),(400,37783396393906147640672288),(410,102815948316811),(412,55617192357313042611093640),(415,1000285777286411089550051131417),(421,255041945144283820570123296799),(431,14794739153262386675778),(437,8782746403266620561577615816794126),(440,186344018472925600958793232577791940132741414452985887),(441,100949475365906288218857546),(445,309521583406453114062399479840),(446,616564566909531805778621612172),(447,8892267491217818918942),(449,73450729886136926427553966),(454,2535600817311252396811032652480546),(457,1089954680358510679),(458,96768768655499),(465,181424519471114),(469,37783396371375504784531488),(470,13245271208861257801798),(472,12550774941),(476,15168282794),(477,1179681),(484,17083329999149215278613561723259335664123532017695),(509,68915671624574030218207382),(511,1522279351851835410),(514,1961687837548593862542726089928237187439975220013384777742),(519,1116946039875231808),(525,133605831123122),(530,13577312602188029632529),(541,15503081502),(545,7651246110),(547,74960116133564713064063008),(552,299607786041963099761823440910),(567,307039356319737415769300418588),(572,9187564044322335940742),(578,100616656593031),(580,16242229475),(581,41209840637705335426995233172763181087),(582,15369650290),(584,9187573042727913881753),(604,132505111208081),(606,551273553167568790195065428607495573839886),(607,19647258430245742634516494),(608,1089970077414260850),(618,1080992019110232232),(620,9150666051479267508390),(623,594263812443234961293238861838),(628,160949132097932079029763121166),(631,134702725243055),(632,9187582055974079889589),(634,1085497266327126161),(637,112713499254954),(638,75264524628591471362441389),(639,131957301805228),(641,1081704571359873179369896810349960670333861902),(642,3793261253209733761631571769942048),(643,128104850071694),(644,132502963167313),(646,5050775587399456383787711003484192),(655,1819518576525467666),(656,10551929453568162258958),(660,111225344855148633803726895),(668,16644980856),(671,19083155613149738475282599925326104287671187353715767102529570),(672,13724936101522781667380),(677,134706416484532),(678,136355885252788),(686,132506319167658),(695,224308694499386),(701,1121528814205984976),(705,14351864145614343323654),(706,133606166601898),(708,163425615864559321056148537350),(709,14315123789751604543522),(710,2312442300355490579888528234397714),(711,14942159955973048975366),(712,15089733908562725388294),(713,15089887040847405711394),(714,26296202859679909463449614),(715,3023169),(716,3514655),(717,3547439),(718,571996609764109550677930729494),(721,3350793),(722,34458075653734221088358466),(723,3481873),(725,15839084683),(726,3449113),(727,3514649),(728,3547417),(730,1000285777286411092848720338978),(731,34457485285851971472023562),(732,3416349),(733,3383583),(737,9187573042176412975271),(738,463041866490467781799513096224),(739,18438295681122415426134030),(740,14794739135668052885538),(741,13557440685),(742,3187043),(743,133606032556210),(744,3186983),(747,163425616233561760373040824326),(748,65288783476248604570755208),(751,26599578080260235488075790),(753,26599578134329822517215302),(754,186337897966423315015483608365064869294952787367682077),(755,14094516317),(756,3186995),(758,337600320925712130311973254992494357831712),(759,3055923),(760,6789226075723257692294),(761,299601136580997818730529767462),(764,3547447),(768,108202661326189092844003375),(769,80273610948675),(775,3547457),(776,3252579),(777,1121528813870096557),(778,564556275254154755074738684050),(779,3285347),(780,14942313105852063088706),(782,15052993570294320398402),(784,12212194982943049449538),(787,36574286084320138514137113),(789,23879015370781403396653070),(790,3514703),(792,337591182402084218085748058435902366801949),(795,1121530463808970968),(796,10551929453568162258970),(798,10551893412126692425745),(800,1085492868750647441),(801,16175087821),(802,80273610948638),(804,75264192600716640590872729),(807,3579060207452397232153),(810,1089951383434608754),(811,1080944184179867760),(812,2776693245810271447508434458242450909292576782),(813,8296213655892576140887563882962958),(815,2941281),(816,3449191),(817,1504311682318065678),(821,8560329705972183711912),(823,102816082608270),(824,16443203765),(825,9187320822454532907143),(827,66524279136286),(828,3579064710499651502097),(829,12987016787981637378080),(830,75263159357832243644145800),(832,100617327452256),(833,463045192032744510899540459551),(834,3579060201952221806617),(836,279805884528888647386187292704),(837,71637378225854510466957447),(838,1616858794464968760),(839,16643981371),(841,1544791853705740358),(842,1288112508703596558),(843,12323911273100780077126),(844,3416445),(845,103366643851411),(846,101167352135815),(851,36574286124867380446691360),(869,684627416971264024),(870,9187577558973266985127),(878,810742502202212376),(886,1026942225639629000),(896,56221765875477170524258335),(903,4612122915974116933661),(904,134702188167317),(912,846779546028138630),(919,1121529913046376658),(924,837768498281513018),(926,80273610948672),(927,1085489020191482032),(929,80273610948686),(931,98967590600790),(933,80273610948704),(935,102816418250908),(936,124809335423147),(937,55012581810496695578968118),(938,2312358120432819174024336059219974),(940,279803768724178326555694850080),(942,1544778107864006670),(944,98967590600828),(945,14564303000),(946,133603213525139),(949,16926990841650492131713038),(953,1089973926376063122),(955,12987052816778589241376),(957,29319845686869884500394006),(958,36574286156395326617550880),(1021,106394622413788640529014816),(1028,1035926881885814886),(1046,1080959577744613423),(1047,12322934001327489499206),(1048,125359158403281),(1049,3383655),(1050,2629919),(1051,1445673074652561430),(1052,103366643802251),(1053,1445681871819456550),(1054,1950155949793017888),(1055,19647110820264355939139598),(1056,3449209),(1057,36573843362462369485094960),(1058,1445722008624889912),(1059,133606233923782),(1060,3383599),(1061,1121523315305160857),(1062,12322934001327489499150),(1063,36574286124865180886564896),(1064,12986944725439260139551),(1065,13872496542763753201752),(1067,1589788262728384526),(1068,1117026313418776754),(1069,1896081971361808440),(1070,837771247731761298),(1071,36573843430029008950460454),(1073,68915671624575129729958038),(1074,3481959),(1075,1914086473058533414),(1076,11806758478165328724000),(1077,74962367014717751138255046),(1078,34156139369260888311283782),(1079,584376615431939793531317059724),(1081,15200554014284338954257),(1082,3547423),(1084,11142297321521979711530),(1085,12617998379),(1087,9187564041574227976337),(1088,828762948495417479),(1090,11806425149669892284448),(1091,14206428078128464511811598),(1092,94012136865822),(1093,4464548965583463874585),(1094,1094477525801844870),(1095,11437526296992653131814),(1096,123617277192009961460531234),(1097,34155991763778151360233489),(1098,129753781756043),(1099,132502896615563),(1100,10551974489564368805902),(1101,29319661219450040407744537),(1102,9187564043226314105007),(1103,9187568545176003158217),(1104,19647258394216945615552526),(1105,80273610948694),(1107,3514721),(1108,41376014630063553272695377077463277600),(1110,3481935),(1112,3449143),(1113,1292586425543950368),(1114,80273610948732),(1115,3481903),(1116,19647258430254539801411598),(1117,3383607),(1118,36574286084320138514333728),(1120,19647073926779507122053142),(1121,1544765462205054998),(1122,1292563883072208918),(1123,3449175),(1124,2810143),(1125,1292581477405999126),(1126,3383639),(1128,1292563332980850710),(1129,1044962120432017583),(1130,136351656362041),(1131,1040432131183337622),(1133,2892119),(1134,136351656443961),(1135,16241369118),(1137,29319845722916825407553568),(1138,131951059804241),(1139,102816149790886),(1140,129755929600175),(1141,133606502359210),(1142,19647258394225192422604814),(1143,3383631),(1144,2892111),(1145,36573585103549435377614862),(1146,1121524408642306150),(1147,2744607),(1148,1121524407836917846),(1149,616567590700032066020191707281),(1150,1040432130981970062),(1151,12282388510),(1152,85766269542459),(1153,309521584070535900715876286496),(1154,1094478076094529670),(1155,309519165813032273038830600224),(1156,923325895078477964),(1158,842269899086766219),(1159,14508844000472858901004302),(1160,74962293209726508034556072),(1161,1035930179346415643),(1162,16711983288),(1163,842274297670213779),(1164,132505715417264),(1165,3481969),(1167,13557538989),(1168,131957301846188),(1170,6494024117452704669832),(1171,136351858475181),(1172,255041945181199821217651351566),(1173,12550873269),(1174,1523776),(1175,1400645325454360590),(1176,2028448957264014187361744988487686),(1177,2028404384168011861222355525255174),(1178,1693488165703065656),(1179,136347294523422),(1180,68177841561655),(1183,41375994347649113511665917913802858528),(1184,1094477525197865094),(1186,13872496542762075086873),(1188,15167774859),(1189,96718529974000387191210001),(1190,42885047607325),(1191,62127641862161),(1192,1035927976296177703),(1193,19647258430258388293386262),(1194,103915594293390),(1195,96218677321870),(1196,134706416476306),(1197,11437373169657520209951),(1198,12214296630),(1199,1080965627274182828),(1200,483358),(1201,338945331475443560900878351241040617537567),(1202,1085495068377874637),(1204,13872496542762007986201),(1205,299610809352780439751368302624),(1208,32438747389967),(1209,69519986937908557633470598),(1210,3732416500276791114625796819648543),(1211,41377150591096721250920895438914945148),(1212,134706416525492),(1213,1094477526070509718),(1214,136905573728361),(1215,133603213631658),(1218,12987016787981636993041),(1219,9187568547375093317812),(1220,12986944727638752886809),(1223,75264635322574957228515506),(1225,26599578134303431016529942),(1226,1292586425544015904),(1228,1094498968359362743),(1229,134156727935186),(1230,16926990841650492131688462),(1231,11806479192865420607517),(1232,1121528813870252208),(1233,29319698144468883111936022),(1235,7626978365443625745080110658355225),(1236,134702725243050),(1237,1292586425275514912),(1238,29319698112917294823981070),(1240,10551803340134145040406),(1241,15168258157),(1242,85770228736031),(1243,15167996043),(1244,59489727883929521748681010505543049230),(1245,12617998475),(1246,29319698112943136233275424),(1248,26599578134303431016497166),(1249,29319698112917294823981078),(1250,13577312604388730871887),(1251,26599578080260235488083990),(1252,26599578080272879938953242),(1253,7453250304036706566283),(1254,133603213631627),(1258,131956563747018),(1259,616567288431679170616388640935),(1260,1094506666350182602),(1261,710650428004830577800832614425),(1262,1117026313418735794),(1263,37782510927659966457446429),(1264,1932088225909260358),(1265,3514711),(1267,133606233923784),(1268,1616840650576674838),(1272,7748434238013615292563),(1273,1585386372356341792),(1274,12618036865563303231567),(1275,8486331036855090659496),(1277,70424098443158198967468102),(1278,1094500067938238664),(1279,1121529911972389045),(1280,2515308503280075497729613917339700),(1283,14456956925470291855008006375962050591),(1284,1121523315976634537),(1286,127558852821192),(1287,79173159493713),(1288,1121529913046130869),(1289,119989577382464785461379138),(1290,29319845722928921377816598),(1292,3579082724901046706193),(1293,29319698112943135964528654),(1295,132506721845421),(1296,34155991687204313848217632),(1299,12550815919),(1300,1589819052812550214),(1301,133606166577322),(1302,1116958680366063631),(1303,11806353092076122865689),(1305,132506990485680),(1306,9150679562278284198098),(1307,133606502359242),(1308,1504253408134668358),(1309,8296332496021207130562548075782162),(1310,103375628089503363965288518),(1314,14765670539),(1316,6774522901905032740218755923238930),(1317,127008761258150),(1318,1080988169074720955),(1319,102266796220470),(1320,1094477526137757862),(1321,125359158263965),(1322,6774572421017909044438524787998786),(1323,136905573728345),(1324,842273746102460512),(1325,75264524628591469214933137),(1326,12987070831177098764368),(1327,127558852821209),(1328,1121521666105114777),(1330,11806479192865622130720),(1331,123615100291544634567647238),(1332,75264598429064818771411040),(1333,1121529912375042229),(1334,102816619602077),(1335,1121523865061089449),(1336,616567288431683659922297725102),(1337,16175112368),(1339,132506721845329),(1340,14564253847),(1341,117269494144196338226946082),(1342,126452159406151),(1343,133605830877331),(1344,133603280773303),(1345,122105197422654854925770786),(1346,15054047413157149401158),(1347,12550840490),(1348,819754099772031030),(1349,1121529911972421813),(1350,702614872546091038),(1351,1049435481946013865),(1352,792729752825897095),(1353,12617998511),(1354,133606166700245),(1355,1085463729074946190),(1356,12654903332112488210463),(1358,133603280773267),(1359,1049465169229701263),(1360,616567590330899001973543370848),(1361,131956563468458),(1362,1094501718346637516),(1363,1121529913046163637),(1364,1040428282691272873),(1365,1855536378965327904),(1367,114912589840528),(1369,98416425255046),(1370,16616688737389691836617105506075492358),(1371,1040432681274695830),(1372,801709458920579133),(1374,131957301944492),(1376,1044962119425318983),(1377,4295352335),(1378,127008760782983),(1379,102265051004955),(1380,1121528813870399654),(1382,16107651184),(1383,639035),(1384,524347),(1385,9664159760),(1386,9664061455),(1388,255042247670909129261354000398),(1389,12617969311018801094687),(1390,1117019159747502185),(1391,1080966175620202523),(1393,1523808),(1394,12987070831177165439005),(1395,8412526042313250930856),(1396,103366643802285),(1397,79172421288017),(1398,98967590600734),(1399,98967590600768),(1400,824256600088977543),(1401,12550815917),(1403,127008760971398),(1404,133606166544550),(1405,126449139376192),(1406,133606233923750),(1407,102816753819818),(1408,101716571013289),(1409,127008760971335),(1410,1860043827621675046),(1411,96218878623886),(1412,102816082665614),(1413,1121523314097201318),(1414,1040455771153047718),(1416,103366643540107),(1418,15504023778),(1420,102816753770665),(1422,1040455770549117063),(1423,792729753027223687),(1424,56523923687580200839815198),(1425,788223404620783751),(1426,1040432681274704047),(1427,131956563345578),(1428,828762948562706598),(1429,1085466478122491934),(1430,95119232442398),(1431,132506319184045),(1432,564555066033151200969620537478),(1433,117112015749264),(1434,12987016787981905813536),(1435,1085466478122246174),(1438,1121528814205984944),(1439,16240828446),(1440,1116991675178483832),(1442,133049028091990),(1443,133606166700233),(1444,96768768712870),(1445,1121529913381609641),(1447,1523742),(1448,1085495068780265643),(1451,124806650757288),(1452,8412557571359201657000),(1453,68915413320611904489603206),(1456,1085463728873414798),(1457,8412557571358597644445),(1458,842269348726972551),(1459,1094477526137757831),(1460,102815746203699),(1462,101167351849095),(1463,136903225057464),(1464,1103498469489172659),(1465,1017916331868340363),(1466,124256693625002),(1467,131956563386538),(1468,1040432681274720431),(1469,69823878640316744065187990),(1471,56630687883294),(1472,886440331730425446298011615262),(1473,15503171614),(1474,11142585547498675355659),(1475,1121521114201645228),(1477,9150679534237381918888),(1478,98967590600782),(1479,1035927975088218151),(1480,8892357580805304287377),(1481,100065758928919),(1482,98967590600800),(1483,102264782405655),(1484,2744631),(1485,8929251051358054056050),(1486,279803768724178316658479456278),(1487,1441231052038701103),(1488,12322780866295170981919),(1490,11437373169657520111647),(1492,19647258430254539801444390),(1493,7261929633436688400554274112978975),(1494,11806425149670160719904),(1495,11806208974138932191257),(1497,131957301543053),(1498,23878056036510077672480790),(1500,1982560),(1501,16241131579),(1503,6442901527),(1504,16711983320),(1507,1099011913835569335),(1508,47282154250255),(1509,1523798),(1511,122408351372412926619615298),(1512,1982550),(1513,810745251450986582),(1514,123315045737123898500644930),(1516,74962256293718159898493070),(1517,102816284008587),(1518,97020909219052508233990176),(1519,65288783485255803557019783),(1520,96768768458891),(1521,16241049659),(1522,127008760971407),(1523,133603213615279),(1524,70126220951324129169359015),(1526,134156727500947),(1527,1121530463808970936),(1528,1085466478122491990),(1529,16174915754),(1531,96768768655375),(1532,117570471175457090184601610),(1536,10588723865274101784601),(1537,9187523509178923942041),(1541,7302553929377092452842147573727270),(1543,13724936101522781741108),(1544,1360184397399375886),(1546,8892357585753643548848),(1548,9187564041576107057297),(1550,133606166282374),(1552,1121498024323154006),(1553,129755929501869),(1554,1085466478122246230),(1555,1612380482799722566),(1556,1085494517279621265),(1557,1094504467326804141),(1558,1121523314298642585),(1560,6973707023961438757013),(1562,11806461178467179749408),(1563,11806735930484136050720),(1565,8357145076113027251948350610014240),(1566,102816149790862),(1568,11806758476516061282336),(1572,12987156414414096891936),(1580,1116958681439920143),(1582,1099011912292032595),(1584,842269349196734603),(1585,51683312953622706023219214),(1586,463045192032744493306347773966),(1589,12617998509),(1590,15906332845),(1591,124257498931370),(1592,102816418070667),(1593,15168135341),(1594,188022327369750),(1595,102816082657436),(1596,309519165554777856006963986464),(1599,13758849197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b410e803b0351 0xb1c162832b17da 0x6ac05040a58576 0x196407880a5068e) (w 0x1bc42b4846d0f26 0x5f402d832d0106 0x118c0c8405b8116 0x16c3cb817d06e2)) (q (w 0xc01c808d003a 0x5f41e4405b8026 0xa342ca87968107 0x1e5a050c08b064a) (w 0xd3c30285bb0a42 0x20c050817d065a 0x16c172830b061a 0xe4046808b02fa))) (q (q (w 0x14fa02dc0130006 0x11f423f841107be 0x1814323814d06a2 0x16f42dd85b90d32) (w 0xcf4045817d02ca 0x6f4468408388da 0x2fe42c7828d02ce 0x20c09c813b0e9e)) (q (w 0xbac17381a30b16 0x1fe40d882210b8a 0x1d143c386fb1152 0x4c02d87c90fda) (w 0xe4045817d0a9e 0xbc2009c003011a 0xcf4415405b857e 0x5f428282290e12)))) (q (q (q (w 0x14143ca4083811a 0xe4046817d0106 0x4c22380130006 0x4e001808d02fa) (w 0x1a7417080250671 0xcf403e40838216 0x7fc4c38a6e8143 0x844007803d124a)) (q (w 0x672052c309122a 0x1a0c148891718e2 0x5f418481118106 0xc01c808d003a) (w 0x74088412b8026 0xc009808d02fa 0xdac09041118072 0x17b40be87fb0ca6))) (q (q (w 0xc043a7829f05b2 0x234045817d0222 0xe400180130256 0x1a0c14f8bd08223) (w 0x4d2090c17d0612 0x484318412b886e 0xc00981110df6 0xe0be808d0072)) (q (w 0xc009cacf0f39 0xfc27885628073 0x287a088c67d14c2 0xa4087412184fe) (w 0x258a09cc135017a 0x13342b3413b8666 0x159a0a1ca6106da 0x4ec40b414b899e))))) (q (q (q (q (w 0x5360be878d0f4a 0x21d41a885210405 0x21420b5c17d0c1e 0x2ec1ec80290256) (w 0x21ba095c03b018a 0x314060803f00be 0x18c0578134831f 0xfd442883b5086e)) (q (w 0x69c0c783d916de 0x5ac329812b021e 0x8e411a822f01d6 0x1bc0ae8159065a) (w 0xfc5b78138815f 0x4ae2398a5314c2 0x2bc11a80eb14b5 0x1bc095815d02b2))) (q (q (w 0x294c1be8566815f 0x55c0ac8a61046a 0x3407380991212 0x2be03780af0012) (w 0xf54428842d02cd 0xf642dd88ef114e 0xd3c06286050c1a 0x5641968235024e)) (q (w 0xb94037817d02ba 0x1d6460c8acc824f 0xb94093846308e2 0x534045817d015e) (w 0x30c40ac40af811a 0x241c39c412782ba 0x134c1f082630ec2 0x3ac0a1836d159a)))) (q (q (q (w 0xd142b3815b0966 0x49c038811114c2 0x12cc344412b82fa 0x29840a18567159a) (w 0x4ac231847308e2 0x4ec544412b82fa 0xc2c18687610e72 0x1c040a680af0256)) (q (w 0xe4046817d003a 0x4da057c0031796 0x50c1b180eb0086 0x52c021c91514c2) (w 0x4ae184891514c2 0x50c02180eb17bd 0x1214184891514c2 0x47c28940438256))) (q (q (w 0xbc44fb411f8a2e 0xc2448a8c2d09a6 0x3ac211815a8257 0x159c2b1812b06da) (w 0x24540888a61068a 0x3ac0ac41118612 0x3a4096412b88e2 0x4ee17886148273)) (q (w 0x69c1cf810b0269 0x574075806906da 0xc5c3d4406982b6 0x50e04684df0d12) (w 0x118c0ad80e700d1 0x12cc07d832d0286 0x29840218567105a 0x22c184891502fa)))))) (q (q (q (q (q (w 0x15ac3564069811a 0x5ae56986ac829b 0x63e046832d00fa 0x1a4239807302b9) (w 0x262034c309031e 0x8dc1168b6d112a 0xfc5b780c5017a 0x1bc184891506da)) (q (w 0x143452d8acc80e7 0x11cc0ae832d046a 0x24540be812b00e6 0x1a4037808d0612) (w 0x2c012813880d3 0x1ce085848505c2 0x15e43d780470291 0x20b425980fb0286))) (q (q (w 0x5f453080430ace 0xc24046808b122a 0x11e0ce85f08087 0x3a407381a50275) (w 0x20b407d832d02b6 0x1ac1e383c1023e 0x2340218473024e 0xc2448a806900e6)) (q (w 0x1c423981268087 0xe403480430222 0xc5e5801d015e 0x23449f87008073) (w 0xe40018bcb02fa 0x1ab405086f28087 0x1f456940698f5e 0x1a604680691202)))) (q (q (q (w 0x158c23c85430551 0x6c452d84530ace 0x1eaa035c309122a 0x27dc14a80738ad2) (w 0x7f426784c30e72 0x3ec3d4825b00d6 0x1ebc379833d0a1a 0xc24046891502fa)) (q (w 0x7f447d897680fb 0x15ac412806b1052 0x25d4286825b0ada 0x1a4009807d1202) (w 0xc2448a817d011a 0xe402183090106 0x1dfa01cc003003a 0x30da021c17d0916))) (q (q (w 0x181441587e9062a 0x25c429085bb0ad6 0x234021895d02fa 0x1a5404040439796) (w 0x194c307859b10ea 0x1c3c281857908fa 0xdea034c08b02fa 0x12f2035c43f02fa)) (q (w 0x5f41048a8308da 0x1ac1d5825f0116 0x23cc21f82cb00d2 0x1e8c3d7817d0116) (w 0x163a034c7370f36 0x40c07e82e1170a 0x21d40b2816701e2 0x104c2a8406b8b36))))) (q (q (q (q (w 0xf6c28c86190966 0x1a4423e885107b2 0xbdc541806b0ca6 0x22c479843f05ca) (w 0x2142035c25b02fa 0x210445385570a12 0x1ac1a786090c1a 0x1e7403487ac80d7)) (q (w 0x1f60be85c680d3 0x206046868f00d1 0x2b3c045807d0639 0x11f203ec17d011a) (w 0x21043238555181e 0xc640b285bf0b76 0x20542e4867f0ada 0xccc1a4843f0ebe))) (q (q (w 0x97c12e817d065e 0x1ac41240838116 0x5f43af88150fae 0x15ac131825b087e) (w 0x20403e8acf0106 0x2f2c01c804300d2 0xd3a001c08d0006 0x137459e40398b6a)) (q (w 0x6fc3ff84c30956 0x98c16a88010372 0x201445088b104b6 0x14842288a070b7e) (w 0x81c146808b020a 0x1a634088068087 0xc9419380430f12 0x10e3ed87eb011a)))) (q (q (q (w 0xd3c3ff88fb11b9 0x22b430288011372 0x96c1318661116e 0x16fc2e085bb0d6e) (w 0x41429081171142 0x1ae04587fd0f12 0x1ac340830518c9 0xd042b48b951006)) (q (w 0x10c19688070686 0xc3ed808b0fd6 0x17945cf4043811a 0x144038569067a) (w 0x1e2429085bb0c0a 0xc37e808d0116 0x1f6c021800314b2 0xb52002c0030fd6))) (q (q (w 0x84c5344043925e 0xc9c40385691006 0x9c58682f080d7 0x278c14c8213090e) (w 0xb442b485f71006 0x1ffc03588dd100e 0x81c02181b9037e 0x2341928327051a)) (q (w 0x9e3c487eb0ffa 0x13ac2fa848310cd 0x1ae146831f05aa 0x5a420480530b6d) (w 0x231c2cc84350866 0x81c12485dd0bc2 0xd2c1d0806b0656 0x22c18981bf06ee))))))) (q (q (q (q (q (q (w 0xc34550406b820a 0xe9c345888c80fb 0xc7c51588eb0772 0x1ffc243807d13ba) (w 0x15a45ca880300d6 0x9c40383430682 0x22c3f58789020a 0x140b886fd0fb6)) (q (w 0x1d2a013c08d0006 0x200c0858109139a 0x201c1a1856907f6 0x1bf40138069064a) (w 0xc3fe800502e2 0x158a001c00315c6 0xcf463c400596e2 0x297406840278302))) (q (q (w 0x10dc463862d114e 0xc3408e85dd0bc2 0xec1038aed0486 0xb340f8832705f6) (w 0x1c6c1f080270dd2 0x1ca439187190e1a 0x1cb45c187250ad2 0x1ae18681fc80d3)) (q (w 0xbec59b8aed099e 0x2bb203ec72303e2 0x120c185830d0aba 0x90c2528b81040e) (w 0xd4430288491066 0x604387833d086e 0x1a4393807d0dd2 0x1ca439281bf06ee)))) (q (q (q (w 0x1cb456a85691706 0x1c6c38e87150e26 0x6fc2f9406980ee 0xa341038b830e4a) (w 0x1cb43958325064e 0x1a603487150e26 0x12cc5538b370a31 0x198425284a30906)) (q (w 0xf842ee86a30e4e 0x24a412383d907c6 0x1ca439281bf06ee 0x1c4c39685691706) (w 0x1a438d871d0e2a 0x1f600e8003011a 0x22e42ee857310b5 0x10fc39281bf048e))) (q (q (w 0x1cb439582ef1706 0x1a403e871d0e26 0x1a600e8003011a 0x84c0cd848516b1) (w 0x26ec1928327053a 0x1c54001807d8e46 0x2bb2034c00300d2 0x12cc553812100d6)) (q (w 0xddc25284a30906 0x1c8c0198725037e 0x2cb4193406b8e36 0x20e186814a8103) (w 0x26618585450ac5 0x13d2050c08315da 0x28439440af89ee 0x1c8c53085690102))))) (q (q (q (q (w 0x206001872d015e 0x34647788cd01a1 0x1a1c23d85710aa9 0xdb420380d10c8e) (w 0x12cc28c83d907e6 0x1c941bb81bf10be 0x10fc2b48b830e36 0x20407dc72b05de)) (q (w 0x1c8c38c870d0e5a 0x1a8c05787130e3a 0x234131872704c2 0x1a438a825b0006) (w 0x10fc2ab40698006 0x150c1b6408185de 0x45e2e68a7a8223 0x1c5208fc18113bd))) (q (q (w 0x1a6034800300fa 0xf405d81470239 0x2bb403b8ad5061a 0x1c941a183411252) (w 0x15a45c186e90e52 0x1c8c38d83e1004e 0x12d422140278e5a 0xbbc21f88430ad2)) (q (w 0x149449084e280fb 0x1c403b846102c2 0x25e40d08a53074a 0xd1c030845514c2) (w 0x6b40ff85610ace 0x8d438d828512be 0x1f43958027050e 0x1c8c196808d0e4e)))) (q (q (q (w 0xf8c49440278e5a 0xd42030c6a315aa 0x2843078343151a 0x2bc0358a610cce) (w 0x2e0c394872500c2 0x1c8c196871b0ad2 0x1ba203ec71d0e5a 0x10dc59b870f0682)) (q (w 0x1ca439280a100c2 0x8d438d85691706 0x9c396808d00fa 0x74001871d0e26) (w 0x41c026858e804f 0x2ea445c80cf0a3e 0x1c940df888f05a6 0x24dc29d87290066))) (q (q (w 0x182445d88410aaa 0xbbc21f834d0c0a 0xcb404680270e56 0x1c4c39687190e1a) (w 0x2bb2013c0030e3a 0x2782019c3430682 0x12e433283a107b2 0x2840358377123e)) (q (w 0x15a45c187290e4a 0x1cb43918a610e36 0x1a8c057871d0e26 0x234131872704c2) (w 0x3ec013825b0006 0x98439386a3015e 0x1cb4013825b04c6 0x1c3438c87230e26)))))) (q (q (q (q (q (w 0xc046871d0e2a 0x20c40ac402780d2 0x1ae1a0874680c3 0x1f63c282ef0fcd) (w 0x27da050c2e50eb1 0x1cb40d588ff1706 0x29c449080c481f7 0x2c9c1d385ab0912)) (q (w 0xf404380a500ca 0xcb4393850d030a 0x3ec3398645122a 0xd040138309122e) (w 0x23438d80690066 0xb72043c01d0006 0x158422981f316e2 0x2454267808303fa))) (q (q (w 0xcc04380a58612 0x21e001802700d2 0xd1c387867114ad 0x3ec39680870dd2) (w 0xc03480270612 0x2d6423c82dc810f 0x98c39380a503fa 0x3ec339808704b6)) (q (w 0xc2448a8003011a 0x273446f4087804e 0x121448b86450e5a 0x1ba4019c033060a) (w 0x1cac21f872d0e1e 0xb940ec40a58e3a 0x1cb4374818113be 0x1a8c019872b087e)))) (q (q (q (w 0x21c38e80a504c2 0x9c0348003011a 0x21fa013c0030e2a 0x4432b4033922a) (w 0x9a034c00f0016 0x14ba013c00312c2 0x1c7a043c52d01c6 0x26e2001c0270006)) (q (w 0x219438b87b31586 0x18fc31d859b115a 0x22b44328baa804f 0xb5402185f5040e) (w 0x46a021c105037e 0xd7c33283db0c5a 0xffc24186330c02 0x10c14680d70a6a))) (q (q (w 0x10d421e843907f2 0x9c0828afb0866 0x1f043da87b31586 0x1ec43dc87c50ad2) (w 0x1ef43b387170f6e 0x30a013c0030f02 0x2b1401281b91822 0xf8c35781db0962)) (q (w 0xf5c1e9836f07b2 0xe842f340258ece 0x1922021c3d308f6 0x15a43e240a594be) (w 0x2bbc63f879881af 0x150c2a2856b06da 0x35c3e0809d0f8a 0x1eec05284cb0992))))) (q (q (q (q (w 0x1182052c003004e 0x35c3e040e387f2 0x9c052848701f7 0x2fa461440a58006) (w 0x2bba083c4c51496 0xdb4263841b0532 0xeec639810713ce 0x1d9c56187bb0a42)) (q (w 0x1e0438b87b5090e 0xfe41e58042820f 0x191c2188433004a 0x16ec46388b7115a) (w 0x1ed424385bf0b82 0x121c3218106804b 0x29341b0886a8087 0x21341ea83a106de))) (q (q (w 0x2c0a083c3e1090e 0x231c12484330372 0x41c31786290b36 0x10c3df8aa3040e) (w 0x1ed4082843f004a 0x15ac3e08799090e 0x2943e187c50ad2 0x1eec00e87b31586)) (q (w 0x1c5c3c087670f6e 0x35a00ec0270006 0x9600187c10006 0x2d9c48b89cd0e79) (w 0x9e3e2856b0f32 0x2b443cc829f15e5 0x9c182830115de 0xe001801d004a)))) (q (q (q (w 0x2ed200ec1730de9 0x26cc4e2402584b6 0x10e2b58798804f 0x1a82052c22d0319) (w 0x14ba06bc17302f6 0x1cb2083c2bb058e 0xbc45c5411d936a 0x49e008813a8243)) (q (w 0x35e06b817f0d45 0x1d8209cc1731361 0x20a209dc7390ad6 0x1eba0a1c56d0ad6) (w 0x175a039c14300e6 0x15602a80cd0202 0x692080c16f0df9 0x5dc3694147874e))) (q (q (w 0x60c364414982fa 0x202c034414b82fa 0x5861f089aa80d3 0xddc40c4169857a) (w 0x5fe236870882df 0x1fe20c2c4b91049 0x20aa0c7c6e70882 0x110436f417f82fe)) (q (w 0x4860908b9a8323 0x64e2368a6d0de9 0x1ecc22089950579 0x1c5c0a486d30f6a) (w 0x64c0d0c23d0006 0x8c40ae41938f8a 0x1ed41928327003e 0x118c23686f50686)))))))) (q (q (q (q (q (q (q (w 0x64c57781a10f8a 0x131c423401f925a 0x1efc1b78afb0f82 0x2b0c0b485df0ad2) (w 0x1f1438b84410f66 0x1c5c0a4801f0da6 0x7e3da823d0006 0x1eb20b4c08b15b1)) (q (w 0x4a441241938d1e 0x1f942b487e88253 0x68e05b84c08343 0x6a6007800b16b5) (w 0x12aa0dec1090525 0x15a43fc41d983fe 0x1b8422087f283b7 0x1b44220879e83e3))) (q (q (w 0x1b1c22086fa8407 0x3041cd8044840b 0x8ec5d940458176 0x2c616580b08177) (w 0x227a104ca731221 0x6cc27e422986ca 0x8c60d98a5a845b 0x7f2120c91513ad)) (q (w 0xe5c11441fd94e6 0x90e5398c148453 0x46a118c27f0461 0xd8c599427f87c6) (w 0x8ce119818c850b 0x1c92143c4b51125 0xddc3ce428996fe 0x15b435642938f4e)))) (q (q (q (w 0xa9e07b89b0852f 0x46a154c8ad0235 0x31d43e442bf87ca 0x440cc8af6858b) (w 0x239a17dc00b001e 0xa740ce42ff838e 0x1e7c21f87a08623 0x1adc080871e862b)) (q (w 0x10fc3fc40d781ae 0x15a44124101900e 0xc761078254862f 0x1e8218fcb3f0e29) (w 0xa1c351432f9776 0x1eb2143c72b0e3e 0xc52198c8270ada 0xcbc198843f17c6))) (q (q (w 0xc5618a87ac865f 0x2c9a19cc08f17c1 0x52c38b43458336 0x60c36843498292) (w 0x25cc4bd434b8f32 0x15c4471434d853e 0xa740cd435f8ae6 0xd421b5c327064a)) (q (w 0x15b43e043719076 0x7600e871686f7 0xcaa1bec21b136d 0x15b43ce4387853a) (w 0x6040be86e88713 0x23c5b0401d803a 0x9ec0e382508303 0xe6627c8096871f))))) (q (q (q (q (w 0x1eca1b5c83906d5 0x15ac149439b95f6 0x11b437a429394fa 0x20f432943ab8f8a) (w 0xf060be8aee8773 0x2e421bdc37b0f31 0x249409580c1007e 0x9f40c08065011e)) (q (w 0x4ae2b587ac8183 0xf1e24a84970a25 0xd12058c0b10549 0x139a0d3c19f034e) (w 0x2a43c040bb8176 0xa9603f88988153 0x145c26784f915d9 0x22cc31e43458a32))) (q (q (w 0xef439f43c987c6 0x144a1e5c3b70b96 0x5c438f43bd877a 0x7600e87b70dfa) (w 0x58a1f4c27d04ad 0x9f461443eb918a 0x1c6c1f0872687db 0xbde17b858a87e3)) (q (w 0xfd614c820b05e1 0xc921fdc8391209 0x2c7c1fac32707ea 0x75c54843fb87f6) (w 0x101e47b889887ff 0x2c2a194c2070651 0xcd400744098396 0x104607a80ec866b)))) (q (q (q (w 0x23a220dc1ff04a1 0x3b2210c3c3076e 0x16b4304442d918a 0x111e07a842c8887) (w 0x94a225c4cf0a25 0xb4c12d80770372 0x21d42fc835302ce 0x2bfc16f42538c1e)) (q (w 0xb82228c86316b2 0x114622881c71602 0xb6c0ce802904b1 0x9540464457853a) (w 0x2e4c058871288cf 0x11ae349842e8163 0x10d2238c08b0bbd 0xac0f044359192))) (q (q (w 0x94454f825488f3 0x123e5e486b48917 0x243a251c07f02cd 0x9bc45044b18372) (w 0x113430e44b980fe 0x2c9404644498892 0x2eb41a782e504b6 0xf741d1444d86a2)) (q (w 0x41bc83d507ae 0x162c31285d1038a 0x22b412282230b26 0x17040f382b1116e) (w 0xaf45da88a1107e 0x6131808b01ee 0x1f020e2c2751691 0x23dc426422382fa)))))) (q (q (q (q (q (w 0x8ee11d815e87bb 0x43225ec13d02c9 0x3b226bc007001a 0x354498416182c2) (w 0x32449840d58816 0x110c0894415882a 0x79c55a4443910a 0x91406680510042)) (q (w 0x166c0b38165048e 0x2682010c2b110ea 0x2cf2028c57b046e 0x15fc41440cd89f2) (w 0xd4c0108350848b 0x3240b140218c1e 0x2f2064c0f30226 0x3ce08c80eb0c82))) (q (q (w 0x4660ac8831026d 0x255a0acc3010981 0xf9c50042b18432 0x12ec1af8413056e) (w 0x155c2aa848108fa 0x18243068841114e 0x98c17e88850886 0xd7e1f08a1a856f)) (q (w 0xf9e2a085ef051d 0x1f02209c2190f55 0x58c2dd864710a2 0xb7422b82e08887) (w 0x262225dc219038e 0x16ec3028647080a 0xd2415e80f704e6 0xc00f808b0dc6)))) (q (q (q (w 0x1d5c3e9880d0ef2 0x206a202c8030e52 0x10cc03b837711fa 0x191c43a88cd02ce) (w 0x9ec17f44df8ca6 0x1c1c1f08b631042 0x137c278cae50902 0x203c371839301ee)) (q (w 0x13c2279c2191006 0x13c60398219101e 0x19542a584231489 0x220448b89a912b2) (w 0x10fc41383090ac6 0x108e3fa8219086e 0x2adc32a848906f9 0x1f0227ac881122e))) (q (q (w 0x1c1c27a82e5133e 0x183c078822b16c6 0x108c278865309be 0x1f943fa872909e6) (w 0x20a440780730432 0x108e39488030446 0x317226fc8db0865 0xc1c16f44f18a6e)) (q (w 0x13d600f87b689e7 0x20a27ec30105bd 0x2c598450394c2 0x83c54b4505801e) (w 0xc2c0c645098a0a 0xe742b0450d861a 0x2a604f80a88a3f 0x230229dc1750579))))) (q (q (q (q (w 0x2ca229fc0f502ea 0x152e1838541838e 0x12a650683910951 0x10c203ec07d0f65) (w 0x12aa2a8c44501ee 0x15ee26c8be50a0e 0x21a210fc20f043d 0x31ba2bec1750c1e)) (q (w 0x29e42b3457f841e 0x129c128458185c2 0x1a6c45145118a22 0x167e49587468b0f) (w 0x1c840ab80a7025d 0x1fac0be871c8b43 0x309406245a98f6a 0xd0c03545ad8fe6))) (q (q (w 0x2f4c61e8bca80d7 0x1822d9c1ad0006 0x22345f640618156 0x240c45e87f50a6e) (w 0x16a40ad832d0ff2 0xfec5a240ab9146 0x2ac23181550d4e 0x1c453087f711aa)) (q (w 0x1fbc21b8061018a 0xf43f581870b52 0x6b45e98bcb0f6a 0x23c04888a301ce) (w 0xb9407884be80c3 0x168409b812f065a 0x23c45180e700c2 0xc2d980770122)))) (q (q (q (w 0x1ed401e81870b52 0x146201ec71d1796 0x1ac5494061898e 0x4d2038cbcb007a) (w 0x20c43f987d90142 0xdb401f80bd0c82 0x84403187b5076e 0x39c23188a3021e)) (q (w 0x1bc0ab815d01d6 0x1ac3f585a90fde 0x1c43b68bcb007a 0xee4061403f830e) (w 0x118c21b883108fa 0x55c03285868157 0x1ac0c3874701d2 0xfe01f8bcb007a))) (q (q (w 0x61c0ab806f0b3d 0x1965e5803d00d6 0x17643da88d50155 0x1bc3a3867d00ca) (w 0x1fbc0ad8157078a 0xf403587eb0b52 0xfc01d81871796 0x1fcc5ce87d880cb)) (q (w 0x1bc0ae80f308c6 0x3c403280e90e8e 0x1c743f585a90fde 0x1db45e5803d00d6) (w 0x1ed2032c18700e2 0x4d43f987d90142 0x2f423188310c82 0x3a43a3806f02ba))))))) (q (q (q (q (q (q (w 0x61c2d487ef01d6 0xb9405587b48143 0x2840ad812d025e 0x1fbc01f803b00ca) (w 0xf403587eb0b52 0x61c038876d1796 0x17a40ed828e807f 0xb4c11381e50b16)) (q (w 0x23541a9834f05a2 0x1d1c155867d0f6a 0x55c1e2806f014e 0x39c458860502b6) (w 0x43c2df85bb018e 0x1fb4078802902ce 0xc4c3c385a90e8a 0xf4035871d030e))) (q (q (w 0x19601f80771796 0x89c0f785730329 0x21041a9834f0aae 0x1a9c329864b0c1e) (w 0xb943fb87b508fa 0x4b4155867d086e 0x1bc0538747025e 0x56c0ab8463078a)) (q (w 0xc4c2d487450fda 0x1ac3f58187028a 0x19401f8bcb007a 0xf641f085ac80cb) (w 0x31432087f280e3 0x194c010825b04c6 0x1db43ec807108fe 0x1d143f6803b0122)))) (q (q (q (w 0x1dc2d487ef0f92 0x8458888a28043 0x1bc0ae84630f6a 0x3ac07380e90e8e) (w 0x1ac38e803f00ca 0x2f2c0c387eb007a 0x181401c88a08043 0x1b6201cc1670b76)) (q (w 0xb41c0403d8042 0x1960018458807f 0x132c037ca5f1411 0x2863098ae880e3) (w 0x29e5e58487154d 0x1c43a382391855 0x1c2055c0a7090e 0x150c14d4071890e))) (q (q (w 0x84c04e866b0b0a 0x1d1c3f78bcb090e 0x1c41fa80a700e2 0x1c65e587ef0156) (w 0x7fc03b8663095d 0x29e0e58aa904b2 0x2ae14c81070649 0xba436c80b1056d)) (q (w 0x1f243f687eb0006 0x1ed42d4876d0fee 0x2a4a038c0710a36 0x76455440bd8472) (w 0x23ac05e87470396 0x121c05580710432 0x86459340719796 0x1faa061c5011796))))) (q (q (q (q (w 0x235425a8a2107de 0x3163da85a90fee 0x312061c1ab0185 0x942062c7b504de) (w 0x2dd4063c25508f2 0x2ac06187470416 0xfd2061c0711796 0x3ae5e587ef046a)) (q (w 0x1d1a079cbe71795 0x149c51340eb81d6 0x7fc0628561021f 0x2f4c35a80eb1602) (w 0x30c10c87f101e6 0x2712062cbcb00e2 0x1f643f58b350aea 0x199441988a70cea))) (q (q (w 0x1b32075c5a90942 0x3ac25a87f7021e 0x6e424187f10a02 0x7d43fc821904a2) (w 0x86406280c704a2 0x30e0388bcb0186 0x1ed4062c2630a7d 0x6fc38e80030db2)) (q (w 0x2f42075c76d0f0e 0x1c607587f100e2 0xf637d82ed0079 0x16a438e80b10859) (w 0xe342a940eb8f0e 0x22ec43286870942 0x30c3fa410f8bea 0x12cc212407180e2)))) (q (q (q (w 0x1c60ed80708187 0x95c2568391007d 0xfe26381cb00c2 0x1ed446a8845133d) (w 0x2e2030c54f0b52 0xf2096cbef12f2 0x16a41a88353067a 0x2244517403d8f0e)) (q (w 0x8436c82ed0892 0x1fb4234846d0df6 0x4be3c387c90e8a 0x120c32189fd0a65) (w 0x20cc16784a1051a 0xd3c0df86051176 0x131c26888d50fe2 0x1fbc3c385a9099e))) (q (q (w 0x12cc03887f317a2 0x185c2f541358f6a 0x1284067828f032e 0x4de0df82cf05a6) (w 0x121c4cd864313f9 0x8bc2ae4155898a 0x128415584830e8e 0x5543f881bf026e)) (q (w 0x22ec259851b0fde 0x16a44cf86051066 0x1bec3da87f90626 0xc36c415580d6) (w 0x1ed409a815505da 0x1c43f98bd10f0e 0x4d611e832d1796 0x19842a9853d026d)))))) (q (q (q (q (q (w 0x1faa0aac8411162 0x23542b1843715ca 0x2f420abc7f90b52 0x31c079cbf101e6) (w 0x23410c80710fe6 0xd1a0aecbcb026a 0x574243857f020e 0x4d40468bd100d6)) (q (w 0x9ec547415d9796 0x4d4046821902ba 0x4d603887f31796 0x1fdc03580610df5) (w 0x2f2c3f888f9098e 0x12cc3fc80710fe6 0x1822030c1350a6e 0x1ed446a834f02aa))) (q (q (w 0x146c18987870b52 0x1fdc5e587f917a2 0x18419684b302ab 0x247c1da822c82bb) (w 0x150c3a3836d046a 0x1fbc0ae84cf099a 0xb1c5e880710fe6 0x864245415d826a)) (q (w 0x1fcc0ae808d17e2 0x4d41638bcb00e2 0x2f2a030c0610936 0x1d1a09ac061064a) (w 0x2f4409a829918d6 0x4da09ac0611796 0xcdc2b9810f0d1a 0x1db40df81550676)))) (q (q (q (w 0x1fc43da88d51526 0x1fdc09a81e3098e 0xc4c3c387450fda 0x1fcc3fc8bd10a36) (w 0x1842598bcb00e2 0x183c53d8352821f 0x4dc14786670bd2 0x6fc16982cf019e)) (q (w 0x18142418b04826b 0x1d1c1a782130aba 0x4de2d482ab066e 0x12841a98117032d) (w 0x17d445d88650c0a 0x1d143f68137026a 0x45e0df83130b52 0xbb436c823d0005))) (q (q (w 0x43c26788f9022e 0x2f4428d87f90966 0x2f2c3c380710fe6 0x2a4c046410f8f6a) (w 0x1845e5810f022f 0x1c407987f280c3 0x1fc4243866a81e7 0x43e079806117a2)) (q (w 0x2124087832910f1 0x6c4141803d0c0a 0x2f2c3fc8787035a 0x1ed4079876d04b6) (w 0x19b44a58c0a826b 0x224433086050cba 0xdc40f185dd1092 0xc8c10380a510f2))))) (q (q (q (q (w 0x16a43a287ed037e 0x309435a825b0fde 0x7cc25541378fe6 0x2f443f8810f090e) (w 0x81c195410f80c2 0x16a409b832d06e2 0x6fc3da825b0ff2 0x6c0678754826f)) (q (w 0x229c0ab82d3059e 0x1814306804d1176 0x1bec01e837111da 0xa0c19682c70582) (w 0x6c4155813500d6 0x1f243a28137035a 0x2f4428d83130b52 0x96c5e580710ff2))) (q (q (w 0x1e1c08781bf0f6a 0x23b200dc0f30eda 0x16a4196803d891e 0x21ec1b8404d8f6a) (w 0x27cc3f5406b8b52 0xb3c3fb82e50ace 0x178445888a7111e 0x123c12385790bba)) (q (w 0xa64140804d00d6 0x43c0df801b051a 0x96c079876d0f6a 0x2f443f787870b52) (w 0x2f2c03887f30ff2 0xb940fe401b80c2 0x22c444782cf0fee 0x1360df82470bba)))) (q (q (q (w 0x1ae3ec808b0e39 0x18403887f3009a 0x13614687870036 0x191c428812f08fd) (w 0x33e3fc85a90c0a 0x59c124805507a5 0x16ec42488ef02ca 0xf6438e87eb019e)) (q (w 0x1ad43ec806b0a32 0x13412e826104be 0xc4c2d487c90e8a 0x18403887f31796) (w 0x1ed43c381bf0036 0x26c130803c809b 0x3aa01ec1bf0b52 0x843ec86d905da))) (q (q (w 0x1bec3da803d0d6a 0xf6423f857908da 0x1fe42d486530a32 0x6c03080710fe6) (w 0x21a201ec787037e 0x16a401086d905da 0x91a010c7871796 0x8435a8261091e)) (q (w 0x166c3078787037e 0x150c32085188043 0x235413085610d6a 0xcf44cf835105ca) (w 0x16a43da80210df6 0x1fcc3fc8bd10fde 0x183c00d806100e2 0x8602687eb007a))))))))) (q (q (q (q (q (q (q (q (w 0x146401ec4870951 0x18400d80210fe2 0x8603887f317a2 0xce406381c91281) (w 0x94428c83f313ce 0x6c5e880610432 0x843b680710fe6 0x2c4129404d9796)) (q (w 0x46432987b511aa 0x11d40a9815108fe 0x1fac142846108c6 0x15c295871d03fa) (w 0x1d94446894900be 0x1fbc3c385a9144e 0x2a4c28c83d9077e 0x954015804d0a2a))) (q (q (w 0x94406381f71602 0x1fcc5e880610432 0x843b6801b00e2 0x6c28c803d1796) (w 0x1c43f98bd100c2 0xd0c1a08ae68037 0x10e421e861c8043 0x181434389a6807b)) (q (w 0x103428e8a3c809b 0x120202ac635085e 0x15b43bf40578882 0xd741fe8a4880c3) (w 0x23bc46680d1085e 0x1ae1bb84810c8e 0x5c11382b31265 0xd4c064811303da)))) (q (q (q (w 0xbda038c167022a 0xd441a7826704d6 0x20040be87be8137 0x1a416082de819f) (w 0x3ae0e3880b16b2 0x3ac117897f0251 0x3ac0e9836a81d7 0x1a2079c2e101d7)) (q (w 0xb041288b01046a 0x86407980eb064e 0x1c6038834e80d3 0xe5412c808f0515) (w 0x20dc1a740eb842e 0x1c9c0bc88a081e7 0x23c12d86bf0f7e 0x964128845700ee))) (q (q (w 0x3c4196832b05b6 0x1a610c832700d2 0x1c22087c9870acd 0x1eda08cc7c302e2) (w 0x9ec554412f8292 0x4de2cb8528826b 0x2eb20a8c21916c1 0x23c42404137826e)) (q (w 0x55617684e882a7 0x12ea0abc8351881 0x1daa0aec2191602 0x4c20b8c2ed02ea) (w 0x1482056c133015a 0x127a098c105086a 0xf541ef83db0b4a 0x90a099c8ad10ca))))) (q (q (q (q (w 0x5e425c41959062 0xa7c2448b728393 0xd9c27f41d985b6 0x29e42b284e716e2) (w 0xe3c0ec84090996 0x17c10b82d90356 0x3ac11a872083b3 0x3ae0148b25025a)) (q (w 0x13541b1839d0009 0x16148829f021e 0x245417841db85b2 0x3ac0ed825104ee) (w 0xb64148829f03b2 0xbc2075c21705b6 0xb6c33741d984ee 0x76e16c831116da))) (q (q (w 0x7961bb817708e1 0x1b8c3fa87790726 0x7b640d87291006 0x1b6c38f8175025d) (w 0x29f4238412f8692 0x1cb40c787f90dce 0x2342b481ef900e 0x42c09781db03da)) (q (w 0x6820f6c29f0622 0x1b9a0d0c1ed053e 0x1fa440a875f0002 0x15a420287e48003) (w 0x4a447f8bd10002 0x2345dc801f0596 0x68424d84af0986 0xb6c14f81db025e)))) (q (q (q (w 0x618880310216 0x122417882110ab9 0xa7c087812d099e 0x416c89150522) (w 0x4a60f88800803f 0x23f412781ff0009 0xa4414f810f01d6 0x85c00f82db05b2)) (q (w 0x432002c08d0002 0x1411e80070006 0x2e82000c29d0002 0x2002002c0ed11ee) (w 0x11200fc8e515d6 0x77a022c00700ce 0x43a033c2e1025a 0xbc2075c307099e))) (q (q (w 0xa7c14880eb123e 0x17602e832700be 0x17453980b3078d 0x6cc0d1405d812a) (w 0x84411a8326812b 0x2abc03680628167 0x2cc0c4804507ee 0xbc4108805d0452)) (q (w 0x19c1848095066a 0xa7c000800701d6 0x12242ae40458522 0xbc4108804500a2) (w 0xa7c14880eb012a 0xda41fb83c6808b 0x225c228405d86ca 0x11410b818100ba)))))) (q (q (q (q (q (w 0xc1c0d140458002 0x4148829f05c2 0x24545bd824080bb 0x414f805d05ae) (w 0x84463685aa80bb 0x1392022c04500ba 0x116c296405d8432 0x1b614a84fc80cf)) (q (w 0x2561ec851707e1 0x2ce3d3856b103d 0x632075c3e507a9 0x2c1a087c1f51256) (w 0x4b60ea8af7158a 0x2e420f891908b1 0x3e4219418197de 0xb820d0c4410313))) (q (q (w 0x2d5c2e740018002 0xa7c4bf822f021e 0xb8c16f82c103ea 0x214a087ca81053e) (w 0x9f428c41a3887e 0x600082dc83b7 0x221a0e6c1cd060e 0x125c11941df8116)) (q (w 0x7c6201810c83db 0xa9a0fbcb790005 0xc040de416d82da 0x82e0d78502837b) (w 0x1720aac17502a9 0x29cc0ca4211817a 0x85e0bd83c8832b 0xfa06ac35901a9)))) (q (q (q (w 0x61c060403f84f6 0x162402585208183 0x8a6045808c844f 0xf9a116c4c303f9) (w 0xb4415784170196 0x3e417989450226 0x18fc2fc85b1088a 0x1a9a065c8cd0d0e)) (q (w 0xf740b34233887e 0x22c12d84b08483 0x91e33b87128487 0x232124c25b17ed) (w 0x94e03b808b063a 0x97e4198293093d 0x1e82130c4411379 0x2ddc12a42678696))) (q (q (w 0xa0610780c684d7 0xa0e004800d0125 0x1caa067c0cf0e4d 0x107c2a64247848e) (w 0xa3e1778a64850b 0x1a8a148c2750671 0x2c7a137c72704de 0x7ec528429984f2)) (q (w 0x1f8a14dc1c705fe 0x76214ec7270116 0xa8c5f641d984f6 0xaae1778952854f) (w 0x7b627181ed09d5 0xc040de8881008d 0x5be0b787e2837b 0xb542e981e70385))))) (q (q (q (q (w 0xde42fc858f12b6 0x50418d813f06ee 0x120422189a30ca6 0x15b43ab87d3020a) (w 0x70e5278796827f 0x8c41f981dd0275 0x11d20f3c4cd06c6 0x294c418841d12ca)) (q (w 0x6d42a2855f055f 0x6cc37685ca8567 0x15840ca81fb0276 0xaba0cac0730566) (w 0xef20cac1950932 0x294c2a184750786 0x1cc0ca8bc10abe 0xdb41e5813a832b))) (q (q (w 0x125403985430a8a 0x11aa0cac195099e 0x1b42157c0b30526 0x1e8a159c6e70ad6) (w 0x2ca15bc8150ad6 0xb1e2418487093e 0xacc133818315a1 0x1efc1f087b284cf)) (q (w 0xb3e1498bca8597 0xb5e039836f108e 0x142a16cc17d169d 0x129411f83510aee) (w 0x20bc1d089d50906 0x183c47788331236 0x2cd432986470c9a 0x1ea43cc83e105b2)))) (q (q (q (w 0x11ea11fc4630f5e 0x40c2c442d99452 0x194c43a816701fa 0x1fc1f1805308fe) (w 0xb6e0bd82171432 0x3f408180530b11 0x23bc0b2816707a6 0x11fc329864710ea)) (q (w 0x79c2a2855e80a7 0x14a16ec073099a 0xb3c3cc823f02fa 0x1ea44ec83e10166) (w 0xb6c356845d05ba 0xd841b18475028a 0x1e6c0098b4f15c6 0x118c0398bcb0e6e))) (q (q (w 0x51626f898880a7 0xacc5cb829302ee 0x14c21b8455168e 0x2d3c0398bcb08c6) (w 0xb840e1405395c6 0x10cc0dc80f1020a 0x2cc149850d094a 0x138c51b820f0906)) (q (w 0xf0c466883309ce 0x19423e836d0c8e 0x118c21b841d08b2 0x5cc22e80731796) (w 0x1e940298a530de6 0x7b211fcb4f15c6 0x8ac2b182db8a4e 0xc18489ff05be))))))) (q (q (q (q (q (q (w 0x3c40828b970386 0xb865a780731796 0x2754163865f1669 0x159c0ca84b30f52) (w 0x117423180730ac6 0x294c37981730026 0x2d3c57187a500a6 0x172c06342e3847e)) (q (w 0xc24185813b041e 0x51217bc003061a 0x5165e582b30406 0xc2c17b848703d9) (w 0x118c1718145061a 0x294c379817300e6 0x2d3c57187a500a6 0x116c22e823f05c2))) (q (q (w 0x121c26189d4828b 0x14c0a2829313ce 0x14e0398bcb08ba 0x283c1f081e71049) (w 0x13c22c864f0572 0x4c029856b0566 0xa4c2988ae3169e 0x1cc5e5845b1336)) (q (w 0x97c555404f883a 0x158423984b3023a 0x10dc02782f714c2 0x15ac40b8bcb08c6) (w 0x120c571845d00a6 0x1cc4cd80b300ce 0x5dc555404f88b6 0x12cc159818f04be)))) (q (q (q (w 0x13c2b1855f05ee 0x19c4cd84830166 0x15ac0398bcb08c6 0x2d3c22e845b00a6) (w 0x1324423404f95c6 0x1c2c1b7829314a6 0x21d446681390866 0x5dc23e86530c8e)) (q (w 0x118c159818f01ee 0x15ac40b80731796 0x19e5718b4f00a6 0x4e62438a0903d9) (w 0x51602784cd0329 0x1a5c23d8a130c45 0x19941d686470c5a 0xf8424182c704be))) (q (q (w 0x12cc0a28acd13aa 0x2cc14982f70ace 0xadc5e584630272 0x1174029856b0fae) (w 0x13c2a28ae30026 0x1dea0a2c06700e6 0x2cc09e83e100d6 0x279c385811d159a)) (q (w 0x10dc2ac8473032a 0x19c0a28a6108aa 0x4c5a78ae3009e 0x15ac3eb875f102e) (w 0x146c2318bcb00a6 0xb6c2b0404f80e6 0x27fc16f822b0742 0x23bc0e1882f0612))))) (q (q (q (q (w 0x191c1fc80f1020a 0xc23d82d9142a 0x4c1f0864f0566 0x2d3c57180731796) (w 0xb7c11582da80a7 0x2f2c07881050386 0x1cc2a28003169e 0x295423287c480cf)) (q (w 0x18440cb849f096e 0x20bc34b83570c46 0x5f431d88ad10ca 0xe9403389a30866) (w 0x12642ad8a610752 0xacc21b82b70a36 0x2f2c00983e10c9e 0x19e5a78ae300e6))) (q (q (w 0xbdc1d2845f0921 0xacc02980670ac2 0x2d3c57183e10c9e 0x1cc5e580130526) (w 0x4ea029c0b3086e 0x19e0da81af0366 0x1154032820f09f5 0x19c53083a508a6)) (q (w 0x128c0a68a0e823b 0x21d432383bb0902 0x414219863f119a 0x2b8c44082990386) (w 0x11820a2cb4f0026 0x536039804f0806 0x2b3402983e113f5 0x120c2738bf309da)))) (q (q (q (w 0x5340d2837d0436 0x2d2c0598293028a 0x10dc03980650026 0x2b8c5e5845308aa) (w 0xc340338a61074a 0x7aa032c11d0276 0x25f4157411d84f6 0xa4c4f482c6828b)) (q (w 0x70c04e8105090e 0x121c157414d80e6 0x27fc50883f90906 0x15845a784b3029a) (w 0x190a0a6c0730a8a 0x65625984d5058e 0x2f2c032830b0299 0x284404e4065886e))) (q (q (w 0x1943b1409d8a8a 0x7a42d1866c829b 0x45413983e3006e 0xb94133867b0902) (w 0x12cc0dd81c10ac2 0x219432382c7094a 0x18fc31d88cd0b62 0xadc2a780f90342)) (q (w 0x4c2a282b3086e 0x19455282930166 0x120c033814d15c6 0x51201bc073013a) (w 0x70c4ff8b8707f2 0x10dc04e8483006e 0x6c40a68aa50a8a 0x142201bc06700e6)))))) (q (q (q (q (q (w 0xf8403b8acd0896 0x5dc32785df07b2 0x10dc23084db169e 0x2b8c00980370566) (w 0x2a5414984010e5e 0x13c033806508b2 0x7945a7414580e6 0x2cc0a2808d029b)) (q (w 0x10dc5718459152a 0x1cc03280130566 0xacc21b814c828b 0x2cc0328ae30026) (w 0x1960398145168e 0x1cc1ce8b4700a5 0x9dc09d4053828a 0x14c566811d0a32))) (q (q (w 0xe741cb8065011a 0xde5e58037028a 0xe84159826704c1 0x2b32029cae30026) (w 0xf8c1f0816b05ba 0xdc5e58ae300a6 0x132416b40538026 0x309a032cbcb0526)) (q (w 0x5dc15941458966 0x2d3c0468003000a 0x194029414d95c6 0x2b3403f8240832f) (w 0x9d413b816b0776 0x2e920ddcae3169e 0x94c0dc83d71732 0x4ec10781bb04a2)))) (q (q (q (w 0x4140a68197061a 0x2d3c00983a11796 0xb942af854500ca 0x53601b80730ace) (w 0x5340e1830900a5 0x14e03280370ace 0x274272820f0275 0x198415982c70006)) (q (w 0x21b4314864f09da 0x134c566882f07c2 0x19402984b3099a 0x4c1d080731796) (w 0x10ca029cae3169e 0xacc4f180f70882 0x217424f83090cca 0x36c05982cf0966))) (q (q (w 0x121c29885630abe 0x1cbc2a184290906 0x2d3c571805306da 0x2f2c03383a508be) (w 0x14e039804f006e 0x130c200819506d9 0x2b342308865099e 0x193c21983e10c76)) (q (w 0x19c0098b4f01ee 0x13c5e5844100a6 0x1961598ae300e6 0xf8406dc64f169d) (w 0x1942668acd0026 0x1961598bcb15c6 0xf8c56681e702d5 0x2d3c2a2864f07c2))))) (q (q (q (q (w 0xdc5e5855f0026 0x13dc088414d80e6 0xf8456685130abe 0xdc033807307b2) (w 0x1940a680db0026 0x1961598bcb15c6 0xa4c243809d0271 0xdc5e5806500cf)) (q (w 0x2f2a032c05300e6 0x14c039803700ce 0x19d4163802680cf 0xf5431488ef0cc2) (w 0x12cc28383e100ee 0xc340418567159a 0x19c029803700e6 0x2b8c00980650006))) (q (q (w 0x19e04e81ec804f 0xbdc2b1852508c1 0x1940138067090e 0x13c039803700a6) (w 0x19ec46d89f4804f 0x13e13d8540806f 0x14e13a827915d9 0x222439487651641)) (q (w 0x14c11e872d0ad2 0xaec51340658626 0x9c2032ca9300ca 0xd1201dc0910076) (w 0x253437c40679656 0x1dc045846681b7 0x136222804c8223 0xd4a0a6c1cb0af5)))) (q (q (q (w 0x1444272419597ba 0x2d020cbc5150a2e 0x1b0c198821f00da 0x1f9c0b6863d0dca) (w 0x58c07880410fee 0x1eb425e8077027a 0x18e45e5416d8e12 0x1eb409e816d0f2a)) (q (w 0x3164046416d8e12 0x1c243d684bd02da 0x22ec136843082db 0x15e401c41bb919a) (w 0x31c0014039979e 0x1fc15485c08383 0x10520f3c4a307c6 0x46c3da41e98716))) (q (q (w 0x5960b285c1115a 0x24434280030da5 0x1dc0b283e30d5e 0x1ecc3de87b50e2e) (w 0xac0168af90736 0xe8c3ae89f482cb 0x103a01ec625007a 0x18a446389f5004e)) (q (w 0x50401e83db0236 0x1e044bd879914ce 0x1cec3d887b90262 0xc5b286ae807b) (w 0x1f0c36981e7004e 0x7ae21f84410856 0x1abc1f181530235 0x177c36980030122)))))))) (q (q (q (q (q (q (w 0x1dc0b2803d03d6 0x1ed438b8029002a 0x2be41cd87b30f7a 0x563db802b005a) (w 0xeec09780910005 0x22345134015802a 0x1abc001808f0053 0x46c4c483e30da6)) (q (w 0x17042dd88ad0c8e 0xb63db801500ee 0x59c3c080f1021d 0x11b4016403d8a42) (w 0x2b443cc803d0f8a 0x1c5c03b86f5003a 0x1aba0a9c7b30f6e 0xf8c16584b303ba))) (q (q (w 0x119408d813307b2 0x17040168aef115a 0xf43e283410686 0x146c03b8799059a) (w 0x1edc00a87b10f72 0x2b4424d839b0f66 0x24b2016c1530e2e 0x4bc001808f0052)) (q (w 0xb600a802d0776 0x100c29a82a31259 0x1ef424389490e7a 0x563da8015005a) (w 0x189a016c43f085d 0xcb408b403d84ca 0x75c5ec4117869e 0x183c61d4133958a)))) (q (q (q (w 0x2c9a0a9c63f119a 0x2d5c56441658422 0x6443ff41dd8352 0x59610c81648323) (w 0x1fd20f5c43f15c9 0xc844144203820a 0x222c2b98828847f 0xbf4227823f0d4e)) (q (w 0x94e3e086e30306 0x1f943fa853b0e51 0x15ba12fc7c10ef2 0x21d412f42618b26) (w 0x1f040c1847d0ca6 0x97c1c987f484bf 0x15e4414425f8dc6 0x15d4112826084cb))) (q (q (w 0x6e41328371026e 0xb9417c82f50002 0xc4c0c1880d0eae 0x1de43e08263004e) (w 0x65441441378fca 0xf843bc87c104c6 0x1f943e08183026e 0x6e401289a0826f)) (q (w 0x130c24084af07b2 0x177c40d864706de 0x14ec04581e50b76 0x1fd4394844101ee) (w 0x1de43f281371042 0x20a2012c7c10306 0x2c404582730072 0x1d5c39487e50fea))))) (q (q (q (q (w 0x60c3bc880d0fa6 0x1f0437180250f26 0x200c129882704be 0x10fc21940258006) (w 0x914285403986ee 0x2a4c3d541378cea 0x6561a887c08307 0x1eaa112c2f305a5)) (q (w 0xc2c60141438286 0x2bfc4d48560848b 0x96c0ca42538432 0x6262228188832b) (w 0x9a12fc30905bd 0x80c3c942618626 0x50a101c0250846 0x2082132c0250432))) (q (q (w 0xe8403b8197109a 0x247c4aa82350472 0x9410883270912 0x4d40108c7684cf) (w 0xcb4012880f032a 0x209c2778562832b 0x29c21b843f0982 0x29e01283e10cf6)) (q (w 0x29c41081951525 0x1302053c7e5004a 0x6560128aff1602 0x159c088850f1041) (w 0xe8421b862b06e6 0x13ac02e88271392 0x206c244803906ee 0x191c1338195014e)))) (q (q (q (w 0x16ec46388ad0c0a 0x58c3f285bf0b82 0x9421182030f26 0x50c3fa82651006) (w 0xc6c51387aa80bb 0x1e4c45882d5051a 0x80c0b384230b7e 0x95412880770372)) (q (w 0x200c111805d004a 0xc6461a8826814f 0x86430287ab004e 0x59c59485bb0f26) (w 0x1740128077049a 0x209a0a1c8030446 0x9c18c831b0556 0x108c61e87930f56))) (q (q (w 0x1f040538143004a 0x80c401822300ba 0x50e1828158814f 0x104a0acc92b00e5) (w 0x95c03b899d0636 0x56426081f51602 0xb9410181430f26 0x88c02e8025014e)) (q (w 0x10e431040a79006 0x120402483b30746 0x191c05183d308fe 0x17042dd85a7115a) (w 0x1261f1807f0946 0x191c1a8813708fd 0x129c24440a38c0a 0x1cc0b282530cde)))))) (q (q (q (w 0x200c012843f104e 0xaec54941378fea 0x4fc3d58143944e 0x16ec0b38077026e) (w 0x208426083e10146 0x1b043e0827d04f2 0x1fd43f282730092 0x1f4c21182030f26)) (q (w 0x174012823d101a 0x28e12d88030446 0xc640c140a7814e 0x1ca09bc32d004a) (w 0x1f0209fc0250286 0x2a4c3d5831b006a 0x9421187930fea 0x1b8c401822300ba))) (w 0x88c02e8137014e 0x359006 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121499123901980838),(1,1425561),(2,23879015370789649801011222),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1523790),(10,16308625472),(13,1491030),(14,1277985),(15,16107307089),(16,68915745429563624255717533),(18,16241770610),(19,2039994),(20,1094477525533409414),(22,12618117935304398225478),(23,68915671629080378624761991),(25,1121528810715816081),(26,1089974475460329503),(27,279805582297415733729571758112),(28,103367622153040725921095702),(29,435807790716356108556700885127),(30,45943645779875041280000025),(31,1085494518957334697),(32,824254950418858126),(33,12483272768),(34,1121499123834839179),(35,828762946549137542),(36,1115169303941853424003573006922459490057109521),(38,1020135437826175645975857856537),(39,1085468677548400809),(40,1121528813870252205),(41,810745251450986526),(42,15054083459546891345990),(43,12986944724889504055321),(45,1103507265045233832),(48,102266796138550),(50,102816082436126),(51,9187564030578843312158),(52,1080966727188471920),(53,155185875094005305429377127046687840534551),(54,1094475326912929942),(55,1121523866068074665),(56,239478555724302879372056982676053456799775627191435274),(57,1982650),(62,136351656296505),(64,113643491624268673533354039),(65,1121528812863299737),(67,9003105606937009897652),(70,1425454),(74,1062946275592904734),(75,9150670557827942441133),(76,1121529912375025817),(77,7870367244415686452791706793541649),(78,136905506963637),(79,1116992773347090489),(80,9187564043223696793773),(81,1089968428146376735),(82,1026919682966642856),(83,1089965678092238879),(84,136351656902713),(85,133605830910133),(86,65288783350142316842197135),(87,132504909906065),(88,12215058455),(89,15436562534),(90,10201489432),(91,98967590600819),(92,1121528813870317752),(93,131954952716429),(94,130304678682797),(95,9187500967539139477657),(96,72846193135295276053045387),(97,13577853039091116417041),(98,34154552728566677006180377),(99,8486322025807343861928),(100,708186330525489717430808944659),(101,6957173539756478022558477596229657),(102,1121528813869990061),(103,16107044897),(104,68623707732133345900019043124610875426),(106,2028471242300489109506482273075206),(107,10470162465),(108,534854176828936409132123234440),(109,85767141957691),(113,14765604947),(117,12322933991431280402446),(118,10551893420373096783894),(121,19647258430245742634549270),(125,1982528),(128,8322490457),(131,133605830926517),(135,133603213631638),(136,792726998207422479),(139,11806758416042317692960),(140,1116978477548183583),(141,12322888959833724805134),(142,1121528812326477993),(143,4612122915974116999197),(144,9150611980242568675442),(145,942176),(146,12987052816778924843040),(147,8412544060560386654376),(148,131951596798041),(149,136351925117048),(150,1040455771018879149),(151,1245217),(152,26297162157928485549760526),(153,9150666051479267565703),(154,1085494515534741673),(156,9187573050424897913012),(157,102266662387880),(159,16241827954),(161,12550840495),(162,1612416770911297606),(163,111611772813446),(164,83569393541151),(165,83569393803297),(166,9150666051479267565737),(167,824254950418817166),(168,1085470326278725774),(169,849264650346164774728439889952),(170,2398324453952106733582),(171,10589273367651230875680),(174,842273747377660042),(176,279803768576604364068803043350),(178,131956563468463),(180,255042247670909137507758366745),(181,12483428368),(182,86447346525261846580297759),(183,1080990361923018823),(184,2398324455051618361358),(191,1116978477548707933),(192,9187564043223495475352),(194,936843839980666992),(196,12618117929805699014681),(198,1026919682631098536),(199,83571206004825),(200,1035911484024758359),(201,16644522104),(203,8892393620045468917930),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,12618009843414642122777),(209,113643491678320666228826199),(210,92918531571846),(211,131951194357894),(212,1026919682631073959),(219,136355885326525),(221,1022573837773095336522956595222),(222,824258249356419210),(224,8486322025807008301209),(225,12483739702),(226,96218878623889),(228,34155069282443883503075345),(230,1121499123834757255),(236,8892357563211104788655),(237,1085495067505189009),(238,75264524642111064458494120),(239,23878019120503932116525078),(240,1035927981128999046),(242,255044967790932804961032200217),(243,255044967754003262176997064721),(244,136128400686889749762659555718424179056646),(245,106390084357094681826557981),(246,124258371403944),(247,8486186889224776966176),(248,1094490718129545350),(251,1040432681274720409),(254,1121528813937164464),(257,133048557625367),(258,702645111263797276),(260,9150670557827942449320),(261,1121528812057993369),(262,601694174053664785228046057536),(264,124257364730029),(266,1121528812326428817),(267,3579082724898160984081),(271,96218878451854),(273,1089933788496273439),(274,11437526291493953937430),(275,3189124992620875076991142087282901426303549446),(276,95662813470735),(277,824254950418882710),(278,1121528813870055600),(280,1121528812594897041),(281,36574286124867380379582496),(285,8744747586222053105812),(287,599199553226443927537708367904),(288,279803768244540444497489870862),(289,53501129086278171204247574),(290,9187523509178923917465),(291,136351656124446),(292,96218407903247),(293,842269349196734606),(297,1121523863114916015),(303,1121496924475826326),(304,2039867),(308,123616834470152191827386402),(309,1080988167128301710),(311,1080943079768596510),(313,3579060206902842753046),(319,100949106403997718168084494),(320,8486322025807343886504),(321,9866182799),(322,136355885293748),(323,614061784984482822801965973534),(324,126449676247070),(327,96718677800160054364004384),(328,96218878451851),(329,126456320155719),(331,102264246001680),(332,96218610016391),(333,1094477526070583465),(334,131948911910927),(338,86441775126610894857117713),(339,134156727574675),(344,102816082632846),(345,12483493912),(347,1523813),(350,86441406191725022686732313),(351,100949475365900790123339790),(354,22951780374),(357,131947905556544),(372,16644243545),(376,1026919683100868776),(381,8523422707025748263080),(394,136351924822074),(395,16107069552),(399,16241868830),(400,37783396393906147640672288),(407,136355683713113),(412,96768768483467),(415,1000285777286411089550051131417),(422,73450729886136376067539078),(431,34155733468823776454246414),(440,19647258394225192691089440),(445,16241868864),(446,15168037003),(447,8892267491217818918942),(449,73450729886136926427553966),(451,102816619511955),(452,12483190862),(455,1085468127255675049),(458,96768768655499),(460,1117025214175502509),(461,15435620416),(469,85768417288256),(472,12550774941),(477,1179681),(480,6641602578036832870431),(500,1085463728604979342),(501,16926990787607296603275286),(502,1085494517279613073),(504,131947905556510),(506,8966144543904526360744),(511,1040428282691068039),(515,12359755408787904864270),(520,86441110935733452277014553),(525,1049434931854647462),(528,121509793718447),(529,133053189316722),(534,195611453197918226425913270294),(541,15503081502),(547,195611453197918226425913270297),(550,96722588789153246367678496),(567,307039356319737415769300418588),(578,100616656593031),(580,16242229475),(582,15369650290),(593,10551893412126692392977),(596,127558852821201),(608,1089970077414260850),(618,1080992019110232232),(619,10201784459),(620,9150666051479267508390),(632,1094477526070108243),(633,1121496924475957398),(634,12281446447),(642,8412526041763293757582),(643,128104850071694),(644,8892357563210836279438),(646,9187505471138766872729),(655,1121530462198112440),(656,10551929453568162258958),(668,16644980856),(671,2398324453952576544793),(677,1121496924341788841),(678,136355885252788),(680,12618117929806504124441),(701,9150666051479267565734),(702,130873119857243647092449305),(703,124257498947757),(704,9187523493234663153830),(705,14351864145614343323654),(708,163425615864559321056148537350),(710,2312442300355490579888528234397714),(712,15089733908562725388294),(713,15089887040847405711394),(714,26296202859679909463449614),(716,3514655),(718,571996609764109550677930729494),(725,15839084683),(727,3514649),(728,3547417),(733,3383583),(737,9187573042176412975271),(741,13557440685),(751,26599578080260235488075790),(753,26599578134329822517215302),(764,3547447),(769,80273610948675),(775,3547457),(782,15052993570294320398402),(790,3514703),(795,1121530463808970968),(801,16175087821),(802,80273610948638),(807,3579060207452397232153),(811,1080944184179867760),(813,8296213655892576140887563882962958),(823,102816082608270),(824,16443203765),(828,3579064710499651502097),(829,12987016787981637378080),(869,684627416971264024),(878,810742502202212376),(904,134702188167317),(926,80273610948672),(929,80273610948686),(931,98967590600790),(936,124809335423147),(937,55012581810496695578968118),(944,98967590600828),(945,14564303000),(946,133603213525139),(953,1089973926376063122),(955,12987052816778589241376),(958,36574286156395326617550880),(1021,106394622413788640529014816),(1028,1035926881885814886),(1047,12322934001327489499206),(1050,2629919),(1052,103366643802251),(1056,3449209),(1059,133606233923782),(1061,1121523315305160857),(1063,36574286124865180886564896),(1064,12986944725439260139551),(1067,1589788262728384526),(1068,1117026313418776754),(1074,3481959),(1081,15200554014284338954257),(1082,3547423),(1088,828762948495417479),(1093,4464548965583463874585),(1094,1094477525801844870),(1097,34155991763778151360233489),(1099,132502896615563),(1100,10551974489564368805902),(1101,29319661219450040407744537),(1102,9187564043226314105007),(1104,19647258394216945615552526),(1107,3514721),(1110,3481935),(1112,3449143),(1113,1292586425543950368),(1114,80273610948732),(1117,3383607),(1121,1544765462205054998),(1123,3449175),(1124,2810143),(1125,1292581477405999126),(1126,3383639),(1128,1292563332980850710),(1129,1044962120432017583),(1131,1040432131183337622),(1133,2892119),(1134,136351656443961),(1141,133606502359210),(1143,3383631),(1146,1121524408642306150),(1147,2744607),(1150,1040432130981970062),(1151,12282388510),(1158,842269899086766219),(1161,1035930179346415643),(1163,842274297670213779),(1164,132505715417264),(1165,3481969),(1167,13557538989),(1171,136351858475181),(1173,12550873269),(1178,1693488165703065656),(1180,68177841561655),(1186,13872496542762075086873),(1191,62127641862161),(1192,1035927976296177703),(1193,19647258430258388293386262),(1194,103915594293390),(1197,11437373169657520209951),(1204,13872496542762007986201),(1205,299610809352780439751368302624),(1215,133603213631658),(1218,12987016787981636993041),(1223,75264635322574957228515506),(1225,26599578134303431016529942),(1226,1292586425544015904),(1228,1094498968359362743),(1229,134156727935186),(1231,11806479192865420607517),(1232,1121528813870252208),(1233,29319698144468883111936022),(1236,134702725243050),(1237,1292586425275514912),(1238,29319698112917294823981070),(1240,10551803340134145040406),(1248,26599578134303431016497166),(1249,29319698112917294823981078),(1251,26599578080260235488083990),(1252,26599578080272879938953242),(1253,7453250304036706566283),(1254,133603213631627),(1261,710650428004830577800832614425),(1262,1117026313418735794),(1265,3514711),(1272,7748434238013615292563),(1274,12618036865563303231567),(1279,1121529911972389045),(1284,1121523315976634537),(1287,79173159493713),(1288,1121529913046130869),(1299,12550815919),(1301,133606166577322),(1302,1116958680366063631),(1303,11806353092076122865689),(1305,132506990485680),(1306,9150679562278284198098),(1307,133606502359242),(1308,1504253408134668358),(1309,8296332496021207130562548075782162),(1320,1094477526137757862),(1321,125359158263965),(1328,1121521666105114777),(1333,1121529912375042229),(1334,102816619602077),(1335,1121523865061089449),(1339,132506721845329),(1342,126452159406151),(1343,133605830877331),(1344,133603280773303),(1346,15054047413157149401158),(1347,12550840490),(1349,1121529911972421813),(1353,12617998511),(1356,12654903332112488210463),(1358,133603280773267),(1362,1094501718346637516),(1363,1121529913046163637),(1364,1040428282691272873),(1369,98416425255046),(1371,1040432681274695830),(1372,801709458920579133),(1374,131957301944492),(1376,1044962119425318983),(1379,102265051004955),(1382,16107651184),(1386,9664061455),(1389,12617969311018801094687),(1390,1117019159747502185),(1391,1080966175620202523),(1393,1523808),(1394,12987070831177165439005),(1395,8412526042313250930856),(1398,98967590600734),(1399,98967590600768),(1400,824256600088977543),(1401,12550815917),(1403,127008760971398),(1404,133606166544550),(1406,133606233923750),(1408,101716571013289),(1412,102816082665614),(1418,15504023778),(1420,102816753770665),(1422,1040455770549117063),(1425,788223404620783751),(1426,1040432681274704047),(1427,131956563345578),(1430,95119232442398),(1431,132506319184045),(1440,1116991675178483832),(1444,96768768712870),(1447,1523742),(1448,1085495068780265643),(1451,124806650757288),(1452,8412557571359201657000),(1459,1094477526137757831),(1460,102815746203699),(1463,136903225057464),(1468,1040432681274720431),(1475,1121521114201645228),(1478,98967590600782),(1479,1035927975088218151),(1482,98967590600800),(1486,279803768724178316658479456278),(1488,12322780866295170981919),(1490,11437373169657520111647),(1495,11806208974138932191257),(1498,23878056036510077672480790),(1503,6442901527),(1507,1099011913835569335),(1509,1523798),(1511,122408351372412926619615298),(1514,123315045737123898500644930),(1517,102816284008587),(1527,1121530463808970936),(1529,16174915754),(1536,10588723865274101784601),(1550,133606166282374),(1552,1121498024323154006),(1553,129755929501869),(1562,11806461178467179749408),(1566,102816149790862),(1568,11806758476516061282336),(1572,12987156414414096891936),(1584,842269349196734603),(1585,51683312953622706023219214),(1593,15168135341),(1594,188022327369750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254c013828d144d 0x152c3c980f505da 0x1b8c4018223004a 0x4fc26080a3014e) (w 0xbf4227823e80bb 0x88c02e88271116 0xcb405386e31006 0x1ca01ac7c1006a)) (q (w 0x904410405d9526 0x31c1d087e5032e 0x88c2118203123e 0x8bc11a81ab1006) (w 0xd44aa80770472 0x1740124035804a 0x131c5a84025806a 0x9ec01ac03f026a))) (q (q (w 0x960128728807f 0x3ea02ec4270475 0x135a051ca27053e 0x235c2e58aef0602) (w 0x2de458081d504a2 0x17e39e88fd00be 0x29e00682750125 0x2bbc161853106f5)) (q (w 0x2c0402f80e1014e 0x28c0ea88fd04a2 0x49202fc8d716f2 0x118c3db812f10ae) (w 0x2e1c27087c308c2 0x83c0788b7915ee 0x42407081d50f6a 0x17c10d87170e7a)))) (q (q (q (w 0xdea053c07711ae 0x7ec0c682c31336 0x1cf407080a704ae 0x1eec02f820f0436) (w 0x2de446b80a303aa 0xc457c837a80bf 0x28c0ea88d700be 0x2c74100820c8063)) (q (w 0x17e0ea8b2504a2 0x294577823711d5 0x121c14a805f03fe 0xc40ea87bb15fa) (w 0xc63b380a306f6 0x2de4592829503b1 0x4bc220816080bf 0x28e38b86d30f6e))) (q (q (w 0x2a92052c22702c5 0x92053c4870c86 0x3ee1b780e195f2 0x1b4c09ac14b0db5) (w 0x1aac03f8784826f 0x52e51686c2827f 0x5661bb83e31345 0x9202dc49900b5)) (q (w 0x1fc15f41838a6a 0x65e08287f6832b 0x1b0c3e188230392 0x964128808f03b2) (w 0xc9c196832b0fce 0x1e544098a870e56 0x234425141c992fe 0xa343f38179032e))))) (q (q (q (q (w 0x6e43ca872b0656 0x7840f9890d0d86 0x1f0c0e4897f000e 0x72612d8250800f) (w 0x2282015c02b1879 0x93c0e48077032e 0xcb44bf87950056 0x14843fb402b864e)) (q (w 0x181459185bb0296 0x96c11a83511682 0x1e54395832d0056 0xae4bf8a87064e) (w 0xd0c3618b231681 0x1f0c015811902f2 0x22343958327150e 0x1e29c832b000e))) (q (q (w 0x86400384870a71 0x8645438b410422 0x7fc57e85388057 0xac0038aa90396) (w 0x1d9401240078432 0x1424165806a8057 0x3dc02086d300da 0x1ec439d851b01e2)) (q (w 0x1063d987b50f76 0x1abc16581510f31 0x271c0f389a3027a 0x1ecc1cd80150082) (w 0x1c5c3db87b50dea 0xc43de808d003a 0x87c0c5404189ea 0xe7c00a8aef01b2)))) (q (q (q (w 0x159c2a1836d09a6 0x1b4c53583090ac6 0x10dc21f84410f86 0x1eec27a808d0082) (w 0x59206cc7b70f6a 0x121c425821103ba 0x1eec0f387bd004e 0x2643da8781020a)) (q (w 0xc3428385668233 0x464357821f15de 0x46604c80150f66 0x11043e186d30006) (w 0x743db8437087e 0x54638b87b501b2 0x271c1b788470735 0x141c1588799027a))) (q (q (w 0x96c02441798f6a 0x87c4e182550d5e 0x142457782cb041e 0x1ecc3dd87b90f62) (w 0x4f40a187988093 0x266c2a3836c8317 0xe6c16583f907da 0x271c4e189930d5e)) (q (w 0x5e4024818b0cf2 0x1ecc13980150f76 0xeac23e41978f6a 0x23407685bb0c8e) (w 0x4140a887b3032e 0x743db80d90f02 0x3663da86f50e2e 0x79427b8a370f79)))))) (q (q (q (q (q (w 0xc0b086d30f7e 0x1edc3da8717011a 0x9f405741518f66 0x19e44e186af0596) (w 0x5440bc80490316 0x541d287b304e6 0x1bd40208781020a 0x1c5c3db80d90f6a)) (q (w 0x142426a4041803a 0x4e418485670a0e 0x1eec00a83a50232 0x1b4c001809906c2) (w 0x10dc21f84410f86 0x1c5c00e87b70082 0x14a020c0d90f6a 0x12613a82790782))) (q (q (w 0x14e13c82750a09 0x1a442a884f112d1 0x9414f857d0c7e 0x4661a08b5681b3) (w 0x54651a85471335 0x13a0bcc2771691 0x22cc251418b860a 0x23c4e5419787c6)) (q (w 0x276243809c8393 0x920f0c2950049 0x14bc01241e58a8a 0x7d6296802483e7) (w 0x920ffc5310049 0x22340124203890e 0x88e2008024841b 0x92113c4030049)))) (q (q (q (w 0x150c012422f853e 0x8e61508024846f 0x122211dc5c30049 0x2664012423f8a36) (w 0x9364e680248483 0x92127c9ff0049 0x2a9c012425594d6 0x99654e802484b3)) (q (w 0x92133c8590049 0xe0c012426d93ba 0x9ce5b3802484e3 0x9214aca510049) (w 0x2a2c012429f978e 0xa8e50880248543 0x92154ca2b0049 0x41c0124087810e))) (q (q (w 0x1ce28d8072820f 0x92155c34d0049 0x146c18f42af94fe 0xafe28d832e8577) (w 0x92163ca810049 0x25fc01242cb87ea 0x2ae0558024859b 0x92167cafd0049)) (q (w 0x146c3b9410f821e 0x7c60f8802485af 0x9209cc1390049 0xa6c01242a7854e) (w 0x5600a80248537 0x92014c0290049 0x3074012405f80be 0x29e053802485b3))))) (q (q (q (q (w 0x9204cc0990049 0x104012406d80da 0x5460a880248083 0x26aa012c09d0049) (w 0x59204ec2bd0882 0x3740c142db8406 0x109c164871101de 0x34420689f481bb)) (q (w 0x2092077c8cd07c2 0xf6450788f503b6 0xb762498b148593 0x2e431b82c303b9) (w 0xbea0eec27b04ee 0xb741838303170e 0x6bc0da80b68587 0x117c0f641b38366))) (q (q (w 0x6bc24981b3091a 0x40441541af836a 0x6d654c84308367 0x82202cc0590175) (w 0x6bc1b640bb89f2 0x460d7801085bb 0x2a007c1af001d 0x6bc529400b835e)) (q (w 0xb8e0d78a6085c3 0x2b9a178c1af05e1 0x6bc5ac42f5835e 0xbe0d7802e85ef) (w 0x4820c6c1af0319 0x6bc0934121835e 0x3060d780c0824f 0x1422165c1af0595)))) (q (q (q (w 0x6bc28642f9835e 0xbfe0d7850485f7 0x6a2010c1af0041 0x6bc0ec41a9835e) (w 0x9160d7824483b3 0x542029c1af00a5 0x6bc02f4151835e 0x29e0d780a680bf)) (q (w 0x8920d7c1af03b9 0xbb422341dd81f2 0x1f6c3db871f12a2 0x89609787890db6) (w 0xebc08981e90229 0xc0c017800083d3 0x414162402f8362 0x5f43d843018f92))) (q (q (w 0xa9447b83d0860b 0xd5c1aa807f07c6 0x860108a92854b 0x2ebc30288cd0589) (w 0xccc3eb430b81ea 0xd4010879b0616 0x1f1c15286b104fa 0x23bc1e840218f62)) (q (w 0x1ac4302807f07c6 0xd5412d827d06a2 0x4c43e4403586ae 0x56a152c35906aa) (w 0xfb430180e705c2 0x1ac410d81d7030e 0x1dc03f811104ae 0x1f1c1998035054a))))))) (q (q (q (q (q (q (w 0x8436a87b1060a 0x2a4c3cd40218fae 0x8b43ea40218042 0x183c160827d186a) (w 0x1fc31f82f90d62 0x4140988c7500ee 0x8419687c9007e 0xd641aa83050f62)) (q (w 0x1e6a010c7cb0f8e 0x21d413e89b1187a 0x1dc03f863f0d62 0xd54082813118ea) (w 0x1bdc0b987c906b2 0x863e587c70042 0x22c5d084070da9 0x1f1c01087690006))) (q (q (w 0x861ab83550f96 0x1f5a01ac56b0fad 0x8438c40e78ad2 0x12cc0ed86b08043) (w 0xf3c24f807f07b2 0x18ec456886507ae 0xd5c1aa8105058a 0x843e787c906b6)) (q (w 0xd601a879a82b7 0x12940dc80770cde 0x18ec456886507ae 0x5ce1ad835706aa) (w 0x56e3e3815b0e31 0x1c620ebc0270fa9 0xd5c1aa87c71742 0xd6c25286650c5a)))) (q (q (q (w 0x56c3b481bf06aa 0x4c2010c0210f9e 0x1f243e3812f0116 0x1c641ac83550006) (w 0xd5401641318ed2 0x20bc3e5402d86b2 0x1f441ab83550c5a 0x1c620adc7c70042)) (q (w 0xf5c31488c70602 0x4c41ab866f00ee 0x12940dc80350f8e 0xd541ad815b0cca) (w 0xb6c01a415b8f9e 0x56c07381310042 0x1f54078825e8043 0x110421f82c50daa))) (q (q (w 0xf8431485e3118e 0xd641ab8355105e 0x1f1c3e480210f06 0x1f2c0108783045e) (w 0x178c21f81d6806b 0xd641ab835507c2 0x1f243e580350f8e 0x236c09240358fa2)) (q (w 0x13e46114131805a 0x13ac1c78b5682b7 0x9ec2a541d782b6 0x1e0c0ad81d7031a) (w 0x3dc00241d78042 0xd543b480030daa 0x27d2002c7c706ae 0x9421b87cf02e6))))) (q (q (q (q (w 0x843c1835904aa 0x80c44e40258f92 0x220411c860283b7 0x3c436a830904be) (w 0x5cc21782c50882 0x76c0eb87cf074e 0x1f1c1ac8355004a 0x1e0c3d8817d000a)) (q (w 0x1c6401a87cb0042 0x54c3eb40258f92 0xb4098843f0f62 0x1f3c0b987c68263) (w 0xd409882e500be 0x1c643e4802d02fa 0x843c187b10f96 0x1c640be87c9000a))) (q (q (w 0x1f52002c7cb0f62 0x160738005004a 0x21d41a9824902cd 0x14743be40218c1e) (w 0x961f084b5006e 0x96c3de81810f7d 0x5a405182e50152 0x1ed42168bb50882)) (q (w 0x3d409787b70f66 0x23427a87810da6 0x2a1c029402d8372 0xb2a01ac0770222) (w 0x73400540378232 0x1a603487a880bf 0x1f12051c54905b9 0x86416b40e782fa)))) (q (q (q (w 0x5d460084108223 0x4645b481708233 0x19bc11441198116 0x1dc32281990e86) (w 0x2c2454382fe8263 0xa020b8c2190562 0x132c16741738356 0x1be101806e82eb)) (q (w 0x16042574181899e 0x7362658307039e 0x159a0e7c2031411 0x2c6410c823b0836) (w 0x141c25741d78356 0x1484219807706de 0x194c3238875119a 0x9b20edc1050396))) (q (q (w 0x24d40f942298406 0xa340dc8203059e 0x22c442082d105a6 0xbe017805e83e7) (w 0x5cc11a8a93004d 0x24a116c00300bf 0xbd40078b2704fa 0x86417f8b570016)) (q (w 0x8b4013800f83ae 0x8b621b80030132 0x7fa0c8c1910fe1 0x8fc11c82dd046e) (w 0x74c0cc82091466 0x9dc1d2845f03aa 0x225c0ad8b2f02f2 0x9aa0adc4f90356)))))) (q (q (q (q (q (w 0x7d40c1805b041e 0x13640498199044e 0x16e101813306fa 0x2074489843f1359) (w 0x191c3bb816c8127 0x5b631788ef10ea 0x271a049c11b0125 0x10fc1bb813d00d6)) (q (w 0x1af435686a50d42 0x14049807f0296 0x12d44a788928297 0x1acc3f387e3087e) (w 0x2f2c0b6814b0fc2 0x5620a5c01f01ae 0x1a8c21f81d380d6 0x1c9438d872b0e1a))) (q (q (w 0x7c06b8bcb0296 0x53402d414b800a 0x2b8c001814b0406 0x24c03f82968297) (w 0x1afa0a6c2bb0712 0xc20facadf0cf2 0xdbc03088d30186 0xa5c03f80eb0a42)) (q (w 0x193443a891b03ea 0xafc11e84810ca6 0x35c00f814d0576 0x36c04d40619796) (w 0x183c2c187850062 0x1ec03c810501fa 0x26144d689c30ca6 0x1acc3f387e3087e)))) (q (q (q (w 0x1f743a0879d158e 0xaec0b6814d00c2 0xc11e80d71796 0x52c002801f15c6) (w 0x4f40bf82168063 0x1eb439587090d86 0x754070406195c6 0xf54039836f0386)) (q (w 0x194c43a85210126 0x10fc240864711de 0x1cc03f816a80e7 0x10ec0e9872480e7) (w 0x1cc15d870d0d46 0xc06b8005087e 0x1865e5806115c6 0x2b8c03083e302d5))) (q (q (w 0x56c0368b8c80c3 0x4143c2822b0712 0x1c6c0018bcb01e2 0x16ec32387fa80e7) (w 0xc406b807302c6 0x2b8c0308ac70e36 0x18601380319796 0xc1c53781f90001)) (q (w 0x92c0a7818c80e7 0x1dc045808d006a 0x1ee03b817080f3 0x89c0c140938a42) (w 0x5d40e88657041a 0x84c1018259031a 0x5c204dc027043a 0x177a061c1110506))))) (q (q (q (q (w 0xc14e86e10252 0x26c513816f011a 0x33c01587270fe6 0x26e004800d041a) (w 0x26c067c1b70ea1 0x60c015826503fe 0x89c0068009041a 0x1482004c317159a)) (q (w 0x1642006cc35106a 0x14237409b800a 0x36e002861c81af 0x2f3a070c0051475) (w 0x145ea40eb800a 0x52e00285888223 0x3420a6c0050cb5 0x1403840d1800a))) (q (q (w 0x1ae002806a80e3 0x3ba052c0050149 0x140f440ef800a 0x53e0bd8196800b) (w 0x4ea04ec1770139 0x8ac1ec83e1030a 0x56e078806b00da 0xc409e856d138e)) (q (w 0x201c396875f0e16 0xc600183131796 0xc4c2b6875f02b5 0x3040de8120827b) (w 0xf845668185009e 0x201c09e89a307b2 0xc4c2b680031796 0x283c0358158809f)))) (q (q (q (w 0x1d7c2b6804f0d8a 0x201c1898bcb0fd2 0xbf408086e70062 0x1fa417287c50a9e) (w 0x23341e684328063 0x20ac4ed804d02ce 0x9c026c3d901ee 0x5f43f483e1104a)) (q (w 0x2f2c373818f0f8a 0xbf4013882a809f 0x183c43a85b100e2 0x21444e186530282) (w 0x1b9c0c780f7009e 0xc4c5e5875f102a 0x2f6a027c7c502fa 0x448b8199008a))) (q (q (w 0x11600183091102 0x11602282610f5d 0x23d44d08243095d 0xf641b78377104a) (w 0x2742ef816103de 0x22c373818f02ee 0x414403808d0006 0x1ae3fc872d0f2e)) (q (w 0x76c038c2530ec1 0x23d416480a100ae 0x30624d80e7104a 0x194c080c8750125) (w 0x39c3f480c10cf6 0x29f403d85de8183 0x1b9c0c780c10243 0x30639680e70ff2)))))))) (q (q (q (q (q (q (q (w 0x41421981010c7d 0x9f404180c68203 0x8b411f81650432 0x79c3628101086e) (w 0x1fa4073881f14fa 0x2da063c797020a 0x158c25389a9038a 0x1f1462082e50ace)) (q (w 0x181406182191096 0x59404982db0b76 0x1e5c03580e70182 0x1fa440387f90e5a) (w 0x130c0508070816f 0x1ac060884b016e 0x1c640387970fd2 0x191c05bc67b1049))) (q (q (w 0x24c10c85bb17e6 0x201c3f4872d0ff2 0x31c038843705c6 0x9c03580e70182) (w 0x1fa439687f90f2e 0x194c05b406b900e 0xb9416180210142 0x1f143f481d50002)) (q (w 0x1c63fc80f70242 0xb0c3b0867117dd 0x20940f781cd00a2 0x23404e816107b2) (w 0x13c07b87af00e2 0x1140a486e7031e 0x1fa439687f900d6 0x1344124045900e)))) (q (q (q (w 0x1b9c07b809d02c2 0x6cc3fc808d0006 0x82028c80702fa 0x15c53e865303aa) (w 0x3dc3e2817d0c9e 0xf84026806880d7 0x1b9c02782fd00d6 0x5f441587e90ff2)) (q (w 0x2b0402a404d8f8a 0xad413484b315ba 0x213c1a783530aae 0x1f14415875f102a) (w 0x20e418c87ae809f 0xcb40788ab31386 0x22042268ab703ee 0x192c420804f05ca))) (q (q (w 0x194c3078647119a 0x1fe40be83e10cf6 0x1fa43e28051009a 0x1cb440380450366) (w 0x68c01280ee809f 0x192c420804f103e 0x1fe43af867b0c8e 0x1140d9882b0fd2)) (q (w 0x201c39687c502fa 0x4ec0ec80ba804b 0x14740ff81e1045e 0x25a027c3f90a6e) (w 0xb7c3d782f7017a 0x5f441582e50062 0x29f440f8025104a 0x6cc026822b0ff2))))) (q (q (q (q (w 0x1143e28051100e 0x26a02ac72d0fd2 0x36c06b814d010a 0x213c51c840b07be) (w 0x8ac02780550466 0x27d4078810301fa 0x16ec47788cd0072 0x5f4415875f102a)) (q (w 0x1fa43e28051009a 0x1cb440380450366 0x29f440f8025104a 0x2434023404f8ff2) (w 0x15444087af0212 0x12cc2ab82e50062 0xf64507827d0a32 0x20ac32386870902))) (q (q (w 0x1f14028804d02fa 0x201c02281b30fd2 0x207c01288250e5a 0xc602787f914fa) (w 0x22d4362827d0729 0x3c4084810b0946 0xae40bc8760808f 0x75446b8ab70456)) (q (w 0x191c13e8c48809f 0x11c45a85bb072a 0x5f43f481090216 0xc40ea804f0f8a) (w 0x1440268025104a 0x201c3f4872d0f8a 0x1a42012c0450366 0x167404084a70042)))) (q (q (q (w 0xffc28c83810966 0xf64507827d07da 0x5f43fc81050366 0x1e5c17788070e5a) (w 0xc6022882b004a 0x191c32581bb03e5 0xc4023c481109e 0x20ac403817d05de)) (q (w 0x1e5c08280450366 0xc63fc872d004a 0x1fe43cb8105008d 0xc601887c4808f) (w 0x27042ca852303e5 0x22640bb82f30b7e 0x234001808b0dce 0x1cb2026c105100e))) (q (q (w 0x11a027c80701ce 0xc441283e11272 0x1fa439687f9009a 0x1140d9882b100e) (w 0xc602780250f2e 0x9f41f481450a31 0x3b4290808d00ee 0xf8443a8865104a)) (q (w 0x18fc31d86c507b2 0x29f401c81e71346 0x4140278031103e 0x20ac0d980250f2e) (w 0x1cb43f48807008a 0x84c16640258ff2 0x172c0e4828a8063 0x6405240458436)))))) (q (q (q (q (q (w 0x278c08a80c90866 0x256c2fb85af0b32 0x5c0a5401981ea 0x5e02581150192) (w 0x1c52023c20304cd 0x7b2025c79902fa 0x11042ef404d96ae 0x10fc4d5404f86ee)) (q (w 0x15610d85aa80a3 0x1a60cf819d04d9 0x2512025c04b0f41 0x191c572406b8ae2) (w 0x20601382e880e3 0x1b7204bc18f0db5 0x10dc12a803100e6 0x26e04080b505d2))) (q (q (w 0x2860f2892b0ac5 0x2e7404682db00bd 0x53c34f82310252 0x4dc36486d70db6) (w 0x2c404080b505d2 0xc3c2b182370136 0x1b741d8820508da 0x20404d84370142)) (q (w 0x1b6c04b82e9016a 0x4a41ec821480bf 0x53c5ce847f0d3e 0x3b42dd86470db6) (w 0x17c0d5800f011a 0x10dc05a80810142 0x1b2404d80b10dae 0x4e204bc2e9026e)))) (q (q (q (w 0x46c1e981910742 0x1704456809708ee 0x3c04680ed0116 0x2c4050805f0356) (w 0x1b6421b80810136 0x4dc36486d70db6 0x63a02fc0b505d2 0x15a401240978ad2)) (q (w 0x25e04b81228137 0x95403980310e8d 0x10dc220801b1796 0x29604b805f05d2) (w 0x181404685bb0125 0x1edc176899f0232 0x1e241d886fd0426 0x1f6c5ca80250062))) (q (q (w 0x2943f5805f0e3e 0xba404b80810142 0x73c112405f886e 0x17c03981d7011a) (w 0x25c17484370102 0x23202fc12f014a 0x1c046407381da 0xddc4654081857a)) (q (w 0x1cac3d6881d0102 0x1423e40978fce 0x2961468018800b 0x28ba05bc2fd01b1) (w 0xcb403c88a1067e 0x8641638a6d011a 0x5fc07586c3059a 0x15c23e83df07c6))))) (q (q (q (q (w 0x2042dd86050c8e 0x1f9c3e1875b1022 0x943fb872b01ee 0x15e04d805f0326) (w 0x2ae401e85711115 0x26c5e5822f004a 0x8ca01ec0570f6a 0xbf4190888b0ae6)) (q (w 0x17c012804300f3 0x9205dc03d00ae 0x5c4046407980f2 0x1e427a8015017b) (w 0x15c04d805f0176 0x2dc571403d807a 0x20143f5809b0e3e 0xf6097803d0f6e))) (q (q (w 0x68202bc2030b39 0x9b41b7828d1186 0x3e410180570156 0x20d404940b785e6) (w 0xf40e140bb9882 0x17c03c81928183 0x5a061c03d0036 0x177c0f5863f0b62)) (q (w 0x16fc32581a11392 0xbcc02b81f306de 0x191c00240178ad6 0x233404280890b62) (w 0x27242ef864f0c7e 0x1cdc00b82930342 0x2d3c00982b70ad6 0x30c3e182f3004a)))) (q (q (q (w 0x26c058801b00be 0x1e2002c0c1007a 0x1e043ca801b00be 0x14c61e4017807a) (w 0x47c3ad80a480a7 0x2ac01280b70452 0x25a02bc3130406 0x17c04f805700f2)) (q (w 0xf4058801b0136 0x15e00b80050626 0xb540d081b901f5 0xa342df88b1118e) (w 0x2dc11487e70102 0x26c02f82030156 0x1401e80b10036 0x5a405e4079802e))) (q (q (w 0x5ba040c0150f7a 0x20400d40858cf6 0x17c02b80790f66 0x15e002803d0136) (w 0x191c343806b08f9 0xa240d088cd0196 0x17c02b872b0876 0xc4c01e801b0136)) (q (w 0xb2a002c017000a 0x1ca00bc0370686 0x12743ff40378126 0x7cc2ab81dd0312) (w 0xbcc42088b1118e 0x1f6c01b8ae280af 0x201402b85bf0e3e 0x17c05880050f12))))))) (q (q (q (q (q (q (w 0x4bc01e801b0136 0xe1a01ec0b5000b 0x1b2c120829f019e 0x9cc16382df03e2) (w 0x15e126822f000a 0x1b7c23e88db0071 0x15c17280470642 0x17c01282b3045e)) (q (w 0x1b6c36b86d90dca 0x11e01e8005026a 0xacc1908995006d 0x11c36780a9004a) (w 0x1b2436c86e500be 0x1b4c09a86db0dae 0x43c1594047800a 0x11c07880b1007a))) (q (q (w 0xf60138005800a 0x231c32380850865 0x232023c5bf0b76 0x3dc0b382bd00f6) (w 0x8640ef808c80af 0x6e40868387040e 0x3084017800105be 0x6c5e5822f000a)) (q (w 0x2f2c1178af30fb2 0x3c4087406b8036 0x26c00d8bcb00d6 0xa8c0f0898e80d7) (w 0x1ce161812703ca 0x1584111839d05b9 0x79412783030ec6 0x14039880904aa)))) (q (q (q (w 0xa8c153819e80e7 0x2e5203cc24d03ca 0x2e340088131009e 0x9c126802f00f2) (w 0xdc2008c00500e6 0x7f4103800904c6 0xb40fc810d070e 0xaac138832d0372)) (q (w 0xbc1638001011a 0x73418380270536 0x26c03580050022 0x24018803c8013) (w 0x24ac28f40098136 0x284150841908b2 0xcaa008c00503ca 0xb600882f1031a))) (q (q (w 0xddc3c881810f1d 0x231c32384330cf6 0x1e1402b85bf0b76 0xf607b800500be) (w 0x552027c4cb00dd 0x47412d808d15aa 0x11645b789190066 0x133c2b08567046e)) (q (w 0x11c02b4033800a 0x6fc062404781ee 0x641468a27011a 0x11c3a087e10fc6) (w 0x17c176811f0066 0x94002804f0626 0x1be04087b28067 0x11e0238a770139))))) (q (q (q (q (w 0x16342d782ad0225 0xfac12e85f701a6 0x2e3c00c853f174a 0x23402387dd0e82) (w 0x47c0fd82011632 0x9401e82ed0066 0xb4027806f03c6 0x2401380f70626)) (q (w 0x17c04d806b000a 0x2341bb81008067 0x1f6c3c482250ffe 0x26c016804f0066) (w 0x140358009004e 0x1c4378402d80be 0x1e1402b83b10b76 0x46408b403380be))) (q (q (w 0x16ec020860505da 0xf610980570762 0x47c00c828d15e5 0xf43a087b305da) (w 0xb401283130066 0x17c0358009004e 0x1e2200cc09b000a 0xb400c87db007a)) (q (w 0x26c0358009004e 0x6e41694009800a 0x71c09340198042 0x2421d40018002) (w 0x2544d140218136 0xe1c13880f109ba 0x57418384f3055e 0x9340178aed034a)))) (q (q (q (w 0x17c01388ff0022 0x1c74144871f000a 0x9c59682cc805b 0x24002802d0e5a) (w 0xdfa016c0210136 0x9c3518011042a 0x226c0ac83d907e2 0x1c5c39282890162)) (q (w 0x6c38d87130e3e 0x24002805f005a 0x5ca004c0210136 0x4bc004402184ee) (w 0x9a016c0b50013 0x1b72008c0050022 0x9c027820318e6 0xb40088009000a))) (q (q (w 0x3c40458c628067 0x13cc04681b9070e 0x401782950d96 0xc1c013824d045e) (w 0x4436480050dba 0x9a000c0090dae 0x4dc00280010062 0xda000c009005a)) (q (w 0x10cc013863f10ea 0xddc00086cf0162 0x1b5c36480330dbe 0x1b64002805f026e) (w 0xd409f40018012 0x1610c8167006e 0x130c0d784a91341 0x2406680be8013)))))) (q (q (q (q (q (w 0x442581af0172 0x6c0ab80048013 0x231c07184308023 0x24c21083a50b7e) (w 0xbe07181b4805b 0x40de818b05e9 0x158c26680a28063 0x4fc13f4033848a)) (q (w 0xbec01940358d56 0x82c17181c105ea 0x2bda019c0010006 0x2005c00b0352) (w 0x17e400c40378316 0xe1401180d48033 0x10cc56d82d30902 0x11a40a088bb114e))) (q (q (w 0x3cc302860d02a6 0xbbc199828f12d6 0xf613a81728047 0x26c0d680170155) (w 0x4cc13e8b1c802f 0x117c11382a90336 0x26c101815106fa 0x184020c0010006)) (q (w 0x2b2023c0270002 0xa140cc818301be 0x117c10f892701ba 0x21c1be857b0266) (w 0x7b4005812d165e 0x184001809b0406 0x2d5c005404f8002 0x9c023804e80af)))) (q (q (q (w 0x72c14c82d8808f 0x11c00080030136 0x1d2023c00100c2 0x116c02d815f0c86) (w 0x544020810706fa 0x6c4001809b0406 0x9c023800101d2 0x117402e854c8083)) (q (w 0x4b4043857f09ca 0x26c10181ed041e 0x10402b80010006 0x15ea020c027008e) (w 0x72c04d8203007e 0x10401fc0010006 0x117c0c14041804e 0x26c5ab82f1009a))) (q (q (w 0xce40cd8250808f 0x136000800304f2 0x1f9c027c1e70d85 0xbe017843f103a) (w 0x1c9c137843f050d 0x7c017872b0e4a 0x1abc0f387bc803f 0xeec00f87170f66)) (q (w 0x9f419c8030803f 0x86c031402f8732 0x6f41d3808f00b2 0xc60008003005e) (w 0x7fc2a6842701c9 0x1a411382390212 0x11c10f82910122 0x400180610062))))) (q (q (q (q (w 0x5aa018c09b0082 0x2d3c059801303ce 0x2b8c1dd80411796 0x26c000806d01e2) (w 0x1fc18a835e80af 0x4c0b582930ad6 0xe645718b4f159a 0xc1dd8057008e)) (q (w 0x940208bcb0002 0xe9c02283388027 0x1160008003037a 0x89c11c810913e1) (w 0x9d4148803b00d2 0x61c0178045008e 0x400180310026 0x7a009c09b0082))) (q (q (w 0x13402a8ae3157a 0x3c408481a7028e 0x8ac2428037038e 0x400180130356) (w 0x70a009c0411796 0x10fc011401f820a 0x1f743a0879d0fce 0x18fc01c80b28047)) (q (w 0xc09582ef0032 0x8c0128bcb0002 0x70c02180251796 0x4c0208bcb003e) (w 0x12a009cb4f004a 0x2b8c01280130ad6 0x20c01080468027 0x404d80990006)))) (q (q (q (w 0x5cc05780328033 0x7e000800304fa 0xb32009c0270025 0x43a010c09b0336) (w 0x2f6c57880210212 0x4001809b045e 0x844055800a8043 0xc04d8203007e)) (q (w 0x144251400b8002 0x2443a9402387c6 0x23c106402780a6 0xbe04d80530122) (w 0x22005c00b0025 0xc04d82db014e 0x83457940098002 0x26c630824b0122))) (q (q (w 0x2a018c0010006 0x12004c0130012 0x400180391192 0x1dda002c0210036) (w 0x1aac47783e30c8e 0x50c001400b806a 0xac01340338002 0xc04d82190066)) (q (w 0x1e3c00580278002 0x4c010801b0f2a 0x13c40e400b8012 0x8c00286bc8057) (w 0x16010801b0056 0x1dc00a832d0019 0xbc02980070646 0x26c10c8033000a))))))))) (q (q (q (q (w 0x41400480010006 0x4c010801b0016 0x1e1403e80ba800b 0x400180050f66) (w 0x1600980210036 0x155409285710049 0x18243068841114e 0x10fc00080031882)) (q (w 0x1cac12380210036 0x4c01080050e2e 0x23745df8010800b 0x1edc38f87db0f12) (w 0x840008003000a 0x23bc43940058026 0x9a003c0350d56 0x1e3c11680070042))) (q (q (w 0x2400d809b0002 0x1e00280130042 0x20641f1801f0d79 0x10cc33d848106ee) (w 0x16ec4638647045a 0xc04d80930b7e 0x41400280090002 0x4c010801b000e)) (q (w 0x26c1168000800f 0x1400480130042 0x164c110800e8017 0xb41ba811105c6) (w 0x191c005843308fa 0x16ec17582e7118e 0xcc05d80250b7e 0x4001809b0126)))) (q (q (q (w 0x1d043ee87b3000a 0x1e1408280090fc2 0x4c010801b000e 0xf6403383f0800f) (w 0x3440708a848017 0x268c32380ff11de 0xc019800b0902 0x1c4c386809b0002)) (q (w 0x8400d82890e4a 0x4003822d0e36 0x4c01080090136 0x65435b4007800a) (w 0x1704400803d115a 0x24c0198019001e 0x1e241bb8101086e 0x1c38f87ff0fb6))) (q (q (w 0xc04d8009000a 0x4c010801b0002 0x243414c8028800b 0x5f40248aef000f) (w 0x5c1dd803100ca 0xc009809b003a 0x1a004c0050002 0x5c0048b9504f2)) (q (w 0x1400e83bb0062 0x4001809b0026 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h61 h77 h95 h96 h97 h109 h111 h117 h123 h126
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s2082322 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4137 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1011 82),(R u109 Z2096 109),Z3602⟩,⟨Z310,Z1227,(R (R Z2460 u47 47) u64 64),Z3848⟩,⟨Z529,Z1423,Z2859,Z3954⟩,⟨Z793,(R (R (R Z1794 u97 97) u103 103) u107 107),(R Z3203 u64 64),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R u98 Z2158 98),Z3661⟩,⟨Z374,Z1277,(R (R Z2616 u55 55) u59 59),Z3896⟩,⟨Z600,(R (R Z1494 u77 77) u95 95),Z2922,(R Z3973 u79 79)⟩,⟨(R u18 Z896 18),Z1852,Z3355,(R Z4056 u112 112)⟩⟩,⟨⟨Z186,(R Z1150 u31 31),Z2230,Z3726⟩,⟨Z403,(R u82 Z1325 82),Z2673,Z3915⟩,⟨Z632,Z1532,Z2990,(R Z3993 u103 103)⟩,⟨Z937,(R u98 Z1944 98),Z3464,(R Z4076 u96 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1190,(R (R u109 (R Z2327 u77 77) 109) u125 125),Z3787⟩,⟨(R u65 Z447 65),(R (R Z1392 u95 95) u123 123),(R u117 Z2745 117),Z3936⟩,⟨Z723,(R u98 Z1735 98),(R (R Z3119 u123 123) u128 128),(R Z4016 u126 126)⟩,⟨Z967,Z2019,Z3542,(R Z4108 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1048 u53 53),(R u34 Z2119 34),Z3616⟩,⟨Z318,(R Z1233 u96 96),(R Z2538 u97 97),Z3860⟩,⟨Z541,Z1430,(R (R Z2881 u55 55) u64 64),Z3959⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u34 Z1802 34),Z3321,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4166 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1089 18),Z2166,Z3683⟩,⟨Z381,Z1286,(R (R Z2641 u119 119) u123 123),Z3900⟩,⟨Z606,(R (R Z1498 u77 77) u125 125),Z2948,(R Z3978 u79 79)⟩,⟨(R u82 Z903 82),Z1905,Z3397,Z4061⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1155 u31 31) u55 55),Z2236,Z3759⟩,⟨(R u1 Z411 1),(R u82 Z1334 82),Z2681,(R Z3919 u79 79)⟩,⟨Z681,Z1617,Z3007,(R Z3999 u112 112)⟩,⟨Z949,Z1955,Z3489,(R Z4081 u107 107)⟩⟩,⟨⟨Z281,Z1197,Z2343,Z3794⟩,⟨Z497,Z1398,(R (R u117 Z2751 117) u125 125),(R Z3940 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1740 98),(R u63 (R u61 Z3125 61) 63),Z4020⟩,⟨(R u18 Z974 18),Z2026,Z3553,(R (R Z4113 u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,(R u34 Z2132 34),Z3620⟩,⟨Z332,Z1262,(R u34 (R u18 Z2561 18) 34),Z3864⟩,⟨Z565,(R Z1442 u96 96),Z2904,(R Z3963 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),Z3327,Z4046⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1108 82),(R (R Z2193 u47 47) u59 59),Z3697⟩,⟨Z387,(R u18 Z1299 18),(R (R Z2646 u119 119) u123 123),Z3904⟩,⟨Z614,Z1503,(R (R Z2961 u123 123) u125 125),Z3982⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),Z3439,(R Z4065 u96 96)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1177 u95 95) u119 119),Z2247,Z3763⟩,⟨(R u1 Z421 1),(R (R Z1364 u31 31) u59 59),Z2692,Z3924⟩,⟨Z713,(R (R Z1630 u31 31) u64 64),(R (R Z3092 u59 59) u64 64),Z4004⟩,⟨Z953,(R Z1980 u47 47),Z3498,Z4095⟩⟩,⟨⟨Z288,Z1203,(R u109 Z2362 109),Z3816⟩,⟨Z512,Z1403,Z2768,Z3944⟩,⟨Z780,Z1751,(R u61 Z3183 61),Z4026⟩,⟨(R u18 Z984 18),Z2053,Z3572,(R Z4118 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4154,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u117 Z1064 117),(R u98 Z2145 98),Z3637⟩,⟨(R (R Z352 u79 79) u103 103),Z1268,(R u98 (R u82 Z2587 82) 98),Z3874⟩,⟨Z593,(R u61 Z1457 61),(R (R Z2910 u119 119) u128 128),(R Z3967 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),Z3337,(R Z4050 u96 96)⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1120 82),Z2224,Z3719⟩,⟨Z397,(R u82 Z1316 82),Z2654,Z3910⟩,⟨Z619,Z1514,Z2966,Z3986⟩,⟨Z917,(R u98 Z1937 98),Z3452,(R Z4071 u96 96)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1181 u95 95) u119 119),(R (R Z2271 u107 107) u112 112),Z3771⟩,⟨(R u65 Z434 65),Z1370,Z2699,(R Z3929 u107 107)⟩,⟨(R Z719 u77 77),(R u34 (R u1 Z1668 1) 34),Z3111,Z4012⟩,⟨Z963,Z2011,Z3525,(R (R Z4103 u103 103) u107 107)⟩⟩,⟨⟨Z302,Z1214,Z2448,Z3830⟩,⟨Z522,Z1411,(R u117 Z2783 117),(R Z3949 u103 103)⟩,⟨Z785,Z1764,(R u61 Z3187 61),Z4031⟩,⟨(R u82 Z1000 82),Z2064,Z3579,(R (R Z4123 u107 107) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4138 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u82 Z1012 82),(R u109 Z2109 109),Z3613⟩,⟨Z314,(R Z1229 u96 96),Z2488,Z3849⟩,⟨Z530,Z1424,Z2875,Z3955⟩,⟨Z796,Z1799,Z3317,Z4036⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4163,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),(R u98 Z2160 98),Z3665⟩,⟨Z377,Z1280,(R (R Z2619 u55 55) u59 59),(R Z3897 u79 79)⟩,⟨Z603,(R (R Z1495 u95 95) u125 125),(R u61 Z2931 61),(R Z3974 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1877 u45 45) u53 53),Z3359,Z4057⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1151 u31 31) u55 55),Z2231,Z3745⟩,⟨Z404,(R u82 Z1329 82),Z2678,Z3916⟩,⟨(R Z643 u45 45),Z1534,Z2994,(R Z3994 u103 103)⟩,⟨Z940,(R u98 Z1948 98),Z3465,(R Z4077 u96 96)⟩⟩,⟨⟨(R Z244 u77 77),Z1191,Z2329,Z3789⟩,⟨(R u65 Z452 65),(R (R Z1393 u95 95) u123 123),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3937⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1736 98),(R (R Z3120 u123 123) u128 128),Z4017⟩,⟨Z970,Z2020,Z3543,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,(R u34 Z2122 34),Z3617⟩,⟨Z320,(R Z1234 u96 96),(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨Z546,Z1436,(R (R Z2883 u55 55) u64 64),(R Z3960 u126 126)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u34 Z1812 34),Z3323,Z4042⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4167 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1093 18),Z2174,Z3684⟩,⟨Z383,Z1288,(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨Z609,(R (R (R Z1499 u77 77) u95 95) u125 125),Z2958,(R Z3979 u79 79)⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),Z3432,Z4062⟩⟩,⟨⟨(R u1 Z205 1),Z1156,Z2240,Z3760⟩,⟨(R u1 Z414 1),Z1341,Z2682,Z3921⟩,⟨Z691,Z1623,(R Z3016 u126 126),(R Z4000 u112 112)⟩,⟨Z950,Z1959,Z3493,(R Z4085 u112 112)⟩⟩,⟨⟨Z282,Z1199,Z2344,Z3799⟩,⟨Z498,Z1399,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3941⟩,⟨Z777,(R u98 Z1742 98),(R u63 (R u61 Z3128 61) 63),(R Z4022 u103 103)⟩,⟨(R u18 Z981 18),Z2028,Z3559,(R (R Z4115 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4150,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u117 Z1058 117),(R u34 Z2134 34),Z3632⟩,⟨(R (R Z348 u79 79) u103 103),Z1264,(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨Z588,Z1447,(R (R Z2906 u119 119) u128 128),(R Z3964 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z3328,Z4047⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1109 82),(R (R Z2195 u47 47) u59 59),Z3703⟩,⟨Z389,(R u18 Z1305 18),Z2647,(R Z3906 u103 103)⟩,⟨Z615,Z1504,(R Z2963 u125 125),Z3983⟩,⟨(R u82 Z912 82),(R u34 Z1923 34),Z3441,(R (R Z4067 u96 96) u103 103)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1178 u119 119),Z2265,Z3764⟩,⟨(R u1 Z423 1),(R (R Z1366 u31 31) u59 59),Z2693,(R Z3925 u96 96)⟩,⟨Z716,(R (R Z1631 u31 31) u64 64),(R (R Z3093 u59 59) u64 64),Z4006⟩,⟨Z960,(R (R Z1982 u47 47) u55 55),Z3505,Z4097⟩⟩,⟨⟨Z293,Z1205,(R u109 Z2364 109),Z3823⟩,⟨Z513,Z1404,(R Z2776 u53 53),Z3945⟩,⟨Z781,Z1752,(R u61 Z3184 61),Z4027⟩,⟨(R u82 Z997 82),Z2056,Z3575,(R Z4120 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4155,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u117 Z1065 117),(R u98 Z2151 98),Z3639⟩,⟨Z353,Z1271,Z2594,Z3875⟩,⟨Z595,(R u61 Z1466 61),Z2912,(R (R Z3969 u79 79) u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1838 98),Z3339,Z4051⟩⟩,⟨⟨Z172,(R u82 Z1121 82),Z2226,Z3721⟩,⟨Z400,(R u82 Z1319 82),Z2664,Z3911⟩,⟨Z620,Z1515,Z2977,(R Z3987 u96 96)⟩,⟨Z926,(R u98 Z1938 98),Z3460,(R Z4072 u96 96)⟩⟩,⟨⟨(R u65 Z227 65),Z1182,(R u111 (R u109 Z2303 109) 111),Z3773⟩,⟨(R u65 Z440 65),Z1381,(R u117 Z2732 117),(R Z3931 u112 112)⟩,⟨(R Z720 u77 77),(R u34 (R u1 Z1669 1) 34),Z3113,Z4013⟩,⟨Z964,Z2013,Z3536,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨Z305,Z1215,(R (R Z2456 u47 47) u64 64),Z3831⟩,⟨Z524,Z1412,(R u117 Z2789 117),(R Z3950 u107 107)⟩,⟨Z786,Z1770,Z3194,Z4032⟩,⟨(R u82 Z1007 82),Z2067,Z3581,(R Z4133 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4139 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1021,(R (R Z2114 u97 97) u107 107),Z3614⟩,⟨Z315,(R Z1230 u96 96),(R Z2513 u53 53),Z3854⟩,⟨Z531,Z1428,Z2878,Z3957⟩,⟨Z797,(R u34 Z1800 34),Z3318,(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4164 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1083 18),(R u98 Z2161 98),Z3670⟩,⟨Z378,Z1282,(R (R Z2620 u55 55) u59 59),Z3898⟩,⟨Z604,(R (R (R Z1496 u77 77) u95 95) u125 125),Z2946,(R Z3975 u79 79)⟩,⟨(R u82 Z901 82),(R u117 (R u109 Z1886 109) 117),Z3388,Z4058⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1153 u31 31) u55 55),Z2233,Z3756⟩,⟨Z405,(R u82 Z1331 82),Z2679,(R Z3917 u126 126)⟩,⟨Z671,(R (R Z1548 u96 96) u126 126),Z2995,(R Z3995 u107 107)⟩,⟨Z941,(R u98 Z1949 98),Z3467,(R (R Z4078 u96 96) u126 126)⟩⟩,⟨⟨Z275,Z1192,Z2341,Z3791⟩,⟨(R Z455 u77 77),Z1394,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3938⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1737 98),(R Z3121 u123 123),Z4018⟩,⟨(R u18 Z971 18),Z2021,Z3546,(R Z4111 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4147,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1052,(R u34 Z2125 34),Z3618⟩,⟨Z321,Z1235,(R u34 (R u18 Z2557 18) 34),Z3862⟩,⟨(R (R Z560 u79 79) u107 107),Z1440,(R (R Z2884 u55 55) u64 64),(R Z3961 u79 79)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u34 Z1813 34),Z3324,Z4043⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1103 82),Z2179,Z3686⟩,⟨Z384,(R u18 Z1296 18),(R Z2643 u119 119),Z3902⟩,⟨Z612,Z1500,(R (R Z2959 u123 123) u125 125),(R (R Z3980 u79 79) u126 126)⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),Z3434,Z4063⟩⟩,⟨⟨(R u1 Z206 1),Z1167,Z2241,Z3761⟩,⟨(R u1 Z417 1),Z1349,Z2690,Z3922⟩,⟨Z694,(R (R Z1628 u31 31) u64 64),(R Z3017 u126 126),Z4002⟩,⟨Z951,Z1965,Z3495,Z4088⟩⟩,⟨⟨Z283,Z1200,Z2345,Z3800⟩,⟨(R Z509 u66 66),Z1400,Z2753,Z3942⟩,⟨Z778,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u61 Z3137 61) 63),(R Z4023 u107 107)⟩,⟨(R u18 Z982 18),Z2029,Z3560,(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4151 u126 126),Z88,Z88⟩,(R u117 Z1059 117),(R u34 Z2135 34),Z3633⟩,⟨(R (R Z350 u79 79) u103 103),Z1265,(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨Z590,(R u61 Z1454 61),(R (R Z2907 u119 119) u128 128),(R Z3965 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z3333,Z4048⟩⟩,⟨⟨Z139,(R u82 Z1113 82),(R (R Z2196 u47 47) u59 59),Z3706⟩,⟨Z393,(R u18 Z1306 18),Z2652,(R Z3907 u107 107)⟩,⟨Z616,Z1512,(R (R Z2964 u123 123) u125 125),Z3984⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),Z3445,(R (R Z4068 u96 96) u107 107)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1179 u95 95) u119 119),Z2269,Z3765⟩,⟨(R u1 Z424 1),(R (R Z1367 u31 31) u59 59),Z2696,Z3926⟩,⟨Z717,(R u34 (R u1 Z1663 1) 34),(R (R Z3094 u59 59) u64 64),Z4010⟩,⟨Z961,(R (R Z1983 u47 47) u55 55),Z3517,Z4099⟩⟩,⟨⟨(R Z296 u66 66),Z1211,(R (R Z2381 u112 112) u126 126),Z3826⟩,⟨Z518,Z1406,(R Z2778 u53 53),(R Z3946 u96 96)⟩,⟨Z783,Z1754,(R u61 Z3185 61),Z4028⟩,⟨(R u82 Z998 82),(R (R Z2058 u103 103) u112 112),Z3577,(R Z4121 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4156,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u117 Z1069 117),(R u98 Z2154 98),Z3641⟩,⟨Z361,Z1273,Z2604,Z3881⟩,⟨Z597,(R u61 Z1467 61),(R u61 Z2918 61),(R (R Z3970 u79 79) u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z3341,(R Z4053 u103 103)⟩⟩,⟨⟨Z184,Z1129,Z2228,Z3722⟩,⟨Z401,(R u82 Z1322 82),Z2670,Z3912⟩,⟨Z621,Z1516,Z2978,(R Z3988 u96 96)⟩,⟨Z934,(R u98 Z1942 98),Z3462,(R Z4073 u96 96)⟩⟩,⟨⟨(R u65 Z232 65),Z1184,(R u111 (R u109 Z2304 109) 111),Z3774⟩,⟨(R u65 Z441 65),(R (R Z1389 u95 95) u123 123),(R u117 Z2733 117),Z3933⟩,⟨(R Z721 u77 77),(R u34 Z1723 34),Z3117,Z4014⟩,⟨Z965,Z2014,Z3539,(R Z4106 u103 103)⟩⟩,⟨⟨Z308,Z1218,(R (R Z2458 u47 47) u64 64),Z3832⟩,⟨Z525,Z1413,Z2795,(R Z3952 u112 112)⟩,⟨Z787,Z1782,Z3196,(R Z4033 u126 126)⟩,⟨(R u82 Z1008 82),Z2068,Z3582,(R Z4134 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4140 u112 112) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z2117,Z3615⟩,⟨Z317,(R Z1232 u96 96),(R u117 Z2525 117),Z3858⟩,⟨Z532,Z1429,(R (R Z2880 u55 55) u64 64),Z3958⟩,⟨Z814,(R u34 Z1801 34),Z3319,(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1087 18),(R u98 Z2163 98),Z3680⟩,⟨Z380,Z1285,Z2624,Z3899⟩,⟨Z605,(R (R (R Z1497 u77 77) u95 95) u125 125),Z2947,(R Z3977 u79 79)⟩,⟨(R u82 Z902 82),(R u117 (R u109 Z1898 109) 117),Z3395,Z4059⟩⟩,⟨⟨Z194,(R (R Z1154 u31 31) u55 55),Z2235,Z3758⟩,⟨Z406,(R u82 Z1332 82),Z2680,Z3918⟩,⟨Z679,(R (R Z1552 u96 96) u126 126),Z3001,(R Z3996 u107 107)⟩,⟨Z948,(R u98 Z1950 98),Z3488,(R Z4079 u103 103)⟩⟩,⟨⟨Z276,Z1196,Z2342,Z3792⟩,⟨Z486,Z1395,(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3939 u126 126)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1739 98),(R (R Z3122 u123 123) u128 128),(R Z4019 u96 96)⟩,⟨(R u18 Z972 18),Z2025,Z3550,(R Z4112 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4148,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u117 Z1053 117),(R u34 Z2128 34),Z3619⟩,⟨Z329,Z1260,(R u34 (R u18 Z2560 18) 34),Z3863⟩,⟨(R (R Z564 u79 79) u107 107),(R Z1441 u96 96),Z2898,(R Z3962 u79 79)⟩,⟨Z830,(R u34 Z1814 34),Z3325,Z4044⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1107 82),(R (R Z2191 u47 47) u59 59),Z3688⟩,⟨Z386,(R u18 Z1297 18),(R (R Z2645 u119 119) u123 123),(R Z3903 u96 96)⟩,⟨Z613,Z1501,(R (R Z2960 u123 123) u125 125),Z3981⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),Z3437,(R Z4064 u126 126)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1176 u95 95),Z2242,Z3762⟩,⟨(R u1 Z420 1),(R (R Z1363 u31 31) u59 59),Z2691,Z3923⟩,⟨Z711,(R (R Z1629 u31 31) u64 64),Z3071,Z4003⟩,⟨Z952,(R (R Z1979 u47 47) u55 55),Z3496,Z4091⟩⟩,⟨⟨Z287,Z1202,(R Z2354 u45 45),Z3813⟩,⟨(R Z510 u66 66),Z1401,Z2767,Z3943⟩,⟨Z779,Z1746,(R u61 (R (R Z3149 u45 45) u53 53) 61),(R Z4025 u112 112)⟩,⟨(R u18 Z983 18),Z2031,Z3561,(R Z4117 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4152 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1063,(R u34 Z2137 34),Z3635⟩,⟨(R (R Z351 u79 79) u103 103),Z1267,(R u98 (R u82 Z2586 82) 98),Z3872⟩,⟨Z592,(R u61 Z1456 61),(R (R Z2909 u119 119) u128 128),(R (R Z3966 u79 79) u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),Z3335,(R Z4049 u126 126)⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1115 82),Z2223,Z3716⟩,⟨Z394,(R u18 Z1308 18),Z2653,(R Z3909 u112 112)⟩,⟨Z617,Z1513,Z2965,Z3985⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),Z3449,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1180 u95 95) u119 119),(R (R Z2270 u107 107) u112 112),Z3769⟩,⟨(R u1 Z426 1),Z1369,Z2697,(R Z3928 u103 103)⟩,⟨(R Z718 u77 77),(R u34 (R u1 Z1666 1) 34),(R (R Z3096 u59 59) u64 64),Z4011⟩,⟨Z962,(R (R Z1984 u47 47) u55 55),Z3524,(R Z4101 u126 126)⟩⟩,⟨⟨Z300,Z1212,Z2446,Z3829⟩,⟨Z519,Z1407,(R u117 Z2782 117),Z3947⟩,⟨Z784,Z1763,(R u61 Z3186 61),Z4030⟩,⟨(R u82 Z999 82),(R (R Z2059 u103 103) u112 112),Z3578,(R Z4122 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4157 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1070,(R u98 Z2157 98),Z3651⟩,⟨Z363,Z1274,(R (R Z2615 u55 55) u59 59),Z3895⟩,⟨Z598,Z1478,(R u61 Z2919 61),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),Z3352,(R Z4054 u107 107)⟩⟩,⟨⟨Z185,Z1135,Z2229,Z3724⟩,⟨Z402,(R u82 Z1323 82),Z2671,Z3914⟩,⟨Z630,Z1525,Z2989,Z3991⟩,⟨Z935,(R u98 Z1943 98),Z3463,(R Z4075 u96 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1187,(R u111 (R u109 Z2313 109) 111),Z3784⟩,⟨(R u65 Z446 65),(R (R Z1390 u95 95) u123 123),(R u117 Z2736 117),Z3934⟩,⟨(R Z722 u77 77),(R u34 (R Z1729 u2 2) 34),(R (R Z3118 u123 123) u128 128),(R Z4015 u126 126)⟩,⟨Z966,Z2016,Z3540,(R Z4107 u103 103)⟩⟩,⟨⟨Z309,Z1224,(R (R Z2459 u47 47) u64 64),Z3847⟩,⟨Z528,Z1418,(R Z2805 u126 126),Z3953⟩,⟨Z792,(R (R (R Z1793 u97 97) u103 103) u107 107),Z3197,Z4034⟩,⟨(R u82 Z1009 82),(R Z2089 u45 45),Z3585,(R Z4135 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
