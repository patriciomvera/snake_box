import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457393) (lf 155655) (lf 155655)) (lf 123705863905425) (lf 864793395251757214) (lf 108807751488355205487820872)) (node (node (lf 17043571204103) (lf 102265050841116) (lf 17043571204103) (lf 17043571204103)) (lf 129205167022219) (lf 6241755211) (lf 132506990739632)) (node (node (lf 30238650343447) (lf 15436464230) (lf 30238650343447) (lf 30238650343447)) (lf 63225878470707) (lf 16443416725) (lf 139104127525053)) (node (node (lf 6862900449933387776138) (lf 131956025983066) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 136901614297269) (lf 123709890977949) (lf 3522875))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 10773348927599370633250) (lf 680003) (lf 7315742795)) (node (node (lf 26939175854093) (lf 102265185058846) (lf 26939175854093) (lf 26939175854093)) (lf 11611234445) (lf 1622158) (lf 134156727894194)) (node (node (lf 118209782145171) (lf 133053121708086) (lf 118209782145171) (lf 118209782145171)) (lf 4094074931) (lf 66526426882133) (lf 3482023)) (node (node (lf 8117288054694580748428) (lf 16912449637) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1414163272303001626) (lf 9298167940976811278492) (lf 3293511))) (node (node (node (lf 110512261243017) (lf 105562780467216) (lf 110512261243017) (lf 110512261243017)) (lf 127005338427527) (lf 15503909063) (lf 68726792478765)) (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (lf 11745452175) (lf 102157552558725185994768402) (lf 136905641320629)) (node (node (lf 828750302635278484) (lf 117660629778496) (lf 828750302635278484) (lf 828750302635278484)) (lf 9002857885867424759956) (lf 51133398278171) (lf 3408159)) (node (lf 1318945) (lf 68723839311931) (lf 106993846205060452603936802) (lf 3539287))) (node (node (node (lf 10403045515) (lf 102264782405656) (lf 10403045515) (lf 10403045515)) (lf 15637749927) (lf 15638012041) (lf 1135039063399170220)) (node (node (lf 14161240211) (lf 16107044899) (lf 14161240211) (lf 14161240211)) (lf 132504104607919) (lf 1089990970819895442) (lf 1693419988130136120)) (node (node (lf 50031738707987) (lf 16241279043) (lf 50031738707987) (lf 50031738707987)) (lf 12282290327) (lf 68725987057755) (lf 3326251)) (node (lf 53330676293661) (lf 139101174472877) (lf 6913024039) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (lf 8265006124671624773776) (lf 11806208974138999439392) (lf 132506789404841)) (node (node (lf 96216999387271) (lf 119857237147676) (lf 96216999387271) (lf 96216999387271)) (lf 1417261) (lf 5436448781) (lf 1990771)) (node (node (lf 47830836371475) (lf 16644423800) (lf 47830836371475) (lf 47830836371475)) (lf 133602945179827) (lf 47834326425623) (lf 139104060407996)) (node (node (lf 33537319477261) (lf 15033213024) (lf 33537319477261) (lf 33537319477261)) (lf 106115288703129) (lf 121510733389981) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 1417385) (lf 11953940565911115726914) (lf 7181262891)) (node (node (lf 44533509398537) (lf 119857371365406) (lf 44533509398537) (lf 44533509398537)) (lf 15906250925) (lf 62128917192777) (lf 68727597867123)) (node (node (lf 6715326495144419672198) (lf 12482797626) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094074901) (lf 66526426882121) (lf 3211535)) (node (node (lf 8117414157133615890572) (lf 136354877866086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12685107371) (lf 53332555800657) (lf 3244363))) (node (node (node (lf 1138699) (lf 123154966773776) (lf 1138699) (lf 1138699)) (lf 1384489) (lf 1035945575462789254) (lf 110016382146554406048989228)) (node (node (lf 5570224147) (lf 12886237248) (lf 5570224147) (lf 5570224147)) (lf 35737416605713) (lf 133605092925651) (lf 139104933028053)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 1558295504352788506) (lf 3178789)) (node (lf 53328528793629) (lf 68723570860061) (lf 133056612294818) (lf 3440987))) (node (node (node (lf 13624369291) (lf 119856968712216) (lf 13624369291) (lf 13624369291)) (lf 15637881001) (lf 12175328511995280900106) (lf 201218144944230)) (node (node (lf 46731190542357) (lf 16643981347) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833297) (lf 7852433491) (lf 136905574121656)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136309) (lf 51133398229021) (lf 3277107)) (node (lf 53330676293649) (lf 7084401006900703232156) (lf 128108608413863) (lf 3309923)))) (node (node (node (node (lf 89070240874630) (lf 3342709) (lf 89070240874630) (lf 89070240874630)) (lf 417827) (lf 1441187618644951072) (lf 136905372803241)) (node (node (lf 10671480971) (lf 131951865233436) (lf 10671480971) (lf 10671480971)) (lf 7315234859) (lf 14832738507) (lf 1666395641519816754)) (node (node (lf 47832446984199) (lf 12214362166) (lf 47832446984199) (lf 47832446984199)) (lf 133602945163411) (lf 1540278906820018198) (lf 3195139)) (node (node (lf 121506840682651) (lf 133055940280416) (lf 121506840682651) (lf 121506840682651)) (lf 136902151184553) (lf 139103322218701) (lf 3178821))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (lf 1368103) (lf 14228750536) (lf 129207851638955)) (node (node (lf 97317584773263) (lf 128653464518686) (lf 97317584773263) (lf 97317584773263)) (lf 8707709976289488486540) (lf 1728595) (lf 68727329415221)) (node (node (lf 48932092846103) (lf 12483076154) (lf 48932092846103) (lf 48932092846103)) (lf 12148170901) (lf 53332287332377) (lf 3375385)) (node (node (lf 1288047087694594062) (lf 136355146301546) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 12550824091) (lf 1585320401323098144) (lf 3162451))) (node (node (node (lf 2885804043) (lf 133050571571216) (lf 2885804043) (lf 2885804043)) (lf 3825606697) (lf 7047028807) (lf 139104127639757)) (node (node (lf 10134659219) (lf 14630469667) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 133604958691475) (lf 1135043461982863540)) (node (node (lf 50029725442067) (lf 136352327729216) (lf 50029725442067) (lf 50029725442067)) (lf 1396146674501730326) (lf 120960977617098) (lf 3309861)) (node (lf 35736342749201) (lf 68723839311901) (lf 958565) (lf 3244381))) (node (node (node (lf 42333143965709) (lf 131951596797976) (lf 42333143965709) (lf 42333143965709)) (lf 58827831877675) (lf 129207314784459) (lf 7584194609)) (node (node (lf 99516071190675) (lf 12215238710) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607889) (lf 7852499029) (lf 68727329235005)) (node (node (lf 120407060603019) (lf 131955757547606) (lf 120407060603019) (lf 120407060603019)) (lf 66524279136297) (lf 68725987057741) (lf 3424567)) (node (lf 123708011454623) (lf 1581231) (lf 1044962122311188646) (lf 3178861)))) (node (node (node (node (lf 1543626759) (lf 3424633) (lf 1543626759) (lf 1543626759)) (lf 1466531) (lf 12953460897) (lf 1117020816129196200)) (node (node (lf 11745353871) (lf 10603487262) (lf 11745353871) (lf 11745353871)) (lf 7315365933) (lf 15906480269) (lf 134706483716275)) (node (node (lf 118208171548823) (lf 12214640694) (lf 118208171548823) (lf 118208171548823)) (lf 8929061900174174208146) (lf 14430126230) (lf 3293443)) (node (node (lf 103914386137229) (lf 15704342629) (lf 103914386137229) (lf 103914386137229)) (lf 1531963) (lf 139103053652125) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 10939924496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005338443943) (lf 14430052551) (lf 129758144315562)) (node (node (lf 792721505079378060) (lf 138549069316126) (lf 792721505079378060) (lf 792721505079378060)) (lf 11879702695) (lf 63228026216531) (lf 112434676543674628493180980)) (node (node (lf 101715094446217) (lf 133053390143546) (lf 101715094446217) (lf 101715094446217)) (lf 16443187381) (lf 66526963769369) (lf 3391773)) (node (node (lf 10805829775) (lf 138554572243056) (lf 10805829775) (lf 10805829775)) (lf 1548349) (lf 15101296800) (lf 3408215))) (node (node (node (lf 5033517067) (lf 86871619387416) (lf 5033517067) (lf 5033517067)) (lf 89464347826477860678582280) (lf 7047159881) (lf 139104396091565)) (node (node (lf 10403111059) (lf 15435874339) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 133605361344659) (lf 2039929)) (node (node (lf 50029859659795) (lf 15033172035) (lf 50029859659795) (lf 50029859659795)) (lf 12416639143) (lf 120410617757850) (lf 3309863)) (node (lf 35736342732825) (lf 139100906021021) (lf 7047274567) (lf 3440993))) (node (node (node (lf 918828891648401546) (lf 86871887822876) (lf 918828891648401546) (lf 918828891648401546)) (lf 129205167038635) (lf 129207314768011) (lf 13577312604388730732592)) (node (node (lf 117110136348821) (lf 14362722390) (lf 117110136348821) (lf 117110136348821)) (lf 32439284441139) (lf 16443416787) (lf 1711436585126035516)) (node (node (lf 102815008776331) (lf 123159932829786) (lf 102815008776331) (lf 102815008776331)) (lf 66524816023593) (lf 105181121517887267174711324) (lf 3359035)) (node (lf 106113677893777) (lf 1532063) (lf 66528037642343) (lf 3162479))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3359091) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123708011454617) (lf 1581121) (lf 108807456308923179341512744)) (node (node (lf 1215980696489771014) (lf 105563585773596) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 6862972516324592599178) (lf 7315497035) (lf 16175169712)) (node (node (lf 47830836387863) (lf 15704899690) (lf 47830836387863) (lf 47830836387863)) (lf 63225610002451) (lf 1098999269653364884) (lf 139104597410012)) (node (node (lf 8043492070650799079562) (lf 133055537627226) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 136902151184567) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 1384611) (lf 811075) (lf 7315742763)) (node (node (lf 44531361898505) (lf 105563719991326) (lf 44531361898505) (lf 44531361898505)) (lf 15906218155) (lf 13557612686) (lf 134156727763122)) (node (node (lf 118208171532423) (lf 136351656640566) (lf 118208171532423) (lf 118208171532423)) (lf 7852171315) (lf 53332287348809) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 128658296356966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3342663))) (node (node (node (lf 756688309946753158) (lf 9664225296) (lf 756688309946753158) (lf 756688309946753158)) (lf 127005875298439) (lf 14430036103) (lf 68727060930637)) (node (node (lf 1812111379) (lf 12482723875) (lf 1812111379) (lf 1812111379)) (lf 11745419407) (lf 102158438002440724053245970) (lf 139104664576213)) (node (node (lf 828746454143238280) (lf 119859653066816) (lf 828746454143238280) (lf 828746454143238280)) (lf 1499191) (lf 1558296054712647754) (lf 3440927)) (node (lf 18144022470681) (lf 68723570860085) (lf 133606435250403) (lf 3293529))) (node (node (node (lf 11476787339) (lf 105563317338136) (lf 11476787339) (lf 11476787339)) (lf 12416589993) (lf 127556839325832) (lf 925803)) (node (node (lf 14161436819) (lf 16107462768) (lf 14161436819) (lf 14161436819)) (lf 132503030849681) (lf 1744981) (lf 1693419987324829752)) (node (node (lf 50031738707979) (lf 16643981379) (lf 50031738707979) (lf 50031738707979)) (lf 828762948696850582) (lf 53332555816989) (lf 3211569)) (node (lf 35736342700049) (lf 139101174472861) (lf 6912794663) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (lf 8265006124671624741008) (lf 1441187618913452080) (lf 136904835915977)) (node (node (lf 9731956871) (lf 123155772080156) (lf 9731956871) (lf 9731956871)) (lf 3288703019) (lf 7315628109) (lf 64329148555315)) (node (node (lf 30238650327047) (lf 16912859260) (lf 30238650327047) (lf 30238650327047)) (lf 133603213615283) (lf 1540279456911474758) (lf 1139544861982818492)) (node (node (lf 85837127537679366701088780) (lf 126458870415456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 136902151184565) (lf 139103053766813) (lf 3506497))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (lf 1482921) (lf 1679561) (lf 130307900334283)) (node (node (lf 79724190736521) (lf 123155906297886) (lf 79724190736521) (lf 79724190736521)) (lf 12684992653) (lf 53331750363153) (lf 66528306159701)) (node (node (lf 7896026205551422750854) (lf 117660227125306) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7852236853) (lf 48934106505241) (lf 3244303)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 12685107355) (lf 53332555800609) (lf 3342667))) (node (node (node (lf 1006739467) (lf 126453501706256) (lf 1006739467) (lf 1006739467)) (lf 3288670247) (lf 1646665) (lf 139104396091627)) (node (node (lf 3422773267) (lf 1335363) (lf 3422773267) (lf 3422773267)) (lf 62126769446957) (lf 118211795902611) (lf 139104933028021)) (node (node (lf 32437673631771) (lf 128655746220096) (lf 32437673631771) (lf 32437673631771)) (lf 11437233557518980268054) (lf 121510733439179) (lf 3195173)) (node (lf 18144022437905) (lf 68723839311925) (lf 827491) (lf 3473755))) (node (node (node (lf 13624500363) (lf 123155503644696) (lf 13624500363) (lf 13624500363)) (lf 15637749897) (lf 14698520779) (lf 1974385)) (node (node (lf 10182981059645284720658) (lf 16644333688) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 106114751733905) (lf 6241853525) (lf 16712106168)) (node (node (lf 102814874558611) (lf 14362124374) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558569) (lf 68725718605853) (lf 3309875)) (node (lf 123705863954589) (lf 9298023808194401697964) (lf 127008828350631) (lf 3342691)))) (node (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (lf 811043) (lf 12953559217) (lf 132506789159081)) (node (node (lf 11745222795) (lf 133051376877596) (lf 11745222795) (lf 11745222795)) (lf 4094042157) (lf 15906480331) (lf 1666395641519685682)) (node (node (lf 87421443301523) (lf 117659958689846) (lf 87421443301523) (lf 87421443301523)) (lf 133603213598867) (lf 118211661586583) (lf 3227907)) (node (node (lf 86322065875085) (lf 136354475212896) (lf 86322065875085) (lf 86322065875085)) (lf 136902151184537) (lf 123709890863261) (lf 3195205))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 56628540153895) (lf 1630279) (lf 129758144512202)) (node (node (lf 97317584773261) (lf 131951999451166) (lf 97317584773261) (lf 97317584773261)) (lf 97318524510375) (lf 50033618231379) (lf 68727597867093)) (node (node (lf 84628054144109948558278664) (lf 126456320278586) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16443154611) (lf 66526426865689) (lf 3424537)) (node (node (lf 1288047087694561294) (lf 138554169589866) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 12550758555) (lf 1585320401323032608) (lf 3293523))) (node (node (node (lf 5033287691) (lf 136349106503696) (lf 5033287691) (lf 5033287691)) (lf 3288670217) (lf 5973352521) (lf 139104127639725)) (node (node (lf 10403094675) (lf 14631067738) (lf 10403094675) (lf 10403094675)) (lf 11216124826914660876304) (lf 133605361377491) (lf 1117027414004367540)) (node (node (lf 32437539397643) (lf 138551351017536) (lf 32437539397643) (lf 32437539397643)) (lf 1396146124410372118) (lf 990912328639266970) (lf 3326245)) (node (lf 53328528793617) (lf 139101174472891) (lf 1892455) (lf 3318163))) (node (node (node (lf 86321394720907) (lf 133051108442136) (lf 86321394720907) (lf 86321394720907)) (lf 58827831861259) (lf 15772377291) (lf 7584161873)) (node (node (lf 117108257235091) (lf 12483674170) (lf 117108257235091) (lf 117108257235091)) (lf 7084346957107568115856) (lf 6241820693) (lf 1711436585663037532)) (node (node (lf 120409073885339) (lf 133055269191766) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 53332555702301) (lf 3506487)) (node (lf 88521223381137) (lf 1581215) (lf 127558852591782) (lf 3244397)))) (node (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (lf 1859747) (lf 869298094524989600) (lf 1117024664621220008)) (node (node (lf 6420178585566483398790) (lf 10940039198) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7315234829) (lf 13624729743) (lf 134706483585203)) (node (node (lf 118207768879239) (lf 126456051843126) (lf 118207768879239) (lf 118207768879239)) (lf 8929061901273685835922) (lf 14430027926) (lf 3326211)) (node (node (lf 121506572181645) (lf 16107044965) (lf 121506572181645) (lf 121506572181645)) (lf 33539064487979) (lf 9298167940976811344076) (lf 3342661))) (node (node (node (lf 84122371432583) (lf 11678122000) (lf 84122371432583) (lf 84122371432583)) (lf 127005875314855) (lf 15503794375) (lf 129207784521898)) (node (node (lf 792721505079378056) (lf 1425443) (lf 792721505079378056) (lf 792721505079378056)) (lf 97318524477583) (lf 50033618214931) (lf 112434676557187076642734132)) (node (node (lf 101715631349897) (lf 136351925076026) (lf 101715631349897) (lf 101715631349897)) (lf 12685058197) (lf 66526426767385) (lf 3490077)) (node (node (lf 10671579279) (lf 136355683172466) (lf 10671579279) (lf 10671579279)) (lf 35738222026805) (lf 15101296800) (lf 3424599))) (node (node (node (lf 9597722763) (lf 10939990040) (lf 9597722763) (lf 9597722763)) (lf 11879653543) (lf 7047028745) (lf 132507057627309)) (node (node (lf 12013723795) (lf 15436374118) (lf 12013723795) (lf 12013723795)) (lf 97318524493969) (lf 1089990970954121427) (lf 66528305946681)) (node (node (lf 32437673615371) (lf 15435874371) (lf 32437673615371) (lf 32437673615371)) (lf 12282388647) (lf 1810525) (lf 3424553)) (node (lf 53328528777241) (lf 106115557138589) (lf 7047274535) (lf 3473761))) (node (node (node (lf 918828892453707914) (lf 10940022812) (lf 918828892453707914) (lf 918828892453707914)) (lf 129204227498123) (lf 1053962173263995018) (lf 132507057856689)) (node (node (lf 954862087519248530) (lf 14631157850) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225610018867) (lf 14295916693) (lf 139104664527069)) (node (node (lf 120407194820747) (lf 14630559834) (lf 120407194820747) (lf 120407194820747)) (lf 66524816023577) (lf 123709890978005) (lf 3391803)) (node (lf 123705863938193) (lf 1499311) (lf 66527500755017) (lf 3211631))))) (node (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (lf 123708011454609) (lf 35738222010417) (lf 136905372803303)) (node (node (lf 87420906365067) (lf 10469531676) (lf 87420906365067) (lf 87420906365067)) (lf 8633859947400709554314) (lf 6241787981) (lf 16175136944)) (node (node (lf 47832447000599) (lf 16107552880) (lf 47832447000599) (lf 47832447000599)) (lf 92487031301390908245950482) (lf 1761367) (lf 139104597409980)) (node (node (lf 8043618172539877081226) (lf 136354072559706) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 136901614297257) (lf 121510733455517) (lf 3375425))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (lf 1417379) (lf 630857) (lf 59930564976683)) (node (node (lf 44533509398543) (lf 10603749406) (lf 44533509398543) (lf 44533509398543)) (lf 12685025453) (lf 62128917192781) (lf 133605831098546)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (lf 3825639445) (lf 66526963769431) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 131956831289446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1414162721943142426) (lf 9298167940976408625308) (lf 3162443))) (node (node (node (lf 900812294115631238) (lf 117657408552976) (lf 900812294115631238) (lf 900812294115631238)) (lf 6715398561535624495238) (lf 15503777927) (lf 68727060930605)) (node (node (lf 3422724115) (lf 12483584058) (lf 3422724115) (lf 3422724115)) (lf 792729753094504590) (lf 102158438020455122562727954) (lf 139104664576181)) (node (node (lf 828750302635278472) (lf 123158187999296) (lf 828750302635278472) (lf 828750302635278472)) (lf 31339772796951) (lf 1558296054712647706) (lf 3490079)) (node (lf 18144022470673) (lf 33539064438813) (lf 128658297348258) (lf 3359067))) (node (node (node (lf 13624270987) (lf 10201096216) (lf 13624270987) (lf 13624270987)) (lf 11879653513) (lf 1663051) (lf 925799)) (node (node (lf 7748434236364146507923) (lf 16241279011) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 5973385299) (lf 136905641238713)) (node (node (lf 87421711769747) (lf 16912449603) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 68725718605909) (lf 3244337)) (node (lf 53328528744465) (lf 139100905971869) (lf 128108608643271) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 1335435) (lf 1335435)) (lf 319523) (lf 1441187618913452064) (lf 136904835915945)) (node (node (lf 10671497359) (lf 126454307012636) (lf 10671497359) (lf 10671497359)) (lf 4094009387) (lf 7315496973) (lf 64329148424243)) (node (node (lf 47830836371463) (lf 102266795671606) (lf 47830836371463) (lf 47830836371463)) (lf 133602810945683) (lf 1540279456911474710) (lf 3162371)) (node (node (lf 85837127663781805736280084) (lf 128657893703776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614280857) (lf 139103322218709) (lf 3522881))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (lf 1482925) (lf 1745097) (lf 130307900334251)) (node (node (lf 97316511015053) (lf 10604027934) (lf 97316511015053) (lf 97316511015053)) (lf 15906349229) (lf 62128917192721) (lf 66528306159669)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (lf 12416622771) (lf 66526426882073) (lf 3178773)) (node (node (lf 18144022454295) (lf 131957099724906) (lf 18144022454295) (lf 18144022454295)) (lf 103916399648939) (lf 53332287299617) (lf 3375437))) (node (node (node (lf 2885787659) (lf 128652524994576) (lf 2885787659) (lf 2885787659)) (lf 3825541159) (lf 5436416071) (lf 132507057873101)) (node (node (lf 5570256915) (lf 14362001443) (lf 5570256915) (lf 5570256915)) (lf 35737416572945) (lf 133605361361107) (lf 136905641074869)) (node (node (lf 50029859676187) (lf 131954281152576) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501828646) (lf 121510733439131) (lf 3227941)) (node (lf 35736342749209) (lf 35738221912093) (lf 860261) (lf 3490139))) (node (node (node (lf 7453250302387237781643) (lf 126454038577176) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8560118009301034123400) (lf 15772262603) (lf 7584194665)) (node (node (lf 10182981059645553156114) (lf 16912449571) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607913) (lf 7852466261) (lf 16712007864)) (node (node (lf 120407060603027) (lf 126458199326806) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558553) (lf 68725987057749) (lf 3359031)) (node (lf 123705863954585) (lf 1581243) (lf 127558852821190) (lf 3178857)))) (node (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (lf 1368227) (lf 12953526449) (lf 136904835670185)) (node (node (lf 10671480967) (lf 136349911810076) (lf 10671480967) (lf 10671480967)) (lf 3288702989) (lf 13758980237) (lf 1666395090623021106)) (node (node (lf 118207768879251) (lf 119858981978166) (lf 118207768879251) (lf 118207768879251)) (lf 6863008549520194945170) (lf 14430126278) (lf 3260675)) (node (node (lf 103914386186389) (lf 138553498501216) (lf 103914386186389) (lf 103914386186389)) (lf 136901614182553) (lf 139103322218653) (lf 3227973))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 56628540137479) (lf 56630687883271) (lf 129758144512170)) (node (node (lf 6493974569610265067656) (lf 133051511095326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702699) (lf 63227757764691) (lf 68727597867061)) (node (node (lf 84628054252200188107210772) (lf 128655343566906) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685090997) (lf 66526963769417) (lf 3490073)) (node (node (lf 1288046537603203086) (lf 133057014022256) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 102816351084699) (lf 1585320401054597152) (lf 3342675))) (node (node (node (lf 2885902347) (lf 138548129792016) (lf 2885902347) (lf 2885902347)) (lf 7046832169) (lf 7047094345) (lf 130307900154029)) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (lf 106114751783085) (lf 120410953375891) (lf 1135041812513849524)) (node (node (lf 50031738724379) (lf 14362001475) (lf 50031738724379) (lf 50031738724379)) (lf 12416639155) (lf 120960977617050) (lf 3162407)) (node (lf 53330676293663) (lf 139100906021045) (lf 7047274595) (lf 3375457))) (node (node (node (lf 95118293082253) (lf 136349643374616) (lf 95118293082253) (lf 95118293082253)) (lf 10994736873683535806474) (lf 14698504331) (lf 7584161841)) (node (node (lf 99516339658901) (lf 12886327360) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827363070096) (lf 7852433429) (lf 1711436585663037500)) (node (node (lf 102815008776339) (lf 136353804124246) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542169) (lf 68725987057693) (lf 3522871)) (node (lf 106113677893785) (lf 1532087) (lf 127008761233574) (lf 3309933)))) (node (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (lf 368681) (lf 581699) (lf 1925227)) (node (node (lf 1187857) (lf 11678236702) (lf 1187857) (lf 1187857)) (lf 11879686315) (lf 1654982) (lf 133605898215603)) (node (node (lf 118209782161559) (lf 128655075131446) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 118211594469526) (lf 3350935)) (node (node (lf 121508719730837) (lf 16241279077) (lf 121508719730837) (lf 121508719730837)) (lf 33539064487963) (lf 8265136760400524181660) (lf 3162439))) (node (node (node (lf 92919001391241) (lf 100065222246416) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774343) (lf 13490512007) (lf 1941613)) (node (node (lf 792721505079361672) (lf 1425571) (lf 792721505079361672) (lf 792721505079361672)) (lf 11879702671) (lf 63227757748243) (lf 139104933028083)) (node (node (lf 6789122479188201341064) (lf 138550948364346) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16443220149) (lf 103972048106303450790821912) (lf 3522845)) (node (node (lf 10671546511) (lf 138554706460786) (lf 10671546511) (lf 10671546511)) (lf 35738222026797) (lf 1843360) (lf 3473751))) (node (node (node (lf 10403029131) (lf 11678187544) (lf 10403029131) (lf 10403029131)) (lf 12416524455) (lf 15638012103) (lf 1080994218401956012)) (node (node (lf 14161207443) (lf 15704342563) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 981902380739747986) (lf 1693419988130267224)) (node (node (lf 50029859659787) (lf 15704342595) (lf 50029859659787) (lf 50029859659787)) (lf 12282388631) (lf 53332555817045) (lf 3244331)) (node (lf 35736342732817) (lf 139101174472885) (lf 57731273252903) (lf 3490145))) (node (node (node (lf 1171471) (lf 11678220316) (lf 1171471) (lf 1171471)) (lf 129205167055019) (lf 1679437) (lf 16175169768)) (node (node (lf 1237015) (lf 15033811040) (lf 1237015) (lf 1237015)) (lf 63225878454323) (lf 16443482325) (lf 139104664527037)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (lf 94300641436780481642561560) (lf 123709890977997) (lf 3440955)) (node (lf 123708011454621) (lf 1499295) (lf 66527500754985) (lf 3244399))))) (node (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (lf 7084274890716363292816) (lf 35738221944865) (lf 132506789404873)) (node (node (lf 9731956875) (lf 117658213859356) (lf 9731956875) (lf 9731956875)) (lf 8633913990596238000266) (lf 7315529805) (lf 132506990739632)) (node (node (lf 30238650327059) (lf 16241770610) (lf 30238650327059) (lf 30238650327059)) (lf 92487031319405306755432466) (lf 48934106587159) (lf 139104597278908)) (node (node (lf 1286173) (lf 138553095848026) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 139103053766861) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (lf 1482915) (lf 696393) (lf 7181459499)) (node (node (lf 44531361882121) (lf 117658348077086) (lf 44531361882121) (lf 44531361882121)) (lf 11879686285) (lf 53331750395921) (lf 2007157)) (node (node (lf 118209782145159) (lf 105565599039546) (lf 118209782145159) (lf 118209782145159)) (lf 7852204085) (lf 53332287348761) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 133056342933606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12685107379) (lf 1843297) (lf 3195211))) (node (node (node (lf 900812294652502150) (lf 119856431841296) (lf 900812294652502150) (lf 900812294652502150)) (lf 8486322021408760414342) (lf 127008023044231) (lf 68726792233005)) (node (node (lf 1812127763) (lf 12885426211) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 120410953392339) (lf 134706483601589)) (node (node (lf 828750302635262088) (lf 12885729344) (lf 828750302635262088) (lf 828750302635262088)) (lf 31339772698647) (lf 1558296054712582170) (lf 3522847)) (node (lf 35736342749213) (lf 68723570860077) (lf 133056343859362) (lf 3391835))) (node (node (node (lf 11476885643) (lf 117657945423896) (lf 11476885643) (lf 11476885643)) (lf 15637815465) (lf 12175328519691929477186) (lf 876647)) (node (node (lf 15944596496403) (lf 16241680498) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607917) (lf 6241820755) (lf 16712106216)) (node (node (lf 87421711769739) (lf 119861129461846) (lf 87421711769739) (lf 87421711769739)) (lf 35737953558581) (lf 68725718605901) (lf 3162419)) (node (lf 53330676293657) (lf 139100905906333) (lf 128108608643239) (lf 3228003)))) (node (node (node (node (lf 1335443) (lf 3309941) (lf 1335443) (lf 1335443)) (lf 352291) (lf 1441187618913386528) (lf 136905372803273)) (node (node (lf 11745239183) (lf 128653330300956) (lf 11745239183) (lf 11745239183)) (lf 3020251149) (lf 100344827939109294114947084) (lf 1666395641519816786)) (node (node (lf 47832447049751) (lf 105565330604086) (lf 47832447049751) (lf 47832447049751)) (lf 133603213631667) (lf 1540279456911376406) (lf 3187075)) (node (node (lf 85837127663781805736280076) (lf 131956428636256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115288604825) (lf 123709890928797) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (lf 98967590600866) (lf 1745101) (lf 130307900137643)) (node (node (lf 88520417992841) (lf 126454441230366) (lf 88520417992841) (lf 88520417992841)) (lf 15906218125) (lf 12396716465226405969936) (lf 68727329415253)) (node (node (lf 31338296188951) (lf 123157785346106) (lf 31338296188951) (lf 31338296188951)) (lf 12685058227) (lf 66526963769429) (lf 3277077)) (node (node (lf 1288047087694594070) (lf 133056611369066) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 12550824107) (lf 1585320401323098192) (lf 3211601))) (node (node (node (lf 1812062219) (lf 131951059927056) (lf 1812062219) (lf 1812062219)) (lf 7046766631) (lf 5973286983) (lf 132507057873069)) (node (node (lf 5570453523) (lf 14362632278) (lf 5570453523) (lf 5570453523)) (lf 62126769446953) (lf 120410819158163) (lf 139104664330421)) (node (node (lf 32437539397651) (lf 133053792796736) (lf 32437539397651) (lf 32437539397651)) (lf 1396146674501828630) (lf 120410684874907) (lf 3260709)) (node (lf 53328528793625) (lf 68723839311917) (lf 893029) (lf 3539291))) (node (node (node (lf 1155085) (lf 128653061865496) (lf 1155085) (lf 1155085)) (lf 1400875) (lf 13758980235) (lf 7584194641)) (node (node (lf 86321931657363) (lf 16912769148) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 5973385237) (lf 2072701)) (node (node (lf 102814874558603) (lf 128657222615126) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023607) (lf 53332555767837) (lf 3408183)) (node (lf 123705863954577) (lf 1581239) (lf 127558852821158) (lf 3211625)))) (node (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (lf 1400995) (lf 12953526433) (lf 1080992019110232232)) (node (node (lf 11745222791) (lf 138548935098396) (lf 11745222791) (lf 11745222791)) (lf 7315267629) (lf 15906611405) (lf 134706483716307)) (node (node (lf 87421443301511) (lf 123157516910646) (lf 87421443301511) (lf 87421443301511)) (lf 8929061901273753084066) (lf 118211594469526) (lf 3285391)) (node (node (lf 121508719763613) (lf 15435874405) (lf 121508719763613) (lf 121508719763613)) (lf 7084382990303170461848) (lf 139103053717661) (lf 3260741))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (lf 10847144904496058220550) (lf 12027736542807803314182) (lf 1062978719843958954)) (node (node (lf 720655664502898824) (lf 136350046027806) (lf 720655664502898824) (lf 720655664502898824)) (lf 97318524510351) (lf 63228026200147) (lf 112434528969722038816768052)) (node (node (lf 84628054252200188107210760) (lf 131953878499386) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622741) (lf 53332287234073) (lf 3522841)) (node (node (lf 10805829783) (lf 136355548954736) (lf 10805829783) (lf 10805829783)) (lf 846779546229620890) (lf 1843420) (lf 3359063))) (node (node (node (lf 5033385995) (lf 85772107743256) (lf 5033385995) (lf 5033385995)) (lf 7046897705) (lf 5436416009) (lf 139104396091597)) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (lf 97318524526737) (lf 133605092909203) (lf 1135043461982617780)) (node (node (lf 32437673615379) (lf 14630469699) (lf 32437673615379) (lf 32437673615379)) (lf 101717107957911) (lf 120960977551514) (lf 3211559)) (node (lf 18143888220177) (lf 139100906021037) (lf 57731273482279) (lf 3408225))) (node (node (node (lf 112710479126669) (lf 138548666662936) (lf 112710479126669) (lf 112710479126669)) (lf 129204361732267) (lf 15772246155) (lf 7583965233)) (node (node (lf 117108525703317) (lf 1425475) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 14832804051) (lf 1711436585662906428)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023605) (lf 105180088500219139439820828) (lf 3211577)) (node (lf 123705863938201) (lf 1532079) (lf 1908841) (lf 3342701)))) (node (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 434221) (lf 614467) (lf 7315742819)) (node (node (lf 9346855575561) (lf 100066161770526) (lf 9346855575561) (lf 9346855575561)) (lf 12684992683) (lf 1654926) (lf 134156727894226)) (node (node (lf 118208171532435) (lf 131953610063926) (lf 118208171532435) (lf 118208171532435)) (lf 3825639475) (lf 53332287348821) (lf 3449251)) (node (node (lf 6936696433977169445004) (lf 16643981413) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1414163272303001642) (lf 9298167940976811344028) (lf 3211591))) (node (node (node (lf 110511187435657) (lf 102264245534736) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 127008023060679) (lf 68727060930667)) (node (node (lf 1204243) (lf 12214255651) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 63228026183699) (lf 136905641320661)) (node (node (lf 720660063086346376) (lf 12885450816) (lf 720660063086346376) (lf 720660063086346376)) (lf 16443154581) (lf 1794139) (lf 3359007)) (node (node (lf 720663361889681550) (lf 138555109113976) (lf 720663361889681550) (lf 720663361889681550)) (lf 35738222026781) (lf 1859683) (lf 3490135))) (node (node (node (lf 13624254603) (lf 100065759117336) (lf 13624254603) (lf 13624254603)) (lf 11342766217) (lf 13490512009) (lf 1135037413930401964)) (node (node (lf 12013756563) (lf 15704809578) (lf 12013756563) (lf 12013756563)) (lf 106114751783057) (lf 1089988771796639890) (lf 1693419988130267192)) (node (node (lf 50031738740763) (lf 16107044931) (lf 50031738740763) (lf 50031738740763)) (lf 100617327796375) (lf 53332555817037) (lf 3309867)) (node (lf 53328528777233) (lf 106115557073053) (lf 6913024071) (lf 3514795))) (node (node (node (lf 17043571204107) (lf 100066027552796) (lf 17043571204107) (lf 17043571204107)) (lf 129204361715851) (lf 5436448843) (lf 132506990739632)) (node (node (lf 17044108140563) (lf 1425509) (lf 17044108140563) (lf 17044108140563)) (lf 32439284424723) (lf 14832803989) (lf 139104664395965)) (node (node (lf 120409073868939) (lf 128657491050586) (lf 120409073868939) (lf 120409073868939)) (lf 101717107974297) (lf 139103322218715) (lf 3506491)) (node (lf 106113677861009) (lf 1433759) (lf 66528037642313) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d24e0c4d30a29 0x212a4e1c83b05a2 0x27163328901011e 0x271e48086651209) (w 0x1e144e4c8310e7d 0x21b24e6c1af1397 0x20c43c249cf8a72 0x263c29c887093a3)) (q (w 0x57c0d749d3936e 0x275e031809a93ab 0x1e324ecc08f093d 0x273c4c5478d8e4a) (w 0x1c8c3c549cf9352 0x20624edc7450822 0x277e3c489dd9036 0x24ba4f0c4110dbe))) (q (q (w 0x170c2f649e382be 0x279e40d87d893cb 0x1b842da89e99032 0x25f40af893293d7) (w 0x27be4e487d493db 0x1f524f8c8311029 0x20c43bc49f39062 0x20da4fbc7d513eb)) (q (w 0x1db24fcc8b3095a 0x11cc2a849f193e2 0x27f6130861a93f7 0x10c24ffc02d0941) (w 0x1c943a3446f88de 0x280621984a28e8f 0x754501c10f13a9 0x281e1df8890940b)))) (q (q (q (w 0x142a504c4330941 0x9f44504a0b8866 0x46c28d427d913a 0x198c33389a4941b) (w 0x28460af81b0941f 0x7444244a1383aa 0xc4c0084a1583aa 0x20843b34a178432)) (q (w 0x88418287490ecf 0x28661b7834c860b 0x286e22e85e90c31 0x1b5a50ec3c10815) (w 0x4040d94a1f8672 0xcb418a4a21839e 0x28964fa87849447 0xf042068a27873e))) (q (q (w 0x15fc4a94a2983aa 0x19f2515c943128a 0x1af43514a2d8c96 0x28c63258632945f) (w 0x28ce20789cb0365 0x1f5a51ac389045d 0x227251bc8271052 0x22aa51cc3f307e2)) (q (w 0x233c0084a3b83ee 0x28fe3938824947b 0x1e2c520c7df0fb9 0x1dc2522c5b31487) (w 0x28fc39f47718e3e 0x29264f785b2948f 0x292e41388290f0d 0x5c40084a4d881e))))) (q (q (q (q (w 0x20c43e24a4f82da 0x1dfa529c7d514a3 0x20a43bd4a558e46 0x1f3252bc7410ef7) (w 0x293c4964a5594aa 0x234c0084a59918a 0x5cc0b5816f11a7 0x29444124a5994b2)) (q (w 0x23be477801094b7 0x42464c8c90021 0x231400848d791ae 0x10a438e879a918b) (w 0x110424e4a5d8ea6 0x16442c6843094bf 0x28d61c78a3494c3 0x298e2c3846b0aad))) (q (q (w 0x1b82532c8310ed9 0x29943c24a6793be 0xe82535c35114d3 0x1c8c3b94a6d85ee) (w 0x29c63a2835114df 0x1d0c539c81b0f75 0x1eda53bc50f14eb 0x29ee40a8a799062)) (q (w 0x4253ec7710e85 0xdbc4ba48c19182 0x10c253fc9411226 0x14944914a818b0e) (w 0x1f52541c9171226 0x20a44134a8594f2 0x2a261c98146950f 0x264a391c7230e89)))) (q (q (q (w 0x1d1648b894506de 0x8843bb88230e95 0xc1c38b87688eef 0x233c11747178e9e) (w 0x2a2e3c88428919f 0x1c76110871d0ea5 0xc9621483250f36 0x15523a9c7b70a1d)) (q (w 0x1af437547b781ba 0x2a3e521840e951b 0x1dba548c0df0021 0x2a4e1a983a10ef6) (w 0x4254ac6bd0d41 0x170c31a4a9780ce 0x2a6e41487c69533 0x10e42504a9d8f72))) (q (q (w 0x2a8635e86e6953f 0x2a8e4b8860512d9 0x17ca552c6570d05 0x2aa611c8aa78c12) (w 0x3ea555c3650dd5 0x3ee19d84ff033a 0x128424e80650135 0x23e453b81b2833b)) (q (w 0x11d42a84aad913a 0x22cc33188b0955f 0x2ace25c897c9563 0xefc44b4ab5934e) (w 0xefc4464ab78782 0xefc49c4ab99266 0xf444854abb9126 0x276c0d94abd90fa)))))) (q (q (q (q (q (w 0x2b0645e8010957f 0x11b413b86550c6d 0x2b0e26585188c6f 0x2b1612d82610d09) (w 0x2b1e33386651359 0x24cc457814b1119 0x1c8639088009593 0x200648286631205)) (q (w 0x2b2e47c85251211 0x18e2566c60708c5 0x1282567c29f055a 0x206c4034ad1888a) (w 0x200a569c77d100f 0x2b5e3c28ad59062 0x10c256cca4b0819 0x20a43b74adb898e))) (q (q (w 0x200a56fc80515bb 0x27d440a4a3f947e 0x1bdc38f882a95c3 0x47c008471f9032) (w 0x2a1c40b48198246 0x2b963c2840c95c7 0x1c32573ca250741 0xc3a48ae99042)) (q (w 0x17dc36f4aeb8442 0x2bbe35586e095db 0x22da578c5390dc1 0x20a44024af38d52) (w 0x2bd61638682900b 0x200e39388030d21 0x2bde4d8836f1295 0xa579caf31171)))) (q (q (q (w 0x1282386c70f0e1a 0x1aa4349470f806a 0xd444f886e295f3 0x2bf627b85a495f7) (w 0x2bfe1b6836f10e9 0x23d2580ca250745 0x2432581c8f106de 0x1c943c04b0586da)) (q (w 0x1e0631e86f88e4b 0x171a578c37315e1 0x27d441245c78436 0x19c034863a960f) (w 0x2c2e23984a29613 0x2c3603180650c75 0x18d2587c36f0821 0x1a9c3484b118c96))) (q (q (w 0x2c5635387029627 0x2c5e35383b90e0d 0x228a58cc64b0e05 0xc0434a4b1b86de) (w 0x2a062c18a80963b 0x29a41a74b1f8aa2 0x2c8e08a85169643 0x2c962ad86a70e0d)) (q (w 0x2c9e384833d0e05 0x137a594c3010741 0x44c0084b2b89f2 0x181c33e4117822e) (w 0x2cbe31e867c965b 0x1c22598c2c70d09 0x20843d84b3389fa 0x1e9259ac7910f63))))) (q (q (q (q (w 0x26456047a59042 0x11cc2ac4b37812a 0x2cee36487069673 0x9b622f845d04d9) (w 0x254259ec9c31209 0xffc47a4b3f86e6 0x2d0e21d84a09683 0x16da5a2c4390a35)) (q (w 0x2d262188b4789ee 0x15625a5cb450a32 0x11042514b4d89a6 0x2d46030849e969f) (w 0x10c25a9c4390861 0xf244414b558afa 0x2d6604c849e96af 0x228a5adc4390939))) (q (q (w 0x36428c4b5d9682 0x2d86248855496bf 0x18625b1c46b0861 0x2d9633e868304ce) (w 0x2bd256ecadd0f8d 0x13dc2184af58c7a 0x1bb419c86d496cf 0x15ec5aa4b698dce)) (q (w 0x1b9a5b5c5b716ab 0x9a430b4b6d8d4e 0x425b7c6e70dd6 0x209437c485b90b6) (w 0x2ba43c847278e4e 0x2baa3c8c4290006 0x1b5a574c2f905fe 0x4237fc6ff067a)))) (q (q (q (w 0x297411042238446 0x23c41b6885c94bb 0x2a3e54785b096e3 0x167e2cf842f0b41) (w 0x14622d0c4ad0b69 0x13f434f4b7389a6 0x2dde266855516eb 0x1baa5bcc4730939)) (q (w 0x242a5bdc6e704d2 0x1c5c1104b7d8e0e 0xea61d487048e2f 0x6bc5bfc9ef0b61) (w 0x2d865b085589703 0x1d025c1c103035d 0x295c0d84b859052 0xf040e883a1170f))) (q (q (w 0x151456e834e9713 0x1a7a56ec4b90602 0x295c1d14b8b8b86 0x2e3e1568702971b) (w 0x2e461a78a7d0365 0x1c0c19a82ad045d 0x10325c9c6eb16f6 0x299c2064b9587a2)) (q (w 0x2e5e24b865e94cf 0x1c9e2a187270f89 0x2e662fb86a70db9 0x2e6e015845f008d) (w 0x1f1a5cec6050d09 0x151c4ea8b85970a 0x17dc3424b9f82be 0x1b8c5d1c2c71743))))))) (q (q (q (q (q (q (w 0x2e9e1bd8411174b 0x1a1433e82a9172d 0x2eae4f785b49753 0x52c0d74bad8362) (w 0x20cc0e28856975f 0x2ece220851c9763 0x2d425dac5610a8d 0x294c2d84b5180d2)) (q (w 0x20225dcc545176f 0x2eee3e6868f0fbe 0x11a438d87830f55 0x19443194bbd8006) (w 0x1be25e0c46d177f 0x186a203c5b3080e 0x1b1c35f822f0c9e 0x2f160e0840c9787))) (q (q (w 0x29be1a78a6f0f7d 0x7240a380f710f9 0x29f41a74bc78382 0x242a5e5c1af1793) (w 0x193c1174bcd8c96 0x2dec5b7832d179f 0x279c2d84bd18dd6 0x178c1a947bb8f76)) (q (w 0x43c3ee87df0ee6 0x143453a81b293cf 0x2eae5d581ae97a7 0x43c53bca77035d) (w 0x2f5e30485ee97ab 0x72443e4bd98476 0x2f760e7885c97b7 0x15ac1dc81a710f9)))) (q (q (q (w 0x271a5efc6f30dea 0x1f542d88561179a 0x23cc4ea873f1062 0xf6443e4bcd913a) (w 0x15842b1890b07b3 0x279c418875297c3 0x2f845be47538faa 0x16c24f3c55b0ac2)) (q (w 0x10a23a9c10f0ea6 0x50442e479b8f36 0x143c1b2812f0382 0x1f5c3dc86e10b62) (w 0x1bcc4138829102e 0x1b0c280890b0ac2 0x8f45eb412f8d4e 0x17ba5bec22f0cc2))) (q (q (w 0x8a45e185ed006e 0x1a7c36386c316fa 0x14625bec42f0b86 0x1afc5ebc6a306ba) (w 0x22740e78bcc97c7 0x2f9e2db88fc97cb 0x2f9a5f2c3f517ca 0x49442e8be50a72)) (q (w 0x13f428c80fd023a 0x47442e41259212 0x2f8c0928bd6823b 0x2dec5e78b6e824b) (w 0x288c3754bcf8616 0x146406d8bcf17af 0xd425e7c6bf0d46 0x20ea5f1c6df0bb6))))) (q (q (q (q (w 0x27540e98bc7007a 0xd9458183ed11e6 0x271c327822f17c6 0x2bc442e8119113a) (w 0x20a440b87410ede 0x22f42b086f3104e 0x1a9c48088f10c7a 0x1b0c48580fd0d8e)) (q (w 0x2f1e27e851917ce 0xd3c2d889f30ed9 0x2f8e08081cf13e7 0x10345f2ca4b0df1) (w 0x23d25f4c3c103ce 0x7544f94beb9472 0xfb447888f51606 0x271c325890b0ac2))) (q (q (w 0x20ec043849e93e7 0x22744f98bcd03a6 0x2fa447949f385ee 0x15841f983f911ea) (w 0xdcc4e3864b1216 0x18f44f9811910ba 0x27ce28c80fd11e2 0x2e445e6c07d093d)) (q (w 0x23c447a8b0303aa 0x106c178804497db 0x140c2cf81f5028e 0xc541158331065e) (w 0x193c5f68a3507da 0x46444e89c70c96 0x444f9853910ba 0x169c28c80fd01b6)))) (q (q (q (w 0x24245e386a305ee 0x23ec09288bd179e 0x167e10185bc8233 0x80c03e8b031721) (w 0x4a42de849f0382 0x27ce07e88f1113a 0x444f98091093d 0x46447e851901b6)) (q (w 0x24245e386a305ee 0x23ec45e8125179e 0x496224849c8233 0x27ce47a83c111e5) (w 0x28d644e8a3907f2 0x1efa08cc1190249 0x3f428741258fbe 0x2f1e1408a168f7f))) (q (q (w 0xa0a5e7c2010b79 0x1be25f6c3150016 0x23cc1e483a1160e 0xbdc06f801102fe) (w 0x22f4527887d0292 0x160c27e890b0d46 0x4642ac85510ab6 0x11dc00841198c7a)) (q (w 0x2fbe28c80db149f 0x4bc2ee850906a5 0x36c36e854311e2 0x205c3b787c50622) (w 0x11dc41488310022 0x15843798827104a 0x1a9c232863d117a 0x1afc48486a505ee)))))) (q (q (q (q (q (w 0x18ac34f86c31216 0x2fc61fc889c8a13 0x240427e850917cd 0x1426315869f11f6) (w 0x14245f9cacb17cd 0x18ac34f86bf09fa 0x2a442aa450991f2 0x13f45f7850908f2)) (q (w 0x18ac45e869f0d4a 0x1e345ca41198232 0x1e3c3ba45098fc2 0x145401a85188eeb) (w 0x2fde219849c97eb 0x2fe624f80310939 0x27ca5fdc3870dd5 0x4624f9c3f507de))) (q (q (w 0x1efc0974bfd97f2 0x205c3dc86dd0bb2 0x158437988271052 0x242c35f89090d4e) (w 0x13f44808be70d86 0x13f45fa88f917e6 0x2ff4315869f0d7e 0x46608c863d11f6)) (q (w 0x2ff23dfc3c90741 0xa0a08cc11908e6 0x2f6418a43b5876a 0xa8c5e38661045e) (w 0xd4c4784bd98b86 0x17bc1af824497cf 0x2f9a1afc5c31786 0x18242f7835d0462)))) (q (q (q (w 0x1dbc1af82290cc2 0x1a45ef88271052 0x445ec863b00be 0x18f428c80fd01b6) (w 0x1a9c45e8b7d085e 0xbdc27e85010d8e 0x1a7c361890b0d4a 0x421afc1190b86)) (q (w 0x17bc12284770622 0x8a41518bc30c76 0x1dd41a94bc38b86 0x4bc37980fd105e) (w 0x23c447e8acb0ac2 0x10cc118823b0b6e 0x8bc30485ed0bde 0xd7c47c8bc30cc2))) (q (q (w 0x2df4217863d11f6 0x13f436386a7117a 0x1afc48486a505ee 0x170c34f86c31216) (w 0x1a4548412f8232 0x13f40978b770aa2 0x170c5be869f0d4a 0x227208cc8bd0232)) (q (w 0xd7e41d812f811a 0x2a4624e8bf90891 0x1bb25bbc3ef11e9 0x19344e34385870a) (w 0x2f0e08c8b7d8862 0x2f660318bc70505 0x10c45efc4970b6d 0xed603383b497cf))))) (q (q (q (q (w 0xdc11d8bc717d9 0x1b5c30685ed0bde 0x1a9431d8333045e 0x19545e185c30d3e) (w 0x46421884930ca2 0x294c2d94119917a 0x2f0e0ea889c94a7 0x193421884c91521)) (q (w 0x22725f6c119138e 0x2545f9c83b03a6 0x11dc25080110116 0x2b2c2d8850b0866) (w 0x20a43ea87b917a2 0x150c3e287c71062 0x271c325890b0ac2 0x132427c88f90d42))) (q (q (w 0x18ac249843109a2 0x12c445e8bed08ca 0x6ba04ac8fd0232 0x13345be4bd1821e) (w 0x25608c809511f6 0x1c9a5bec4c917cd 0x2af431d856b08ca 0x19345a44bed90fa)) (q (w 0x25608c8095138e 0x7040e481a110f9 0x2ffe3e9880e97fb 0x300621486b90f32) (w 0x1f64601ca730a19 0x301e1aa86ea980b 0x18342f7825d0dd9 0x302e2498a5e9813)))) (q (q (q (w 0x1b042188655045d 0x30243758c0d89f2 0xa0c31d4c0f8b86 0x137424986550016) (w 0x8ec2f74c118862 0x2e4c3834c138c1a 0x194435e843109ee 0x70405e883a9727)) (q (w 0x1f5c2d785b1095a 0x158437988271052 0x136454b8556982b 0x97c12d8c1511f6) (w 0x12642f7863b047a 0x242c3068493092e 0x13e435e8c0d0862 0x46431e88bd0d4e))) (q (q (w 0x137254bc0950b86 0x38c605c4311816 0x2542e18a970d42 0x2ffc3d04c158232) (w 0xcac01084370d6e 0x1bcc285850d0952 0x1f5441287b90b5e 0x1f143e388311052)) (q (w 0x18ec23285430e4e 0x132433088f90546 0x158460a842f09c6 0x1a2447f88f70a7e) (w 0x174c08c84b10c7a 0x1b6448280950b86 0xed42ab47c78dde 0x124c24b86550c76)))))))) (q (q (q (q (q (q (q (w 0xed62e184cd0862 0x2a5c3e386a111f6 0x242c48280950b86 0x1f1e45e81191726) (w 0x127c087807d1559 0x16ec44e84330382 0x125c1fc85ed11e2 0x30443068c130926)) (q (w 0x22f427c8c0d0862 0x23e429f80950b86 0x1c9a2ddc11916fa 0x119443e8abd0ad6) (w 0xe5c31d88f503ee 0x8b4151841706aa 0x19842dc8c09181e 0x38c26e842f09ee))) (q (q (w 0x18f429f85bb0d42 0x2e4c48585c30962 0x23f45be8095117a 0xa0a2ddc1190f8e) (w 0x18ec2ab80670766 0x10c424984970caa 0x22f42dd88fb099a 0x16ee04a85c30232)) (q (w 0x30323cac7950851 0x46404a85c31812 0x302c04a47c7917a 0x2a5e08c80e30a7e) (w 0x6240e081a910f9 0x10a4252848f0b66 0x1adc40687ff0f2e 0x1f5441286f30656)))) (q (q (q (w 0x1c9c3e288310f5a 0x148c31d84650a86 0x23e415182ad055e 0x132427d84f70cc2) (w 0x1a8454b842f09c6 0x23fc47b85610f8e 0x170c258863d0d12 0x16ec36c8905012a)) (q (w 0x22f408c8b931216 0x23d40d38bec8313 0xec41d783a7055e 0x8bc27d84f707da) (w 0xd5419684dd062a 0x303c60686a101c6 0x62447e8b7d1812 0x170c258863d0a7e))) (q (q (w 0x4645c9890b012a 0x8f40084189917a 0x155c30680670bde 0x124c24b8c0d0c76) (w 0x13641da84310d42 0x22f40c488fb099a 0x62604a85c30232 0x20ec5fe812f093d)) (q (w 0x16c42a284ad0292 0x20c43eb87c50b5e 0x1bcc41388251052 0x158435386d7067e) (w 0x297c26e412f9216 0x12c409786a101c6 0xc52097c5c30a7e 0x2b2a1dac23b178e))))) (q (q (q (q (w 0x125c24c812f14be 0x18f421884930ca2 0x62448280950232 0x17bc01b8a4e825f) (w 0xa8c30d863b0bda 0x1114122448f8452 0x8bc2f685ef0612 0x11141da45bb8c36)) (q (w 0x8ac2e185ed0bde 0x1eb622285f4876b 0x1f1e23b8011047a 0x1114413cbd9093d) (w 0x18ec1da82610bea 0x170c2dd87c70b86 0x134427c86a1091e 0x170c08c88bd025e))) (q (q (w 0x17d2097c189012a 0x420c4c5ed13fa 0x13642ab806717f2 0x10c4249863b092e) (w 0x4bc47d85c3099a 0x4be04a8119117a 0x2d1c0978be711f9 0x4be09788fd0232)) (q (w 0x18ea1dac6050dcd 0x170c0088477104e 0x16ee01784a0891f 0x123c3e3c4450bea) (w 0x1a8432788bd0b86 0x193421884d109f2 0x2542e18119025e 0x4662328a90812b)))) (q (q (q (w 0xe94097c15f1469 0x1af4381448f873e 0x27f65b686f2904f 0x454527cbdd1139) (w 0x2a5e45e80111032 0x2d1e0e981e917d5 0x119431c4b6d9076 0x2e4e2368a9096fb)) (q (w 0x1a9c37b4bdd8862 0x2ffe35386f297db 0x10a2605c15f0a8d 0x206428c47998f32) (w 0x1b5a40cc8bd113a 0x303634f86a50666 0x1032607c9e90db9 0x1b043514c119606))) (q (q (w 0x184414e822f17b2 0x127c5fc867d0d06 0x2faa5ecc46d0c72 0x2f62609c1cf03ce) (w 0x271c2188095117a 0x7540f4835e97b3 0x146408a885c86bf 0x2545b24c158a72)) (q (w 0x2f665ec8c17938e 0x57c0a683d911e5 0x2cd659a842887b3 0x18e4140835d17ad) (w 0x2fd406d8bef0022 0x2dba5f7c8bd0a32 0xfd44784c198d7e 0x57c3a98c1b91e6)))))) (q (q (q (q (q (w 0x307620788f48ea7 0x2ed43a98a39146a 0x1f7c418878b0f8a 0x15842d887dd0faa) (w 0x23d4178883a8ea7 0x4fa3eec1d503a6 0x45c07b84490056 0xd7c42e887d0942)) (q (w 0x28e447a81e703c2 0x22f40e087dd113a 0xd3c2838542822f 0x1e14418876d0f8a) (w 0x105447888f50822 0x1d4c375836506aa 0xb1c2328477022e 0xbdc35f86831522))) (q (q (w 0x25448088f91832 0x123c47941178ac2 0x123e17b826f075e 0x1f323a9caab0819) (w 0x29542a3476d8fbe 0x2b3c0aa84650742 0x2dec43e822f11e6 0x165c1dc832f074e)) (q (w 0x22f441387050ab6 0x242a1d3c2f70d7e 0x23f404a83a7022e 0x53439f81ae822f) (w 0x1e1444e8831021e 0x23d41cb841103da 0x21f416384150382 0x16dc2c786830b7a)))) (q (q (q (w 0xcb41aa88f106ca 0x45c5b78b7b0dd6 0x1a8c04a8bef11f2 0x156208bcbd90d7e) (w 0x301c5eb435582fe 0x18e42ac83af01be 0x10565f888f2874f 0x23ec45e8473074d)) (q (w 0x1afc3518095022e 0x27443e2411797b2 0x1cfe087834e874f 0x23d208bc117182d) (w 0x55420a47c59822 0x3dc28149d1829a 0x2f66031849e97af 0x27dc1d04bef8c72))) (q (q (w 0x7540af85b113ef 0x142628485b0980f 0x23d4581837b0239 0x1b0c2c68702823b) (w 0x3066381890a982f 0x23c260fc55b0ac2 0x17dc33f4c21821e 0xeb414f82829847)) (q (w 0x309627e85b6875b 0x12442db4c278d3e 0x18cc61384311853 0x309e04a81170b86) (w 0x2ed2615c5f70db9 0x20943e686f7025e 0x1de43bf88310fbe 0x15841d7848f11e6))))) (q (q (q (q (w 0xebe2208514825f 0x242c239812f11f5 0x1a943538a990d86 0x170c31984650d3e) (w 0x309c47e8117012a 0x4be097890a891f 0x4ba3bccb070ded 0x11c424888fb0e12)) (q (w 0x309c47e848f0862 0xeb4232869f0d4e 0x170c352863300d6 0x22f404a81171532) (w 0x4be302867c822f 0x1712247cb49022d 0x86418c45c58436 0x91610a82448633))) (q (q (w 0xa0a2e4c21b0b91 0x85c1434283842e 0xa1610b8284850f 0xc6a123c215048d) (w 0x86418b431b8432 0xc5610c8314862f 0x2cf23e6c2191445 0x24459b48318806)) (q (w 0x1bfe27e86fe8123 0x9d21d6c2190759 0x17343004275841e 0x180e2e686028c03) (w 0x119a35cc5d10d71 0x107c2344467883e 0x1aee2e886ba88d3 0xc1a35bc5d10d6d)))) (q (q (q (w 0x173c32443078422 0x131621084c48c93 0x130a260c4210981 0x83411b44c38842) (w 0x10de20e8436846f 0x2b0a2e0c2130b81 0x10ec56648bd822a 0xc1610883049447)) (q (w 0xa566c41f1779 0x1c6c00147198e32 0x1c4638880028e37 0xa389c7130005) (w 0x1d2411040038e2a 0x1d263a582208e2b 0x8823a5c74d0441 0x1d44110474d8e9e))) (q (q (w 0x9663ad82588443 0x10a23a7c7930851 0x1ff433444298f2e 0x1d6e3fd86688ea3) (w 0x1ce2334c7f90cd1 0x206c39947399052 0x96640d82588e67 0x1cea39ac7df0e69)) (q (w 0x1e3c39b473b8fbe 0x1cf63c7873c8e6f 0x1e723c7c8210fc5 0x20843aa47939042) (w 0x19a641086688eab 0x1e9a3cbc8230fc9 0x208c388479d9046 0x1d2641187488e23))))))) (q (q (q (q (q (q (w 0x1f9a3a7c8230e9d 0x204c38947a79026 0x1d2e409874a8e27 0xa3cac8130f29) (w 0x1ffc3a640038ffe 0x10a63ff84288e9b 0x1eca3d0c7d30f41 0x1f4c3e147b38fa6)) (q (w 0x1c663e987188f87 0x1d823ccc7d30f31 0x1e0c38d47618f06 0x85610a80108e37) (w 0x42113c2270021 0x85c008421b8436 0x86610c8010842f 0x42112c2250021))) (q (q (w 0x226c00847839196 0x1f7e46d80108fa7 0x423f1c8e70021 0x21ec00847e591c6) (w 0x1fe647580108fcf 0x423fdc8df0021 0x2411740119072 0x36006822e8013)) (q (w 0x1702007c00f045d 0x286a117c5cb0846 0x2e4c24745c184c2 0x127c0318ac08ffb) (w 0x11b431c8bf90fff 0x254247811709ae 0x30a45a4448f8ffa 0x170c31981170ffb)))) (q (q (q (w 0xe82247c48f012a 0x186434248138ef6 0x206e32f82a90452 0x1f323dfc1550f7d) (w 0x199c480435786ae 0x123c411c9031043 0x20e633389029053 0x21ee00680090431)) (q (w 0x2e5244dc3bf0819 0x38c35048cb86f6 0x125c34148db89ba 0x238e32b8b6491bf) (w 0x17ee2fd85fd14b9 0x6c2473c3fd1139 0x1c643b548eb970a 0x286e1e083a08ed7))) (q (q (w 0x2cde3708a7b0a19 0xefc59ec14b0741 0x2ef62358a909693 0x2f42409c8130e81) (w 0x13dc5ba4c27829a 0x1a8427c86a496eb 0x30be0d8889c985b 0x128424e806508f5)) (q (w 0x20045d485e51863 0x30ce2bd858d16ea 0x19f434282a90cbd 0x10c461985b6986b) (w 0x1972619c829091e 0x1c6a61bc707055a 0x30e60d9810d0212 0x151a61dc3cf0e39))))) (q (q (q (q (w 0x15ac0aa86f914b6 0x10cc0c44c3d8792 0x310635f83b4987f 0x2e9a621c4451581) (w 0x311647a885d0a5a 0x19f430285e51819 0x2a6c2a284b11002 0x274444e81b10e82)) (q (w 0x127443e807d0372 0x125c2488593093e 0x16f42db81c10ab6 0x103a623c6ef085e) (w 0x311c4144c4997ca 0x282a247c48f1866 0x277c37148298962 0x17dc623c4111417))) (q (q (w 0x312e341867d058e 0x3400780091581 0x313e25886a2989b 0x8c42f94c5185ee) (w 0x16442db4c538bee 0x123e619848f1216 0x21f462ac14d1705 0x70410181fd10ba)) (q (w 0x2e665cc867c98af 0x312262ccb070745 0x19f4342863d058e 0x14b46014c5b8c0a) (w 0xfbc6104c038e86 0x49c5604c219472 0x15f42db4c5d8242 0x123e619848f11f6)))) (q (q (q (w 0x30ce3478a3f0de5 0x143262fca5b0a89 0x14b40818545153a 0x291c3794c618972) (w 0x3f45b2863d035e 0x53463088f90a32 0x7c4101889d10ba 0x123c48386a909ee)) (q (w 0x163c43e85bd0382 0x15ec47d858d1216 0x10c448489c70ab6 0x318e4e8854498c3) (w 0x23e428c811d0819 0x1e345288c630972 0x2af437b882f104a 0x1aa427b8c6111ea))) (q (q (w 0x16f40e0848f120e 0x1634485858f10fa 0x24242ad857b11f6 0x209437b411d8862) (w 0x15144798a510792 0x23e2630c9d107da 0x3184632c4b9075e 0x29446328c6298c3)) (q (w 0x23d455e86f7104a 0x21f4485855b18c2 0x15ec47d84f70b1e 0x123c48389090d52) (w 0x474218858d1216 0x2cde0828b36823b 0x27445ca83a70a89 0x16f40e0841711ea)))))) (q (q (q (q (q (w 0x2e52630c4b906ca 0x6dc47a889d139a 0x3f40e089d1082e 0x318447c85190b7a) (w 0x123c48386eb06ca 0x15ec47d84f70ab6 0x163c43e858d1216 0x47608e843109fa)) (q (w 0x15ee1c583911899 0x2e0c2c6cb850a89 0x80c44e885d029a 0x1bda630c1c103e2) (w 0x317e1e4815518be 0x19400284490941 0x3196548847b18c7 0x1bdc3df868d0a89))) (q (q (w 0x31a64e5840c98cf 0x16da635c64f0d05 0x14040d1411d823a 0xf640a6870710fa) (w 0x10cc2884c6d8292 0xc045e54c6f8946 0xf4452686f698e3 0x31ce354856b149b)) (q (w 0x18ec63ac2a30cc1 0x217263cc63318ef 0x20bc100878d1196 0xf4463986f71386) (w 0x70435488f50ad6 0x315c0818c029197 0x21740f8889d0972 0x41428649c38406)))) (q (q (q (w 0x29be1808a6e9807 0x1a3a59bc373166d 0x2c5c3704c578d4e 0x29e43c68815081a) (w 0x1e643fa4c7b8f82 0x31fe14c8c7d8c92 0x32063a487ef0c05 0x142c641c5df0d1d)) (q (w 0x321e0328ac0990b 0x3226287807d1411 0x14645fa80d91581 0x15442aa80691917) (w 0x323e2398800991b 0x153c5a88bf91581 0x306e0878c1a8a9f 0x317a648c4831599))) (q (q (w 0xf8c0d14c5f8ad6 0x19143218a5c9927 0x5ec0bb8ac08c8b 0x325625c88f882f7) (w 0x1c1c32983351899 0x1b245bd86eb0e06 0x32663d18436992f 0x1b2461bcc370e05)) (q (w 0x32760a485549937 0x1c0a64fc1490aad 0x11cc63c4ca18d92 0x328e0a48bd098f3) (w 0x1baa652c4b10a31 0x5546334ca78d4e 0x15ac2a24c678ad6 0x1aa460c4ca9829a))))) (q (q (q (q (w 0xcf43844c198d4e 0x32b619e86d29957 0x150a657c8070f91 0x32b43844cb19776) (w 0x182433e4cad8e06 0x1c2436283e7189a 0x21f42ad8657183e 0x7845474c1f8ac6)) (q (w 0x31341ee88f51967 0x21f430482c7054a 0x16641dc867d0d06 0x32d632b87030e0a) (w 0x1c22261cb350985 0x180a59ac55b17c2 0xc04478425784ae 0x10c2301c3fd11e6))) (q (q (w 0x1c245f0c5970b32 0x21f447a83e3196f 0x21f265cc1c903aa 0xf660a683d9196e) (w 0x150a65dc5bf0d29 0x11942a14cbd8962 0x170c2588633197f 0x304c2d84cc1822e)) (q (w 0x33161748c4c9987 0x1032663c1e710b9 0x308447a4cc983ce 0x145406e84e09997) (w 0x333e21f8ccd8a36 0x1bcc37b82990c91 0x1fce3f9864899a3 0x334e21f86070bd9)))) (q (q (q (w 0x1b7437985f7165d 0x333e2168cce99ab 0x335e0a688eb0a8d 0x146266cc4b10a89) (w 0x10fc2f64cdb81fa 0x337e21f851a99bb 0x882670c45d0cf9 0x104447a4ce3879e)) (q (w 0x339e2238a0c99cb 0x3032674c2f10d09 0x170c3194ceb8b86 0x1b8c19386b899db) (w 0x1b0c264869e99df 0x33be67786dc99e3 0x1a82679c43f0be5 0x20a44f24cf58d8a))) (q (q (w 0x10b43038c3519d6 0x32426248298856 0x2faa67bc50b0a1e 0x28d267cc1c903c2) (w 0x133408b4cfb8fba 0x95c3704cfd8862 0x95e3a787ef0dba 0x15e23f7c3e51899)) (q (w 0x18ca2bcc7950fa2 0x323267fc64d08e2 0x293a646c55b09a6 0x48e54b81230236) (w 0x3382527c6091989 0x239c5814a978c96 0x1a1467487dd11cf 0x331636e86e10bee))))))))) (q (q (q (q (q (q (q (q (w 0x18f4680c7dd0d05 0x340e37b86f3146a 0x1bdc682ca370b61 0x103452185b09a0f) (w 0x33ac21681169a13 0x1e643fa8cd09a17 0x343e3ac82369a1b 0x254151842b0cc1)) (q (w 0x34462e18ced0c76 0x344e2fa845d0bdd 0x32ca602cc050b61 0x111c28d4cb3877e) (w 0x345e52481ae9a2b 0x34663ba82f7069d 0x2b0268dc3ed11e9 0x39268ec11b022a))) (q (q (w 0x38426f4d1f81de 0x71c2074d218aae 0xfbc1fe88f5113a 0x1a8c0a48a6c9a47) (w 0xde450e4d258aaa 0x119465e4d27859e 0x16e265ecd111a16 0x181c61a4d0b8ab6)) (q (w 0x3f46524d298856 0x2a1c4ee8cd49a57 0x34b6117868e99ab 0x1512697c6571959) (w 0x192c6254d319a56 0x183c2168b689a67 0x16242c284309a6b 0x18ec24b8c749a6f)))) (q (q (q (w 0x1d7413a4c758c66 0x98c376475d8e96 0x1b2c1528c4d1a73 0x2c6430287090cfe) (w 0xefc1d04d3b8c96 0x23d447988f10602 0x34f61f983f907fa 0xff401b8ac50489)) (q (w 0x34fe30285ed0bde 0x16cc51bca370df1 0x350e01b82449a83 0x180a6a2c6570e05) (w 0x350c2f6460387f2 0x351e6048d438bde 0x2da23a9c6a70ea5 0x352630283b509f2))) (q (q (w 0x302437683591a85 0xe4c47a4d4b8bde 0x353e32686329a9b 0x17b26a8c60f0861) (w 0x182c66e4d538c16 0x49e0938d1499bb 0x35562b6851f0b5d 0xed46abc4fd16d1)) (q (w 0x193433e4d598c0a 0xf043a986f69ab7 0x35760a583a28ea7 0x15426afc2631899) (w 0x2b3c3844d219a42 0x19442184acf8ca6 0xe4c3764d618e12 0x35961e0840c9ac7))))) (q (q (q (q (w 0x5b42aa4d6791ea 0x35ae1e0840e9ad3 0x1ba26b6c6051a95 0x2efa6b7c6cb0702) (w 0xf543834bbf88e2 0x1d5c11b4d718d96 0x34c669881ae8eaf 0x3134658829d16f9)) (q (w 0x1a9c36582630b7e 0x19fc2ad86ed1a96 0x192c69d8605076a 0xf9c3844b7d8972) (w 0x315a6b9c6531a77 0x2dec3f74c57845e 0x34e433f47ef8e0e 0x313269cc64b0c22))) (q (q (w 0x331c47a4d758d96 0x35de14e82f2998f 0x35e6216842f0239 0x18ca6bdc5c70c65) (w 0x8ac36a4d7d8bca 0x3132115cb6f0c2e 0x227230bc3e507ce 0xf0454743d987b2)) (q (w 0x35fe0af889c8dab 0x158c43e86170e0d 0x35cc43e4d818ab6 0x1c526c1c55b0ac6) (w 0x34042d84d85877a 0x2b6656c86f69a03 0x352a6c3c4d90d49 0x2a044134d898b86)))) (q (q (q (w 0xf0462d4d8b812a 0x363e32d8c4c9b1b 0x21f41f081e111e9 0x364619a8617189a) (w 0x16d26c9c101035d 0x156c37c4d9583ce 0x23d42938d949b2f 0x36561c3838310ba)) (q (w 0x1bca6ccc55b193d 0x2cbe2b08825165e 0x31342bd838d198d 0x2fc60ea8bf0998f) (w 0x19f4342864f1abd 0x366e1b286ec9abf 0x209a6cec6590e09 0x133454084310cae))) (q (q (w 0x236e46d869e9b3f 0x30d26d0c5c319b9 0x11945fb4da39abe 0x171c6a789c69b4b) (w 0x319a6d3c46d14be 0x1abc3a74c678792 0x129421b86f30f3e 0x36a622686650cde)) (q (w 0x29442858da50a85 0x10bc6904dab94f2 0x179463ccc7918ea 0x11cc548849d0c0a) (w 0x200430289009b5b 0x30ba6d7c9030cce 0x12c42ac81490376 0x1f543a38a790a16)))))) (q (q (q (q (q (w 0x36c603e85b10fc2 0x30ba6d9c4410bd9 0x34826dac07d0122 0x11b42184db788d6) (w 0x1e8c21284369b73 0x15c063871b159a 0x142c2a185450042 0x5ec61744258a1a)) (q (w 0x142c25885590292 0x127c5fc843300fa 0x47c5614c2f893a 0x10c4508889d0122) (w 0x127424f843900fa 0x57c25888189587 0x119423b8bb50a86 0x1f543a38a511586))) (q (q (w 0xa0a40cc5b10fc2 0xfb40318dbb8546 0x171c47a863b0c66 0x36f624f8a5f06be) (w 0xa046dfc8bd1581 0x10c4510863b10ba 0x297c21c807d0b8e 0xa0624e849f17f2)) (q (w 0x8cc11a83cf15d5 0x2f8c1a8840d05f6 0x3f468e885d16e2 0x12c41d785191202) (w 0xa0423284770a86 0x23d4698815d02b2 0xfe41f688f1113a 0x1d1c3ba8a5107ea)))) (q (q (q (w 0x1f843ea88f30f1a 0x23dc47f85b11032 0x10c240cc9071176 0x146c21c84431b7e) (w 0x36f442e84771a3a 0x36bc6d388191826 0x29761258a5c97c7 0x1a3423480590749)) (q (w 0x11fc5458d0d0f4a 0x36fe0af8b9f0a8a 0x36fc44e811f0121 0x36fe47b88ff01fa) (w 0x132c2a280911afd 0x114c6df85190962 0x2a6c54387d50b66 0x2b0c3a089c90ef6))) (q (q (w 0x10e421884e3093e 0x1b343754ac3893a 0xb9c2bd8c4d1aff 0xb4c3a487628af7) (w 0xd441e782330ec7 0x1d0c54387710df2 0xa0404e8abf0e82 0x23d442e836d0202)) (q (w 0xc74478889d0136 0xfd41fc83ed117a 0xa8c4798ac1189a 0x184456180630c7a) (w 0x10c4332863b0c66 0x1f448085c7138e 0x2fe452f8dbd0872 0x22ec47f849d093e))))) (q (q (q (q (w 0x369c30e8be3120e 0x317409442819b5e 0x132c01681bd1a3a 0x1104218851b0942) (w 0x2b62561c3af199e 0xbec346871919c6 0x150c0ae801b0466 0x34c45108351069e)) (q (w 0xbee4e48a6514a2 0xb1c1db862f0d05 0x1e1420684110772 0x2dc405f80db05f6) (w 0x3f468e812910ba 0x23fc28c8bf51916 0x11dc23288bb11ee 0xfe444e83f511e2))) (q (q (w 0x146a17dc3ed11ea 0x23ca5f1c44313fe 0x22740918b9f05f6 0x132c28c80fd023e) (w 0x34d42188be31582 0x11dc5618901138e 0x36bc6d3828108ca 0xa06485853f120e)) (q (w 0x10bc1d78da3138d 0x1bb45b486cd09f2 0x2dba140c2810dce 0x192c21882fb8d92) (w 0x10e42e386330ca2 0x325a62ec49d14be 0x338e2188c8b8b2e 0xa0a17dc42d05f5)))) (q (q (q (w 0x10c414e86c90752 0x192c341860f0c6a 0x2b0c2e389c7145a 0x2b0e6d38c5d08ee) (w 0x36bc3338db31201 0x2b0c62ec9030b92 0x128a140c53f0502 0x21c5604ac3810e)) (q (w 0xa0447e4d318116 0x2a2c3d284688503 0x6b41af8bea8f4b 0x127424f84330a22) (w 0x1a5419186ba835b 0x1b242184beb8d1e 0xb3c0888aea9b47 0x23d447886790512))) (q (q (w 0xe4c1c38905189a 0x2dec1da85f7071a 0x1a9c35886e70dd6 0x11fc28886f3018e) (w 0x12743d284330906 0x149c232805710ba 0x150c2a285230a3e 0x29446d58721150e)) (q (w 0x1f543ed87d714f2 0x12e445d88f711fe 0xd7c6658510818f 0x1f6e24e849f0866) (w 0x23d418081d50829 0x1bac6ca839311e2 0x105634786950d4e 0x1a9c2038d4d0dd5))))))) (q (q (q (q (q (q (w 0x241432186f30cf2 0x27f2203c5f70c0a 0x1e64203875b0c86 0x105411787e90f2e) (w 0x29443908807104a 0x23dc47f87cb0f92 0x148c2d98d550ba6 0x190e2d7852710ba)) (q (w 0x1c8454384071ac5 0xd7c3de87b911ea 0x15c24f81ad0f4a 0x190c2a1854508ca) (w 0x16bc291852710ba 0x23dc47f8d550b66 0x330a0d6c0c70972 0x1abc61944078a4e))) (q (q (w 0x8bc33784a90f2a 0x1ea43ce87a70eb6 0x151423f805708d2 0x190e47b88ff0a86) (w 0x1bac1b2839319c9 0x19bc33b86f30d4e 0xed43cb8c568cf3 0x1c862e989050eb6)) (q (w 0x142c28680211b51 0x209439086790b5a 0x29443c68a73100e 0x217432187cf0f92) (w 0x23fc06381ad080e 0x174c30e84b911ee 0x10ec23e8ce2818f 0x274424e87a510fa)))) (q (q (q (w 0x147c0d6c46500ae 0x36ac2a185450a46 0x187447b88ff14a2 0x150c0d68544880f) (w 0x6b630e88f711fe 0x331c6c886530e09 0x10c436486eb0c87 0x352c3ed860b08da)) (q (w 0x201c20a85bf1812 0x21740d687c914e6 0x16bc60985230a3e 0x12e420387d50b66) (w 0x22743288cb88cf3 0x16c421d808d0862 0x138c28f849d093e 0x6b62a181ad08ca))) (q (q (w 0x20343f4822f17d5 0x23d2390c4290f32 0x10cc61084a106be 0x147c2d8850b0a1a) (w 0x1f2453988070e42 0x12a4256883b035a 0x101c3ea8679094a 0x31c4858b7d120a)) (q (w 0x12e436c88f711fe 0x23e448385d30c3a 0x331a063c8fd0502 0x1bac5bd857b18d6) (w 0x32c41af86a711ea 0x142c21985df0942 0x1f5c3e48a730b62 0x6b625c85431536))))) (q (q (q (q (w 0x10441e782cd0e39 0xd941c988f5081a 0x1ac43d786eb095e 0x34343cd874f0d4e) (w 0x101e45d88f711fe 0x193c33cc2e90d05 0x1bac5bd838d189a 0x121c41d86f30d4e)) (q (w 0x18742d98407094e 0x36541a688f0880f 0x1a9c34586eb06ca 0x16b420a85e11a06) (w 0x148c293885d080e 0x201c3eb8825035a 0x2944271878d0eea 0x10c43e787c91536))) (q (q (w 0x2a44232846d0a86 0x241c25c890b1a6a 0x23e44808665138e 0xa0c36583a8835b) (w 0x1a0c14e8477189a 0x192c69c86350c66 0x31c4e385c7035a 0x142a063c8fd0502)) (q (w 0x23d429381e70f76 0x10cc1c3838310ba 0x1bb448085ed1a8e 0x240c2e48daf0cce) (w 0xa0447c84b9018e 0x3172063c90711fa 0x6b647c844116f2 0xa065408c971a41)))) (q (q (q (w 0x2da427e84f913f5 0x10ec1408dad0dce 0x300a140c473093a 0x1f450043838a4e) (w 0xd6412243a98a22 0x6b4282828086b3 0x351a0d6c0c711f6 0x34c2140c6ed070e)) (q (w 0x127c6908551099e 0x101e64d8430870f 0x101c20ac42f1b6d 0x352c30586051502) (w 0x36bc6a545ad8b92 0x15620d6c1ad0b92 0x2b0414184d50766 0x18e5f1849f00c6))) (q (q (w 0x11cc319863b0546 0xece47d88f918ba 0x348437386fb16d1 0x2a4424e842d08ba) (w 0x1a2e2e384730c66 0x1ac65408ca10861 0xecc282868b1071 0x23ec0d689010b8e)) (q (w 0x321c25040c7818e 0x6b62208a5f17c6 0x227202bc0570f49 0x11cc63c43b38366) (w 0x1e7655e8c488d17 0x112401a802b0285 0x1ea669b85568057 0x10da3dec80d17d5)))))) (q (q (q (q (q (w 0x1f2e286850b0042 0x11942a187c914e6 0x6b406e851a8fb7 0x6d20d6c3af0882) (w 0xfb43a388f302be 0x23d444e87c11842 0x1f41af808d0a16 0x27f624e849f0866)) (q (w 0x1aac3a7879f0fb6 0x1294339883b0dba 0x16c42d784ad0952 0x12e46d587d5102a) (w 0x23fc0d688f91596 0x31c48488fd11ee 0xeca3edc5d3120e 0x6f603e80fd037a))) (q (q (w 0xece21886511959 0x23ea212c4b90849 0x146a3edc9050fb6 0x1f6c4e34a018246) (w 0x1bcc2418cd08fb7 0x1a3c65888071056 0x1d6c3f88797045e 0x2c6448586a90cd2)) (q (w 0x333425884f709f2 0x18742e98441075e 0x19a6335890711f6 0x1f623f8cc2b165d) (w 0x333255ec7d719aa 0x18ea597c42d0872 0x2fae23b8b7d97b2 0x146460a81231031)))) (q (q (q (w 0x242c5f58ac10996 0x2d94326864b0862 0x2cbc2e3890917c6 0x48e47d89090cd2) (w 0x3212334c8150fe1 0x1aa43348a7915aa 0x1e5c69647f18972 0x1fc4334875b15aa)) (q (w 0x19a625c866b0d52 0x227451c83fd1605 0x20542fb8d010dc6 0x192c6d58a2d0faa) (w 0x2b2c25c86691216 0x23ec3ed812311f2 0x241c063890911fa 0x11045bc41238c3a))) (q (q (w 0x12723edc9c70cd3 0x34dc5ed47f18876 0x20ec47a83871472 0x10ec6d88b4706be) (w 0x23e424e849f0866 0x31c2398acb1033 0x48c3ed89c711fa 0x193c23980628fb7)) (q (w 0x19a42e386330c76 0x18e3ed812308e6 0x20ea334c4731031 0x27742d88b47198a) (w 0x1bcc416882b1482 0x18f4325890b0d52 0x2b2c33485c70c66 0x48c23987db00c6))))) (q (q (q (q (w 0x241c063890911fa 0x146c68e885c80c7 0x19d420841238a72 0x11b46a746698dc6) (w 0x153e070854e8fb7 0x2f6e23989fb0aae 0x11ec355847d0e9d 0x17dc032879f0dba)) (q (w 0x842f684a1086e 0x142c2868433089a 0x11942a187c914e6 0x12e46d588150ba6) (w 0x300c4fe8b6c9807 0x36ac3ea85b10b5e 0x23ec25c88f711fe 0x172447c881913fb))) (q (q (w 0x2ddc1224819920e 0x1284130802f06be 0x3925bbc5f50bda 0x6c442e814901e6) (w 0x277447a889d174e 0xfbc1fe878d0e8e 0x1f64267836106b6 0x10c456082450fc2)) (q (w 0x181c03e802f0b62 0x17b42508b7704c2 0x340451a435b8bea 0x2a1c37986f70c7a) (w 0x17dc55e86dd102e 0xd864858c350d52 0xbf414a804b15d5 0xe840c7840d04a2)))) (q (q (q (w 0x43447a83bf1966 0x1c940d781b11842 0x1f843c687470e7a 0x23cc44e81c90b62) (w 0x5b40be817710fa 0xd8454085550292 0x2b0421880bf099e 0x20041ad84450876)) (q (w 0x23fc40c846b08ea 0x23e44fe88bb11ee 0x1bda17ec9070b92 0x2b2c17e435b8d52) (w 0x31c48488fd035a 0x27a42d840c780c6 0x127423a8a0085fb 0x18c063882286c3))) (q (q (w 0xf841ee8c4c80c7 0xb2c167871c818f 0x27a608781b29033 0x1a524fec3e30e0d) (w 0x300e2588a018c4e 0xc1260ac0951981 0x10ec4f24c2b863e 0x150c25881170c16)) (q (w 0x3444232847311f6 0x1f545288063138e 0x2fc65f88d1a9867 0x45a624c465093d) (w 0x13442184c578872 0x2b04635c11718bb 0x34c263cc4450876 0x2794250860b18d6)))))))) (q (q (q (q (q (q (q (w 0x34445f5846d18f2 0x2f0c47a4c6b8b86 0x271a5e1c3ef07fa 0x2414256883b18d6) (w 0x18c47e8c330b5e 0x1e6440786b69867 0x2424619880098d7 0x10c42368cec9867)) (q (w 0x170c6d08cf1012a 0x236c5ba8826990b 0x27943058d8b012a 0x321447c850b0866) (w 0x1af42e18b8b0962 0x325e3ea8a79138e 0x16c43758b7b0c85 0x1b9a321c6bd192e))) (q (q (w 0x190c4004c978bca 0x18c47e89091866 0x1bcc35388da8c87 0x16bc0c4866f085a) (w 0x11dc3eb882518f2 0x344454d8a5108da 0x14fc4828cbd0b86 0x34422d7c8011216)) (q (w 0x30ce400866f88e6 0x1b640d685af11f6 0x16be47e80630c86 0x271a64dc4d91a61) (w 0x30fc28545af8b5e 0x1a7c46d84b1085a 0x279421d8c14987f 0x30fc35386dd0bee)))) (q (q (q (w 0x1f6453c8a5113ba 0x14fc36c88f90faa 0x11b43194c158b86 0x2ddc21d8c79012a) (w 0x170c60a85b117d6 0x1fc467e4c159002 0x30fe2e18473177e 0x2c0c50c8c530dc5)) (q (w 0x23d417b830f11e2 0x21f42c58d6898a7 0x23426c889d0392 0x30fc4004ca19a62) (w 0x6b460a88fb1963 0x18c2d7864311fa 0xd941a645af938e 0xcc01488f10286))) (q (q (w 0x2b0417b87750486 0x13ec2688c2d0f9e 0x45c04a84311982 0x27942fa860b0462) (w 0x11b423b88fb18f2 0x20042e18d110cde 0x6b447c852710ba 0x13b463546439212)) (q (w 0x11dc24f432b8656 0x1a7a60acd311582 0xcac3794cbd8d7e 0x315c28a432b8df2) (w 0x128421e8c1498af 0x44c09f4cc19a62 0x11cc698849e9987 0x23f432189c6998f))))) (q (q (q (q (w 0x209a321c5af00c6 0x2e2c04a88db09ee 0x182c2e18c85187e 0x1af437389c70d7a) (w 0x200448480630c86 0x30fe0d68aca8c87 0x23f42d789c70db2 0x11b424f45af8c86)) (q (w 0x124c33e46438862 0x332e089885c990b 0x36ca668c46d0939 0x18141da83af0d2e) (w 0x10c43078c3499ab 0x18e45f187fe99c7 0x1ffe62b84d7012a 0x3622672c4d70a31))) (q (q (w 0x10ac5c94d038c0a 0x1bb43608d5e9727 0x98c6c74d0d8dce 0x19f43428c350d82) (w 0x344630283b50dda 0x1ffa68dc9031042 0x3434560860f08ee 0x347662b84d717c6)) (q (w 0x34744818cd51041 0x33ec2054cd59212 0x1f3c1b2878d0822 0x15ec2a186eb11ea) (w 0x23ec35f8465058e 0x10c454884b10d06 0x184408b809519fa 0x340c5c98d0d0c1e)))) (q (q (q (w 0x242466a890b1a36 0x15ee2d7806311fa 0x2e4c5de85c511b5 0x32d6215842f196a) (w 0x36ba66ac2630d09 0x33ee35e86e71a3a 0x33f658c84f7022d 0x171423d8d9f0d3d)) (q (w 0x2a442188c6319fa 0xed467d86bd196a 0x33f635e86e70c1e 0x196434182a50e09) (w 0x149c42e838d189a 0x2dec67e8cfb11f2 0x24242bd86bd0dd6 0x15ee2d7806311fa))) (q (q (w 0x33ee560802f0be9 0x33f621884c9022d 0x1044388824b0ead 0x2c0c02481111432) (w 0x23dc1fa8a1711e2 0x1d5e47a82f71176 0x2752629c3ed18a5 0x227268dca391842)) (q (w 0x2c0c1e083fd180e 0x23c2603cd1b11ea 0x5244f98a3517a2 0x359a68ec5551a4a) (w 0x347447d8d1b180e 0x2272603c6a305ee 0xfe44788b030e7e 0x301c479830f07da)))))) (q (q (q (q (q (w 0xe7a187c6a305ee 0x301e1e086f90c46 0x346e21584391861 0x1ffe3ff846d19f9) (w 0x2f8c2508c870939 0x315c26b87ff0872 0x1ffe0d689011072 0x128240dc4931035)) (q (w 0x10c463c84d119f6 0x45c2e187db17d6 0x1b6404a8c5796ca 0x28e461081b2990f) (w 0x314c4798c0711ea 0x2af435386a305ee 0x1f8439287750e8e 0x1f644ee87d7150e))) (q (q (w 0x1bda629c4a100fa 0x314c4814cfb8782 0x2ea2629c5b11216 0x1a9c34f830f0bca) (w 0x1d1c3c6890b157a 0x16c43f087250eea 0x2d8c617430f98a6 0x12c46d588fb099a)) (q (w 0x1f543a38a79061e 0x2ff2187c5b10fc2 0x197c69b816d055e 0x21f424980ef1862) (w 0x227417881c90d06 0xd7c698808d11ea 0x19f232fc4a1093a 0x43c2f28a350f02)))) (q (q (q (w 0x2a1c353850f0d3e 0x1f543eb8abd14f2 0x2a1c5ff47818866 0x179431e87b90d3e) (w 0x30846748d010a1e 0x331255ec4331472 0x1c7e5a3883b0e3e 0x17945fecc851869)) (q (w 0x28d438f86a70d3e 0x23d41af81d5093e 0x20ec4858781157a 0x1c7e5e188f1168e) (w 0x1be41b283b90835 0x34042fb863d0dc6 0x1e0651c8ce905e2 0x28d42fb8b310815))) (q (q (w 0x23d458181d50dc6 0x2a1c3ec88150f02 0x1ee45398a790f1a 0x1c7c258850b0f82) (w 0x20ec42e865f0866 0x7045a38bc31826 0x1b6456588f9061e 0x2d92187c90b190e)) (q (w 0xc3c548840b9036 0x3042187cc870db2 0x23d444e8a3507fa 0x1c7e64481b28cbf) (w 0x306a3c0ca391842 0x6c40d988fb02be 0x128424e807d08e6 0x23c44f9840e9037))))) (q (q (q (q (w 0x143c342810f058e 0x20e24f9c43308ba 0x23d432f89f31036 0x242c41489010f02) (w 0x29e43f087470f1a 0x23e436c85b10faa 0x1ffc18786d91596 0x151c5c281b48cbf)) (q (w 0x3084479882982be 0x23d444e88fb07da 0xd7c046846508e6 0x20ec250849d00fa) (w 0x3c466149f3968e 0x1f741778c4d113a 0x117467086850c9e 0xfc0e08cc113e6))) (q (q (w 0x2d1c41d8c1310ba 0x128464d8c3081e3 0x30d42e2845d181a 0x217401f8a2301e2) (w 0x10ac5a38c131076 0x23e4187865f085a 0x16bc03188fd0ffe 0xf62078c57b0db2)) (q (w 0x23ec0488db50cae 0x132426984d70862 0x1f843a381bd0a3a 0x127403281230b62) (w 0x33c4218430f8942 0x2541ecc6570b8a 0x1b64187844116ca 0x14763258c56861f)))) (q (q (q (w 0x2b2c32b8b991969 0x37c6da465f8db2 0x2a042aa86a30292 0x1b0c2508c31099a) (w 0x165c38347dd8862 0x32cc1dc887d0fff 0x1d5c16388f3081e 0x17942e984450d0a)) (q (w 0x32434f86a30b8a 0x10cc285850f0962 0x197c21886c30fba 0x23e43c088f50a3a) (w 0x1f843ba87470f1a 0x1f644ee87d514f2 0x1b641878acb0b62 0x34c426b8b22861f))) (q (q (w 0xf645b2465f8942 0xf6628e865f0882 0x30c444e86571971 0x197e2508ca1011a) (w 0x1a0c5b286c5149d 0x2b2c32b8cb50cfa 0x21f419787fe8eaf 0x19641778cf9189a)) (q (w 0x1a7c2f2867d0d0a 0x32fa3eec6c30d46 0x23ec3dc849f1536 0x1344266850b1a62) (w 0x1f742e247ff8962 0x10c436187ff0d3e 0x2b2c32f84330eae 0x20ec28e83d911f2))))))) (q (q (q (q (q (w 0xc3c6098b4710ba 0x6f428d430f8db2 0x48c2d887e10e8e 0x10e4250849d00ca) (w 0x206c4734123861e 0x1a8a0dec8f51a66 0x313456086c5061a 0x17cc32c8ac5005e)) (q (w 0x20841ecc6070cfa 0x240c250849d00ca 0x30e43338c988a3b 0x23c41fa88f302b6) (w 0x36d4010889d021e 0x1364285850d0122 0x240c618851d0962 0x23dc250807d037a))) (q (q (w 0x1e04225842b1176 0x1f843a387d514f2 0x1b64565830f0b62 0x20e2010c12311f2) (w 0x11744808123945a 0x8618780210876 0xbc40dec64b0d05 0xd7c65088f51862)) (q (w 0x48a28ec42b0942 0x288c480851d08ba 0x2d1c42e883b007e 0x3c418780211826) (w 0x18c47e85af0af6 0x18e2488b668043 0x3c61dc83d30f89 0x1f5453c8a510849)))) (q (q (q (w 0x111425141238b62 0x156c5ed8800861f 0x23f4010856111f6 0x2f6a212c90b07a7) (w 0x15ee010851d8ab6 0x842b0851d11f5 0x6b4410451d91fa 0x35b22d7c8f91206)) (q (w 0x115412b465f8b92 0x20542da82578dba 0x133c2aa47578faa 0x10c40d88ac10292) (w 0x17d4303807d005e 0x35a23e2c5ed0942 0x11142858ac10962 0x11d423587c50866))) (q (q (w 0x15d443e855b185e 0x29e44e4856111f6 0x19ac2e986a90eae 0x23f4010856d0ae2) (w 0x197c48488ff11ee 0x242c28e85c90b5e 0x240c4108907084a 0x208232fc90b0a3a)) (q (w 0x141432f8acb1ada 0x147448185c90b5e 0x109648588fd084a 0x13542188091153d) (w 0x155c2358555098e 0x21f4212889d02d2 0x158447d855b0aea 0x147647e80211216))))) (q (q (q (q (w 0x1d5c56a86030d25 0x174c69f89090d52 0x19ac2e488f711fe 0x11cc2aa84b11002) (w 0x23ec2ad81690aae 0x21f44838425113a 0x15842b685710aea 0x16be47e890b0042)) (q (w 0x5a42ab84731071 0x23ec2ad857510fa 0x180e47e80210ac2 0x16bc5658d3f1001) (w 0x172428e86031202 0x22740b4855708e6 0x15d443e855b084a 0x84485856111f6))) (q (q (w 0x23ec646816991fa 0x23f4010890b0ac2 0x147626c8d68884b 0x111430385bb0be5) (w 0x11ac2668ac10862 0x16be2ab855508ea 0x1d5c35386f11a49 0x17cc3bd86051212)) (q (w 0x36d401787411392 0x23dc47f84a10a9e 0x23cc0a4866b0ba6 0x5c4560844502e6) (w 0x15c42bd88010b5e 0x21f40b4851d0ada 0x242c2b088fb0aea 0x16ee010855b11fa)))) (w 0x2404301c57b1071 0x242c2b088fb0b76 0x2ddc02111fa 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,15033811036),(21,69521130735134064464044180),(43,262473514573386303199385239579),(49,121510196502728),(72,10671505551),(74,1094505017351143598),(99,1139516821281816744),(120,792358096674445534290504523808),(125,121508719665298),(139,1094503916161794222),(140,126458200129611),(142,123708749971630),(145,156547503123621811077211596800598703620128),(146,3514711),(147,127008022913159),(151,136905372827879),(180,1135040162038136864),(189,986383986577334406),(196,9150666051479267770566),(206,891808394335355014),(214,15503909038),(222,139104396075184),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(272,14905419600110310195234),(273,92918531571846),(274,95117554827398),(275,99515601338502),(277,623997044361407792909817381064),(279,194620672491619),(283,1324114368224616454),(290,819750800968704134),(291,1035927981128999046),(299,511804786775564539325184919369362681987138),(300,127243279689435022388150280),(310,7416487435123968778406),(314,1342130966025822218),(318,1058439931279917086),(320,9187523510829667696793),(321,837765199746654346),(322,1053937981860438154),(323,1053944578930204810),(381,1139547611030405333),(382,1697910392007360544),(386,282280554095039643588122443794),(387,11289920815357093109778),(391,127007150162055),(394,837769598330101906),(395,1089973376620331187),(396,1089973376486105234),(397,1089973376620322962),(402,16617053857906804222971012032785301525),(405,517249969341432039186687935647780430217282),(426,986403780672577675),(427,837771247530205330),(428,833261599850815622),(429,14020088512500852293692),(431,783704956753944609),(432,8080642287067997151265),(449,12618009843415447429145),(450,136904768413865),(451,73148129640483476968161425),(467,2842945),(468,12618482721376321060879),(470,851278747542053002),(471,15503909074),(473,76473708765686172443377864),(474,136905574195431),(489,131956429144189),(492,42041764588988573986669798146087968906),(515,76473745650166570851860680),(517,76171477306278366437531848),(522,1089992070801309901),(530,1135030265829507104),(532,14794739153262386675778),(539,1468229558448218118),(563,1486246157188956235),(564,1486246156249423882),(567,116561857282187),(583,133605763907758),(608,12470404365078758055954),(609,2312442308819152052944432278290450),(610,12470512453668838203410),(644,309514329667067985549920043037),(654,1094495670428213395),(679,120410684637339),(700,2515266406971510306941989988876316),(701,129207650443438),(710,1292583676697788442),(719,15101075609),(720,12987016787981636993041),(726,626472924439951530761601597614),(727,601711705396713269388786221202),(733,1135030263077339168),(736,136355079839911),(738,15705358563),(739,16242229475),(740,16242262243),(765,20106703344301110340738612848971055138),(768,13282196226605860044872),(769,123160000577639),(779,1139514621251879069),(795,1058470171004756141),(801,129206844981390),(802,20771479616325677961960456857401491490),(804,13429734148749316948012),(820,931027628072796158036596424736),(823,76171292834334579537698990),(828,132506990256273),(837,76171255940846431783051478),(856,9335174027361318961352),(859,13724918087124272185396),(860,13724936101522781667380),(861,13724936103172250435636),(874,309514329667067985550121500704),(895,136355885326525),(902,14351864145614343323654),(903,10134601863),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,2312442300355490579888528234397714),(908,14942159955973048975366),(909,15089733908562725388294),(910,15089887040847405711394),(911,103373709511025554413051926),(912,4125806661722910743014263376529046391998709826),(913,3514655),(914,3547451),(915,37782916774058281973399612),(921,3449113),(922,3514649),(923,3547417),(924,3416349),(925,3514653),(926,3547421),(927,11437373169657520209951),(930,9150593972441799458873),(931,3547423),(932,14499591230488700059682),(933,14647165183078376472610),(934,14794739135668052885538),(935,14499591248083033849922),(936,217710819360870),(937,940931153109499728499986358304),(938,3186983),(939,4594118226838975922699558120440898972495134752),(941,215511796105318),(942,262473513392650549699564290058),(944,3350827),(945,277328793864097631546246447120),(947,3186995),(949,11326598117525976858630),(950,3514715),(952,3449143),(954,3547447),(955,11548112178695171801122),(956,1418702609883824188),(957,3416379),(960,103373709983951347801317408),(961,80273610948675),(966,3547457),(967,3187043),(968,2028448957264014187361744988487686),(969,3187015),(970,14647165200672710262850),(971,3219811),(972,14942313105852063088706),(973,15052993570294320398402),(974,5111598070406611396598679074111520),(976,3318087),(978,262473514573386303199385239562),(979,3252579),(980,986399382491603098),(982,127008760971399),(984,3187027),(985,3318099),(987,990912324880752787),(989,1544788004676763680),(990,990463861641951598581708914770),(991,11585118278274758623261),(993,3318105),(994,3189334633977633641538071015078133233715773471),(995,15503999111),(997,103375185313602399407587400),(998,837771247731761298),(1001,711649014735487006),(1005,132506923581645),(1007,1035908187906162790),(1009,1089951383434608754),(1010,1080944184179867760),(1011,702641815480746012),(1015,76473745668173269692678301),(1016,15503802569),(1017,14610325769466728251436),(1020,1116972981198831736),(1021,1053922586415644778),(1022,123709219758280),(1024,16108044462),(1025,1860050425496748082),(1026,3416435),(1027,3449203),(1033,1292566082363998234),(1036,123616834470152191827386402),(1037,86446866963969019050459167),(1040,15436464235),(1041,15705358510),(1043,1139547611231781084),(1044,27808651491856696255627278),(1048,1080959577744744497),(1052,15704899687),(1069,684627416971264024),(1085,810746350761476242),(1101,11806208973589243494429),(1118,118211795427475),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1125,37388432034946457593923813143611138077),(1127,963869287847886934),(1129,981864992377716826),(1131,1008886590141939808),(1133,9003105606939157643476),(1135,132505983885488),(1137,9335169526511208865992),(1141,1562766664964194318),(1143,1134987379708313724),(1248,133605361377478),(1249,557131354769409613281387831383),(1250,126453434687504),(1251,16108011694),(1252,3383583),(1253,2629919),(1254,1445673074652561430),(1255,9150621011629736509529),(1256,95663618760731),(1257,9150666047626010296409),(1258,10551947470165694996502),(1259,6420237140058287759494),(1260,13557424273),(1261,1292568830941724704),(1262,3449209),(1263,3088705),(1264,36574286156377732283760672),(1265,8264979067335235330075),(1266,1094503917638443206),(1267,9002853376764601409627),(1268,10551929453568162258958),(1269,36574286124865180886564896),(1270,8486484160886587252763),(1271,2892063),(1272,3088695),(1274,3383611),(1275,1589803657770450970),(1276,8855148803293056737310),(1277,129207382008018),(1278,1139544860908855453),(1279,13288792199),(1280,13651108587331591225387),(1281,86441553801713007995387935),(1282,708131022280062442320593084447),(1283,8855139778499468304443),(1284,1163335),(1285,1445722007819452472),(1286,118210788794503),(1287,16108011627),(1288,10551947470165694996494),(1289,86441775180659589822799886),(1290,1008885485730537503),(1291,1094477525801844870),(1292,11437526296992653131814),(1293,11585118263981107462170),(1294,11806479192865622130736),(1295,1135043461982617785),(1296,10551974489564368805902),(1297,132506654941320),(1298,2629947),(1299,1445688469694595114),(1300,309514328670813196232205615135),(1301,8154325639884241059904),(1302,139104396075240),(1303,1139547611231568050),(1304,1139543212648317130),(1305,19647258394216945615552526),(1307,1589839395187032124),(1308,1581086),(1309,5940563246797531381790),(1310,963850593868234838),(1311,3121523),(1312,3514721),(1313,2892097),(1314,1445708812874547232),(1315,3121439),(1316,1292586425543950368),(1317,3121473),(1318,37783211921949165393018909),(1320,3383643),(1321,1562802403186180128),(1322,2842939),(1323,2580767),(1324,707150362641645626),(1325,3121499),(1326,16617053857906804222948496783695994914),(1327,15503909066),(1328,139103322218696),(1329,139102919434394),(1330,3383607),(1331,36574286084320138514333728),(1332,2629943),(1333,1445686270402805782),(1334,1414228693312036890),(1335,12654984380961251581974),(1336,1292563883072208918),(1337,3449175),(1338,2810143),(1339,26599578080260235488083990),(1340,3383639),(1341,3088727),(1342,2547999),(1343,9150548936445525671993),(1344,139103053766856),(1345,9150593984536427307062),(1346,2892119),(1347,3416445),(1348,9187347831406638301320),(1349,14315123807345938333762),(1350,139104933011640),(1351,29319845722916825407553568),(1352,126458200146120),(1353,18136064257745605194104854),(1354,1139547611231699122),(1355,1139543212648112327),(1356,1094504467595583658),(1357,3416411),(1358,2842967),(1360,139104933011688),(1361,9187528005075795230806),(1362,139104395829424),(1363,1085494517078237350),(1364,1085494517078286505),(1365,16712106041),(1366,529890930916863476570406436878),(1367,120960977617035),(1368,131957100101662),(1369,8486484121853924925523),(1370,8929260079443331440723),(1371,1134992872366907451),(1372,8486340029205837258813),(1373,8929061886975671803965),(1375,19647110820264355939139598),(1376,95667310641286),(1377,111063963148427),(1378,16174620839),(1379,16108044391),(1380,8486340030308973068315),(1381,1117010367009792089),(1382,32039338462675541940060166),(1383,1139539913106604205),(1384,15503310983),(1385,3039547),(1386,3383667),(1387,3039553),(1388,37783211921949166198521888),(1389,986406530055766216),(1390,2332704912893443004169322554933270),(1391,3039543),(1392,3088699),(1393,3121529),(1394,1855518784631537696),(1395,1445688469694595098),(1396,16616688732438838669006218255830958086),(1397,2028404384168011861222355525255174),(1398,1693481561117065272),(1399,13872496542212319518776),(1400,13872496542762679066649),(1401,9298275992726473170974),(1402,16174129201),(1403,9150639008432972570679),(1404,13651153631026661179442),(1405,36573843362457421347078166),(1406,9298167940976341516444),(1407,1116976274834137143),(1408,1445688469694529562),(1410,6863008486290155315225),(1411,3121467),(1412,129207784136843),(1413,129207314727054),(1414,129207784038539),(1415,11806461178466844147744),(1416,1139543212648317098),(1417,1666466560019808306),(1418,139104060407925),(1419,139102985822269),(1420,1139544862318485724),(1421,7084261359569871495198),(1422,13651108582383788974135),(1423,1139531116342493384),(1424,1445686270402904086),(1425,968389381894381715),(1426,139100838338653),(1427,139104060407989),(1428,11585073225236054728730),(1429,1103514963975757970),(1430,132506990731465),(1431,133055538454729),(1432,16175136817),(1433,1139545411738575036),(1434,76473265796096880548749403),(1435,36574286084332234618626073),(1436,129207314825370),(1437,1139547609688088764),(1438,11584825526706189361181),(1439,9150449786876590481433),(1440,12886204480),(1441,15503794318),(1442,14430052502),(1443,95664021446673),(1444,11584848044704326213661),(1445,123709488201878),(1446,1094495120404332698),(1447,127008023068814),(1448,1269899),(1449,118211728736455),(1450,123709890977992),(1451,7084252354570109820987),(1452,13557424287),(1453,14430060745),(1454,12885426206),(1455,118211594117267),(1456,120410617782426),(1457,120410751983816),(1458,1117025214578606280),(1459,121510196510920),(1460,1135044011537268948),(1461,15101288648),(1462,95667176087585),(1463,1121530463741853896),(1464,819750799894126649),(1465,133605361377430),(1466,133605831188693),(1467,8523413684432927465505),(1468,15772377286),(1469,16712106153),(1470,129207784521867),(1471,1292586425544015904),(1472,29319845722898681519357974),(1473,10551929440923711389721),(1474,2842911),(1475,1418651476888338446),(1476,309504657042854804172140847118),(1477,1099011915513651410),(1478,1292566082363932698),(1479,1139544860908822701),(1480,16926990841650492131688462),(1481,129208053055693),(1482,11806479192865420607517),(1483,1135037413930541228),(1485,109412682498185),(1486,136905372786864),(1487,27808651491856696322809878),(1488,16174678121),(1489,16174096433),(1490,13873036977466138624049),(1491,931027632500050764523907579929),(1492,1135039612953886941),(1493,29319698112917294823981078),(1494,29319698112917294823981070),(1495,10551803340134145040406),(1496,5756068777307792465944),(1497,127008023134358),(1498,12765709902292852490266),(1499,1562802403186245664),(1500,29319845736440270149648410),(1501,1562812850090295378),(1502,1035948325181432008),(1503,1139539913509396685),(1504,139103993348301),(1506,1441240395807162424),(1507,8966176068551625236614),(1508,1292563883072307222),(1509,16926990841650492131721238),(1510,1654799),(1511,15100747921),(1512,10551929453568162258970),(1513,26599578134303431016497166),(1514,26599578080272879938953242),(1515,9003002017000365203609),(1516,13557391499),(1517,129207382007982),(1518,1058472370632294600),(1519,15906644173),(1520,139103053611165),(1521,1761415),(1522,1445724207111176252),(1523,130307229122760),(1524,309517654397557380915957006361),(1525,15772434571),(1526,1711502556964552764),(1527,129758144315531),(1528,102816014934049),(1529,783713206245531681),(1530,14430126215),(1531,1654855),(1532,1654919),(1533,136905573720217),(1534,1135039612953886923),(1536,2515308503280075497729613917339700),(1537,13651540937295543025707),(1538,29319845722928921511723030),(1539,940929335145896711482962829362),(1540,136904701657257),(1541,12765561280205473407007),(1542,9298276039463033012434),(1543,1589837196700745816),(1545,95664021446681),(1546,1058441579742765190),(1547,1139544312227045589),(1548,8707854090374562619507),(1550,11806780993964106711072),(1551,5132051341429269262949304771518555),(1553,132506990280809),(1554,16443515093),(1555,86441553801710807428620317),(1556,15101173963),(1557,282280554205729115229634494482),(1558,133605831123122),(1560,128657491853510),(1561,9298253519815964319918),(1562,1135039612953886924),(1563,9335151511563212128460),(1565,1012672734756945604285477224482),(1566,4612172457219889520669),(1567,1117019712858628185),(1568,1121529914053157077),(1569,1040440927007686794),(1570,7626978365443035687995720333975584),(1571,36573843362462369216593952),(1572,1163339),(1573,72846488039968136470396960),(1574,98967724851368),(1575,134156727500883),(1576,134156726722611),(1578,86441553801698162977775641),(1580,1715904447336759322),(1581,616566985867709920896671514656),(1582,1094490721619607699),(1583,4612208486017445355549),(1584,4564020058271003421383545512935453),(1585,1035945575664124043),(1586,8634112174271495766216),(1587,940939013525403965817992208413),(1588,1292568831210225696),(1589,2434178864865468816033824912195636),(1590,626464158657577913406034534427),(1591,12618482751613226860566),(1592,284744042757759830836367278102),(1593,309521584070549411513952895005),(1594,9298240006267967611082),(1595,76171182140359338062610634),(1596,73450914551747043317366922),(1597,849303339624973870246088081440),(1598,2271899778577775247328590166507564),(1599,2271899778577775247328590166507581),(1600,2271889873848535090615370251567138),(1601,13651113095330674655303),(1605,9335174026811160248477),(1607,131956093837486),(1608,32947139632030936394186758),(1609,76472675527300427052957844),(1610,963865985487167571),(1611,1121530463137849543),(1612,1837524727892598790),(1614,120960977616923),(1615,120960977551387),(1617,10552235715936553009183),(1618,14429634643),(1619,16711614581),(1620,12765709898993713274909),(1621,1139545411738632373),(1622,9335169527061367455956),(1623,3039579),(1624,9335147007963383423150),(1625,29319845722916825340444701),(1627,1139540461520126109),(1629,1666456664415027250),(1630,1121529913046376658),(1631,1558357077675171922),(1635,1058466320633446545),(1636,11806353092076122865689),(1637,783713756471517208),(1638,1089990971021230278),(1639,1089998118048161993),(1640,15772262598),(1641,1085494518957662409),(1642,132506721919145),(1643,27808651491841852848709646),(1644,1558361475721682970),(1645,14430126103),(1646,1121523315976626377),(1647,127008023060630),(1648,132506990485703),(1649,9298280541963685626060),(1650,133605092409491),(1651,127008022667399),(1652,132506721984657),(1653,76171477315286115515269330),(1654,1094504467595583690),(1655,931043344219167655751412547668),(1656,1139544311555875029),(1657,1044962121573015718),(1658,1139544311555596466),(1659,846853145309220565352855535686),(1660,95664021446685),(1661,14020088509750529499195),(1663,1085496717980950733),(1665,9187573055923731357870),(1666,1715924790516842528),(1667,37783211944482009621430304),(1668,29319845722916825407619104),(1669,15100805213),(1670,9187573055923731366062),(1671,1819510327235371014),(1672,76171514208777561670738094),(1673,127008761258150),(1674,127008022642823),(1675,29319845686869884500394006),(1676,1950157048700657686),(1677,128657491943625),(1679,63475173277808086433841299),(1680,8929215044004330766538),(1681,11806740461567460376605),(1682,777500098112323837167787278395),(1683,96718677800186443045756969),(1684,1135039612953878729),(1685,14429085719),(1687,76473708765689470978261197),(1688,95667310698639),(1690,1135044011537342665),(1691,121510733349021),(1692,1139547611097555113),(1693,1139540462862180509),(1694,11585338992043653046298),(1696,37782916796576829731733536),(1697,8560329705972183711912),(1698,1139544862318362829),(1700,9298280542513911357651),(1704,1121528814004502732),(1705,1121523315976511686),(1707,9298280544163245916381),(1708,9298280542513911357661),(1709,132506923630797),(1710,11584825526705652490269),(1712,9335110968169972957372),(1713,136904768495769),(1714,11806479192865622130720),(1716,990912328638898323),(1717,11806479192865622065184),(1719,1139547610493149365),(1720,1139547609687875765),(1721,1139539913106366621),(1722,9335174032306101125288),(1723,7084346957107501006992),(1724,15101239470),(1725,1090000867968205002),(1726,8707921676811948867783),(1727,136903493353653),(1728,76473560885451966210875483),(1729,76473228844061388218015835),(1730,960671696029296940649682370594),(1731,1094498968963268755),(1734,616566985867709920896671506464),(1737,10551785325735635533849),(1739,1711489362825150524),(1740,120410079993883),(1741,16712007737),(1742,1139544862318100653),(1745,1139547611365736648),(1746,614471),(1751,136904903041198),(1753,127558852821207),(1756,129206845006024),(1757,1067455377946534026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ec6198d031a21 0x8447e890b0ac2 0x199c5ed89028cbf 0x16ec565865f1202) (w 0x158447d8169084a 0x842ad88fd1216 0x146c06e83ae82d3 0x6b447c44258882)) (q (w 0x38406c8bb28b77 0x18d423b82828cbf 0x360c59a87dd8c66 0x239e41c87ff8c96) (w 0x16ec48085c7138e 0x840b488fd11f6 0x27ce3ff89c68b77 0x97c2f94a358b8e))) (q (q (w 0x1b2c3058463189a 0x360c64587ef0862 0x97e2b1887d0ab6 0x29e435388150db9) (w 0x17dc13087cb1b02 0x2a2c2fa85ed0f26 0xecc656844b0c56 0x157c2ad88f711fe)) (q (w 0x174c48384b90aba 0x19d436e43b39212 0x20143c68817081e 0xf8c34788f51016) (w 0x18ac3848c190772 0xecc21681890b7e 0x842b1887d0ab6 0x241c2dd84b911fa)))) (q (q (q (w 0x2424482816911f6 0x23ec24e846d04be 0x97e47e802102d2 0x12a42ff8c0f0b69) (w 0x2a2c3c987ca8767 0xee41f18c1c8bff 0x1b7435387070f27 0x12a433986770e42)) (q (w 0x20143ec88150b6a 0x1ee45398a790f1a 0x97c219850b0f82 0x1bbc2ad88f711fe) (w 0x158c43e855d0abe 0x16ec25c88fd0042 0x5a430e88fb120e 0x202212fc9050ba6))) (q (q (w 0xb1c3c944a9824a 0x1824405867f0f1a 0x1c2435386170d1e 0x1ffc3258b190b7e) (w 0x158c43e855b04be 0x16ec25c88fd0042 0x28d40b488fb120e 0x23ec47e802102d2)) (q (w 0x31346b7824484bf 0x1a1433e825b0552 0x18142f685ef088a 0x1fbe2178d2e8e43) (w 0x36043c986091661 0x1e343ab86a70e0e 0x10cc28587c114f2 0x23dc47f87ef1862))))) (q (q (q (q (w 0x19ac2b1887d0ab6 0x174c40087211212 0x1724010855f0aba 0x241c47d84b904be) (w 0x28d647e81690b76 0x1c2436786591899 0x181c30b8d810862 0x158c43e855b0c12)) (q (w 0x240c51a8820949f 0xe54376425f84be 0x360254fc60d146b 0x200255ecd831aea) (w 0x2af42e482810c0a 0xa0647e8021153e 0x8447e89f302d1 0xa0448085c71072))) (q (q (w 0x97c565852710ba 0x23f447d85bb0a0a 0xa062bd825f82d2 0xd622bdc43b1aa5) (w 0x17bc3748445158a 0x10c430286c90bda 0x20021acc57b080e 0x1a341d045bb8502)) (q (w 0xefc2b9877b0eae 0x23cc43e87411392 0xfd40b681b111ea 0x914560889d07de) (w 0x23fc03e802f0376 0x12d42e988fd11ee 0x2abc48381ad11f2 0xd6448485550292)))) (q (q (q (w 0x156c258855108d6 0x5a42dd866b0042 0x17b42fa826104be 0x6ee25082810b92) (w 0xc7c145827315d5 0x10341d083a304a2 0x23d408683bf081e 0x1c9453c8781035e)) (q (w 0x1f843ea878d0e8e 0x27ce45d88f711fe 0xe841b2868d14cd 0x23d420083bf06c6) (w 0x27244fa8a790f02 0x31c200478191e6 0x1a9c1b2870706c6 0x1e0440a87570dc6))) (q (q (w 0x23dc47f85f70b82 0x6b447c84b50ba6 0xd644848149120e 0x19ac14085c908d6) (w 0x5f40bd85510b76 0x21f42b980df01b2 0x6ec2228ac102da 0x156c2588555155e)) (q (w 0x8447e825f02d2 0xe843468256818f 0x1e143c489f513ba 0xfbc47a83bf1a46) (w 0x31c3428d43058e 0x12d42e988f711fe 0x172423583591212 0x16d42b985bb0cd6)))))) (q (q (q (q (q (w 0x21f40be88f313e6 0x22745578ac102da 0x15440dd844502f6 0x156c25885550292) (w 0x240c25e81690042 0x6b447c89070502 0x17ba063c8fd04be 0x31c0bdc609158a)) (q (w 0x31e14085c90b76 0x16d422684850bfd 0x29cc3ea84e30a16 0x181c3a189c90862) (w 0xff444e88010f8a 0x17b4130802f048a 0x23f447b88ff0bea 0x23e42e980210ab6))) (q (q (w 0x31c14085c9035a 0x127423584750942 0x96c12241bb84be 0xc04500839e84af) (w 0x23c41dc80f111e6 0x2ebc07e836281e3 0x185c626887d065e 0xd9434285c10c12)) (q (w 0x23d4207840d058e 0xfd41f7889d11e6 0x19641dc80f107fa 0x1d5c3538c190e0e) (w 0x24243f7843109c6 0x200433184850e42 0x1c9440287d90b6a 0x29cc53c878d0e8e)))) (q (q (q (w 0x10ec28587c10f72 0x23dc47f81bb0866 0x5a4010855b11fa 0x17240d688f90ba6) (w 0x31c48382811206 0x31c2d68aca818f 0x5a447e81ad0502 0xa0441c40c784be)) (q (w 0x3132063c0c71202 0x344c19985ed04c2 0x45c352869f0876 0x15ec04a40f18b86) (w 0x16d20ddc5c3104e 0x1f6440a8cef0ce6 0x1e645398a79101e 0x25458a425f8bfe))) (q (q (w 0x242412f844b0766 0x23e407884b10376 0x170c3ff8905035a 0x156c47b88ff0ba6) (w 0x15742af86890dde 0x23f447d80211b06 0x28b204ac169018e 0x1a5c30b81170c26)) (q (w 0x1ffc3258b190e12 0x45e2b1887d0ab6 0x23ec08b8095138d 0x23f40108169018e) (w 0x150453686a2812b 0x27d453c850b0962 0xee43c988f30f0a 0x10c4361870713ce))))) (q (q (q (q (w 0x1a14219843b058e 0x158c43e855b1862 0x2544008c1f149e 0x840b488fb018e) (w 0x6ee0d688f911fa 0x10c432b882716c9 0x17146788d1b04bf 0x318c217847a8503)) (q (w 0x97e1408a9104be 0x25448181bb1041 0x1af45bd8d80812b 0x31c47d8c3f0377) (w 0x23f404a802102d2 0x271c08b828086b3 0x156c0dd8acb06b2 0x8447d80c702d2))) (q (q (w 0x154204ac09511fa 0x6ee2358a630a9e 0x2540638cb102d1 0x11141218aa68503) (w 0xcbc5608315189a 0x155435183ab01be 0x153c2d74243955e 0x1c1c32c824309b2)) (q (w 0x1a5c1ec42438e06 0x127425085ed08ea 0x6ec218843b0c0e 0x156c14082430d86) (w 0x31c04a81690042 0x24043018094818f 0x10f42504095818e 0x5a62208360818f)))) (q (q (q (w 0x90e21884cf1ad1 0xe1c23a846b1582 0x2ddc5a384451076 0x34a45ed85c902d2) (w 0x21f42ad8bdb07a6 0x158447d80950aea 0x208c47e80211216 0x158447d855b17b6)) (q (w 0x5a647e80211216 0x127c25084751885 0x34c40488bf28503 0x5a428e82810123) (w 0x158447d857510fa 0x254010855b1216 0x331c41c435991fa 0x147404a8b471076))) (q (q (w 0x5a42ad857510fa 0x84485856111f6 0x5a61ac890111fa 0x15221acc4b90a19) (w 0x12842328441192a 0x30544004361893e 0x25404884a1088a 0x304c665409191fa)) (q (w 0x524636889d037e 0x142c3dc8a9b06c2 0x10ec47c84310972 0x128423684330882) (w 0x4fa1b1c1c1093e 0x68c0d480d90156 0x73c42e80ef0157 0x23447a889d07c6))))))) (q (q (q (q (q (q (w 0x244400836306be 0x2542d581c10ab6 0x23ec2b1887d02d2 0x2db448388fd0042) (w 0x185a048c8fd012a 0xd8e05c80b704ca 0xe1e5a88073034a 0x1c221d5c4b90a15)) (q (w 0x10c4249849506c6 0x10e42218ac1117a 0x10cc1c383ab11f2 0x271a1b1c49f0942) (w 0x11b463c40918122 0x127c25083871002 0x156c0b480950382 0x3c432e43b38042))) (q (q (w 0x6a40708499055e 0x3bc1f187090346 0xecc1af8d3111ea 0x2540e08c1310ba) (w 0x5a447e856310fa 0x2db44e380210ab6 0x23f447d80950122 0x227408981be8123)) (q (w 0xd84560814902be 0x239a078c4a1088a 0x2a6c07889010b8e 0x7041b183870f72) (w 0x241c609885d0b56 0x21f40488bf111e6 0x156c0b488fb0ac6 0x3c647e80950042)))) (q (q (q (w 0x23d407783e30155 0x156c078835f1a62 0x23ec2b1887d0382 0x5a4609885d0042) (w 0x97a055c8fd012a 0x45c2ad842b183e 0xe1c23d40f191f6 0x293c12f4113893e)) (q (w 0xd7c47a8ce908ba 0x45c0788c310226 0x2445a3883b0156 0x156c47d856310fa) (w 0x23f401080950382 0x90c140409182d2 0x324a055c4a10876 0x34c447a816d01de))) (q (q (w 0x2ac41040f186be 0x3c2055cbdb1206 0x21f4609885d0382 0x21f40dd80ab19f2) (w 0x2540b4809119f2 0x2db447e80210ab6 0x16f2010c09511fa 0x256010809183f6)) (q (w 0x1452055c6a914cd 0x2f4a078c43909ae 0x82089c1030972 0x16f401041178b6e) (w 0x150c54e851082d3 0x18bc50b83b68377 0x271c61a867d08ee 0x23cc0dd84b9120e))))) (q (q (q (q (w 0x10f447c8103173e 0x10cc21d843908ba 0x47424f84a108ca 0x145a0dfc85d0042) (w 0x674003802d09c2 0x369428842438872 0x1d0c54d8a730a86 0x40c25c81b30e82)) (q (w 0x35e4344824311f2 0x1f444e88fb0042 0x10e45f1819c84bf 0x10341e583068503) (w 0x23c45b887691722 0x12ec0ae83f50006 0x2e7c2a1854711e6 0x12740ce84650026))) (q (q (w 0x1d0454d88bb11ee 0x40c0d989c90f0a 0x2422001c89d10ba 0x271c61a852d1a1a) (w 0x10cc21d845d155a 0xa0447c81030006 0x6fc03e825f120e 0x7dc47a889d10ba)) (q (w 0x7f40c8819703d6 0x47447d81690382 0x45c2ad85930b02 0xe04a890b0042) (w 0x168c2488a5f138d 0x846bc85b70006 0x297c3448d7a8027 0x4c33e8b651b5e)))) (q (q (q (w 0x12445ef842b14be 0x35e42db80030b46 0x29541d140138042 0x24246be8b68812b) (w 0x1a2448288011196 0x10ac548849d17be 0x35e42db85a30922 0x15ac0b484b918c2)) (q (w 0x23e443e890b11f6 0x45e00180210026 0x1a0c48482c718e5 0x318447a81171ab2) (w 0x4c47c8a910972 0x168c2158bdf0922 0x15ac0b481c10b6e 0x21f40108d7911f6))) (q (q (w 0x4e48586890006 0x145208bcc8f0939 0x47421c849d0a96 0x20020b4c0210afa) (w 0x5a434485c70d16 0x65e00980210b6e 0x4740cb843b022d 0x8400985b70afa)) (q (w 0x240c6948820822f 0x10e424e8473032f 0x676010857d023a 0x34d20dfc79d11e9) (w 0x2774622425f8d12 0x20ac0f881ed0f1a 0x2c437989d7105e 0x171c342863d0c76)))))) (q (q (q (q (q (w 0x127c21d845d19c2 0x1a242398bf9093a 0x24240cb86a90382 0x45c0ce88f904be) (w 0x16dc2ad857d023a 0x242c01080130b7a 0x35e42d185b68027 0x241c247842b0006)) (q (w 0x5a408bc0210026 0x271a08ec0210b6e 0x4c48381170cde 0x343467141699002) (w 0x2ab20cbc42b0c1e 0x217444e852d0206 0x23e40e0820303e2 0x1a1431e82c7037e))) (q (q (w 0x10cc22e8ce100fa 0x704485849d093e 0x34a42e28c0c833b 0x24240ce84730a96) (w 0xc08e8169032e 0x4c4838117091e 0x35e42db855b0b7a 0x10e428a40038042)) (q (w 0x206c44e401389a6 0x1c944e3843b1a7a 0x27442a287cf0e8e 0x23e440084b90382) (w 0x156c2de88fb165e 0x165443e890714c2 0x45e00180210b6e 0x183c33e86fb0dcd)))) (q (q (q (w 0x842db8a61023b 0x23e20b4c1170006 0xbcc4e181f10486 0x128431a80b1053a) (w 0x184c22e86830b8e 0x23ec516864b0c0e 0x16dc53085bd120e 0x45c01080031af2)) (q (w 0x208208bc1691212 0x45c4818c310876 0xc2db8a610b22 0x2e1440d41178042) (w 0x6e4232889d0a8e 0x23e4250849d13a2 0x123c47d81ad0876 0x156c2de81c1022e))) (q (q (w 0x842db859510fa 0x5a640089c70006 0x6e42a388eb1139 0x119403e81c113a2) (w 0x28b422e849d0942 0x21f42ad85bd11f6 0x123c0b485b70b2a 0x65e0018021022e)) (q (w 0x33842e286fb11b5 0x65c61884390876 0x123c21581690b6e 0x840018d79022e) (w 0x5a62bf85b6822f 0xe0108003022e 0x10c2010c6cb0dd5 0x4045c8411789fa))))) (q (q (q (q (w 0x6763628706832f 0x15120d6c49500f1 0x170c0c441b982aa 0xcc06e8214837f) (w 0x90e2b086d483e3 0xc92140c27f0c71 0x94414a848909de 0x1422179c18f031a)) (q (w 0xdec49143258aea 0x15845228d6a86bf 0xd8e2e1863a86c3 0x146a1c3c3c90df1) (w 0x2f946b543b38886 0xf66239891487a7 0xff629c837b1a11 0x10f60ab815b0e35))) (q (q (w 0x123e1bb83cb0819 0xf2c20683270ded 0xf045808d6a864f 0x5640ae8718892b) (w 0x164c2c784308a13 0x32ca2a0c5b70a2f 0xdd4206454f8ac6 0x165c59d43758776)) (q (w 0x163e23689d88afb 0x164e007800d1181 0xbe01782bb04ad 0x2ee212bc2bd0d05) (w 0x242c942bb8ac6 0x16b61ff88f08b27 0x128a09ec2090279 0x16b444f42098126)))) (q (q (q (w 0x1be457a840e8b5f 0x170631186f48b77 0x17fe2ab80e10aa1 0x227a301c3e50e0d) (w 0x17ba30bc90f07e6 0xf04055466f8472 0x1b5604c84a08d17 0x1c862a48a9d0a15)) (q (w 0x2dc05c82651735 0x69406981a88eaf 0xa9415487088ed3 0x91e13082468f03) (w 0x1e4e67685c318ed 0x1e764608a171b0d 0x1f1618586c10d41 0x2302152c2a50d05))) (q (q (w 0x6c23ffc0d916a2 0x10ec218481b829a 0x21e2411ca631043 0x22c250483983be) (w 0x2a042aa483b8886 0x22ee6ab86e690fb 0x2da2465c3010d21 0x2b7c1a8422b8456)) (q (w 0x1bb435383650d1e 0x7c428d48e78dce 0x8c457d48f38a2a 0x23ee2f685f50bee) (w 0x103a47fc2d90d05 0x29ac20849019602 0x241606d82189207 0x1a7c484c3330629)))))))) (q (q (q (q (q (q (q (w 0x134c352490b8d4a 0x1a7c19986a49387 0xc5435249d189a6 0x240a4e8c4d313a2) (w 0x984122490386da 0x103a2f6c5ed0bea 0x5024ebc3bf03ba 0x36ec31949e781de)) (q (w 0x11042fa49f38c76 0x293e22f813e9403 0x18ea535c43f0861 0x12c434a4aa788e6) (w 0x1c1424b859c955b 0x2b4c349459d8e0e 0x2b061808692957b 0x1194565c63d0c71))) (q (q (w 0x2bd6180834c95a7 0x2baa57dc4410a35 0x146a580c4230b96 0x9bc5654b0388ba) (w 0x137c27b85569597 0x2b8c37a44df86aa 0x30d422e84a095c7 0x2cd630285ee962b)) (q (w 0x2cee17c83c3073d 0x11225a3c43b14c1 0x39c0c64b6988ba 0x183c33e40e782a2) (w 0x194c1eb870482a3 0x2dec3e6832d10f6 0x1a8434f80e30dd6 0x124c31d43d78d7a)))) (q (q (q (w 0x43c28647cd8c6a 0x228c0e9884096db 0x52c4484b71928a 0x18d25bbc9371166) (w 0x28545b84b998c9e 0x2e425cdc1c1017a 0xfdc0014b91821e 0x3400487e29787)) (q (w 0x3400488c497b7 0x343e94bdf801e 0x1b7a5f2c00f0012 0x3c4644ae395c6) (w 0x1b825f8c009001a 0x5e446442fd85fa 0x170c2fa417582ea 0x2fce2e185ee82f3))) (q (q (w 0x23fa369cb330da5 0x194c31a4b338cb2 0x1b4c3684bff84ee 0x24bc2b188808da3) (w 0x303e325867e8da7 0xd62608c4cb0861 0x125c32e47bb8f76 0x30563538c4e9827)) (q (w 0x3066215842d0b45 0x304e3828c130e0d 0x306e28c8bf50251 0x307616e82d917c9) (w 0x1f4a60fc2771731 0x16da043c0870116 0xbbc5f24c2196ea 0xfc09f4c2f85d2))))) (q (q (q (q (w 0x192c6558b189867 0x30e6302867e986b 0x1c12152c6590549 0x22c21eac6cb07aa) (w 0xed461fc8af0cce 0x310e1ea864b0d96 0x3352622c6cb0dcd 0xfb44514c4f8c22)) (q (w 0x184466a86ec98a7 0x310e6218be518af 0x130a630ca610e0d 0x122407484530a4e) (w 0x6342d985b10602 0xe840dc80e7031e 0x27d452887391482 0x10343c287870f16))) (q (q (w 0x22a443c83bf02aa 0x1c1c2ad8a8117c2 0x227c63088ab03ce 0xe341c088a310b2) (w 0x22941b283350716 0x39e30786cb115a 0x1baa630c64b0e09 0x2f943658c4501ce)) (q (w 0x39e62188a118ae 0x1552621cc1d1139 0x1584454417382e6 0x29040b985b118c7) (w 0xf4440e88a110f2 0xdec53386e10782 0x2c4f9417383ce 0x8ee11d8239062a)))) (q (q (q (w 0x1a943608bc717ca 0x2f92636c5c30d3e 0x31ce2e186c11812 0x38c3e985c317d5) (w 0x11142e18c730d42 0x1f4c2368c5c98e7 0x31cc151827b19da 0x1f4a62ec43b088a)) (q (w 0x1f3423b843109a2 0x11142e18c5d0c76 0x18342f74c5d8876 0x19546368be518e7) (w 0x10c43e6846d19da 0x317434f86bf0d82 0x195621d84450b86 0x1514290852900ad))) (q (q (w 0x29e4528850b0a86 0x21e42b586f3104a 0x136407088a9034e 0x12c445388ad114a) (w 0x142e5f587d280af 0x1a9c36b833d00ad 0x142c26c80d711b6 0x126432888b9181a)) (q (w 0x11b4676863d092e 0x170c30e842f08fa 0x13442854057916e 0x8ec2f7450b8b86) (w 0xa8c5e38be50c12 0x170c676863b0f26 0x1efc57086dc8477 0x69c6a188790bee)))))) (q (q (q (q (q (w 0xa0c1d682290542 0x1a02150c8a105ee 0x307c60e8be50c12 0x2f92150c62f0542) (w 0x14941508b9902f6 0x5ee23b85b71156 0xabc15681a710f1 0x22e431e8661187a)) (q (w 0x9dc30d8d428543 0x14e40b943ad8452 0xfc442c88ab1146 0x9a413581431842) (w 0x2f9414182390bde 0x5ec1508a99075a 0x241418880df1142 0x119423b87d3142e))) (q (q (w 0x1b0c45488b90476 0x27ec35386c70a02 0x2dd4616850b0d3e 0x195445b80570862) (w 0x1104222843b114e 0x227202bc4330b86 0x1f4a0b9cbe504ee 0x2cda0bdc4d908f2)) (q (w 0x181c218423b8a5a 0x10ac3c942a18c9a 0xeb636282a10c36 0xc243508c2d0d82) (w 0x9ec67685ed17ca 0x984002806b04fe 0x15c4f285c30bea 0x38c12087d284f7)))) (q (q (q (w 0x1f1434f86a10506 0x90414143098d82 0x1a84071830b0fa6 0x1b1c1d6430b8d3e) (w 0x18bc5f283090616 0x170c2fa82610546 0xeb613d805713ca 0x8fe11f83f50505)) (q (w 0x158443c8a3b0345 0x15242a181550ab6 0x22ac10188a28a03 0x1b7c292836f0282) (w 0x14043e489dd0dba 0x22a4453823b10b2 0x1f4c0bd84d701c2 0x227c44e824104fa))) (q (q (w 0x22e425881f1047e 0xce419f86c5181a 0x22dc35386c7067a 0x17d411683090616) (w 0x15c4f285f70b86 0xeb4676846504f6 0x170c2fa826102e6 0x1f4a0b9c05713ca)) (q (w 0x17d444e824108ee 0x170c0b9863b00ae 0x2f941868c2c82f7 0x17d41308b990542) (w 0x5cc31a805713ca 0x6fa11fc17b0b86 0x10c20dfc42d0d7e 0x194c0df8c0d0c16))))) (q (q (q (q (w 0x38c186869f17ca 0x15c4f285f504c2 0x170c0b987cd0c6a 0x1b5a0bdc23f02f6) (w 0x19820dfcbe50ca6 0x182c0df822d0d8a 0x5ec3508c2d0862 0x5cc31a87cd047e)) (q (w 0x15c4f285f504c2 0x11cc24f40578b86 0x5ee25c81ba82e7 0x6fe49d852d10c1) (w 0x8fe491852d10bd 0x9ee292852d10d5 0x9ec43a85271325 0x25a429c886684f7))) (q (q (w 0xc2629c885884fb 0xccc34d80e30631 0x9ec13e89748617 0x9f651f86f484f7) (w 0xc664c6852710dd 0xeb643985271321 0x174280c49900f1 0x1760d181a90e12)) (q (w 0x1a7c06d835d1211 0xd7661684c90a32 0x1a52285c0571169 0x148625c83590952) (w 0x127a32ac42b1629 0x364a340c42b08f6 0x1d843d547c58386 0x20dc0f488aa913b)))) (q (q (q (w 0x19443844909942a 0x285607a814693cb 0x23c2367c6cf0861 0xe3450a4a1787e2) (w 0x186423081469477 0x6b602f81ac95c3 0x34c258ac3ef142d 0x24245b84b37811e)) (q (w 0x21e04680869213 0x3152046c00f10f5 0x84c580487b8386 0x130e21084c28427) (w 0x1e92580c5d118d5 0x6ac5cd47a5883e 0x2e6e2158bbc96e3 0x17ea322c5cf0c89))) (q (q (w 0x79c1fe45fb8b9a 0x1c4c395808287fb 0x30b436b86a0977b 0x31561718684978f) (w 0x2b6262ec47313b1 0x156c2aa4c6b87a2 0xdc2f4824698db 0x10cc2328720806f)) (q (w 0x76c44145e9893e 0x17bc689861a8e43 0x25c04987d298ef 0x321604b870e98f3) (w 0x1982643c3c906b5 0x1fe2644c6350f9a 0x322e004800d001e 0x32364b986a912ed))))))) (q (q (q (q (q (q (w 0x4a20c1c0d90305 0x296c37b4c8f81b2 0x18b433f4c939952 0x325625c868e8c5b) (w 0x1b4632c86d11b39 0x24006800f0435 0x328600782149937 0x32ae44a856b1309)) (q (w 0xc3a658c6a91245 0x134c34f430f812e 0x32d62698bf49967 0x31b21aac47906a9) (w 0x28fc1ad4cb98962 0x151460a86f6947f 0x330633288ae982b 0x22c2661c4731521))) (q (q (w 0xd3a662c8b500ae 0x9f43484cc78602 0x332e1ff885c84fb 0xe925c7cb8f0e0d) (w 0x15440a484b1157a 0x243fd4abd8aae 0x85a66ac00f001a 0x19fa677c00f0012)) (q (w 0x1bb267cc6e90dfa 0x2a942184cfd8c22 0x1bb430786eb0d92 0x1c1433d86e89a03) (w 0x34260a588889a07 0xfc46ba8d031a01 0x340668082e719fa 0xf84626c3f11899)))) (q (q (q (w 0x1d0a681cd0107ba 0x57c6844d0d900e 0xbb43088cf89a13 0x1c12176cd011a06) (w 0x19646264cf98dca 0x340617683910716 0xbb41c8838b1899 0xe465b38bf48717)) (q (w 0xbb433f86e51b39 0x34041c583e105ce 0x43c080886685db 0x3c00488d68717) (w 0x57c43c43e1801a 0x5344404c4d82aa 0x217c08189129a03 0x73c4244d038716))) (q (q (w 0x243ef4d118396 0x2f6a68dc00d001e 0x43c1a84bdb801e 0x348e0a587c49a3b) (w 0x1032696c9cb17a1 0x9d2697c36d039a 0x34c61cf83a100aa 0x85a24cc4990cc1)) (q (w 0x4a2699c1150236 0x2c002838d0702 0x34f6331898e800b 0x1dc2cd4d3f931a) (w 0x2b022cdc1a3033e 0x2c18a4ac18972 0xf442b58c929a8f 0x352e0f685bc9927))))) (q (q (q (q (w 0x1f6204ac0950a8d 0x340c6384d4d8e66 0x198c4b84d4f9226 0x19646aac96f1aa7) (w 0x35ac4a04d579ae6 0x16f416381c103fa 0x357e24e845d0d0a 0x1e1445389c91421)) (q (w 0x16046af81eb12ce 0x16f40e0849f00fa 0x35ac20c89409abf 0xf2437c882f0f1a) (w 0x338431e8d5f110e 0x7042db855b058e 0x10c422e86850b7a 0x1fd43244419893a))) (q (q (w 0x30ee1e58c3a9abf 0x359e2b8856d0f35 0x8da3d6c2410f59 0x2bd400f8d31043a) (w 0x27d45328cc70602 0x35b600f82369ad3 0x35be1b883690e39 0x232a6bac4651815)) (q (w 0x25b2465c973191a 0x22c5684d7b8b86 0x1c543aa82368117 0x2a626c0c01f1afb) (w 0x14744434d8384ee 0x156c2b0857512ce 0x362e2b085b29b13 0x359a6c7c4730bfd)))) (q (q (q (w 0x2fe451e4d918e36 0x36561168bc69b27 0x2fe26cec47503e1 0xa5c63e4d9f88e6) (w 0x1be4272847f08a6 0x20942a285b30b62 0x1dfc4fa876d1482 0x57c24a83a3012a)) (q (w 0x2560ea83c10ac2 0x25b224ac15b0e19 0x16f26d0c5c30cca 0x1e142068da58382) (w 0x155a6d3c3c113ea 0x259c2c0814908e6 0xf046d383a302be 0x18143744da984de))) (q (q (w 0x36b633289709b57 0x28a46d7c6eb14fd 0x342c1ad4db19282 0x1bac685c97312ea) (w 0x20946d8896903ee 0x27d43c28d2f10ce 0xf044b98301073e 0x1ba26dac9131282)) (q (w 0x29fc33186671546 0x127a6dbc9411452 0xd946d74dbb8582 0x1a843188dba9b5f) (w 0x6c0d9463192de 0xe8c21e810b06a2 0x359c4e48a6513ea 0x103456c85350f0a)))))) (q (q (q (q (q (w 0x25544ba8a7f14ce 0xf0448988cd12d6 0x31ca6ddc94103aa 0x252639c5c30472) (w 0xb040b940958cca 0x255404a89671b7b 0x25b44b7826f12d6 0x36ec36088cf18e6)) (q (w 0x9bc4a086310d4e 0x1fca04ac96f04ee 0x19c42b887f38e96 0x1a9c37a86f7052e) (w 0x1e144128db1081e 0x27d41b2836b06ce 0x25cc180839f1452 0x23344b581d5012a))) (q (q (w 0x9bc4a083c11226 0x369c6ae8886812b 0x25bc13783c11b52 0x229c4a086c114fe) (w 0x170c6398bc69abb 0x1bbc61286d69b4f 0x9a43428dac984b 0x12841368bdc9b53)) (q (w 0xb0461286bf1b52 0x9dc46782bf056a 0x233c6d3896d12de 0x18c413b86ef1aba) (w 0x25bc453809512d2 0x1a0c317849e84db 0x199415a82c112e2 0x2f14685463192da)))) (q (q (q (w 0x1baa5e2c94114fe 0x30965e28bdd871a 0x1e144128b7b1789 0x25cc180839f13ea) (w 0x342e48989410782 0x20946858c25119d 0x27d43c28d2f10ce 0xf044b98301073e)) (q (w 0x103a612c9131282 0x342e2dc86710382 0xafc5e285ef1546 0x1bd437b85bf0ab6) (w 0x174c61286a70d22 0x201c3c288250c62 0xc041cf877d13ea 0x2544b4826d12e6))) (q (q (w 0x229c4a083c11226 0x2564b7827704de 0x16f42ad81c10b75 0xf0433289710b6e) (w 0x2a8c342426d92da 0x12822ddc5d312e2 0xb0434286318bca 0x25c430e85c5056a)) (q (w 0xad42dd4bc58cc6 0x2545e286a0984b 0x199c4b64d5d9256 0xb7416c88ce9b4f) (w 0x369c33189710b76 0x1a9c1378dbb0d82 0x2b640e388869b53 0x13742ab855b0b02))))) (q (q (q (q (w 0xa1c005806b00ce 0x30b43528bc7045a 0x2f1449583c10dde 0x1a9c30e894114fe) (w 0x2546ae8da912d2 0x338a033c92b114e 0x198c6124b9b9736 0x24ac04a80671b4e)) (q (w 0x323430f86f480cf 0xf0437789751196 0x17ba5e2c9131282 0x25b455185bb0566) (w 0x20945e286630cce 0xe7c3be89f5100e 0x19c4b985c90602 0x244c13780950c3a))) (q (q (w 0x19e49589410782 0x11cc4b3815f1769 0x5c46c9409588ca 0x259c2ad8d890aae) (w 0x338425045bb8ac2 0x221a5e2c25716ca 0x18f437c85750b76 0x294454380950c72)) (q (w 0x75420687850f0e 0x10b420c4c258782 0x296c37a44199522 0x1a9c258815f0a92) (w 0x11cc35086a512ce 0x18f420c84650c56 0x30944b48b93178a 0xb1c50e4a5b8782)))) (q (q (q (w 0x20bc5e2c78d0d0a 0x30b435382a10dea 0x2a642e1863d0d42 0xa864538a5b0782) (w 0x25c46d08d951911 0x25043778a7f0542 0x10341d38c0a8543 0x11cc2ad81c112ce)) (q (w 0x10642db85bd08ca 0xf0461289691726 0xe9e4b6866512e2 0x193420cc46d0c71) (w 0x1bb435f8d5094b7 0xe9c1b28a5b0dd6 0x229c4b6866512e2 0x15ec21843a792de))) (q (q (w 0x170c3e68c2d184b 0x25bc4a082a1074e 0x1e14412826c8543 0x27d43b6809512d2) (w 0x259c0af83a10efe 0xf042e3863b08e6 0x1faa1d3c9730602 0x232c00f822f087a)) (q (w 0x2b5450c8cc70742 0x23344aa8a6513ea 0x25cc18083c10dde 0x122c3388c7c9197) (w 0x1bd414b84eb08b2 0x287437086df06b6 0x232c3c28815104a 0x25544ba8a7f191a))))))))) (q (q (q (q (q (q (q (q (w 0x25041e086ef12d6 0x1a52465c91312e6 0x10f42df87b50982 0x8c400f81070bde) (w 0x2b541a68cc70742 0x15843c28a6513ea 0x75462d840d0ada 0x316e30283010782)) (q (w 0x316c4b48d590b6d 0x25cc37788cd12aa 0x1d643af8d6898b7 0x7c08380550e32) (w 0xd346638c8d8742 0x10343c28a6513ea 0xc041e081d51452 0x331c646839e9abb))) (q (q (w 0xc0453289f5069a 0x19c46cb85b8991b 0x20942068a1d0382 0x35744b48c8d0f0a) (w 0x23344aa8c5b12e2 0xe9c2e989730782 0x11c431c4c5b92de 0x18143764c8d8c9a)) (q (w 0x16fc55685589abb 0x5240af863b12ce 0x294456a83a1012a 0x329c37a409593ea) (w 0x20942078671155b 0x35744b880950f0a 0x259a04ac3c103aa 0x5240af84b11672)))) (q (q (q (w 0x27d456a83a10d26 0x1bd42ad8d0a9ad3 0x35a43c288250dee 0x1bb43758aa30d4e) (w 0x316c1b2809512d2 0xf041d385d31196 0x25cc180896f1282 0xa8445380959226)) (q (w 0x19f412b86308543 0x198c4b8863d074f 0x16ea318c66712da 0x221c2668d2916c6) (w 0x1be42b0857512ce 0x1bbc35386a30c62 0x198c4b8861d0782 0x36ea2ddc66712da))) (q (q (w 0x25041e086f50c46 0x1a9c2dd86a08c63 0x10343c38a870c62 0x16ee4a083c103aa) (w 0x18c62db849716cd 0x2b8c41785f71789 0x18c435186a70dea 0x232e4ba83c10c7a)) (q (w 0xe9c24f87fd0d49 0x25a469488cb04ae 0x18744a086ef0b76 0x199c4b6866312e2) (w 0x16ee2de8968874f 0x127a3fec1c103aa 0x4bc24988cb857a 0x2a8c6208ce30d0a))))) (q (q (q (q (w 0x25c4333896d074e 0xe9e377861d0cc6 0x1a1432d82dd119d 0x1b0435f8ce3025e) (w 0xd9453f8dab1546 0x199c4b8896d074e 0x229c30e86ef0cc6 0x1abc26043a78542)) (q (w 0x10f434886950f6a 0x41c085862702be 0x2b54663839f0742 0x10343c28a6513ea) (w 0x1bb2357c3010782 0x1abc1b28a7f1546 0x23344aa86630ffa 0x174c48989731282))) (q (q (w 0xa841d386af9b4e 0x19e453892b00ce 0xa863528c2d09b9 0xe9e37c86250a8d) (w 0x3052033c3ff00cd 0x2c02312ca871536 0x1bdc243845309ea 0x16c437c85b3031a)) (q (w 0x18845664ae38aea 0x41c085805308fe 0x28445da85b30df2 0x1db4520882513aa) (w 0xe843bf89f50e46 0x362a580c56102be 0xfc40334b63895a 0x2f16239863880cf)))) (q (q (q (w 0x1be4603863d12de 0x2cc0d64c158782 0xcbc19881a3034e 0x14742ab8315045a) (w 0x2a1c15a8c150ab6 0x57c4b381490f0e 0x27d41d0814b110e 0xb1c3fe840f0f0a)) (q (w 0x19c17b89410782 0x1abc45340b39256 0x2cc1378095035b 0x103c3c289f5073e) (w 0x19c17b82c70ffa 0x229c49589410782 0x2ce40c889fa8167 0x646239863b0d3a))) (q (q (w 0x41c08585351b21 0x27741a78c070dc6 0x1e2453289f5150e 0x29fc20687850f0e) (w 0x1a142fb8aa312ea 0x23344b589550cd6 0x199c4a083c11226 0x9cc6a986af92de)) (q (w 0x36c4137819112de 0x2c044b38333065a 0x244c17b89410782 0x34a44b64191919a) (w 0x25bc331866712e2 0x5b428e8b391a6e 0x1bbc0c8831501c6 0x25041e08b0112ce)))))) (q (q (q (q (q (w 0x2334495891305ee 0x2a8a0c8c1f712d2 0x9b437682d10ba6 0x2b8c4b48201108a) (w 0xd9453f836f06ce 0x1e14412840d081e 0x1dfc4fa873b1482 0x644443814b0742)) (q (w 0xf0417b891312aa 0x646344892b1282 0x340c1b68b211a5d 0x2502136c91310ce) (w 0x32140a04c078ffa 0x1a7459c8171147a 0xcb46d8826f0c76 0x9b418683310666))) (q (q (w 0x11cc17b89410782 0xcc60b68b3882e3 0x24ac0b8831501c6 0x9cc6db417180ce) (w 0xbdc199832d0d5e 0x34a469b469d92de 0x25b434e83150a3a 0x1bbc0b8896f0cce)) (q (w 0x2c044b3826d0322 0xbdc60389410782 0x2334495891300ce 0x1a766de863a82e3) (w 0x25bc4b684730b86 0x5c44b886630cca 0x25041e08b0112ce 0x244c03382f7180e)))) (q (q (q (w 0x229c05988cd1256 0xc9c1b78ae282e3 0x29043c28825081a 0xe843bf89f50e76) (w 0x5c4443814b0aea 0x25041e0891312aa 0xbdc4538c070d12 0x2baa0b8c92b00ce)) (q (w 0x41c1b583670592 0x1e140d7840d081e 0x27d4040807f0e46 0xf041d08b890efe) (w 0x6440b885ba8d5f 0x229c13680b3180e 0x19c17b89410782 0x8040a040b39256))) (q (q (w 0x1abc4228db112d2 0x36d4443814b038e 0xccc196809504de 0xc5c0d680db01aa) (w 0x255413680b30636 0xbdc48988cd12d6 0x24ac4a083c100ce 0x42c3864067914e)) (q (w 0x2ce13782c4812b 0xd2c1cf807d0462 0x272453289f50366 0xb1c20741718f0a) (w 0x19e1ff80668323 0x30400c84530f21 0x1bdc244804b09ea 0x6c40d785b10b66))))) (q (q (q (q (w 0x2904412818f031a 0x1dfc4fa873b0e46 0xf240a585750742 0x19e1f880668183) (w 0x19944b78bf312d9 0x99c12d89710cc6 0xf9c46741ad85ba 0x18444b8426d87ca)) (q (w 0x16ee3048c0e8913 0x360a357c6590d05 0x19944b7896d0ca6 0x2b8e35789710cc6) (w 0x2c061b28a8d14fd 0x29fc603c6a715d9 0x209c381867f12ea 0x294466c86a2982b))) (q (q (w 0x259c208815f0f0a 0xd042ad858b06ca 0x233c36280f50e0e 0x6b413682c705b2) (w 0xa9e153819e9883 0x316e272847f0985 0x25b411c85c31a25 0x336604e8082990b)) (q (w 0x338e4bb81ad04d9 0x1a9c35e8af112e9 0x259c2c58ce30e0e 0x1e244e489dd13aa) (w 0x25dc4b484110f0a 0x31da671c2c706da 0x25bc4b685c3152a 0x31044b886630cca)))) (q (q (q (w 0x25dc49582b9035a 0x3106453894100ce 0x19742e280411445 0x1a84249862b0862) (w 0x19bc4b640418e06 0x1b7c4b885f70bf2 0x1bf434b8975182a 0x133402086a70d7a)) (q (w 0x57c4b385570aaa 0x199c4b740418292 0x25b43328971181e 0x2ca32ec23904c2) (w 0x27240d883a300fa 0x162c4b340b393ea 0x2774059815f0082 0x250420687850f12))) (q (q (w 0x2c04136865d07ce 0x199c239896e8083 0x155434b85ef12da 0x5240af89670aae) (w 0x1b7c32e85f70166 0x1af43628975119e 0x316a337c7070d4e 0x27542a28c0b020e)) (q (w 0x16cc4b3844b02be 0x156c2c58be10b62 0x29444ee8a410cde 0x1e143c4878b1392) (w 0x2b8c344896b081a 0x250448980411602 0x184e30986848083 0x3582337c6570862))))))) (q (q (q (q (q (q (w 0x198c332896f190a 0x1b14467866f12e2 0x303e38387090d86 0x21140f9803f0175) (w 0x16cc052807d182b 0x1d1c3ea84110362 0x316e3e78a510f1a 0x198c3328c8512dd)) (q (w 0x1bec467868312e2 0x36bc62d4c858d8a 0x321435184b10a8a 0x162c5f0896702be) (w 0xee45718c0f0ab6 0x16e2020c9410082 0x25a462dc59503ee 0x155c4b340418082))) (q (q (w 0x102642c14902be 0x25dc453892b1882 0x674467404180ce 0x31c51e419d84da) (w 0x298c23a84cd0862 0x672063c5570aaa 0x16540cec781035a 0x244c453897719c6)) (q (w 0x2b8e5718c0e947b 0x259c03e851d018d 0x2cc4ea81b30292 0x34bc32e87851392) (w 0x24ac57183b904da 0x219c03389771226 0x1af45bd40c79a06 0x340c51e80c6981f)))) (q (q (q (w 0x24ac0338867114e 0x12c4517827a818f 0x2a6c3ea85450b62 0x57c4ea87411392) (w 0x162c2ca896712d2 0x10468180c70ab6 0x25dc45389411256 0x18c409e404180ce)) (q (w 0x1284568843b008a 0x336417a8b190b8a 0x42c02887110e52 0xcd419d80fd020e) (w 0x1a8c5d781b10746 0x2c9c4e489f50e0e 0x233c3c286c519ea 0x23344aa81ad081e))) (q (q (w 0x221c0a58941077e 0x1e0415e82c7114e 0x10403389771226 0x158c0dc40c79256) (w 0x6b63038684827b 0x2c6432b85c50862 0x19946bd896e84f7 0x294409e42f58cc6)) (q (w 0x1034266878512ce 0xbd44b88b0104f6 0x1a8c35087030962 0x63213dc941077e) (w 0x1cb454580eb0ae6 0x42c17c80510e1a 0x6c41d083a3020e 0x27244fa8739175e))))) (q (q (q (q (w 0x14d429787850f0e 0x25d453f8a67081a 0x255413d86a70d7a 0xefc48988cd12d6) (w 0x9ee096814b1282 0x221c13d85b712d1 0x31c495806712ee 0x962063c8a70082)) (q (w 0x2114533809f0c02 0x13bc27a86630cce 0x3ac13a8cd9084e 0x1fb438a875f0e52) (w 0x1c3438c87110e5a 0x14417c8345051e 0x634083810b0692 0x6c41d083a3031e))) (q (q (w 0x27244fa8739175e 0x103c3c287870f12 0xefc466896b12aa 0x250448982c70296) (w 0x16c204fc55b114e 0x1cb44b480eb09de 0xbe44b3870d0afe 0x634083810b0096)) (q (w 0x6c41d081b9031e 0x294439c8a41175e 0x1e1c3c589c913ea 0x12c4580840d0f0a) (w 0x244c46689550d46 0x4b40a58941077e 0x1bc15840eb8ab6 0xafc32e818f119e)))) (q (q (q (w 0x1e143c380b30e72 0x1bfc37d8a7f081a 0xefc07586bd0d8a 0x27c2ad814b1282) (w 0x19c4bb812d018e 0x24ac0208887114e 0x52c4e487c480df 0x27c3c28d2e813f)) (q (w 0x229c4438867077e 0x24ac020806f1282 0x189c34840419226 0x27e27486ba80df) (w 0x31e1dc870712ed 0x331c2ed824f1b01 0x25d453f86df1432 0x25cc18088cd12d6))) (q (q (w 0x25041dd83bd1226 0x198c6b9896e81d7 0x17bc1338aa3119e 0x16fc11885e112da) (w 0xe9402881b0831b 0x41c085821302b6 0x63457a835306d6 0x1a9c34880eb0d96)) (q (w 0x27d456a89dd018e 0x1e143c489c914ca 0x244c4b9830112ee 0x31e4a083bb077a) (w 0x35520c6c2670dd9 0x233a12cc2d91ae6 0x1c1c3658259031a 0x31c208836514fe)))))) (q (q (q (q (q (w 0x25041dc82c712ee 0x25ba0c6c8a7018f 0x259c23985551806 0xe7c0a4815f190a) (w 0x27d456a83a104b3 0x634163840f0f0a 0x25cc18088a71282 0x184433f418d9226)) (q (w 0x233a13dc26d0dfa 0x25bc4b68d73153e 0x2ca1a4c6630cca 0xc044fa8ad504b2) (w 0xd2424440b392e6 0x10341b28a7f0dd2 0x9b432e80b30f0a 0x250448986030e0e))) (q (q (w 0x12c42aa89668167 0xe84349814902be 0x233a12cc9f515aa 0x9ec38486af0cde) (w 0x1b2c364834912e2 0x9643c2840d14fe 0x19c4bb80b30d4e 0x244c4b983011282)) (q (w 0x8bc40140b39256 0x206436f87eb102a 0x25d453f84110cea 0x198c4a088cd12d6) (w 0x199411742598cca 0x19bc3c789710cc6 0x1b2446782490e2a 0x277434880eb0d96)))) (q (q (q (w 0x1e143c48a6515aa 0x25cc18088cd12d6 0x25041dd83bd1226 0x92c6be40eb8d4e) (w 0xc0450c8cc7003e 0x1b7a136c3bb077a 0x9b453288151742 0x25c4325896f0cce)) (q (w 0x25d453f82590822 0x25cc18088cd12d6 0x1c244a083bb1226 0x9661dc87070d4e) (w 0x25c43328a9f12d9 0x1b2c36488cf0cde 0x1c246ab80eb04b2 0x24ac05983b90e0e))) (q (q (w 0x33f2075c06712ee 0x6340754259872a 0x10445380671256 0x25bc33182d281d7) (w 0x84c31a876500fe 0xfa4144829f0e96 0x16fc466896b0e12 0x96432c88ce8427)) (q (w 0x9b63f5822e84b3 0x25c433186651032 0x1b2c348821304b2 0x41c08586eb0d4e) (w 0xd9453f836b06ce 0x10342078baf0362 0x19c4bb88cd12d6 0x27d43c2877d100e))))) (q (q (q (q (w 0xc041d0877f0e46 0xefc0a5891312e6 0x84e4958941110e 0x3ae02088a701d6) (w 0x52c443819d0319 0x103c3c289f50742 0x229c4a08977058e 0x14741f28314831b)) (q (w 0xe840af896715c6 0x29fc206878513ea 0x250403389771256 0xbd434f419d85ee) (w 0xc5412c80e312e2 0x1af4413870707ca 0x19c4bb80b3033a 0x1e14580840c8167))) (q (q (w 0x84c0a583a113ea 0x24ac0c680b3110e 0x229c4a0806712ee 0x1c1a059c0eb05ee) (w 0x14020c6c32f0666 0x68c0d3870b03e6 0x37c06a822d0666 0x67618d83170016)) (q (w 0x69c0f982af0a01 0x2c06f80d50346 0x1c2434c830b1216 0xefc443819d0e0e) (w 0x24ac07580b30772 0x2ce4a0806712ee 0xbdc180804112e5 0x1022020c9131256)))) (q (q (q (w 0x229c68182c71642 0x3ae489886706da 0x340c1b681711a5d 0x229c07588671226) (w 0x52c4098d2281d7 0x340c51e80c682e3 0xefc4438867114e 0x25da063c94101d6)) (q (w 0x250407583b915c6 0x19c02080b3018e 0x32746a740c79256 0x1c1c35386930962) (w 0x1c8c40289d512ce 0x25cc66387730ede 0xdb407583b9018e 0x24ac05988671a06))) (q (q (w 0x250403389771226 0x1e42059c041114e 0x14c063c4e508fe 0x16c42d981070216) (w 0x27545088c0b0a8a 0x1dfc391876d1482 0x112c4b4815f0742 0x162c5f0859512ce)) (q (w 0x229c466896b12aa 0x52c57340eb8ab6 0x42c025870c833b 0x52c5d781b1020e) (w 0x1c8c0c782950e2a 0xd9c1d0877f0e76 0x2554207840d06d6 0x250448988cd12d6)))))))) (q (q (q (q (q (q (w 0x1a12025c14b0ab6 0x67402542138c1e 0x229c48980eb110e 0x42c02880c68097) (w 0x15142d885b3020e 0x6bc0d883a51816 0x27244fa8a511482 0x31e0af87850f16)) (q (w 0x14c1d28a551815 0x41c085870d00a2 0x3ae0af81af0362 0x15142d884b70a79) (w 0x1d044e48a9b0faa 0x1f0c546897301d6 0xdbc1b587150442 0x25ac4aa836514fe))) (q (q (w 0x112c0968913119a 0x30520cec94102be 0x3ac03e8715059a 0x23344b589550362) (w 0x12ba075c2c702be 0x88440c87af059a 0x11fc3cc879b0e9e 0x15142d885b309ca)) (q (w 0x272454d87d51816 0x67420880eb0e82 0x112c4b4815f018e 0x162c5f0859512ce) (w 0xef41df83bb110e 0x23344b589550096 0x156c45389411226 0xef42728a5c8097)))) (q (q (q (w 0x11fc2a2834b0b62 0x1f5469783750822 0x31c68b8a9b0ee2 0x2e7c3a087431392) (w 0x112c4b4815f13aa 0x162c5f0859512ce 0x156c466896b12aa 0xefc0b840c786da)) (q (w 0x219c68180c7110e 0x24ac02080b30096 0x250403389771226 0x250445387fd114e) (w 0x12e35e87068083 0x2ca2020c3ff0081 0x102033c78513ea 0x55c24a404187e2))) (q (q (w 0x25608380948167 0x23e2063c78f045d 0x27c34a40418082 0x1e3c408822f0d22) (w 0xf5a04fc7150e3a 0x38c18a40eb8b86 0x676361870682e3 0x189212ccd03114d)) (q (w 0x10213dc56102be 0x9ea14ac8f907f6 0x18e213dc15f14da 0x354214ec29d0552) (w 0xb4e34186850cb6 0xe8c1cf80cb1855 0xce419a870485eb 0x1b8c27686b88617))))) (q (q (q (q (w 0x2cb465b431b8dbe 0xd2e1888d868693 0x1ff445383ff11f1 0xdfe1bf8a1487af) (w 0x10265078ac71345 0xc1a213c36f10fd 0x15844c244898ed6 0x1bc43704495937e)) (q (w 0x6c2257c815081a 0x108428844b79396 0x32c24444ed883a 0xb3420840cb8422) (w 0x15c660448986d6 0x50a277cab11166 0x2f245e8450184d6 0x158437b453d821e))) (q (q (w 0x18c653c8b6c8c03 0x11232dc6631301 0x12e4654404588c2 0x19be0a68b808cbb) (w 0x16c42568525136d 0x18342f946938b66 0x2bfc1af885e8d33 0x2bfc59f886286bf)) (q (w 0x340c08288588d5f 0x3467746bb8a0a 0x1bee3658bdc8de3 0x2dfa20cc6510831) (w 0x2b3237ecc270ac6 0x1e7c21b46ff8902 0x1ca621983aa8e17 0x20f2337c5630cdd)))) (q (q (q (w 0x18e239dc85306de 0x318c45c474b88f2 0x22441e889b88ecb 0x22440a689808ed7) (w 0x15cc2b7879a8f03 0x17442e686dc8f5f 0x259c08789148f87 0x1bdc2438c7e8f8b)) (q (w 0x1d40d247eb8de6 0x1fb6199808c834b 0x6923fec15f1219 0xf940d141a587ce) (w 0x1824342480381ea 0x184e17786129027 0x21160b7816b11ad 0x219e0f081e91069))) (q (q (w 0x23361c686c10dd5 0x233e1b785250dc5 0x225247cc4ff027d 0xdbc6454427884e) (w 0x183437449138b26 0x3c3f246e9872a 0x1a524b3c00d0012 0xac24b4c3010972)) (q (w 0x192c45942b180ea 0x59e0b387fa92eb 0x28f64d9856112fd 0xaae1f582ab0341) (w 0x5860b081630e31 0xdf20b1c3951935 0x12d43c8437d8eee 0x12d60e4888287d7)))))) (q (q (q (w 0xa823bbc16f1191 0x206a52ec08d001e 0x20d2524c5631492 0x304a536c1c903a6) (w 0xa8253fc22d07ba 0x20e441b4aa3811a 0x7245d7483994da 0x2b8e0e2888a94db)) (q (w 0x218a37ec1c90df9 0x2162573c1d5039e 0x2a8a57fc1d503ce 0x234a551c00f1936) (w 0x2c06007800d0012 0x2c860e781c910ad 0x2c8442c81db10f1 0x21dc293897683b7))) (q (q (w 0x74c0f288589643 0x20dc0e7883283cb 0xb9420d41e583ca 0x11cc4f94b3f83f2) (w 0x2e060468a9496ff 0x27523eec64b0fb9 0x2cfa5e4c35914ea 0x57c4c34b3f87be)) (q (w 0x11dc5614c03927a 0x333c6ce8a5e9587 0x31dc2208189075e 0x340048ca08313) (w 0x309e369892c982b 0x2222615c14d1259 0x18ea620cbaf13aa 0xc63842e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,174),(2,9187311814154826997899),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,133605361377481),(16,139104932528309),(21,69521130735134064464044180),(23,100067437764751),(27,128106460790951),(32,117660227911766),(34,1049431081818857606),(37,1139547611231649980),(43,1094503917570736158),(46,626464157735231702525732356240),(49,121510196502728),(51,11843327642267988451354),(55,13651113095330942828587),(67,80274080784414),(69,15503335559),(70,98968060395688),(72,15100780689),(74,117570471175457090184601610),(79,4125806661722910743014263376384913609589063714),(85,309521584070535900715876286496),(89,117570471193471488694116358),(96,20771215915279992755492794126762762269),(99,213862125977699),(101,282270278373146871828672757766),(115,9335174030106943537182),(117,9335174031210683621558),(120,133605092827283),(125,121508719665298),(137,284753715345052483775252078606),(139,134705007132872),(140,126458200129611),(142,1139547611097440457),(145,156547503123621811077211596800598703620128),(146,3514711),(147,127008022913159),(151,136905372827879),(158,12765583798204147130397),(168,136905372827849),(176,122407096840672632358789126),(177,9187500967539676381337),(179,70728027219221609805037674),(180,16980386011),(184,950361788171845811),(185,15772377230),(186,7084391984856363483200),(188,1094503917571063974),(189,34760011924705551143452694),(193,8043492070650799120522),(196,614091408353112912568786419863),(198,139102986346675),(200,1441249191900184608),(203,16926990841650492131713038),(206,1139544311153205436),(210,76472675437228434505547921),(214,132506654941360),(220,12765561280206010277917),(221,27808651550416138681237526),(222,139104396075184),(223,9150422813659485626426),(237,711654513232846881),(242,711652313672720417),(248,116009685147786),(260,111063963394187),(265,136905372541104),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(272,14905419600110310195234),(273,92918531571846),(274,95117554827398),(275,99515601338502),(277,76171514204273412018962632),(279,194620672491619),(283,1324114368224616454),(285,4464634531228745654297),(287,9150404799260976144438),(289,309514329630174497402702397472),(290,819750800968704134),(291,1049465169229701254),(299,132506990272655),(300,7896026205551489368087),(303,1135044011469906035),(310,224307486441571),(314,1342130966025822218),(317,8458542304514273450104985848602655),(318,37783212025555599678210098),(320,1062978718233125003),(321,837765199746654346),(322,1053937981860438154),(323,1053944578930204810),(330,14362820694),(334,129206173704365),(336,8966135553199758000274),(338,139104395698349),(339,56826044448500371395133588),(341,41875144472763757057525538908229812372),(344,71333560125763489681875089),(349,29319808829438021958082586),(361,1121528812594921645),(374,139104932995265),(377,212523165492200682788326650029407069528578917757329434),(378,52174511276858908223245567086349860904),(381,1139547611030405333),(382,36574286124867380446691360),(386,282280554095039643588122443794),(387,11289920815357093109778),(388,5829855740962542395422),(389,139104060121269),(391,127007150432391),(394,837769598330101906),(395,1089973376620331187),(396,8634085116382599127127),(397,931043344219167655751412285492),(402,37782510927659966457446429),(403,114859759342597481028821024),(405,517249969341432039186687935647780430217282),(408,1058466323049455763),(420,9335137998565105172637),(421,1094498968963309715),(426,1058466323049701515),(427,837771247530205330),(428,12618090910408166268950),(429,14020088512500852293692),(430,1094498968695120058),(431,1116992773347090489),(432,309514329630138468605683433504),(433,1094503917571096746),(442,11806208973589042167833),(446,2434136759790973803798492227059736),(447,6752323570481717518472),(449,12618009843415447429145),(450,136904768413865),(451,14020088505352482938909),(453,963853886832238615),(456,995413728840712327),(467,7708172341677700124820318760296474),(468,12618482721376321060879),(469,12618090910408166268998),(470,8929233021562488823895),(471,15503909074),(473,14429634695),(474,136905574195431),(489,309517654212968340240143351840),(490,1139547610761617589),(491,117653516066849),(492,1058457525076836406),(496,1008905284121591904),(501,156546505898354161178027518096747805097990),(510,4464548965583463874585),(515,76473745650166570851860680),(516,16108044518),(517,76171477306278366437531848),(522,1089992070801309901),(524,139103993176234),(530,15503909011),(531,9150404801458388541468),(532,14794739153262386675778),(539,1468229558448218118),(542,123615100291544634567647238),(563,1486246157188956235),(564,1486246156249423882),(567,116561857282187),(580,11806208971389213605905),(583,11806479223652350337056),(586,9298276025712023183453),(588,1135039063398908045),(596,3039575),(599,8357145076113027251948350610014240),(602,7084252339176946802719),(603,1445673074652561422),(608,12470404365078758055954),(609,282280555275775397087943393298),(610,12470512453668838203410),(623,599229175598864247485581377675),(630,188022327369750),(631,133606770196510),(640,8597011493599088656532),(644,122407096840658888262115334),(645,1058472916629209118),(651,123709890822301),(654,1094495670428213395),(656,34760233285634986286137366),(670,26296202859679909463449626),(672,15101132957),(679,29319808829428677921341469),(700,2515266406971510306941989988876316),(701,136904701657289),(702,1139547609218121885),(710,1292583676697788442),(711,129206375014545),(713,819754099772031030),(717,41875225666782005104206695762565955729),(718,76473561110659443088392348),(719,15101075609),(720,12987016787981636993041),(726,12215115830),(727,12214255646),(733,9335137998015349260457),(736,14020088509751536091179),(738,15705358563),(739,16242229475),(740,16242262243),(756,60149298811020685395771418),(758,8523413684433464967302),(765,2454431560583041301546289728946210),(767,120960977551507),(768,14020088509750865256508),(769,1139544860908757149),(777,132504641413265),(779,100059853537310),(786,1032515441575152628765896966170),(790,8892389116999019921579),(792,15237406969485557424159),(795,1058470171004756141),(801,129206844981390),(802,2535581007851665260734022372622370),(804,13429734148749316948012),(810,1135039612953632910),(813,131956025942106),(814,104576695600647841765384221),(815,127008022683795),(820,931027628072796158036596424736),(823,29319808829410534100279318),(828,132506990256273),(832,1053962173062168714),(837,309521584070535900715809177632),(841,871584749912597875665628561425),(844,1121523314097201318),(846,1058470171944501423),(855,1116998270905163831),(856,9335174027361318961352),(859,13724918087124272185396),(860,13724936101522781667380),(861,6715326495140123959319),(871,1139545409590984885),(872,76473708765689468830515373),(873,8264979100320718872634),(874,13288988831),(884,1121530463137374361),(888,98967590625448),(893,139104932503705),(894,29319808829440772280672285),(895,32039965651974048064815110),(901,1765467133854670854),(902,14351864145614343323654),(903,10134601863),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,2312442300355490579888528234397714),(908,14942159955973048975366),(909,15089733908562725388294),(910,15089887040847405711394),(911,103373709511025554413051926),(912,7084252339176946802713),(913,3514655),(914,3547451),(915,37782916774058281973399612),(916,12618469225971206258775),(921,3449113),(922,3514649),(923,3547417),(924,3416349),(925,9150404794861318774800),(926,3547421),(927,11437373169657520209951),(930,9150593972441799458873),(931,3547423),(932,14499591230488700059682),(933,1062978719373934731),(934,14794739135668052885538),(935,14499591248083033849922),(936,217710819360870),(937,940931153109499728499986358304),(938,3186983),(939,7342524800849396482188),(941,215511796105318),(942,262473513392650549699564290058),(944,3350827),(945,277328793864097631546246447120),(946,9298140884736309698590),(947,3186995),(948,8117414157133615882380),(949,9298239962829606625341),(950,3514715),(952,3449143),(954,3547447),(955,58035339130936131205513280),(956,1418702609883824188),(957,3416379),(960,8855419025868774957083),(961,80273610948675),(966,3547457),(967,3187043),(968,2028448957264014187361744988487686),(969,76171292834334579537576138),(970,14647165200672710262850),(971,3219811),(972,14942313105852063088706),(973,15052993570294320398402),(974,601707171482019217629267410998),(976,3318087),(978,32040223946946570214768650),(979,3252579),(980,986399382491603098),(982,127008761045127),(983,123314123386407213708361757),(984,3187027),(985,3318099),(987,990912324880752787),(989,284755528881373903497283764246),(990,990463861641951598581708914770),(991,11585118278274758623261),(993,206716307021912),(994,8043744286519219970071),(995,15503999111),(997,103375185313602399407587400),(998,129207784546474),(1001,711649014735487006),(1005,132506923581645),(1006,76473450479738993033724076),(1007,1035908187906162790),(1009,1089951383434608754),(1010,1080944184179867760),(1011,702641815480746012),(1013,517249969260297448407461202620828797698114),(1014,134702188298408),(1015,9335169527061703000269),(1016,15503802569),(1017,2271899778577775211286597128749090),(1020,1116972981198831736),(1021,1053922586415644778),(1022,6863008500583537827867),(1023,819740354467119158),(1024,16108044462),(1025,76472675473257231524511897),(1026,3416435),(1027,3449203),(1033,132506654736553),(1036,123616834470152191827386402),(1037,10551947455322220896270),(1040,127007821758663),(1041,9335092953221707653274),(1043,1139547611231781084),(1044,27808651491856696255627278),(1048,1080959577744744497),(1052,711654512695975969),(1053,14429593735),(1058,8264983604474263158880),(1069,684627416971264024),(1075,702640713217089569),(1085,10551947485558790660121),(1086,1139531116342476954),(1101,11806208973589243494429),(1102,2711851),(1117,1135044011537268957),(1118,118211795427475),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1125,13557440687),(1126,136905506594969),(1127,113643491624268673533354039),(1129,981864992377716826),(1131,1008886590141939808),(1133,9003105606939157643476),(1135,132505983885488),(1137,9335169526511208865992),(1139,616564261504849560192244039702),(1141,1562766664964194318),(1143,1134987379708313724),(1145,118210788909194),(1148,8154420235271450837128),(1149,571996609764109550677930729494),(1151,132506990272685),(1152,19647258443765338347929626),(1153,19647073926779507122053142),(1154,98416425255046),(1156,1008911880251637793),(1157,8966135548799832473746),(1161,74960116241692341310070841),(1203,1080962878159519856),(1204,111829881506892948957519927),(1210,9335119983611940306974),(1248,133605361377478),(1249,1094498968963571890),(1250,126453434687504),(1251,16108011694),(1252,3383583),(1253,2629919),(1254,1445673074652561430),(1255,9150621011629736509529),(1256,73450582456316567458594962),(1257,9150666047626010296409),(1258,10551947470165694996502),(1259,11806208973588706598929),(1260,13557424273),(1261,1292568830941724704),(1262,3449209),(1263,3088705),(1264,36574286156377732283760672),(1265,8264979067335235330075),(1266,1139539913106628796),(1267,6789122481387425939603),(1268,10551929453568162258958),(1269,36574286124865180886564896),(1270,8486484160886587252763),(1271,2892063),(1272,3088695),(1273,8670987639222433071242),(1274,3383611),(1275,1589803657770450970),(1276,8855148803293056737310),(1277,129207382008018),(1278,1139544860908855453),(1279,13288792199),(1280,127008761372838),(1281,86441553801713007995387935),(1282,708131022280062442320593084447),(1283,8855139778499468304443),(1284,1163335),(1285,1445722007819452472),(1286,118210788794503),(1287,16108011627),(1288,10551947470165694996494),(1289,86441775180659589822799886),(1290,6789217058629136621704),(1291,12953501750),(1292,11437526296992653131814),(1293,11585118263981107462170),(1294,11806479192865622130736),(1295,1135043461982617785),(1296,10551974489564368805902),(1297,132506654941320),(1298,2629947),(1299,1445688469694595114),(1300,309514328670813196232205615135),(1301,8154325639884241059904),(1302,139104396075240),(1303,1139547611231568050),(1304,1139543212648317130),(1305,19647258394216945615552526),(1306,136904768299161),(1307,1589839395187032124),(1308,1581086),(1309,9187293788211378331784),(1310,9298212975316300472413),(1311,13688047119174080364604),(1312,3514721),(1313,2892097),(1314,1445708812874547232),(1315,3121439),(1316,29319808793381737081315342),(1317,3121473),(1318,37783211921949165393018909),(1319,7416487421928285585556),(1320,3383643),(1321,1562802403186180128),(1322,2842939),(1323,2580767),(1324,707150362641645626),(1325,132506923409578),(1326,73450582451812417672675496),(1327,15503909066),(1328,139103322218696),(1329,139102919434394),(1330,3383607),(1331,36574286084320138514333728),(1332,2629943),(1333,1040449725651321031),(1334,10551974491763392094230),(1335,12654984380961251581974),(1336,1292563883072208918),(1337,3449175),(1338,2810143),(1339,26599578080260235488083990),(1340,3383639),(1341,3088727),(1342,2547999),(1343,9335151511563211907253),(1344,139103053766856),(1345,9150593984536427307062),(1346,2892119),(1347,3416445),(1348,9187347831406638301320),(1349,14315123807345938333762),(1350,139104933011640),(1351,29319845722916825407553568),(1352,126458200146120),(1353,18136064257745605194104854),(1354,1139547611231699122),(1355,1139543212648112327),(1356,1094504467595583658),(1357,3416411),(1358,2842967),(1359,136904701190297),(1360,139104933011688),(1361,8966099522201434030248),(1362,139104395829424),(1363,129207784661162),(1364,1085494517078286505),(1365,16712106041),(1366,14020646993489933729852),(1367,120960977617035),(1368,131957100101662),(1369,8486484121853924925523),(1370,8929260079443331440723),(1371,1134992872366907451),(1372,8486340029205837258813),(1373,8929061886975671803965),(1374,544759813427198308464242081834),(1375,19647110820264355939139598),(1376,111829918476942290041921591),(1377,129205905006731),(1378,16174620839),(1379,16108044391),(1380,8486340030308973068315),(1381,129206173147179),(1382,32039338462675541940060166),(1383,1139539913106604205),(1384,15503310983),(1385,129204025663563),(1386,3383667),(1387,3039553),(1388,37783211921949166198521888),(1389,986406530055766216),(1390,2332704912893443004169322554933270),(1391,3039543),(1392,614088687900872197106937569428),(1393,8264843959342521901073),(1394,1855518784631537696),(1395,864774697848676383),(1396,16616688732438838669006218255830958086),(1397,2028404384168011861222355525255174),(1398,1693481561117065272),(1399,13872496542212319518776),(1400,13872496542762679066649),(1401,9298275992726473170974),(1402,11437499272096421175334),(1403,9150639008432972570679),(1404,13651153631026661179442),(1405,15503909014),(1406,9298167940976341516444),(1407,711652310518341665),(1408,981883686357368922),(1409,128107534688406),(1410,6863008486290155315225),(1411,3121467),(1412,129207784136843),(1413,129207314727054),(1414,129207784038539),(1415,11806461178466844147744),(1416,1139543212648317098),(1417,1666466560019808306),(1418,1581110),(1419,139102985822269),(1420,1139544862318485724),(1421,7084261359569871495198),(1422,13651108582383788974135),(1423,1139531116342493384),(1424,9298122867041077305433),(1425,968389381894381715),(1426,139100838338653),(1427,139104060407989),(1428,11585073225236054728730),(1429,1103514963975757970),(1430,132506990731465),(1431,133055538454729),(1432,16175136817),(1433,139104395583661),(1434,1121528813870399654),(1435,9799082127),(1436,129207314825370),(1437,11585118260682304167978),(1438,11584825526706189361181),(1439,869295894763380881),(1440,12886204480),(1441,15503794318),(1442,14430052502),(1443,1139537714419048647),(1444,11584848044704326213661),(1445,123709488201878),(1446,1094495120404332698),(1447,127008023068814),(1448,1269899),(1449,118211728736455),(1450,123709890977992),(1451,7084252354570109820987),(1452,13557424287),(1453,14430060745),(1454,12885426206),(1455,118211594117267),(1456,120410617782426),(1457,106390084321065885076029457),(1458,1117025214578606280),(1459,121510196510920),(1460,1049465171377447046),(1461,15101288648),(1462,12617969311018801094687),(1463,1121530463741853896),(1464,67706930240854047609593887),(1465,133605361377430),(1466,133605831188693),(1467,8855274911783164182555),(1468,15772377286),(1469,16712106153),(1470,129207784521867),(1471,8670987648568281907338),(1472,76473745663672969002844328),(1473,10551929440923711389721),(1474,2842911),(1475,1418651476888338446),(1476,309504657042854804172140847118),(1477,1099011915513651410),(1478,1292566082363932698),(1479,139104597278893),(1480,26296202859679909463449614),(1481,129208053055693),(1482,11806479192865420607517),(1483,1135037413930541228),(1484,1085496717980573866),(1485,623997044324487281514628432084),(1486,136905372786864),(1487,27808651491856696322809878),(1488,16174678121),(1489,16174096433),(1490,13873036977466138624049),(1491,931027632500050764523907579929),(1492,1135039612953886941),(1493,29319698112917294823981078),(1494,29319698112917294823981070),(1495,10551803340134145040406),(1496,5756068777307792465944),(1497,127008023134358),(1498,12765709902292852490266),(1499,1562802403186245664),(1500,29319845736440270149648410),(1501,1562812850090295378),(1502,19948530483311984024567814),(1503,1139539913509396685),(1504,139103993348301),(1505,187),(1506,129758144454826),(1507,9298276039463032750258),(1508,284753715345052498618726211606),(1509,16926990841650492131721238),(1510,1654799),(1511,15100747921),(1512,10551929453568162258970),(1513,26599578134303431016497166),(1514,26599578080272879938953242),(1515,9003002017000365203609),(1516,13557391499),(1517,1089970077414260850),(1518,136905573703833),(1519,837768498281513018),(1520,139103053611165),(1521,1761415),(1522,810742502202261534),(1523,130307229122760),(1524,309517654397557380915957006361),(1525,15772434571),(1526,1711502556964552764),(1527,129758144315531),(1528,864790096045736000),(1529,1094503917638443174),(1530,14430126215),(1531,1654855),(1532,1654919),(1533,136905573720217),(1534,1135039612953886923),(1535,1139539913509036205),(1536,2515308503280075497729613917339700),(1537,9298140900131283918875),(1538,29319845722928921511723030),(1539,1693488165703065656),(1540,136904701657257),(1541,12765561280205473407007),(1542,9298276039463033012434),(1543,139104933011625),(1544,968389932053233811),(1545,9335151511563211866284),(1546,98967590600871),(1547,1139544312227045589),(1548,1135028616763613340),(1549,7933045807683017572498),(1550,8892141388779454971934),(1551,1085496717980590253),(1552,133605831221461),(1553,132506990280809),(1554,1121523315976601804),(1555,8265123232005697019962),(1556,15101173963),(1557,8043618117555973234715),(1558,133605831123122),(1559,8892141388778314014750),(1560,128657491853510),(1561,7416311777694326096017),(1562,1139543212648267957),(1563,9335151511563212128460),(1564,1121528814205984944),(1565,123617277192009961460531234),(1566,4612172457219889520669),(1567,128658296782878),(1568,86446239585456102966550550),(1569,1085466478122352670),(1570,139104932921525),(1571,36573843362462369216593952),(1572,1163339),(1573,72846488039968136470396960),(1574,711654509138894875),(1575,136905372410025),(1576,134156726722611),(1577,102814940921886),(1578,132506721837201),(1579,16712081577),(1580,1715904447336759322),(1581,139103321694361),(1582,129207314538641),(1583,4612208486017445355549),(1584,1139544862318485692),(1585,8670987639219748421766),(1586,8634112174271495766216),(1587,940939013525403965817992208413),(1588,1292568831210225696),(1589,37783211921949165929889821),(1590,120410617364573),(1591,12618482751613226860566),(1592,284744042757759830836367278102),(1593,9187573052624927580329),(1594,9298240006267967611082),(1596,788216806007496734),(1597,849303339624973870246088081440),(1598,2271899778577775247328590166507564),(1600,2271889873848535090615370251567138),(1601,13651113095330674655303),(1603,114852565094406981989916701),(1604,9298240006267967209642),(1605,1116991675178483832),(1606,1085496717511073962),(1607,6715326496793754263686),(1608,32947139632030936394186758),(1609,37783211917454912755327005),(1610,13651113095330339184727),(1611,1121530463137849543),(1612,1837524727892598790),(1613,124806650757288),(1615,120960977551387),(1617,10552235715936553009183),(1618,14429634643),(1619,16711614581),(1620,12765709898993713274909),(1621,9150566931049000927325),(1622,9335169527061367455956),(1623,3039579),(1624,9150404784419448447030),(1625,1099011914909573335),(1626,133605361377415),(1628,120406858768467),(1629,1666456664415027250),(1630,1121529913046376658),(1631,1558357077675171922),(1633,1058472370967855304),(1634,1040418382992457758),(1635,11437499272096421175318),(1636,11806353092076122865689),(1637,10671554584),(1638,1089990971021230278),(1639,1089998118048161993),(1640,15772262598),(1641,1085494518957662409),(1642,1053941280395296874),(1643,27808651491841852848709646),(1645,14430126103),(1646,1121523315976626377),(1647,127008023060630),(1648,132506990485703),(1650,133605092409491),(1651,127008022667399),(1652,132506721984657),(1653,76171477315286115515269330),(1654,1094504467595583690),(1656,1139544311555875029),(1657,1044962121573015718),(1658,1139544311555596466),(1659,846853145309220565352855535686),(1660,9335174027362258354361),(1661,14020088509750529499195),(1663,1085496717980950733),(1664,6862891406993494630427),(1665,963870386016215063),(1666,1715924790516842528),(1667,37783211944482009621430304),(1668,981870484633411611),(1670,3039519),(1671,1819510327235371014),(1672,1008885483583037465),(1673,127008761258150),(1674,127008022642823),(1675,29319845686869884500394006),(1676,1950157048700657686),(1677,1035926881885814886),(1678,11437373169657520111647),(1679,63475173277808086433841299),(1680,8929215044004330766538),(1682,777500098112323837167787278395),(1683,96718677800186443045756969),(1684,1135039612953878729),(1685,14429085719),(1686,11843201538727830872090),(1687,11806208974138932191257),(1688,94911671576630870917136428),(1689,968367938397724810),(1690,1135044011537342665),(1691,121510733349021),(1692,1139547611097555113),(1693,1139540462862180509),(1694,131956428595296),(1695,131957100642400),(1696,37782916796576829731733536),(1697,8560329705972183711912),(1698,1139544862318362829),(1699,837769598330101899),(1700,9298280542513911357651),(1701,15100797081),(1702,2892057),(1704,1121528814004502732),(1708,9298280542513911357661),(1709,132506923630797),(1710,136905372786872),(1711,14905473674646081077292),(1713,136904768495769),(1714,11806479192865622130720),(1715,123315045737123898500644930),(1717,11806479192865622065184),(1718,1324114368224616471),(1719,123617129618052973334986786),(1720,1139547609687875765),(1721,1139539913106366621),(1722,12766061180315008196639),(1723,7084346957107501006992),(1724,15101239470),(1727,136903493353653),(1730,960671696029296940649682370594),(1734,616566985867709920896671506464),(1735,129207382007955),(1740,120410079993883),(1741,16712007737),(1743,15772377223),(1745,1139547611365736648),(1746,1843233),(1747,126458199367766),(1753,127558852821207),(1756,129206845006024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31de438852712e1 0x24aa18cc31912dd 0x126263fc8610a4e 0x26463c4499855e) (w 0x1aee1a186ba98f3 0x31f2368c22d0da1 0x173c3f94c7d8b9e 0x32160f985bc8fe7)) (q (w 0x2ba2060c1c90181 0x7243374ae98422 0xc960f083248cdf 0x1bc2524c1c91491) (w 0x55415d4c9d8546 0x3286148839e8577 0x20d265bc1bf1255 0x2ec442c4cc18396))) (q (q (w 0x22cc0e188909763 0x2ec40e18cc099b3 0x338e27689549983 0x24ae4958525125d) (w 0x33be4b6852d10d9 0x33f64d78667134d 0x342e4d986671355 0x22aa4b7cda712dd)) (q (w 0x20e641c884915c6 0x25de4ca852512ed 0x2b8e49a86671265 0x348e4468667111d) (w 0x353e4be866712fd 0x222a66cccd910e1 0xadc24f4d538386 0x31440dc4d558c72)))) (q (q (q (w 0x31464fa8a510742 0x6226abc07d1421 0x36cc5008afb04c2 0x98626985508313) (w 0x10c259ec3c91679 0x15ac6434d6199be 0x21e40eb8836990f 0x24ca5d8ccc11762)) (q (w 0x262a660c9370cca 0x27ea6b4c98f0cca 0x263a6bdc4b10ab6 0x35f64db89710a4a) (w 0x26126c0c92b1275 0x34244544d838ac6 0x74c2d04d87989a 0x362e33289a89b13))) (q (q (w 0x85c6444d91936e 0x2b9c57f88a29b27 0x365e1fd80029b2b 0x36763f286650fbd) (w 0x191646e895d0c89 0x34162b08d050c01 0x36862398c750bfd 0x724441816b0eed)) (q (w 0x10c20bac1751146 0x30123bbc43914c6 0x15642ab84b10ab6 0x68c1f2800e94c7) (w 0xf401f8be1034a 0x12d445141a581de 0x301628c8294896b 0x151c2a284e90f49))))) (q (q (q (q (w 0x36a601e800c9b4f 0x67a6d5c4c90d45 0x27743344dad83e6 0x19a63f087d90f1a) (w 0x16d433b8673188d 0x75443c46698cd2 0x12d625a81e183c2 0x22ba339c58b0aa9)) (q (w 0x1f4a623c94903aa 0x5d40b58daf83aa 0x36bc4644175896a 0x36c601f80b69b5f) (w 0x36ce4a486671295 0x1fea035c06b17b1 0x10c23efc7df0cce 0xa7c3684bd991c6))) (q (q (w 0x2f1a14fc7dd1622 0x85c11382191622 0x124c5b246d18436 0x1f76618849d0856) (w 0x23fa5e3c4650939 0x1aa468348ff8c9e 0x36d631e8ce09a0f 0x220a22fc45f0285)) (q (w 0x206a6dbc9530aea 0xa2c1824dbb80fa 0x36fe1ff80029b7b 0x1a926e0c33507d1) (w 0x2fc26e1c0df01c2 0x5bc0ba4dc583aa 0x5b46d7416f896a 0x220c0ef884082eb)))) (q (q (q (w 0xfc22441df90ce 0xfae25e83ea90cf 0xfa65c783e90e0d 0x12826d5c6c31b55) (w 0x29842db4dc780ca 0x372e26485189b93 0xc4618884d70d49 0x137e005817f09bd)) (q (w 0x34826e6c4fb027d 0x28026e7c42f0926 0x110421288f30436 0x1962508065084b) (w 0x17d26e8c3f10005 0xce68a84470066 0x109226fc47509bd 0x345652f847717c6))) (q (q (w 0x9626e9c2c10c75 0xa412242598d76 0x17cc2318ac50572 0x31d2014c6070d0a) (w 0xae65ba8c0d00c6 0x191235dcd550d05 0x8946c9463f8c7e 0xf443548ad88c8b)) (q (w 0x191610d8644958b 0x243a4e0ca6b1381 0xb428d46af8d5e 0x71c41a40318062) (w 0x57c2a2483583a2 0x30364ea8b8514d7 0x7944358d111155 0x26340ea894a83cb)))))) (q (q (q (q (q (w 0x22a40ea89429a23 0x344668888b09b27 0x220c43181c31145 0x375e0e688569bab) (w 0x376669781011399 0x25e26edc6c10769 0x193c5f24ddd9b26 0x377e34286830c22)) (q (w 0x2c026f0c49716c9 0x18441c24de38c22 0xdc41198350870b 0x21604287fa9bcb) (w 0x212a1abc0db06ad 0x1dec13d4de785a2 0x1a7a6f4c74104f7 0x7f42de4deb8bca))) (q (q (w 0x7545298c0a9bdb 0x375e0e38dd694a7 0x2ede0ea8bb71815 0x22aa572c3bf15c9) (w 0x12d44a2888b038e 0x242c06d86a49bdf 0x29c40d74df18a32 0x37ce408831a94e3)) (q (w 0x2eba6fac3770e29 0x16f26fbc3bf18d2 0x31341d04205840a 0x281e503894c9bf3) (w 0x24da628c15518a1 0x21e26fdc9350cc6 0x37546eb885903b2 0x1a6611c86989bab)))) (q (q (q (w 0x375e22382410be9 0x16f2142c285076d 0x77441b41ef83de 0x75445b4dfd90f2) (w 0x75444f4dff9326 0x192c5b24e01922e 0x2e0664d8b809c07 0x1efa41ac8351bf9)) (q (w 0xd6a643cc87160e 0xb121adc3a1160e 0xd44163807d0462 0x1d1c3ba84110366) (w 0x2e142a34dfd8f1a 0x381e1f889069c0b 0x96444f4e09929e 0xb9c16942599a06))) (q (q (w 0x236c3608a5c9a07 0x193c14e868294bb 0x382e16c8002853b 0x1a1a53aca750a21) (w 0x98e1148263172e 0x6e25cbc00b1835 0x2e5c23d4c1b94aa 0x1126250849f0892)) (q (w 0x2e5e0d789d51a01 0x168a680c3ef0081 0x297a706c5b711be 0x23cc5004e0f88d6) (w 0x23ce22084730b92 0x22d2708c2c50005 0x11d44794e1387fe 0xc6018842491e7))))) (q (q (q (q (w 0x241a695cd2b0a91 0xe5a70ac8b507fe 0x272c6b24e178672 0x1e146b54e199422) (w 0x52c25b89d69c37 0x279e0f989e6896f 0x387621886cd17b5 0x1e4270fc14b0361)) (q (w 0x1e42066c4e7019a 0x2eca279c4f30186 0x1b241da479189aa 0x4bc1548b9c9c43) (w 0x2cc39181ae8553 0x4d406181ae9c47 0x75470a40c381fe 0x36c66d88be081ff))) (q (q (w 0x143a07fc0ff1c11 0x16542dc4e258866 0x224c0e38e149c4f 0x253c07f8991190a) (w 0xab40d440ff9c0e 0x385224cc6610932 0x253c07f885103a2 0x73470940ff9c0e)) (q (w 0x381c4a780ff10e6 0x203c35c40ff920e 0x149468a89728d73 0x1d0c3b88d1c9a2b) (w 0x384e04b87e29c0f 0x218a70ac24b1875 0x2a6c2a14e298396 0x2a16542850e9c57)))) (q (q (q (w 0x38b6180814b0a79 0x1522717c3010a79 0xcd43834e318972 0x1442719c6cb0dd6) (w 0x39c45b44a98952 0x38de5c285489c6b 0x35da71cc3ff040d 0x5cc31d80b1056e)) (q (w 0x2d1c61842b788e6 0x10c40978b92968f 0x183c6324b9382a2 0x1a0c5ce86850cae) (w 0x19ec67c4c65837a 0x57c29e4cf998ca 0x4745404d778602 0x38ee15e8002823b))) (q (q (w 0xa71ec0990005 0xa441d14e3f85c6 0xd7c35742998532 0x39062ad85428d5f) (w 0x16540fdc1fb0b71 0x39166cb890e9c87 0x34ea723ce0b0d05 0x34e42e44d3b8cb2)) (q (w 0x34e63088aa11812 0x39260af8e371421 0x4bc64d86571849 0x388469c86cb0552) (w 0x243ef412f876a 0x1b2c612c00f001a 0x1bb43738659189e 0x3092627ca2d0cfa))))))) (q (q (q (q (q (q (w 0x313c30886590c96 0x1bc458887de984b 0x326c007800d0012 0x1a0c7058c4f0c22) (w 0x12e42a24c25984a 0x140c182849a73 0xfdc632851907f2 0x192c33d859d09ee)) (q (w 0xf5408e8be114c2 0x8b4627860f1ae2 0x1b2c3758335065a 0x2b946d94005984a) (w 0x6cc4e48ae31a46 0x39c6ea844900fa 0x319428c80fd1b7e 0x1c1c08e8be109ee))) (q (q (w 0xe0419a8365045a 0x10c433d86cb0dd6 0x14325860f0cae 0x166278c250df6) (w 0xc2a073ca810e0d 0x39c67c8be3000a 0x309436586eb066a 0x140a002cc4f0c1e)) (q (w 0x47619d8227099e 0x222a002c12f0009 0x4be4a2892f1136 0x60e6208b971259) (w 0x240a142c6671319 0x376219dc101039a 0x227413a43d5839a 0x16424083f988d2)))) (q (q (q (w 0xe845358549051a 0x2024392876d074a 0xa360af86951016 0x2ea224c1cd1705) (w 0x3402044c0890076 0xf5e1eb894107da 0x4fa234c5610b61 0x2f405d8193005a)) (q (w 0xd423141938076 0x1065e18040806b 0x16763738e170dd9 0x2276250846b1041) (w 0x12b42d94903893e 0x3096190871695cb 0x8b611686cb1825 0x16f2609c2551901))) (q (q (w 0x17dc4f04c4183ee 0x2786341867d058e 0x313e2f8802f0941 0xec634d83b10aa9) (w 0x13dc2a680e109b9 0x1be4310854689bb 0x331c36d8ac08a9b 0x1f3c3ba810f16da)) (q (w 0x12e43e4880714e6 0x3196248849c8d37 0xf241c38acb0745 0x147c291879a9597) (w 0x1e1440a8ba69903 0x33e661a8924974f 0x2baa62fc6a918bd 0x94c00a82930652))))) (q (q (q (q (w 0x4dc20880c3026a 0xb346fa40c38366 0x94e207840d0592 0xa4e25384ab1515) (w 0x15fc4c087810a8d 0x1d0454d83298ab6 0x3a4273818a95d7 0x139405381328317)) (q (w 0x10a053c0e90316 0x97405780250276 0x1bb423185f30942 0x96305843b0b7a) (w 0x22a2021c0c30819 0x2be1d5850f0f8a 0x30e49d836f124d 0x248445a80ff13d1))) (q (q (w 0x26040af893681d3 0x4ee57389448267 0x1dec54385c1073d 0x97652b8b3c8317) (w 0x3592231ca6f0a1d 0x15222e0ccc714d2 0x1d041d78a9b0962 0x3f44c189d502be)) (q (w 0x2d3c57d846511e6 0xfdc49c808f01fe 0x34aa479c3ff116a 0x269a573c9d502be) (w 0x23ce4798b3d8cca 0x1ac151862f050d 0x1104123806b858a 0x127c25086850d06)))) (q (q (q (w 0x23cc4da82e31076 0x91e04783fb07ee 0x143c28884e50989 0x26f4364850289cb) (w 0x34542b080f31376 0x156c2db8991075a 0x260c21887e31816 0x26bc0b9846d08ee)) (q (w 0x2cf4568843b0cc6 0x119425087411536 0x310455d43ad893e 0x149420688731322) (w 0x3fc1cc836f0a5a 0x327416248f3929e 0x1bac01b8611067e 0x1a143418b9d0056))) (q (q (w 0x34bc163836510e6 0x34d41e08d6b1aca 0x23cc4dd8005137a 0x14141cc894f0802) (w 0x128407f81ab0686 0x23ce3268b92867f 0x25ca4a7cbc7173d 0x253c07e810f0a36)) (q (w 0x269c21d83fb1242 0x162c4c18665120e 0x2aec1e089bd17c2 0x24e46df88b501fe) (w 0x2bec4b949918ab6 0x275450180fd167b 0x2e4e6df88b501fe 0x11045a782090061)))))) (q (q (q (q (q (w 0x25cc5e680e8978f 0x2e4c4c18473178e 0x269c4e483fb1242 0x19943c28907135e) (w 0x3fc4c8840f0cc6 0x6ba074c9391b7e 0x524258843314ea 0x26462ab85510946)) (q (w 0x2f1e2398663135d 0xfec490810f1322 0xc6df88b501fe 0x2f1c2ff499181d2) (w 0x241c04980970fc6 0x384a4c8c0e91322 0x11042ff8b4f0412 0x241c4d789a708e6))) (q (q (w 0x26444b986630cca 0x2a7c5ed499181d2 0x21cc4dd8d730df6 0x26f41b6836f1576) (w 0x1e146b58411081e 0xfec4908b931392 0x199448389af134e 0x260c49c80ff0cc6)) (q (w 0x260a074c0e91322 0x36fc45a815f02e6 0x12841d68e249323 0x276423285490962) (w 0x2a6c5398c5d1306 0x26445e887410e86 0x91c0478973021e 0xfec4908663135e)))) (q (q (q (w 0x3a4168890710a2 0x24e46df88b501fe 0x128401b806a81d3 0x23c3428683093e) (w 0xc01bc3fb05c6 0x26ea035c0e9136a 0x91e1b2836f1aba 0xeb607e810f1679)) (q (w 0x33f41d68247157d 0x269e6df88b501fe 0x17dc302831b1375 0x8c43a685ef101a) (w 0x359420683510776 0x27743b88785048e 0xeb40d987431392 0x22d407f88e5133a))) (q (q (w 0xb341648cfd1b7e 0x1d362e489b5134e 0x203607f82470821 0x280421984e512e5) (w 0x91c1a882310bea 0x6bc0ab843d0f6a 0x27245328a791726 0xeb407f88e512c2)) (q (w 0x1c524d3cdbf116a 0xd3c1dd87731c46 0xb241238ae9081a 0x269c3c28489101a) (w 0x20403f8cfd075a 0x23944ce89610e9a 0x26d46df88b501fe 0xc1fd89210b92))))) (q (q (q (q (w 0x1ac42880e91272 0x18f41e086f88e9b 0x162c24e8ce1137a 0x224c2ab87a90ab6) (w 0x260c0a4814b08e6 0x22d407f8a110362 0x2a1c3c289c91b7e 0x1bfc53548938f0e)) (q (w 0x10c4263898315ce 0x146c28c84390962 0xeb44b985c70fb6 0x3f4490810f020e) (w 0x264448381af07f6 0x224c03e808100fe 0x23943c289c914a2 0x18746df88b501fe))) (q (q (w 0x11dc13f863a8dff 0x10c445e87e31127 0xecc3ed851b0872 0xeb44b988730b8e) (w 0x6bc5e880fd0202 0x24846df88b501fe 0xdd46c243ad87f6 0x22f4386887307aa)) (q (w 0x258422187e3017e 0x22d407f88e5133a 0xcfc28743759b7e 0x23964b9833f821e) (w 0x1f6c218889306ea 0x24842018dbf116a 0xeb43a18a7307f6 0xb121bac4331322)))) (q (q (q (w 0x179440682c70c5a 0xfec49085c70bd6 0xdd421c88e4858b 0x36fc45a8433058a) (w 0x29cc1fd89210806 0x12844c883ad0e86 0x241c1fd89210912 0x22d407f808100fe)) (q (w 0xcfa1bac6ff1b7e 0x24843a18a730806 0x6c4250843307f6 0x3fc6df88b51322) (w 0x26f42be8e02867f 0xf546b283b91576 0x10c445e887306da 0x110422184390fc6))) (q (q (w 0x1f6c449833f12e6 0xfec49084a1058a 0x1ac42883750dfe 0x1d344c880e9136a) (w 0x3fc6df88b51272 0x184470e42c58006 0x1bb43758c1f1a6a 0xdbc12389bb0b8e)) (q (w 0x6f44de8d6506ca 0xaf4160892114b6 0x1bfc162800307f6 0x3fc03588510e9a) (w 0x1ae07489b51272 0x3a628c8c8d15b5 0x9441a6839b0819 0x1ac70440ff8496)))))))) (q (q (q (q (q (q (q (w 0x91e02d807a80d7 0x1eda162c47316f9 0x7cc619433f81b2 0x6f41338a2c86eb) (w 0xe6e03e817284cf 0xeb61b68101157d 0x2f20b5c16b033d 0x29d44f4457d83fe)) (q (w 0x2bf42ac45eb821e 0xb6404645598aae 0x22ac0e6813a8c5b 0x180209dcd9510d6) (w 0x7ea37fc40f1496 0x31dc4c7474d8a2e 0x138627c84e08f6f 0x1f8e4a6876b081d))) (q (q (w 0xa406c7651155 0xb5c001485184ee 0x2396082850e90e7 0x2eba2d2c4fd0b49) (w 0x1a34300425d84ba 0x2a1c1d0892194d6 0x57c3a0877b1536 0x128249cc5611422)) (q (w 0x161c20a4961811e 0x185630a8a34882b 0x39e21686c901cd 0x16d24b9c5250b61) (w 0x131c43e49838a4a 0x25c0014991885a 0x1b0c26686a2934f 0x26ee3398dee935f)))) (q (q (q (w 0x106a318c4b10c61 0x210251ac2eb071e 0x20d444188a3038a 0x1a7e35e869e906b) (w 0x2e62002c2ed0009 0x7fc51a427984f2 0x28d62c387ee83ff 0xeb2525c4971b9d)) (q (w 0x9a413143ad839a 0x1d76107875c84c7 0x12da55dc0e30a31 0x173460944b7838e) (w 0x64e0f981928b9b 0x33208ec33d0239 0x141405740cd8842 0xcf621083ea815f))) (q (q (w 0x29a1f5c1f31b61 0x17446d340a783ae 0x2aee06d8aba83af 0x261c783890011) (w 0xbf2573cc7b0a19 0x2c6c44f4afd8a4a 0x2cf652189729637 0x2df645188ab081a)) (q (w 0x14422eec5dd086d 0xc1c00085dd019e 0x1e8440887670636 0xf34110871d0e2a) (w 0x1034208824b0642 0x1dc43c28d1d0e7e 0xdbc08787431392 0x177625c8c0c879b))))) (q (q (q (q (w 0x22023d0cd091855 0x156c2ba855714b2 0xd5c3514a598a7e 0x76c6a9886a86af) (w 0x2360c6808c9727 0x284a0c6c8eb0a89 0x68a475c3c11bd2 0xdec49d42ab8556)) (q (w 0xd844514b9990c2 0xd8645488a11172 0x2f1e26b8abb0d49 0x6125edcd470505) (w 0xc4c3524c139612 0x1840c24c2b89ae 0x30ce6ff8950830b 0x2432646cb1b116d))) (q (q (w 0xdbc4db40c38186 0x209a67ec91f129a 0x3592156c04b055a 0xb4441b4d0186de) (w 0xd861b088a31166 0x2adc44083d11279 0x34563628602956f 0xf4a316c2dd0c59)) (q (w 0x327431d43d38782 0x29541d24c9d8c66 0x34ae25c83010a92 0xed401281170b6d) (w 0x252208bc6051ab6 0x26aa6a3c94d0cca 0x356e4dc8d538cca 0xe941e083011379)))) (q (q (q (w 0x43c45749bd8746 0x2ffc0014d719236 0x36c66df813a9b4f 0x222c4a281dd1091) (w 0x86c35241dd83be 0x14642aa890501b2 0x9842698bf508f2 0x38406f8a2e83bf)) (q (w 0xc9c14b87149b9f 0x103c20682510df2 0x154145875c9bb3 0x37e202ac3a1073e) (w 0xbca6f4c879077e 0x371c5ad42f388a6 0x195c3844dc78872 0x2f926facbe10862))) (q (q (w 0x4ea6fcc2d705b6 0x3bc0b54dff87e2 0x316662c86f882d7 0xa60ecc1d1bbd) (w 0x12445a94ddf98f2 0x31e2701c49f0942 0x2f1e2e28003178e 0xc24888cb11bd)) (q (w 0x13f46f548cb89de 0x232c2188c3109ee 0x13bc53080571752 0x297c26d405796aa) (w 0x18e5aa84f700c6 0x31340dc8a551651 0x2f0c25c88a10792 0x136e43c83af114e)))))) (q (q (q (q (q (w 0x136a465c301190d 0x2d54454855b00c6 0x15c45a889f0a2e 0x15e53088b91b2e) (w 0x18e45083d118a5 0x8ea26dc3ed1919 0x3694635423b8972 0x228426d83ed1146)) (q (w 0x22a42ad889f1196 0x145c43c88b916aa 0x22d45308af3116e 0x18cc61f44db9b2e) (w 0x13f421884970922 0x2282465c0570b8e 0x2a1c6338c3f04f2 0x1e143c389f514a2))) (q (q (w 0xd941c0840d17ca 0x2fec6ea83850dd6 0x22d45aa88a91196 0xf4426d80570b8e) (w 0x145c43c83ef1146 0x22ca13cca611172 0x22bc13c83818cca 0xe04457427980ae)) (q (w 0x1e14555889a8703 0x22846268b2913ea 0xf442de81c11786 0x227c51c88a31196) (w 0x22a445a84db04f2 0x21e453088b916aa 0x2f7410342798a2e 0xfdc60e80370d82)))) (q (q (q (w 0x9e428b80031472 0xb1c52688a2870b 0x2f942ad88df1a06 0x1bb435386c10c22) (w 0x145c43c88b90dd6 0x2dd421881c114c2 0xe1413c80570b8a 0x2f9417388a287a3)) (q (w 0x1b943608c6b0d0e 0x380a26dc3650d4e 0x98c26d88db178e 0x2dd4218849707a2) (w 0x156c0e083850b8a 0x21e453088b916aa 0x16f413c80570a2e 0x1be41e4806284c7))) (q (q (w 0x145c43c88b90ab6 0x15c1318b650c7a 0xf24628406394c2 0x18c4128bc31142) (w 0x22e45aa88a90ab6 0x9e4530851710f2 0x13f46f0843080c7 0x15e02b826300c6)) (q (w 0x25d2031c27909de 0x98e4578c3f0cca 0x224213cc6651bcd 0x33041df8ab90cca) (w 0x21ec0a68e04870b 0x25f4446896d10da 0x2e1443d43d1915e 0x25c44c088710652))))) (q (q (q (q (w 0xf4433288b31122 0x1284232843903de 0x156c04789d9179e 0x29844e3857f0b2a) (w 0x136e1fd891e892f 0xca43e7874717a2 0x271c2bf85950f02 0x10e44b885bd0382)) (q (w 0x2a5c437432994c2 0x21b4438866714c2 0x1b961fb8ae28d0f 0xc62a82e11c71) (w 0x16f4530845d0d0a 0x22ca43dc12d0b2a 0x21ec4e3832907fe 0x352c459487b88ca))) (q (q (w 0xefc37243298652 0x151c3e7878d081e 0x348c6d9814d0006 0x28b413182c71a9e) (w 0x298422e8ce10d0a 0x16f40e0820303da 0x156c43d86870652 0x98e232857f0b2a)) (q (w 0x10e422e8a2d12dd 0x19ac13146e594c2 0x1194194868690f7 0xfd448d432990f6) (w 0x1d1c2078bd1070a 0x9e42a387cf0f1a 0x167c4578d47029a 0x22344b6886d1a96)))) (q (q (q (w 0x156c194866512fa 0x125c232857f0b2a 0x29842de81c10872 0xffc1e8432990f6) (w 0x98c09689c70cca 0x21ec53084390652 0x15fc2ca855b08ca 0x33f444d83cc84c7)) (q (w 0x14b4343859f1a8e 0xfec4db891f17aa 0x29cc3c289b51542 0x1d0c4e484b913ba) (w 0x22cc3c0881b031a 0x266c470898112e2 0x16542ad86ef1122 0x10e422584330afe))) (q (q (w 0x127c04c807d08ba 0x16f40e089c704c6 0xdbc55f432994c2 0x33bc2cf8d4704f2) (w 0x26a448d8d7117aa 0x63455a8aa107f6 0x22344b688af029a 0x704194866512fa)) (q (w 0x117403e80990b7a 0x298424b849f0872 0x15fc2ca855b138e 0x1a1204cc2630866) (w 0x127c2828b691c76 0x2641318bf90dca 0x223466b88ae8133 0x38ec0de426392fa))))))) (q (q (q (q (q (q (w 0x15fc2c88c310942 0x2bac40d43298132 0x199444889811166 0x15fc2ca855b04c6) (w 0x127423289c70daa 0xca404c84a100fa 0x2f3c6ea40999b4a 0x20d2131c59507e2)) (q (w 0xc2ca826307e2 0x247458789b084c7 0xcdc09f43299296 0x71c2084337828a) (w 0x5346268880870b 0x2ea1e6cd09125a 0x16340d74247848e 0x125e3058a6087a3))) (q (q (w 0x2b022c6c52d174d 0x20143bd8b29162e 0x21a41b689428b3f 0x243c0e8883c8d0f) (w 0x1b963fe89148dab 0x22422ddc2dd0b75 0x21623fec8b3038e 0x297a43dc8b70a5a)) (q (w 0x16c2032cbe300ca 0x103c20685b305e6 0x272439c87850faa 0x6e2179c3bf0e82) (w 0x6e625c8359153a 0x10c245ac42f11e5 0xcd45c048cb8426 0x23ce0258a8d181e)))) (q (q (q (w 0x6724b6c5c31b85 0x764445419d8b2e 0x245c29e88aa92df 0x26d622b84f292eb) (w 0x28b608a811b1191 0xe8a160c2c10005 0x5b446447798ef2 0x29364d38b3900c2)) (q (w 0x232452fc0930005 0x29364d38a4d09b2 0x297c46484d91671 0x293c5aa4a97934e) (w 0x7046f78dd516f2 0x2b2c4a94a4f93f6 0x2ad64b98951000a 0x2de45aa8db5070d))) (q (q (w 0x351c55a89451456 0x27243bd8a870faa 0x156c5278e1f0e82 0x364493847313f6) (w 0x232426c817d01a6 0x220c54b814900c2 0x14fc4d3807d149a 0x34e2e98b411146)) (q (w 0x232426c896d1671 0x34c4a485c3161a 0x3645b940d3934e 0x269c54b80611192) (w 0x1502069c0d31282 0x237c155494181e2 0x1afc36082bd1196 0x82c57889510d7a))))) (q (q (q (q (w 0x1a9c4318941128a 0x29c26142ab811e 0x292409e84a70956 0x1ccc3a08a9b0e72) (w 0x29e0af81b50e86 0x81c05385bd1289 0x23c42082ab1106 0x2fc28289470d12)) (q (w 0x6d43a189dd10c6 0x34c4a1892702be 0x351c00188a300fa 0x484351890f1786) (w 0x47c516890501a2 0x269c46484d701fa 0x3460478002814f 0x232426b80a70a31))) (q (q (w 0x36467240a7934e 0x269c04988c9014e 0xab447940a78006 0x1161358044823f) (w 0x253442781d11165 0x4f636a889e8243 0xaae4208c411c51 0x7340e88c411065)) (q (w 0x20d448482ab8556 0x12e434d8a6a857b 0x82623b82088d83 0x2b0236ac4250882) (w 0x57c2a448df8d52 0x267464a896a91e7 0x172e2e885cb12f6 0x25066b289cb13a9)))) (q (q (q (w 0x271a387c02d0e1d 0x11dc140496b87f6 0x267623b8bee8503 0x269e06e80d91671) (w 0x37ba515c663111d 0x1f42f54a499b4a 0x9ac30d4a4d8866 0x1e34257446188c2)) (q (w 0x3502257c7c114f2 0x3592527c6710cee 0x36fc45b4a979486 0x2134168894a956b) (w 0x305464d8b34957f 0x2bae22080649597 0x1afc28c83570dd5 0x355414143578992))) (q (q (w 0x11b4326829d0d06 0x36fc6234b0d94b6 0x2c5e64b8514961f 0x2d061ed83df001d) (w 0x2e1628a85e51be1 0x14545c285e51855 0x2e9e3b68542970b 0x2ca5e3c6631361)) (q (w 0x2f760d981af0102 0x2dfa035c3f700d5 0x1cc23d42c5858a 0x1ae035890696ff) (w 0xd42483c4331509 0x1d843fb4a8586e6 0x188c13ac2750c92 0x1be4147804d00e2)))))) (q (q (q (q (q (w 0x1c41fc4761831e 0xe8c2a3828f009a 0x1ce43bd8a9b031e 0x1c629688e4809b) (w 0x128a101c2030b71 0x11cc147c443012e 0x29cc504850e87f3 0xa4c2da452d8e86)) (q (w 0x1e2c5478a410ada 0x9d22b6cd6b0782 0x151c14880590906 0x35ac3c28a5107a6) (w 0xa4625c828c84eb 0x1fde1f783fb11e9 0x2172472cd970d5d 0x1e340c848f587ee))) (q (q (w 0x151c31e87cf0d06 0xf042b58c3d02aa 0x216415e8d648323 0xffc01b88630d5e) (w 0x21843c6800307e2 0x218c2ad8cfa9413 0x20bc00183f10b6e 0x23d443088771412)) (q (w 0x36c0db81289413 0x2dcc65a85bd0d46 0x31444124bef89a6 0x18f442b83c9070e) (w 0x23d44308b650a2e 0x1a9c5f788690ab6 0x2824354806b0b6e 0x216a1c3c87510ee)))) (q (q (q (w 0xe1c42dc0f11b8e 0x2824354806b17c6 0xe1e6cb887510ee 0x1a8a42dc85b1a69) (w 0x273247ac4fd09ee 0x218c42c8b95029a 0x3f40e08417036e 0x13f428c86eb06ca)) (q (w 0x5362de85b709ee 0x21741708b59040d 0x3834614849f0162 0x21a442b814d0862) (w 0x2f8c42d8b6b0a2e 0x21dc1c385b70b7a 0x2642db40b195d6 0x2c657580b1029b))) (q (q (w 0x6de08f84971541 0x21bc43686d50005 0xa32170c6630cca 0x217c2df88690602) (w 0x49c6eb83f90962 0x21bc436800317ea 0x21c4331866505c2 0x1ac66588590162)) (q (w 0x170c6eb412790c2 0xb84437886d0006 0x2c443886630cca 0x1aa058cbc3024e) (w 0x141c2a2412782f2 0x157c54541798b56 0xffc57f42e18aba 0x1d5a1c3c85d10d6))))) (q (q (q (q (w 0x1aa03bc4a100ee 0x9ec03544179386 0x214c349899284f7 0x21c4082891e892f) (w 0x1d5e2bf8b468a0f 0x1552058c1010161 0x1a9403548578afe 0x216e22e87dc8d4b)) (q (w 0x167c3a0485d8c32 0x167c2ad8c0c9387 0x2736517806a8b3f 0x2ba2058c0b10715) (w 0x1aa1c5c233046a 0x198c4a64a0999ca 0x1d5a57fc94b145f 0x2f3c41a4b478b22))) (q (q (w 0x376c56548359baa 0x9a40a34b598552 0x1532134c4610c36 0x218a230ca9b150e) (w 0x37146fc4387870e 0x35fa16dc2d705b6 0x2874450454d871a 0x1fca30dc8a31172)) (q (w 0x7344194bef852e 0x74442c4833906e 0x286a0f1c83303c6 0x1b1c5c5483382be) (w 0xd9c02a4a1b99d6 0x1aa02ac2510602 0xc2445b4a999532 0x134e269806a8613)))) (q (q (q (w 0x1aa186c30d00d5 0x1b1403546c78d8e 0x1a86350806a8d8b 0x1aa351c6a300d5) (w 0x1a242e445c38b86 0x1a5e34b806a8b93 0x1aa35ec6bd00d5 0x132403546c38d86)) (q (w 0x1336266806a8993 0x1aa268c4d100d5 0x135c03544d989b2 0xc5e344831689af) (w 0x1aa35fc6bf00d5 0x2d3403543138626 0x2cae3448b2a969b 0x1aa2e3c6890b8d))) (q (q (w 0x305c0354827904e 0x30563448cac97eb 0x1aa60bc6891999 0x2dd40354c1d99e2) (w 0x30a6616806a96eb 0x1aa616c6891ab1 0x1a246674c3d99da 0x314e692806a989b)) (q (w 0x1aa635c6891a41 0x1a2459748db91b6 0x1fbe34487ee965f 0x1aa078c0f100d5) (w 0x147403540138026 0x27464e8806a8a3b 0x8aa3c9c79300d5 0x1e74035422b8d12))))))))) (q (q (q (q (q (q (q (q (w 0x22ee34488ba8f3b 0x1aa610cc2100d5 0x32d40354a95952a 0x3256659806a990f) (w 0x1aa1aec35d00d5 0x242c0354c9799ea 0x2dce5b9806a9217 0x1aa025c04b00d5)) (q (w 0xa840354a8d951a 0x1896312806a8543 0x1aa075c0eb00d5 0x31cc035436386c6) (w 0x13be277806a98e7 0x1aa0c4c6890311 0xc440354b8b9716 0xd2e1a5806a8623))) (q (q (w 0x1aa15cc2b900d5 0x1a2414f4cad9b56 0x292e3448a4a853f 0x1aa51ac6891469) (w 0x1a2426f46d18da2 0x32ce6f8806a89bf 0x1aa130c26100d5 0x27040354c5198a2)) (q (w 0x32d63448d489383 0x1aa551caa300d5 0x1a7c0354a5d94ba 0x2a86550806a8d3f) (w 0x1aa5f9cbf300d5 0x1a2420a43b18762 0x26be4d7806a882b 0x1aa270c68909c1)))) (q (q (q (w 0xab40354cbd997a 0x332e6e7806a855b 0x1aa5c0cb8100d5 0x345403541df83be) (w 0x26f634489bc999b 0x1aa607cc0f00d5 0x23ac0354c2b9856 0x6760ce806a91d7)) (q (w 0x1aa4b6c96d00d5 0x1a242e540d381a6 0x47e08f806a8b97 0x1aa1abc35700d5) (w 0x2e1403546899b96 0x29e053806a970b 0x1aa47ac8f500d5 0x2d6403541b7836e))) (q (q (w 0x2336466806a96b3 0x2102035ca1b00d5 0x281c49b473b8e76 0x333e6c189929437) (w 0xe8a562c36f1589 0x5542b583c9074e 0xe9e60d87be82ab 0x1efe3c28a65198d)) (q (w 0x1c2438386570d9d 0x25e429289848d9f 0xe7c58386f49837 0x196e32d897e960f) (w 0x335e48e8663123d 0x223e44781c91161 0x8f6223823d0be5 0x31aa672ca17121d))))) (q (q (q (q (w 0x31aa675c42f08e2 0x33b621784710b0e 0x185a672ce0119c9 0x185a677c1cf03ce) (w 0x70e43f81d90386 0x7662d68bcf19c9 0x70e0ec81c310bd 0x243c0f38e43122d)) (q (w 0x70c0ec885f07e6 0x73c71389168c2f 0x217c0e18617113e 0x4f20e1c1c103b2) (w 0x70e2d681c3162a 0x4f230bc0df0d45 0x4f650b81d90b5a 0x217c6d28cef122d))) (q (q (w 0x1abc6b2413d827a 0x127a0ecc13d121e 0x1e1403e8a511aea 0x2f0c48681d91c32) (w 0x24542de81eb113e 0x156c2ca8581124a 0x766357890f027a 0x7ae07e8afb04b1)) (q (w 0x7662db8ded03b1 0x16b648d8665123d 0xf4a42fc5950b6d 0x243450bc2c70c7a) (w 0x7641fb821302a2 0x16dc2ad851711e2 0x7dc487885f124a 0x16f42d6813d03fa)))) (q (q (q (w 0x7dc01281d891e3 0x76647885bd0a82 0x35ac338c6710de9 0x2a1c37a48f18782) (w 0x30c57e4b158f0e 0x391a672c93b125e 0x179c7084cef8cb2 0x1964173868299e3)) (q (w 0x33d66df890885cf 0x16f432c867905ce 0x1bf445042e78382 0x2204496892f1256) (w 0x4ba33cc3430082 0x277c206412f8e8a 0x2a32495c36f0dbe 0x191c37c4cfb86ca))) (q (q (w 0x1e7c3a78749078e 0x93c2288023086e 0xd3c6b6834c88a3 0x191e333891a869b) (w 0x127c42e80ad0d09 0xcdc51180d9033e 0x1c0423d800f1476 0x162c005864b0cb2)) (q (w 0x184c2cc803f01de 0xc2c00740ad97c2 0x19f40a882e915c2 0x184c0568b2d0d06) (w 0x3bc4848be10382 0x1d405e40ad8276 0x216c674415185d2 0xbc40de8df5035a)))))) (q (q (q (q (q (w 0x3a174c3e305da 0x3e0a08389071e 0x1e4077819f01b2 0xf8c17382e903ca) (w 0x165c2c58599015a 0x15f2056c00b0382 0x7961788431007e 0x2204174c6c10d45)) (q (w 0x45406e888707da 0x22540058007120a 0x3cc007457d85da 0x13f42c188890afa) (w 0x2c2ad807b03ca 0x184e1788aa48afb 0xf5c1f682e90cf1 0x264c0078905022a))) (q (q (w 0x13dc27e858312f2 0x15f40f281c901e6 0x1ec003855b1726 0x2c0e088390c26) (w 0xfbc0e182ed05ce 0x1a8a174c0ad1bde 0xfb433c85250372 0x3f4482811507ae)) (q (w 0x13f42c1800f1152 0x76c0f280f309ee 0xba471a88ab10f2 0x70c173861300f6) (w 0x2b46f7883907de 0x156c0e080070016 0x2401d8146801f 0xe241c7800c8013)))) (q (q (q (w 0x51c1ee8da8815b 0x243e980ad0836 0xfc12340f389fe 0x76c079843103ca) (w 0x184c178800f1156 0x37bc17381c11072 0x34135814681e7 0x1c0407d83dd0cfe)) (q (w 0x1f9a006c0ad0836 0x2ea056c8d70392 0xec0f288f9005a 0x2e4c006807b015a) (w 0xbc430982e701e6 0x3c0e08def1072 0x235c0e98010801b 0x36bc016837480f7))) (q (q (w 0x2dc405d819b00e6 0xfc006800f0382 0x242471f89090276 0x4fc08d88d681e7) (w 0x61207dc19b00e6 0xcdc0cf811b108a 0xbbc1f083e501ea 0x162c07d8b7107d6)) (q (w 0x70409d803f02a2 0x3c218890901e6 0x374400685970b32 0x4ac33d803481f7) (w 0xdfc19b8a150616 0x54400782ef07c2 0xd60e0800d007e 0x1cc09f802d11ad))))) (q (q (q (q (w 0xd45b880bb0336 0x4ec01f81c101f6 0x3c218890901e6 0x374400685970b32) (w 0x38fc04380ba806b 0x704484813b007e 0x166401a8431001e 0x366e8800d0b2e)) (q (w 0x37545c982051761 0x374409d400f8356 0x28e40d5800f0b2a 0x16546e88db0801f) (w 0x3ce0f3896e806b 0xe1c07987211289 0xd46df8dd481e7 0xfcc41c400f801e))) (q (q (w 0xd66df826303ba 0xd601a8bcf001d 0xd601a8dd11bdd 0x2dca07dc8571375) (w 0x5464e8841701b6 0x32520c2c6471239 0x66e0a884170762 0x270446083550309)) (q (w 0xc4c2698b61190e 0x1e720dcc151082e 0x5fe0a8817f190e 0x66c0bf8b750371) (w 0x66e06c8b7282ff 0xebc2e287ff1671 0x2dcc643817f09a6 0x6e6197831682ff)))) (q (q (q (w 0x25a20e1c38d17bd 0x237a0edcaf515be 0xce456541dd947e 0xb7416c8d5d076a) (w 0x79e24a899283cb 0x21ba102c36f0819 0x91e1b688710cc6 0x198c4d98a4f1319)) (q (w 0x9ae3548aec84c7 0xb9e55b8b5712a5 0x1e34174c8250ea5 0xbbe59e820485db) (w 0x1042178ca6515e9 0x149433443139486 0x36bc46b433786de 0xd5653d86e28673))) (q (q (w 0x11bc24e437f8a1a 0x57c71b43af9b8e 0xa144c543b193aa 0xf760ea894c850b) (w 0x103a1f5c4650761 0x25dc4df446f9062 0xb9c55b89268afb 0x374387812a85cf)) (q (w 0x19944be45839b2e 0xfc46a345979302 0x2cdc2504599938e 0x184e2c1851301ba) (w 0x191e36a85c30bd9 0x37404986d11b39 0x144c08d86470006 0x38aa323cd970b06))))))) (q (q (q (q (q (q (w 0x23bc23287410ac2 0x1ec5c0863b0366 0x86c11288d711a6 0x31e404982170446) (w 0x12c407e86470006 0x160c08d861301ba 0x297c113422380fa 0x160c08d80dd0446)) (q (w 0x88e2c185130942 0x88c113cbe30251 0x88e2c18d9701ba 0x160c06e8d97044d) (w 0x6860fa81a0844f 0x23bc4628561129d 0x2f0c001820911ae 0x191e10480028c27))) (q (q (w 0x1f4a309c61311a6 0x682309c6130c8e 0x11dc251806100b6 0x16c03d87d280b7) (w 0x367202dc9091072 0x2c64575849d08ee 0x89c08d805b0c26 0x13ec06e84e101fa)) (q (w 0x144c1118c1709ee 0x2c646ce405b8b06 0x11941dc872680f7 0x18d431d83b70c7a) (w 0xf446068149118a 0x234c03d88ef0ac2 0x86c482842511ae 0x3f408d8d330fa6)))) (q (q (q (w 0x13dc06e84e10962 0x160c2898223182e 0x68641d812880f7 0x160c06e8d9700f6) (w 0x104c05d407b80b6 0x4ec013802d0e0e 0x36ba013c1c10252 0x1f4c46b80ad13fa)) (q (w 0x20a2013c0270236 0x119425088c500fa 0x158410d863b07da 0x235c4698daf11de) (w 0x3f408d8d330fa6 0x13dc02d807b004e 0x88c2708513182e 0x68406e8d970b06))) (q (q (w 0x160c6cb80dd00b6 0x160c289805b1586 0x85c10d863a804f 0x2c2c239802d0c8e) (w 0x160c28980dd004e 0x160c289849c804f 0x1ee1fb892880b7 0x280406e870f0fbd)) (q (w 0x172402d847503e2 0x16e2c184d3004e 0x192056c4650945 0xec449e40658a26) (w 0xec448641a1930e 0x9c61841f1922a 0x160c2898c17085e 0x13241d7405b80b6))))) (q (q (q (q (w 0x16e2c1851300b6 0x144c06e89ff0fbd 0x160c02d8065004e 0xb401887de804f) (w 0x144c250858301ba 0xfdc46240318b06 0x7041008e490136 0x127446984650b7a)) (q (w 0x160c28984b116f2 0x1f4c6cb812900fa 0x3740138031005a 0x9e2c185130942) (w 0x9c00180930941 0x9e6df85830a26 0x1a8a018c1051509 0x272c5d7405b8d4e))) (q (q (w 0x71c0878df680cb 0x4d44da81368137 0xf043384129890a 0x1e2437788a30c36) (w 0xfdc0e3c8a11056 0x15ac40688791bda 0xc35486ef0a7e 0xfc40e342019166)) (q (w 0x2d3c22287d309be 0x11cc2ff8c790946 0x156c35482011152 0xc33288af1562) (w 0x156c08f41c79166 0x361c1e4804c8403 0x338a111c56b02aa 0x2292113c955021e)))) (q (q (q (w 0xe7439f43af87fe 0xdb46978449076f 0x2f441ce840c87db 0x2214620895903aa) (w 0xfb4432809b0e7e 0x35744b1439d927e 0x1dd41ce836506de 0x13b43e0878d0e8e)) (q (w 0x3594494439d821e 0xfc449f441387ee 0x104416381bc885f 0x2c72264c36f0893) (w 0x255226fc4210846 0x1ec49f8aeb073a 0x107c479439d87e2 0xe7447b441f8842))) (q (q (w 0x22941ff88f6873b 0x2d6c69b439d873a 0x1386269847313f6 0x5cc4948a0312ad) (w 0x10742f5807d07ee 0x5cc4ab441d8842 0x22941fb8929083e 0x74c2de89588843)) (q (w 0x704210808f1086 0x1ee43a38a9b083a 0x22940878ce30f82 0x259220ec95507fe) (w 0x104420982c7037a 0x1e3401b884303a2 0x24fc452841f0f9e 0x2d7c0c041d19252)))))) (q (q (q (q (q (w 0x134c2708b3916a2 0xfdc0e889570827 0x74620e83ff07e2 0xeba20ec4730d39) (w 0x10744ab841f883e 0x171c26f88090eda 0x23dc03d839d03a2 0x107635f86ea83a3)) (q (w 0x9f2210c3f711ed 0x171c18086350c7a 0x9f637586a70d7e 0x9f413b8d7f0de1) (w 0xf04376860f0862 0x7441b2839d0846 0x10ba13bc4211252 0x9f60e8896306de))) (q (q (w 0x24fc376861104ed 0x9f4002896507e2 0x1aea0e8c1d106ca 0x23dc0e8864d08da) (w 0x744333895c83a3 0x2c7a0e8c39d12b6 0x4e26984730026 0x9de47b8227075d)) (q (w 0x7444af866512b5 0x25b426c8b3884fb 0x107c54e8226873b 0x2ce406d89571766) (w 0x1ee454d841e875f 0x135c26c822712ae 0xebc352422791ee 0x25b41ff88a5044e)))) (q (q (q (w 0x170c44987ad0f06 0x202413e88f709be 0x7444af866312ba 0x9da03dc8f700f6) (w 0x9f4575807b024a 0x1ec1fd891080f7 0x133465e407b91ee 0x89e5a385b683a3)) (q (w 0xa13bc5c31841 0x32f213ec1270482 0xb0c25043af89a2 0x170c2f6841f824e) (w 0x208213ecd9704fa 0x308413e85c30f9a 0x9fc6bc44218b86 0x1b0c5c584d1042e))) (q (q (w 0x1084222843b0862 0x36e2211c27d0ca2 0x2fd461e842f8876 0x9f2211c27d0846) (w 0x170c6108c3d085e 0x137e13b8be7085f 0xa841fa800b0505 0x96c15987ed1a86)) (q (w 0x10fc3c9868511b6 0x170c2158d1308ba 0xa8c317842304fa 0x137c13b8421085e) (w 0x9de63481ae84b7 0x173213ec9db0361 0xa0e37186e10d5a 0xa862ab85ff0301))))) (q (q (q (q (w 0x1462151c4731699 0x2e340d742b395b6 0x21040e588a287eb 0xd820f1c1e310c6) (w 0x57c1fa436193f2 0x104458288608843 0x11a43f0878d0486 0x7a41898ae48847)) (q (w 0x157c2ae8c0083d3 0x301c350431380f6 0xce2e180328857 0x247c4db8d01126d) (w 0x3582217c9b9129a 0x9fc001445d8d12 0x137e2e1845d0f9a 0xafc122822917b5))) (q (q (w 0x2e143528bf3061a 0x85c26b8c2b0622 0x11743e6803309be 0x1adc3f540338b86) (w 0x16cc23484530a3e 0x1d044e48a870faa 0x2e2a114c07b0ac2 0xac2035c06b0d8a)) (q (w 0x304446424587ce 0x26ac4cb88d9115e 0x16d2158c07b1316 0x1edc53143118a4e) (w 0x11764c785050a0e 0x33ca237c46f1299 0x183411e44df9606 0x6c452386f8847b)))) (q (q (q (w 0x26e445987fd0ed6 0xc9c24687f289db 0x1dac47084ed031e 0x9443a08a870e72) (w 0x1f8c44889b9172a 0x22cc0d889c90f0a 0x1f8c27682970806 0x100c0d889c90f0a)) (q (w 0x1c646af448d9166 0x6424180530536 0x151c0c786f90192 0x1ce454381af1952) (w 0x1e143c389c914a2 0x213a064c07b0ad6 0x7240e2898f179e 0x71644888b319b2))) (q (q (w 0x10220e4cd97123d 0x286c1ea429b8f22 0x14644b844ed929a 0x2d243bf872317a2) (w 0x5241f8894d0ffa 0x5dc45980e101b2 0x24dc180816d1122 0x25c227dc91f02fa)) (q (w 0x1f45c3450797a2 0x18ec137849f074a 0x5242048473038a 0xc040bb88b302da) (w 0x365c48f817d126e 0x2a1c3b045838b8e 0x2f441fa87410e72 0x28241e48971021e)))))))) (q (q (q (q (q (q (q (w 0x15fc62e89b9109e 0x24dc45980d90292 0x365c48f889102fa 0x3844fd855b138e) (w 0x5b42c181c50812 0xfc44a6457f82ee 0x263c4cd88e105e6 0x66c4b845ed80f6)) (q (w 0x156c2bf85ed17a2 0x71420489c713f6 0x5246cb891f0b06 0x24dc0bb88b301c2) (w 0x15fe0b6889102fa 0x26dc4a68a1b0409 0x5b40be8ccb07e2 0xe8a2c1c3fb123e))) (q (q (w 0x26e41e486f50c46 0x1dec54387850b06 0x247c5e887411392 0x1a8c1fd89710d4e) (w 0x25b44d688010536 0x38406f80d90292 0x5f449b81771166 0x5f62bf816d1122)) (q (w 0x5f400183fb09f5 0x5de0bb816d038a 0x103c206825105e9 0x22ca0bec78d0e4a) (w 0x16044c742519b7e 0xa6e45981c5039e 0x1a8c27e80f10861 0x15545b08b7301b6)))) (q (q (q (w 0x2002078c4d902ee 0xfb44a68b3907e2 0x1f843ba87470f1a 0x21c463b85b104a2) (w 0x13640bb85550ab6 0x247c0788971126e 0x1ec5ee829285eb 0x128421d840887db)) (q (w 0x2ddc03e8d371672 0x13ee4598bd113d2 0xe4c54685a50dd5 0x22445bb82f3129a) (w 0x24dc2ad899b11c2 0x25322bfc07b131e 0x51c1b283931aca 0x3bc0f989b9007e))) (q (q (w 0x1e142bf86731a6e 0x2d8449b85551392 0x25c427d84d902ee 0x13640bb855501e2) (w 0x25341e08dd88b07 0x2f744dc860b1ac6 0x1d1c54386731a6e 0x1f843eb8b770f1a)) (q (w 0x266c47085b31a2e 0x1ec45989370ab6 0x2cec24482208b4b 0x1e643118641129a) (w 0x182c28f832b1ac6 0x19cc69b85b11372 0x1dec54387850faa 0x129c3a089c90afe))))) (q (q (q (q (w 0x10242d284ab09f6 0x160c4278b39135a 0xbd46df88b3021e 0x2d844cd88e1131e) (w 0x13640bb85550ab6 0x247c0788971126e 0x1a8a17ac07b0db2 0x1d0417b8a8717da)) (q (w 0xf240878baf04ba 0xfcc6a5839689f7 0x1a8c3758b7b061a 0xfcc1ff846e872f) (w 0x1a9c37b882f0f1a 0x13ec45981ef072e 0x215c44889b90792 0x15542ad82f50b02))) (q (q (w 0x25c449b84d902ee 0x2a220f7c91f01e2 0x754427894d007e 0x21c44c780ef03a6) (w 0x71414d8d370b02 0x7bc0e08dbf1166 0x7be26c81770aaa 0x51c06d8a1f0d45)) (q (w 0xfc07781f906ea 0x106c16f800283f3 0x1b8c2f1845085bf 0x2a1c4ee80310a1e) (w 0x1acc35a877514f2 0x1f843ea87d70fb2 0xa6c1b9897315fa 0x43c2ad899b11c2)))) (q (q (q (w 0x326214dc07b1166 0x27a42878081087a 0x1d1c53c8ac717a2 0x1a4c3f087d51672) (w 0x21c40fc884f03a6 0x34dc4dc844b0536 0x156c47086730b0a 0x24dc26c81770aaa)) (q (w 0x25c4459810f136e 0x1ec0788d7d131e 0xbd64f7897283f3 0x7e444881c5175e) (w 0x5dc2aa855b131e 0x43c4db893709b2 0x7e607889711166 0x22440e284fb1371))) (q (q (w 0x24dc2ad858110ae 0x19cc4dc43979166 0x7541778a1b0782 0xe5c4c781f9129a) (w 0x5dc2aa855b1166 0x3c44b8893709b2 0x19cc50d40f1936e 0x247c4a6842f05de)) (q (w 0x26dc4b987e10f1a 0x7bc6df80f083f3 0x3c65e18d97123e 0x7be39f89f10dc1) (w 0xe5e44881c504b9 0x5dc0718b390811 0x19cc53f8a1a8793 0x21c40fa814088a3)))))) (q (q (q (q (q (w 0x263c6be89b70536 0x25c469b85810af6 0xe5e1cb88b28537 0x263c4a681d503f1) (w 0x34dc2c0829b0af6 0x15542ad8937072e 0x365c48f88b3021e 0x33f413b41f992e2)) (q (w 0x114407d8b77129a 0x26e4339822d14fe 0xffc459810f03f2 0x6e418b832d0006) (w 0xbdc1e48d97123e 0x1c005890501aa 0x38c0bb8b390b92 0x35655d897101e2))) (q (q (w 0x1272071c4391645 0x2e4422e836508be 0x263c047884f03a6 0x152c69b8581093e) (w 0x3ee1a183ff1166 0x177c11885f11349 0x1a541a980450b7e 0x10cc40287710286)) (q (w 0x27a42f587410e86 0x80c4c74045821e 0x1140a1c12103a6 0x35c25880f1000e) (w 0xffc45984d512e2 0x1eda022c84f01ba 0x21c40e58bd30b6e 0x50c5c841b992e2)))) (q (q (q (w 0x213c0dc804506ca 0xffc459810f0962 0x1022022c4d512e2 0x50e04781731206) (w 0x3ec0e28bf70bd5 0x35c25880450a96 0xffc45984d512e2 0x5dc267814301ba)) (q (w 0x35e2a5849e808b 0x102406b889d0aad 0x133c022807d02e6 0x24da022c4db02ee) (w 0x247c18080d787ee 0xc078804507f6 0x5cc5268b78808b 0x15ec69b833e81f7))) (q (q (w 0x50e663840919fa 0x2ce42e4877d0ee2 0x24dc1a18177008a 0x50a0dcc0fd01e2) (w 0x11459c85c90ede 0x3c449b834302ee 0x31b437c414381fa 0x26e44a683c10c46)) (q (w 0x24dc59c89ad0ce6 0x6e41cf8143150e 0x25341e080f10602 0x5dc02286731372) (w 0x7342e04143926e 0xccc18b41b98202 0x6e206ac0f101aa 0x3bc43881b986da))))) (q (q (q (q (w 0x3c44a6814301ca 0x3546df88b3126e 0x11433989b90686 0x35600183f102ee) (w 0x1dfc57587230a0d 0xfc44a68b490812 0x35444881c516ee 0x2ce41808dbf1166)) (q (w 0x24dc0788177008a 0x1462022c1c90006 0xfdc02240d5822a 0x37444a640458006) (w 0x133c21840e583aa 0x3c669b855519d6 0x50e5368a571691 0x5de1c7838912cd))) (q (q (w 0x271a0fcc7bf1135 0x1022101c80104b6 0xa6e24f8afb08da 0xc5e2b08a451ac9) (w 0x25c4196c1151411 0x8144e589e88667 0xe5e1f88202867f 0x24dc09983c107a9)) (q (w 0xf2442f89b88793 0x25346cb891f1786 0x16f40fb81fd10e2 0x7de6df88b3008a) (w 0x31c20fec8051581 0x10a1e4c9370266 0x1fc3c687470e6e 0x1ec1ac81130f82)))) (q (q (q (w 0xfc45038b288227 0x7dc3c083f7126e 0x1dec0228dbf1166 0x7dc3c081af0e82) (w 0xc6df88b3008a 0x7166df81f7038a 0x25c400584250299 0x22cc00381c5021e)) (q (w 0x32941d340079b7e 0x26e406b856b0602 0x43c4b880fd1302 0x7dc4488003000e) (w 0x36fc45981c5008a 0x2840c740078392 0x28623087408017 0x1e1c5ca83fb19f9))) (q (q (w 0x26e444889ad08c2 0x10ba06bc94d0ed6 0xfec5e1848d0192 0x26e43b580d70c3a) (w 0x1e04448898111c2 0x35e524894d1166 0x164404c825b0ead 0x1142ad820301ae)) (q (w 0x7dc6df80070b6e 0x63e087827681af 0x2fec375891f06ca 0x1d1c6dd849e838b) (w 0x1bdc2d1882f0922 0x1dac0e286a70d7e 0x1e0444889811372 0xfdc50d41c98ab6))))))) (q (q (q (q (q (w 0x72435e81c50006 0x2534524878101ae 0x7dc00385b70666 0x37440228dbf1166) (w 0x247c1fb84ec81af 0x21c43c0820307f6 0x11445980d7072e 0x1e6df81f7000e)) (q (w 0x253448f8cfd031d 0x158408f89b881af 0x1c5a0c7c9810ab6 0xc8412584b1181a) (w 0xbdc2068411139a 0x347429e894d0512 0x1bec1b2839312ce 0x266c4708c0f151a))) (q (q (w 0x1e143a18771021e 0x8a20e2cbd11392 0x1fd44078649043e 0x11fc19587990c42) (w 0x147c0e289b9176a 0x16c468b87b70a46 0x2a6c54387d5031e 0x266c5e887411392)) (q (w 0x25c4087898f1302 0x3940c7c07b0db2 0x1c4c78045017e 0x36fc4598d97123e) (w 0x3bc01e814681cb 0xf8c02e41c583ea 0x16c4234855b1372 0x74c5e889c90faa)))) (q (q (q (w 0x17637e8891109e 0x1b1c2cd80d90281 0x259c18683410d8a 0x3bc02e81c51682) (w 0x35f437e889103ea 0x2604003898f01ca 0x25c46cb891f008a 0xa9a02ecdbf1166)) (q (w 0xf7c0a0841b01b2 0x22440fa80ef00ba 0x263c0728d7d0dfa 0x247c0228981000e) (w 0x36fc45989711b2e 0x11a4191831280bb 0x27743ea86e10b62 0x14f43a189c9089a))) (q (q (w 0x43c5e88bd51756 0x13f45f086d6838b 0x4fc351803f0393 0x67c06c80df01c2) (w 0x74c42780750352 0xe240bb8b41038a 0x7d402e8365071e 0x224407789b71336)) (q (w 0x263c0728d7d0dfa 0x247c0228981000e 0x36fc45989711b2e 0x33f40ea81c4807f) (w 0x26dc48f899b129a 0x73c1b981c480bb 0x35f402e803f10e2 0x266c4b880e5136e))))) (q (q (w 0x36fc45980451302 0x365c48f8007131e 0xc8c22a8312807f 0x1b8437185b108d2) (w 0x1d0c4e489dd0faa 0x3860d78bab1796 0x26dc07084d719b5 0x1144c08007131e)) (w 0x247c6df88b31336 0x72c03f1b2e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,174),(2,16980582641),(3,131956496031856),(4,58337017197027276717432967),(5,5760432126539998129641394700165135),(6,9335137991967364071457),(7,139103053217825),(8,657604719695413264),(9,1139539913039601778),(16,139104932528309),(18,136904701649097),(19,1728663),(20,1085494517279801526),(21,69521130735134064464044180),(23,100067437764751),(24,11437526309087280939033),(25,1058472920454709362),(26,1139532212364083233),(27,132503634829457),(31,8855401006522598031386),(32,14362787926),(33,239478555724302879372056982676053456799775627191435274),(34,131956093378672),(37,1139547609687883890),(38,69288159443515199456957103638206169105),(42,52174531574135881825911143057186021425),(43,8892344074953620176926),(45,115460667252850),(46,2765619107595204950145381918234197714673066010),(49,1013431425616298014),(50,11843075425293813653526),(51,11843327642267988451354),(53,9150643533480057020530),(55,13651113095330942828587),(56,12618117929805699014681),(59,7563885732483159957646),(61,67),(66,70728027169676516144496746),(67,80274080784414),(68,6494042131851751071879),(69,15503335559),(70,1139531664017686696),(72,15100780689),(74,117570471175457090184601610),(76,139103657795805),(77,26296534919090934823247901),(79,4125806661722910743014263376384913609589063714),(80,86745039725303814443991066),(83,71032878373012853006155840),(85,309521584070535900715876286496),(86,13288718411),(87,846816880043695580120248672326),(88,1013393482733314071),(89,117570471193471488694116358),(96,2535548817783202240660741470543901),(97,9150449853955188408377),(99,213862125977699),(100,3579439764158967585178246059538173872339894287),(101,282270278373146871828672757766),(102,2028471242300489109506482273075206),(104,1187983),(105,8670956108524597166144),(106,118211594100883),(107,41210936123061253803760776063729524762),(112,1349350269887736214376938461898709597021224982),(113,968389382095708307),(114,5030631837356701480608838382256154),(115,1139547609620979900),(116,72846451587902580582596758),(117,9335174026812368273522),(120,581898015048859899945064489075),(121,1008911880117485601),(125,71032471968122000046817311),(127,6491138615640113003696900110884896),(137,10505658179453196087651880945350639257879654350865),(139,1121528814138876129),(140,126458200129611),(142,66499000712079526019022982),(143,139104932823154),(144,8855301933380123099169),(145,156547503123621811077211596800598703620128),(146,3514711),(147,1058472919313989746),(148,209530010150096005081521412084636491548285924710367238),(151,6490985159134950370192605347315744),(153,8855419042361449373723),(157,1008911880251703329),(158,12214255649),(161,29318849468124207614500886),(166,16980426977),(168,8338914727845095194738),(170,940939013525403961419945697309),(176,122407096840672632358789126),(177,9187500967539676381337),(179,70728027219221609805037674),(180,16980386011),(181,56826413324833400894414988),(183,58035339135439730027274273),(184,950361788171845811),(185,15772377230),(186,4442323119933164259420824033566753),(188,856683826994317094600625569815),(189,34760011924705551143452694),(190,71946777714161043026866710741162213408),(191,986406528108871734),(193,86446239720617418101612566),(194,128658296979510),(196,9150666051479267893363),(197,126035128903319903525101618),(198,27808651527870649867649038),(199,2776769485512112659190157602347036366623424530),(200,596724881225056973188738842653),(201,6493961064309679333511),(203,16926990841650492131713038),(205,986406526297202802),(206,1139527816330846322),(208,5111707018196975146580953457221654),(210,626446022704158281875865084041),(214,132506654941360),(219,1139547610426384498),(220,37783174906860529969782809),(221,27808651550416138681237526),(222,139104396075184),(223,9150422813659485626426),(225,75262495293066586417733690),(226,1349350269887736214376939605601358411091664922),(227,8519206292509740666384859980562462),(228,9150688563978101489821),(232,1121520566727778418),(235,7018003432872599576236663391862794),(236,123707273224246),(237,284755831075917288663650066470),(238,2535600816705977789725482202652727),(239,1058466873409724530),(240,711654509541597217),(241,864778000075456545),(242,1121528813869998255),(243,9298276029017134923869),(244,34155733486830477442940945),(245,1040431580085157911),(247,299616551602849651702133833759),(248,4422025862299828705672540457263126),(252,284745856257174233466464870422),(253,123709823361169),(254,126034796857414182844719159),(255,869298093518168209),(256,139104931954781),(258,11806461178467179749408),(260,129205905252491),(265,136905372541104),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(272,14905419600110310195234),(273,38094624035527350563450348921659253937490022866961),(274,95117554827398),(275,139103926280417),(277,76171514195260713998024819),(278,9335174029561348718773),(279,194620672491619),(283,1324114368224616454),(285,36574286205931623916429337),(286,1121523315238051975),(287,9150404799260976144438),(289,309514329630174497402702397472),(290,76473265746556739791331473),(291,8855491081260635725879),(296,16107044894),(297,7870367244415686452791706793541649),(299,132506990272655),(300,963870386419859479),(301,1058472921126355058),(302,37781108803955435071840278),(303,1135044011469906035),(304,990912328974811250),(305,623992510224929416717212721184),(307,139104396075177),(308,74962256302711064495333524),(309,13873000950870357991480),(310,224307486441571),(314,170159794802573447013674270624883251871770),(315,19647258430245742634549270),(316,1035907086716248113),(317,1032479775902164654429017956383),(318,19647110820264355939172366),(320,129758144094347),(321,511804786755282129721090455014657052999714),(322,128658297323616),(323,1053944578930204810),(326,284758249185828961997027688479),(327,118211057410183),(328,284758249185828964745806757919),(329,117269494288329120636485649),(330,14362820694),(332,1414190210337841178),(333,1080982121827451022),(334,132506923385005),(335,626472622171607639805522198643),(336,66499000662538279307149450),(337,1058466323384975474),(338,139104395698349),(340,136905372786861),(341,8301899610619080089631),(342,1139547609687761010),(344,623991301299312499258460430386),(345,986406529585971350),(347,71032730817074664121368737),(348,623996742056143391110653870194),(349,29319808829438023770046493),(350,864777999537676319),(352,1400975),(354,1058470171944370350),(361,1121528812594921645),(365,475423383278404302773246763041),(367,869298094524858513),(368,117269494288334069109948482),(371,1135012671697158205),(372,1020159315623764066093530308640),(374,1072180602567601174110311768096),(375,299610809352780439751368302624),(376,15237528551280588808230),(377,390660774542806199975480254115423709274138),(378,10588976087196683132960),(381,1139547611030405333),(382,36574286124867380446691360),(386,282280554095039643588122443794),(387,11289920815357093109778),(388,9150296712870456139806),(389,139104060121269),(390,99517816004722),(391,127007150432391),(392,12986944724889504055321),(393,2515308503280075556285756197109812),(394,837769598330101906),(395,309514329630138468605683499040),(396,8634085150470546735193),(397,931043344219167655751412285492),(402,4612122915974116999197),(403,114859759342597481028821024),(404,792356587177400500631468638240),(405,517249969341432039186687935647780430217282),(406,118207768846450),(408,1058466323049455763),(411,36574175444400187866800160),(412,67706930159792552986853409),(413,2398324453952576544793),(414,2332724718724998253256490438705158),(415,299607786041985620508739362830),(420,9335137998565105172637),(421,1017933924591100018),(422,93702598165047054264844328),(426,1544801199621603384),(427,1121514519010951282),(428,12618090910408166268950),(429,309521584070553912365539541018),(430,1017931727581429874),(431,1116992773347090489),(432,41875550185329618828039415127968317470),(433,1058472919582457970),(442,7416298266895443984529),(446,2434136759790973803798492227059736),(447,36573843362474465589395478),(448,131956831666206),(449,12618009843415447429145),(450,11806208971939439173661),(451,1008911879848075288),(453,2089335797133432116889645822042122),(456,995413728840712327),(461,15772377103),(462,1058472920723120242),(467,37782326473739374294351901),(468,12618482721376321060879),(469,12618090910408166268998),(470,2398324453952106733582),(471,1121520566324584562),(472,27506087995559712257204246),(473,14429634695),(474,136905574195431),(475,767549120744280908782603853851),(484,39881261899389527615064919489227513878),(486,8043618172539943247899),(488,27808651527870649867649046),(489,37782916774043986778521632),(490,2398346975798534291481),(491,14362001441),(492,1058457525076836406),(494,8855301908088200896543),(496,1008905284121591904),(500,76473561092630749182853276),(501,61356343022191452939870230),(502,389299645075102643614248539636182877913105),(506,18136064199188913963876374),(508,1058466323385147527),(510,4464548965583463874585),(515,76473745650166570851860680),(516,16108044518),(517,76171477306278366437531848),(521,8670956121171866927218),(522,1139531116610953331),(523,1017933926738837618),(524,139103993176234),(526,136903493353586),(527,1058472919314063474),(528,27505276271257128777539606),(529,30908242676918713102727459530913218592),(531,9150404801458388541468),(532,14794739153262386675778),(533,113647624244424871515144248),(539,1468229558448218118),(542,123615100291544634567647238),(548,96723400707168338184699936),(560,126035128862779262621941786),(561,284752808613717738307371589654),(563,1486246157188956235),(564,12987070831177367224352),(580,11806208971389213605905),(583,11806479223652350337056),(586,9298276025712023183453),(587,7140022271288687504652877993533472),(588,623994324093756131316914692244),(596,1670883296013762582),(599,849264650346164774728439889952),(602,864778000343506977),(603,19647221500728248306376718),(608,12470404365078758055954),(609,282280555275775397087943393298),(610,12470512453668838203410),(612,792358098593123057195991621664),(614,120410819158130),(616,117112149532786),(617,120410953375858),(619,118211661160562),(620,120410684416114),(622,121510397894811),(623,1040449724912812182),(624,1058466323385000050),(626,846853145309220564801958363154),(631,131951999467550),(633,16617236399593237087901235419493253126),(640,8597011493599088656532),(644,122407096840658888262115334),(645,1058472916629209118),(651,123709890822301),(654,990912325082046578),(656,34760233285634986286137366),(662,1292611164287197206),(670,26296202859679909463449626),(672,15101132957),(678,136903493329049),(679,29319808829428677921341469),(684,76170591763467142023053466),(694,528139004677211781937263213393462801203217),(700,2515266406971510306941989988876316),(701,136904701657289),(702,9298276029016866521177),(710,124528251295933721028591641),(711,129206375014545),(713,819754099772031030),(715,131956832157786),(716,16108011584),(718,9187523489386238115992),(719,4650049758758457268843672161872494016852082710),(720,12987016787981636993041),(726,131956831862838),(727,12214255646),(733,9335137998015349252265),(736,309519768837001462063827255318),(737,129208120270962),(738,15705358563),(739,15436898419),(740,15705333875),(741,1666451723256750181),(742,277330306866150144393750085666),(750,284754017687187866718277197846),(756,60149298811020685395771418),(757,26297162157928485549760526),(765,2454431560583041301546289728946210),(767,120960977551507),(768,14020088509750865256508),(769,1139544860908757149),(778,136902687924377),(779,1098993768202395762),(786,1032495794575179479632694444058),(790,1085466478256726191),(792,15237960912789815353375),(795,1058470171004756141),(799,579393721486876025016562384936),(801,129206844981390),(802,9298240006262598221958),(810,1135039612953632910),(813,131957100593242),(814,104576695600647841765384221),(815,127008022683795),(820,36574175444400737622622240),(823,3579078226246335963158),(825,1139531116342124698),(828,4543799557759496850596632258363447),(832,1053962173062168714),(835,8043645190834743615543),(836,118211795402866),(837,309521584070535900715809177632),(843,134705409843314),(844,1121523314097250473),(845,859166961513258265664530341919),(847,1139547610090717298),(849,134154512908402),(850,124258908258418),(855,1116998272919207993),(856,9335174027361318961352),(859,13724918087124272185396),(860,14905527722240192970804),(862,139104933027954),(863,136905641074802),(865,139104664330354),(866,139104664068210),(871,9335137989766931775669),(872,74962293205176722878677106),(873,8264979100320718872634),(882,8043618185727237677083),(884,1121530463137374361),(888,98967590625448),(893,139104932503705),(895,309520072249192106574746091552),(901,1765467133854670854),(902,14351864145614343323654),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,2312442300355490579888528234397714),(908,14942159955973048975366),(909,15089733908562725388294),(910,15089887040847405711394),(911,103373709511025554413051926),(913,3514655),(914,3547451),(915,37782916774058281973399612),(916,12618469225971206258775),(921,3449113),(922,3514649),(923,3547417),(925,9150449851753615007760),(926,3547421),(927,11437373169657520209951),(930,9150593972441799458873),(931,3547423),(933,1062978719373934731),(934,123708481183889),(935,14499591248083033849922),(936,217710819360870),(937,940931153109499728499986358304),(938,3186983),(941,215511796105318),(942,32040223802813787805122570),(945,277328793864097631546246447120),(946,9298140884736309698590),(947,3186995),(948,8117414157133615882380),(950,3514715),(952,3449143),(954,3547447),(955,9335038907827155951770),(956,37783211921946417352228890),(957,3416379),(966,3547457),(967,3187043),(968,1040451924875460755),(970,14647165200672710262850),(971,3219811),(972,14942313105852063088706),(973,15052993570294320398402),(976,8043618171432042995739),(978,32040223946946570214768650),(979,3252579),(980,986399382491603098),(982,127008761045127),(983,123314123386407213708361757),(984,3187027),(985,3318099),(989,284755528881373903497283764246),(990,990463861641951598581708914770),(993,206716307021912),(994,8043744286519219970071),(995,15503999111),(997,103375185313602399407587400),(998,129207784546474),(1001,711649014735487006),(1005,132506923581645),(1006,9150670556728431165638),(1007,1053968766440915078),(1010,1080944184179867760),(1013,517249969260297448407461202620828797698114),(1015,9335169526510537777267),(1016,15503802569),(1017,277331515939561726010775109666),(1019,1499200),(1020,1116972981198831736),(1021,1053922586415644778),(1022,8855148809891133005857),(1024,16108044462),(1025,76472675473257231524511897),(1026,3416435),(1027,3449203),(1030,9298167939323516395550),(1033,132506654736553),(1036,123616834470152191827386402),(1037,10551947455322220896270),(1040,127007821758663),(1041,9335092953221707653274),(1043,1139547610761887858),(1049,94905288935630121780789279),(1050,1013415479879106593),(1064,15772000427),(1075,69521130730605173451858054),(1081,11879686289),(1085,9150296712869919252510),(1086,1139531116342476954),(1095,8633787881006215995425),(1097,129207784300683),(1101,11806208973589243494429),(1114,1121528814138736845),(1117,1135044010866090099),(1118,118211795427475),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1125,1121528812595151024),(1126,136901345615986),(1127,113643491624268673533354039),(1129,981864992377716826),(1131,1008886590141939808),(1135,916113412467674390415538610231),(1137,9335169526511208865992),(1138,136352327991353),(1139,616564261504849560192244039702),(1141,309519467786282299260091490318),(1143,1134987379708313724),(1144,940931148534666677368243314720),(1146,121510330515570),(1149,571996609764109550677930729494),(1151,132506923163821),(1152,19647258443765338347929626),(1153,127008291586190),(1154,98416425255046),(1155,1589880075775041558),(1156,1008911880251637793),(1157,8338874179505261527154),(1161,74960116241692341310070841),(1168,517286689366230118061172669833153459150879),(1173,36574286156377732552253472),(1180,2535585955985303143781221217329166),(1184,309512515282083774287235506198),(1200,13288988817),(1203,1080962878159519856),(1204,111829881506892948957519927),(1205,16108011703),(1206,1058472916428152946),(1209,12987052816778924843040),(1210,4543710409148386094868209466605594),(1211,9298167937122211668057),(1217,12987052816778589241376),(1224,1139531116678127770),(1230,15839617163),(1235,129207314342035),(1239,1139531116543623282),(1246,777502511240898437642916806682),(1249,5821678020403071053908916688052250),(1250,126453434687504),(1251,16108011694),(1252,3383583),(1254,1139547609016713330),(1255,9150621011629736509529),(1257,9150666047626010296409),(1258,10551947470165694996502),(1259,11806208973588706598929),(1260,13557424273),(1262,3449209),(1263,3088705),(1264,72846488039983529633185824),(1265,8264979067335235330075),(1266,1139539913106628796),(1267,6789108968389319221393),(1268,10551929453568162258958),(1269,36574286124865180886564896),(1270,8486484160886587252763),(1271,2892063),(1273,8670987639222433071242),(1274,3383611),(1275,1589803657770450970),(1277,129207382008018),(1280,127008761372838),(1281,86441553801713007995387935),(1282,708131022280062442320593084447),(1283,8855301932278463569979),(1285,1445722007819452472),(1286,118210788794503),(1287,16108011627),(1288,10551947470165694996494),(1289,86441775180659589822799886),(1291,71635385522569407101362208),(1292,11437526296992653131814),(1293,8855301948774091194429),(1294,11806479192865622130736),(1296,10551974489564368805902),(1298,2629947),(1299,1445688469694595114),(1300,309514328670813196232205615135),(1301,128653330358300),(1302,7932964726946336424000),(1303,131954281111616),(1304,1139543212648317130),(1305,19647258394216945615552526),(1306,9335169526510470668403),(1307,1589839395187032124),(1310,9298212975316300472413),(1312,3514721),(1316,105563720744993),(1317,1067473522573025395),(1319,37783101264017565484982304),(1320,3383643),(1321,240188176272882659873069162527),(1322,2842939),(1323,2580767),(1324,542278794823679445675146977338),(1325,132506923409578),(1326,616562451916671906465533198450),(1328,139103322218696),(1329,542278793642921171429886263318),(1330,3383607),(1331,36574286084320138514333728),(1332,2629943),(1333,12765561280206010277919),(1334,10551974491763392094230),(1335,12654984380961251581974),(1336,16926990787607296603275286),(1337,3449175),(1338,1292580927314640918),(1339,26599578080260235488083990),(1340,3383639),(1342,2547999),(1344,139103053766856),(1345,9150593984536427307062),(1347,3416445),(1349,14315123807345938333762),(1350,139104932528242),(1351,29319845722916825407553568),(1352,126458200146120),(1353,18136064257745605194104854),(1354,1139547610090455154),(1355,13023964301730452537376),(1356,1062978720179241074),(1357,3416411),(1359,136904701190297),(1360,139104932921458),(1361,8043744285425212391538),(1363,129207784661162),(1364,1085494517078286505),(1365,16712106041),(1366,14020646993489933729852),(1367,120960977617035),(1368,131957100101662),(1369,8486484121853924925523),(1370,16643981342),(1372,8486340029205837258813),(1373,14429872275),(1374,544759813427198308464242081834),(1375,8633940996796946661425),(1376,111829918476942290041921591),(1378,309521584070553915114050027549),(1379,16108044391),(1380,8486340030308973068315),(1381,9187564043223227007144),(1382,32039338462675541940060166),(1383,1139539913106604205),(1384,15503310983),(1385,129204025663563),(1386,3383667),(1387,3039553),(1388,37783211921949166198521888),(1390,2332704912893443004169322554933270),(1393,128658297012282),(1394,12987016787981905428497),(1395,42041297796418856933272514776873041942),(1396,2028404386284037923462673126735878),(1397,1892567),(1399,13872496542212319518776),(1400,13872496542762679066649),(1401,9298275992726473170974),(1402,11437499272096421175334),(1403,9150639008432972570679),(1404,13651153631026661179442),(1405,15503909014),(1406,36574286124867380379582496),(1407,131957100380224),(1408,981883686357368922),(1411,37783211994004011390222378),(1412,129207784136843),(1413,129207314727054),(1414,1085496716571394186),(1415,1035933474257379361),(1416,1139543212648317098),(1417,1666466560019808306),(1418,1445724207648178236),(1419,9187577554025263587538),(1421,7084369466306188484638),(1424,9298122867041077305433),(1426,139100838338653),(1427,139104060407989),(1428,11585073225236054728730),(1429,1103499570611110003),(1430,132506990731465),(1431,119861197480051),(1432,16175136817),(1433,139104395583661),(1434,1121528813870399654),(1435,9799082127),(1436,129207314825370),(1439,869295894763380881),(1441,15503794318),(1442,14430052502),(1443,1139539364089176285),(1444,11584848044704326213661),(1445,123709488201878),(1449,118211728736455),(1450,123709890977992),(1452,1121528813869924466),(1453,14430060745),(1454,12885426206),(1457,106390084321065885076029457),(1458,1117025214578606280),(1459,121510196510920),(1460,1049465171377447046),(1461,15101288648),(1462,12617969311018801094687),(1463,1121530463741853896),(1465,120410952876146),(1468,15772377286),(1469,16712106153),(1470,37222278495847171376844260680000602142),(1471,70730204146717879035895949),(1472,9335173996571838972018),(1473,10551929440923711389721),(1476,309504657042854804172140847118),(1479,139104597278893),(1480,26296202859679909463449614),(1483,86445058993852977741291542),(1484,9150422813657874776121),(1485,623997044324487281514628432084),(1486,136905372786864),(1487,27808651491856696322809878),(1488,16174678121),(1489,16174096433),(1490,13873036977466138624049),(1491,1932094823784398922),(1492,1135039612953886941),(1493,29319698112917294823981078),(1494,29319698112917294823981070),(1495,10551803340134145040406),(1497,127008023134358),(1498,12765709902292852490266),(1499,240188176272918688670088126495),(1500,29319845736440270149648410),(1501,1562812850090295378),(1502,19948530483311984024567814),(1503,1139539913509396685),(1504,139103993348301),(1505,187),(1506,129758144454826),(1507,136355146301553),(1508,284753715345052498618726211606),(1509,16926990841650492131721238),(1510,1654799),(1511,15100747921),(1512,10551929453568162258970),(1513,26599578134303431016497166),(1514,26599578080272879938953242),(1515,9003002017000365203609),(1516,9335169526511208923336),(1518,7890565457472423925014783756255249),(1519,837768498281513018),(1520,139103053611165),(1521,1761415),(1522,810742502202261534),(1524,309517654397557380915957006361),(1525,15772434571),(1527,277331515939561726011110653986),(1528,864790096045736000),(1529,1058473471284396146),(1531,1654855),(1532,1654919),(1534,1135039612953886923),(1535,1139539913509036205),(1537,9298140900131283918875),(1538,115461204394070),(1540,136904701657257),(1541,12765561280205473407007),(1542,27808651527885493341773846),(1544,968389932053233811),(1545,71032730812567764683939986),(1546,9335169523761758765171),(1548,1135028616763613340),(1549,9150593986729276547159),(1550,1139534964968824946),(1551,1085496717980590253),(1553,132506990280809),(1554,2312442301262406305528384630046738),(1555,8265123232005697019962),(1556,124259109585010),(1557,1017931725836279922),(1558,9298280541963484373107),(1559,8892141388778314014750),(1560,128657491853510),(1561,9150593972440189042721),(1562,1139543212648267957),(1563,9335151511563212128460),(1564,1121528814205984944),(1565,123617277192009961460531234),(1567,128658296782878),(1568,15100780697),(1569,1085466478122352670),(1570,139104932921525),(1571,8486367051903113371681),(1572,1163339),(1573,72846488039968136470396960),(1574,1040451375120064627),(1575,8560329705973257519281),(1576,1022612221130992629449635618845),(1577,777500097263769101223275757627),(1578,132506721837201),(1579,16712081577),(1580,37782916774041237999403034),(1581,139103321694361),(1582,129207314538641),(1583,37783396492986989851140125),(1584,1139544862318485692),(1585,8670987639219748421766),(1586,14832738502),(1587,940939013525403965817992208413),(1589,8117553798412569755763),(1591,12618482751613226860566),(1593,9187537021625127215218),(1594,9298240006267967611082),(1597,849303339624973870246088081440),(1598,277331515939597768003812868140),(1599,7896044216647773003834),(1600,123314123386405015691821122),(1601,13651113095330674655303),(1602,123705595469969),(1604,9298240006267967209642),(1605,1116991675178483832),(1606,9150449851754554531870),(1607,6715326496793754263686),(1608,32947139632030936394186758),(1609,37783211917454912755327005),(1611,1139534962686836850),(1613,124806650757288),(1614,1058470170803470504),(1615,120960977551387),(1616,11585046203638290464813),(1617,10552235715936553009183),(1618,14429634643),(1619,16711614581),(1621,9150566931049000927325),(1622,1139528917520367730),(1623,3039579),(1624,9150404784419448447030),(1625,8338896710697806643314),(1626,9298280541963484291187),(1627,9150548933144977547322),(1628,120406858768467),(1629,1666456664415027250),(1631,1558357077675171922),(1632,131956831895610),(1633,1058472370967855304),(1634,1040418382992457758),(1635,11437499272096421175318),(1636,11806353092076122865689),(1638,1139531664151781490),(1639,9150593986731289845789),(1640,15772262598),(1641,1085494518957662409),(1642,1053941280395296874),(1643,131957100298294),(1645,14430126103),(1646,1121523315976626377),(1647,127008023060630),(1648,132506990485703),(1650,41210611604508806885528399841291878432),(1651,127008022667399),(1654,9335110967620351402099),(1655,16980517037),(1656,8597223194668955943054),(1658,123158188392481),(1659,846853145309220565352855535686),(1660,72846451592388036992663606),(1661,139104931954745),(1662,9150666030035837517881),(1663,1085496717980950733),(1664,96718677800160054364004384),(1666,37783211944481459865616416),(1667,309521584070576447957808676896),(1669,138554170458236),(1670,3039519),(1671,1819510327235371014),(1672,8634085138376321482785),(1673,127008761258150),(1675,29319845686869884500394006),(1676,1950157048700657686),(1677,1035926881885814886),(1678,11437373169657520111647),(1679,63475173277808086433841299),(1681,128658296766492),(1683,96718677800186443045756969),(1684,1135039612953878729),(1685,284753715308100463677694885914),(1686,11843201538727830872090),(1687,11806208974138932191257),(1688,94911671576630870917136428),(1691,121510733349021),(1692,12765664863547799822362),(1693,1139543211641249949),(1694,131956428595296),(1695,131957100642400),(1698,1139544862318362829),(1699,131956831944768),(1702,2892057),(1703,128658297274458),(1704,1121528814004502732),(1705,138553901154417),(1706,1062978718233141423),(1707,10552181674940316254239),(1709,138554573111420),(1710,136905372786872),(1714,11806479192865622130720),(1715,123315045737123898500644930),(1716,131956832206944),(1717,11806479192865622065184),(1719,123617129618052973334986786),(1720,8486322015906839584791),(1721,1139539913106366621),(1723,284753715308032908034016804895),(1725,129207313866835),(1726,9150666047630171045977),(1728,9150593984536695742522),(1730,960671696029296940649682370594),(1731,981871590654828571),(1732,12987016787981636984849),(1733,136354877866097),(1734,616566985867709920896671506464),(1735,129207382007955),(1736,136355549855864),(1737,8043645194133748531233),(1738,864778000075071521),(1739,183),(1740,120410079993883),(1741,16712007737),(1742,1080990364205138054),(1743,15772377223),(1744,9298240006267967594643),(1745,1139547611365736648),(1746,1843233),(1747,139103993348269),(1750,56825306493165181198278796),(1751,58034269170230913495998497),(1753,128658297061440),(1755,9298023790046486437952),(1756,129206845006024),(1758,2312442299146564760276648040136722),(1759,159),(1760,7084401006901038776476),(1763,14430052491),(1764,16980385992),(1766,7859263322892843270280),(1768,193),(1769,1058470170803429519),(1770,864778000343957537),(1771,1040455773166362759),(1774,8265123235304366096417),(1775,9799065630),(1777,75264524651112766155096154),(1778,11437526317883373985814),(1780,777474102996887604790609461278),(1783,1008911880251736097),(1785,1010272715659251607974130942004),(1786,9335137985368885264541),(1789,131957100331066),(1790,8782716688776668839248514517295126),(1791,1008902534402867233),(1795,10588822942266880737311),(1797,16174686381),(1799,127008291610829),(1800,96768433111182),(1802,1012672734756945604285275889698),(1804,309512515282083774287235506190),(1805,15200680102428179562528),(1807,10551803340134145040398),(1811,139103321718941),(1814,284752505349182113926925770781),(1815,284752505349182113926925770778),(1816,12765664862997775466522),(1817,139104932823221),(1821,1450127),(1822,1302671),(1823,16174686353),(1824,1558366973212639306),(1825,139103321694353),(1826,12885426230),(1827,16175169709),(1828,27506087995559712257204238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c209fccdb035d 0x3941b9817781aa 0x26dc01f84d7123e 0x276400140e59b2e) (w 0x21c4196803e8353 0x263c6df88b3039e 0x274a072c0e5000e 0x135c00380e501aa)) (q (w 0x11fc2a340e5807e 0x345c3a084c31536 0x14dc2b081af07a2 0x21c44dc81cf0a62) (w 0x3f406d8115139a 0x26044cd80bf0a32 0x1c4c78dbf1166 0x11401f84d70a0a))) (q (q (w 0xf544a640db81ca 0x26e402583b907c6 0x1f542d884690ab6 0x6bc33789c91122) (w 0x36c0bb81cf0202 0x247c01f84d701ca 0x22cc02289811b2e 0xfe003898f1b7e)) (q (w 0x1c6206dc07b0e25 0x1ec38d40e580f6 0x7d603d857882ef 0x10a20fbc07b0f29) (w 0x1ec3cc420380f6 0x8a603d8a8a843f 0x1d3a153c07b0f35 0x1ec386432180f6)))) (q (q (q (w 0xcce03d8710865b 0x1422195c07b0655 0x1ec091434180f6 0xe5e03d843c8247) (w 0x31f21f1c07b0bf5 0x1ec6b343f180f6 0x30603d80c08837 0x2ba204ac07b0129)) (q (w 0x1ec059442580f6 0x10a603d87ae8167 0x32a217c07b0fd5 0x1ec0b040cb80f6) (w 0x10f603d84f282c3 0x3202021c07b0085 0x1ec149445180f6 0x117603d8bbc8527))) (q (q (w 0x2f72179c07b05e5 0x1ec2b6445f80f6 0xb8603d82e088df 0x4a21c5c07b0715) (w 0x27240d8407b80f6 0x1f8468c86a28253 0x24c3f2448d8d4e 0xe661cc82948923)) (q (w 0x1e8201bc3f7006d 0x6ac1e64187830e 0x44e0e58112879b 0x72e0498475093d) (w 0x11d60878a7517a1 0x130e6468b7d116d 0x335a26dc093093d 0x20f2276cab1021e))))) (q (q (q (q (w 0x13ce48f891715ca 0xa27dc4b10bd5 0x363c63141cb8396 0x17fc0e5821b0396) (w 0xc0c19682288a0b 0x542181c34f15de 0x267458645079856 0x1a341a745098c9a)) (q (w 0x21a2298c36f0dc2 0x35aa29bc8771066 0x3214438454b944e 0x4840ea81cd131e) (w 0x4864a688b30ffa 0x1b244b386150861 0xec3f241cd8df6 0x7cc0a0814501de))) (q (q (w 0x19e033840e8adb 0x15e61b681010791 0xec43bd86290749 0x2f4425c857f8e82) (w 0x26b45758041021e 0xa522c1c3010686 0x14f42c8c0fd15f6 0x4cc49b83010792)) (q (w 0x1696028875c8b37 0x9bc20c81cd0dd5 0x15b20e6c5c717fe 0x1dfc39181af01fa) (w 0x26e444981cd074a 0x24dc18083c11436 0x15e443885c70266 0x100c1a18cfd06ca)))) (q (q (q (w 0x12426587e48bdb 0x11742c785190862 0x3f40838b2f0766 0x2f440d78019052a) (w 0x2ca43bf87230362 0x4cc49b88e10bda 0x2bec4d28ac7013a 0x2f4414a82c9109e)) (q (w 0x1e1420681af01fa 0x1dfc391800313ea 0x4cc49b80671652 0x17b603f8094813b) (w 0xd9c04e87150ec6 0x6c40d7840d06d6 0x1dfc4fa87230f0a 0x23844cd8b2900ce))) (q (q (w 0x213a04ec133126e 0x254024807f0ada 0x23840d881af01fa 0x21c40e689c68093) (w 0x20141d2809f0ba6 0x1c5402487410ef6 0xd941b58cfd06de 0xc041a188e11336)) (q (w 0xeec2bc88710266 0x26e42018a1b077a 0x24dc30e809d0782 0xf1c14c86f88093) (w 0x143465c85b0839b 0x1e143c58a791482 0x542af843c8807 0x4d42d885b508ae)))))) (q (q (q (q (q (w 0x1dcc39a8a41026e 0x65c1a78bcb009e 0x1ea027c101039e 0x16c42da801502ba) (w 0x290409b81af1442 0x4040e787350e46 0x157c3468bb8802b 0xcb4101830702ba)) (q (w 0x3b4396872f0ece 0x116c00b80c509ea 0xc8c0e78137026a 0x115418180ca802f) (w 0x16d40ae801b0abe 0x1f840d78a210b62 0x5c39887371392 0x2bc437183510646))) (q (q (w 0x13c00a881d0ee6 0x5629c81cf0202 0x141200bc32d0e29 0x1ee6cf804f88e6) (w 0x4b42d383ff1bfd 0x374467a40c58006 0x10ec01440ed8b4e 0x25a425c84a88053)) (q (w 0x22ca096c5bf0b86 0x16ac5d3413587ba 0x16fc4b485211012 0x46c1eb84b90bea) (w 0xc046c9846501fa 0x4f458584a30072 0x365c222803b0482 0x142c2d380c5070e)))) (q (q (q (w 0x3b400183f71142 0x5e41d541979b7e 0x25a440481250eda 0x52460985bf025a) (w 0x364c03683d7027a 0x11dc219844107f6 0x82413f80730396 0xfdc45081970fa6)) (q (w 0x36fc00184b50a16 0x4b431d417981da 0x364c036816f124e 0x1cc0e58477021e) (w 0x11046d783d704fe 0x12d40768433088a 0xf5a036c1d51b7e 0x46c2df83010522))) (q (q (w 0x49c01c85f5124e 0x364c01d824107ee 0x1b41048b0b1b5e 0x5e40ea87f7027a) (w 0x18742d380c5070e 0x2cdc6df80ed0006 0x754450403981da 0x7544a9406d924e)) (q (w 0x365c09e40739172 0x46e64d8c9c818b 0x169c484803d0175 0x5be16e81c11b2a) (w 0x5bc2d3808f1211 0x5e62b087ba82df 0x65e1d18a551a71 0x1d2a104c29702f9))))) (q (q (q (q (w 0x1c24406424184fe 0x175c348427f8ab6 0xc0e0808bca852f 0x812183c30106e6) (w 0x1b3a191cb29144a 0x249a1c3c3e517c2 0x24221eec94302be 0x10c216ac2d705aa)) (q (w 0x135419842d781ee 0x49e28981268663 0x185a16ac2d50005 0x32bc57c43f789ae) (w 0x16f448443ff8a8a 0x115e623898a887b 0x78a036c06d125d 0x154a0f1cdd50122))) (q (q (w 0x265222dc4d502da 0x7042dc407380e6 0x11a254c5810947 0x11e05b80b904ca) (w 0xdf205bc4650c75 0x9c28a424d849a 0xdf65a2843904cb 0x10f66e881c10879)) (q (w 0x48425ac0370005 0x369422b843d0cca 0x10f65758dd11b7e 0x344216dc2db0005) (w 0x51a27ac5a71b7e 0x214095451381de 0x2d42898145005a 0xbac01e843d07de)))) (q (q (q (w 0xf7c1ed8cd5071e 0x51a016c1c109ea 0xe3c01e802d0332 0x7041ed83df19aa) (w 0xe2416f402d89ea 0x7fc0e0807519aa 0x4aa01ec4f5005a 0xfbc004814102ce)) (q (w 0x335407a8dad167e 0x7fc21e81c1167e 0x2601e84f5005a 0x2e40c980610ff5) (w 0xb9401e81c11b5a 0x7fc004838919aa 0x2f2030c4f5005a 0x335417280610272))) (q (q (w 0x7fc0e080090712 0x2601e84f5005a 0x2b7435183750391 0x24741b283930712) (w 0x52426e855b07de 0x25fc08781411b5a 0x5b406f80d91162 0x1da46d6893502ca)) (q (w 0xf400480ef02d6 0x10f41eb81c1005a 0x2627a83ef123a 0x73c016c3f31161) (w 0x2627a800910de 0x2442681d30059 0xfcc447400989ea 0x932004c4f50012))))))) (q (q (q (q (q (q (w 0x7341a989730786 0x2a1c3b887d51652 0x1d043a189c90ef6 0xc040878bd10a7a) (w 0x12842198462805b 0x1f4296403d8b52 0x143c22685b480c3 0x1d62b8841b08a2)) (q (w 0x29944f4801b06a5 0x2bf2042c10f1392 0x1fea05ac5b1091a 0x146428d84d50886) (w 0x353409b40b98396 0x37e2198070817b 0x3d638383b90409 0x27ac3f086a70f1a))) (q (q (w 0x2e9419441398b6a 0x331c5328785102a 0x19a44d686d90686 0x5166e8894b0012) (w 0xd4a0b2c4a70ec5 0xfec0f541678602 0x64e3058a8082d7 0x6665018d0d11bd)) (q (w 0xa320e4c6990005 0x1fa20e7c4750bbe 0x12140fa41d3843e 0x9361ac898483ff) (w 0x1e343a387370085 0xc445d587e102b6 0xb96537835885bf 0x1f0a175ca9708d1)))) (q (q (q (w 0x57c3a180e113ba 0x174277431193aa 0x48c64183aa8653 0x29e42b084b90d52) (w 0xdd623487d515aa 0x1dc453985310a19 0x5e449e438993ba 0x15846064179925a)) (q (w 0x574021438f8972 0x1d1c39b836d1706 0x249c46189310f1a 0xd645e487c1121a) (w 0x1e1402143598206 0x29940ad87350e46 0xc046638bcb0ee6 0x250c48a892d06da))) (q (q (w 0x40c1ac88d112f6 0x33dc3d882288087 0x5e60bc892e8207 0x1521acc9e312f1) (w 0xe4e6638055880a 0x19c3c28085072d 0xf0418088191ad6 0xf6e6c081788757)) (q (w 0x48c1ba855b19f1 0x149430e8915117e 0x29cc1c4824c87bf 0x267c17083d0849b) (w 0x148c08784b902be 0xe645418c1b0a4a 0xf7e1ef89228733 0x35aa1f7c55b07a1))))) (q (q (q (q (w 0x1e343ba87250726 0xfce61a8be48727 0x59a202c60518a9 0xf044634167821e) (w 0x149435483751a0a 0x14946c58d7c86eb 0x323433488b288c7 0x1d02246c8a3116e)) (q (w 0x43c5e444dd8b3e 0x26a433389b089eb 0x43c333891c8a27 0x24d2290cc3f1ae2) (w 0x25fc48e894b140a 0x2494501893c8a63 0xccc385456d930e 0x245432e887e8667))) (q (q (w 0x76443f459f83b2 0x16a61e08c5f0646 0x16ae1e686d307a1 0x109c44a85250621) (w 0xdbc04d45d7821e 0x177e48a8889130a 0x22422f8c99f0f49 0x1642f845f59456)) (q (w 0x114c23f84b30a4a 0xf443378b9f07ea 0x1f522f8c5631a2e 0x280a05ac0b50c62) (w 0x17ee2b082f585ea 0x3322ffc36f0389 0xd442da844d0046 0x2994520850f16da)))) (q (q (q (w 0x1e2c257857102b6 0x340417782770f0a 0x7fa066c36f0782 0x26ca0ffc44d09ce) (w 0x2632273c9b90cc6 0x158c26146118cc6 0x184e45588a3077e 0x185636283e518c1)) (q (w 0x1cea30bca3712e5 0x186e207840d05a2 0x27a2066c5250199 0xcb4129462f9c0e) (w 0x18962ad862484a7 0x267a28bc60f0a2d 0xefc19146318f86 0xd2632583488c8f))) (q (q (w 0x248c4df83c11651 0xf04191464992a2 0xcc0938cb28cbb 0x38453889770462) (w 0x49e4d089950b86 0x3f408780330529 0x19bc4a081268cdf 0x4aa093c36f02be)) (q (w 0x51c0a0803b01ba 0x4ae5968dc881bb 0x103a0a0caeb0529 0x1272338c80b0f1a) (w 0x1d0c2328a730e52 0x19ee25c8a111c92 0xe9413980ff002d 0x27243bd87710f0a)))))) (q (q (q (q (q (w 0x284413e87410e86 0x3fe5e5810b020e 0x36040df8c41172d 0x1e143c4824d1392) (w 0x24ec48684c9021e 0x21fa083c295124e 0xaec2c9855b1ae6 0x245c54183df0246)) (q (w 0x8bc14682110602 0x174c2dd87510f4e 0xc25c861d0cd6 0xa54083812b15d6) (w 0x41e6cb864b15d6 0x1e242fb8b310821 0x24ec6c0838906fe 0x12e41138295021e))) (q (q (w 0x24340618aeb052a 0x4ae0838d97124e 0x2814180810f0afd 0x264c4a889231362) (w 0x25d20dfc4b902be 0x2a0c292830106de 0x9362f484a08423 0x6ac108867b00fa)) (q (w 0x13d215dc4b902be 0x243c4a2837f8a4a 0xa5411381bf0576 0x365c083812b15d6) (w 0x220462083da820f 0x8ec0878c9310c2 0x1aa457582950972 0x249c49d890d127a)))) (q (q (q (w 0x1642095cd97020e 0x1dfc39189d51406 0x6fe0af89230c92 0x2494180836f0a79) (w 0x12e40af82bb0b52 0x243c0cc89528477 0x2bac0ccc2950476 0x41c6cb812b037e)) (q (w 0x34ec6668c9a820f 0x34ec6668bde8257 0xaee0148be08477 0xf6e30482dd0d09) (w 0x89a11dc2bb0476 0x243411d867904b6 0x24ec5758d970802 0x30c211dc1070356))) (q (q (w 0xc3464b43df98ca 0x1eb455186d1061b 0x170c2dd8c1f1126 0x14945ea457f95d6) (w 0x16a64d8891d131a 0x4bc1d183bf0bad 0x2e7c3bd87850c52 0x280c08787411392)) (q (w 0xb240be45e982be 0x153c0bec6290fc2 0x21fc5db85b1077e 0x245c48c8a83107a) (w 0xf7c21985a90bd2 0x57c2ad82bb168e 0x2bac14a80370476 0x365c0d584010afe))))) (q (q (q (q (w 0x195c12b4609820e 0x175a12bcc310942 0x27243c2812f0ac6 0x2eda2ebca030bd2) (w 0xefc2a7897302fa 0x2a0c41e887f0ac6 0x175c48b89191246 0xa540af85a9052a)) (q (w 0x2bac01b823b044e 0x10042bf82570866 0x5f608381ab1b2e 0x5f41c38d3b1545) (w 0x182412b843b07b6 0x6ac200857f15d6 0x25120bec1071b2e 0x10cc5ea8525044e))) (q (q (w 0x5f4487895104ae 0x100457582950afe 0x6ac11d815f1b2e 0x3604234417d820e) (w 0x1634430423b925e 0x8ec48388fa84af 0xa5412d85c31b02 0x95438b43879276)) (q (w 0xf3c208873f119e 0x1ad43c6877513ba 0x1f843ec82ef02b2 0x8ec2b081c515fa) (w 0x24c414a892f1b02 0x16da0e2c93b1186 0xb9c13b425587be 0x29e403843df879a)))) (q (q (q (w 0xf7c62088610b1a 0xe1c0e282550866 0x24f448680c3021e 0x5f408389271276) (w 0x24921c3cd97052a 0x204a093c9bf024e 0x30a40358aa30c5a 0x107c21d843109a2)) (q (w 0x224c36887db183e 0x2492035c5c30f5a 0x26842be89950bfe 0x38645da8744883f) (w 0x2a6c60581e7083e 0x1f42328a110e82 0x13460af84a1093a 0x280a20fc41f137d))) (q (q (w 0x57c49181e70142 0x11a423087d68afb 0x57c54189170ac2 0x175e08789408aff) (w 0xf042be857f06de 0x134421985a9083e 0x17ec4a244d182be 0x1344487895312a2)) (q (w 0xf7c620887689a3 0x27241b7810f0b1a 0x15f64df856d124a 0x644310862918b1) (w 0x24740ec887f0ad6 0x3104655457f8782 0x2bdc1b7835f08c2 0x280c08787411282)))))))) (q (q (q (q (q (q (q (w 0x57c2be83c10afe 0x16a62198c308aff 0x2a1c0aa85411105 0x280c3a0877b1536) (w 0x15fc48789531296 0xa540be84d11a52 0x2bac03583871b2e 0x1b72035c003020e)) (q (w 0xb1c2fb8d6b13be 0x41e35486830cfa 0x27746b58ba30db9 0x1bd4417882b0f1a) (w 0x1aa41e081070c7a 0x260c22a8282820f 0x23444bc8c1b119e 0x21a20bec98506de))) (q (q (w 0xef40be8c410b1a 0x1e1440a82050822 0x1cfc3b98a651482 0x174c57582950bbe) (w 0x250c4c2836f0cd6 0x24b46cb89150602 0xf6c580417d80d6 0xa542ef82bb199a)) (q (w 0x6ac677840115d6 0x1ac6cb8943125a 0x10cc272428382fa 0xe5c12d82550f6a) (w 0x3340ab801b12f2 0x1f1419f8bd11a3a 0x299453c8aeb052a 0xf0468087851392)))) (q (q (q (w 0xdbc0be8283130e 0x250c4c28d97122a 0x1ac468897b125a 0x5f625a82bc80d7) (w 0x3602035c06b0356 0x14940a0428395d6 0x166a268c669070f 0x365c035891f19fa)) (q (w 0x30c334892e8aff 0x27522cdc2831276 0x202c3a38a110bda 0x17a61808715013e) (w 0xdac29e85911795 0x19c1de83bb0bd2 0xc040af85d305a2 0xa3406383988b23))) (q (q (w 0x264c14a84b909ea 0x174c57589230602 0x365c2bf859b0cc6 0x29445668e30818f) (w 0x20403f81090abe 0x19ec5e481230faa 0x2bac14a8a831306 0x1d1439d88bf095a)) (q (w 0x166c0af85d306de 0x17a619b81408733 0x245a2f6c83d1092 0xa54108810f1b12) (w 0x29044ea80fd15f6 0x10443c2878b1392 0x6ac1cc85ed05a2 0x9321ccc59b02be))))) (q (q (q (q (w 0x2bac14a8a830972 0x245a2f6c15f06de 0xa5410884f50cd2 0xe6404785ed15d6) (w 0xc2cd815f018e 0x365c0d5857f0cc6 0x25e42f48914818f 0x1ac06389851302)) (q (w 0x198c2c840c79b2e 0x248c49d88e9133e 0x1abc0588bca8423 0x1bbc1088853179e) (w 0x248c0df815f0602 0x14a419941bf9276 0x5740ac85110046 0x2f440878d1d16da))) (q (q (w 0x29e457582950972 0x10443c289c914ca 0x84646185d305a2 0x6ec1e6855b03f5) (w 0xa5425c810f08ea 0x128457584650866 0x84441f808f13b2 0x6fc48680c30006)) (q (w 0x6ee6cb80c70afe 0x38c42b481091599 0x2724528804d13aa 0x20403f87850f0e) (w 0xa541df84b713ae 0x7641688aeb10fe 0x6fc1b7873b117e 0x2b320dfc66302be)))) (q (q (q (w 0x29440268e310ad2 0x1fc3c287870212 0x12dc1c282770102 0x20f443f82d1077e) (w 0x38bc0af88bf03b2 0x198c0df8aeb052a 0x2f3c11f410982be 0x10cc25c824d08ea)) (q (w 0x23c57584a1052a 0x6ec0af81090006 0x4260638d970afe 0x2bac53287c5198d) (w 0x260416884110f0a 0x2442ef41bb922a 0x6ec4238aeb052a 0x24b44c2891506de))) (q (q (w 0x1ac6cb80c70212 0x4940478c6e8123 0x15243b9800308ca 0x1d14087869b198e) (w 0xd6425c8d97027a 0x1b46198ddd1212 0x10f40ea83d70356 0x369404840c78122)) (q (w 0x43c0a04091818e 0x1d0436d81fc818f 0xa5427a8a030a7a 0x1fdc487830115d6) (w 0x42649383dd1286 0x24220a0c0910fed 0xc23285bd13b2 0x50409e869b1c62)))))) (q (q (q (q (q (w 0x4240e0843d07ae 0x250c1ee892712a2 0x24da048c1ab0122 0x96c6cb806b0b36) (w 0xcc6be41098122 0x242c33780270622 0xfc4c7891f19fa 0x96c6cb806b136e)) (q (w 0x4240af80910b86 0x6ee08a80328283 0xef40dfc71d08a1 0x214c30d855f0b42) (w 0x264c474899f092e 0x7cc0d2814683f7 0xefc093842701de 0xd7c1b2896d0782))) (q (q (w 0x7cc06e86a4824f 0xe8421382f701de 0xa540fd81270be2 0xdac1b3835f0376) (w 0x187403581ab06ca 0x1dec12d899302be 0x27243ea87850e82 0x1eb444987f913aa)) (q (w 0x365c491866f0006 0x2442e181410212 0x214c2c7843081bb 0xbdc1688d131852) (w 0x29c45e584110462 0x27243c2800301ba 0x170c491866f13aa 0x4240af80911b2e)))) (q (q (q (w 0x23c39d40dd8282 0x27545d5852d095a 0x361430d414782be 0x1f8403f878d065a) (w 0x20f425685a1175a 0x27da0fdc8bf1232 0x19dc1658983060a 0x153c4f3887e83fb)) (q (w 0x4340fd812703fa 0xa54541814701fa 0x246446081bb017e 0xd7c3a2837706f2) (w 0x365c12d836506de 0x3740a0810902be 0x2442e188930f5a 0x245c5418668824f))) (q (q (w 0x2fcc4ee842a8377 0x14f4118874305ee 0x6ec3378a711406 0x7ee14a815f0b86) (w 0x2bac0fd81270005 0x96c084814101ba 0x37ea06ecd970122 0x172084c0dd00d6)) (q (w 0x263c57582951afa 0x57c6cb809100d6 0xdbc66b405d8212 0x6ec19b8610824f) (w 0x2f1c5758295024e 0x3746cb806b00ba 0x50604b849080bb 0x35c1e082271371))))) (q (q (q (q (w 0x365c0358aeb052a 0x174084815f01ba 0x390c55f841081af 0x27242fa89b30f0a) (w 0x280c04d86631282 0xa540938cd7021e 0x17406b8bc715d6 0x365c03580dd0212)) (q (w 0x96c2f4897880bb 0x245432d89851302 0x2440358d9700ba 0xc4206bc7f700bb) (w 0xa542928003028e 0x96c337894515d6 0x254449389430122 0x35c487806b129a))) (q (q (w 0x198c4a540d780ba 0x1744a680d701bb 0xb5c134405d80d6 0x35e2e18bf31a26) (w 0x170c5ff830d1545 0xb2c17c85a48213 0x349c50e88330746 0x6d408480730782)) (q (w 0x2994391877b0f0a 0x8e468e87730ede 0x224c06b83390462 0x1d14001858f0f5a) (w 0x24244c783591312 0x4ec0368c331bba 0x1ac30e825b0b86 0x2440d58a490382)))) (q (q (q (w 0x365c09e810f03aa 0x49e02e843d07ae 0x6ac4c786631a21 0x2dfc023413d83aa) (w 0x12845e780770876 0xaac4ec808f0116 0x4f40d58a490382 0xc035805d024e)) (q (w 0x2a6415c8498808f 0x8e408482bf1686 0x3bc2c7808f01ae 0x24244a280390006) (w 0x70412d85c30276 0x1ac04881ab1492 0x37402e843d008e 0x11e0358047129a))) (q (q (w 0x1c54391809508bd 0xb2402a83670efe 0x5dc20d405d859a 0x225469b807a80d7) (w 0xc0414a810f0286 0x24ec491899315d6 0x11c23987f11b2e 0x298c3a18ca280ef)) (q (w 0x2bac14a810f0712 0x22e2398283121a 0x14f2048ca8100f5 0x1ea4180836f0292) (w 0x35e1e082e7124a 0x149468382ef1249 0x156c03d40d781ae 0x24414a80d701bb))))))) (q (q (q (q (q (q (w 0x1fc46cb808b15d6 0x1de03b804708e6 0x22e4ca810f0b81 0x1d145758091052a) (w 0x1fc403b892f122e 0x1de6cb804708e6 0xe2206bc4b101f5 0xc3c00140fb821e)) (q (w 0x85a093c5050213 0xd8c16287ad073a 0x11cc0e580770b86 0x192c60a4077808e) (w 0x5245fb8bd4827b 0xa54292810f14c6 0x25446cb890f15d6 0x11c2398077128a))) (q (q (w 0x51e3f88b5480ef 0x1dc0dac473024e 0xec6e64077808e 0x27ec2828c6b004e) (w 0x11c23987f11a6e 0x37bc09d843d0382 0xee0d580771212 0x1fc41878d370a09)) (q (w 0xec2e18473058a 0x1dc02381ab1bde 0x160423981268077 0xec0d58835024f) (w 0x292201dc04700ee 0x25cc49740778952 0x237403541bb9276 0x17044df406b9332)))) (q (q (q (w 0x3f408a887d0d5e 0x8543c884d50cbe 0x72c6698a011bae 0x313c34241fb9246) (w 0x133c21888230c0e 0x1fe20fec16d0ce6 0x172451a81fd0f5a 0x343c0b342118396)) (q (w 0x56c532808501ca 0xc0420780670f0a 0x121c32081be842b 0x20bc3f085b30df2) (w 0xb2401b8852837f 0x1d40df85b08473 0x27243a38a730faa 0x1c543b1845f0e86))) (q (q (w 0x267c33582390e3a 0xf0408789b111d2 0x248c1b3836b137e 0x19c0ab82148473) (w 0x248c474836b0472 0x26fc2e089bf0782 0x43c0a188950422 0xc18081fb052a)) (q (w 0x174c49d89931246 0x11c01d8d970b92 0x1b841dc8b2483f7 0x1f6440f82050376) (w 0x43c07d8dfd0f12 0x33bc1438aeb052a 0x1d20ddc2830396 0xa540878d1d1c2a))))) (q (q (q (q (w 0x1dd4520841115d6 0x207c40e84af0f1a 0x1aa405586e105fa 0x30c00181bb127a) (w 0x230c4978283121a 0x11c01d8d971262 0x1eb446040ab83f6 0x17241df887f03fa)) (q (w 0x387a0ddca350396 0x8840728a6d0032 0x1e1413882731392 0x660a5840f1202) (w 0x244c218811d0d9d 0x1a0c34286590c0e 0x72c4b9855b07b6 0x144129845c823b))) (q (q (w 0x29b470f83a3021a 0x1f843c687470e4a 0x52c00c82c7023a 0x230405f81fd10fe) (w 0x24641bb83790396 0x6ec3d6836f117e 0x1d141b7891d0006 0x365c0558aeb052a)) (q (w 0x28d401d85c903f6 0x43c0a2410d808e 0x4764c6891d0a4a 0x2d243cf868d0f95) (w 0x115424281f50642 0x290437189731306 0x1aac4fa8a7913ba 0x299c3c287890f16)))) (q (q (q (w 0x174c48c81bb081a 0xa5429286ef0a7e 0xf44c1414595d6 0x2e443ec807d12e6) (w 0xf6180810f01f6 0x2bac14a8525028a 0x1e1459580f481f7 0x29942c581fd0ce6)) (q (w 0x25d439f888b0292 0x6ac48b83011c5a 0x3ec00140f595d6 0xa5451a810d01ea) (w 0x11c6cb80ab15d6 0x3d601d85c903f6 0xdbc4928525020d 0x2ac57582950e8a))) (q (q (w 0x3ee07a81fb1b2e 0x1494345803d1249 0xf40458916807b 0x2bac14a80f501f6) (w 0x22e6cb81fb0156 0x2ae4d88663136d 0x47433180450fc9 0xa543d680ab06de)) (q (w 0x335c0c48dfb1002 0xec2e48d970116 0x2422045c0470396 0x22c0d580f5896a) (w 0x22c68881d51a7a 0x10a2045c03b0356 0x2ca44b983c51ade 0x2724226877b0faa)))))) (q (q (q (q (q (w 0x29b45ea8bab0e82 0x43c292814b1c5a 0x41e51a81fc81f7 0xb43ea80850165) (w 0x1a0a016c3010b62 0x7cc03c82d9055e 0xb42ad81a70346 0x72c1dc83c70e2a)) (q (w 0xda41b8816d0a4a 0x3ec44180ef06e6 0xcf2016c8c7128e 0x143c0ad801d08aa) (w 0x2f444f4898316da 0x1f5c3dc85710dba 0x62c68388170e82 0x1aa408785250602))) (q (q (w 0x10cc03e84fa803b 0x162424e849f0aa6 0xb4357408588d6 0x3ec441816d010a) (w 0x243c463894712a2 0x254c354801d03de 0x149407d8883020e 0x1eb44648aeb052a)) (q (w 0x1fdc48783010006 0x231c02381cb0b92 0x252c4a88927128e 0x3d404589450076) (w 0x22c4a58a2f0356 0x2aa4095401d8076 0x2f4a016c58b0802 0x2043d98451098a)))) (q (q (q (w 0x1d8c21282210e3a 0x9cc00c85730ade 0xbe4179836b04e2 0x29b404d83f505fe) (w 0x43c0a583bf0286 0x2162228aa88033 0x100428e8c8b0ff2 0x72c677858b199a)) (q (w 0x18bc11c8a328117 0x17cc250823100fa 0x248c087843b0c0e 0x2b42077c9bf0782) (w 0x14743fc80fb812e 0x22c00180ef1a6e 0x2bac14a8019112a 0x267c29f81ab0cd6))) (q (q (w 0xec4d8893b11d2 0x2ac02381cb1246 0x6ac61989931b2e 0x105a045c01d0076) (w 0x147455782190436 0xb2077c4d30b16 0xb60a880ef088e 0x1c1c32c86c51225)) (q (w 0x23435140ef8e12 0x12c42ad86a71552 0x14342d886e10866 0x1f043f0881f0a1e) (w 0x33bc08782871bfa 0x100401d890d0186 0x37d2086c5250356 0xefc383887f0d86))))) (q (q (q (q (w 0x3514218412b8772 0x23448989af0d8a 0x2a041ed80ef054a 0x10c42668c5281df) (w 0x1e14353865713ea 0x3bc2068a671896 0x3be0148a810256 0x16d42d8863103fd)) (q (w 0x1f8440f8b6d0a1e 0x26c1438dfd0f82 0x3bc1b78cef021e 0x2bac14a8525021a) (w 0xec29f86ef0802 0x3be02381cb0356 0x2a3c3f086230411 0x4361e089730c2e))) (q (q (w 0x21fc28e80fb1181 0xc086855b0aea 0x24745418925052a 0x72c0bf890d1232) (w 0x149405a8972821b 0x14b45e840b5821e 0x23142aa80970292 0x22045b6851d0962)) (q (w 0x72c49e8325095e 0x156c087852506de 0x25c28e88ee8257 0x9dc29682e70782) (w 0x51608781cb17a2 0x359426c80fb11dd 0x5140a484030aaa 0x14941b781cb0256)))) (q (q (q (w 0x2d4001855b021e 0x4341b78aeb052a 0x22c6cb803b01de 0x192077c047003a) (w 0x2ecc097888b01fa 0x11c0d584d3005a 0x3bc4978d97003a 0x235c04283e0805b)) (q (w 0x222c2c5851d199a 0x100401682950136 0x72c00e81ab19de 0x1d1448b892f008e) (w 0x1b8a016cd9701de 0x8dc21b824f0a52 0x1e8c3da875909ca 0x56c0ab839701ca))) (q (q (w 0xcfc5e88d1d0036 0x27745758295021e 0x1e244e48a6514f2 0x26541e08d010f0a) (w 0x235448b8745005a 0x14fc2e980ef125e 0x11c00e808b1b2e 0x19601d8cd6805b)) (q (w 0x2b42042cd97005a 0xcdc02287e50282 0x2bac14a80851002 0x11c04581cb0076) (w 0xec0168d3f005a 0x242401b88fc805b 0x75469e81d50356 0x6ac01d802d1a22))))))))) (q (q (q (q (q (q (q (q (w 0x2a02042c7f7005b 0x1b1435140298052 0x10cc554808d17e2 0x33bc2aa814917aa) (w 0x232403e8ad08117 0x72c25884d917a6 0x243c014808a811b 0x1d1c53c871e8053)) (q (w 0x156c4b987e10faa 0x14746db408b8a4a 0x1f5404b85b11192 0x5245e889c90a5a) (w 0x234014808b0aaa 0x2bac14a8525021e 0x740018663129a 0x251401d894b12a2))) (q (q (w 0x72c0168085121e 0xdc09a401d808e 0x7448480030cc6 0x6ac016894b128a) (w 0x5a4023401d8076 0x23c4814029803a 0x2166948b6a805b 0xa400e803b008e)) (q (w 0x22c6cb80648117 0x33f41b78bc680cb 0x37ec0a585f48117 0x10da046c2e704ee) (w 0x2db428887a30a52 0x83400d84b1072e 0x29e40a48d1d0aaa 0x1e1413b833f14ca)))) (q (q (q (w 0x2ac2738d010782 0x22c04685811bf6 0x1945758295021e 0x11c2e98029010a) (w 0xa66cb801d0076 0x252c0b48085145d 0x7401d80470052 0x6ac023801d00ee)) (q (w 0xf346138546803b 0xad40de4029925a 0x742e3829f1622 0x4f42168b64808f) (w 0x1dfc3b68c0b0ab6 0x2c44137815f074a 0x171c518864b08ca 0x7457140658602))) (q (q (w 0x742894077808e 0x746cb81848157 0x22f43fd40ef808e 0x10c424f8093012e) (w 0xc1c4378b5b11c6 0x126c3ee40fb82be 0xe9411985a4821b 0x4ae53289f51432)) (q (w 0x17c03480f7034d 0x238c5f0847b0862 0x17c6e3868080bf 0x21bc07d810d00bf) (w 0x57c19183b9060e 0x1f402f8bcc80d3 0x21b44cb88d901fe 0xc1c00180690cce))))) (q (q (q (q (w 0xeec1dc830106de 0xc8c1df8d23077a 0xdfc14a8d4f02be 0x11c00e80ab1a9e) (w 0x74142807701de 0x25c3ef405f808e 0x1ddc33984a109aa 0x5240a589911a46)) (q (w 0x2e2034c0030396 0x1a45e580b981fa 0xdbc180811d052a 0x1bc1d240ef830a) (w 0x1732037c77b100a 0x104437086df0a6a 0x1a9c0378787102e 0xef455c858b0e0e))) (q (q (w 0xc0419183b90776 0x1be33388d906de 0x12c4087852515cd 0x2b2433982950b16) (w 0x199c037814900d2 0x365c0c2836f01de 0x2ac335801d0356 0xa14023807700be)) (q (w 0x3302023c01d008e 0x367202fc047003a 0xecc59785191822 0x171c5e089c71126) (w 0x57c1b78bcb01fa 0xdfc14a83010b2e 0x35a42cb8d970b5a 0x11c00e805f1b22)))) (q (q (q (w 0x1a616881e880bf 0x1be022814102e5 0x141426a80e31501 0x273c14a83f91b3a) (w 0x1bc3328669066e 0x271c6cb85ad06de 0x35a423981cb1b22 0x17e023801d00be)) (q (w 0xa5203bc9610005 0x17c20440e397a2 0x248a023c01d008e 0x2cc38a405f87f6) (w 0x2a1c490883281df 0x1e143c389f514a2 0x11fc0eb40fb8782 0x16cc300805308a6))) (q (q (w 0x29044128c0b08d2 0x19243bf89f50eda 0x12540af893907f6 0x24ec4df83c1130a) (w 0xe8c6cc86f880a7 0x1e143c389f5150e 0xfe40a480e281ff 0x1be42ad85050aae)) (q (w 0x1dfc4fa8723104a 0x35ac1fd892300aa 0x18f413780ff1aca 0x14c23986330c76) (w 0x24ec4df83c10006 0x187400e85c7133e 0x277461186de80a7 0x10bc31e85b30fb2)))))) (q (q (q (q (q (w 0x14d4297866b0de6 0xf8a071c56105fa 0x16cc36f85fd02ca 0x20b44158a4113ba) (w 0x14bc33582c701c6 0x16ca071c56105fa 0x1e2c5438a41085e 0x14d407184110f0e)) (q (w 0xbf41e583cf0a5e 0x15846cb80c315b2 0x1aa446189310cd6 0xfe446240e39266) (w 0x1432086c1cb0662 0x43c67284af1af6 0x30c48682951b02 0x29645628880823b))) (q (q (w 0x243408e83f9021a 0x38c49684731b2e 0x7449e86a90006 0x38e02380530c3a) (w 0x1f6c5ad88bd0861 0x4741478216823b 0x169208ec8930c76 0x284450c89bd0496)) (q (w 0xc043a387750e4a 0x4be19183bd0776 0x1f3c60584650239 0x476001861d025e) (w 0x9f4208812b0f09 0xdc42a412b86de 0x14d410f8221059a 0x157c2ae83e30dc6)))) (q (q (q (w 0x4ac097811d103e 0xc1c1dd83bd10ee 0x2494180836f0646 0x23b40018d970332) (w 0x261c4d58c031342 0x14c30e801d0b8e 0x1d7208ec0e3008e 0x144145848f06f2)) (q (w 0x1de407d8ad91232 0x158449c86ff0cba 0x4ae1e086a902be 0x24ac3c285db05e1) (w 0x25f448a836f1a02 0x365c09583c10d52 0x14c30e801d023a 0xc8a08ec0e3008e))) (q (q (w 0xcc459c82e70292 0xa541fc821709aa 0xf60e5836f007a 0x1ea430b8b5b0529) (w 0x5242ab85590ab6 0x1bd441787250746 0xf44928cb10782 0x18ec31e8d9704de)) (q (w 0x33fc00184730c66 0x171c02980e3023a 0x245a01ec047003a 0xd6432e805387f6) (w 0x24bc02389951326 0x1d12071c03d0006 0x9bc07f8d6507f6 0x11cc319863b0c7a))))) (q (q (q (q (w 0x26541e0800301c6 0x742e3803d125e 0x4ac2cb403d808e 0x38e00e8d911b2e) (w 0x36846cf81cb1b39 0x171c6608d5b01c6 0xf430e8047003a 0xc495805281c7)) (q (w 0x265435485f90782 0x24bc4c9898b131e 0x11c00e803d01c6 0x740238d0b007b) (w 0x7401e8512808f 0x42c0c5806a80a7 0x1e1c0ad815708b2 0x24ac34585c115b2))) (q (q (w 0xc041b78d010cba 0x14c3548d97030a 0xf457180470782 0x7401e8285003a) (w 0x11e00e814d007b 0x2c46634053937e 0x2c62368b4a80d7 0x1ac071c3fb1249)) (q (w 0x1ae620893d14ca 0xa5407fc37d0a81 0xdec035858d023b 0x38a035cc4110ee) (w 0xb9c44b814b0646 0x11c49e800300d6 0x2232023c03d00a6 0x15e448f406b98b6)))) (q (q (q (w 0x281c62083fb10e2 0x38e0b489c71982 0xc1c095c96b0b59 0x21b2097ccc102be) (w 0xefc071866500d6 0xc8c095406b9982 0x165c0af812f00d6 0x11c6ad8cc102d2)) (q (w 0x11e029803d003a 0x17a027c581009d 0x14e00188750372 0x319c03e81731309) (w 0x29444fa89c91c3e 0x17e3c38a870f0a 0x14e49d8053008d 0x1d1c39e800b1c3d))) (q (q (w 0x16dc2ad86f9105e 0x275c16386830c7a 0x2254429814b00be 0xf040298c41179e) (w 0x2e01e80471276 0x16da029cb150819 0x2a1c379805f8ab6 0x205a071c78700d7)) (q (w 0x1a142fb86df00d6 0x18f40718411058e 0x1ae3548b9913c2 0x14a071c3fb0185) (w 0x38c4f0812b8c7a 0xc0358c4105ce 0x2c354803d0dde 0x17c56c406b808e))))))) (q (q (q (q (q (q (w 0xf0435488e501c7 0x2a1c02f86f6825f 0xf043548d6b0f0e 0x13fc2808618827b) (w 0x60c2d18c1901fa 0xc2398dd2828b 0x1d1c0a2816582e6 0x18f432686f5105e)) (q (w 0x171c34185b70d0a 0xd941e086a90dde 0x1ac097813d058e 0x2c00e803d008e) (w 0xf040978c4101c6 0xf400586a900d6 0x1ae055800b808e 0x2b641b783fb0309))) (q (q (w 0xf0400185b70ab6 0x2c03586a915c6 0x2e023803d003a 0x16b2035c8e10fe5) (w 0x36441b780ab87f6 0x52c2bb40e3938e 0x7dc14c87d102be 0x1b7c336845907e2)) (q (w 0x173c24589f513ba 0x14c27587850f12 0x38c3458d6515b2 0x1aa466083c1141e) (w 0x169c023800b1b22 0x3912005c01d007a 0x28c4239894300ca 0x249c00e85c71b66)))) (q (q (q (w 0x2c6a3800b12a6 0x17ac14a403d803a 0x12745ad890f0866 0x12c403e87a91b2e) (w 0x2ce40b984731106 0x249c0a483dd0296 0x11e005801d1b66 0x1bcc08580511921)) (q (w 0x6bc0d883a5176a 0x1d1c392876d104a 0x1584405880915aa 0x1641b8875c80a3) (w 0x27741d28bb50dbe 0x1d043a1877b1536 0x14434885d5027e 0xf0c1e384b1097e))) (q (q (w 0x243c180835b07fe 0x15841ba82951b2e 0x1aa44938947118e 0x1bca028c9490cce) (w 0xe942ad89f5104a 0x365c4878301157a 0x18ec319826f0c7a 0x11c028894308e6)) (q (w 0xf435489270b8e 0x740058db312a2 0x367c0278882808f 0x14649383dd0296) (w 0x1a3c44184b90239 0x2a6c4028a8718ce 0x254435489270ef6 0x12c425c8c0480b3))))) (q (q (q (q (w 0x1945dd854880cb 0x3f403e849f08ca 0x1643a081af0362 0x1444a8803d0d52) (w 0x746d98047128a 0x120c1f840598016 0x14cc3798c0b039a 0x1504431855b0896)) (q (w 0x1b744418c410b6e 0x2a6c54389dd18ce 0x1aa43a087430ef6 0x1b7c09886dc81c7) (w 0x1f2462089dd10c6 0x19462f85491106 0x3f403e849f08ca 0x175407181af0362))) (q (q (w 0xf4354892700b2 0x2524332866712a2 0x36cc023894500a2 0x1de202cc00b003a) (w 0x18ec2ad82e704de 0x367c239807b009e 0x251402880591286 0x1bbc3548db3008e)) (q (w 0x2c4938951007a 0x2862005c01d0b8e 0x282c206403d8466 0x1465a9851a808f) (w 0xa5402cc6890a12 0x27240d78bd101fa 0x19648684c90f0a 0x30743ee843917b1)))) (q (q (q (w 0x1a2421840e38b8a 0x164071411d8872 0x37606e897280b3 0x264c17b86250b6d) (w 0x1d043bd827b1066 0x4be0af83c113aa 0x6c2058c0b1093d 0x2aec68f41318e46)) (q (w 0x95a08ac4d7022a 0x102c24f413d9882 0x51623289d8827f 0xd3a09fc655027d) (w 0x1c520c4cde5184a 0x42c04a80cb007a 0xf60ae81590312 0x32e2e885cf0de9))) (q (q (w 0x1a9c0ef855b0ded 0xbdc20b86a30b8a 0x134c3bd8a870742 0x6f416e8bde8317) (w 0x35540de41998c2a 0x1940cc83cd08e6 0x2c3258b3307f6 0xc5718cc11276)) (q (w 0x4544624065803a 0x1f424f8be308ee 0xf20ccc7230366 0x1dcc206848f079e) (w 0x664430403d8f16 0x24344618931002a 0x56571800307f6 0x8a4258847f0a85)))))) (q (q (q (q (q (w 0x14bc07e80950a32 0x11a400a85b30a6a 0x24c407f892f0ac2 0xc1fd890d1186) (w 0x56520876d1276 0x218406fc0df0941 0x8ec4f48c4100fa 0x4945208015052a)) (q (w 0x61c0ae803d0e46 0x230c498892d079a 0x24cc00183fb121a 0x231200ac1491276) (w 0x2ce40b984d9012e 0x2b8c0a480150396 0x1dc40c440158006 0xf443a183cf019e))) (q (q (w 0xf60d782771796 0x10343c280c90251 0x24f446182e71102 0x2a6c65285448193) (w 0x36e2067c5610e82 0x146c24f81298872 0x1a2406781b100fa 0x24c42b0803d01fa)) (q (w 0x24ba01ec93b1186 0x4f201ec03d01fe 0xa540e28bd11392 0x199433380c9007a) (w 0xfec0618015121a 0x330457189330006 0x2c032893d1276 0x1a9c1fb403d803a)))) (q (q (q (w 0x60452c80cf95b2 0x138415183f905ce 0x4f623981cb127a 0xa545e889ef01b9) (w 0xa5209ec1ab027a 0x1f41738187867e 0x367c24f804f0826 0x24b4239813d125e)) (q (w 0x24340618015007a 0xc032893d07f6 0x740d5893b15c6 0x3f402c40158016) (w 0x333c1798baf007b 0x26140af88e9133e 0x99c64540659326 0x19421380c38c2a))) (q (q (w 0xa541798a04827b 0x267c4c9813d199e 0x26140af892311d2 0x4f404d8294827b) (w 0x1272032c92300ca 0x11cc048c09119c2 0x30c44a814d00ca 0x192c00183fb11fe)) (q (w 0x1964df8d910a26 0x206c4eb80a50b65 0x13417987870fae 0x244a061c3bf0ac6) (w 0x109c09ec61504ce 0x245448c88bf0186 0xdbc3a2873b0dca 0x38c30e80371666))))) (q (q (q (q (w 0x7400580151b2e 0x6f416e8b008313 0x6660af83cd0c2a 0x22fc41e80c310fd) (w 0xf40d740c39232 0x27243c28448807b 0x38c0c48199007a 0x74599800b002a)) (q (w 0x38e1718682807b 0x1d1448a813d0185 0x192c071861d06de 0x6262928c4a827b) (w 0x62448b8d2d0991 0x365c3258199027a 0xa54599800b002a 0xdbc188413d807a))) (q (q (w 0x353c0c285210a4a 0xf414a813d050a 0x2c00a8d970356 0x740a68003003a) (w 0x281c3328ab8807b 0x32b420c8b52827b 0xe8c17b826f0a36 0x1e1407e89f50742)) (q (w 0x37ca0ccc40d04ee 0x23644d288190cea 0x4a425041a3932e 0xfc0a08129893e) (w 0x1e1420881a30cca 0x271c3a189c913ba 0x27920d1c36f0812 0x146c21c843117c2)))) (q (q (q (w 0x6740d181af01fa 0xee41dd813d0812 0xdbc0af84090332 0xcdc194413d8b5a) (w 0x35a409e829508c6 0x16b400580650356 0x53400a815f003a 0x1946cb803d0b2e)) (q (w 0xf600e800b002a 0x1c744088ba10635 0x1e142088489058e 0xdbc3a189c913ba) (w 0x47608e851a827b 0x300c0d7819981fa 0xeec1de813c833b 0x6744e48785081a))) (q (q (w 0x2684284803710aa 0xfec492836f11da 0x26ac33289b90006 0x107c14a413d9a16) (w 0xfec4c38c03027a 0xa520cec0650006 0xfec0ce857d027a 0x26ac33289b90006)) (q (w 0x2c00a8065007a 0x524201403d803a 0x11cc3258090827b 0xc54258805a8123) (w 0x14746668ae70dc2 0x37f42ad8d23103e 0x148429280b50136 0x6140a8836f052a)))))))) (q (q (q (q (q (w 0x16e2e281ab1b2e 0xa1c02d81690509 0x72c04880031666 0xf400e801500ca) (w 0xcdc055405b8016 0xa540b48d6900de 0x16c4e384090026 0xf400e801500ca)) (q (w 0x66c0c0405b8016 0x72c0d584e10546 0x8141db8bd080df 0x1dd46cb892506de) (w 0x3743f0878d0e8e 0xb9c19f89248157 0x127c02783fb00fa 0xa5405589951b3e))) (q (q (w 0x342c239800300de 0x74032803d00b6 0x190a01ec0150016 0x13e28d84390d12) (w 0x23ac02dc0fd00fa 0x2c00a803d025e 0x1fcc37c4065930a 0xd9c13a828b08fe)) (q (w 0x345c5cf8a8706d6 0x43c3a089410842 0xa541fd89231406 0x79c0af800300ca) (w 0x1bbc47489851326 0x19ac00a803d0782 0xa2c3b140658c3a 0x16cc36d80a50ef2)))) (q (q (q (w 0x1e1c3eb8d6b08d2 0x22fc2b088eb04f6 0xddc37289151232 0x1be1e0837906de) (w 0x14bc20d83ed0b65 0x176c1cb80470a6a 0x27240d983510102 0x1e2c520878514ca)) (q (w 0x35943c38a870196 0xdc42381990782 0x23444be80030a12 0x35943c3827b122a) (w 0x2ae1e0866b00de 0x1a2428d8a5b16a5 0x9dc1d180fd04de 0x35943c289f50156))) (q (q (w 0x1be33583c100de 0x2502027c0fd009d 0x25e43a28e1900b6 0xc03283fb00de) (w 0x2c00e8015007a 0x340413d878680b7 0x353c1428d97030a 0x2c00e805b0a26)) (q (w 0x16e00a803d0782 0x185c5db848317dd 0x245445f85610486 0xf041bc836f06ee) (w 0x1f14066406f8a4a 0xbac468897b122a 0x175a037c52500de 0x1bc4bc89170e8a))))) (q (w 0xc30e806507f6 0xa543358015007a 0xbbc0c2406580b6 0x353c14285611b2e) (w 0x16c14a80650a26 0x5401e83c1003a 0xb7 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,174),(2,16980582641),(3,131956496031856),(4,128649974784033),(5,9150449853950691901471),(6,9335137991967364071457),(7,139103053217825),(8,657604719695413264),(9,1139539913039601778),(10,74960485203536582010994719),(11,247603725516224686323537100806),(12,85315159272417455037011896745006965187313896180146205),(14,1117019714067316767),(16,139104932528309),(18,136904701649097),(19,1728663),(20,856722215074999740898906423327),(21,69521130735134064464044180),(22,1040451924674338961),(23,100067437764751),(24,11437526309087280939033),(25,1058472920454709362),(26,1139532212364083233),(27,16174669969),(28,8671010151720326799393),(29,9150643533478849101855),(30,74960485203569018073776159),(31,1080944732324888602),(32,14362787926),(33,36225357568351563639451569706118668313),(34,131956093378672),(35,36573843362462369485094944),(36,326710122738502948880034163708071736770591),(37,1139547609687883890),(38,69288159443515199456957103638206169105),(39,1058464119462445079),(40,118211728736406),(41,37783211994006760236449824),(42,6368961373795884011951493940174897),(43,8892344074953620176926),(44,5132063720829625281833247460999282),(45,5030634336512439362060178243715103),(46,10505725093935134790259932359498963096591505956874),(47,1843293),(48,1292581477405605903),(49,1013431425616298014),(51,284745856294081232413839851546),(52,4169401060404111015953),(53,594245072801799372982586802216),(54,8265006138415519318049),(56,12618117929805699014681),(57,9298167925029865488417),(58,67797768039999964398932169738355474454),(59,1622161),(61,15772385499),(66,9298244509318174744795),(67,80274080784414),(68,6494042131851751071879),(69,614090803668666511784893947959),(70,343044507442738791097651472728267088453654),(72,139104396075227),(74,14351814606019314769930),(76,139103657795805),(77,26296534919090934823247901),(78,39881261899389527615105454636196429855),(79,4125806661722910743014263376384913609589063714),(80,86745039725303814443991066),(83,71032878373012853006155840),(86,13288718411),(87,846816880043695580120248672326),(88,1058469621919826062),(89,14351832620417824284678),(91,129207784259659),(92,1053962723757211671),(94,106690950460167170545598472),(96,309515236545769524621889232925),(97,2029580173191499471215297380001981607463608346),(98,442401),(99,1040433772195209239),(100,23020791912696783108517992623284286271530113163290),(101,208915598712892),(103,35726146524200334781242300260686430240),(104,1187983),(105,8670956108524597166144),(106,118211594100883),(107,71032472526571102619828255),(109,1787947744971800582),(110,106394143082156856221294624),(111,12618212524090712317977),(112,1349350269887736214376938461898709597021224982),(113,132506990272657),(114,1823976541990764550),(115,1139547609620979900),(116,72846451587902580582596758),(117,9335174026812368273522),(118,9664471073),(119,2028387053007461865898507810070534),(120,581898015048859899945064489075),(121,1008911880117485601),(122,1085490668384796705),(125,6510963002542203947807878729392159),(127,15101255837),(129,56826809262115181792102282274938617926),(131,42041866001036592835398784237108879475),(132,15503802503),(134,71032472544639935008972858),(137,1282428976984032725543442498211747406125645841),(138,7932807101509268562034),(139,1121528814138876129),(140,126458200129611),(141,1058456975187476648),(142,118211191423090),(143,139104932823154),(144,1080969474289303585),(145,19109802627395240610011181250072821792),(146,3514711),(147,1058472921126363293),(148,129207046406286),(149,71633467020638500919115808),(150,4766938253766190357717882698653718),(152,1932061834408574990),(153,8855419042361449373723),(154,8855301933377975492641),(156,42041297796421577053251128640680681504),(157,1008911880251703329),(158,794823697488902752330318045206),(159,9298276038364058402958),(160,1080960127635415152),(161,29318849468124207614500886),(162,11745239115),(163,1040455223813562570),(166,16980426977),(168,8338914727845095194738),(170,940939013525403961419945697309),(176,14942272559708702466054),(177,9187500967539676381337),(178,15772434651),(179,93695994163116321102151711),(180,16980386011),(181,1040427731794460695),(183,72844864969728566370246689),(184,950361788171845811),(185,15772377230),(186,4442323119933164259420824033566753),(187,1841990940500246534),(188,41875225666774144392830268248814780438),(189,34760011924705551143452694),(190,1085473073916026911),(191,986406528108871734),(193,86446239720617418101612566),(194,128658296979510),(195,4340896205448476022505305385721870),(196,596758430023459518457370312736),(197,8458334323337439128577729416880154),(198,27808651527870649867649038),(199,2776769485512112659190157602347036366623424530),(200,596724881225056973188738842653),(201,9335174025712856965339),(203,284754017687187867269845041178),(208,5111707018196975146580953457221654),(210,626446022704158281875865084041),(212,1654929),(214,132506654941360),(218,129208120254683),(219,1139547610426384498),(220,37783174906860529969782809),(222,139104396075184),(223,39461938150166757315176349699717342854711643226144),(225,75262495293066586417733690),(227,8519206292509740666384859980562462),(228,136904701427881),(229,1794187),(230,114859537981668596111482906),(231,1282437145754741668977888429077720854991986714),(232,1121520566727778418),(233,1598832848935682120),(236,123707273224246),(237,284755831075917288663650066470),(238,2535600816705977789725482202652727),(240,711654509541597217),(241,1013415479879073825),(242,1121528813869998255),(245,1040431580085157911),(248,4422025862299828705672540457263126),(252,284745856257174233466464870422),(256,139104931954781),(257,1805998431794724936),(258,11806461178467179749408),(265,136905372541104),(266,10505680474750054669412210551738883693013318754322),(267,94018043199622),(269,124804368777350),(271,1824012830304206920),(272,14905419600110310195234),(273,38094624035527350563450348921659253937490022866961),(274,95117554827398),(275,139103926280417),(276,1747451636638908488),(277,76171514195260713998024819),(278,9335174029561348718773),(279,194620672491619),(283,1324114368224616454),(286,1121523315238051975),(288,1062978719373975691),(290,76473265746556739791331473),(291,8855491081260635725879),(294,5239285192883954139162),(296,16107044894),(298,128657961730246),(300,963870386419859479),(301,1058472921126355058),(302,37781108803955435071840278),(303,1135044011469906035),(304,990912328974811250),(305,623992510224929416717212721184),(306,14430027927),(309,13873000950870357991480),(310,224307486441571),(314,170159794802573447013674270624883251871770),(315,19647258430245742634549270),(316,1035907086716248113),(317,1032479775902164654429017956383),(319,71334888480496226650529822),(320,129758144094347),(322,128658297323616),(326,284758249185828961997027688479),(328,284758249185828964745806757919),(329,14315123814493300858897),(330,14362820694),(331,111829918476949987696984103),(332,1414190210337841178),(333,1080982121827451022),(334,132506923385005),(336,66499000662538279307149450),(337,1058466323384975474),(339,1837523629186318408),(340,136905372786861),(342,1139547609687761010),(344,623991301299312499258460430386),(345,986406529585971350),(347,71032730817074664121368737),(349,9335137995815654965405),(350,864777999537676319),(352,1400975),(361,1121528812594921645),(362,1008903634921177121),(365,58035080966592741019230241),(367,9135466939254122107373613117001444179679960571926),(368,14315123814493904920648),(370,284753715345052498620337020950),(371,1135012671697158205),(372,1020159315623764066093530308640),(373,309514329630174497402702463008),(374,1072180602567601174110311768096),(375,299610809352780439751368302624),(377,47688082829932397421023843468236267546),(378,2454411750218125035474440857845791),(381,1139547611030405333),(385,16926990841650492131721241),(388,9150296712870456139806),(389,139104060121269),(392,164715609056293214607369159134857245483030),(393,2515308503280075556285756197109812),(395,309514329630138468605683499040),(396,8634085150470546735193),(401,299616248522722925113529073690),(402,4612122915974116999197),(403,114859759342597481028821024),(405,63140865398124028221031242144504447048),(406,1751918947952836614),(408,1058466323385000083),(409,30830265051093924579459078),(412,67706930159792552986853409),(413,2398324453952576544793),(415,299607786041985620508739362830),(416,14942272545964605792262),(420,9335137998015349358749),(421,1017933924591100018),(422,93702598165047054264844328),(426,1544801199621603384),(427,1121514519010951282),(428,8265123232001669980187),(430,1017931727581429874),(432,41875550185329618828039415127968317470),(446,1761481),(448,131956831666206),(449,12618009843415447429145),(451,1040433776624935001),(453,255045873415242229076319330314),(455,2535585955985303265378411156332566),(456,995413728840712327),(457,71947000857817277339220382600986361878),(459,15089702383366206349318),(461,15772377103),(467,37782326473739374294351901),(468,12618482721376321060879),(469,37361029557394780168056576227783341733437218488351),(470,2398324453952106733582),(471,1121520566324584562),(472,27506087995559712257204246),(473,14429634695),(474,136905574195431),(484,39881261899389527615064919489227513878),(486,981886983817388059),(488,27808651527870649867649046),(489,37782916774043986778521632),(490,2398346975798534291481),(491,14362001441),(492,1058457525076836406),(493,132506654728361),(494,8043645209524696244251),(495,41875103907943641952497364479131246614),(496,1008905284121591904),(500,76473561092630749182853276),(501,61356343022191452939870230),(503,66796509210442440751923222),(504,33853944816845430664527916),(505,626470506329994801637519245342),(508,1058466323385147527),(510,4464548965583463874585),(514,1121528813869981841),(515,76473745650166570851860680),(516,16108044518),(521,8670956121171866927218),(522,1139531116610953331),(524,139103993176234),(525,15053106169082507141192),(526,136903493353586),(528,27505276271257128777539606),(529,30908242676918713102727459530913218592),(542,1761313),(552,15052993577442018517068),(555,8486511185786645037089),(557,8117553798961654112403),(559,963203790936997240536834424849),(560,126035128862779262621941786),(563,1486246157188956235),(564,12987070831177367224352),(567,64470093344386203849759068954793607185),(570,26297162157928485549760538),(580,11806208971389213605905),(582,5030631850959625915637973905571870),(593,15101296673),(602,1974417),(603,19647221500728248306376718),(608,12470404365078758055954),(609,41210611604507597074156980532410581022),(612,792358098593123057195991621664),(614,120410819158130),(616,571984517665078793186300067872),(620,120410684416114),(621,13557424267),(622,3200501320853966764643850474150350518963355670),(623,1040449724912812182),(627,138554573144188),(630,8855491097759551512599),(631,131951999467550),(633,871582331471045670604538036256),(634,284753715345052498620269723679),(642,1058466873409618054),(643,8338914727844826472562),(644,132506923409594),(645,1058472916629209118),(649,136355147202680),(651,9187564044325758935197),(654,990912325082046578),(656,8634112154476527411223),(664,47524647472957889377966116950988480543),(667,6369300603218489616740098515394584),(670,26296202859679909463449626),(672,15101132957),(677,309504657079788835163043348512),(678,136903493329049),(684,76170591763467142023053466),(694,5801393134317497750423480742182943),(701,136904701657289),(705,326709956848499012219974087259701291245594),(711,129206375014545),(712,11601224276475768768470177866736542921750614166983051638464529),(713,819754099772031030),(715,131956832157786),(716,16108011584),(718,9187523489386238115992),(719,7018270861774328734662755027959839),(724,128657491853383),(725,37222805907832086584262199461485469718),(726,131956831862838),(727,12214255646),(733,9335137998015349252265),(736,309519768837001462063827255318),(737,129208120270962),(738,15705358563),(739,15436898419),(740,15705333875),(741,1666451723256750181),(750,284754017687187866718277197846),(751,5030577378574623272927198748041247),(757,26297162157928485549760526),(762,131957100085276),(769,1139544860908757149),(776,128657893761120),(777,337597330264126235231457091032810304815133),(778,9335137998011993661554),(795,1058470171004756141),(799,579393721486876025016562384936),(802,9298240006262598221958),(803,299616248522718419313334919194),(813,131957100593242),(824,1670871199909281824),(825,1139531116342124698),(829,284753715345052498618726211598),(835,8043645190834743615543),(836,118211795402866),(837,309521584070535900715809177632),(843,134705409843314),(847,1139547610090717298),(850,124258908258418),(855,1116998272919207993),(856,9335174027361318961352),(859,13724918087124272185396),(860,14905527722240192970804),(862,139104933027954),(863,136905641074802),(872,74962293205176722878677106),(882,8043618185727237677083),(884,1121530463137374361),(888,98967590625448),(893,139104932503705),(906,14315123789751604543522),(910,15089887040847405711394),(913,3514655),(914,3547451),(915,37782916774058281973399612),(921,3449113),(927,11437373169657520209951),(931,3547423),(934,123708481183889),(937,940931153109499728499986358304),(938,3186983),(941,215511796105318),(942,32040223802813787805122570),(946,9298140884736309698590),(950,3514715),(952,3449143),(954,3547447),(957,3416379),(966,3547457),(967,3187043),(971,3219811),(978,32040223946946570214768650),(980,986399382491603098),(982,127008761045127),(984,3187027),(990,990463861641951598581708914770),(994,8043744286519219970071),(995,15503999111),(998,129207784546474),(1001,711649014735487006),(1005,132506923581645),(1007,1053968766440915078),(1010,1080944184179867760),(1015,9335169526510537777267),(1021,1053922586415644778),(1025,76472675473257231524511897),(1026,3416435),(1027,3449203),(1030,9298167939323516395550),(1036,123616834470152191827386402),(1040,127007821758663),(1043,1139547610761887858),(1049,94905288935630121780789279),(1064,15772000427),(1075,69521130730605173451858054),(1081,11879686289),(1085,9150296712869919252510),(1101,11806208973589243494429),(1114,1121528814138736845),(1117,1135044010866090099),(1118,118211795427475),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1125,1121528812595151024),(1126,136901345615986),(1129,981864992377716826),(1131,1008886590141939808),(1139,616564261504849560192244039702),(1141,309519467786282299260091490318),(1143,1134987379708313724),(1144,940931148534666677368243314720),(1146,121510330515570),(1154,98416425255046),(1156,1008911880251637793),(1180,2535585955985303143781221217329166),(1184,309512515282083774287235506198),(1200,13288988817),(1204,111829881506892948957519927),(1209,12987052816778924843040),(1224,1139531116678127770),(1230,15839617163),(1235,129207314342035),(1249,5821678020403071053908916688052250),(1250,126453434687504),(1251,16108011694),(1252,3383583),(1254,1139547609016713330),(1258,10551947470165694996502),(1262,3449209),(1268,10551929453568162258958),(1270,8486484160886587252763),(1273,8670987639222433071242),(1274,3383611),(1277,129207382008018),(1281,86441553801713007995387935),(1286,118210788794503),(1288,10551947470165694996494),(1289,86441775180659589822799886),(1291,71635385522569407101362208),(1292,11437526296992653131814),(1296,10551974489564368805902),(1300,309514328670813196232205615135),(1302,7932964726946336424000),(1305,19647258394216945615552526),(1310,9298212975316300472413),(1312,3514721),(1316,105563720744993),(1317,1067473522573025395),(1319,37783101264017565484982304),(1320,3383643),(1321,240188176272882659873069162527),(1322,2842939),(1323,2580767),(1326,616562451916671906465533198450),(1328,139103322218696),(1330,3383607),(1331,36574286084320138514333728),(1332,2629943),(1333,12765561280206010277919),(1336,16926990787607296603275286),(1337,3449175),(1339,26599578080260235488083990),(1340,3383639),(1342,2547999),(1344,139103053766856),(1347,3416445),(1350,139104932528242),(1352,126458200146120),(1353,18136064257745605194104854),(1354,1139547610090455154),(1357,3416411),(1359,136904701190297),(1360,139104932921458),(1361,8043744285425212391538),(1363,129207784661162),(1365,16712106041),(1366,14020646993489933729852),(1368,131957100101662),(1369,8486484121853924925523),(1370,16643981342),(1375,8633940996796946661425),(1376,111829918476942290041921591),(1381,9187564043223227007144),(1383,1139539913106604205),(1384,15503310983),(1385,129204025663563),(1386,3383667),(1387,3039553),(1388,37783211921949166198521888),(1393,128658297012282),(1394,12987016787981905428497),(1395,42041297796418856933272514776873041942),(1397,1892567),(1401,9298275992726473170974),(1402,11437499272096421175334),(1407,131957100380224),(1408,981883686357368922),(1411,37783211994004011390222378),(1412,129207784136843),(1413,129207314727054),(1415,1035933474257379361),(1417,1666466560019808306),(1419,9187577554025263587538),(1421,7084369466306188484638),(1424,9298122867041077305433),(1427,139104060407989),(1428,11585073225236054728730),(1431,119861197480051),(1434,1121528813870399654),(1436,129207314825370),(1441,15503794318),(1452,1121528813869924466),(1454,12885426206),(1457,106390084321065885076029457),(1458,1117025214578606280),(1459,121510196510920),(1460,1049465171377447046),(1461,15101288648),(1463,1121530463741853896),(1465,120410952876146),(1468,15772377286),(1469,16712106153),(1472,9335173996571838972018),(1476,309504657042854804172140847118),(1479,139104597278893),(1480,26296202859679909463449614),(1485,623997044324487281514628432084),(1486,136905372786864),(1487,27808651491856696322809878),(1491,1932094823784398922),(1492,1135039612953886941),(1493,29319698112917294823981078),(1495,10551803340134145040406),(1503,1139539913509396685),(1504,139103993348301),(1505,187),(1506,129758144454826),(1507,136355146301553),(1509,16926990841650492131721238),(1511,15100747921),(1512,10551929453568162258970),(1514,26599578080272879938953242),(1515,9003002017000365203609),(1519,837768498281513018),(1520,139103053611165),(1521,1761415),(1522,810742502202261534),(1524,309517654397557380915957006361),(1525,15772434571),(1528,864790096045736000),(1532,1654919),(1534,1135039612953886923),(1537,9298140900131283918875),(1540,136904701657257),(1541,12765561280205473407007),(1542,27808651527885493341773846),(1548,1135028616763613340),(1551,1085496717980590253),(1558,9298280541963484373107),(1559,8892141388778314014750),(1563,9335151511563212128460),(1564,1121528814205984944),(1565,123617277192009961460531234),(1567,128658296782878),(1568,15100780697),(1569,1085466478122352670),(1570,139104932921525),(1572,1163339),(1574,1040451375120064627),(1576,1022612221130992629449635618845),(1579,16712081577),(1582,129207314538641),(1593,9187537021625127215218),(1594,9298240006267967611082),(1597,849303339624973870246088081440),(1599,7896044216647773003834),(1604,9298240006267967209642),(1606,9150449851754554531870),(1607,6715326496793754263686),(1609,37783211917454912755327005),(1613,124806650757288),(1614,1058470170803470504),(1615,120960977551387),(1616,11585046203638290464813),(1619,16711614581),(1621,9150566931049000927325),(1626,9298280541963484291187),(1627,9150548933144977547322),(1629,1666456664415027250),(1631,1558357077675171922),(1632,131956831895610),(1633,1058472370967855304),(1634,1040418382992457758),(1635,11437499272096421175318),(1636,11806353092076122865689),(1638,1139531664151781490),(1640,15772262598),(1642,1053941280395296874),(1643,131957100298294),(1645,14430126103),(1646,1121523315976626377),(1647,127008023060630),(1648,132506990485703),(1651,127008022667399),(1654,9335110967620351402099),(1655,16980517037),(1656,8597223194668955943054),(1658,123158188392481),(1661,139104931954745),(1663,1085496717980950733),(1664,96718677800160054364004384),(1669,138554170458236),(1675,29319845686869884500394006),(1677,1035926881885814886),(1678,11437373169657520111647),(1685,284753715308100463677694885914),(1687,11806208974138932191257),(1688,94911671576630870917136428),(1691,121510733349021),(1695,131957100642400),(1699,131956831944768),(1703,128658297274458),(1704,1121528814004502732),(1705,138553901154417),(1706,1062978718233141423),(1707,10552181674940316254239),(1709,138554573111420),(1710,136905372786872),(1714,11806479192865622130720),(1716,131956832206944),(1717,11806479192865622065184),(1721,1139539913106366621),(1723,284753715308032908034016804895),(1731,981871590654828571),(1734,616566985867709920896671506464),(1735,129207382007955),(1736,136355549855864),(1739,183),(1741,16712007737),(1743,15772377223),(1745,1139547611365736648),(1746,1843233),(1747,139103993348269),(1753,128658297061440),(1758,2312442299146564760276648040136722),(1759,159),(1760,7084401006901038776476),(1764,16980385992),(1768,193),(1774,8265123235304366096417),(1775,9799065630),(1777,75264524651112766155096154),(1780,777474102996887604790609461278),(1783,1008911880251736097),(1789,131957100331066),(1790,8782716688776668839248514517295126),(1797,16174686381),(1799,127008291610829),(1800,96768433111182),(1804,309512515282083774287235506190),(1805,15200680102428179562528),(1811,139103321718941),(1814,284752505349182113926925770781),(1817,139104932823221),(1821,1450127),(1822,1302671),(1823,16174686353),(1824,1558366973212639306),(1827,16175169709),(1828,27506087995559712257204238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11943a08d57093d 0x32ac4298191009a 0x21d46208bcf112a 0x2614491815f07aa) (w 0x136c36840658782 0x81c5b288bd0c56 0xe442d1803706ba 0x3fc2db85bd06fa)) (q (w 0x4640c840378a12 0x31042db887f1832 0x1be37786af06de 0x2f3c43f82231079) (w 0x27d45288a871882 0x1e143c38259021e 0x6ac0378d651282 0x21a453c80de80df))) (q (q (w 0xcfc620878500fa 0x1bc48a85df1a02 0xfec0328037052a 0xf04377800b0c3a) (w 0x7400a803d0006 0x35aa02dc05b0356 0x20cc1d180cb1b7a 0x2fc3bd8a870f0a)) (q (w 0x27241bc836f06ee 0x284470c87df0e82 0x57c03e8093012e 0x16c2898d4f027e) (w 0xc1e086ef0016 0x16e00e8015007a 0xdf4344829b0861 0x3f4087829500cb)))) (q (q (q (w 0xdbc70c894100fa 0x165c6c883fb0b5a 0x2c00e800300b6 0x9da02dc03d002a) (w 0x156c067406f827a 0x5fc13086d106de 0x11cc0e582a307f2 0x2ae1cd89e88127)) (q (w 0x156c3428a170cf9 0x127403d841316d2 0x5400e84731b3e 0x6ac005805b007a) (w 0x141c0c3818480f7 0x1f404b87df0696 0x144c09f80030396 0x2c00e807b0b8a))) (q (q (w 0x5401e83c10dde 0x5240c5407b80b6 0xe6c19f40978546 0x34043c38097052a) (w 0x10246c883fb0b5a 0xf0402d807b138e 0x2c00e8015007a 0x1abc29c80e0802b)) (q (w 0x16407e8a2d10c6 0x250c1ee8281128e 0xfec487864b12a2 0x54005801d0006) (w 0x25cc18986dc807b 0x1f541b4844d0bb2 0xc445ea8bab13ba 0x149408787431392))))) (q (q (q (q (w 0x243c01e82951406 0x251c005800307f6 0x744a48951124e 0x544a983dd1286) (w 0xf40a68944807b 0xf600a801d12a6 0x1662b08c49173d 0xa52027c0a7009e)) (q (w 0xfec487804f05ea 0x250c49385610006 0x119402f8546809f 0x168c620886280b7) (w 0x10cc21685b700e2 0x29cc02d849d1522 0x280c3a087431536 0xdc1fd8295121e))) (q (q (w 0x13c4a285090006 0x249c0d5803d0dde 0xf744a1801d12a2 0x746a3800b002a) (w 0x7400a8db3002a 0x2c0698172807b 0x546d9803d002a 0x219c4b0400b803a)) (q (w 0xb8c04780bb0112 0x4ec4848d690006 0x10f40e0801d0356 0xaf200ac00b03aa) (w 0x540f181ab179e 0x1be200ac00b0356 0x351a01ec54715a6 0x74005801502fa)))) (q (q (q (w 0x315c5ac400b8356 0xdac1678410802b 0x16e12f8430809f 0x20643bd831f0741) (w 0x6bc13b84510e82 0x4ac61c405f9756 0x7941e083650d4e 0x1ee4928d5d076a)) (q (w 0x3f411884b111cd 0x10fc66f85f30a2a 0x6546e040898c16 0x131c28186530dd6) (w 0x1ac436480e71322 0x337404bca810862 0x8f464d40a7977e 0x12c458b40b58436))) (q (q (w 0x16fc34886950d4e 0x33e33188dc819b 0x9e01389050d49 0x5545cf81451099) (w 0x6ac2fa82230ad6 0x2a1c54d877b0cb6 0x113c0e9822e81a7 0x30b465a89fa81bf)) (q (w 0x63c25d8c0c81c3 0x3fe3ba816681cf 0xd208cc56b074d 0x10ec5bc412b8b16) (w 0x3104444412f9a6e 0x26004898c827b 0x130209fc3650e7d 0x51634a869109d2)))))) (q (q (q (q (q (w 0x1cac20d8ae50105 0x6c2041c0db02ee 0xe943bf87230736 0x171c180863b04de) (w 0x99402840db88e6 0x1c2028c4310872 0x218465b837306aa 0x27ca0bbc2951276)) (q (w 0x21c04784d90b8e 0x72c2398b3902e6 0x24f45b18936810f 0x2de2047c92d107e) (w 0x135406a417d99c2 0x12c465d8b0881ab 0x1f4c23c85510aae 0x1eb43f240d581aa))) (q (q (w 0x35667380d482ff 0x5c654a81710d3d 0x1aa457a82970dbd 0x72c15041818602) (w 0x183c5d4418788e6 0x61a0c5cb6b0b6e 0xa0a3c473028e 0x18dc00141878586)) (q (w 0x6562c780028323 0xa0cccc1f0005 0x31cc001419b98ba 0x68e6aa8002833b) (w 0xa0d3cdfd0005 0x101400141ab87f2 0x6ee12080028363 0xa0b7c16f0005)))) (q (q (q (w 0x16ec001416b82d6 0x5060a08002838b 0xa0e9c3db0005 0xdc001417f82fe) (w 0x1ee03d8002806f 0xa016c02d0005 0x43400140e381c6 0x24e0498002821b)) (q (w 0xf5a001c0d30005 0x2bcc56040d3887a 0x182c6d186ea83af 0x16fc4b485c283bf) (w 0x796575804083c7 0xe020f3c2311525 0x8820f4cdd10016 0x8d411983bd02c2))) (q (q (w 0x2bd41cf83a5063a 0x6f453289f51886 0x22a448484c90f0a 0x22b444c809101c6) (w 0x9bc180864b1146 0x22dc45085c70c6a 0x37440058c8d115e 0x5860f4864b0686)) (q (w 0x242430a8c2f0d05 0x192c45188ab03c2 0x185462181bc83df 0x158c1df804c837b) (w 0x20dc0de88791b0e 0x7bc264878701c6 0x228430e80911152 0x192c6e888a31156))))) (q (q (q (q (w 0x2c45b81e902c2 0x18f4583404d9ba2 0x11cc31d863304de 0x2b640ee80d28123) (w 0x22e41e088a9101a 0x171c579809101c7 0x228445c83c10602 0xd0c646804d1146)) (q (w 0x2466e8800b116e 0x290404980dd0081 0x323445b8d650f16 0x2c45188a10782) (w 0x367c0ba40939ba2 0x24c0f08909010e 0x2c45188ab0396 0x52408a40879ba2))) (q (q (w 0x21e44ce82990da2 0x2f8c31e848707e2 0x27d454386f918a2 0x14bc29a86a7114e) (w 0x2b6426187850f0e 0x18746b2831705d6 0x216445488b3191a 0x22ac1e088b707fa)) (q (w 0x21c40680f51146 0x2c45988a11172 0x13433280911ba2 0x37440058343115e) (w 0x29e4081404d9b7e 0xbbc533878509e2 0x11a043c36f040a 0xda018c0310bb6)))) (q (q (q (w 0x5f201bcdd10826 0x18c37c8c190c7a 0x22e462085b70ab6 0x216443d8030808f) (w 0x60401b8041008e 0x299456a8a8713ba 0x1e143c387891166 0x22e41e08d010cca)) (q (w 0x22bc450804d029a 0x37440058c8d1146 0xd42dc40318686 0xc201ac1c11c4e) (w 0xc66df804d1b4a 0xc46e8800b1569 0x27a41cd83dc8063 0x2cba01bcdd117a2))) (q (q (w 0x2f0417d843102ca 0xe6c4f640478b8e 0x327a026c53d1722 0x18e23980db0b16) (w 0x25f455984dd035d 0x43c446806313da 0xd0c01880470082 0x18c02483c88123)) (q (w 0x50c04886651122 0x1046608301021e 0x18e1a18031008e 0x1a2048c9c50251) (w 0x4a2048c0911556 0x57c048803f0282 0x47c1ab85970ab6 0x18c35e8cc10026))))))) (q (q (q (q (q (q (w 0x1412009c0311ad2 0xfe239858b17f2 0x9dc2ad83b90095 0xfc2cb89ed181a) (w 0x223417b89cd0962 0x3304018809b009a 0xfe0188cfb021e 0x162c2cb813301cd)) (q (w 0x26c448811f0ab6 0xd0c020810f1982 0xfc3328cfb0062 0xe0403180130082) (w 0x166401883431ad2 0x115c33281208027 0x36fc6e88013007f 0x374401b88a28027))) (q (q (w 0x2282025cdbf006f 0x83407740639b7e 0x27a40b38bd10036 0x280c0af89c28123) (w 0x2640b483810b2e 0xd0c0208cc10026 0x369401880471b7e 0x26408f40478026)) (q (w 0x4e0098031008e 0x165c0a484730f51 0x146c4198b290872 0x1043c280fd13ea) (w 0x1341e08d650b82 0x4c1a182b11356 0xe046e88d470602 0x2741378aa6808f)))) (q (q (q (w 0x19944dc83c11452 0xc042e38013008e 0x37446a38d691982 0x293c03340478702) (w 0x19942cb89ed0ac2 0x1366e88d470782 0x11cc6cf8c750a09 0x1240268d528127)) (q (w 0x351c1c080470126 0x171c0098dd11ad2 0xfa023cdbf1982 0xfe6df80471ba2) (w 0x1dec33288331355 0x6bc5e587410092 0x165c0af83010026 0x2dbc27c822a808f))) (q (q (w 0x43c0208b2f0a32 0x24c1c0804701fa 0xc42e380130686 0x11e6df8cc10b32) (w 0x11c0e085bd007d 0x43c5b98040807f 0x2232023c34301fa 0x156c0d7833105e6)) (q (w 0x6ac13081490436 0x23640e584730546 0x35c59c4049932e 0x293c40c8074809b) (w 0x1e143ea83671ad6 0x1d0c4e4827714e6 0x1040268149035e 0x23644cb80470092))))) (q (q (q (q (w 0x1261e083430cca 0x11404cc14102e5 0xfc27780930092 0x102024c0131ab6) (w 0x1645e880fd00ca 0x23ac13d807d0e82 0xf04024859702be 0x16646b484ef1ab6)) (q (w 0xfc1a180131982 0xf041cd8a328093 0x9e4003809880cb 0x1240cd804700ca) (w 0x13bc6e88d471982 0x1e0098d5b007e 0x2dbc16086970f99 0xdf40588519023a))) (q (q (w 0xd0c07e810f0082 0x1aa023c031007e 0x204435b86f511e2 0x159c2b2828b0e3a) (w 0x1e1401e80cb1ad6 0x83c1378a9b150e 0x1d044e4836b06ce 0x11c4ea89410842)) (q (w 0xf04003859702be 0x33046a384ef1ab6 0xc436c861d1ba2 0x36fc024803f0026) (w 0x7546df8380800f 0x1c6e88d691a8e 0x67a003c0071b4a 0x82c03c86eb066a)))) (q (q (q (w 0x12d436680f9117a 0x2fac2188bdf118a 0x4e6e887db0332 0x20943c285610ea5) (w 0xfe1ab8050807b 0x156446280d90565 0x72c239810d0356 0x110c506404799fe)) (q (w 0x14645e88c50093 0xc9c1e78081002d 0x2a1c69784891442 0x5740ac878d0e8e) (w 0x16cc68b87e10fae 0x4a00bc1010ac2 0x14641b683df191e 0x315c5f188c50996))) (q (q (w 0x10c402888610202 0x249c1a187db17d6 0x1402388a11ba2 0x1a0a009c0070062) (w 0x11e326846d0346 0x171c002825f0025 0x2b2009c031000e 0x14442a1807d0866)) (q (w 0x1d1c53c8a510366 0x20fa028c7e10faa 0x10d403b832d0526 0x2a44232817b0056) (w 0x24c4461843101ee 0x97c661402b9266 0x193c7234065800a 0xe3403bcbdf00d7)))))) (q (q (q (q (q (w 0x5642d9802b18ae 0xf44028825f02ba 0x12e463f851f0b56 0x19449681790ac2) (w 0x11c0098041021e 0xd0c497893d1142 0x4e0188007000a 0x18ec10b89a70a31)) (q (w 0x72c23981ab098e 0x22f402488ee8057 0x1e61b6830280a3 0x22e40288c0310ee) (w 0xeca028cdd112a6 0x294a04cc8c9145a 0x57c49c8067014a 0x11943e985610782))) (q (q (w 0x4446988d70c76 0x22f404c8049042e 0x2e7c16080b68023 0x218c2b0810100b2) (w 0xba2024c9451286 0x27d401e40998f0a 0x6e4435853710d2 0x328201ec3010092)) (q (w 0x129c024c3f113ea 0xc5c5f487850956 0x21641e0836d1992 0x22ac3b288a9106e) (w 0x12d4008803d1146 0x138c180866b0c3a 0x1412f84310056 0x97c218802b00a2)))) (q (q (q (w 0x4c18080051ba2 0x2fac0188007008e 0x12e40e740118b8e 0x22e44d589871806) (w 0xe3c4a1403d8602 0x295c4194051928a 0x18f4393409b9406 0x27631d863508ca)) (q (w 0x146451810f00a1 0x1bac37686cd1bc5 0x17041b2809b00b6 0x26202dc301021e) (w 0x9bc04e409993ea 0x12e404c839f014b 0x66402d880d1152 0x19401e80510782))) (q (q (w 0x374402380110082 0x171c002861d0686 0x4c1808031000e 0x31fc08281788023) (w 0x24bc1a1804110c2 0x466df80108027 0x330c71d842d1195 0x2a8a01ec50902e6)) (q (w 0x2c8414e8c57119a 0x261c60585b108ca 0x10746a886ec815b 0x1c742288a768163) (w 0x29c417c83bd0bc6 0x2de087853d04ee 0x2dc065c3650161 0x1f5424480ad0abe))))) (q (q (q (q (w 0x1d044e48a9b0f0a 0x261c2b688551806 0x22e447689951356 0x374449e89531342) (w 0xd0c0208031000e 0x2c41ca8076815b 0x1de0188007119a 0x11a421180a90179)) (q (w 0x218463f836d002e 0x24b441f810f00ee 0x24c449789271142 0xd0c0208dd11186) (w 0x1cfc1c58d1c802f 0x1e140ad828914ca 0xe546b282771602 0x25ec46680b106ca))) (q (q (w 0x4da03bc10f0782 0x272439989e90146 0x34bc16f87850f12 0x1dc43486870a4e) (w 0x25f442383c1021e 0x22a4468897b12f2 0xfc419540779286 0x12ac25381cd08d2)) (q (w 0x1dec54387d50966 0x27240878c0d1a2e 0x228c1ee88410e82 0x18746e88947006e) (w 0xfc020866b0db2 0xd0c01880070a12 0x1ac55140378ac2 0x233405883950147)))) (q (q (q (w 0x23ac03e80588153 0xdb429382ea8163 0x2a412c80b110b2 0x12d46df8041006e) (w 0xd0c284803f007a 0x250201bc031000e 0x2514455810f0196 0x2b400b8077006e)) (q (w 0x37446df84b5007a 0x142401f8041000a 0xd0c01880070022 0x5e25a8cf48023) (w 0x460038dd10022 0x315c5b582b70425 0x43c2ee40378b7a 0x60a03bc8a31286))) (q (q (w 0x15c3bf810f0e46 0x2b66c38c191652 0x374449380c91259 0x336c02040b7879a) (w 0x2dc18080ad1796 0x13f427b86eb06ca 0x150421882e7079a 0x18741a1825f00ae)) (q (w 0x7042db80050cd6 0x171c01b80470b7a 0x374401880070022 0x145c2ce40579b7e) (w 0x233405140ad840e 0xfc25a803d015a 0x16f42db80571b7e 0xd0c6e8804718ae)))))))) (q (q (q (q (q (q (q (w 0x1e00380110062 0x461b681050b81 0xc62068a690e7d 0x216202bc10f04b9) (w 0x12c02040a39882 0x12e1a1800715d6 0x22dc45585250919 0x1c01d80411b7e)) (q (w 0x1c5758dd10686 0x2de5758006815b 0x310443d825915cd 0x2f645b80410b2a) (w 0x22e40eb8ad71a01 0x49c45484b9017a 0x2f645b83430082 0x51c6c3864710f1))) (q (q (w 0x2c6c45088a3017a 0x3744003803b116e 0x36fc1a180b7015a 0x2f60978d8e815b) (w 0x32645b8af301c5 0x200c0d282db0175 0x2d0c5f0824d0292 0x2f445484b90192)) (q (w 0x22ac292803901a2 0x704484813b1bde 0x22dc58d80ad01a6 0xec45188a10686) (w 0x71a05dcdd1000e 0x75c1e081dd100e 0x128a065c8b71172 0x49c45480cb0b2a)))) (q (q (q (w 0xd0c45b8b1b01a6 0x228405d8a491146 0x2b46e880070076 0xf945f240ad9b7e) (w 0x2ee67781c50692 0xc2456a855b01a9 0xf04345878515b2 0x22e457980c91a02)) (q (w 0xd0c45b8b1b0176 0x2ee45583011146 0x1a2c45c864b0311 0x137c07440cb8a4a) (w 0x28641cf823104de 0x3f46c38a6513ea 0x226c0fc83230f0a 0x10405d8879077e))) (q (q (w 0xd0c45b8b1b0196 0x2ee45583011146 0x36677800d07e5 0x3240b681ad01e1) (w 0x5bc71f8039001a 0x2ec21e89091bde 0xd0c45b8b1b1156 0x7141f9400d9146)) (q (w 0x12201cccef0b2a 0x1e14275853b0916 0xf04345805315b2 0xe445c8af31a02) (w 0x19ac30e8c4110b2 0x34c201cc301116e 0x1d643af834d043a 0x27d450c801f01ca))))) (q (q (q (q (w 0x1e140a9814f14ca 0xefc44d81f90646 0x174c30e803910f2 0x36941808899116e) (w 0x2c6c45088a3001a 0x1c01d8343116e 0x366df80ad1ba2 0x374401d8dbf0a15)) (q (w 0x180a006c00d000e 0x10471688830b16 0x249c0038343014e 0x7e00686cb1ba2) (w 0x2f2c08086fb10c5 0xc04006801f07ba 0x8200fcdd1124e 0x2fc400f803986ca))) (q (q (w 0x346e88c091b4e 0x1d1c025401f800e 0x524339403b9016 0x104716853d1106) (w 0xec34a80cd0962 0xc04003800d0686 0x1262df8dd1124e 0x1241ee853d03c9)) (q (w 0x249c18080070686 0x329c34840499ba2 0xc04006803b0097 0xd942df8dd1124e) (w 0x3744451801f0092 0xee239811a803f 0x12671981930b39 0x369c604803b0df6)))) (q (q (q (w 0xd0c6e8800d000e 0x2f7c6bb8b0080a7 0x2b637d800c814f 0x374463f804310c1) (w 0x13c04f40438082 0x1e144bd88d10177 0x29941de815f100a 0x331c018853d0ede)) (q (w 0xc7405680430602 0x10408783c9014e 0x174c30e8343016e 0x3460486ef0db2) (w 0xb92053cda7000e 0x10442c82590a4e 0x2f944548aeb0df6 0x7c02980a71142))) (q (q (w 0x340038da71812 0x8401d40538686 0x1c6d38c09001a 0x12e41f540a7801a) (w 0x845ef8b010236 0xd0c05b8041021e 0x369c003800d1812 0x845f240c986ca)) (q (w 0x14c1b280a70192 0x340038c091b4e 0x3744044809680a7 0x2d2044c007001a) (w 0x2c9c150845b159e 0x19442c384710376 0x16fc00680070112 0x194c4288bc48113)))))) (q (q (q (q (q (w 0x25e00686fb0076 0xec30586530d61 0x33b404b80490b3a 0x3400380530112) (w 0x208201dc3431ba2 0xec0e48b7b0d92 0x1c029808919da 0x2d9c58b403b801a)) (q (w 0x1263658c4d1c66 0x124328830b0041 0x2c5a024c007001a 0x10c43648b8f09ee) (w 0x344288419189a 0x11040e44089800e 0x326a04bc00d000e 0x12602480970112))) (q (q (w 0x1f4382862b093d 0x2260188b910772 0x22204bc6fb0085 0x1b2c04b83010072) (w 0x14c01d80490082 0xe61a1800d003e 0xa425c8e411ae5 0x2c4c0444029925a)) (q (w 0x1f3c40580290602 0x10408785bf034e 0x2144329863908ca 0x7c01d80530092) (w 0x77c37640298686 0xa41b284190113 0xa6006800710a2 0x1c0068a9f0085)))) (q (q (q (w 0x201404f40438686 0x25ec46883bd0776 0x331c09680310ede 0x174c30e80430602) (w 0x10408786ef0db2 0x10cc12483430092 0x366c003800d0392 0xe40148c9b0c1a)) (q (w 0x14c00f800d000e 0x32fc31c40298076 0x194c42883e704fe 0x216437d8a9f1936) (w 0x4943b68de90706 0x12e440588090e4a 0xc04575804103c6 0xec01488a11152))) (q (q (w 0x34003801f00a6 0x61c2f9401f8686 0x2a04305843b02e6 0x1c23981090a0a) (w 0x2b41f04029801a 0x1c0068c091b4e 0x25141ac807910d6 0xe649783011ba2)) (q (w 0x16fc05b82910081 0xc0401489790072 0x187400f892f1156 0x3114565401f8686) (w 0x7c3028cef038a 0x7e6df8007001a 0x1bec5f881d517c9 0x36fc6048da70276))))) (q (q (q (q (w 0x7c003800d1ba2 0x2246b981628053 0x1bec21e8ced0256 0x194c42882448073) (w 0x1bec16d8a9f1936 0x36fc484813b1bde 0x7c003800d1ba2 0x3cc00786028077)) (q (w 0xa2007c6cb0df6 0x369c1f040298076 0x1c0068c09001e 0x3e0148dd1003e) (w 0x36fc09d80391bdd 0x374400f8007001a 0xa344554039801e 0xe44bc84b91b7e))) (q (q (w 0x24bc180800f0b7e 0x7c069861d0052 0x16dc0128a60801f 0x1c006800f003f) (w 0xa61e0839e801f 0x34070800f0125 0x2aa01cc007001e 0xee6e888a100da)) (q (w 0x16cc1738677081d 0x1343c287d502da 0xec450806d1392 0xee4978dd1124e) (w 0x141458585e51175 0x11cc31c81090582 0x3400780390cc2 0x3c00680e1000e)))) (q (q (q (w 0xb0424f4039800e 0x10e01c84710c72 0x1c0218e0f1495 0x30ec20740398072) (w 0x147c2528677054e 0x13c09185b30a46 0x36fc03640438ac2 0x1e343ea80430093)) (q (w 0x12e42a187cf14a2 0x24bc49e892d0ac2 0x230c4988927126e 0x1c2e9861d1ba2) (w 0x1444a9404f801e 0x261c6018d2a80a3 0x226402140539172 0x242021c8b31152))) (q (q (w 0x1b65e881330596 0xdac03680431155 0x1e142e58d651ad6 0x1c8c5208771100e) (w 0xe7c3bf877d13ea 0x374402880530782 0x3c00385d30c3a 0xd0c020804f0602)) (q (w 0x9bc378831d1b7e 0x3c0068c891812 0x261a021c039000e 0x852029c8b90522) (w 0x1a5403a84bd149e 0x1f043f0880b0756 0xc41c9836706d6 0x25ec45488d10f8a))))))) (q (q (q (q (q (q (w 0xc041a180411302 0x293c338406d8782 0x26c2b081e31166 0x1042e9861d00da) (w 0xf042df83010686 0x22ac04d897880f3 0x1874028805300f2 0x16fc18083430082)) (q (w 0x37440218dbf00f3 0x11940278007001e 0x24601c83430082 0xf042a18a55073d) (w 0x34ac0af88a3101a 0x2e9a04bc4b90602 0x78c1468809101a 0x25c13786350b7e))) (q (q (w 0x18746ee80730972 0x13c0488dbf0602 0xe40078dd108ca 0x2461a18041000e) (w 0x1d1c53c83a913d1 0x12942d987e10faa 0x43c1e8815d0f4a 0x148c28f8063012f)) (q (w 0x230c2e9861d0246 0x24bc2b089371262 0x24b425c800f127a 0xd0c0038aeb0082) (w 0x1046e8804f0092 0x27e1a1800715d6 0x202c45187250051 0x377425c81e3051a)))) (q (q (q (w 0xc046df805300f2 0x18e42df826f013e 0x2bac02080910c66 0x1c30e83431ba2) (w 0xa600786610072 0x261c08784b90341 0x2041a040919172 0x22840638d170366)) (q (w 0x103c1e78dbf0442 0xd9c1b5878d0e8e 0x12b403482d10fc2 0x24b441f8561011e) (w 0x249c49b892f127a 0x1c6e888c31262 0x119c1d587aa811f 0x25ec4c388a911a2))) (q (q (w 0xd84455409f9302 0x12e42f540a79ba2 0x334403e809f0866 0x10c64e849f063a) (w 0x10403c80511812 0x18741a18dd115d6 0x11b423e800d000e 0xa40ca80a7011e)) (q (w 0x9b2021c00f0072 0x25e4468806d0756 0x1044c0897b130e 0x36fc021406d8686) (w 0xa46e8819519ea 0x357454f81c28053 0x2bac01c800f0026 0x4e003800d0052))))) (q (q (q (q (w 0x14c02d880d1b19 0x1443ad8797045e 0x3c2e9861d1ba2 0x10445a866b0072) (w 0x1c014800d15d6 0x36fc00983010686 0x1c6e881b119ea 0x220a009c00d0052)) (q (w 0xc0402680c102da 0x251c4a2895316ba 0x3c6e88927118e 0x4c2398109044a) (w 0xea014c1cb000e 0x50c44b4039801e 0x22e4026810f02da 0xf4c1e08a4e8077))) (q (q (w 0xe4c417403b8076 0x22ac1e0810f0df2 0xc0401d8989132a 0x1142ad80290072) (w 0x36fc11285050082 0x18e4084863d15d6 0x18741a181cb08e6 0x4c428800f000e)) (q (w 0x1046df80508053 0xd0c6e88927016e 0x25a01cc029001e 0x13c291851f08ca) (w 0x228402084b90246 0x24b42b08dbf15d6 0x24c449b892f127a 0x174c30e83431186)))) (q (q (q (w 0xee014800f000e 0x1e3c1e8852305c1 0x8bc0af84f5021e 0x261c02988b90972) (w 0x1b2021c3011342 0xc0404d803106ce 0x1361e083430082 0x22a440684b90139)) (q (w 0x174c02183c1009a 0xd0c020801310a2 0xec30e803900f2 0x1c0078029016e) (w 0x13445540439ba2 0x174c30e8043132a 0xe4014800f000e 0xaa46df80b70076))) (q (q (w 0xa60098007001a 0x4246f780bd0671 0x72c0148dd11b7e 0x12201cc00708e6) (w 0x8c407f403b9ba2 0x3445358e110f9e 0x12e448482d51146 0x254c4a18dbf0ac2)) (q (w 0x3c6e88927128a 0x214401c802901a6 0x366c0ed40438026 0x8c404e85bf0bce) (w 0x12e406883c11c22 0x242403982d5101a 0x75442880d31bba 0x79c70840499b7e)))))) (q (q (q (q (q (w 0x22ac068810f06b2 0x34c6e8890905aa 0xf046df803b10a2 0xec1808049132a) (w 0x340038dd10086 0xe40148013001e 0x1a9c64988808027 0xdb443086eb1882)) (q (w 0x3744493800d06ca 0x14440ac83328053 0x1e144e48a79035e 0xeb4208801b00fe) (w 0xb44089833b0a56 0x1d34620883f10c2 0x174c087802907be 0x249c49888c3004a))) (q (q (w 0x12e4007893d1ba2 0x2bac02081b5125a 0xd0c003800d0026 0x11d2014c93700c6) (w 0xa342b2856701be 0x1dc25c84f507ba 0x251c4a989431146 0x3c2e9861d1ba2)) (q (w 0x4c0da8aeb0082 0xe61808343000e 0x164423281a910a9 0x26e44c388b90122) (w 0x1b6430e88ed1342 0x6d45758041001e 0xd0c003800d0026 0x21a2007c0290072)))) (q (q (q (w 0xee04d8057027a 0x12e4620811910f1 0x4401d88a910b2 0x2bac0208039001e) (w 0xd0c0038013036a 0x36946df80290602 0x3400381170026 0x644218400f8026)) (q (w 0x9c01983af14ba 0x6743e38beb0c8a 0x3ac2e1857b0126 0x3c1a1800d0023) (w 0x340078015000e 0x13543ef4007800e 0x1c204400d800e 0x1c6e88afe801f))) (q (q (w 0x9e23281a88027 0x3232014c415080d 0x36fc55840339b7e 0x3c6e8801d0073) (w 0x1e1405d401d800e 0x29941dd83bd100a 0xc0439f80310ede 0xec4013884c8077)) (q (w 0x105432d84b90b22 0x13b455886d90dde 0x37ec00e8aeb0082 0x26641a1800f0026) (w 0x224003866311ba 0x266446e803b06ca 0x1b6437785d30cc6 0x37ec00e8aeb0082))))) (q (q (q (q (w 0x2ac41a1800f0026 0x4cc2c14027800e 0x17d45f080290cb6 0x13b4013898f0286) (w 0x1042e4857b1562 0x37ec180801d15d6 0xd0c003800f0026 0x15ec6e440279b7e)) (q (w 0x1c007801d0b92 0xd469f4027804e 0x9c6df8ab103aa 0x98a013c0070026) (w 0x1f043f0821500ea 0x1fec1c983ab017e 0x33c3318999131a 0xf04018836b06ce))) (q (q (w 0x1140bf40298602 0x310443740318396 0x72c01886630052 0x15c04d85f50cb6) (w 0x2bac0dc804109da 0x17241a18ab10f8e 0x9c273800f0ba6 0x1c57f8dfb0602)) (q (w 0x4d2013cdbf1ba2 0x24331898f1b7e 0xc66e88da50053 0x18a013c007004e) (w 0x8b201acdd10016 0xd0c54a8171065e 0x10201dc027000e 0xd0c5758a8d027e)))) (q (q (q (w 0x1260038dfa8087 0x13601d81b70b89 0x13e5f0860b1541 0x2d72028c00b04a1) (w 0x142029cdd10016 0x124c0d440519ba2 0x2d0c5f08c370e06 0x124c24f405781a2)) (q (w 0x33ec100806880b7 0x1af402b8663109a 0x9c003803b0b8a 0x103c33b805e80af) (w 0x272417987850ae6 0x2bac020810f17a2 0x266446e814b077e 0xd0c02b86630bea))) (q (q (w 0x1c01d85c50092 0x1c3088013003a 0x17e20e802c80af 0xe600380570071) (w 0x504413805b186d 0x15e35e80450b16 0x1d0c17f87710085 0x196c0998a03031e)) (q (w 0x22cc57580410092 0xec2e280391b7e 0xd0c013801d000e 0x15c00c88908087) (w 0x238402480430a7e 0x2bac02089ad1336 0x22cc6e8894d131e 0xec2e280391b7e))))))))) (q (q (q (q (q (q (q (w 0xd0c013801d000e 0x2e0402782ac8033 0x4ec3748a8d071a 0x37446df80191bde) (w 0xec2e280270d7a 0x184200cc007003a 0x1440038bc709a2 0x1c1a180530116)) (q (w 0x22e201cc00f1ba2 0xa401c403b9b7e 0x2f5a01cc0071ba2 0xb435f8585099a) (w 0x6400384e6805b 0x27a404080828087 0xb44e48a41109a 0x1e143c5815702b6))) (q (q (w 0x37446b28277011a 0x266400c80cf0782 0x198c5758041021e 0xe4009800f0086) (w 0xd0c00380270092 0x27241cb8bd0805b 0xf4c3c280810836 0x2afc4268d6b1466)) (q (w 0xd941b5863f00be 0x3744291851f005a 0x43c4cc80cf0782 0x10c3318aeb0082) (w 0x12401c8013001e 0x13e1a18007004e 0x1461e0806f1ac9 0x28cc237806108bd)))) (q (q (q (w 0xd9402f8abf109a 0x15e4cc83c100a2 0x148c02783670059 0x43c0678dd100ae) (w 0x10c3318aeb0082 0x12401c8013001e 0xb61a18007004e 0x28f44e48a4f1c35)) (q (w 0x1c1a18dd10a62 0x14201cc6630782 0xb418c886f06da 0x10400c810f0072) (w 0x3c021866315d6 0xd0c00380490026 0x646df8cc48033 0x6600780270cc6))) (q (q (w 0x72c0a08ad10fc9 0x1584050402d808a 0xb432d81331406 0x3c1a18aeb0082) (w 0x4c02480430782 0x9440038019135a 0xa40038d3f0032 0x72007c0071ba2)) (q (w 0x3c0138007009a 0x1d045b580028033 0x139c62085f5175e 0x1502001c409004a) (w 0x3c00e8409004a 0x91c0464025800e 0x1042768003004a 0x3744558840915d6))))) (q (q (q (q (w 0x4c00780490686 0x36fc00e80070032 0x8a2001c0070062 0x4e419686e308aa) (w 0x15cc278815313ba 0x299c3c481110ab6 0x226c0fc82ef0646 0x2fc0838879077e)) (q (w 0xc0e587c70fa6 0xe1c4568899191a 0x1c2e48aeb0082 0x374400588b700a6) (w 0x2ba007c343006a 0xaec63d87ef0b52 0x1041c38c8d0006 0x22dc029800715d6))) (q (q (w 0x3c1a18dd10016 0x37440058007187e 0x3c454861310f2 0x2bac02084b51212) (w 0x2c1a188ab187e 0xd400380031ba2 0x89c61f400f9b7e 0x2c00780070027)) (q (w 0x2f92007cdbf1ba2 0xaec6778ccd03a6 0xc7435c40198686 0x15cc25583e9043e) (w 0x16c42da855b09e2 0x299c3c586a71482 0x6443c83bf1136 0x30fc25a8387106e)))) (q (q (q (w 0x22ac64688b7115a 0x1bbc00383431142 0xc0298dd10016 0x374400b8dbf001e) (w 0x2c009400f8006 0x36fc003800f1ba2 0x3c0028002801f 0x4e6df8c3e801f)) (q (w 0x660038dd10016 0xecc0e5800d0a31 0x27d441980411a9e 0x1e1407e8c3f0a42) (w 0xd0c6b285c11b7e 0x37446d9800f1a16 0x360038ae30602 0x59c1a980b90081))) (q (q (w 0x1e140af8a651a9e 0xf041a18d6b00ce 0x1fc098401d8602 0x15402e877f02b6) (w 0x178456a804a804b 0x946b5801d0f0a 0x266446e89a3109a 0x2ab200ec3650602)) (q (w 0x189c1cf89f5104a 0x143a012c3010c3e 0x24e40a28075037e 0x8c4028a730faa) (w 0x27243a380010036 0x117c11b87410e86 0x1c5438e87550f62 0x9c4164854a8003)))))) (q (q (q (q (q (w 0xd1c000401b8782 0x1fc5c440018602 0x8e08580950166 0x8c1a98a7d08bd) (w 0x9400d87150002 0x199c46c89971096 0xd9418083c1003a 0x34009836b06ce)) (q (w 0x2b8c00c8003096a 0x3c6858dd11b66 0x60038285000e 0x241428667161d) (w 0x60038dd10002 0x20942db855b0ea5 0x2641989f50f0a 0x640c58d4f0026))) (q (q (w 0x37446d9800f1a16 0x40038ae30602 0x60008da50006 0xd0c0a881d11735) (w 0x42e2800f0006 0x23aa006c019000e 0xa2c166875d00fe 0x57c17c83a304ea)) (q (w 0x353c51e80991066 0x19ac4cc884d001a 0x2b8c0078d0b0782 0x12d40008dd11b66) (w 0x6e00180070032 0x20cc6b2834513a9 0x118404c87870e82 0x346a789ed0ac2)))) (q (q (q (w 0x342c1e0801b0cce 0x1c6d98ae3001e 0xb4a006c0191ba2 0x6e2db8e0b11ea) (w 0x315c43788cd19aa 0x233400d8d1a803b 0xbdc00e866710da 0x353c0af800907aa)) (q (w 0x34142818b18ae 0x2b8c0078d0b0782 0xc6e880071b66 0x1c00980010032) (w 0x3b42de82848003 0x1c25a80010382 0x9ac2f740018006 0x277457a8231156a))) (q (q (w 0x35943c2878914ca 0x17246e8800b0002 0x2c1a18033000e 0x2c007803b1ba2) (w 0x5c01a80531ba2 0xea004cdd10006 0x366e8800b001e 0x14742198ddf0941)) (q (w 0x121422a855b010e 0x2bac2da85b10082 0x290445488790dc6 0x1e2c175832513ba) (w 0x22ac6b283870f12 0xd0c64688b7115a 0x246e8800b0002 0x14c01a800d0782))))) (q (q (q (q (w 0x374400180171b7e 0x2ff42fb81768013 0x2bac24f843303da 0x228471e84a10b7a) (w 0x2c000800f000e 0x3600180091ba2 0x10443c80710145 0x2a1c219844102aa)) (q (w 0x9544fa8a7914a2 0x2143c287871152 0x228c45888b91aca 0x3c1a18c8d116e) (w 0x374400580030002 0x36fc00680070012 0x346d28008801b 0x2ff4017849e8013))) (q (q (w 0x172459a8605173a 0xc00780010012 0x2400a8343000e 0x227a000c0010006) (w 0x374400580011b2e 0x42d640039b7e 0x35ac49240079b2e 0x1f8443f878d0b16)) (q (w 0x20f427982d1096e 0x156c0b9807d01a2 0x247c23981090a0a 0x5ac1f7400999ae) (w 0x33c2006c38d1c66 0x164c4288da710e6 0x1bac3738b7b001a 0x6545a184310d92)))) (q (q (q (w 0x38cc2c9400f913e 0x30242bd8da717c2 0x35cc54f85928027 0x294c0f8855b03d6) (w 0x227c4868dd1121e 0x2bac02089150972 0x20f42568c490002 0x10425c800f0186)) (q (w 0x247c33189170dca 0x24575891519ae 0x3744487890d113e 0x3e0008003000e) (w 0x1ef2006c00d0041 0x4c40282030b7e 0x1d04291851f0902 0x19ec0c68e490186))) (q (q (w 0x3c03e80d11426 0x246436c86ef001a 0x10425c86e5122e 0x2bac48a866319ae) (w 0x243c486889f0012 0x247c00380031ba2 0x3ec6b5400d8002 0x24941e08561149e)) (q (w 0x227c0048915001a 0x243c486891f122e 0x365c00380011ba2 0x466b40099b7e) (w 0xc00380090022 0xe00080c51b2e 0x374444f801f0015 0x260008003000e))))))) (q (q (q (q (w 0x15ac3e78a5105d9 0x245400489250b3e 0x227c0a3800b04b6 0x21fc4868dd1121e) (w 0x1c575829503b2 0x335c6df80010006 0x40628d970002 0x146426588c08007)) (q (w 0x245402c80fd0766 0x2940cb40078056 0x245437284b90ac2 0xf04003829500ca) (w 0x2fac487890d124a 0x1412f84310b8e 0x374400580470002 0xf6431d40078006))) (q (q (w 0x1c03e82c11272 0x1449283c10b8e 0x2434001889f0016 0x448b8dd1121e) (w 0x2a412c80b0800f 0x1c01f803d122a 0x2494486890f122e 0x227c0058047000a)) (q (w 0x1e00080031ba2 0xdc2c9854d0b45 0x16dc62b80050332 0x12d402385bd040e) (w 0xc6e8889f0016 0x26000800703b2 0x171c466806b0b25 0x315c2de82070012)))) (q (q (w 0x2c25a800703b2 0x40018dd1113e 0x1403d40079b7e 0x37444878003000b) (w 0x1e0038001121a 0x1c004c00b0b5d 0x612003c0011ba2 0x22003c0070002)) (q (w 0x37444878003000a 0x365c0038001121a 0x5e18001018a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1873 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h95 h97 h103 h104 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R u1 Z9 1),(R u1 Z9 1)⟩,Z821,(R u95 Z1600 95),Z2668⟩,⟨⟨Z305,Z3945,Z305,Z305⟩,Z1069,(R u34 Z1910 34),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z518,(R Z4028 u23 23),Z518,Z518⟩,Z1248,(R u98 Z2163 98),Z3223⟩,⟨⟨Z665,Z4129,Z665,Z665⟩,Z1424,Z2359,Z3596⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1668 1) 34),(R u55 Z2703 55)⟩,⟨⟨Z356,Z3965,Z356,Z356⟩,(R u82 Z1108 82),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z554,Z4047,Z554,Z554⟩,(R u18 Z1293 18),Z2226,Z3335⟩,⟨⟨Z719,Z4151,Z719,Z719⟩,(R (R Z1470 u31 31) u61 61),Z2379,Z3649⟩⟩,⟨⟨⟨Z187,Z3903,Z187,Z187⟩,Z962,(R u103 Z1789 103),Z2762⟩,⟨⟨(R u1 Z408 1),Z3984,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u95 Z1169 95),Z2086,Z2995⟩,⟨⟨(R Z614 u108 108),Z4068,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1337,Z2283,Z3462⟩,⟨Z777,Z1504,Z2511,Z3724⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3924,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1000 82),(R u98 Z1841 98),(R Z2805 u114 114)⟩,⟨⟨(R u65 Z450 65),Z4009,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1217,(R Z2115 u97 97),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z637,Z4097,Z637,Z637⟩,(R u95 Z1384 95),Z2332,Z3525⟩,⟨Z793,Z1541,(R u55 Z2607 55),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,Z827,(R Z1627 u31 31),Z2680⟩,⟨⟨Z332,Z3951,Z332,Z332⟩,Z1076,(R u34 Z1918 34),Z2912⟩,⟨⟨Z525,(R Z4032 u23 23),Z525,Z525⟩,Z1265,Z2185,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z685,Z4133,Z685,Z685⟩,Z1432,Z2364,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z906 82),(R u34 (R Z1729 u2 2) 34),(R u55 Z2716 55)⟩,⟨⟨Z372,Z3971,Z372,Z372⟩,(R u82 Z1115 82),Z2028,Z2966⟩,⟨⟨Z559,Z4051,Z559,Z559⟩,(R u18 Z1305 18),Z2231,Z3384⟩,⟨⟨Z723,Z4156,Z723,Z723⟩,(R u95 Z1475 95),Z2446,Z3665⟩⟩,⟨⟨⟨Z194,Z3909,Z194,Z194⟩,Z970,(R Z1796 u97 97),Z2776⟩,⟨⟨(R u1 Z421 1),Z3988,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1196,Z2093,Z3003⟩,⟨⟨Z618,Z4073,Z618,Z618⟩,Z1355,(R (R Z2302 u47 47) u61 61),Z3488⟩,⟨Z781,Z1510,(R (R Z2539 u97 97) u114 114),Z3737⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3930,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1011 82),(R Z1875 u39 39),(R u55 (R (R Z2829 u23 23) u39 39) 55)⟩,⟨⟨Z472,Z4013,Z472,Z472⟩,Z1224,(R u34 Z2125 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z648,Z4115,Z648,Z648⟩,Z1398,Z2338,Z3559⟩,⟨Z797,Z1547,Z2630,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3849,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1631 u31 31) u64 64),Z2691⟩,⟨⟨(R u103 Z341 103),Z3957,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u18 Z1083 18),(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z532,Z4036,Z532,Z532⟩,Z1277,(R (R Z2196 u47 47) u59 59),Z3319⟩,⟨⟨Z701,Z4138,Z701,Z701⟩,Z1438,Z2369,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,Z917,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2745⟩,⟨⟨Z387,Z3976,Z387,Z387⟩,Z1126,Z2064,Z2972⟩,⟨⟨Z575,Z4057,Z575,Z575⟩,(R u82 Z1322 82),Z2236,Z3432⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4160,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R u95 Z1485 95),(R (R Z2458 u47 47) u64 64),Z3697⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3915,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z981 18),(R u34 Z1802 34),Z2787⟩,⟨⟨(R u65 Z434 65),Z3997,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1202,Z2100,(R Z3013 u114 114)⟩,⟨⟨Z625,Z4077,Z625,Z625⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3495⟩,⟨Z785,Z1516,(R u34 (R u18 Z2561 18) 34),Z3745⟩⟩,⟨⟨⟨Z262,Z3936,Z262,Z262⟩,Z1032,Z1886,(R u55 Z2863 55)⟩,⟨⟨Z488,(R Z4017 u23 23),Z488,Z488⟩,Z1228,(R u34 Z2134 34),Z3196⟩,⟨⟨Z653,Z4120,Z653,Z653⟩,Z1403,Z2343,Z3575⟩,⟨Z813,(R u127 (R u95 Z1588 95) 127),(R Z2643 u119 119),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3860,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z864 65) 82),(R u95 Z1640 95),(R Z2697 u114 114)⟩,⟨⟨(R u103 Z346 103),Z3961,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u18 Z1094 18),(R u98 Z1950 98),Z2947⟩,⟨⟨Z545,Z4042,Z545,Z545⟩,Z1286,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3325⟩,⟨⟨Z714,Z4143,Z714,Z714⟩,Z1447,Z2375,Z3639⟩⟩,⟨⟨⟨Z139,Z3899,Z139,Z139⟩,Z950,(R u103 Z1777 103),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z403 u104 104),Z3980,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u95 Z1160 95),Z2076,Z2990⟩,⟨⟨Z605,Z4062,Z605,Z605⟩,(R u82 Z1329 82),Z2242,Z3452⟩,⟨⟨(R u95 Z758 95),Z4164,(R u95 Z758 95),(R u95 Z758 95)⟩,Z1500,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3718⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3919,(R u1 Z213 1),(R u1 Z213 1)⟩,Z995,(R u34 Z1813 34),Z2794⟩,⟨⟨(R u65 Z443 65),Z4005,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1212,Z2109,Z3071⟩,⟨⟨Z631,Z4085,Z631,Z631⟩,(R u95 Z1372 95),(R (R Z2328 u111 111) u125 125),Z3505⟩,⟨Z789,Z1536,(R u55 Z2600 55),Z3760⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3940,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1058,Z1898,(R Z2885 u64 64)⟩,⟨⟨Z504,(R Z4023 u23 23),Z504,Z504⟩,Z1236,(R u98 Z2151 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z658,Z4124,Z658,Z658⟩,Z1412,Z2354,Z3589⟩,⟨Z817,(R u127 (R u95 Z1595 95) 127),Z2652,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3833,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z822,Z1606,Z2670⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z3946,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1070,(R u34 Z1911 34),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z519,(R Z4029 u23 23),Z519,Z519⟩,Z1251,(R Z2166 u108 108),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z666,Z4130,Z666,Z666⟩,Z1427,Z2361,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z901 82),(R u34 (R u1 Z1669 1) 34),(R u55 Z2704 55)⟩,⟨⟨Z360,Z3966,Z360,Z360⟩,(R u82 Z1109 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z556,Z4048,Z556,Z556⟩,(R u18 Z1297 18),Z2228,Z3337⟩,⟨⟨Z720,Z4153,Z720,Z720⟩,(R (R Z1471 u31 31) u61 61),Z2380,Z3651⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3904,(R Z188 u66 66),(R Z188 u66 66)⟩,Z963,(R u103 Z1790 103),Z2767⟩,⟨⟨(R u1 Z411 1),Z3985,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u95 Z1172 95),Z2088,Z2997⟩,⟨⟨(R Z615 u108 108),Z4069,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1341,(R (R Z2297 u47 47) u61 61),Z3463⟩,⟨Z778,Z1507,Z2525,Z3730⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3925,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1007 82),(R (R Z1850 u104 104) u108 108),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u65 Z452 65),Z4010,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1218,Z2117,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z638,Z4099,Z638,Z638⟩,(R Z1391 u123 123),Z2333,Z3546⟩,⟨Z794,Z1542,(R u55 Z2613 55),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,Z828,(R (R Z1628 u31 31) u64 64),Z2681⟩,⟨⟨(R u103 Z333 103),Z3952,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u18 Z1077 18),(R u34 Z1922 34),Z2921⟩,⟨⟨Z529,(R Z4033 u23 23),Z529,Z529⟩,Z1268,(R (R Z2191 u47 47) u59 59),(R Z3229 u128 128)⟩,⟨⟨Z693,Z4135,Z693,Z693⟩,Z1433,Z2365,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z907 82),(R u98 Z1735 98),Z2732⟩,⟨⟨Z380,Z3972,Z380,Z380⟩,(R u82 Z1119 82),Z2029,Z2968⟩,⟨⟨Z564,Z4054,Z564,Z564⟩,(R u18 Z1306 18),Z2232,Z3385⟩,⟨⟨Z724,Z4157,Z724,Z724⟩,(R u95 Z1476 95),Z2448,Z3670⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3912,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z971 18),Z1799,Z2781⟩,⟨⟨(R u1 Z423 1),Z3991,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1197,Z2094,Z3004⟩,⟨⟨Z621,Z4074,Z621,Z621⟩,(R Z1362 u31 31),Z2307,Z3489⟩,⟨Z782,Z1513,(R u34 (R u18 Z2551 18) 34),Z3738⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3931,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1012 82),(R u103 Z1880 103),Z2859⟩,⟨⟨(R Z483 u2 2),Z4014,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1225,(R u34 Z2128 34),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z650,Z4116,Z650,Z650⟩,Z1399,Z2339,Z3560⟩,⟨Z807,Z1548,Z2636,Z3774⟩⟩⟩,⟨⟨⟨⟨Z88,Z3854,Z88,Z88⟩,(R u18 (R u1 Z840 1) 18),(R u95 Z1634 95),Z2692⟩,⟨⟨(R u103 Z342 103),Z3958,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u18 Z1087 18),(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z539,Z4039,Z539,Z539⟩,Z1280,Z2211,Z3321⟩,⟨⟨Z702,Z4139,Z702,Z702⟩,Z1439,Z2370,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,Z926,Z1746,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z393,Z3977,Z393,Z393⟩,Z1156,Z2065,Z2977⟩,⟨⟨Z587,Z4059,Z587,Z587⟩,(R u82 Z1323 82),Z2239,Z3434⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4161,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R u95 Z1487 95),(R (R Z2459 u47 47) u64 64),Z3704⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3916,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z982 18),(R u34 Z1810 34),Z2788⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1205 u23 23),Z2102,(R Z3015 u114 114)⟩,⟨⟨Z626,Z4078,Z626,Z626⟩,(R (R Z1367 u31 31) u59 59),(R Z2324 u111 111),Z3496⟩,⟨Z786,Z1530,Z2594,Z3756⟩⟩,⟨⟨⟨Z275,Z3937,Z275,Z275⟩,Z1043,(R u103 Z1892 103),(R u55 Z2865 55)⟩,⟨⟨Z489,(R Z4018 u23 23),Z489,Z489⟩,Z1229,(R u34 Z2135 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z654,Z4121,Z654,Z654⟩,Z1404,Z2344,Z3578⟩,⟨Z814,(R u127 (R u95 Z1589 95) 127),(R (R Z2645 u119 119) u123 123),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z866 65) 82),(R Z1658 u128 128),(R Z2699 u114 114)⟩,⟨⟨Z347,Z3962,Z347,Z347⟩,(R u18 Z1095 18),(R u103 Z1997 103),Z2948⟩,⟨⟨Z547,Z4044,Z547,Z547⟩,Z1287,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3327⟩,⟨⟨Z715,Z4145,Z715,Z715⟩,Z1452,Z2376,Z3641⟩⟩,⟨⟨⟨Z172,(R Z3900 u23 23),Z172,Z172⟩,Z952,(R u103 Z1778 103),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R Z404 u104 104),(R Z3981 u23 23),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1161,Z2077,Z2991⟩,⟨⟨Z608,Z4063,Z608,Z608⟩,(R u82 Z1331 82),Z2243,Z3456⟩,⟨⟨(R u95 Z764 95),Z4165,(R u95 Z764 95),(R u95 Z764 95)⟩,Z1501,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3719⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3921,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z997 82),(R u34 Z1815 34),Z2795⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1214,(R Z2111 u97 97),Z3087⟩,⟨⟨Z632,Z4091,Z632,Z632⟩,(R u95 Z1378 95),Z2329,Z3510⟩,⟨Z790,Z1538,(R u55 Z2601 55),Z3761⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3942,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1059,(R Z1903 u97 97),Z2898⟩,⟨⟨(R Z510 u66 66),(R Z4024 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1239,(R u98 Z2152 98),Z3220⟩,⟨⟨Z659,Z4125,Z659,Z659⟩,Z1413,Z2356,Z3591⟩,⟨Z818,(R u127 (R u95 Z1597 95) 127),Z2655,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,Z823,Z1617,Z2678⟩,⟨⟨Z328,Z3947,Z328,Z328⟩,Z1072,(R u34 Z1916 34),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z522,(R Z4030 u23 23),Z522,Z522⟩,Z1259,Z2170,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z670,Z4131,Z670,Z670⟩,Z1429,Z2362,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z902 82),(R u34 Z1719 34),Z2710⟩,⟨⟨Z363,Z3967,Z363,Z363⟩,(R u82 Z1113 82),Z2025,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z557,Z4049,Z557,Z557⟩,(R u18 Z1302 18),Z2229,Z3339⟩,⟨⟨Z721,Z4154,Z721,Z721⟩,(R (R Z1473 u31 31) u61 61),Z2381,Z3661⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3907,(R Z190 u66 66),(R Z190 u66 66)⟩,Z964,(R u103 Z1791 103),Z2768⟩,⟨⟨(R u1 Z414 1),Z3986,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1178 u119 119),Z2089,Z2998⟩,⟨⟨(R Z616 u108 108),Z4070,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1344,(R (R Z2299 u47 47) u61 61),Z3465⟩,⟨Z779,Z1508,(R (R Z2537 u97 97) u114 114),Z3733⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3926,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1008 82),Z1852,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,Z1222,(R u34 Z2119 34),Z3112⟩,⟨⟨Z645,Z4101,Z645,Z645⟩,Z1394,Z2335,Z3547⟩,⟨Z795,Z1545,Z2623,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z833 1) 18),(R (R Z1629 u31 31) u64 64),Z2682⟩,⟨⟨(R u103 Z335 103),Z3955,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u18 Z1081 18),(R u34 Z1924 34),Z2922⟩,⟨⟨Z530,Z4034,Z530,Z530⟩,Z1271,(R (R Z2193 u47 47) u59 59),Z3317⟩,⟨⟨Z694,Z4136,Z694,Z694⟩,Z1436,Z2367,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z910 82),(R u98 Z1736 98),Z2733⟩,⟨⟨Z382,Z3973,Z382,Z382⟩,(R u82 Z1120 82),Z2031,Z2969⟩,⟨⟨Z565,Z4055,Z565,Z565⟩,(R u82 Z1316 82),Z2233,Z3412⟩,⟨⟨Z725,Z4158,Z725,Z725⟩,Z1478,Z2453,Z3671⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3913,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z972 18),(R u34 Z1800 34),Z2782⟩,⟨⟨(R u1 Z424 1),Z3995,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1199,Z2096,Z3007⟩,⟨⟨Z622,Z4075,Z622,Z622⟩,(R (R Z1363 u31 31) u59 59),Z2309,Z3491⟩,⟨Z783,Z1514,(R u34 (R u18 Z2557 18) 34),Z3739⟩⟩,⟨⟨⟨Z244,Z3934,Z244,Z244⟩,Z1021,(R u103 Z1881 103),(R u55 Z2860 55)⟩,⟨⟨(R Z484 u2 2),Z4015,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1226,(R u34 Z2131 34),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z651,Z4118,Z651,Z651⟩,Z1400,Z2341,Z3572⟩,⟨Z810,(R u127 (R u95 Z1583 95) 127),(R (R Z2641 u119 119) u123 123),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z859 65) 82),(R u95 Z1637 95),Z2693⟩,⟨⟨(R u103 Z344 103),Z3959,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u18 Z1088 18),(R u98 Z1938 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z542,Z4040,Z542,Z542⟩,Z1282,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3323⟩,⟨⟨Z703,Z4140,Z703,Z703⟩,Z1440,Z2371,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,Z937,Z1766,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z400,Z3978,Z400,Z400⟩,(R u95 Z1157 95),Z2067,Z2978⟩,⟨⟨Z588,Z4060,Z588,Z588⟩,(R u82 Z1325 82),Z2240,Z3437⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4162,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1490,(R (R Z2460 u47 47) u64 64),Z3706⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3917,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z983 18),(R u34 Z1811 34),Z2789⟩,⟨⟨(R u65 Z440 65),Z3999,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1210,Z2103,(R Z3016 u114 114)⟩,⟨⟨Z628,Z4081,Z628,Z628⟩,(R u95 Z1368 95),(R (R Z2325 u111 111) u125 125),Z3498⟩,⟨Z787,Z1533,(R u55 Z2595 55),Z3758⟩⟩,⟨⟨⟨Z287,Z3938,Z287,Z287⟩,(R Z1046 u23 23),(R u103 Z1893 103),(R u55 Z2866 55)⟩,⟨⟨Z497,(R Z4019 u23 23),Z497,Z497⟩,Z1234,(R u34 Z2137 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z656,Z4122,Z656,Z656⟩,Z1406,Z2345,Z3579⟩,⟨Z815,(R u127 (R u95 Z1592 95) 127),(R (R Z2646 u119 119) u123 123),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z890 18),(R u34 (R u1 Z1663 1) 34),Z2700⟩,⟨⟨Z353,(R Z3963 u23 23),Z353,Z353⟩,(R u82 Z1103 82),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z2958⟩,⟨⟨Z548,Z4045,Z548,Z548⟩,Z1288,(R (R Z2222 u111 111) u123 123),Z3328⟩,⟨⟨Z716,Z4147,Z716,Z716⟩,Z1453,Z2377,Z3642⟩⟩,⟨⟨⟨Z184,Z3901,Z184,Z184⟩,Z953,(R u103 Z1779 103),Z2753⟩,⟨⟨(R Z405 u104 104),(R Z3982 u23 23),(R Z405 u104 104),(R Z405 u104 104)⟩,(R u95 Z1163 95),Z2080,Z2992⟩,⟨⟨Z612,Z4064,Z612,Z612⟩,(R u82 Z1332 82),Z2247,Z3458⟩,⟨⟨(R u95 Z767 95),Z4166,(R u95 Z767 95),(R u95 Z767 95)⟩,Z1502,(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3721⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3922 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z998 82),(R u98 Z1828 98),(R Z2802 u114 114)⟩,⟨⟨(R u65 Z447 65),Z4007,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1215,(R Z2112 u97 97),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z633,Z4093,Z633,Z633⟩,(R u95 Z1379 95),Z2330,Z3521⟩,⟨Z791,Z1539,Z2604,Z3762⟩⟩,⟨⟨⟨Z300,(R Z3943 u23 23),Z300,Z300⟩,Z1064,Z1905,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z512,(R Z4025 u23 23),Z512,Z512⟩,Z1242,(R u98 Z2160 98),Z3221⟩,⟨⟨Z663,Z4127,Z663,Z663⟩,Z1420,Z2357,Z3593⟩,⟨Z819,(R u127 (R u95 Z1598 95) 127),Z2656,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,Z824,Z1620,Z2679⟩,⟨⟨(R u103 Z330 103),Z3950,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1074,(R u34 Z1917 34),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z524,(R Z4031 u23 23),Z524,Z524⟩,Z1260,Z2174,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z671,Z4132,Z671,Z671⟩,Z1430,Z2363,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z903 82),(R u34 Z1720 34),(R u55 Z2713 55)⟩,⟨⟨Z366,Z3970,Z366,Z366⟩,(R u82 Z1114 82),Z2026,Z2965⟩,⟨⟨Z558,Z4050,Z558,Z558⟩,(R u18 Z1303 18),Z2230,Z3341⟩,⟨⟨Z722,Z4155,Z722,Z722⟩,(R u95 Z1474 95),Z2435,Z3663⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3908,(R Z191 u66 66),(R Z191 u66 66)⟩,Z967,Z1792,Z2773⟩,⟨⟨(R u1 Z417 1),Z3987,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,Z2091,Z3001⟩,⟨⟨(R Z617 u108 108),Z4071,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1349,(R (R Z2300 u47 47) u61 61),Z3467⟩,⟨Z780,Z1509,(R (R Z2538 u97 97) u114 114),Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3929,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1009 82),(R Z1873 u39 39),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z460,Z4012,Z460,Z460⟩,Z1223,(R u34 Z2122 34),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z646,Z4114,Z646,Z646⟩,Z1395,Z2337,Z3553⟩,⟨Z796,Z1546,Z2624,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3848,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z836 1) 18),(R (R Z1630 u31 31) u64 64),Z2690⟩,⟨⟨(R u103 Z336 103),Z3956,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u18 Z1082 18),Z1929,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z531,Z4035,Z531,Z531⟩,Z1274,(R (R Z2195 u47 47) u59 59),Z3318⟩,⟨⟨Z695,Z4137,Z695,Z695⟩,Z1437,Z2368,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1739 98),Z2736⟩,⟨⟨Z384,Z3975,Z384,Z384⟩,(R u82 Z1121 82),(R Z2034 u39 39),Z2971⟩,⟨⟨Z571,Z4056,Z571,Z571⟩,(R u82 Z1319 82),Z2235,Z3417⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4159,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R u95 Z1484 95),(R (R Z2456 u47 47) u64 64),Z3690⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3914,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z974 18),(R u34 Z1801 34),Z2783⟩,⟨⟨(R u1 Z426 1),Z3996,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1200,Z2097,Z3010⟩,⟨⟨Z624,Z4076,Z624,Z624⟩,(R (R Z1364 u31 31) u59 59),Z2320,Z3493⟩,⟨Z784,Z1515,(R u34 (R u18 Z2560 18) 34),Z3741⟩⟩,⟨⟨⟨Z247,Z3935,Z247,Z247⟩,Z1023,(R u103 Z1882 103),(R u55 Z2862 55)⟩,⟨⟨Z486,Z4016,Z486,Z486⟩,Z1227,(R u34 Z2132 34),Z3177⟩,⟨⟨Z652,Z4119,Z652,Z652⟩,Z1401,Z2342,Z3574⟩,⟨Z812,(R u127 (R u95 Z1586 95) 127),(R (R Z2642 u119 119) u123 123),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z862 65) 82),(R u95 Z1638 95),(R Z2696 u114 114)⟩,⟨⟨(R u103 Z345 103),Z3960,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u18 Z1089 18),(R u98 Z1948 98),Z2946⟩,⟨⟨Z543,Z4041,Z543,Z543⟩,Z1283,(R (R Z2218 u108 108) u111 111),Z3324⟩,⟨⟨Z713,Z4141,Z713,Z713⟩,Z1441,Z2374,Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3897,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z940 u23 23),(R Z1769 u39 39),(R Z2749 u119 119)⟩,⟨⟨(R Z401 u104 104),Z3979,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1158,Z2070,Z2989⟩,⟨⟨Z590,Z4061,Z590,Z590⟩,(R u82 Z1328 82),Z2241,Z3439⟩,⟨⟨(R u95 Z756 95),Z4163,(R u95 Z756 95),(R u95 Z756 95)⟩,(R Z1498 u125 125),(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3716⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3918,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z985 18),(R u34 Z1812 34),Z2793⟩,⟨⟨(R u65 Z441 65),Z4000,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1211,Z2106,(R Z3017 u114 114)⟩,⟨⟨Z630,Z4083,Z630,Z630⟩,Z1370,(R (R Z2326 u111 111) u125 125),Z3500⟩,⟨Z788,Z1535,Z2598,Z3759⟩⟩,⟨⟨⟨Z288,Z3939,Z288,Z288⟩,Z1053,(R u103 Z1894 103),(R u55 Z2869 55)⟩,⟨⟨Z498,(R Z4020 u23 23),Z498,Z498⟩,Z1235,(R u98 Z2148 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z657,Z4123,Z657,Z657⟩,Z1407,Z2351,Z3582⟩,⟨Z816,(R u127 (R u95 Z1594 95) 127),Z2647,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z894 18),(R u34 (R u1 Z1666 1) 34),(R u55 Z2701 55)⟩,⟨⟨Z354,Z3964,Z354,Z354⟩,(R u82 Z1107 82),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z551,Z4046,Z551,Z551⟩,(R u18 Z1290 18),Z2224,Z3333⟩,⟨⟨Z718,Z4149,Z718,Z718⟩,(R (R Z1469 u31 31) u61 61),Z2378,Z3644⟩⟩,⟨⟨⟨Z185,Z3902,Z185,Z185⟩,Z961,Z1780,Z2755⟩,⟨⟨Z406,Z3983,Z406,Z406⟩,(R u95 Z1166 95),Z2083,Z2994⟩,⟨⟨(R Z613 u108 108),Z4065,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u82 Z1334 82),Z2276,Z3460⟩,⟨⟨(R Z772 u111 111),Z4167,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1503,Z2488,Z3722⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3923,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z999 82),(R u98 Z1829 98),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1216,(R Z2114 u97 97),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z634,Z4095,Z634,Z634⟩,Z1381,Z2331,Z3524⟩,⟨Z792,Z1540,(R u55 Z2606 55),Z3763⟩⟩,⟨⟨⟨Z302,Z3944,Z302,Z302⟩,Z1065,(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z513,(R Z4026 u23 23),Z513,Z513⟩,Z1247,(R u98 Z2161 98),Z3222⟩,⟨⟨Z664,Z4128,Z664,Z664⟩,Z1423,Z2358,Z3595⟩,⟨Z820,(R u127 (R u95 Z1599 95) 127),Z2664,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
