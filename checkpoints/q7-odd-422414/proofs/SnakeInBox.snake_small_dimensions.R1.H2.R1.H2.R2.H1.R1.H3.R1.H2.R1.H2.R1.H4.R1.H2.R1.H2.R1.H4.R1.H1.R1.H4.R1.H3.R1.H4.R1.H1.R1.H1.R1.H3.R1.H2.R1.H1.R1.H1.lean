import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2572373 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136351656640566) (lf 90119) (lf 90119)) (lf 15637749927) (lf 8781587041621250719886) (lf 13724936103172250435636)) (node (lf 96217938911367) (lf 11216124826914795126824) (lf 118211661586583) (lf 3326229)) (node (lf 7896026205551422750854) (lf 35737953542169) (lf 1135028616763703500) (lf 3342663)) (node (lf 990879889489035404) (lf 7047159881) (lf 1941613) (lf 3506557))) (node (node (node (lf 79187223900077411688054791) (lf 133053792796736) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 129204227498123) (lf 1728595) (lf 942167)) (node (lf 5570453523) (lf 11289920813158069854226) (lf 8120901657) (lf 3178789)) (node (lf 972861642219094152) (lf 102816283967642) (lf 193519952724000) (lf 3490139)) (node (lf 1318945) (lf 58829174300683) (lf 139104127393965) (lf 2031736))) (node (node (node (lf 1812062219) (lf 128657491050586) (lf 1812062219) (lf 1812062219)) (lf 7315365933) (lf 5973385299) (lf 16712106200)) (node (lf 954862087519248530) (lf 4094074931) (lf 1558296054712582170) (lf 3457327)) (node (lf 87421711769739) (lf 35738221944865) (lf 16040648871) (lf 3359083)) (node (lf 105563922088092) (lf 1053962173263995018) (lf 1657386792527921232) (lf 102265050841116))) (node (node (lf 112710479093899) (lf 1360113478899384334) (lf 16443416725) (lf 3162371)) (node (lf 100615985504407) (lf 3691405351) (lf 6241869909) (lf 3350935)) (node (lf 8043492070650799079562) (lf 1468220762355195910) (lf 136904835670185) (lf 3277173)) (node (lf 12282306727) (lf 15906611405) (lf 13651113095330339110962) (lf 128653464518686)))) (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 1044931881915957384) (lf 1712209) (lf 139104664576213)) (node (lf 783713206178758790) (lf 106114751783081) (lf 972895731106496662) (lf 3490073)) (node (lf 48932092846101) (lf 94300641405253634983526424) (lf 1135028616360984732) (lf 3359055)) (node (lf 1288047087694594062) (lf 14564335817) (lf 68726792478765) (lf 1277980))) (node (node (node (lf 10134610055) (lf 119860592590926) (lf 10134610055) (lf 10134610055)) (lf 129205167022219) (lf 120410953392339) (lf 2039929)) (node (lf 10403111059) (lf 102816485367955) (lf 119311441666201) (lf 3309861)) (node (lf 32437673631771) (lf 35738222026781) (lf 23757471843) (lf 3408225)) (node (lf 35736342749209) (lf 120410416455883) (lf 1135039063399170220) (lf 100065759117336))) (node (node (node (lf 9597722763) (lf 138553095848026) (lf 9597722763) (lf 9597722763)) (lf 15906218155) (lf 5973385237) (lf 1711436585663037532)) (node (lf 30238650343447) (lf 7852204085) (lf 122610379350171) (lf 3326257)) (node (lf 120407060603027) (lf 1441187618644951072) (lf 130857454583974) (lf 3539307)) (node (lf 434221) (lf 6241755211) (lf 13577312604388730732592) (lf 119857237147676))) (node (node (lf 112161729912970) (lf 97318524477583) (lf 5973401623) (lf 3260675)) (node (lf 118209782161559) (lf 100617327796375) (lf 68725718605853) (lf 3506497)) (node (lf 8043618172539877081226) (lf 14430101703) (lf 1630362445917470794) (lf 3211639)) (node (lf 11745419399) (lf 1695823) (lf 133605898215603) (lf 138549069316126)))) (node (node (node (node (lf 2617319431) (lf 133053390143546) (lf 2617319431) (lf 2617319431)) (lf 58827026554891) (lf 7583965261) (lf 139104664330421)) (node (lf 927837191354310790) (lf 132504104607913) (lf 5973401685) (lf 3490077)) (node (lf 84628054252200188107210760) (lf 1414163272303001626) (lf 14967038159) (lf 3539279)) (node (lf 88521357615247) (lf 14564270217) (lf 132507057873101) (lf 1523770))) (node (node (node (lf 13355901063) (lf 136353267253326) (lf 13355901063) (lf 13355901063)) (lf 1053944578930204810) (lf 120410953375891) (lf 8121032793)) (node (lf 14161240211) (lf 133603213631667) (lf 977398781112287384) (lf 3309863)) (node (lf 50029859659795) (lf 68723570860061) (lf 15638225095) (lf 3539297)) (node (lf 2214830105) (lf 129206375243915) (lf 16175194287) (lf 117657945423896))) (node (node (node (lf 10403045515) (lf 138554169589866) (lf 10403045515) (lf 10403045515)) (lf 1062946280693907596) (lf 14832804051) (lf 139104664527069)) (node (lf 47830836371475) (lf 12148170901) (lf 122610245001371) (lf 3424567)) (node (lf 102815008776339) (lf 12953452704) (lf 1621361843598065704) (lf 3285391)) (node (lf 1482925) (lf 7315628109) (lf 1085498367919587504) (lf 136349911810076))) (node (node (lf 43432789794827) (lf 1071952929991475342) (lf 12617969311018801217558) (lf 3449251)) (node (lf 100615985488007) (lf 12282282134) (lf 8389369885) (lf 3195205)) (node (lf 88521223397525) (lf 963883583378350214) (lf 131407546245291) (lf 3342711)) (node (lf 3288670247) (lf 1504246261309030414) (lf 1099011914909499570) (lf 102266795671606)))) (node (node (node (node (lf 4764852231) (lf 117660629778496) (lf 4764852231) (lf 4764852231)) (lf 96218878664843) (lf 114912791199944) (lf 1135043461982617780)) (node (lf 1812127763) (lf 1080969475564880040) (lf 8120901717) (lf 3440927)) (node (lf 119307817394325) (lf 102816283967642) (lf 6241853521) (lf 3424599)) (node (lf 999887088878043286) (lf 50033081294923) (lf 130307900154029) (lf 1785946))) (node (node (node (lf 109961364447366) (lf 131955757547606) (lf 109961364447366) (lf 109961364447366)) (lf 7315234859) (lf 1089988771796639890) (lf 66527500640313)) (node (lf 99516071190675) (lf 1089971177462849682) (lf 51133398212635) (lf 3309867)) (node (lf 50031738707987) (lf 68723839311917) (lf 15637995687) (lf 3342691)) (node (lf 106113677910173) (lf 129207314768011) (lf 1958095) (lf 136349643374616))) (node (node (node (lf 13624369291) (lf 136355683172466) (lf 13624369291) (lf 13624369291)) (lf 26941189316623) (lf 16443449557) (lf 16980476124)) (node (lf 84023517546404981246148614) (lf 1499191) (lf 999920078253801626) (lf 3391803)) (node (lf 120409073901723) (lf 1745101) (lf 16712016073) (lf 3482023)) (node (lf 1324087979945549830) (lf 13758980237) (lf 7852679267) (lf 105563719991326))) (node (node (lf 9961593105863866925062) (lf 62125695688745) (lf 122610110881943) (lf 3383707)) (node (lf 6715326495144419672198) (lf 35737953558553) (lf 121510733389981) (lf 3342661)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 1071986469458690250) (lf 3375485)) (node (lf 7046832169) (lf 122609439662223) (lf 68727329415253) (lf 119858981978166))))) (node (node (node (node (node (lf 155655) (lf 138550679928886) (lf 155655) (lf 155655)) (lf 11879653513) (lf 8781650092566125297806) (lf 139104933028083)) (node (lf 113810124955783) (lf 11216124835161333661736) (lf 122609976533143) (lf 3211543)) (node (lf 1253401) (lf 35737953443865) (lf 995415378645057692) (lf 3162443)) (node (lf 1302559) (lf 14027399367) (lf 68727060930667) (lf 3539325))) (node (node (node (lf 9597689991) (lf 136352327729216) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 63228026200147) (lf 942135)) (node (lf 82814444134824463330082835) (lf 102816619602099) (lf 136903762043093) (lf 3195173)) (node (lf 972865490711134344) (lf 102816283967642) (lf 1585317652275527712) (lf 3539291)) (node (lf 18144022470681) (lf 58829979607051) (lf 1135039063399415980) (lf 2064508))) (node (node (node (lf 5033287691) (lf 131956025983066) (lf 5033287691) (lf 5033287691)) (lf 7315234829) (lf 7852433491) (lf 136905574121688)) (node (lf 1237015) (lf 7852171315) (lf 1558295504352788506) (lf 3506479)) (node (lf 102815008792731) (lf 1441187618913452080) (lf 130857454813382) (lf 3391851)) (node (lf 105563922088088) (lf 1053962173398212746) (lf 1657386792527921200) (lf 105563585773596))) (node (node (lf 112711552835723) (lf 1360112928808026126) (lf 1761367) (lf 3187075)) (node (lf 118208171548823) (lf 3691405335) (lf 6241869901) (lf 3375425)) (node (lf 8043618172539944263826) (lf 13893181639) (lf 1117024664621220008) (lf 3309941)) (node (lf 11342766215) (lf 14832738445) (lf 134706483716307) (lf 131951999451166)))) (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 5436465229) (lf 139104664576181)) (node (lf 927828394254614662) (lf 132503030849705) (lf 999917878962077846) (lf 3244315)) (node (lf 48932092846089) (lf 1531963) (lf 14967070935) (lf 3408207)) (node (lf 1288047087694561294) (lf 15638077641) (lf 13429734148749316948012) (lf 1294366))) (node (node (node (lf 11208351879) (lf 128656685744206) (lf 11208351879) (lf 11208351879)) (lf 837765199746654346) (lf 133605092925651) (lf 8121131113)) (node (lf 12013723795) (lf 133603213615283) (lf 136903762043033) (lf 3326245)) (node (lf 50029859676187) (lf 68723839311931) (lf 16309379299) (lf 3473761)) (node (lf 2214846489) (lf 129206509478091) (lf 16175194347) (lf 102264782405656))) (node (node (node (lf 10403029131) (lf 131957099724906) (lf 10403029131) (lf 10403029131)) (lf 11879686285) (lf 6241820693) (lf 1711436585663037500)) (node (lf 47830836387863) (lf 4094074901) (lf 121510733439131) (lf 3162419)) (node (lf 102814874558603) (lf 1581232) (lf 130857051930790) (lf 3244397)) (node (lf 160532187676712) (lf 6241787981) (lf 132507057856689) (lf 128653330300956))) (node (node (lf 112161730035853) (lf 1071953480082866342) (lf 5839151175) (lf 3293443)) (node (lf 100615985488019) (lf 12282380454) (lf 8389369941) (lf 3522881)) (node (lf 1286173) (lf 118211393151111) (lf 1630362445917470762) (lf 3252619)) (node (lf 12282290311) (lf 44535523139599) (lf 134156727894226) (lf 113261375242286)))) (node (node (node (node (lf 4764803079) (lf 136351925076026) (lf 4764803079) (lf 4764803079)) (lf 10994520702001000833034) (lf 7583965257) (lf 1135043461982863540)) (node (lf 1204243) (lf 864788446912544936) (lf 5973401673) (lf 3522845)) (node (lf 88520954929301) (lf 1414163272302936090) (lf 14967038111) (lf 3162451)) (node (lf 122606352326811) (lf 15638012041) (lf 132507057873069) (lf 1572928))) (node (node (node (lf 13356032135) (lf 138552290541646) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 133605092909203) (lf 8121032761)) (node (lf 14161436819) (lf 133602945163411) (lf 1117012018828214424) (lf 3326247)) (node (lf 32437673615371) (lf 35738221977629) (lf 15638225063) (lf 3162467)) (node (lf 4362346525) (lf 129207314800843) (lf 1958123) (lf 119856968712216))) (node (node (node (lf 11476787339) (lf 133057014022256) (lf 11476787339) (lf 11476787339)) (lf 1433647) (lf 16443416787) (lf 139104597410012)) (node (lf 30238650327047) (lf 16443154611) (lf 999920078253867210) (lf 3178809)) (node (lf 120407194820755) (lf 178126521466952) (lf 16712081641) (lf 3375473)) (node (lf 12081004712) (lf 14027432139) (lf 1085498367919390896) (lf 138548935098396))) (node (node (lf 25840603750407) (lf 1450033) (lf 122610110882003) (lf 3482023)) (node (lf 118208171532423) (lf 100617260679318) (lf 139103053766869) (lf 3227973)) (node (lf 121506840682651) (lf 1646665) (lf 130307900334251) (lf 3449251)) (node (lf 3825541159) (lf 1504245711217672206) (lf 133605831098546) (lf 105565330604086)))) (node (node (node (node (lf 2617434119) (lf 119859653066816) (lf 2617434119) (lf 2617434119)) (lf 129204361732267) (lf 131955422773452) (lf 991347)) (node (lf 3422740499) (lf 1080969475564863656) (lf 5973385241) (lf 3473695)) (node (lf 720660063086346376) (lf 12550815914) (lf 193520221225040) (lf 3359067)) (node (lf 999887088878043278) (lf 58829174317131) (lf 139104396091597) (lf 1917034))) (node (node (node (lf 109962438189190) (lf 133055269191766) (lf 109962438189190) (lf 109962438189190)) (lf 4094042157) (lf 1089990970819895442) (lf 136905641238745)) (node (lf 99516339658901) (lf 1089973376486105234) (lf 1558296054712647754) (lf 3326251)) (node (lf 50031738707979) (lf 68723839311901) (lf 16040878279) (lf 3211625)) (node (lf 106113677910169) (lf 1053962173398221003) (lf 1958063) (lf 138548666662936))) (node (node (node (lf 13624500363) (lf 138554706460786) (lf 13624500363) (lf 13624500363)) (lf 11142049619144025096206) (lf 14564368533) (lf 139104597410012)) (node (lf 100615582834835) (lf 3825655859) (lf 990912328639266970) (lf 3506491)) (node (lf 120409073868947) (lf 14228750536) (lf 16712016041) (lf 3506545)) (node (lf 100617059377319) (lf 14832771277) (lf 7852679251) (lf 113260301500446))) (node (node (lf 96217938911371) (lf 62126769446959) (lf 119311441649815) (lf 3457287)) (node (lf 7895918115861830975622) (lf 66524816023607) (lf 139103053766813) (lf 3162439)) (node (lf 990879889489084564) (lf 5973352521) (lf 1071986469458690218) (lf 3391869)) (node (lf 7046897705) (lf 131405532684431) (lf 68727329415221) (lf 128655075131446))))) (node (node (node (node (node (lf 141838208024582) (lf 105565599039546) (lf 141838208024582) (lf 141838208024582)) (lf 15637815465) (lf 8781650092566125265038) (lf 136905641320661)) (node (lf 113811198697607) (lf 106114751783085) (lf 999917878962176198) (lf 3277079)) (node (lf 31337759301653) (lf 66524816023593) (lf 1135028616763703452) (lf 3195211)) (node (lf 10551681742394114621454) (lf 14564270279) (lf 62129722712141) (lf 3383707))) (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (lf 129205167055019) (lf 63228026183699) (lf 712759)) (node (lf 10403094675) (lf 100617462112403) (lf 119311441764505) (lf 3227941)) (node (lf 972865490711117960) (lf 35738222026805) (lf 1859683) (lf 3318163)) (node (lf 35736342749213) (lf 12175256455500821782538) (lf 1080994218401956012) (lf 85772107743256))) (node (node (node (lf 2885902347) (lf 133055537627226) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 6241853525) (lf 16712007896)) (node (lf 17044108140563) (lf 4094107701) (lf 122610379350227) (lf 3522863)) (node (lf 120407194837147) (lf 1441187618913452064) (lf 130857454813350) (lf 3457387)) (node (lf 368681) (lf 1679437) (lf 1657386792527724592) (lf 113260167282716))) (node (node (lf 112711552966797) (lf 97318524510375) (lf 5973401683) (lf 3195139)) (node (lf 100615582834823) (lf 3691307031) (lf 8389369947) (lf 3408193)) (node (lf 8043618172539944263818) (lf 14430052551) (lf 1925227) (lf 3342709)) (node (lf 100617059360903) (lf 15906480269) (lf 134706483716275) (lf 133051511095326)))) (node (node (node (node (lf 9799024774) (lf 128655343566906) (lf 9799024774) (lf 9799024774)) (lf 58827026571307) (lf 5436465225) (lf 139104933028053)) (node (lf 927837190347636870) (lf 132504104607919) (lf 999917328870719638) (lf 3375389)) (node (lf 84626873552489231146975240) (lf 33539064422427) (lf 14967070927) (lf 3457359)) (node (lf 1288046537603203086) (lf 14027399305) (lf 13429788191944845393964) (lf 1425454))) (node (node (node (lf 13355835527) (lf 131955220676686) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430763) (lf 133605361361107) (lf 8121131097)) (node (lf 14161207443) (lf 133602810945683) (lf 136903762026649) (lf 3162407)) (node (lf 50031738724379) (lf 68723570860085) (lf 16242262243) (lf 3490145)) (node (lf 4362346527) (lf 129207314784459) (lf 1974511) (lf 105563317338136))) (node (node (node (lf 11476770955) (lf 133056611369066) (lf 11476770955) (lf 11476770955)) (lf 15906250925) (lf 7852433429) (lf 1711436585662906428)) (node (lf 47832447000599) (lf 7852236853) (lf 122610245066955) (lf 3473717)) (node (lf 120407060603019) (lf 1581216) (lf 1908841) (lf 3309933)) (node (lf 1417385) (lf 7315529805) (lf 132506789224625) (lf 131951865233436))) (node (node (lf 1171471) (lf 1071953480082866318) (lf 5839151127) (lf 3326211)) (node (lf 118208171532435) (lf 12282380438) (lf 8389369933) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 13893165191) (lf 1630362445917274154) (lf 3277175)) (node (lf 819750800968704134) (lf 1504246261309063238) (lf 134156727894194) (lf 119858445107246)))) (node (node (node (node (lf 1543626759) (lf 138550948364346) (lf 1543626759) (lf 1543626759)) (lf 10994736881380184383498) (lf 132505178595533) (lf 1117027414004367540)) (node (lf 1543675923) (lf 1080961229026328744) (lf 8120901719) (lf 3359007)) (node (lf 84122774184073) (lf 1414162721943142426) (lf 14966972575) (lf 3277139)) (node (lf 122606352326807) (lf 8560262142083443769480) (lf 139104127639757) (lf 1687630))) (node (node (node (lf 22541666164743) (lf 119861129461846) (lf 22541666164743) (lf 22541666164743)) (lf 3288703019) (lf 133605361344659) (lf 8120901689)) (node (lf 10182981059645553156114) (lf 133603213598867) (lf 1794139) (lf 3162411)) (node (lf 50029859659787) (lf 68723839311925) (lf 16040927431) (lf 3195235)) (node (lf 4362346521) (lf 120410416439435) (lf 16040943823) (lf 128653061865496))) (node (node (node (lf 13624270987) (lf 136355548954736) (lf 13624270987) (lf 13624270987)) (lf 26941189349415) (lf 14295916693) (lf 16980541676)) (node (lf 47830836371463) (lf 16443154581) (lf 8191345281055680184474) (lf 3211577)) (node (lf 102815008776331) (lf 1679561) (lf 16175145161) (lf 3408241)) (node (lf 1368103) (lf 14832738507) (lf 1085498367650955440) (lf 100066161770526))) (node (node (lf 43432789794823) (lf 35737416622125) (lf 119311441748119) (lf 3514795)) (node (lf 118209782210711) (lf 31339772813337) (lf 121510733455517) (lf 3260741)) (node (lf 121506840682637) (lf 5436416071) (lf 130307900137643) (lf 3187075)) (node (lf 7046766631) (lf 114912858267791) (lf 2007157) (lf 113261912113206)))) (node (node (node (node (lf 4764917767) (lf 128655746220096) (lf 4764917767) (lf 4764917767)) (lf 102815948431499) (lf 131955422773448) (lf 991319)) (node (lf 5570224147) (lf 1466419) (lf 8120901705) (lf 3490079)) (node (lf 7969714099905612644488) (lf 12550815898) (lf 193520221224992) (lf 3391835)) (node (lf 999887088878010510) (lf 58829979639883) (lf 139104396091565) (lf 1966192))) (node (node (node (lf 1138699) (lf 136353804124246) (lf 1138699) (lf 1138699)) (lf 3288702989) (lf 1089990970954113170) (lf 136905574121688)) (node (lf 117108525703317) (lf 1482805) (lf 12765561280206010400794) (lf 3359023)) (node (lf 85232590957988797898440714) (lf 95509714816837451367415836) (lf 16040878247) (lf 3309929)) (node (lf 106113677893785) (lf 981897982156300426) (lf 16040714415) (lf 86871887822876))) (node (node (node (lf 7453250302387237781643) (lf 138555109113976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899417126) (lf 16443482325) (lf 1958111)) (node (lf 118207768879251) (lf 3825655847) (lf 999919527894007962) (lf 3522875)) (node (lf 120409073868939) (lf 1630279) (lf 136905372803273) (lf 3539313)) (node (lf 11745435815) (lf 15906513101) (lf 7852679219) (lf 117658348077086))) (node (node (lf 113810124955787) (lf 62126769446957) (lf 122609976631495) (lf 3162383)) (node (lf 7896026205551489900690) (lf 31339772715033) (lf 139103053717661) (lf 3211591)) (node (lf 990879889489084556) (lf 7047094345) (lf 1071986469458493610) (lf 3416479)) (node (lf 11879653543) (lf 8781650092566125297862) (lf 68727597867061) (lf 131953610063926))))) (node (node (node (node (node (lf 1138823) (lf 113262180548666) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 8781650092016033906830) (lf 136905641320629)) (node (lf 113811198828687) (lf 132503030849709) (lf 999917878962176150) (lf 3424537)) (node (lf 48932092846103) (lf 66524816023577) (lf 1135028616763637916) (lf 3244363)) (node (lf 1288047087694594070) (lf 15638012103) (lf 68726792478797) (lf 1245208))) (node (node (node (lf 13355786375) (lf 117661569302606) (lf 13355786375) (lf 13355786375)) (lf 129204361715851) (lf 12470512451469814947858) (lf 1684412238985347126)) (node (lf 12013707411) (lf 133602945179827) (lf 136903762043081) (lf 3260709)) (node (lf 1269787) (lf 35738222026797) (lf 23757406307) (lf 3375457)) (node (lf 2214846493) (lf 12175328519691929477130) (lf 1135037413930401964) (lf 86871619387416))) (node (node (node (lf 5033385995) (lf 136354072559706) (lf 5033385995) (lf 5033385995)) (lf 11611234445) (lf 7852466261) (lf 2072701)) (node (lf 17044108140551) (lf 3825639445) (lf 122610379350219) (lf 3244337)) (node (lf 102814874558611) (lf 1441187618913386528) (lf 127558517047462) (lf 3506539)) (node (lf 434217) (lf 5436448843) (lf 1657386792259289136) (lf 117658213859356))) (node (node (lf 94568470126730) (lf 97318524510351) (lf 5973401671) (lf 3227907)) (node (lf 118207768879239) (lf 11437233557518980268054) (lf 6241869853) (lf 3473729)) (node (lf 8043618171440365453450) (lf 118210990497927) (lf 59930564976683) (lf 3162487)) (node (lf 12282355879) (lf 8707854109071898132620) (lf 134706483585203) (lf 136350046027806)))) (node (node (node (node (lf 1006706695) (lf 131953878499386) (lf 1006706695) (lf 1006706695)) (lf 58827831894059) (lf 7583965263) (lf 139104933028021)) (node (lf 927837191354310794) (lf 132504104607917) (lf 1777753) (lf 3391773)) (node (lf 84628054252200188107210772) (lf 1414163272303001642) (lf 14967070879) (lf 3490127)) (node (lf 88521357615255) (lf 15638143177) (lf 139104396091627) (lf 1490998))) (node (node (node (lf 11208417415) (lf 133054732320846) (lf 11208417415) (lf 11208417415)) (lf 1053937981860438154) (lf 133605361377491) (lf 8121131065)) (node (lf 12013756563) (lf 102816619585683) (lf 136903761928345) (lf 3211559)) (node (lf 32437673615379) (lf 68723570860077) (lf 16040927459) (lf 3514795)) (node (lf 35736342732825) (lf 120410282221707) (lf 16175194319) (lf 113259898847256))) (node (node (node (lf 13624254603) (lf 136355146301546) (lf 13624254603) (lf 13624254603)) (lf 15906218125) (lf 14564368595) (lf 1711436585126035516)) (node (lf 30238650327059) (lf 93091568025198314593337364) (lf 122610245066907) (lf 3359031)) (node (lf 120409073885339) (lf 12953452704) (lf 66528037642281) (lf 3342701)) (node (lf 1482921) (lf 5436448781) (lf 1085498367919587536) (lf 133051376877596))) (node (node (lf 25840603750411) (lf 1071953480082833550) (lf 5839052823) (lf 3350935)) (node (lf 118209782145171) (lf 100617260679318) (lf 6241755165) (lf 3178821)) (node (lf 85837127663781805736280076) (lf 14430036103) (lf 1630361895557480490) (lf 3309943)) (node (lf 1384489) (lf 1504246261309063182) (lf 134156727763122) (lf 136351119769646)))) (node (node (node (node (lf 2617368583) (lf 113262583201856) (lf 2617368583) (lf 2617368583)) (lf 102816082665643) (lf 132505178595529) (lf 1135041812513849524)) (node (lf 1812111379) (lf 1080969475564880044) (lf 5973401625) (lf 3408159)) (node (lf 119307817394327) (lf 102816351084699) (lf 1004422578034032798) (lf 3342675)) (node (lf 720663361889681550) (lf 1663051) (lf 139104127639725) (lf 1753174))) (node (node (node (lf 92919001325703) (lf 128657222615126) (lf 92919001325703) (lf 92919001325703)) (lf 4094009387) (lf 981902380739747986) (lf 66528306077785)) (node (lf 86321931657363) (lf 837769598330101906) (lf 51133398278219) (lf 3195179)) (node (lf 50031738740763) (lf 35738221912093) (lf 16040927399) (lf 3309923)) (node (lf 88521357631641) (lf 129206509461643) (lf 16040943791) (lf 131951596797976))) (node (node (node (lf 11476885643) (lf 138554572243056) (lf 11476885643) (lf 11476885643)) (lf 26941189349391) (lf 14832836821) (lf 16980541660)) (node (lf 47832447049751) (lf 134152566751380) (lf 999920078253867162) (lf 3359035)) (node (lf 120407194820747) (lf 1745097) (lf 16175145129) (lf 3457393)) (node (lf 1324087980348211239) (lf 15906480331) (lf 1990771) (lf 102265185058846))) (node (node (lf 43433863667727) (lf 35737416622121) (lf 122610110881991) (lf 3547567)) (node (lf 118209782145159) (lf 35737953558569) (lf 139103053766861) (lf 3293509)) (node (lf 720662262378037388) (lf 5973286983) (lf 129207851638955) (lf 3219847)) (node (lf 3825606697) (lf 113813078204559) (lf 68727597867123) (lf 117659958689846)))) (node (node (node (node (lf 4765048839) (lf 131954281152576) (lf 4765048839) (lf 4765048839)) (lf 129205167038635) (lf 131955422757064) (lf 991287)) (node (lf 3422773267) (lf 32439284441139) (lf 5973286937) (lf 3522847)) (node (lf 972865490711134356) (lf 12550750362) (lf 193520221159456) (lf 3473755)) (node (lf 999886538786652302) (lf 50033081278475) (lf 132507057627309) (lf 1982578))) (node (node (node (lf 1006739467) (lf 138552827412566) (lf 1006739467) (lf 1006739467)) (lf 7315267629) (lf 1744981) (lf 16712106216)) (node (lf 954862087250813074) (lf 3825639475) (lf 1558296054712647706) (lf 3408175)) (node (lf 87421711769747) (lf 1581121) (lf 15235342503) (lf 3342697)) (node (lf 88521290514584) (lf 1053955576194228362) (lf 1974385) (lf 100066027552796))) (node (node (lf 95118293049483) (lf 1360113478899417102) (lf 14832803989) (lf 1949918)) (node (lf 87421443301511) (lf 3825655831) (lf 1810525) (lf 3326269)) (node (lf 6862900449933387776138) (lf 47834058006599) (lf 136905372803241) (lf 3391859)) (node (lf 100616656707719) (lf 14027432077) (lf 7718199347) (lf 119857371365406))) (node (node (lf 113811198697611) (lf 62126769446953) (lf 122609976631447) (lf 3424531)) (node (lf 7896026205551489900678) (lf 66524279136281) (lf 139103053652125) (lf 3293511)) (node (lf 990878240020267148) (lf 5436416009) (lf 1071985919098699946) (lf 3473789)) (node (lf 11342766217) (lf 8191291231262545068174) (lf 13724918087124272185396) (lf 133053121708086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x217e3c6827b0f25 0xd6a430c40f07d9 0xe0c20148638712 0x39c0064865880e) (w 0x21a63c2869490cf 0x21b60c3886b8dc6 0x1eda437c7850dc5 0x61a438c8550942)) (q (w 0x14c0444873826e 0x1bae33b86ea90eb 0x1ba243bc4a10f0d 0x21e634e83490cea) (w 0x150a43bc8770f41 0x12a41ad487b8a56 0x21fe3c286bc90fb 0x32440c1ad0a41))) (q (q (w 0x1c9a441c0ab0052 0x221e0c5888590d2 0x1c9c36bc7850dad 0x222e43786bc9113) (w 0x158a446c38b0ac5 0xa4202488f8402 0x224e02a800c9123 0x225620283d310c5)) (q (w 0x1a7a44bc7850ea5 0x1dac3a5469f8cee 0x22661a9858d0de6 0xc7a44dc22504e1) (w 0x97c093889d8416 0x1a5435e889f8312 0x79417848a18cf2 0x21fc3a948a381ca)))) (q (q (q (w 0x229e13d8348914b 0x22a642184e70f99 0x22ae36087590d35 0x1e82456c3290f99) (w 0x187442a48af8c3a 0x22ce06182ec9163 0x6b445ac1370311 0x18743128800916f)) (q (w 0x20f430f87f69173 0x225420348bb9172 0x22f6107825e912b 0xd2429086390b8d) (w 0x18e637187270ea6 0x211245fc2b50019 0x1b2a460c61b0a56 0x72c15086a10eea))) (q (q (w 0x1b2e07a819e8543 0x122a1a1c32b0685 0x622461c65f0a82 0x3240c548c59156) (w 0x92432a48c78356 0x232e36b86e29193 0x6b41958345061e 0x233e2c785ce919b)) (q (w 0x1912468c1e70a89 0x180c2f748d38956 0xd1c435818a91ab 0x1dec3be872891af) (w 0x236e071819c91b3 0x1cb246ec0e30331 0x238637488df8e5e 0x1d6438648e38a3e))))) (q (q (q (q (w 0x1c3e397870e8e1b 0x19c436848e58d86 0x1b46442851e8ce3 0x239e3bd877d0dc9) (w 0x23a60a4814d0019 0x23ae0a3814b0019 0x1c9c476c7850e35 0x23c633a86da91df)) (q (w 0x1a5c479c77d0db1 0x23c6478872091eb 0x23de47588e91015 0xd1a47cc8ed0ef1) (w 0x50400648fb91c6 0x23fe1b483fc91fb 0x1362480c4310019 0x21f2481c4f70752))) (q (q (w 0x79c135487d894a 0x241e2178484920b 0x984360c6730d81 0x1af413049098dce) (w 0x2c0b146bd8cf2 0x55c006416382ca 0x1b3a485c15302cb 0xc42367c6e30f0a)) (q (w 0x1dcc38c490d853a 0x20fc30e885c8e33 0x1a5644b8694921f 0x225e2e386770eb9) (w 0x20c4488c61f0fe9 0x206431287f29227 0x245e33b86c4922b 0x200a48cc285069d)))) (q (q (q (w 0x79c179491b8c4a 0x247e27b835a923b 0x24863fb84951001 0x1a723bdc77d0ef5) (w 0x12ac32046758cea 0x1b543bb86a28d3b 0xa240e946d58396 0x249614281d29247)) (q (w 0x204a493c6ef06a5 0x1f9a494c8090c3a 0x1f9a495c7dd0c3a 0x1aaa496c7d50c3e) (w 0x1be4337c1cb0cde 0x9c2163c353058e 0x180c32046ab80a2 0x24961448924925f))) (q (q (w 0x24c61a582450635 0x24ce18e80570635 0x98449ac87f0e4d 0x23841a349378a3e) (w 0x24ee111800c9273 0x1fae03e807b0fd5 0x24f60aa81510019 0x208249fc2250af9)) (q (w 0x208a4a0c8230c36 0x20824a1c7f30c3e 0xd2a40cc8190c42 0x180c2f64821851a) (w 0x251e2e387b6928b 0xd1a4a4c52b0af5 0x79c137494b9212 0x1c263c28708929b)))))) (q (q (q (q (q (w 0x25461f8894f8e4e 0x17ca4a9c77d0e39 0x154c42b49558a56 0x2566301863c92af) (w 0xfc44adc70d0d35 0x257e2a9883892bb 0x25860ee85570a91 0x2224aec95d0315)) (q (w 0x258e20283fd00aa 0x15224b2c3b509a5 0x9c24b3c1e70b76 0x100c02d896983ce) (w 0x1f4a4b5c07f0b7a 0x20424b6c32b0652 0x2142408c7cf0652 0x62a4b7c7cb0676))) (q (q (w 0x1b54184497190f2 0x88c355831e8dab 0xb4406046ab8cba 0x984455818a92e7) (w 0x25de151831a92eb 0x25e606d82af05d9 0x25ee1c4838f0ba9 0x16a24bec6730ead)) (q (w 0xd6420f497f87ba 0x1e143a0498186ae 0x1e161b684048e83 0x260e198820f0625) (w 0x261618f80af0571 0x9242d349878636 0x262e1e983c09313 0x17542e883dd0b4d)))) (q (q (q (w 0x38c0db8198931b 0x13741ea83be931f 0xabc18e499189ae 0x265647383449327) (w 0x324cbc42906b5 0x5924ccc0f301da 0x74a0b2c0a901e6 0x1b8c1a2499b848a)) (q (w 0xd144658310933b 0x26863ba8660933f 0x268e0e580050d42 0x1d7a4d2c20d0422) (w 0x83c131475f8efa 0x26a603f800c934f 0x116c06049ab810a 0xe461c8803a8183))) (q (q (w 0x26b612f888b068d 0x198633186610009 0x1012331c77b0ea9 0x91411849af8062) (w 0x1b643be86be9363 0x9c44d8826e8db3 0xbe417d87b89363 0x26d646583449367)) (q (w 0x1fba465c8cb0625 0x323f7c813041e 0x105c1ad49b780b6 0x19de33b86dc882f) (w 0x1de236ec3310c99 0x20c0ce49b98dae 0x15c02c857e9377 0x26fe1d98406937b))))) (q (q (q (q (w 0x17442e9838b0831 0x14c02a857e9383 0x19ce33986e69387 0x1d5a4e2c45d0a05) (w 0x163c32946738ce6 0x271e040800c8eaf 0x134c48fc4f3123d 0x272e0ad84d69393)) (q (w 0x9b24e6c7590e89 0x83c2b649cf83fa 0x1d0e3be874293a3 0x19624e9c4530871) (w 0x15542e749d58b02 0x2296452825e93af 0x1c4a4ecc45d0cb1 0x1c0a389c6ef0eea))) (q (q (w 0xe9437787038eea 0x9ec3ce49db86a6 0x277e42f879c93bb 0x17b24f0c5830c9d) (w 0xbfc41149e38c32 0x279621784dc85ff 0x101a4f3c5830b89 0x23fa4f4c5b906d2)) (q (w 0xcc43e148ff8b72 0xbc019848c93d7 0x27be22b835a93db 0x12324f8c1d10535) (w 0x73414b49f386d6 0x89c13842978532 0x27d645285c48533 0x193a362c8970d89)))) (q (q (q (w 0x1bba33cc6790ef2 0x1bbe1a980051342 0x194a44bc2b105e5 0xe141b849a188b2) (w 0x24e649c851c93ef 0x141628283590a0d 0x121a283c72f0eb5 0x11742f549f9885e)) (q (w 0x27f621684d713f7 0x27fe028802b0019 0x28062da83b307f9 0x280e2468385090d) (w 0x324a4c5b31291 0x1472502c0ef01ee 0x135a503c187110a 0x61a504c4dd07aa))) (q (q (w 0xac42f94a0b8196 0x283e3be8696941b 0xe7e1cc839f0ddd 0x28461c583830a91) (w 0x135c2698059077d 0x285619d83449427 0x285e16985e70c29 0x1c6a50cc3e10b4d)) (q (w 0x174233cc4bb0cf2 0x253c28d4a1b8522 0x15a250ec40f07de 0x154c2ea4a1f8b06) (w 0xd32511c65d1443 0x283c38e4a25837a 0x4dc26088730e3b 0xe7409584c0941f))))))) (q (q (q (q (q (q (w 0x173c1268a18944f 0x1d6438f4a198baa 0x15bc25d87458e8a 0x8640e94a29873a) (w 0x7a40ee800d1457 0x17442cf835a945b 0xb4c18d4a2f92f6 0x28ce44285209463)) (q (w 0x4a40c34a358312 0x14441b4848c946f 0x28ee27284c09473 0x258a4e7c9cf04e1) (w 0x100a51ec4050056 0x147251fc05900a2 0x290e25f8a4191de 0x170a283c5070e59))) (q (q (w 0xac42f6472d84fe 0x153e2a7872c948b 0x1cb6290894f07d9 0x1702523ca33030d) (w 0x155c2a24a49881e 0x10342904a4b83c2 0x293e394851c949b 0xbc2528c2490455)) (q (w 0x1be41a94a5383be 0x2956473864e8df3 0x15fa52bc03b0249 0x22fa52cc5a90492) (w 0x22140c34a5b8452 0x297e1db800c94bb 0x298639886eb1429 0x298e2428031090d)))) (q (q (q (w 0x146a532c3310621 0x622533c5c10a0e 0x103c2e24885910a 0x29ae477851e94d3) (w 0xbb2536c0d7030d 0x156c3224a6f815a 0x156c0f0854494e3 0x181c15385ec94e7)) (q (w 0x1bce379835294eb 0x29de2e086630c91 0xdc253cc7270a35 0x150c53dc5450066) (w 0x29fe1b6854a94fb 0x223e2a1888f0a95 0x194a540c5530c79 0x4dc18a4a838c06))) (q (q (w 0x2a1e0198488950b 0x17ba544c1270981 0x1302545c607054e 0x10c1d34a8d826e) (w 0x123407484b28087 0x1bdc1a94a8f890a 0x17cc16986188def 0x1d8c2ff4a918bd6)) (q (w 0x2a56122822a9527 0x174a54bc55f03a5 0x1c4c1a94a99848a 0x25464a885208e27) (w 0x1372390c72f0e41 0x21bc38d4a9b82ba 0x21be530851c8e37 0x15ec2bc805b0779))))) (q (q (q (q (w 0x2a7614781d294c3 0x3254fc1430639 0xda42424aa18156 0x2a962a985ce9547) (w 0x19740cc80510339 0x2aa61ae83f0954f 0xbaa555c2f90691 0x25ca556c2ed005e)) (q (w 0x14344814973814e 0x279628589e49207 0x277a47fc51111fd 0x14344b249df867e) (w 0x27ce28889f292cb 0x67a529c0e514a5 0x19ac0024aaf8a26 0x19b633680048cd7))) (q (q (w 0x12332c6650009 0x19a400246678cce 0x8633d8020800b 0x72a051c67f0145) (w 0x1a8c0e546698d42 0x19fe35281ca8cf7 0x72a350c6a70395 0x1b3416741cb8d52)) (q (w 0x1a8e3788352859f 0x189a1a9c6f506a5 0x1da431346a58eda 0x1aa63b786268d4f) (w 0x189a366c7710c4d 0x1df434746278ece 0x1a1e3b986868d1f 0x82051c7730145)))) (q (q (q (w 0x1cbc34440218eb2 0x1a4639786908d13 0x1cca349c6ed0d25 0x1dd437d46ed8eea) (w 0x19f63ba867c8de3 0x1ad2356c7750d59 0x1dd431346b58eea 0x1bd63bb87348c4f)) (q (w 0x1c1235bc7770d6d 0x1ddc33246fb8eee 0x19ee3bb867a8ccb 0x199a351c7770d45) (w 0x1dac33f46678ed6 0x1bce3b586f28cff 0x1a82002c7510009 0x1d441a946a18ea2))) (q (q (w 0x1bfe39286fe86a7 0x1bda335c7250cd5 0x1b8434046f78e4a 0x1ace37086b28d03) (w 0x1b2235dc6e10d75 0x1b8436f46c98dc2 0x19b6370866c8dbf 0x1c2a370c453142d)) (q (w 0x4b4532470592a6 0x1cbe1f085d28e4b 0xc72399c057045d 0xc342b647358162) (w 0x1d6633985c48ea3 0x6223b3c29103a5 0xebc26c47698e3a 0x1db614787668ed7)))))) (q (q (q (q (q (w 0x17ca3b7c45113f5 0x6223b8c5ed08a6 0x16b432f477392b6 0x1dde02a83c08eeb) (w 0x169a3bec40507fa 0x169e2e785d5049a 0x13024fdc3390cdd 0x13a4096864f11f2)) (q (w 0xd744474a178662 0x2ac63028a8094cb 0x15a2559c4e9144d 0x29541a34ab58a4a) (w 0x2ade056843694ab 0x17ca55cc0b3086d 0x1d641a34abb8a4a 0x29ce53981d28eb3))) (q (q (w 0x74a55ec4210bdd 0x108455d4abf8ab6 0x3ac1764abb853a 0x2862561c2b31583) (w 0xa741764ac58aa6 0x16041398a54958f 0x29562a985cf0baa 0x54c246836f0019)) (q (w 0x2b2e219848c9593 0xe7a566c36f0919 0xe7433c4acf884a 0x1c7425f46798b06) (w 0x2b4e12485a895a3 0x22ca56ac0c30915 0x1bdc39e4ad7853a 0x162c37b874c95b3)))) (q (q (q (w 0x394006474d8482 0x2b7601d812095b7 0x170256fc77b0c95 0x16d432f4ae18b06) (w 0x2b96306865695c7 0x171a573c5f50c81 0x12fa574c3490ce6 0x2fa575c12b09d2)) (q (w 0x2bb60c0817d014a 0x2ad2577c02d0919 0x6cc49c4ab58b02 0x1c4e389842695e3) (w 0x12ea579c40d0816 0x641b04af5873a 0x2be646f851a95ef 0x2bee00c866d0e01))) (q (q (w 0x2bf628980e3090d 0x2bfe27e84ff06b5 0x2682580c39d0e59 0x6d41a249a188ae) (w 0x2c162c186489607 0x12ec1ae84210909 0x2b421d4b0790c2 0x162a584c48b090a)) (q (w 0x15542a1458b8e96 0xc723a5c3650b5a 0xd942a14b0b85a6 0x2c3e295874a961b) (w 0x2c462e9838b0ba1 0x2bde1f78af707d9 0x15e243dc5b310f5 0x2c562d98b138a56))))) (q (q (q (q (w 0x2c5e304842b0bd5 0x72a58cc1e105e1 0xf5c1df4305860a 0x2c6e15381d2877f) (w 0x15e258ec0ad0019 0xfb258fc591075a 0x233a021c3f10086 0x3dc56648cf8b56)) (q (w 0x2c86337873e959b 0x1472591c3650909 0x2c9e3268b2591b2 0xd14594c8e10a39) (w 0x2cb631586489657 0x1982597c76f1521 0xee426c4b31807a 0x2cd616981d29667))) (q (q (w 0x67a59bc39707dd 0xe1c2a24b39811a 0xca45784b3b8a96 0x2c4c1ea8a6095e3) (w 0xdbc2454b3d8a56 0x2d063688186967f 0x233e1c4838f119d 0x8a45a1c14b063d)) (q (w 0x39c06e800c968b 0x2d2605782ec968f 0xc7a39ac0b30e69 0xd945844b4b843e) (w 0xac41754b4d86ae 0x2b465688186969f 0xd6a3b2c66f0ec9 0x2b4a5a8c4f909ea)))) (q (q (q (w 0x2b4e2bc857f07c2 0x1dec32685f50c7d 0x2954204851f0e52 0x2d4e0798b3e94ab) (w 0x249a52ac55314a9 0x2d5602187038e06 0x15421b3c3670915 0x23643274b5795b2)) (q (w 0x2d6627883310a3e 0x194a5adc03303d9 0x2d6c2a14b5d8b36 0x7ac1784b5b8a8a) (w 0x16b45624b5f81e2 0xd94253848a958b 0x2d8e247864096c3 0x2aa25b2c5b30cbd))) (q (q (w 0x2d9e0cf848b00da 0xd6a5b4c55d06b5 0x150a5b5c4a70946 0x15645864b6d8ab2) (w 0x2dbe07b8b3e961b 0x2dc62a1838514f9 0x2dce25784ad06b5 0x19125bac5ab0cbd)) (q (w 0xf6c4314b778aa6 0xcac1a2486388ae 0x122c29c82f096f3 0x2df60a484d696f7) (w 0x18fa5bfc32b068d 0x183c32b4b818c1e 0x19a435a82129707 0x2e1e2a68542970b)))))))) (q (q (q (q (q (q (q (w 0x12225c4c9930019 0xbc42298b8b8a72 0x2e3607486450c82 0x19125c7c2a30639) (w 0x183c0e94b918abe 0xa4e12282929727 0x287a5cac56103a5 0x108c5674b978e82)) (q (w 0x2b3e29982f08847 0x24e25ccc2af0019 0xa8c0e94b9b8656 0x13025cfc1e1173b) (w 0xc44fb4ba191de 0x2e9609381969747 0x19025d3c4770a85 0x26543264ba98c0e))) (q (q (w 0x103c2c18a66932b 0x2eb61958a549757 0x2c1e38488ed160d 0x134a5d7c0c9030d) (w 0x2a0a5d8c3e107ae 0x237c3a34bb389ee 0x142c5d88b6a976b 0xf6c1ad4bb7885e)) (q (w 0x2eee158831c9773 0x17ba5dec40f15c1 0x2eca5dfc6070556 0x74a5d9cb6b176e) (w 0x167432a4bb78b42 0x17ac55c85ec9783 0x14ac2d98b0c9573 0x2f162c8835a9787)))) (q (q (q (w 0x2f1e2dc83690a85 0x22461b588910915 0x147a5e4c60d06b5 0x2b941ad4bcb910e) (w 0x2f3628385c495cb 0x100a5e7cb5109b1 0x30c0c54bd180a6 0x2f5635186fc97a7)) (q (w 0x19ba5ebc3570a05 0x6225ecc27d04fe 0x35c0c54bdb824e 0x2f7e15f82a097bb) (w 0x56c5f0c15d0019 0x2a4e37b8a9297c7 0x21ca5f2c3d513dd 0x1d942ff4be78d3e))) (q (q (w 0xb342238a928ecb 0x193c324841117d3 0x10cc077848697d7 0x2fbe30285ea97db) (w 0x2fa43244bf18856 0xf5c2e74be98c9e 0x16bc2a988ff17e7 0xeac1fe4bf5882a)) (q (w 0x105620a841697ef 0xd6a20bc433090d 0x233e2c788cf1342 0xda447f87770809) (w 0x26865f985a68eef 0x286a5f9c1b9069d 0xad41914a1b8aae 0x2fee38e818c97f3))))) (q (q (q (q (w 0x17045fec5070a41 0xe961d2856897ff 0x2df253fc1eb14fd 0xdb42a44b7d886a) (w 0x113c21d4c0183d6 0x122c0568aa29807 0x28e2602c3690a22 0x223a603c0b10152)) (q (w 0x32604c543071e 0xd8c5b64c0b816e 0x7f40f64b6d8b72 0x303e1ee835a981b) (w 0x171a608c3590b49 0x22fc18e4c138a0e 0x305e0758198982b 0x62a478c8f10625))) (q (q (w 0xa741754c198196 0x307630786409837 0x2aca60fc60b0cad 0x18ec2e74c218ed2) (w 0x1952329c59b0ca6 0x9cc1a54c23849a 0x309e0248066984b 0x18fc614c4590c2d)) (q (w 0x73c0e882949857 0x30be1ec8068985b 0x2c72618c12d097d 0xdac2454b1d805e) (w 0x2e6e2728b9a9867 0x8f41e78449058d 0x8f60b7816d03ee 0x24e2163c4f110dd)))) (q (q (q (w 0x2002224c33b09e2 0x38c3d4486f860e 0x13944718b7e986b 0x24842508c34986f) (w 0x14ac2bf49219002 0x122c2278894986b 0x12841838b2a9873 0x222e445825e9877)) (q (w 0x30f609781330cd9 0x193261fc3350689 0xb2619a83450592 0x310613a82770cd1) (w 0x310e09881350cd5 0x12f628f88ef0979 0xd12622c4e715e1 0x72a623c3250602))) (q (q (w 0xc7a624c27504ee 0x9a46064c4b829e 0x10cc51c4c0d8056 0x2e1e2928b86989b) (w 0x313e22c844f0bd5 0x314609b8ba10a35 0x9b2629c52b189d 0x1fc2034c55850e)) (q (w 0x3166227843698af 0x17c262dc1dd03a5 0x6841a74c5d855a 0x31860ee854498bf) (w 0x12ea631c44f156d 0x319e28e8c6591de 0x15fc2bd83d70779 0x31ae4a783ee98d3)))))) (q (q (q (q (q (w 0x602636c2b50639 0x1962637c17d014a 0x14ac52c4c71849a 0xe3c1ad4a599626) (w 0xaac30385ec9627 0x18de31b864898e7 0xc6a63ac1dd04d5 0x260a63bc31f015e)) (q (w 0x4ac0c44c79825a 0x240c1b1835a98f7 0x260c4dc89e09207 0x247c26b49b98662) (w 0x31fe0ea826098fb 0x122a640c5810b89 0x982641c485163a 0x83c45246c58d8a))) (q (q (w 0xf4c20c48a593ce 0xd6c22b84d6990b 0x232e4658346990f 0x2ee2644cc030915) (w 0x2ee626e84d908a2 0x17cc2f582d3056d 0x262e4c584049917 0x17ca646c24903a5)) (q (w 0xb4c2f94c8f885e 0x268a648c42f0bd6 0xadc2f949a3846e 0x321a648c42f1922) (w 0x79c1784c879412 0x325612485d09927 0x150c2a5820103d9 0x30e661c848c992f)))) (q (q (q (w 0x122a64cc1b50f65 0xdae1b589f3089e 0x1e1264dc5250add 0xd9464b47858b72) (w 0x327e36c830e993b 0x29462bf8a510af1 0x152a650c0ed0331 0x1d0464d4ca386d2)) (q (w 0x100c1c18bb89937 0xd941ad4ca5880e 0x32a61b48c96994f 0x148e4f385070a45) (w 0x1954655c3e10a05 0x13c44dc4cad8cae 0x32c648b825c995f 0x30e2555c27b1555))) (q (q (w 0xa3c1a54cb386d2 0x32de1b48548996b 0x152a65cc3310f99 0x321a65dc02b005a) (w 0x321e246848706ca 0xd6a65ec3650915 0x25b43c8444f889e 0x10e422884d8997f)) (q (w 0x9342d24cc19536 0x306a661c34b0caa 0x19dc12e830f03aa 0x3c45504c1b922e) (w 0x31f2662c2f105d6 0x1512663c35b085a 0x15f44204cc98aa6 0x33362d086589997))))) (q (q (q (q (w 0x18fa5e2c97b1789 0x165432a4ccf9626 0x19046278603199e 0xf5c2bf4cd18c06) (w 0x1dc3c543d78af6 0x2ffa66ac79519a7 0x31ac2904bff881e 0x27dc64b4c6b881e)) (q (w 0x170a66bc22b000e 0x1f1266cc72b12fa 0x336e40387db0252 0x203c3f181290f99) (w 0x3364278851c99bb 0x33665ff88330f8a 0x153466c862512bd 0x1fd45ff87fc92bf))) (q (q (w 0x9c08d81a112be 0x9bc2a582730062 0x89c0068cbb03d2 0xaac168817f19ae) (w 0x15342ad84b103a6 0x16041f2859906aa 0x2c5452c857f16e2 0x133426784c50a1a)) (q (w 0x2d942d984731572 0x17b42f580b319a2 0x25c2267cc4f091e 0x2c7c66745998192) (w 0x2dd42d584731572 0x133e2f58c4f099e 0x257e2d585930af5 0x2c7e3fc86251069)))) (q (q (q (w 0x1e5c3c38a0b0f15 0x246e48d883e96eb 0xfba267c4cf0c81 0x9ec40b4ccf881e) (w 0x17042e1840f19af 0x205c03b87d899b3 0xa662db829899bf 0x3386109866b0d71)) (q (w 0x20606f80810339 0xfba671c5bb04d9 0x27fc1354ce58e0a 0x1ec4e349ff84da) (w 0x26ee28a89ba938f 0x27fa673c21703a5 0x85c674c31f18ee 0xbca676c1d319d7))) (q (q (w 0xdc2677c1e501ca 0x14ac2a54cf19676 0x33d6295854499e7 0x16924ecc9d90c29) (w 0x195411783e10b62 0x8ba464c8c90cae 0x196412485a50b62 0x2326464835908ba)) (q (w 0x33de138821b1361 0x86c67cc5970af5 0x85c18f4cfb8b6e 0x33fe1f2806899fb) (w 0x1f4a309c9d90c25 0x1e924ecc4e509ce 0x1eca680c7d10942 0x1f02681c8470942))))))) (q (q (q (q (q (q (w 0x1c241f74d0589ce 0x19bc39c85289a0f 0x342e1ce83ec9a13 0x3282686c39d07dd) (w 0x5446504d0f827e 0xcc6444ca18a26 0x79417949ed93da 0x344e2db8c689a23)) (q (w 0x340168c891599 0x1522644c15502b2 0x2a8459c4d158b66 0x34661ce879a9a2f) (w 0x27643e484f11091 0x21362fb884c9a37 0x66c68ec053063d 0x220c18e4d1f82aa))) (q (q (w 0x180c32a48838336 0x220e68f88829a43 0x30609180c10235 0x169268fc0df006e) (w 0x8946894d2387c2 0x3496492826e9a27 0x2af244dc5b71135 0x2c42f74abd8bea)) (q (w 0x160c3f04d2798da 0x195469186569a53 0xa4017826e9a47 0x2a84696c65d1a57) (w 0x74a697c2f105d6 0x34ce1458d31850e 0x2bfc1ed891f0a05 0x16dc6754d3588ba)))) (q (q (q (w 0x86c4af4d37849a 0x106c1aa841c92bf 0x10761ac84188837 0xb4c51880570639) (w 0x924126826a9463 0x103c28f4d398cba 0x9bc02982309a77 0x34fe2c786589a7b)) (q (w 0x19624ebc5ad13ad 0x174269ac6551a6a 0x57a6a0c5530b5a 0xe74260415f80b2) (w 0x35165b58c589a87 0x1b5c12f80410625 0x15aa020c20f10fe 0x13943ef4d47841e))) (q (q (w 0xe3c1c2887a9a93 0x35362ad85449a97 0x353e2c8855506b5 0x5a26a8c55906b5) (w 0x16e432f4d5380b2 0xffc32e84009aab 0x125424b87b887ff 0x355e25087b08803)) (q (w 0xaea6acc28906a1 0x356e16985e70166 0x35762008d571079 0x209a6afc39d10a1) (w 0xbaa6b0c7af092e 0x16ec4b44d6385a6 0x3596077800c92d3 0xd2a6b3c4970f69))))) (q (q (q (q (w 0x14c1354d69850a 0xbac05582ba9ad7 0x169432d4d6d85e2 0x196e2db865e8b4b) (w 0x35be01b80e70245 0x33fa6b5cd6b04dd 0x5ec0c086590096 0x35c62a9892c99ff)) (q (w 0x263431f84591789 0x8041374bc58c8a 0x24f43654d73840a 0x35de2af898c9aeb) (w 0x35725d7c1a3175d 0x197a6bcc48f0c8a 0x135c68d4d7b8b76 0x7d45ab4d7d89be))) (q (q (w 0x36060d6878a9aff 0x1fd24eac9d50b89 0x1fd26c1c7fd081e 0x103c2904d8580ee) (w 0xca40d988fa9b0f 0x36261ac84b091f7 0x11d46314d8b86aa 0x30be0278c2e98c7)) (q (w 0x24fa483c50b120d 0x16b4552493f8b6e 0x1b2e28986ca954b 0x1e4a4f4c51113d1) (w 0x12546ab4d8d9b02 0x286e2d68a1a9aaf 0x2582551c5111545 0x16d45fb49618b5a)))) (q (q (q (w 0xdae288836a97ef 0x328a63ac5bb18e9 0x3dc6884ca38b72 0x224628888909a23) (w 0x32ca3bbc5110eed 0x16e46544cb38a22 0x11260d984489953 0x35da68fc1cf1a3d)) (q (w 0x128c5c64d77839a 0x32962868ca4971b 0x29525b3c51316cd 0x1c0484a558b5a) (w 0x2407f408f811e 0x1434500409181fa 0x3fe15a8d2681fb 0x32ca3bbc5b90eed))) (q (q (w 0x16cc52c4a018b72 0x32ce0048d1e94b3 0x2cf268fc5131ae9 0x6d461d4b3d8b66) (w 0x349e0dd878a9877 0x278a6bac50b190d 0xa457749e38ee2 0x363e19d899495df)) (q (w 0x29ee43d852b14f5 0x14726c8c3dd0831 0x9241184d9391be 0x285a135c26b1ad6) (w 0x362420c4a17873a 0x365601482f09b13 0x2c026cbc64d0f45 0x2cec2b14b01881e)))))) (q (q (q (q (q (w 0x2d2460b4d998a8a 0x139c3cc4c1781d6 0x3676287865e9b37 0x1daa6cfc76f1571) (w 0x74a3b5ccc7123e 0x3840cc4cc79ad2 0x15e402d822a9b43 0x16c54a4da38af6)) (q (w 0xd3254ac949162a 0x2c842a84da58372 0x369e0fe8d6c9643 0x36a666281e50019) (w 0x36ae31f82d305d9 0x36b62bd83d70b51 0x2d22678ccf10a95 0xe742614b4981d6))) (q (q (w 0x36c61ce856e9b5f 0x22a6d9c0a902c1 0x36d61378d6b0052 0x326dbc0a901f1) (w 0x51c0064db99ad6 0x36f6054831c9b77 0x25dc399c7330639 0xa441a54dbf83a2)) (q (w 0x370e07482ec9b83 0x341a3a2c7450add 0x167432c4d07873a 0x371e0f08b4e9b8b) (w 0xd2a6e4c2490635 0x1640b04dcb8512 0x1fea63bcc77063e 0x24fe2c08583127e)))) (q (q (q (w 0x298a6e6c42f0bd5 0x31c3364dcf885e 0x374e0a784d89ba3 0x198e4f0866313cd) (w 0x15f218cc2a30631 0xac418d4dd58b66 0x376601882f09baf 0xac45a7802f05d9)) (q (w 0x37765ec86f89bb7 0x326efc93103a5 0x19526f0c0ab1a56 0xe144f74de38c26) (w 0x35924f7c487091a 0x304430a4d119a22 0x152230acd231bc6 0xd32608c5bb06de))) (q (q (w 0xac6ca4d65837e 0xe2c1c486449b2b 0xac415186168713 0x37960f282708717) (w 0x326f3c5b70afd 0x9346f14de99b2a 0x9342bd4deb8c2a 0x3bc1764dad9b5a)) (q (w 0x37be0f382ea9bdb 0x2e7e1768b9f05e1 0x3ea6f8c1e119e1 0x1914178811708f2) (w 0xd345ce820503fa 0x19326f9c31d0696 0x191255ec4bf157a 0x3dc1784c2b9856))))) (q (q (q (q (w 0x37de285865e9beb 0x30aa6fcc5110cbd 0x3d46494dfb8ab6 0x154c23c86449bfb) (w 0x16ec2b8822e9bff 0x301400645718492 0x38062c187b4980b 0xbc2701c46f0315)) (q (w 0x166c20c4e0583b6 0xbaa703c5d10baa 0x3940df4e09854a 0x1f22705ccc505e2) (w 0x62445a8e0d8252 0x19542e5863e9c1f 0x154c5ad4e118696 0x37045c98e109c27))) (q (q (w 0x18fa5c9c34b051e 0x83c3cd4e118c06 0x383609b8e0c9c2b 0x1ec270bc39d141d) (w 0x1e1a70cc0d70192 0x188c4004e1b8362 0x187c3ff4e1d90b2 0x1ef270ece1d0c36)) (q (w 0x1f0270fc12d026e 0x32c3fb4e218256 0x1fd23fbce190f52 0x22d270cc7fb1a1a) (w 0x97a711c25f1156 0x23941f74935926a 0x188441348e584be 0x389e30d87a09c4b)))) (q (q (q (w 0x16b42a24e298f3e 0x142c2178c869c57 0xe1c1c78906990f 0x1dbc2988906870f) (w 0x27941c3835b17ca 0x10bc28584d71412 0x34ec03b8886870f 0x38be03b83f29c5b)) (q (w 0x375a67cc21f19f1 0x9ec1a34e31843e 0xbe40d483449c67 0xf961f285a89c6b) (w 0x1e3271bc1f50aa1 0x82c139826504ba 0x1dc4ba4e3983aa 0x38f62fa8b629c77))) (q (q (w 0x207a71fc64d0a3a 0xada42fc9dd10be 0x8746eb4e418016 0x391615885ee9c87) (w 0x34e2478c8f10981 0x13ac37b4e4783ce 0x2c0e1838b029c93 0x66a4fdc33513f5)) (q (w 0x220c0cc419b91fa 0x13b427586f89107 0x293624e8a4c91fb 0x972724c4ed1c91) (w 0x3941784c9f993e 0x34726c1eb1c97 0x39462eb8d6c9c9f 0x3422729c7370a51))))))))) (q (q (q (q (q (q (q (q (w 0x2c822fbc5f70bfa 0x5c0ec45fd83f6 0xc7200bc25d04be 0xe0429042a98552) (w 0x394a684c4130b82 0x18dc28d4e539c92 0x126624c86f68c6f 0x13b4275840f13b5)) (q (w 0x88c18d49db89ca 0x279c68489da9cab 0x1dec4be88df13c2 0xd1c37286e70dd2) (w 0x2cec1ad49db8b06 0x19a435680169caf 0x396e06181869cb3 0x47a72ecb9d05d5))) (q (q (w 0x2f643804e5f81ca 0x22661e888989cc3 0x221628f81271109 0x74a731c07f04d9) (w 0x1c041b04e658556 0x13c43e34e678cda 0x39ae1da8b1c9cd3 0x26543c086351b25)) (q (w 0x18b45954e6d8c9a 0x1982317ce6d0c5e 0x154c31f41338266 0x35360ee8d4c9657) (w 0x162a736c5b70a56 0x4a43e3458b8cfe 0x3504124898c9cdf 0x17cc3b884369ce3)))) (q (q (q (w 0x82c139826c9ce7 0x38f671e864c9ceb 0xf1c220837b1525 0x193428f851d053e) (w 0x1c9c1888a3b097e 0x21a447989530ef6 0x2af273bc4e50d2e 0x9ba55ec77b12a6)) (q (w 0x16c432f4e7980da 0x34f669e8c749cf7 0x198273ec7271a75 0x17942a14e7f81a6) (w 0x3a0e1c9803a9d03 0x25400a837b0ddd 0x19341e7803f089a 0x6240c3851d0a3e))) (q (q (w 0x237c3bc816f02da 0x1b6c36b86910cea 0xcc409484f10622 0x4dc2728b40807f) (w 0x1a464718348879f 0xe361c9838d0ba9 0x289a6eec4111bb9 0x139c6184e858e3a)) (q (w 0x3a1e05d82d69863 0x166c2af8b730c89 0x206040819a9d13 0xc420cdc6030cad) (w 0x3842745c34505b6 0xb841874e8d8ab6 0x11645174e8f84ba 0x21fc36b8e8e9d23))))) (q (q (q (q (w 0xb6c16e8c9e9d1f 0xcac74786e30686 0x25ec1f0835a8687 0x4bc0994c9f8ba6) (w 0x33e0678e7e825f 0x3342099c4e50c99 0x364c3a34cd18a56 0x39fe13982609b27)) (q (w 0x195a747c0b3056d 0xdf42a84e938c12 0x8ec12085c50b86 0x14ac3048e569d2b) (w 0x1fdc3ee4e578b66 0x327e22b8c9e9d2f 0x3a6668a852d0a8d 0x2af274dc8ab04bd))) (q (q (w 0x4dc48684e5026e 0x3a7e1ce8a8c9d3b 0x15f261ec0c71879 0x15b2750c245049a) (w 0x83c2c1804113b6 0x9ec1a386e30e82 0x167c5b440418656 0xbc22cfc5d30baa)) (q (w 0x30c43f89db98fe 0x2da61a388d70dc6 0x2f7a63fc20f061d 0x27e189830f013e) (w 0x21ca515ca2b04d9 0x35ac6f04bdf8186 0x37860f38c9305d6 0x984188806d1749)))) (q (q (q (w 0xc425d2c87f0dae 0x114455b4ad795ae 0x182c2f782ed098a 0xc141a444c5854e) (w 0x2ade6b58d2e860b 0x20ea697cb111a69 0x36c006483b8c36 0x66c1c78afe9a6b)) (q (w 0xa5a751c92f1c22 0x165472b4ea584a6 0x156425786449caf 0x3aa63a1856e9d4f) (w 0x2742755c0771169 0x76c6b649d1873a 0x3abe3078d6c9d5b 0x62c0ea80c305e1))) (q (q (w 0x22f436c83129d63 0x2f142e846d9841e 0x18743108858978b 0x2174272884690b3) (w 0x3ad644385209d67 0x5fa75bc2231685 0x4f275cc31f048e 0x98a09ec6670d16)) (q (w 0x82c333c18b1156 0xbb419181d50186 0x92418f468b85d6 0x3aee114831e9157) (w 0x1c9c34b877b1c7d 0x8943c64e3f90d2 0x964137878c9d7b 0x966139806d03aa)))))) (q (q (q (q (q (w 0x335475fc50d0f31 0x3af675e879a9d83 0x3af221cc43909b5 0x13943cc4ebd9d82) (w 0x14742368a5c9d87 0x11a45684a5d9486 0xfc252eca5d08ca 0x1c9c34f87091c06)) (q (w 0x119c4ae4ad18e62 0x2576568852108d2 0x393a568c6250f1d 0x2e72701c14b12f2) (w 0x46417882011d72 0x3b16320863f022e 0x3ae65298eb903a5 0x3418f804d02fd))) (q (q (w 0x3b141c580bd1d72 0x380c18e89790546 0xf5a701cad1115e 0x18843ff4eb98a56) (w 0xcec3e247ff8c4a 0x3b1e2af8bc49d8b 0x34ec24789570c89 0x64c0e04ec98a3a)) (q (w 0x1ef428787c89d97 0x3b3e28787989d9b 0x27664ec84f11d99 0x2eec768c6210f3d) (w 0x380e7018ad11d96 0x1e72765c08504e1 0x1512769c7951a76 0x1e8276acb2b0bca)))) (q (q (q (w 0x3b6628e8ed7892a 0x1e8a76dc8690e4e 0x3b6476ec78909e2 0x3b7e2a987fc9db3) (w 0x1e72763c2911d8d 0x3b8e3ca8ee1881e 0x29b475e8127063d 0xc7a5eec1a117ba)) (q (w 0x3b961a58ebd848a 0x74a773c2b11da1 0x1904100800d1462 0x24c408b80e50c8a) (w 0x3b9c4bc82ed05d6 0x2162773ce0315a2 0x3b6c0c34ee98562 0x12543e888470256))) (q (q (w 0x61c093831c892b 0x125428e87310d3e 0x3ba468d82ed0186 0x1e3449d8322892b) (w 0x62c0c38cd5024e 0x30c76c87310d3e 0x4ac503493b85da 0x24ec2868494940f)) (q (w 0x3b9c77482ed01ca 0x25e40dd81bd0342 0x6ec3c58e0315a2 0x154c76a44959c06) (w 0x380e2ad85489277 0x3b560db850f0a09 0x70476dc1730639 0x3bae22e838a9dcf))))) (q (q (q (q (w 0x8045ce821d1c9d 0x190431f811705e2 0xc7c5688eeb055e 0x2b44774849502e6) (w 0x3b9c24a8ed50382 0x2e7a76ac4951daa 0x3bac7748641022e 0x6f428284c91dca)) (q (w 0xc7476a8ad1092a 0x3b540de85050992 0xe3c2584495892a 0x3b56320863f08ae) (w 0x1f52773c2f90f0d 0x21bc3d44d859b0a 0xbfc3d6486f9366 0x3343d342ff9366))) (q (q (w 0x1e1a066c4630fee 0x1dc0c549b3892e 0xae2777c0cb1ddb 0x51c0b98b830336) (w 0x5fc2ca80689de3 0x92400580b7045e 0x2de0cd86590572 0x3482779c6031571)) (q (w 0x1e2a655c19b1956 0x15841ad4ef58a2a 0x14b410e8a728ac3 0x393c0a58b45063e) (w 0xa8c15889790cba 0x3277bcad114e7 0x3bee5568ef99266 0x70456889791dee)))) (q (q (q (w 0x7f45ad4ef78a2a 0x36433286829dfb 0x144477b87968d07 0x3bfe28887969def) (w 0x1e6a780cef71171 0x3122781c79d0b1e 0x3ba47804f059886 0x187c3c74f019dee)) (q (w 0x2162784c7a11e0f 0x92411785731ce6 0xc6c4998659028e 0x281a785cedb063a) (w 0x3c2c0e04a0789ce 0x145428685111e02 0x14443cb84951dee 0x2de05b831c9def))) (q (q (w 0x92432b84c9063d 0x74412489849e03 0x1cce399831a930b 0x82c785c9350a3d) (w 0x3c3632c831f09be 0x167a658ccb10e61 0x2f04122860d1a5e 0x2f0632e88ab063e)) (q (w 0x8ba697c4af123d 0x22ac26d805b0aea 0x195c18e86590dc2 0x70462584fb029e) (w 0x16c2ba83be8dc3 0x66c32c89d309b6 0x312c27d814f0cae 0x15d613d8a68877f))))))) (q (q (q (q (q (q (w 0x274e32e83b90af9 0x3bdc28b83bf0381 0x2b444bc849508c6 0x217c658852094d3) (w 0x123c2578e071dc6 0x19740fe82010c8a 0x147a703c1d50f1a 0x2f04771885f1962)) (q (w 0x2e74455865909be 0x1e3418f820b1c0e 0x3a242e84cb183aa 0xbb465882f09c0f) (w 0x6845348193032a 0x29a656884951dee 0x145c0ca8ee905d9 0x29a456884631dee))) (q (q (w 0x1a2e03b868a9963 0x143c24a8a690dc1 0x8a430a46e19962 0x178c2a54615863e) (w 0x9c24484530c2e 0x4841c9803b004a 0x234c0e681d10cba 0x219c28b84ab0c82)) (q (w 0x52c0a381710a2e 0x219e0c981c1029e 0x141e2ba85071a75 0x34ea534c27b19bd) (w 0x28ea609c40f1826 0x17942bf4cb1873a 0x219e77b88669d13 0x171c42b84e51085)))) (q (q (q (w 0x21fc46f87530a3e 0x3b8c42f825f0d86 0x3b0c3d14f0f8f1a 0x1c9c789c51f1e23) (w 0x122278bc7091e2b 0x179c78b8b471552 0x102420c83590c2e 0x1e54787855d0ba6)) (q (w 0x1e341058cd50cba 0x19042a685170956 0x2aa628b84ab11a6 0x2aa4787c50b0f2d) (w 0xc74122821d0492 0x3bdc0d081b7063e 0x219e43381d10dc2 0x2aa60e085130f2d))) (q (q (w 0x304a433c6e110ce 0x11844b94f1784f6 0x3c6e0c4878a9e33 0x1e34771885f1e15) (w 0x35266a487e89e17 0x3c763e6833b10ad 0x3c7e3e6812b1085 0x34ec790c8e1114d)) (q (w 0x147c2a98ee29e47 0x1ff2792c8690e4e 0x153478b8a9705be 0x3c9e3c68f250316) (w 0x1e34771885f0d21 0x49c5858f27152e 0x33543c58f250312 0x1904788878d0f2a))))) (q (q (q (q (w 0x6840db88d30956 0x219c77b85170f26 0x2aa43708f0f036e 0x1a7c5ed46918dc2) (w 0x147c1058731063e 0x1e82433cee31e16 0xcec3174a978c3e 0x1a463488f089553)) (q (w 0x2a025edc6e10f2d 0x3c2e311879f0c06 0x33543c7878b10ce 0x2dc18f4f0f8f1a) (w 0x16542b088d2816f 0x3bc46e4873303a6 0x195c32c860d016e 0x30740e08f0f09be))) (q (q (w 0x6845ed84ab0a26 0x2de78486911dee 0x37222b0c8a10dc5 0x3c5c26f8659130a) (w 0x12ac469892f0a9a 0x1a467428c7a8b2b 0x332a2b0c5610691 0xe5c25c85810ace)) (q (w 0x62466785751a76 0x21a4384897d11be 0x1b8c37386e90416 0x197413d8347135a) (w 0x137c28f456780ee 0x24de0ea89369143 0x2e34665c43b1715 0x3a446982b105e2)))) (q (q (q (w 0x1e5c2858dc30956 0x1b8605b89790dc2 0x370a5c6c61b0f3d 0x1e84742cb8d0562) (w 0x2de5ed86e1016e 0x20ca370c69f18f5 0x29725edc7c51552 0x3bde7888ef1826e)) (q (w 0x1fc2787cad10f2d 0x143c3c54f258c4a 0x3ca619587a29e4f 0x1e42795cc1d03a5) (w 0x4ac52e4f2d816e 0x1b52798c7c11e5f 0x984199833703e6 0x1b0c37483470692))) (q (q (w 0xcde788851c8667 0x1e62799c8690e4e 0x3b4277bc50d1dee 0x180c5954f358336) (w 0x277c310879f1e6f 0x3cee751879e9e73 0x6840e08ef70c42 0x3cf60c18f2d0f2e)) (q (w 0x38fc14e88b3146d 0x3bc43e48849007e 0x2da2459cd1b12da 0x60c66a81a11e52) (w 0x288c6c88d409e53 0x3ca413989df1d4e 0x3ca671f81889b23 0x21a43938e3f1d91)))))) (q (q (q (q (q (w 0x36466c8878c9d93 0x145c0e084fb1e69 0x3cb479e8d910306 0x28da6c8c7971e1e) (w 0x1b8c43486d715ae 0x1f1466d8329068e 0x34bc4974ad78306 0x2da431088110336)) (q (w 0x365a408cad700ee 0x1b94320877b0bea 0x25b449c8347091e 0x68428b81b71a36) (w 0x2eb256bc78b0a1e 0x1e2c0db850f1a36 0x197456b89df0f46 0x18843e74ad78342))) (q (q (w 0x34be194878896d3 0x365e414812d0f89 0xc443c4812d0f31 0x34bc1a386e30dae) (w 0x654176829d1e72 0x6843c581b70a1e 0x3cb46c88ef515ae 0x35b256bc7971e1e)) (q (w 0x22bc3cb4d2f83c2 0x174256bcad71b23 0x45c5bb4f2d83fa 0x2b5c3c94f3585da) (w 0x3ce6288879495af 0x1e6a73bc32b1ced 0x3c2c668885f117a 0x188c3cf8e770f46)))) (q (q (q (w 0x4dc755869b0d82 0x142c79c878f0f32 0x18a4289851119aa 0x356c5c54e778956) (w 0x370c469864105e2 0x12ac73b80e91717 0x7541784e778f1a 0x23cc1958e9c9e17)) (q (w 0x16044e88f029e7b 0xfbc58a8d189e07 0x2c442e98409190a 0x277c79e87a31e06) (w 0x1e7c4ed827304f6 0x1d0c360870d0c36 0x1e8475586970d36 0x3c240748f390f32))) (q (q (w 0x68432e87911cee 0x1e342888cd50a16 0x2de56b8513016e 0x1b6c1a382570625) (w 0x187c3e842578dd2 0xe6424c4d198f7e 0x12665268a8d0a3a 0x126427184e10ded)) (q (w 0xa746e14499949a 0x1b044ed4f038622 0x2dc3c54f3f8d36 0x2de3c98ad70a26) (w 0x2b5e1588ddb1df1 0x25e453989331c9d 0x31ea539cd911e1e 0x6b43df83330cea))))) (q (q (q (q (w 0x4ac2738a5c8667 0x14343cb87990f12 0x29765398795035a 0x192432683cd0e99) (w 0x1d366e481d2879b 0x1d363a6898503a5 0x33440e9821f130d 0x29ce2a685c6930b)) (q (w 0x3be624785190c8a 0x1d360cd874d0cb1 0x26127a0c75d1df1 0x1cca4c2ca71183a) (w 0xf8c5b94f438556 0x2c2c0bd81770c82 0x12b46554b0b8176 0x29ec6144cab925e))) (q (q (w 0x19745958645095e 0x3cbc3e74a7b8aa6 0x87418f4f2f908a 0xc1662483049e8b) (w 0x3d1e003800902c1 0x25ca41dc83b1079 0x20f6091811b08b6 0x167a7a4cb9d0639)) (q (w 0x13d45a888670712 0x91c122817d09be 0x197458581d3063e 0x156c1044247829e) (w 0x6b4123459f83aa 0x354598800c848f 0x19d40c4818b0132 0xb1418486c30da6)))) (q (q (q (w 0x6b42b089ad04be 0x35da184c2d900ee 0x9cc4ef800d168a 0x91c0f78a530612) (w 0x40c32e831f0416 0x25e4314807707d2 0xefc3cb878d029e 0x3d22123c3e912f2)) (q (w 0x3ba434543bf829e 0x53c369c78d035a 0x2dc78782470f2e 0x60c52e83e90a2e) (w 0x1d365c1874c848f 0x20f23e7c4f10f9d 0x39455682f1004a 0x9cc6bb89de907b))) (q (q (w 0x3aec0e981ef0612 0x1a2c151865d043a 0x2f8418f820b035a 0x60c1f485170c52) (w 0x32433c00d0f1a 0x157c7034b0b9e8a 0x7bc184827313be 0x18a43c681030cba)) (q (w 0x25e4585430992f2 0xc7c10583089617 0x1e343458b0b173a 0x40c5f08867035a) (w 0x60c52e83e90a2e 0x91c787883d12f2 0x20f40064309816e 0x1b4c05b815b02ba)))))))) (q (q (q (q (q (q (q (w 0x145c1238f0f0612 0x1e5c0c18a5d07d2 0x1c0048168848f 0x1a2e09b87908613) (w 0x1912369c6250fe9 0x15765b9835b0aba 0x20f60d68ef70f21 0x15741ab80bd14ad)) (q (w 0x2dcc5c8886796e6 0x91c41e879694af 0x219c05e8e5e907b 0x295c5298b730aba) (w 0x219e05d811a817b 0xd6a41ec83d0f29 0x2dcc320860d1d4e 0x297627f8ccc94af))) (q (q (w 0x2e545e44b0b94ae 0x2dcc60e86450c82 0x2e0e7468d2e9663 0x2ec67f4b9583a6) (w 0x2c2c59884ff172a 0x3c3c12380b7107a 0x2f4771895c907b 0x1e3403b83e9035a)) (q (w 0x5340a48e4e817b 0x13e4032817c8293 0x219a0a4c0bd0292 0x294c17881d3004a) (w 0x302c0bd486781ca 0x2f427c817d00c2 0x145c0a4886711d2 0x2dc787883d07d2)))) (q (q (q (w 0x202a030c7970306 0x22cc68d81ad1e62 0x13c479440bd835a 0x25b43c487a30252) (w 0x1e340c18cd50f22 0x2f605e850d035a 0x1e240a4c4e71de1 0x6b41f4c7910f32)) (q (w 0x16746a0483d8a1a 0x22ce2cd865890cf 0x277c4338b3109ee 0x1e343c8881104e6) (w 0x2f441e8517035a 0x1e5c0c180611e1e 0x13947784061848e 0x91e3f7884e817b))) (q (q (w 0x3ce4030c0611b21 0xb7416f8e3a8fdf 0x1b8c17286bc9023 0x20441a486bd92e2) (w 0x219e03b81ad107b 0x49c2048a99063d 0x62428f81d30b02 0x19d446f80bb0c92)) (q (w 0x1b0c3fe811f0ef6 0x17d478b80c30d7e 0x7bc0fd8e3b04c2 0x158436a81f30c82) (w 0x40c32e83350672 0x2ee03b8867035a 0x2ec2b38a550ff9 0x219c3fc833309ca))))) (q (q (q (q (w 0x1e3403b81ad0206 0x29c42ca81d28177 0x200c60e88d31dbe 0x2ec25581ad10ce) (w 0x2ee3c684ab0a16 0x184199c50b0f31 0x110457a858a8ac3 0x102c20686f917d2)) (q (w 0x1dec393851d0a3e 0x139434b886912a6 0x62409a80ce8acf 0x27ec62085670316) (w 0x9d413d8077035a 0x1e3c311833504ee 0xb7c57389948acf 0x1dc0d68ec90316))) (q (q (w 0x13942b3878f0c8e 0x3cac4ab45678956 0x174c2ea88ab0abe 0x2a24455458b8cba) (w 0x212c69184df073a 0x2614301819b1a42 0x288a2cac85710a6 0x21a4393851f0812)) (q (w 0x255c2af874c90cf 0x137c433474d91a6 0x12ac31185950e9a 0x3502433c69712a6) (w 0x1ff4320874d0ca2 0x219e25588671006 0x162c3a684091141 0x1b0c4a988df0b2a)))) (q (q (q (w 0x188c17282630d7e 0xc7c10584ab0f1a 0x62c0c481270f1e 0x159c3c6807710ce) (w 0x9ec13981ad0ac2 0x2dc03087ef0176 0x118466540bb8f1a 0x234c320811f0562)) (q (w 0x3a417882ed12f2 0x142c05b84ab0176 0x1a0a05dc7a100c2 0x186c41745618036) (w 0x162e1b78d148acf 0x16563c7861f0175 0x98409a81310ac1 0x1b8c434887f0312))) (q (q (w 0xbb22b0c34711ae 0x3a142ca474d8562 0x1e4205dc0610176 0x18405d81ad1cee) (w 0x1b8c74545959e12 0x1fbe34b886911e6 0x219e07484ab1715 0x1e82455c2a71b85)) (q (w 0x2ec030859510ce 0x219e30f87f88b2b 0x187c3f849858a16 0x1c9c24c83049447) (w 0x1a5c43489530dc6 0x288c7558327064a 0xc164c281ad1e72 0xd1424c82bf1891)))))) (q (q (q (q (q (w 0x254c37187270622 0x3aac34b886911e6 0x187c3f88561026e 0x2614182891100ee) (w 0x40c2888463035a 0x126462443058f1a 0x21a4393869712a6 0x3aac79f81ad1d56)) (q (w 0x1e441928f3900ee 0xc1419980e9035a 0x1e3403080bb0b2a 0x1a5c4798f028933) (w 0x1e4409b8f391d56 0x6b43c683330932 0x18405d8595060a 0x19742958df080c3))) (q (q (w 0xc161b784888177 0x126628685150fbd 0x12643ed850f1051 0x158631287968933) (w 0x1e322cacf250f2d 0x1974634491199aa 0x1f5428787f8930b 0x2a260d987889447)) (q (w 0x195432b85731b3d 0x3bec15887e48ae7 0x2e7a3f2c7dd0c42 0x38472781551e8a) (w 0x20ea54cc9790fca 0x18454c483b90b2 0x29da42ccf0f0f22 0x17d43f18583081e)))) (q (q (q (w 0x234c320854d1ae2 0x12ac28985110fb6 0x35c45de87e29533 0x144c3c54b0b8a9a) (w 0x130421184be9717 0x149475486be8847 0x21625cac1d504ba 0xc7242cc0611716)) (q (w 0x118408f4bc98556 0x15765b9855d0c82 0x2f8641585831059 0x1f1a5f4cd3b10a9) (w 0x13ec32c4b6996d2 0x31a628a87949817 0x36aa665c1b30f89 0x210253dca7b0aa6))) (q (q (w 0x17aa67fc85109ca 0x24bc5618acf18b2 0x214c07086031c22 0x2cc2567c50f0ffa) (w 0x2b3c6a0859d0b36 0x150a598c6210c4a 0x2d7c2a98b7713ee 0x35c628a865d0a5a)) (q (w 0x2cac32289f71d01 0x35c46cfc5531c9a 0x38417685150cba 0x15742c88d409be3) (w 0x277c56880e11be2 0x1e8405b879704e6 0x1843c587970c3a 0x1ffc76f8e108abb))))) (q (q (q (q (w 0x35c22c8c5bf0c4a 0x2a543cf4df19e6e 0x163c2df86211662 0x164618585911be2) (w 0x171c55c8c9b0ea5 0x3844497854d095a 0x1fec107839d0c06 0x288c3fa8cd1081e)) (q (w 0x143c28a86250ffe 0x316429985ea8fff 0x180c5618e11125e 0x384178879f0a1e) (w 0x18942c88acf0ffe 0x181c59545918c42 0x145453d8d708fff 0x145432e8d9f01c2))) (q (q (w 0x146a511c0e105da 0x2e9439387791c7a 0x214c19584e5081e 0x1454417885b108a) (w 0x14cc55c4a7b8a1e 0x2b3e320863f095a 0x150c31d803b0245 0xdc453d8acf0bca)) (q (w 0x288c7538e4d03c2 0xbc417681d5053a 0x19742c88ad101c2 0x22bc28785150c42) (w 0x1e3442c87970aba 0x1843c580b700c2 0x2a92030c0611716 0x1843c940b7990a)))) (q (q (q (w 0xdc6303863e80c3 0x18fa1ebca5b07ad 0x69c3e1455d8bca 0x21661078a848b23) (w 0x289a511c4e70f85 0x1d145464a5b89ce 0xe8c2614745841e 0x23e43244a7b826a)) (q (w 0x2b3e0948188950b 0x188c3c74b31834e 0xcce1998796974b 0x296c0d386e10e45) (w 0x1e7a642c0770dc3 0x1dc5984c9b974a 0x203441587e10f96 0x1dc0d38e0e9663))) (q (q (w 0x202c41487df0f92 0x367e0dd834c9ae3 0x37c6409820f109d 0x1db2703cd9f00c1) (w 0xc1271ec6550c16 0x17bc156800d01ce 0xeec43e805d0856 0x19541f0806b0a06)) (q (w 0x74c116860b0cae 0xd340de8291051e 0x142c0b1834b0a16 0xd340de808f1176) (w 0x381c64d80611726 0x393e2e3879c860b 0x397e27386d118f5 0x397c433c867108d))))))) (q (q (q (q (q (q (w 0x22ec73bcd190a16 0x3c3a740ccd5125a 0x3b8c740892f0956 0x1e42742c1a1037a) (w 0x3a141a64e159c2a 0x1e340308e07060a 0x7f42a243059936 0x69c3c44e07840a)) (q (w 0x3a2e0e88d229d0b 0xd2c1478f430ed9 0x32ac7808d229d1b 0x381a754c6031a42) (w 0x1ccc69182950bca 0x7b46cc4e078cba 0x195426485e51e8e 0x24c4772824d0cb2))) (q (q (w 0xd2c7548e07039a 0x3a340dd81bd0cba 0x18464d8305069a 0x381e34f8f1a860b) (w 0x21743e88c79108d 0x47a63cc813109e 0x182754c47f08e6 0x4a44c14ec9869a)) (q (w 0x204c42e87d10fce 0x2cac30387669307 0x18464d8cb50696 0x3ba663d8d708ecf) (w 0x187c31686dd0fe1 0x1dec3938c790a3a 0x3ba434b886911e6 0x24b445d84f10a16)))) (q (q (q (w 0x33543b387a30f12 0x3b240d081bd0376 0x1b76182878d00c2 0x212a3b3ce850f15) (w 0x1e3a63cc80f041e 0x1a7c130818d05ca 0x22943ce418d922e 0x3bde3c8879b0f46)) (q (w 0x3c061398ee319aa 0x3c0e40a88b50fd1 0x2a6472f8e0f0f81 0x1a7c5988d711e06) (w 0x142c68d851f0e62 0x3a0466a8ee31e1e 0x6840de81bb1dc6 0x1e3403086dd1d92))) (q (q (w 0x187c42e46dd860a 0x3a340304a999006 0x1fea598c6dd1936 0x24b2740c7a313ce) (w 0x2dc273bc7971cee 0x234c322863f0bca 0x197414a8733040a 0x3a363ae89e696e3)) (q (w 0x20e43ee8837031a 0x2c2c3f44f179236 0x6344be87db0fc2 0x346c28f87310e56) (w 0x49c78b850b11a6 0xd2c1398b711dca 0x12547718cd51cee 0x3b240d081bd0376))))) (q (q (q (q (w 0x18418286dd1662 0xbc20c6cc9b0f1a 0xd2c030430581c2 0x182c26286568dbb) (w 0x2a1c00644c59076 0x140c02e845708a2 0x19541f0806b0776 0xbc415282d30cae)) (q (w 0x142c0748dc302c6 0xa9626281d280d7 0x8b4152806b03a5 0x2e4c36e828f0522) (w 0xd340dd808f144a 0x369a035c061031a 0x30b469182950c06 0x137c49b8d6c845b))) (q (q (w 0x8b412686591a42 0x8b661682730f1a 0x148409484690f8d 0x19d446f81890316) (w 0x24a449588bd0d86 0x9cc512879b0f1a 0x1ac771834b045a 0xd340d081bb19aa)) (q (w 0x8b63c6818d00c2 0x237c543c8a10cb1 0x98414a86c3049a 0x3a417881d503fa) (w 0x6ec66a81a1045a 0x1e341a6806b1dc6 0x1840c6834b04e6 0x8b64ba878a80d7)))) (q (q (q (w 0x3cd4585c2d31655 0xbb433a8bd29663 0x24ac45e82a70d86 0x260a5b8c9291076) (w 0x98435f88f3171a 0x3a445582f103aa 0x6843cd8b3116e2 0xd340dd878d19aa)) (q (w 0xa3c14881d3144a 0x1840c686dd04e6 0x1dc3eb498380d6 0x7f41784b31900e) (w 0xd2c1398ef696e3 0x260c7718d9f19aa 0x1ae030878d00d6 0xa3c3b682a30e65))) (q (q (w 0x1ac030818d0696 0x5747a28df29307 0xd340dd80e51542 0x37aa64dc9791df6) (w 0x25e477d8c9b0562 0x6ec07485170696 0x34ec3f14c9b869a 0x19640c484df0fb6)) (q (w 0x93433a88df024e 0x9845ce86c31dca 0xbb417881d503fa 0x6ec6168cd51936) (w 0xd2c1a682730342 0x1ac030818d0f1a 0x13c47164c9b9306 0x20e441f87c7104e)))))) (q (q (q (q (q (w 0x1f746d3c0c301d2 0x27643f44df381d2 0x237c093851f0312 0xa543618ee50cea) (w 0xbc40ea81fd04c2 0x9cc1a684951be6 0x3b8c66a87670696 0x28944c18c9b1b3e)) (q (w 0x1840c6878d00d6 0x1b0461288bc80d7 0x144c787418d8d36 0xfc41ae8d149307) (w 0x28da4ecc69b0e1a 0x7b45084c9b834e 0x15f411589d7000e 0xa3c32c84c7123e))) (q (q (w 0x163c32e834b0522 0x1e2463d878a9a2b 0x1b0c33a8d7119aa 0xf542be820b04be) (w 0x19540e986110a06 0x9cc148828f0cb2 0x19742c78d150696 0x18463c68cd50342)) (q (w 0x1e8c1988e3f1e11 0x1e2c3c88e0f0f12 0x684787850b1a36 0x6ec308878d19aa) (w 0x1840358ec9037a 0x383c77487c08c23 0x137c4ea88a89a2b 0x21a44be87270a3e)))) (q (q (q (w 0x1e2c68a88a98d36 0x6f40d08f0f0a16 0x3b8c3c681bb19aa 0x27624eac06104e6) (w 0x171414a882d040a 0x137c32c85810b2e 0x1c9c130851f03aa 0x1a6c434897d0d82)) (q (w 0x1e340dd8cd50342 0x1b724ecc2731dc6 0x1b76764861113aa 0x1e2c398869f1a29) (w 0x3c3c2858d1b0a3e 0x184436e8ee319aa 0x3b240dd81bd0342 0x204a308c0610f1a))) (q (q (w 0x271236ec7f10c3e 0x234a4eac65507aa 0x1e5a68ac5170aa6 0x39de1a68e3f892a) (w 0x367c5c98d150a16 0x3b2648b825e9a2b 0x3c5e76487310a39 0x97c36186751e35)) (q (w 0x184468a8f089e4b 0x134463b4d1580c2 0xa545a5821f1d42 0x19745128d9f0696) (w 0x3454308806100d6 0x8260ea82089e53 0x27d2795c4f11a75 0xc7c786820b0b02))))) (q (q (q (q (w 0x22a40c481271e3e 0x245c34f889e9153 0x22a468d851f0e62 0x289466a8ee30f16) (w 0xd2c139834d0342 0x20e44ec8bdc913f 0x195a454c5650ffa 0xc6c26484d11d12)) (q (w 0x132632e831f130e 0x171409385811e19 0x6843c588a90312 0x3b8c28584b5069a) (w 0x21fc3a986c30cea 0x3354264820b04be 0x38fc1a582730f1a 0x227c285834d039e))) (q (q (w 0x184468a8f291306 0x1326030806b0f1a 0x18461768aad1a69 0x227e1788e0b1541) (w 0x22a62c78b350ca9 0x1e2477487250fad 0x23cc33a8d711e06 0x98466a86bf0d86)) (q (w 0xa3c45446bf99aa 0x3a844ea86589153 0x1afc4548295049a 0x370c178829d03aa) (w 0x1e3432e851701d2 0x684512806b1b3e 0x13241a58273069a 0x237c28f46bf80c2)))) (q (q (q (w 0x96c20486c31153 0xbac10589d703aa 0x131c48f82d30afa 0x196432a81d309be) (w 0x6843c6865d0b1e 0xd2c1478273069a 0x30c0ea822c84b7 0x9cc0d082ed05d6)) (q (w 0x1e341a68cd50696 0x8b603084c91b3e 0x172c15386451075 0x97c10589d303a6) (w 0x1b04147850b04e6 0x6843c5818b0d36 0x227c061811719aa 0x39bc404498385e2))) (q (q (w 0x275658581d2930f 0x237c0c48ed9130d 0x1b0c13049d98cea 0x275466a878b13b2) (w 0x96c116898303aa 0x9cc0d08a25051e 0x367c1a68cd50696 0x1e34030806b0992)) (q (w 0x20b2116c6bf0a16 0x14841f789d91df2 0x6847718d270a3e 0x1d4c46f870f19aa) (w 0x75413086c310fe 0x131c308889f0cb2 0x93475089d3072e 0x142c1168295048a)))))))))) (q (q (q (q (q (q (w 0xd2c1398cd50d7e 0x1e346cf834d144a 0x184264806b0cba 0x87c63b8ea0845b) (w 0x145c6e182a303a6 0x2f8c18e425b8cba 0x134475044c7955a 0x96c2638b9d1696)) (q (w 0x8b45128d9f0696 0x184264806b0cba 0x96e0748b18845b 0x13241168d9f0a2e) (w 0x2ec6b644c780c2 0x13460f082ea8177 0x78452981cf0175 0x1ac26484c70a16))) (q (q (w 0x17143ce406b845a 0x57430a40bb8b02 0x1e32263c517001a 0x191426384951be6) (w 0x7f45a782f1022e 0xd2c0d08291040a 0x25e4512825b069a 0x7345298d9f00d6)) (q (w 0x184264822d039e 0x8b631287fc80d7 0x271212dc77913c1 0x3a8432c86550756) (w 0x19741a58295049a 0x182c69144958a1a 0x144478744c783a2 0xa3c15244c980d6)))) (q (q (q (w 0x13245c985110696 0x582152c06100d6 0x3cba308c31d1266 0x32ac3c586158c42) (w 0x227e7788f308d7f 0x3b04420818d1c1d 0x375c495889f1016 0xd340d086bf0c26)) (q (w 0x289432c865509be 0x30b428a85110f1a 0xa541268495048a 0x143451282a50696) (w 0x1e5c03084c900d6 0xbc2152c06b0a22 0x8140fe8645022e 0xfa224ac34b069a))) (q (q (w 0xfa628a87670a1a 0xfa44bc8ad71075 0x28942888ef5092a 0x1ac03084c9054a) (w 0xa9603585110f2e 0x1d9a1f4cef500d5 0x227c3cb4495944a 0xfa473b87670f32)) (q (w 0x144428a8a251a36 0x1ac28682a500c2 0x1ae30e884680c3 0x207a152c1170699) (w 0x1eb21f4c7b7036a 0x1e9a264c1ad0356 0x2152309c1ad036a 0x66a35fc7fd0c3e))))) (q (q (q (q (w 0x29c244fc6031daa 0x1e5a495c65d174e 0x260e44f89799da2 0x3644288825300c2) (w 0x6ac3c349c58a22 0x94c0308d6493a7 0x27d66d982ec93b3 0x2c2e0d581a70f49)) (q (w 0x2c2c3d381b10f79 0x1ebc25088308363 0x20c430e88269617 0x2e9e30e8796966b) (w 0x29742ce828f1381 0x128440949c18cba 0x1ed4250884e94bb 0x1a7c758826097bb))) (q (q (w 0x3b8c5434c77922e 0x150a4e0c9c1049a 0x182c176852d0906 0x195c69f85cb05a6) (w 0x14722e5c65d0cb2 0x172c262487790ee 0x2e4c0e9887709be 0x27041298061052a)) (q (w 0x21c2262c34b0e62 0x137c32286591902 0x3b8c290851f091e 0x1d742628291040a) (w 0x9cc66a8c770e62 0x276412980610696 0x1e2c129806113a6 0x20d2262c9c50f26)))) (q (q (q (w 0x227c768406b80d6 0x94c0308797115e 0x6545b845cb8a26 0x1e224e0c34d0696) (w 0x386c3c449c59b36 0x1312543cda513b3 0x2b0c56b44c58b96 0x30d41248b148b97)) (q (w 0xcde25a83369587 0x1e1a56bceff0f29 0x32063c881371416 0x32ae3dd84a110b9) (w 0xcca52eca5d0f55 0x142c6814d15915e 0x39a441f4d279aba 0x326a69acd1b0a16))) (q (q (w 0x13c43e84d3f8196 0x1f1427888329ae3 0x274e4e9878a9b37 0x334c6f9cc770f15) (w 0xcdc56bcad70e62 0x3bd47998c8099a7 0x18466984630a2e 0x21da669c4b504a6)) (q (w 0x10046558ad709ca 0x1006129806119a6 0x9cc56bccd51be5 0x1e2a705c73119a7) (w 0x382c28887971902 0x94c03087310d3e 0x215c63b8f409903 0x3b8c28f84e51a92)))))) (q (q (q (q (w 0x335419b848f16ee 0xcda705c4b504e6 0x382c28887971366 0x94c03084011902) (w 0x142c3ef4c8184e6 0x30623eecc770fba 0x3bd43d988351d82 0x1a7c669850d0a22)) (q (w 0x306612980610e62 0x18843ffc7ff0f3d 0x1484771828f03a6 0x1534771894699a7) (w 0x123c24b8d7916ee 0x18463b875d19a6 0x1e2c231827304a6 0x306466a8d150666))) (q (q (w 0xd2c1a681a11902 0xd340d08c811d7e 0x100469349478696 0x94c030848f0c8a) (w 0x3b8c2868f108803 0x152260cc5210a3a 0x2b5c28880fb0062 0x2ac2008c190e62)) (q (w 0x7f410282f105d6 0xd2c0d082730522 0x18432e8947069a 0xefc28b440184a6) (w 0xefe147833308c6 0x53c19984630a2d 0x6fc1df82951dca 0xd34200825300c2)))) (w 0x3338696 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(11,91284746309640615218200616),(16,128450951049373550557331463),(31,4611951758295341195293),(32,37783101309038718284587040),(33,827043686533867342118183862342),(48,14966702233),(53,136354073329754),(64,549698273850991244331344609422),(71,113261375897743),(72,963870386419859607),(79,6368958884011645846577117779017768),(81,127242468005662085500534803),(91,9187564045973751161032),(93,1657456620173131824),(94,4612095893826194112543),(96,54407565543407564495143048),(102,6715326495140123959319),(103,1751930493697449994),(126,1058466322915647686),(127,134156727574675),(151,1751932692720738310),(153,1711436585662898236),(158,27202970889757340920266758),(164,3357699267020460384285),(175,7490215850328657715346),(177,981886983952629915),(178,986406526565703831),(198,10589300351865197027342),(205,139104933011676),(216,86871888822305),(229,222104838832168),(260,1044931881915711527),(278,131953610063959),(286,386576056749472643801173466243810168381466),(291,9150639005139001606187),(299,1059696320886729280101571313679),(300,130845172359183),(301,15200680128819680215100),(309,71939831077705953421156518),(329,864788446912536744),(331,131954281685166),(332,1058442130840731787),(336,34456378341592113233592338),(338,119309964877975),(340,102816485163155),(355,4612082370932482768925),(356,114859759342597481028821024),(359,128150416794022560659816468),(383,1116998270905163831),(386,100616455315609),(388,981886983952621703),(396,842273747780321434),(409,5111719403644543204054268107243567),(411,1585405613407141920),(417,37781330205429361757511722),(425,220457719136328),(435,8191327264457543041159),(437,968391031765778567),(440,136905507012789),(451,1094502817254269082),(452,16711819465),(453,9298262511619103187123),(454,1085498365570318473),(456,119308287025286),(463,27506161805062804009533446),(466,7343049349592778218679346689310730),(486,7707625169460437423097580949741640),(487,37782289530698984778358806),(491,601710798849949524908637053062),(498,1135039063398908045),(500,1080969473886650401),(511,936862535504150670),(512,76170554752875507412615215),(522,132505379938511),(523,8966117537701803770003),(525,16107839694),(526,117112015798472),(529,856689267197407851383156326406),(540,599229478014840648822615654546),(548,562998336295403549),(551,119311173255368),(586,106113476534305),(588,122601586933790),(606,27808651527897041032445978),(610,1139533313552678959),(611,1139544312495554741),(612,105563317084191),(615,9187577560622870315190),(616,12282380457),(642,138553297944732),(643,34156139315207796238442528),(657,309519165923766793322409361440),(679,13577348635934797078569),(686,1121529913449144499),(688,1753143),(691,133054732378190),(696,131407545720970),(697,76473561196237182260134059),(698,13577312604387052888111),(709,1058473470210654343),(712,864776894657339423),(714,117660227911738),(716,160949132097932079029763121166),(719,1121493075581009959),(722,76473561182725833756344492),(723,76171219038350535755956428),(741,133603213631647),(763,4612231018310374096936),(766,4427691495237410521132),(776,8043622687134822138002),(777,86871619674145),(778,73148055569713327677636639),(787,1751966233395904566),(791,4612231004564197179424),(795,940940819941246109653683372112),(796,124523824041323385426673696),(809,626472924403076050965243756749),(813,15772401839),(816,213856219643910),(817,37783101309053563100954672),(818,216055242899462),(819,14206428078128464511811598),(820,213308745809960),(821,222652312666118),(822,224851335921670),(823,224853617901608),(824,3449143),(825,3023169),(826,3514655),(827,3547451),(828,309519165923766794971811274812),(829,216057524879400),(830,3186959),(831,218256548134952),(832,3350805),(833,25993897478173524536410118),(835,3449113),(836,3514649),(837,102260688543771),(839,3416349),(840,264946977058585738679398146062),(841,3547421),(842,3023135),(846,136905573982361),(847,3547423),(848,220455571390504),(849,216059672625224),(850,1801505829296980022),(851,1765477032278016054),(852,1819520227806462006),(853,1004405532986228875),(854,3186983),(857,3350823),(858,3186987),(859,3219755),(861,3350827),(862,6510814431904284138174343830298638),(863,136355549462640),(864,3481903),(866,34155991687194967395319822),(868,3350833),(869,968374535870169230),(870,1837534626315943990),(871,2629943),(872,157786093256736),(873,113261912186958),(874,36269877760486248263516184),(875,3383611),(876,32340979549718945017839630),(878,136351925583930),(879,3350845),(880,3948013102772724670478),(885,3547457),(886,3187043),(887,3099395317538511470598),(888,3187015),(889,218258695880776),(890,3219811),(891,222656742391880),(892,224306009833544),(893,3219787),(895,3318087),(897,181974812164168),(898,2842959),(900,3383631),(902,3481935),(903,3514703),(905,34457559077345613054541842),(908,3449175),(909,2842945),(910,2842911),(912,3514715),(914,11585118278274758623261),(918,3246987288378746650656),(919,8892402621749313249456),(921,1053945129088696492),(922,14161502355),(928,3383659),(929,3416427),(930,264948790484262715057731133471),(933,132506319511753),(934,133603213631638),(936,109411771653769707727052827),(939,1139544862318485724),(940,34156139261156903793066016),(943,3416435),(946,36272091640008663774887976),(947,10604478497),(948,1562766664964194318),(949,76473524208164645364777099),(950,132504104632497),(951,133605831188693),(952,133605831123122),(953,1508723469435748366),(954,1974494),(955,8634058129426297249996),(957,3416445),(958,589330189051624734467613622470),(962,999913480378237063),(999,1089956880120168541),(1006,71948988702333996212548325067297390606),(1010,7896048737293924712478),(1013,716150965162065966),(1015,86742825904327642453377050),(1019,963870386016215063),(1023,136905372377202),(1032,23878388113937700028153887),(1036,133055269830720),(1040,16174817455),(1053,16644980950),(1054,195614173281016867888986054670),(1062,8929278042715825545322),(1068,94904624852840169098043423),(1071,1080969475362529327),(1072,1504264403250921542),(1073,14832836817),(1074,8781650092016033931406),(1075,136354073067610),(1076,3383583),(1077,2629919),(1078,1445673074652561430),(1079,1116992773347090489),(1080,1117024659184681049),(1081,10551947470165694996502),(1082,783720354011013254),(1083,1585403418477559840),(1084,1292568830941724704),(1085,133606435258566),(1086,119311441690777),(1087,3383599),(1088,1585315452715278367),(1089,999901932352168090),(1090,5718905037998291935246),(1091,1589788262728384526),(1092,2892091),(1093,1445681871819456526),(1094,1117024664621293736),(1095,9150666055327558467782),(1096,8781623074816718921863),(1097,111610229284998),(1098,71939277598836844201033870),(1099,1094477526070509718),(1100,37480722275694266527842348),(1101,1058448728514674830),(1102,12550619179),(1103,1139547611231600792),(1104,193528878202912),(1105,100617059246215),(1106,309519165923712734181814820878),(1107,11806425149669892284448),(1108,235851418828832),(1109,1094492919233421465),(1110,8855139778499468304443),(1111,2031703),(1112,136355548889175),(1113,139104395952333),(1114,10551947470165694996494),(1115,10551947473466041819150),(1116,16644489303),(1117,16644751542),(1118,11142315338119512449038),(1119,1094477525801844870),(1120,1058470721632542810),(1121,999917878961823894),(1122,1364608281359892494),(1123,1288059732078305294),(1124,9335128990265130705034),(1125,19647258443765338347929626),(1126,37781330205429911647502367),(1127,1139543212648243404),(1128,1071984269831102639),(1129,136904768675993),(1130,1139547611231568050),(1131,19647258394216945615552526),(1132,3121505),(1133,8191322730618527359118),(1134,8191322730618527367321),(1135,3514721),(1136,2892097),(1137,176477790928928),(1138,24181431311148993462222862),(1139,3121473),(1140,120407060603014),(1141,102814874558598),(1142,3383643),(1143,2892123),(1144,27808651491857247890653210),(1145,3416379),(1146,2580767),(1147,707150362641645626),(1148,3121499),(1149,3394561233270834855965),(1150,224308761436232),(1151,118211460325578),(1152,986406530055225478),(1153,9335038906177552965786),(1154,1071957328440713386),(1155,1094495120471548102),(1156,1445681871819423758),(1157,120407194820742),(1158,1414228693312036890),(1159,138555109851260),(1160,113261375897615),(1161,136353267761230),(1162,117660630564928),(1163,3547439),(1164,106114617548960),(1165,138552827887740),(1166,100617260753046),(1167,139103053766856),(1168,9150404803113427607606),(1169,869293696008708268),(1170,106114953126063),(1171,213310893555784),(1172,136353804664890),(1173,9187523508080687636649),(1174,136351656951838),(1175,139104933011672),(1176,106115422896301),(1177,12550815883),(1178,1589797059895312398),(1179,50476047530134692224565262),(1180,3394597262067920928800),(1181,9187573055923932258470),(1182,102815008776326),(1183,500184299868763656465291255862),(1184,136355683762240),(1185,136352328237120),(1186,1139547611231699122),(1188,133606502391978),(1189,19647258394225192422604814),(1190,1071957328440713358),(1191,2892111),(1192,3246987288378477903886),(1193,3416411),(1194,133606435078322),(1195,1135044010932404336),(1196,1139547611231748312),(1197,2744607),(1198,3210093800228508655630),(1199,1085496717980590253),(1200,132504440135849),(1201,589326561757607511420547874950),(1202,990912328639307915),(1203,127556637876399),(1204,100617059385486),(1205,8191291231261269811339),(1206,1134992872366907451),(1207,9298212941231439749181),(1208,19647110820264355939139598),(1209,116560246309013),(1210,14508844000472858901004302),(1211,102816619602090),(1212,1982678),(1213,1085498366644265136),(1214,3481969),(1215,1135039063399211180),(1216,16107872465),(1217,139104932774040),(1218,71032730835103358228185226),(1219,7896044218846057586715),(1220,1135037413930401963),(1221,4827792908710909820252891741536394),(1222,76171219038350535755694252),(1223,8191322730068637335705),(1224,70730351788228314701971594),(1225,102816619380883),(1226,37783211921949166198521888),(1227,986406530055766216),(1228,118208171532426),(1229,98967926169768),(1230,1855518784631537696),(1231,19647258443769736931311642),(1232,76171219038350535755956427),(1233,18438037404183536125165574),(1234,32340684347767820887670790),(1235,11142315338119445266446),(1236,932341339932188806),(1237,113811198722191),(1238,19647258394225192691040270),(1239,71939277558301695017074823),(1240,71939720181062681064751242),(1241,10201276503),(1242,1418669620776599584),(1243,111611907031174),(1244,309519165923766777377276010522),(1245,932333094467453063),(1246,1071985919098314891),(1247,71939757236704607076925582),(1248,1004408832058007711),(1249,1071985919098216587),(1250,14631010397),(1251,96217938935951),(1252,9335052420824927125704),(1253,8191345281055680061587),(1254,3481963),(1255,1071952929991499918),(1256,109411771653779054783848495),(1257,10604445729),(1258,1121528810380296360),(1259,132506990543049),(1260,10470228001),(1261,11142657661718971670542),(1262,131945757810735),(1263,131953072807985),(1264,14020088508102268911676),(1265,9298276039463032750258),(1266,1094495120404332698),(1267,13577366650333239574576),(1268,118211393175694),(1269,7084252354570109820987),(1270,599230082440861446846909923463),(1271,8191349782456284315798),(1272,1080969475833340072),(1273,968389382498336903),(1274,65893209479055873278173322),(1275,977398780709625990),(1276,8966117539351138853014),(1277,1842040971433844776),(1278,8966135555399117086874),(1279,8781442908838840983698),(1280,118211392749710),(1281,999917328870744214),(1282,118209782145162),(1283,3357703755776613654550),(1284,999919527894032538),(1285,10551929440923711389721),(1286,1094498968359362743),(1287,27808651491856696322809878),(1288,130855911104678),(1289,70730351792736862400528588),(1290,11806479192865420607517),(1291,37782916841612276182507549),(1292,76171219038350535756062928),(1293,132506990420137),(1294,4169378540207890579470),(1295,13356005721448725102666),(1296,1121528814340014256),(1297,864776896603971648),(1298,12953297049),(1299,104576031414278396255133725),(1300,32342381650910976496230442),(1301,71937727887666724293689483),(1302,810744151671103634),(1303,72846562326914918312706221),(1304,134702725243019),(1305,157785824821280),(1306,3246987262537337356302),(1307,10551803340134145040406),(1308,118211594543254),(1309,1558314196654440474),(1310,589326561757607511420547948702),(1311,8781650092566124912779),(1312,190771442155552),(1313,3394610785512663023642),(1314,1099011914909311159),(1315,3246987262537337356310),(1316,1657386792527921231),(1317,1085498367248097449),(1318,1585333594590093344),(1319,228704593313824),(1320,71939757254709658328088714),(1321,100616656593031),(1322,75264524164654729448095776),(1323,139104932692121),(1324,9298253519816232632522),(1325,12765628834200219279389),(1326,1116994972370542650),(1327,1058459725509836934),(1328,71939794188743398680805580),(1329,999917878962176135),(1330,9150666055327558467655),(1331,4169450606598894059600),(1332,62266763971508573785415695),(1333,190771442090016),(1334,10551929453568162258970),(1335,116010759110803),(1336,16711876777),(1337,1657452763560935472),(1338,1121529913046130869),(1339,37783212016548400826384464),(1340,226505570058320),(1341,12765628834200420605963),(1342,8781695138458473447624),(1343,1071980970021150855),(1344,136905574195416),(1345,1139547611231781084),(1346,1562817797959811164),(1347,106113543634977),(1348,10469515297),(1349,1121529911972389045),(1350,12765561280205473407007),(1351,614085362801592058547415859383),(1352,9298276039463033012434),(1353,36272091640008665385730100),(1354,8966180598540001484974),(1355,2031671),(1356,138555109589116),(1357,8191340772507713495179),(1358,1085473625149415592),(1359,102816283877533),(1360,98416425255046),(1361,118761685926095),(1362,136905372827856),(1363,1076448282543308939),(1364,4612231004564196950045),(1365,96718234826095207838384153),(1366,12282380423),(1367,968361341395058830),(1368,1121529914053034197),(1369,104576695564619044209549341),(1370,1630433372470599754),(1371,8781654582419776725158),(1372,9003105606939157643476),(1373,133597307232307),(1374,1032515441575152628765896966170),(1375,136904835498156),(1376,100617260621971),(1377,1094505567106973869),(1378,9298280541963685699792),(1379,12282150963),(1380,549711574064378538040958828682),(1381,8966117537150907105427),(1382,999917328870596743),(1383,10551803340134145040398),(1384,1491031),(1385,76171182144862937690120394),(1386,999917878962077719),(1388,198467486580808),(1389,824242854582960266),(1390,65289373713508319360090246),(1391,1878069771875745852),(1392,13577366650333239771216),(1393,15772401871),(1394,1139547609688015048),(1395,16711876725),(1396,34155991687204313848217632),(1397,12765709898993713274909),(1398,66498742309027761852973196),(1399,999917328870269063),(1400,3394597262067853819933),(1401,34457559077345613390143506),(1402,12765628834750780817487),(1403,100957333602311148436799560),(1404,235851418894416),(1405,1472716112021020682),(1406,972895731106177177),(1407,139103053611165),(1408,34156102417220997934006304),(1409,1441218405574606873),(1410,14020088509751939129436),(1411,8377184876975509462031282068906058),(1412,73148203422957272563351750),(1413,1117005967486820430),(1414,1121527164267323593),(1415,1094507216374522057),(1416,1085498367919333552),(1417,128107668996300),(1418,133606502392010),(1419,1139544311555875029),(1420,12282306710),(1421,1094475326778867880),(1422,116009685147786),(1423,119861130215514),(1424,4427691495237074911272),(1425,999917878962176201),(1426,209463139827744),(1427,4612208486567603830816),(1428,176477790994464),(1429,16712106225),(1430,14020088512500382638172),(1431,9298276039463033086162),(1432,7600896314764337471503),(1433,8670969634721742667915),(1434,136353804828750),(1435,1504313881341321230),(1436,549707643542602090121847193734),(1437,130857051955366),(1438,8966180598542350631118),(1439,999917878961684615),(1440,3394561215127013769238),(1441,102815746990219),(1442,129205166907531),(1443,118207768879242),(1444,100615985520787),(1445,129205167038618),(1446,8929224050653963935945),(1447,133603213631654),(1448,121510733349021),(1449,999917878961758343),(1450,6774587278111916776881606179225670),(1451,4427691501835755520040),(1452,4612172451171568713757),(1453,8781695138456325701800),(1454,1139544862318362829),(1455,12282224775),(1456,1121518367435989142),(1457,16712106073),(1458,1925342),(1459,827009236169709322316370542671),(1460,133055269535772),(1461,136903762043084),(1462,136904365957321),(1463,999917878961954951),(1464,100617193595030),(1465,136903761952921),(1466,10552501467353740214298),(1467,16712081624),(1468,11806479192865622130720),(1469,8597182656227613008022),(1470,8966117539901095518355),(1471,11806479192865622065184),(1472,139104932921525),(1473,9335173999871112151209),(1474,17531343052985563827470346),(1475,130855172120675),(1476,842273745968119942),(1477,14967037982),(1478,1982585),(1479,102816619602074),(1480,136905372663977),(1481,139104932995265),(1482,68612701957576669935296554),(1483,15237573616967099367498),(1484,842273747645841542),(1485,37782289566731082144284704),(1486,842273747646120104),(1487,102816619528342),(1488,1589821252104175642),(1489,977398780709626007),(1490,1491059),(1491,1753209),(1492,136905506881717),(1493,37783101309060160976257103),(1494,616566986125964337928605229088),(1495,10551785325185745502233),(1496,1067475172176052429),(1497,9335174031209609765079),(1498,2974049),(1499,1139541011611418792),(1500,8191340771957957787802),(1501,133603213631642),(1502,13577366650333239771215),(1503,1121529911972421813),(1504,76473745654664120950431898),(1505,1121529913650372809),(1506,76171514199768713013887148),(1507,127558517186767),(1508,133603213615258),(1509,3394561215127013736462),(1510,1589832798117167152),(1511,8191340768109532520602),(1512,71939277558301698439864459),(1513,1288112508703596558),(1514,179775788908616),(1515,995415378108162204),(1516,1842034374364004401),(1517,623984045235470949086717812768),(1518,1117021360649748569),(1519,10552217703737335218207),(1520,8855491110951476633678),(1521,120409073868934),(1522,121510599155912),(1523,15975290227836303171606),(1524,106394622792077814752993312),(1525,63140865398124028405534711678618968136),(1526,8966117537701804040339),(1527,1121529913046376658),(1528,1121529913046393045),(1529,106114684543133),(1530,1121528812796502221),(1531,8670969628123868012742),(1532,1094477525197996179),(1533,1562766114872803342),(1534,202865801560096),(1535,4169450606598625550368),(1536,1071984268556034183),(1537,1089990971155439762),(1538,972895730904678534),(1539,118211392790675),(1540,9150666055327558607046),(1541,139104060399773),(1542,100067437764751),(1543,130306356682952),(1544,1044953322795352199),(1545,4169432585602442068000),(1546,1094477524124123270),(1547,999899733328912531),(1548,12987642866953983033376),(1549,130872971751863002314694698),(1550,139104932790453),(1551,139104530170037),(1552,2535566147130843000300927109513230),(1553,139104596926637),(1554,1581105),(1555,94568470143117),(1556,1135041812513890484),(1557,1135044011537268916),(1558,131953543487662),(1559,13624508557),(1560,1558295504352665629),(1561,8191327264457945694343),(1562,1094505567106973866),(1563,37782289530702285125320736),(1564,71939277589826895562850446),(1565,544986136809275417),(1566,15089702381716670455831),(1567,11806479192865420779552),(1568,1747432393037717551),(1569,1824007878944710662),(1570,3357703773920434716701),(1571,11806208973589042167833),(1572,1819489987075645487),(1573,120409073991837),(1574,1094492920843780243),(1575,133605831155925),(1576,27808651554918638796890143),(1577,133606435135701),(1578,8892402596458196713614),(1579,71939277553795349765021835),(1580,981904030141407378),(1581,98967791960231),(1582,9003105606938620502163),(1583,12953452577),(1584,1071984269831037097),(1585,119861331779735),(1586,1589821252104241226),(1587,3394610785512663367712),(1588,14966579278),(1589,4169360520861242884110),(1590,133603213394067),(1591,990879889489027212),(1592,139102986313901),(1593,1121529913046163637),(1594,96768768688297),(1596,8855491099955487432747),(1597,10551947455322220896270),(1598,9335052420824927109274),(1599,11585037196439035723823),(1601,8191327264457341853834),(1602,3948013102773798428701),(1603,1094495120403939478),(1604,40213650099796456753179270524473327759),(1605,8966135548799832473746),(1606,130304208887976),(1607,1094498968963571890),(1608,73450582456316567458594962),(1609,12282355862),(1610,8892402627794479456427),(1611,8781668101465398689926),(1612,981868287690809377),(1613,1288061931101593622),(1614,71939425163776185630834822),(1615,8892402621749917253808),(1616,968376734960574611),(1617,124259244040358),(1618,8781636581217151434894),(1619,118211728736455),(1620,8338896709048270700678),(1621,1135043455740772441),(1622,1139544860774793372),(1623,37783101309035418944249882),(1624,12765709907790410670106),(1625,6235720160275852370055),(1626,16174817453),(1627,1071984269093101734),(1628,8855139785649448001595),(1629,130857051480199),(1630,999917878962102422),(1631,1135009371148263485),(1632,4908892835657731691631724427624587),(1633,9335151511563211997377),(1634,100616455315594),(1635,106114953109672),(1636,1121528814340161702),(1637,927827290380312609),(1638,139102986543277),(1639,1504264403250921486),(1640,139104933011691),(1642,113260301246479),(1643,7600923311624432263215),(1644,111228776327857510518947887),(1645,7600896314770914394139),(1646,8855274911783164182555),(1647,7600923336362504347663),(1648,17531121683048928624328710),(1649,96768768688270),(1650,1562793056464879630),(1651,842272098110234792),(1652,1071959527463968938),(1653,1071959527463968941),(1654,8781492451183923945640),(1655,824256600088977543),(1656,8781668110263102259334),(1657,1094505567106941094),(1658,1094505567107219622),(1659,71937949244090909535092874),(1660,9335124487216131694765),(1661,1139539913509036205),(1662,102816082665626),(1663,1135035763588415581),(1664,1116978479696125980),(1665,1117012564556595289),(1666,837755298839748666),(1667,15237492540077366697998),(1668,13578388967448719728672),(1669,12322906976431257542726),(1670,12322906976431257542670),(1671,8191322730618527391891),(1672,7932924208295196156042),(1673,71032730812578761746538634),(1675,549707643727137087602400772230),(1676,136351656935452),(1677,138553096110173),(1678,102814673133707),(1679,7932942225441410891910),(1680,139104933011692),(1681,1139544862251368620),(1682,8781519472781620985998),(1683,1117015313335664729),(1684,8633787863964255625246),(1685,1071953480082710663),(1686,1004399485672153223),(1687,1089973376687440041),(1688,1085466478122492072),(1689,132503232192687),(1690,1135029712113606742),(1691,1067482316853862573),(1692,1067475718978773158),(1693,1585329197416046624),(1694,589330187723269991831885389990),(1695,10551929455767118389273),(1696,136905372827824),(1697,12765628834750780792858),(1698,9187460452737296728210),(1699,13355929156955920621615),(1700,1135026963468754974),(1701,133606435135689),(1702,1121527164266995881),(1703,1085497818096672980),(1704,136904835760332),(1705,8043694749126906568850),(1706,1818831),(1707,117657945710681),(1708,106114617516192),(1709,134704335896755),(1710,136353804386393),(1711,9298212923638247186507),(1712,963883580156223566),(1713,134702456807590),(1714,106113476559000),(1715,1053925882802675799),(1716,12953444525),(1717,1071953480082833547),(1718,1089973376687440038),(1719,7969961806681882173575),(1720,1116978477884440669),(1721,1071984816164249742),(1722,986406529988247702),(1723,76171514199768713148104873),(1724,127557711364185),(1725,1818799),(1726,9298158927726081425501),(1727,4427691501835755520039),(1728,10603733025),(1729,1080977172481056822),(1730,7600878300365559554063),(1731,1585329197147611168),(1732,8006850813222993854616),(1733,119311374590104),(1734,12886196257),(1735,37783211921949165929889821),(1736,2031830),(1737,199567535177760),(1738,12282093703),(1739,8043708243427744768027),(1740,9150666055327558205606),(1741,1135020366264770638),(1742,15973703839),(1743,12953313433),(1744,8191178615430451511449),(1745,71939794188743396533059756),(1746,12953313437),(1747,343044506874809030207643623764696435523615),(1748,824254949747736714),(1749,1121523862846480534),(1750,76171182144862937689759914),(1751,12765628834200420999194),(1752,13355924648408021327914),(1753,8043492070650799120522),(1754,71938687118358557056286871),(1755,6715326496793754263686),(1756,8781442908838572474502),(1757,842259452384067718),(1758,102816283811987),(1759,8633918500243850543278),(1760,16174817449),(1761,118209782366361),(1762,139104395952301),(1763,133603213631657),(1764,130304678707373),(1765,12953444521),(1766,1099011914909573335),(1767,8966117539351138852999),(1768,15089576277628300705802),(1769,8191345281055143190685),(1770,129758144315562),(1771,133603213631658),(1772,109413689245831),(1773,133603213631623),(1774,34155253821948813988233265),(1775,869297544500756648),(1776,130854166069423),(1777,1139547061408858292),(1778,8781474434036232470663),(1779,1058470170803429546),(1780,100615113007242),(1781,76473708765688922161709233),(1782,118209782366355),(1783,12282380463),(1784,9150639005135377129515),(1785,130872972193209718415818766),(1786,118209782268039),(1787,15973703895),(1788,15973671119),(1789,1135044011536842921),(1790,118209782341791),(1791,1121528813333438615),(1792,8633760842366491402264),(1793,1121527162387898534),(1794,100617059377302),(1795,1950145502217715726),(1796,100617462005907),(1797,58491143598312824624849430641186824224),(1798,981870484633411611),(1799,86446239585456102966550542),(1800,139104933011688),(1801,75264524673635162472693928),(1802,128655343083563),(1803,264946977058585753522872246294),(1804,827014676003959742973000204302),(1806,16644980918),(1807,711654509138894875),(1808,6862891406993494630427),(1809,225322920576877649162462814222),(1810,117661569540174),(1811,2031731),(1812,2031858),(1813,132506722255014),(1814,34155548960833047976206358),(1815,12322780866295170981919),(1816,1094503914618151085),(1817,11806425149670160719904),(1818,11806208974138932191257),(1819,1621361843598065703),(1820,166038135464103),(1821,23878056036510077672480790),(1822,9335147008513474568369),(1824,837769598330101899),(1825,1094477526070567051),(1826,1099011913835569335),(1827,1067475719515660461),(1828,222659493994568),(1829,100616455266439),(1830,12282175623),(1831,1657456611247652912),(1832,837770148085809267),(1833,563012632228634696),(1834,102816284008587),(1835,9335156016812308390054),(1836,747732106145612065822313103400),(1837,1288112508703596570),(1838,842273747176325286),(1839,3357667726979594690574),(1840,1472739204919623729),(1841,8781582520977380950155),(1842,1094477525802123432),(1843,3173164278885084381190),(1845,8080624277619236724887),(1846,1121529913650045097),(1848,623997044324505298113033273515),(1849,8966135553199758000274),(1850,1071952928111468587),(1852,1071953480082833423),(1853,16175055023),(1854,1855545175058276384),(1855,1360184397399375886),(1856,911200039874571547719789625392),(1857,128104380047494),(1858,10469253151),(1859,1098977826827378841),(1861,1139544862251368629),(1862,15938549891768062181424),(1863,950361788171845811),(1864,74055598854023834181697709),(1865,139104530170069),(1866,111234457600773036735569960),(1867,7896026205551489368087),(1868,133056477839526),(1869,1292559484488859662),(1870,1032536902406527517464153514015),(1871,104576031414278396255363103),(1872,1071985917487882413),(1873,139104933011613),(1874,131954281685039),(1875,16711753881),(1876,8228216246803560079508),(1877,86441553765684210439553055),(1878,8929061901823508865193),(1879,76473745672688964753350822),(1881,1135043460169924701),(1882,3246987262537337323534),(1883,102816082534539),(1884,1094505567106998442),(1885,129205166882955),(1886,102816216883354),(1889,14630756445),(1890,7600761188634916823101),(1891,76171514199768710396608681),(1892,1950085030084952078),(1893,8781582520427289559175),(1894,1004388484850630684),(1895,14966579290),(1896,1982551),(1897,1585399024054927392),(1898,1121530462466654360),(1899,16643727447),(1901,995398333932773533),(1902,16912711773),(1903,1121524412534620214),(1904,16106790991),(1905,16107814993),(1906,106115422855322),(1907,83567246254135),(1909,9298262516566905512115),(1910,10551893420373096783894),(1911,86441406191725022686732313),(1912,3394610784961363705887),(1913,76473745663672971553325268),(1914,14966972446),(1915,623994323982922476310088769550),(1917,102816619577490),(1918,71939646574234220350521511),(1920,623994323983012606585410404399),(1922,225324734113190033643867955206),(1923,1491065),(1924,2031798),(1925,12282150951),(1927,1753270),(1928,16913219677),(1929,1585405621929902112),(1930,1855621599572131872),(1931,27808540694292067355197454),(1932,134702188167317),(1933,1288116356994252814),(1934,9298239962829606625341),(1935,8855419025868774957083),(1936,13023910258534722691104),(1937,34155548960842945191600160),(1938,47754340973901202896142350),(1939,14967070750),(1941,12987070839972654481437),(1942,8892402629997260775591),(1948,14967038030),(1949,139104932307058),(1950,126039482375444899868139551),(1954,102815948292235),(1956,842273747176325274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572373,get4 s2572373 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572373 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefe43b84e51955 0x94c03083371c16 0x3bea199c34b0666 0x74c5ce8b8f028e) (w 0x125c60c8947851e 0xd2c3d988351aca 0x251e4a3834a95af 0x31de3dd8497107d)) (q (w 0x1c8c34f81870fc9 0x30c1cb8c771476 0x36541b682f107fe 0x185c4c0800d03d6) (w 0xac4093814b0c82 0x3b942478d5d055e 0x30b414a8c191262 0xd2c1a681bf128e))) (q (q (w 0xccc286851115ae 0xcce12980610802 0xcda3f2cd7110b9 0x3b947a44337877e) (w 0x1f742318517029e 0x94c0308cd5037e 0x25dc1058ec8877f 0x7546fa800c8fbb)) (q (w 0x3b9413082af0296 0x1f743b682951262 0x6fc1df84b50a2e 0x245c129806119aa) (w 0xefe1a58273069a 0x51c1768aad01f5 0x2dd23b6cb8f0546 0x2a7414a8ee5024e)))) (q (q (q (w 0x94c03081bf0eda 0xd341a583bf0a22 0x6243ef43bf8d3e 0x20c23b6c127029e) (w 0xefc39845678ace 0x2272199c4010666 0x245c34f825f0eda 0x18469385210e62)) (q (w 0x37cc39843bf84a6 0x335477183bf066e 0x20ea19bc25300c2 0x2d3c61583370a22) (w 0xa440fe8205037e 0x73c1a6834b04e6 0x100412980610666 0xcce129806113a6))) (q (q (w 0xcde3d28f2b0f6d 0x125c41c8d351a75 0x21c219bcc77066e 0x147c58583bf881e) (w 0x369419944018a3a 0xa3c4ea82ec8edb 0xccc1a6834b032a 0xa3c58d82ec8fbb)) (q (w 0x20ec1a6834b032a 0x1f7619985130fba 0x83c42887250f95 0x14cc61549478f22) (w 0x1e644a38dad152a 0x38e414e824d04ba 0xbb4616829503aa 0xd2c0ca827305e2))))) (q (q (q (q (w 0x143c32e8253069a 0x25de5f08832928f 0x1cc448b8677128d 0x1f743b68d1b0a3a) (w 0x393a4a3c3330a1e 0x25f41a582731dc6 0x35842a683370e56 0x94c03089471af2)) (q (w 0x14543ee876d0a26 0x3b9414a43378666 0xcdc1a6834b0326 0xcde3ee833304a6) (w 0xbb43c4829d0e49 0x1cc433b834d032a 0x144c035890f1252 0x346c19b84010a1e))) (q (q (w 0xccc28a850f0eda 0x172c12980610fba 0xccc28983371076 0x2a1a19bc3331382) (w 0xccc19b825300c2 0xcde45888388667 0x193a2e5c52b1019 0x1e4a392c83317c2)) (q (w 0x2072199c4c50666 0x13161cb839d1586 0x2fa3b6c1f103b1 0x5de0bb817d08be) (w 0x1dd222fca7503a5 0x3ad23eec33f0666 0x1f74458ccd51dc6 0x125c06581ab1aaa)))) (q (q (q (w 0x117a487c33f0666 0xac45a789310a7a 0x302c0df445f8cbe 0x251e1a6834b049a) (w 0x2d924e0c2950695 0x17ca4eac33f0666 0x157254ac2eb0a7a 0x14d4483455d8a5e)) (q (w 0x15042464ad78c8a 0x11ec2a34b1b85e2 0x373456b863b05d2 0x15762178a950aba) (w 0x2a561a5824b02fd 0x14dc3224ad7837e 0xbb41758c6316eb 0x11d429b82f09817))) (q (q (w 0x302c6ad86410c7e 0x14d42424c0b8cbe 0x3c4443b4c198c8a 0x27060e889c090ef) (w 0x16b44ea8f010695 0x320619f83330cbe 0x334e242863b0a85 0x18fa68ac4810a95)) (q (w 0x127c3894d279ab6 0x12fc28e80a10936 0x23cc4a9872710b2 0xf3c34b8869078e) (w 0x13940d58873141e 0x4dc42443c7826e 0xccc6aa4a0f902a 0x32066408d35867e)))))) (q (q (q (q (q (w 0x1e626b8c8691e29 0x122a6b8cd7110e6 0x49c0bf4dcd9812 0x382e1ed85009be7) (w 0x1e62443c06d110d 0x361a70dc1870d16 0x1c9c41388391aba 0x61c006886901ee)) (q (w 0x390c18e81270152 0x30c22f877503a6 0x35541588b651b7e 0x320415884d10e9a) (w 0x40c19f833304a6 0x30aa22fc90f0356 0x197c3ba85371382 0xbac129833f0666))) (q (q (w 0x2cac4e044d188be 0x2ac15d82d304a6 0x216a268c45f09a2 0x134471447cf8f9e) (w 0x117430b44d188be 0x2cc54a848d1daa 0xaec29c80af014e 0x27040df8c2b03a6)) (q (w 0x216e17882ed069a 0x216a71ccdab1855 0xccc1298e390aa6 0x117c2688e29067e) (w 0xfc3e844d18206 0x214a42dc81310ba 0x1dc6354e3f8c36 0x37361b48dcc9c87)))) (q (q (q (w 0x393e40a820f10a1 0x2a8c5a68e6b11fd 0x2f1c604888f111a 0x34ba446cd9906d2) (w 0x134422f8b4d839e 0x1dc2078eb489a3 0x39a641c88271a5f 0x30aa6dfc2a31b7d)) (q (w 0x2d9432f8dbf0a6e 0x39be06188b09cd7 0x37ca73bce6b05e1 0x291c05f83db07be) (w 0x6fc2048981083e 0x3bc1a689c1147a 0x16e43cb83691946 0x39dc0618e6f16da))) (q (q (w 0xccc1298b650a5a 0x6ac73749c1867e 0x39fc1a54a3d8fba 0x3b8c2908731122e) (w 0x28f417881d519aa 0x21526f9c7dd0356 0x223441d4e3f9c7e 0x22362dc8b650a5a)) (q (w 0x2d942968dcd1075 0x27046f9888d0b72 0x6ac081833f0666 0x1f74268845f121e) (w 0x270630d8854911b 0x14b44588ca31075 0x37ec5cf8b650186 0x73c19f833303c2))))) (q (q (q (q (w 0x13444468dc1039a 0x1e5a446c45f0356 0x36fc30b84531832 0x2d9432082530cbe) (w 0x22c6247833f0666 0x23dc3868b3709b1 0x13943f2869b1a06 0xc2c716818b09be)) (q (w 0x2cde20780771956 0x4f4681803d1201 0x62420084f109ca 0x1c44384869f0e4e) (w 0x121c245835d07e2 0x2cdc06180c5018e 0x2c2c5b78077081e 0x22c46558d5d10aa))) (q (q (w 0x6ac081833f0666 0x123c268830b08be 0x1f74487888d0942 0x117e1b4848a827b) (w 0x1e8209ecd350279 0x157463144d19726 0x14bc44f82f10bd6 0x180c708892f0a6e)) (q (w 0xccc6aa8e6e8abb 0x251c0e9488d867e 0xbc40f082ed054e 0x22c61ce8e42913f) (w 0x20e441b8827106a 0x12cc1aa8cc2906b 0x122c58d8b171ab6 0x150429e889f106a)))) (q (q (q (w 0x157444682ed05e2 0xccc6aa8b650cbe 0x4dc414488d867e 0x62c0c380771662) (w 0x98c3b6825e913f 0x1cc433589170d62 0x103c72185210742 0x314063820f00ee)) (q (w 0x39a44048837104e 0x12ca1d0c1ab1072 0x12341c2853b162e 0x40c44646b1890e) (w 0x4f43ee890f0356 0x22366118d228edb 0x121c24683850965 0x1c341cd8af69203))) (q (q (w 0x1aa434d89270dfe 0xbc237fc18b0c4e 0x1bfc06188c39186 0x213c5858077081e) (w 0xb642ae88711aba 0x2d94247865f0bae 0x40c19f83331aaa 0x128424f849b0356)) (q (w 0x1f7409e890f0eda 0x190429b8eae8dff 0x16e444a476d8c8a 0x355451e489586d2) (w 0x349a51ec33f0666 0xe8432f8b1b0a6e 0xcfc19982d916ca 0xbc417687dd121e))))))) (q (q (q (q (q (q (w 0x7442d24b37947a 0x2bc56b834c8b4b 0x115c2d282bb03a6 0x24041ac845908b6) (w 0xbb45a68b65090e 0x2b5e446834a8b4b 0x2cc6ad8e8b0575 0x40c1768b370b4a)) (q (w 0x2d941d08a3d0dfe 0x1f7419f8333027a 0x197a1d0c2d9121e 0xe822d2c33f0666) (w 0xe8619f83331aaa 0x1db6247876d0cbd 0x1be40c58c3d0311 0x2394361839b0cea))) (q (q (w 0x103c1a58273117a 0x2c2c123884f00ee 0x40c3b6887114ba 0x126c1298b650356) (w 0x2b521cdc4a1093e 0x35541cd476d86ca 0x4f419f83330742 0x202a1cdc6ff0fba)) (q (w 0x1cd448043a19a0a 0x225c41381eb001a 0x61c0c480c300ee 0x137c28e87310d3e) (w 0x15c446486591a42 0xcfc199865f16ca 0xac418e8057024e 0x2dbc00646ff9bae)))) (q (q (q (w 0x34842478d5d17da 0x6ac08185710dfe 0x15c19f83330cbe 0x16e46eb82b1063a) (w 0x243c19f83330cbe 0x2e7a2b8c13d0736 0x39a441a80c3128e 0x1bfe19f833316ca)) (q (w 0x2c6c4a382af0875 0x1bfc7378b9f05da 0x2d941a5888d0c1a 0x1bfe19f83330cbe) (w 0x1bfc41acdeb0695 0xcfc1998b651b7e 0x5cc32c46ff84a6 0x914126831f1193))) (q (q (w 0x14dc1758b9d037e 0xd2c1a68a710c8a 0x36fc37f848f106a 0xccc1298b650cbe) (w 0x7f45ce46ff867e 0x20d61a582ed05e2 0x243c0d581030dfd 0x15c409e839b0fba)) (q (w 0x263209ec78b1a6a 0x734148839b8aae 0x1bfe2ae865e8ae3 0x27da472c13d0f0d) (w 0xd32487c03108f6 0x93414a49478342 0x1f04095880a931b 0x19141528e38947b))))) (q (q (q (q (w 0x3b5c3cb42a58aa6 0x308e616834a966f 0x30b63e881a710b5 0x234a426c5831099) (w 0x2dee25580e916f6 0x4f609e8a250f0d 0x12ac55c891f0335 0x180c2ac852f095a)) (q (w 0x1e84256ce11125e 0x239419f83330cbe 0x6340c44ab99902 0x2cd441b898700ee) (w 0x356c2178cac831b 0x3a46e18b1b0856 0x63449449878cbe 0x4f44ea8d55130e))) (q (q (w 0x320419f833311ca 0x251c55c861d0c52 0x18842738844831b 0x18565b487970c2a) (w 0x20bc03b840f12b9 0x1962417c62110a6 0x3a9c48f834b131a 0x94c5a6883b0c2a)) (q (w 0x2c6c6ad8ad68c2b 0x169430a80e91b86 0x134419f833316ca 0x28dc43987c889a3) (w 0x23940c684d08b4b 0x6345c68c81027a 0x4f63c5813d1d0a 0xac45b28dbf1bbd)))) (q (q (q (w 0x1e820c6cb4f03c2 0xa96129818d054a 0xd2c2a682731825 0x369c41384f11c72) (w 0x2da4417883f1072 0xcfc1998b7b144a 0x1e8419f83331aaa 0x4f4472818d054a)) (q (w 0x251c129833f0666 0x36fc29e89e2854b 0x2d941588b4f0cbe 0xa9412986291c52) (w 0xa9619f8333027a 0x13460f082050a89 0x221229ec8c504bd 0x91432c831f09be))) (q (q (w 0xa544c68ee319aa 0xccc12987751aaa 0xd340d0834b067e 0x29c230ac13d054a) (w 0x2d945cf8deb022e 0xa440e681cf069a 0x23941a581fd169e 0x4f430a833f0666)) (q (w 0x302a09ec78b054a 0x105420142a5885e 0x1f9430d87ce8c2b 0x1f966d2813c8f9f) (w 0x83c60d89e71971 0x1e8c3c88ee3184a 0x1cc4395897d0f36 0x20e2413cee30a42)))))) (q (q (q (q (q (w 0x171c417c7b7092e 0x1cac4be834b04e6 0x356c0c78d7d0a3e 0x153429b82eb05e2) (w 0x4f419f83331af2 0x20fc1528c18907f 0x3b8c413848f0c82 0x27645b2865f1aaa)) (q (w 0xcfc199834d0fca 0x278442142a58fba 0x21166b38836907f 0x123c6ae80f51185) (w 0xa9469a8827110b 0xccc5b287dd027a 0xa963f289d9067e 0x20263d584971011))) (q (q (w 0x1f1a413c58316b1 0x30aa3e3c7a5092e 0x177442948c39846 0x1e6c3268c7f13c2) (w 0x1cc439486770ef6 0x1e4427883310a3a 0x1e5a2eec7890f46 0x334c472c787092e)) (q (w 0x185c29b853908a6 0x123c3208c231ada 0xccc12988c30bba 0x275429689d9067e) (w 0x177615287dd0fca 0x19343d0884d0c9d 0x1ca43bd87890662 0x1e4471f87cf0a3a)))) (q (q (q (w 0x177444287a313b2 0x275409e833f0666 0xa963ee82a50fca 0x177600681eb1989) (w 0x6740288c171bd1 0x6ec07086178332 0x4f419f8333054a 0x1f2c4e887c4854b)) (q (w 0x55c64347cf8f92 0x234603800c8fbb 0x3d40cc819d00a2 0x213603e819e8fcb) (w 0x373a1f2c24f07c9 0x94c42f48858a16 0x230e2d68a4a90bf 0x3324aec5b31869))) (q (q (w 0x52c7a240cd85b2 0x27562d98ac2930f 0x23424dfc50d137d 0x16f476548d18b76) (w 0x24ae2ad892a9497 0x37ea55cc0ab1b79 0x16ec6f04ac3839e 0x2ade32e8ab695af)) (q (w 0x24ea44ac5111129 0x69c01f493b8cba 0x2c6e0e28e94807f 0x17aa59acb931d8d) (w 0x144c46d4b4d8a56 0x16d44df48db8376 0x2d662d68e12937f 0x281a5b4c1cf1705))))) (q (q (q (q (w 0x6cc1634a07834e 0x2dee0d38e5e858f 0x10725c1c5ad1759 0x32240ce441d86ae) (w 0x39725c6cca10332 0x6347728ac31cd6 0x94c19f8333054a 0xa940c6883a975b)) (q (w 0x2eb4129833f0666 0x5440aa85dc831b 0x63609e82a5031a 0x325d6cd430f35) (w 0xbb41578d951a3a 0x347a603c6cb01ea 0x3d40c8815913da 0xbb41578c070323))) (q (q (w 0xcfc19980f505e2 0x2e340c682a5027a 0x3d4152833f0666 0x3d43a6813d031a) (w 0x63609e82a5031a 0x8ba152c6210f2d 0x12b42ae49ed848a 0xccc4bc865f1b22)) (q (w 0x32b2256c18d067e 0x10ac21782ed0bce 0x6e407a865f0d62 0xccc714813d0376) (w 0x15760c684ad067e 0x20d415781911dc9 0x64607a82f105da 0x345c24683fb0cbd)))) (q (q (q (w 0x2c05780b30d96 0xbb40c882bb0012 0x1bfc5c98c2301ea 0xccc12981bb0aba) (w 0x4f4256818d067e 0xfee07a86168323 0xccc09e84ad0322 0x305c2ee4191867e)) (q (w 0x157607889ba895b 0x26e230bc39d172d 0x16ec3c646b1825a 0x79c2dd8d988dff) (w 0x2e3605580fa9377 0xea5cbcad70f19 0x16dc2bd438d871a 0x301e272851c8af7))) (q (q (w 0x3ab256ac35d15a9 0x2a9c0b34c0b839e 0x134456b4aa78332 0x134a60bc9bb0b76) (w 0x4a41884c19885e 0x1ac2611c3311837 0x1f843de87df09d2 0x6443c646b18fae)) (q (w 0x30d629d848c984b 0x1f8a61ecd7b1849 0x32f41ad46b18d62 0x2c8e591835a98c7) (w 0x7625efc69f17bd 0x19ec15086af0006 0x98c11d82c103e2 0x83c45e88590626)))))))) (q (q (q (q (q (q (q (w 0x1a6c47986c10007 0x20e20f8c1370d2e 0xa7442c42c18c42 0x1abe4778d428cf7) (w 0x22f609684e71a76 0x3aaa640c12d1a85 0x37b2644c07703e2 0xacc6f64ca1855e)) (q (w 0x32e607b883a9957 0x132626486130fb1 0x29a612e8a6904c5 0x32f640281b50f55) (w 0x330e2728b250265 0x342a662c14d179d 0x8747a44cd3881e 0x50c4414d05863e))) (q (q (w 0x347637588a69a2f 0x34725fecbfd0b8d 0x14845fe87310c66 0x19cc4534d1d84f6) (w 0x9ec31886350b8e 0x16462c887d89a3f 0x36421f81031201 0x1438b8685084e)) (q (w 0x22d400a809d0cda 0x1cc4210869f10e6 0x1609b851d1486 0x5403c867d0cd1) (w 0x34ec13f827d064a 0xd241a28873116a 0x23b4375869f0e4e 0x1e609b84bf0e46)))) (q (q (q (w 0x171a06cc5bd080d 0x17ba081c3490c66 0x288c40d443f8856 0x6cc0d687bc8c67) (w 0x6b43ed45918b22 0x36bc40b467d902e 0x46a342c81d1036 0x30ea1c8c11f0722)) (q (w 0x91c18947178652 0x288e03d86ca9203 0x10d615984350be5 0x5fa382c7051a15) (w 0x6dc6d04d2788c2 0x4760e0811c9a6b 0x101a5e8c05b17a1 0x70c0bd4d6d8b5e))) (q (q (w 0x35f6195862e9af3 0x24c0064da789ca 0x16c0058cc08127 0x29ba6decb89063e) (w 0xb4c32b40b38166 0xff215dc2bb14df 0x13c43e14dbf882a 0x2c42f94dc1904a)) (q (w 0x6d43c34dc3815e 0x1f846a187da9b9b 0x377e3b785009b9f 0x3bb2544ca890f25) (w 0x2b1c1884de18186 0x16f44d84ac78db6 0x27ca6f4c1e5010a 0xdae004836b0876))))) (q (q (q (q (w 0xbbe65185e905dd 0xc8a4f9c1571099 0x182421f43238446 0x28ae4928a2a9bd7) (w 0x37b615984330be5 0x3306005815d1981 0x1f126f9c3af09a5 0x10c44494e138662)) (q (w 0xed451f84d89127 0x229c13d8908947f 0x345028aca9213 0x10c44e54acb8a5a) (w 0x284e6f98a129397 0x1f6c3e28c23100d 0x26c402b84d49be7 0x38a606487b489ab))) (q (q (w 0x3a5a660c3b51981 0xca436c40cd819a 0x19e02580668db3 0x2cca20bc0ed082d) (w 0xcec4f04b3382ae 0x329e65389069c73 0x154c71581fd1aed 0xcac3314d7796b2)) (q (w 0x38fe09383109c57 0x2abe0798083155d 0x350a72ec4bf0f31 0xbfc3f947058e0a) (w 0x1efc4dc87fc85ff 0x21224dcc8030ff6 0x397e42888331a86 0xc4a1ddc3d50775)))) (q (q (q (w 0x20fc42049b5936a 0x254c72f84bf107f 0x9ac2e94e698ef6 0x39be04589b09cd7) (w 0x8d438a81f70d41 0x110c2138b7f0592 0x122a11ac3450c9a 0x285a016c02d0052)) (q (w 0x207440b88250b06 0x109e40f87c31036 0x39a418880a10469 0x187c42740a18626) (w 0x1c5609b84be8d43 0x382a50bc8730e3a 0x10742804e69883a 0x39fe0d0851e9cef))) (q (q (w 0x385a742cda70f41 0x6b440e4e898192 0x3a5e0d6881a9d2b 0x1fea382c1370e09) (w 0x26c15046a18d42 0x7dc13e82bf05be 0x2dfc1a288730622 0x1e0c375869f0cee)) (q (w 0x205c09b832b0e4a 0xa863ed882d1052 0x1f8215fce970fbd 0x23b46a14e979d2a) (w 0x3abe4738b789d5b 0x23b43bc89e10d7d 0xe7470f88f09d63 0x1eb40d187d89d6b)))))) (q (q (q (q (q (w 0x6a43d241a38f86 0x4b419888f09d7f 0x326664c881a9d83 0x2e6c40f840f0a45) (w 0x110c2c487648a47 0x2de4099864f03ee 0x1d42221c32b0592 0x110c40f89e10b06)) (q (w 0x350c1ce84bb0a46 0x1d0447687310dd6 0x1474394877b0e4e 0x206c195883e8887) (w 0x2be657c87808a47 0x2e6e4218523081e 0xa86419867d0541 0x110c5468da70fb1))) (q (q (w 0x147439388ed073a 0xc4c04e82349b4f 0x4dc43987150656 0x1dec6d387e1103a) (w 0x1bac34f867711da 0x147439887270e52 0x103c57c89e0846b 0x2be619581ad0fc6)) (q (w 0x207c3ec840f18a1 0x8d474b839d15f2 0x30f435042359736 0x210c74f87e295f3) (w 0xe743a88d4298a3 0x3ad26d3c74111da 0x3244364e97841e 0x243455e4ec79c6a)))) (q (q (q (w 0xd541ab85009d93 0x16b4289865e9d97 0x15bc55d84ba9daf 0x1b5c1ce820f18fe) (w 0x2a0255dc74111da 0x5046d04c7f8c0e 0x2dbc3d6800d036e 0x121c2108c670942)) (q (w 0x208c289894301ea 0x20c276cc81b073a 0x18bc3d04ee98c5e 0x36343c9832b1df3) (w 0x3bfe73484df158a 0x3bfa780c71d1a85 0x95c45a4f039dae 0x1c5439187210d3e))) (q (q (w 0xb8c0014257826e 0x14ac1f08dde8007 0x24342f74ddf967a 0x1e0c228845d0cee) (w 0x16041f0864f0a02 0x1b5c764490d89be 0x2dfc764c6e30dca 0x4dc48685d304e6)) (q (w 0xcac26f8e690f16 0x363478185ab1dae 0x24363cc87931dae 0x36e2397c3db0e5d) (w 0x39aa6dcc1e716de 0x39ae0f3872f1cee 0x382a597c525165d 0x39aa705cac51562))))) (q (q (q (q (w 0x1e3c0c6878d051a 0x16b418587a10c3e 0x377c4868e0b1cd7 0xcac392490d8f46) (w 0xfec3fa4e77902e 0x3ba4289861f0342 0xcac2eb82a11062 0x3c0e1ae8d0a9dd3)) (q (w 0x10843bc84850e12 0x3c36207867913c2 0x3a1278ac6bf0d42 0x3c5428983fb0342) (w 0x3a1619584df0a26 0x24b43508eb11d3d 0x18b43188a769d3f 0x1f9c2c1840f1d63))) (q (q (w 0x2fa2794c7e10fc6 0x3cf40d6862f0e52 0x3ba474282351e52 0x137c2eb84630656) (w 0xfec0d08ed897d3 0x8d2742c513082e 0x103c2c18e851d62 0x207c411881d1286)) (q (w 0x137c2318be9102e 0x2ef25f4c5050bae 0x2e6c3bf897d0c62 0x210c29188471082) (w 0x243426f8be91052 0x299c3bd8b2c97d3 0x3b8c43b8b0b0e52 0x20c41a681a1037a)))) (q (q (q (w 0x2c82533cbe1105a 0x279c1c081f90c6e 0x1d4c3bc851b0b82 0x103c2c18da70e4e) (w 0x1afc350832d065e 0x1002596cc3d1e2a 0x1c9c1a681a1037a 0x146a742cc5111da)) (q (w 0x23b446f8a8d1e52 0x2eaa758c7790f02 0x3ac4324862b0c5a 0xe747428583081e) (w 0xde4590462b94ce 0xcbc5de89e703f2 0x1c7c4f0897d065a 0x103c54687051d62))) (q (q (w 0xe7431587e710aa 0x2cb4289879b14ce 0x243426f850514ce 0x18ae6ef879917d2) (w 0x1e32382c5590c89 0xe045904a679af6 0x111c2068a92965b 0x12f61ce8443097a)) (q (w 0x6844e3808107d1 0x17d42f78421097a 0x278414e82c30b0e 0x1e34188864f0c9a) (w 0x23b410786770ef2 0xe746a188f10e46 0x19dc05040818bae 0x236469d87310e52))))))) (q (q (q (q (q (q (w 0x2043cd40a19a76 0x147c20687128103 0x1ba447688df0976 0x7dc3b244bd8dc6) (w 0x12f45bc8b7f0592 0x16241ce8443088e 0x111e327864d0b0e 0x12ec28f844115e5)) (q (w 0x1de43c088ed11be 0x111e1ce8443088e 0x111c0d088dd07d1 0x322a25ec51308c6) (w 0x121c50f80f50a4a 0x19e43bc84210e82 0x175c1ce84bd13c2 0x1e6c28984170616))) (q (q (w 0x105c04081270272 0x3c3440e40818a26 0x144c3ca8081103e 0x2ef40fc8b2c8103) (w 0x1c9c3a989e70a36 0x20742c18da7081e 0xcb41978817103e 0x18a404081f98656)) (q (w 0x19dc04d83108103 0x1c8c34b8873088e 0x314409b8f3d035a 0xcb640f85d70fc6) (w 0x282197c4631e1a 0x1f8409b81ad1d92 0x2862eb884b103a 0x15a45de835d170d)))) (q (q (q (w 0x1c243a0897d1a16 0x160c20787790efe 0xcb4223c39d13c2 0xa84050832f0cba) (w 0x14146ef81f90102 0x24342eb84df08c6 0x350a040c62b0c52 0x2d4a050c583150a)) (q (w 0x369428242a18a26 0x23cc74e432d8102 0x17aa25ec697065f 0xf1a2c3c63d0a62) (w 0x19ec2f643c78192 0x1d1439185250cee 0x162609b839d1a86 0x19ee0d580c91c59))) (q (q (w 0x2eb23a2cd290fc5 0x19243a2877f826e 0x1c9c39488ed0ef6 0xd340d08ee30a3e) (w 0x377c32085f50f2a 0x18ac040890d09be 0x1dc3c64081865a 0x2060408798865b)) (q (w 0x18ae0d68a6b1519 0x18aa040c0810f45 0x69475f4781873a 0x236661e8912834b) (w 0x137c40b87751dd1 0x9ec71548dd9bbe 0x1afc4a186a1081e 0x35ec0db83fb0f1a))))) (q (q (q (q (w 0x118c46e8775046a 0x141424785d709be 0x3b2c22b84b31bbe 0x6d459243fb8102) (w 0x237640b87af1cee 0x110c55d825b07d1 0x6d461b425b8bae 0x1ed4207881d04f6)) (q (w 0x299c0fc825b1096 0x12ac56288dd1736 0x137c6ef83fb0c52 0x115c28083db091e) (w 0x3cf452741f98102 0x20a440b87db0cfa 0xfee57a87e084b7 0x3d436581730339))) (q (q (w 0x342108aee8887 0x1dd435f48dd897e 0x23b4393851b081e 0x1e6461e891311ba) (w 0x6640938141027e 0x23760de88db01c6 0x7e246cc8d903f1 0x369c53c490d9cd6)) (q (w 0x1a8474f8583081e 0x30f446c890d0d7e 0x3b2c22b84b311ba 0x204247850503f2) (w 0x274246cc79909be 0x22d43c548dd8b06 0x147466a87310d3e 0x137c73d89d30f1a)))) (q (q (q (w 0x1f8c1e387fc921b 0x1f821e3c7b71096 0x23743da87fb0cf6 0x103c28d87270e82) (w 0x175c6bd878d078e 0xf1c09e8a66878f 0x118c6d28795121a 0x12ac282848f09be)) (q (w 0x7e404088d90f32 0x20a4207884283f3 0x7e66ef81f8878f 0x118c12d8eff0469) (w 0x144c24785d709be 0x74a46cc08103f2 0x236246ec9191ab2 0x14142598a251bbe))) (q (q (w 0x236604084571d96 0x96a486c63b0bd5 0x212a11ac5d7046a 0xe7450f425b98a2) (w 0x1ff40d58e8893a3 0x293e3db884b0fc6 0x1f843a28da7088d 0x146c39388ed0efe)) (q (w 0x1dfe32e8a4f081e 0xccc527cc930f19 0x11e43cc833f0efe 0x218c56282350f2a) (w 0x12ac23184df091e 0x2040fc851311b2 0x2a32040c7a31bbe 0x26d20fcc1ad1482)))))) (q (q (q (q (q (w 0xca40d78307041e 0x365c3e287af1056 0x322a11ac8171062 0x1dfe20b848701ea) (w 0x23664148a170fb5 0x108436d87211861 0xca41078afd0626 0x365c3e2882b046a)) (q (w 0x1a8211ac829102e 0x23b44338d191902 0x250c0d98d18936b 0x290602b8968942f) (w 0x1e343f589131446 0x8d61508235001a 0x1afc68c88bd0d41 0x288e19488f08fd7))) (q (q (w 0x1f34535cd1f1a39 0x29e677188fb0fa2 0x20743e188bd103d 0x1e3442f8a79150b) (w 0x29e620b82351af6 0x103c47d827b14cd 0x29e440d87c91086 0x1f9211ac417046a)) (q (w 0x285c20bc2a11af6 0x1dd426f82350342 0x122c07a8912846b 0x1c9a3f2caff06ca) (w 0x1a841ce8d3b160e 0xd9457f48fb8d7e 0x137c47d80f50916 0x2aee30f87b894f3)))) (q (q (q (w 0xd7424580e31242 0x1c9c386851b10c2 0x6d425d8b070e3e 0x250c350840f073a) (w 0x29e40d084170d7e 0x13f4591842109be 0x219a20bc7e509fe 0x2bfc1b2848b01ea)) (q (w 0x20411a8775082e 0x21bc194899c846b 0x105e68c8943136a 0x1412b863500f1) (w 0x34243803d0842 0x1ebc5b78bed01d2 0xca461d89130c3e 0x1f143ed867d105a))) (q (q (w 0x175c23188171062 0x213c38b87b4800b 0x1c9c4768d430f96 0x18d41a240798802) (w 0x34ec3e688550652 0x1c8c47686eb0e4e 0x121c21084bf1486 0x1fac542807901d2)) (q (w 0x162c880051c3e 0x237c0618ac710cd 0x38342078d3b1682 0x1f243ef88430652) (w 0x164400288291036 0x1611a84df0eea 0x2bfa12bcc890f19 0x1c5e26f88d90eda))))) (q (q (q (q (w 0x318a1fdc71507f5 0x23b4393840101d2 0x108438b88fb07f6 0x20427f84fd1646) (w 0x6b44a1471789be 0xd9424580e9125a 0x20438b84c915fe 0x163ba8005046a)) (q (w 0x9ec3c685bb1b71 0x25f45f6810304e6 0x1cc439588670dd6 0x210c15f840f1a76) (w 0x1441488471036 0x1626f82350eea 0x19d41438e791c1d 0x79c7028ac703a6))) (q (q (w 0x1ebc03088ab01d2 0x1f6c48983291876 0x197440b88310f8a 0x3a456342358a26) (w 0x350c61d87210f4e 0x1f9c3f0892d0652 0x1db670f87bd0fb2 0x3ad40368e75068d)) (q (w 0xca437086e300c2 0x250c35089b5082e 0x293a20bc65d1a32 0x385c64486e18186) (w 0x105c16c85d70f36 0x387c26f82350eda 0x3a464942358a26 0x1ebc3b6c061082f)))) (q (q (q (w 0x1f1448983291876 0x19523f2c8171062 0x74c17985e51c8e 0x3a470281e71376) (w 0x2a1246cc0611156 0x1f943f588d900f2 0x387c04084df046a 0x2f7c24440798a26)) (q (w 0x290c28e84210e62 0x15544b34235826e 0x8d4585806111b2 0x1f6c4898aff06ca) (w 0x364a3f2c51309be 0x83c3d3856f0942 0x259c292878d00c2 0xe741b285550e96))) (q (q (w 0x1f9c3f0892d15fe 0x275a2b7c51309be 0x273457f874b156a 0x350c315871f0812) (w 0x137c4a186a1073a 0x32245ee48fb826e 0x8d44b3878d00c2 0xb642eb83650aaa)) (q (w 0x15be26f856f11f6 0x311c0818e6115ed 0x1e9c375870912fa 0x236439887270e56) (w 0x24b41ce840f1a76 0x1f643f387e10fc6 0x1e02081c51308c6 0x1afc4a186a1081e))))))))) (q (q (q (q (q (q (q (q (w 0x110404e839e8f03 0x22d438a8a8d00ea 0x103c34f88ed1682 0x100443887310e4e) (w 0x4dc11a878111b2 0xdcc1b2856f0206 0x1e43f284df15fe 0x144c6c680050102)) (q (w 0x2d94002c799000a 0x163c2d58b108207 0xf8458b8502873f 0x2042b7cb3d0a56) (w 0x1e061aa8bd68b57 0x21c63ed840f0fc5 0x210a1b3c0f706cd 0x1c5441488d99492))) (q (q (w 0x1c9c39588ed12fa 0x74c16881210802 0x15341c9842108fe 0x21ec5a685ed0402) (w 0x16042cb86511676 0x14ac3c58b0f06ca 0xd6c28984df167a 0x16ac27f865d09fa)) (q (w 0x1604080050206 0x3a45a083bf0469 0x8d609b80c30906 0x36321c9cdcd0f25) (w 0x1408183bf8a26 0x1222002c081125e 0x23b473e41038b0e 0x244c2c4892c91f7)))) (q (q (q (w 0x1dfa2c4c86715f2 0x32b23bfc4850a76 0x197c185877f08a2 0x30f426f85888eff) (w 0x204002877f14ce 0x1dfe1078a288b13 0x22345f98c5f0e2d 0x20400287750b12)) (q (w 0x16260028c3d10ce 0x219a38bc0c90ccd 0xd340d089218fd6 0x143ba8c3d1226) (w 0x35ec1968cce933b 0x2be449686bf073a 0x1e641fd871f0e1a 0x178c6d2874b1226))) (q (q (w 0x1426f8b230842 0x267457f84ff0c12 0x2fea2c4c5890102 0x16224cec3fb026e) (w 0x16265b28005187a 0x34644898c851259 0x1e3443389d78d42 0x162400285131042)) (q (w 0x1faa53cc0810ade 0x3464489892d034e 0x144c2b781a790ce 0x29e62c48a790102) (w 0x17ba542c8210009 0x7b40558a1b0ca2 0x12242a4802f01f2 0x144c32e855506ca))))) (q (q (q (q (w 0x26722aacaff00c2 0x216409b80770006 0x245c33b86a1125a 0x108448983fb0e46) (w 0x137c542878d0aaa 0x144c00280810bae 0xe3cc8a790b12 0x28942aac9d30801)) (q (w 0xe7454688ed0e4e 0x26763508913125a 0x1e6250dcd070e4d 0x144c26f8003133a) (w 0xe0028a790b12 0xe7e2c78e3d073d 0x150c4be854d1491 0x14ac1b2872b0b02))) (q (q (w 0x244c35f8555167a 0xe7c2898a2509be 0xc040865d15fe 0xe2c4800514f2) (w 0x25321cfc8211849 0x373c707806d124a 0x1cc4393869f11da 0x197426389d30802)) (q (w 0x267626f85131c3e 0x3a44558e05198d 0x29e44ce879894f3 0x2a16199878c933b) (w 0xe7c2b7833f133a 0xc2c480050102 0x1e3419f8332873f 0x162400280031042)))) (q (q (q (w 0x333c57d8af6933b 0xe74685813b0272 0x2ad620787e11b9e 0x2ad411a83650911) (w 0x96c2108aff06e6 0x1c9c38488ed07f6 0x118c4e987e50aaa 0xc512851309be)) (q (w 0x16244ce8005073e 0x14ac60b42358102 0xc19f8235150a 0x1e642c4899d000a) (w 0x205a001c081125e 0x26d439340059996 0x8d650b89130a3a 0x1d2c1398b950a91))) (q (q (w 0x2bfc64f838f070a 0x16b4107839d10c6 0xe7e3c686a11226 0xca428e88df158d) (w 0x205c6cb87c5000a 0x350c0968788800b 0x212c13d8c4487f7 0xfea2aac81d0f96)) (q (w 0xfee28e872711da 0x23c42c4c8ad103d 0x36840368127143a 0x3a41fd81a1033a) (w 0x14721fdc20f073a 0xfec2c88e1f0d5e 0x146bd878d0aaa 0x123c26f823501d2)))))) (q (q (q (q (q (w 0x115c3c084b30eea 0x16040856f0006 0xd1417d84170ff1 0x9ec398878d0dd6) (w 0x6cc1948af10a3a 0x211c40d87c91086 0x137c3c084b3000a 0x1dd40018457091e)) (q (w 0x4ec09c8664800b 0x2bdc6a180190dfa 0x1c9c38488ed10c2 0xe742078a1d0a36) (w 0x6635089130d7e 0x259c28e8f210f19 0x20b43d781b5060e 0x24d209dc8171062))) (q (q (w 0x290c28d8939061a 0x108442f8ee31b9a 0x3d422189ef00da 0x2ad412d41b389be) (w 0x1a7c38488ed1d56 0x184c28e87310e4e 0x6ce26f84630366 0x2874036844319bd)) (q (w 0x6cc40e881f073a 0x6409d89670f1a 0x12cc1b9838f070a 0x115c24784df08c6) (w 0x13fc3ba800310fa 0x12ca0d9c081000a 0x6cc43e84571a96 0x20400284ff0006)))) (q (q (q (w 0x1e344b388668367 0x1ecc18382359e46 0x21f41c783851932 0x211c40d884315fe) (w 0x1427f81b31052 0xc04084df0eea 0x2042b78078800b 0x1e6400285130b22)) (q (w 0x6ce4b3878c80f3 0x250c17dc86f0691 0x15240fe81d3054e 0x9cc328824d0bde) (w 0xc364318c9f0b9e 0x96c55a8eab0365 0x118c18680190276 0x1bac1c783730cba))) (q (q (w 0x23b438487310d3e 0x123c264851d0e4e 0x1e457f84ff10fa 0x1423b851308e6) (w 0x352c26f80810006 0xc040807915fe 0x327c11a88428277 0x1cc4375834904e6)) (q (w 0xafc3d9851d060e 0x4ec41488471036 0x13fc57f887d071e 0x11dc289886300f2) (w 0x20426f80050cba 0x2bfa002c003091e 0xa3464f40799a96 0x143ba865d00c2))))) (q (q (q (q (w 0x140c1ed87810966 0x370a09dc00308ae 0x2a9c0cc8433186a 0x275c0dd80e30cbe) (w 0x30f41858d7b0f1a 0x18453c81a6846b 0x12cc09d82350a26 0x1400184570f02)) (q (w 0x39ec61e839e8277 0x14040813b0006 0x1e34199839e834f 0x69c32e897b051a) (w 0x2040028aff067e 0x6ca0d3c0030276 0x69c00c8c3d0666 0x2bfc1b9838f070a))) (q (q (w 0x123c26f84630276 0x204002833f0006 0x1403c85ab000b 0x163cc80030102) (w 0x32b200cc40f07d1 0x14301800308ae 0x129c0408aff0102 0x1ef2001c003000a)) (q (w 0x68c0d287a7035e 0x1e67628832800b 0x1eca040c0030f21 0x289c3f4413b860e) (w 0x68e41987d310a2 0x69e3e28aeb0fb5 0xe743e58aeb0fc1 0x1f6a0d3c4bb034e)))) (q (q (q (w 0x19120d7c7c518f6 0x239c71941b38a6a 0x1f8c78f8c20846b 0x2f84324425b9096) (w 0x1ff42cf8716857f 0x339a186c7b70fc6 0x3b6c18f83738556 0x28642ab879102e6)) (q (w 0xe6a1c2c5ad1cd2 0x22fa1cdc5ad039a 0x30521cfcb47167e 0xc1c243fb9d6e) (w 0x26242e943858a0a 0x2cfa149c2930e5e 0x1741cf441781ce 0x28642ab82930642))) (q (q (w 0x70c047879100c2 0x16b41dd80031cd2 0x3b5c282817502e6 0x2eec784408f870a) (w 0x14041ed8ac50f22 0x5cc001808f08ae 0xdcc18e408f8a0a 0x79c5a74175863e)) (q (w 0x39a456280811e12 0x624780879a8527 0xc840938bba8643 0x3c2466a87950f16) (w 0x39a45628ed70f1a 0xa4c00184df0f22 0xdce78081888527 0xe1656288631c15))))))) (q (q (q (q (q (q (w 0xe7e0f580f7112d 0x375c5dd80571b75 0x219c221c39f0777 0xc14983851016) (w 0x38c6e642938a0a 0x50c3c985130332 0x3634282808f0526 0x23e14980030f22)) (q (w 0xa4e0a18513131d 0x15c465a8e650e65 0x6e468b43858b5a 0x20841c280808967) (w 0x153c2fb408f811e 0x27343bc89d10c92 0xce438f88ed12fa 0x160c1ce86790976))) (q (q (w 0x1de431b8bbc870b 0x1d1c3a088df0ea6 0x2742281c40f0b06 0xe142108503165e) (w 0x2054402880f1026 0xe1626f8807101a 0x140e75b8dbb07f5 0x3c222a7c39d18d5)) (q (w 0x141404783850886 0x103c42543858006 0x34ec1a089e68aab 0x1d1c3a088df0ea6) (w 0x3ab43a94341881e 0x2f6410989e7008a 0x15b429487390d76 0xce419a8341143e)))) (q (q (q (w 0xe742238583081e 0x203440a8805101e 0x84e2dd8253100e 0xce413f83a31709) (w 0xd141a48a1f0ad6 0x1bac3a0877b0592 0x147439887270e52 0x1fd43d781b505f2)) (q (w 0x205c4158be1105a 0x339c138459f9066 0x12242a480290ab6 0x16ae2dd836f03d2) (w 0x140a2e7ca7103a5 0x15aa2d5cbbf0b56 0x17de419882b17c2 0x16ae2d585e30c81))) (q (q (w 0x1b4190c3210f15 0x85c09382711b1a 0x30442ad81d302ea 0x18de2dd850303d2) (w 0x19962dd81dd1c05 0x85c6eb86370b3d 0x11dc5df866503a6 0x16ac24784ab08e6)) (q (w 0x94c2928d7b0a26 0x167e26f85d70426 0x16ec1b781e90a95 0x18de2dd8d4c8b57) (w 0x84c2cf85ab0a05 0x23c00185d709be 0x198a109c505070a 0x274413d840f0682))))) (q (q (q (q (w 0x2054402880f0f1a 0x197a2cfc807101a 0x2aaa331c4850a76 0x1fd43d781b51652) (w 0x1ed233cc817105a 0x20743fd884b1556 0x1bac3a086af9b62 0x68428e87310e4e)) (q (w 0x52c18f81770416 0x1c5e2478525001a 0x1cbe38b814718d9 0xfcc1f8839d0aa9) (w 0x1ce63a285068aab 0xeec3c6872f0cf1 0x12ac2478bbf09be 0xc82397cb6b07c6))) (q (q (w 0x137c0938d8d19aa 0x1f844e887e28643 0x1a7c3a08eed0fd2 0x68428e87310e4e) (w 0x1e3433c832102ee 0xe7c24680c301e6 0xf8c397800906de 0x198c24784ab16d6)) (q (w 0x84c292859f177e 0xc0478505070a 0x19ec3da432189be 0xc72331c7fb1096) (w 0x3354703472f91d6 0x49c25f87231b1a 0x1f4e18e878189be 0x14723f2c78d0542)))) (q (q (q (w 0x12fc47687270992 0x12ac18e81270286 0x17a439787e5091e 0x14942cf83210842) (w 0x23c28283850426 0x19e2190c4df0006 0x1340818717091e 0x3e415585e90bca)) (q (w 0x31b418e831f001a 0x3c92081c3bb11d6 0x82c42f8d8d19aa 0x179418e831b024e) (w 0xc292859f0c82 0x1c5e26f85130f1a 0x198e6a186631b9d 0x49c18f820b0d5d))) (q (q (w 0x1bac47687410cc6 0x132428e87310e4e 0xe7c38b848f0cf2 0x144c030878d0206) (w 0x84c292859f0642 0xc0478505070a 0x12ac583410389be 0x141c3a98cbd00c2)) (q (w 0x9ec207858313ce 0x2014407878d073a 0xc86403880d102a 0x97211ac23513c1) (w 0x39fc39889170412 0x8740e9855b1dc6 0x217c01c88bf0416 0x220c18e831f052e)))))) (q (q (q (q (q (w 0xe63c681430526 0x173a104c5e70c81 0xc7418f88bf043a 0x137c1908c7311d6) (w 0x1e04104831c8527 0xa4c1508a630842 0xa4e26f83210f1a 0x30522cfc98703a5)) (q (w 0x179c3e946af91d6 0x190401784890842 0x137c190836f0a96 0x24ac2cf86af0f1a) (w 0x31cc149865d0a26 0x3bb2149c4df0642 0x1f8c3db87178192 0xb7472c472f8ffa))) (q (q (w 0x141c71982c50482 0x20723c0c27b1e46 0x7543c085471e06 0x1c24397840f14d2) (w 0x1c9c37589170d3e 0x7bc2ad851d0e62 0x82c10e81a103a6 0x23ac005831f02ee)) (q (w 0x1e3433c8c730d5e 0xe425583bb091e 0x23bc331403998e6 0x49c0a184c90a3a) (w 0x3c5a0f7c48f0cf2 0x217c0cf820b00da 0x19e60d080f3063e 0x70a3c0c2e51c31)))) (q (q (q (w 0x1e340f781770cf2 0x137c01c8009073e 0x12ac2478c7307c6 0x11dc48685428073) (w 0xa4c01c865d08e6 0x40c3b785010642 0x137c1c28ecb0426 0xe604785050006)) (q (w 0x1e62081c8df1a75 0x5cc1a640398072 0x3bb20f7cdcb02ea 0x1a7c38482630f02) (w 0x147c3988727122e 0x3b8c109ccd50f16 0xaac0bb81a10f2a 0x31b418e820b009a))) (q (q (w 0x289447586af063e 0x82c10942938f1a 0x6840b9831f1dc6 0x274c78d417389be) (w 0x198c391869f19aa 0x49c4f6831e8427 0x1e540b9834f0426 0x289426f8293000e)) (q (w 0x144c25941738f1a 0x7bc22181730427 0x84c3ef41738f22 0x1ecc3f687f90cf6) (w 0x210c51281ef0886 0xe40b988291016 0x23c282800309be 0xe61398ce88007))))) (q (q (q (q (w 0x1902001cddf0005 0x2cc412f408f88ba 0x89c502417384f6 0x84e03b837283df) (w 0xa4e3e186911039 0xd22190cd6b117d 0x1a7c3a440398072 0x23e22b808e869f)) (q (w 0x32b21c2c55f1c21 0xc7848603011e 0x110e23988d4811f 0x180c5b585590c79) (w 0x3c240478aff09fe 0x339425d408f8006 0x15c6eb44b3873a 0xe7c00685019776))) (q (q (w 0x2b2a2afc08f0102 0x240058ded0a76 0x157e047865f0abe 0x30543a680ef02c1) (w 0x157c289839f0a02 0xeea2afc08f0102 0x2042af86639bb6 0x15bc001455f811e)) (q (w 0x23c2af80810cc6 0x20668882f28007 0x9c2047c85b0fcd 0xabc174800d0052) (w 0x157e0148de485e7 0x3363fb80cd0fa9 0x37622b7c4e91d81 0x31fc0e940338066)))) (q (q (q (w 0x1abe31287a88cf3 0x1f7c3f08e970fad 0x1a443e047818fb6 0x1a464058807101a) (w 0x1f4e0c388731c41 0x171c2e282411641 0x1fb61d488fe8fcb 0x1fde288802d1809)) (q (w 0x204413d86bd114d 0x193235ec07704f6 0x2b541f848118676 0x126c24f86f890b7) (w 0x225e4358b789107 0x38cc456c273172d 0xc0c33748f1868e 0x24d66b18640921b))) (q (q (w 0x156c53889f70a8d 0x11042328712930f 0x144407b8c328883 0x263e03b83f09313) (w 0x267620584e30a3d 0x19b24dac95b199d 0x16c462a49d7818a 0x27be74d818a93db)) (q (w 0x14b24fbcd631655 0x15de1ff854b0aee 0x285e003800b01f5 0x1bba50ec1f304b9) (w 0x268a04bc44b012e 0x264022801b03e6 0x62c0c4826104be 0x7ce162869f122e)))))))) (q (q (q (q (q (q (w 0x19b2225c5ad1441 0x97c04c801b008a 0x21fc776818904c2 0x147a00dc07710d2) (w 0x93422546ef929e 0x2dfc2c6494f954a 0x144422f458d841e 0x268e50e8e5888bf)) (q (w 0x1bac1a481f3068d 0x276e48b89da83e7 0x2fa510c69f0315 0x5f422d82d10232) (w 0xc7c18e804d02fe 0x2542026c14b0016 0xcec7194a43881e 0x6ee0dd819894c7))) (q (q (w 0x15da1fcc3f904dd 0x1362132c26704ca 0x292c4d4457782b2 0x29a62af80fa9353) (w 0x28a24c5c98b01b1 0x16ec2a54a298a4a 0x33f44e781d294f3 0x79c2a549cf8446)) (q (w 0x5440ad8516950b 0x2a9e1ce884e954b 0x27b238ec71d0985 0xc4a4f6c287192a) (w 0xbfa55ac2410472 0x1dcc1f742ff90de 0x4dc38e88b490df 0x16943e9880a9597)))) (q (q (q (w 0x16c41438cea8b4b 0x1f4e0d48ec68b63 0x2ba255bc1db156d 0xe0c2a14ad584f6) (w 0x19746924a7d94fa 0x16044a48be095e3 0x2bd632e8eb895e7 0x61a57cc6eb11e1)) (q (w 0x4ac5d7446d88da 0xbc45d1864495f7 0x2bfe37188a695fb 0x2c1e2ab85ad0ba9) (w 0x1f821d0c3a10d21 0x1f5c3f187df117a 0x1b6245ec7bd0fb6 0x20a4415812d04f6))) (q (q (w 0x1f144038817105a 0x20dc31287fa825b 0x20de298863c8db3 0x245c1a482dd04b9) (w 0x1dc41e42dd8dd6 0x61c0938174907b 0x1bac34f834905be 0x85c1428ce89617)) (q (w 0x2c4603084b0961f 0x9ec45380771115 0x2c8e5b9892e9117 0x292a592c4e51a75) (w 0x183c6914a4b83d2 0x73c4f8460f83a2 0x26a64d4827093e3 0x2ca65958c2916ed))))) (q (q (q (q (w 0x98a596cc0d0809 0x124c37c4b2f9c2a 0x14ac4c24b3d8922 0x134c0af84d6967f) (w 0xa6e14d8d6a82bf 0xbca436c86d0689 0xbce174827100a2 0x1f02358c6b10fd1)) (q (w 0x2d4e3de87c9151a 0x2e164218137101d 0x1e2a12ec27b04b9 0x308a5c3c69f0316) (w 0x1b3c5bc48f591ea 0x2e561928bd88d9f 0x379a339c6730ae9 0x26425cdc3b7044e))) (q (q (w 0x1cd6005815b0e6a 0x361a339c6731c65 0xbe42cc499194ba 0x9b40fe889a8b33) (w 0x147a44dc2250b6e 0x333c4194ba3979a 0x6360c6878c9757 0x6fa5d6c4791621)) (q (w 0xd2c1a6898d1192 0x25e2464cb931dca 0x26361588b9901ee 0x1e5212dc25b1085) (w 0x239c0994baf8a1a 0x9ec4f348e7868e 0x2f5e3368b3c979b 0x33225eec9250695)))) (q (q (q (w 0xac42968bdf8b5a 0x233c5bb4be985d2 0x8a42c78dd50762 0x3ea1d8c98d17d2) (w 0x2ca22c7cb6b16e6 0xec615182b10762 0xe2e7758d270715 0x233e07a82b112f1)) (q (w 0x10ea594c33b0469 0x1aac6bd443b88a6 0x2fa63c6898d05d2 0x2fb60d0834d1b19) (w 0x13fc0264bf3919e 0x52c6828a710b1e 0x18ec74c404d800e 0xd6427b8cad09ff))) (q (q (w 0x2fec27f865697f7 0x13fe003858f121e 0x354415185a10b9d 0x13fc32286410c1a) (w 0xba44c688cf009a 0x173e32c82b1055e 0x1f8c42583731085 0x304c3f14bfb9826)) (q (w 0xa5a5fdcbfb00ee 0x29c40e982510322 0x1904328831f0096 0x1342e782e909fe) (w 0xa8c1d88be904a6 0xac44c688cf055e 0xc5c5388d048b9f 0xac402684ff0b9e)))))) (q (q (q (q (q (w 0x233c4c682e9055e 0x36f423a8a9a809b 0xc7a27fc00702ba 0xac461582051336) (w 0x173e4c6814b0546 0x2afc128c21d04a1 0x2eb427f85050b9e 0x115c1ea83e307c2)) (q (w 0x3bac320858f071e 0x94c4c68007055e 0xa8c6158be9119e 0x2fa1c7c2b1009a) (w 0x5f4320811908b6 0xa8c157838b02fe 0x1341518dfa8717 0x120c2a543e38562))) (q (q (w 0x336222bc65d19e2 0x2f840c8869b12fa 0x1f6c4168833030e 0x9cc1a5885e8323) (w 0x57468d819117f6 0x1534061831f024e 0xe2a0c8cc2b043a 0x74c0c8814b00be)) (q (w 0xa8c158838f07c6 0x2fa446783b1131a 0x215a0a5c04d17e6 0x1dec4be86490b86) (w 0x29da0c8c6970d36 0x6143d187e310e2 0x217c66a85f50322 0x3a8423c834b0c82)))) (q (q (q (w 0x2d942d981d30a2e 0x346c2a680c30ab6 0x1640ae8dd50b02 0x8a45a2831f024e) (w 0xac40268c2b0296 0x2fa4467898d0546 0xd1a026cbf30762 0x20920a5c81f1e3a)) (q (w 0x20b20c2c85704f6 0x10ec320438b99ae 0x256c717438f9806 0x352439c43b19dda) (w 0x1f8c3ed87d90fd2 0x2f7409e878c87c7 0x3ea09ec2a3119e 0x1c35580610a22))) (q (q (w 0x2634467804d1aaa 0xffa026c2af05d2 0x26f418f43df87be 0xbc2114c65d0452) (w 0x64c772404d809a 0x9344648de28327 0x73415182b10696 0x632151cd6900c2)) (q (w 0x64c1a6418d9ad2 0x20d20c6c18d0546 0x15ea09ec18d027a 0x2ae4006418d844a) (w 0x2ab417689330327 0xb4c6f7413d827a 0x37e400142a38caa 0x331a22dc65d1bee))))) (q (q (q (q (w 0x2ada151cdcb0546 0xbc227fc1d30512 0x141617582a71972 0xa6403f8ee31745) (w 0x6842c08505001a 0xd34704834b04e6 0xa8c41082d31d16 0x14161758a6f09be)) (q (w 0x1fc0368ee31795 0x2814160457b8532 0x141442987e30af6 0xbc40ca80c30342) (w 0xb4c74582a7069a 0xbac53784df1042 0x391c6e581d303ce 0xa9c6f742a38546))) (q (q (w 0xa1456b45058f3e 0x10242e98ee2850b 0x173e2858d908af7 0x3582328c46707e1) (w 0x26ea39cc82f081e 0x24d414c82a70a5a 0x10e214cc1e71bde 0x15f42d4835907c2)) (q (w 0x1fc02a852d0a2e 0x14415189bb04ce 0x45c00689350532 0x73c14288a301d2) (w 0xa347048c93032a 0xa9c0f3865d15ae 0xc543c841179bde 0x49c29087310cee)))) (q (q (w 0x1a4132817f1dc6 0x123c25883591302 0x20ec3208ed50ab2 0x29a4018820b12ce) (w 0xa1409e80fb142e 0xb4c14e828d1c12 0x6fc6f782a705a2 0x6846498195022e)) (w 0x4f60f3865d15ae 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1094496220117393614),(2,864778000343957537),(11,91284746309640615218200616),(12,8855301930077360087073),(13,124836680667673518697349151),(16,128450951049373550557331463),(22,999917878961627271),(25,13356163207),(28,792353563128780953336347557920),(31,562982392370028573),(32,37783101309038718284587040),(33,827043686533867342118183862342),(38,1121499123834839206),(48,14966702233),(51,94568470241421),(53,136354073329754),(60,9298086840439994327101),(64,7932924208295196278922),(71,623996740063548215489028571168),(72,963870386419859607),(73,9262120979),(75,28110329535413350150782982),(79,6368958884011645846577117779017768),(80,309520072839559989372977274906),(81,127242468005662085500534803),(89,14161469587),(91,9187564045973751161032),(93,1657456620173131824),(94,4612095893826194112543),(96,54407565543407564495143048),(102,963870386419859479),(103,1751930493697449994),(108,8191286724913870004366),(126,1058466322915647686),(127,134156727574675),(129,1932106368723574816),(139,67404735710986277733277849),(142,534848131240499553913602736264),(150,39881586497198854570516848326027370510),(151,1751932692720738310),(153,1711436585662898236),(157,8043465029807218630713),(158,67405510519274469722546337),(164,3357699267020460384285),(165,792357796324581029851909455904),(175,549711876443407409131537268882),(177,981886983952629915),(178,986406526565703831),(185,6125797787819870336855373083172906),(186,1094477525533655194),(187,54407565547911714012545164),(194,9298239982621621100591),(198,1062978719843836079),(200,710653753731403631748071522352),(201,102814471766150),(205,139104933011676),(209,7018337715373039016012984512905307),(210,702645109115854879),(211,7018293141067373108565363972071506),(215,708163967980821409511898349582),(216,86871888822305),(217,136905238446279),(221,8191223650876633850006),(229,222104838832168),(247,8670938089180433309847),(248,5821333838919109726230351664373774),(249,130868618266211813188427790),(252,27808651554915339658027039),(260,1121529912375271603),(265,264946977058585746925802479642),(276,1058470172212813963),(278,131953610063959),(282,309519165923766780676683456544),(286,386576056749472643801173466243810168381466),(291,9150639005139001606187),(296,8707705472689860870283),(299,3529421553706471058399054065303583),(300,130845172359183),(301,326709956584934163515319547513935910641678),(302,11142342363015744405542),(309,71939831077705953421156518),(322,106115154436269),(329,38883813485617791311710777597212483598),(331,131954281685166),(332,594276507603565300655806595211),(333,594283157027587551196007940235),(336,118761685508231),(337,9335169516613121007791),(338,1753203),(340,102816485163155),(349,9335142493365619548306),(351,940906974040069923420387377230),(352,131955757572208),(355,562998336295469085),(356,114859759342597481028821024),(359,128150416794022560659816468),(366,130868618297737561342558240),(375,73450176591913750581526678),(377,589315982734222566295573061783),(381,96723215973969593341706272),(383,1116998272919207993),(386,100616455315609),(388,981886983952621703),(390,22747295568140809901790757059626116249340428419086),(396,842273747780321434),(400,601710797078850408706309668998),(401,842270998598467723),(406,95662813470735),(407,126039482375444899532595231),(409,122607827943471),(411,136355549724784),(416,898782251622495133139798073405),(417,37781330205429361757511722),(423,2973983),(425,220457719136328),(435,8191327264457543311495),(437,8929206034605582499975),(440,136905507012789),(441,264946977058585738679398121486),(450,1139547611231821993),(451,1094502817254269082),(452,16711819465),(453,8855365002462174257199),(454,8892402597007616712838),(455,1121529362753675410),(456,6198826668829495689350),(457,12886147105),(461,1135039612953428137),(463,1094492919501873287),(464,4746623651378161906545765124399118),(466,7343049349592778218679346689310730),(472,23879015370789649801011222),(477,1094477526070435974),(479,122609976475681),(483,1080983771161509969),(486,7707625169460437423097580949741640),(487,37782289530698984778358806),(491,601710798849949524908637053062),(495,7637875395503328444557),(497,41875550224951558841021972043314495518),(498,138554573168781),(500,1080969473886650401),(508,71939314447281846440288422),(509,8965959889170965151878),(511,936862535504150670),(512,106394622792125097779626016),(522,132505379938511),(523,999917878961709191),(525,16107839694),(526,14295900366),(529,856689267197407851383156326406),(531,5111761502069282085085689812615227),(538,1094498968963309715),(541,1103514964244193426),(543,1099011914171326642),(544,4206258514807447158802),(545,76473745663671322218782898),(547,589297241801150064415822438460),(548,562998336295403549),(549,136905372598448),(551,119311173255368),(555,8338932737294459920518),(557,133605629862103),(559,118761685901462),(566,10551929468961325047834),(586,106113476534305),(588,122601586933790),(598,999899733328912522),(601,32342160285473544417697806),(606,86749393237969451354644511),(610,601710797263290781109953585216),(611,1139544312495554741),(612,105563720712225),(615,9187577560622870315190),(616,1071980968410489001),(618,2654107219811121707669984299500325437902733454),(639,8228117152219937497260),(640,133603213631627),(641,1094477525533565062),(642,100617462079602),(643,34156139315207796238442528),(657,7707909931336695836263705259753531),(670,14508844018487257410519054),(679,34156102417220997933694990),(682,100954161428869262558674958),(686,932345738918355079),(687,8781474434036232544391),(688,1753143),(691,136355683876942),(695,4612095886679368613917),(696,9298244511517399064745),(697,76473561196237182260134059),(698,13577312604387052888111),(699,8191345281055143190687),(701,1071986467512123473),(707,9187577560621595115719),(708,8855301932278463569979),(709,1058473470210654343),(710,495504297567688632768814535452146192965664),(711,75263639076759851607670918),(712,105563720744993),(714,117660227911738),(716,19647073926776208520060942),(719,842272097640358027),(722,86446239720617418101612566),(723,76171219038350535755956428),(725,124259243778183),(728,132503701938349),(741,1094499516503900218),(743,16644825307),(750,100615985447050),(763,896344759624742151614636867626),(766,4427691495237410521132),(775,1139547611030438069),(776,8043622687134822138002),(777,86871619674145),(778,72846562281876172924600462),(779,124826203070194478018682959),(787,1751966233395904566),(789,27808651518886542639063071),(791,4612231004564197179424),(793,981890282352779328),(795,136904365695145),(796,124523824041323385426673696),(808,12322825909438941618190),(809,626472924403076050965243756749),(813,15772401839),(816,213856219643910),(817,133603213631645),(818,136902486646953),(819,14206428078128464511811598),(820,213308745809960),(821,222652312666118),(822,224851335921670),(823,224853617901608),(824,3449143),(825,34156139256653304165687328),(826,3514655),(827,3547451),(828,9187573055922455806120),(829,34155548960837447029350425),(830,927847086958428193),(831,218256548134952),(832,3350805),(833,25993897478173524536410118),(834,856725237389638869256136818714),(835,3449113),(836,3514649),(837,102260688543771),(839,3416349),(840,38884340952089902338576044580126580750),(841,3547421),(842,3023135),(846,136905573982361),(847,3547423),(848,136355146809450),(849,216059672625224),(850,1801505829296980022),(851,1765477032278016054),(852,1819520227806462006),(853,1004405532986228875),(854,3186983),(855,100065759387672),(856,5111761502069281994995005567393822),(857,3350823),(858,3186987),(859,3219755),(861,3350827),(862,34155069282441135797829663),(863,136355549462640),(864,3481903),(866,34155991687194967395319822),(868,3350833),(869,968374535870169230),(870,1837534626315943990),(871,11474437799538850201632),(872,157786093256736),(873,113261912186958),(874,36269877760486248263516184),(875,3383611),(876,128657223237738),(878,136351925583930),(879,3350845),(880,12281298967),(885,3547457),(886,3187043),(887,184174372323360),(888,3187015),(889,218258695880776),(890,3219811),(891,222656742391880),(892,224306009833544),(893,3219787),(895,1957934),(897,181974812164168),(898,16711876809),(900,3383631),(902,3481935),(903,3514703),(905,34457559077345613054541842),(906,12765561280206010277919),(907,86441110935733452277014553),(908,3449175),(909,2842945),(910,1292583126337929242),(912,3514715),(914,940910601039015841510602686524),(918,3246987288378746650656),(919,5801363412875189371982506428325920),(921,1053945129088696492),(922,8634076146023695605907),(924,8855401038960740999249),(928,3383659),(929,3416427),(930,8855491084563197567006),(933,132506319511753),(934,133603213631638),(936,109411771653769707727052827),(939,1139544862318485724),(940,34156139261156903793066016),(943,3416435),(946,36272091640008663774887976),(947,10604478497),(948,1562766664964194318),(949,76473524208164645364777099),(950,122609976402073),(951,133605831188693),(952,133605831123122),(953,1508723469435748366),(954,1974494),(955,8634058129426297249996),(957,3416445),(958,589330189051624734467613622470),(959,264948790484262719457119920175),(960,38884340952089902412651269944693350430),(962,999913480378237063),(995,963856092365529116),(999,7342811698354348181614135569932316),(1001,2398346975798534291481),(1006,8966104026349407748235),(1010,7464223873908349414736343742152744),(1013,5030631863653347012581081846603808),(1014,986406529854464205),(1015,86742825904327642453377050),(1019,972895730904719498),(1023,136905372377202),(1028,963872585039945786),(1032,14020088509750529499165),(1036,133055269830720),(1040,16174817455),(1043,37783101309046964621672477),(1047,1080981568514555993),(1051,1121530462869323975),(1053,16644980950),(1054,23878683261842879380979743),(1055,940906974040123966614305194044),(1058,1053959970750283865),(1062,8191286701271417012363),(1068,94904624852840169098043423),(1069,827011049595584393299989028878),(1071,131954280636463),(1072,1504264403250921542),(1073,14832836817),(1074,8781650092016033931406),(1075,136354073067610),(1076,3383583),(1077,2629919),(1078,19647258430245742634549270),(1079,24181431311140196295327758),(1081,10551947470165694996502),(1082,783720354011013254),(1083,12987642871351694524448),(1084,1292568830941724704),(1085,133606435258566),(1086,119311441690777),(1087,3383599),(1088,1585315452715278367),(1089,224306345377817),(1090,1094495120471548039),(1091,1589849285690908694),(1092,2892091),(1093,279798327561762288056119066655),(1094,1139544862251368625),(1095,9150666055327558467782),(1096,8781623074816718921863),(1097,8080642294216769265798),(1098,977399330868158606),(1099,10588994084000791724064),(1100,37480722275694266527842348),(1101,1058448728514699406),(1102,12550619179),(1103,5801308950768048777592174132060182),(1104,193528878202912),(1106,309519165923712734181814820878),(1107,11806425149669892284448),(1108,235851418828832),(1109,1094492919233421465),(1110,12281323566),(1111,2031703),(1112,279806791001874415073836138527),(1113,139104395952333),(1114,10551947470165694996494),(1115,10551947473466041819150),(1116,16644489303),(1117,16644751542),(1118,4868357726708844525028054034284574),(1119,1094477525801844870),(1120,1058470721632542810),(1121,132506319249577),(1122,1364608281359892494),(1123,1288059732078305294),(1125,19647258443765338347929626),(1126,37781330205429911647502367),(1128,127558516924591),(1129,136904768675993),(1130,1139547611231568050),(1131,19647258394216945615552526),(1132,111230030823545364032471119),(1133,968380033428299918),(1134,106114953109664),(1135,3514721),(1136,2892097),(1137,176477790928928),(1138,14362542169),(1139,37783211917445566571085856),(1140,120407060603014),(1141,102814874558598),(1142,3383643),(1143,2892123),(1144,11806740428032691372064),(1145,3416379),(1146,10588994080701652656157),(1147,707150362641645626),(1148,3121499),(1149,1562811199279194144),(1150,224308761436232),(1151,118211460325578),(1152,6369290704535133481679323430084634),(1153,9335038906177552965786),(1154,1071957328440713386),(1155,1094495120471548102),(1156,34154552733070276633559054),(1157,120407194820742),(1158,15089729417609763717145),(1159,119310837670039),(1160,113261375897615),(1161,136353267761230),(1162,117660630564928),(1163,3547439),(1164,106114617548960),(1165,138552827887740),(1166,100617260753046),(1167,139103053766856),(1168,5030631863654675295283713373855776),(1169,869293696008708268),(1170,106114953126063),(1171,213310893555784),(1172,136353804664890),(1173,1121520566996230313),(1174,136351656951838),(1175,139104933011672),(1176,106115422896301),(1177,12550815883),(1178,1121515066753458342),(1179,50476047530134692224565262),(1180,3394597262067920928800),(1181,9187573055922925625510),(1182,102815008776326),(1183,500184299868763656465291255862),(1184,136355683762240),(1185,136352328237120),(1186,1139547611231699122),(1187,1581089),(1188,133606502391978),(1189,19647258394225192422604814),(1190,1071957328440713358),(1191,136905372598445),(1192,3246987288378477903886),(1193,3416411),(1194,133606435078322),(1195,1135044010932404336),(1196,1139547611231748312),(1198,133606435012778),(1199,1085496717980590253),(1200,132504440135849),(1201,589326561757607511420547874950),(1202,990912328639307915),(1203,127556637876399),(1204,100617059385486),(1205,8191291231261269811339),(1206,1134992872366907451),(1207,9298212941231439749181),(1208,19647110820264355939139598),(1209,116560246309013),(1210,14508844000472858901004302),(1211,9298240005716868702286),(1212,1982678),(1213,1085498366644265136),(1214,3481969),(1215,1135039063399211180),(1216,16107872465),(1217,139104932774040),(1218,71032730835103358228185226),(1219,75263971163215564140494982),(1220,972895730905047175),(1221,4827792908710909820250141418963082),(1223,12322785372643577421855),(1224,871584747920597225228837797920),(1225,102816619380883),(1226,37783211921949166198521888),(1227,986406530055766216),(1228,118208171532426),(1229,98967926169768),(1230,1585317101915709472),(1231,19647258443769736931311642),(1232,76171219038350535755956427),(1233,747733012913781768037498978346),(1234,32340684347767820887670790),(1235,11142315338119445266446),(1236,8781582520427289559186),(1237,113811198722191),(1238,19647258394225192691040270),(1239,71939277558301695017074823),(1240,71939720181062681064751242),(1241,10201276503),(1242,1292595220764508174),(1243,111611907031174),(1244,41875550224940676663520618621694238746),(1245,9150666048727602815144),(1246,1071985919098314891),(1247,1058466322848465038),(1248,136355548913776),(1249,1071985919098216587),(1250,14631010397),(1251,96217938935951),(1252,9335052420824927125704),(1253,8191345281056015605907),(1254,3481963),(1255,71937986160098153797369995),(1256,109412398870107956041179215),(1257,10604445729),(1258,133606435012781),(1259,15089576277628300640262),(1260,10470228001),(1261,15975704609030874193934),(1262,131945757810735),(1263,131953072807985),(1264,14020088508102268911676),(1265,9298276039463032750258),(1266,1094495120404332698),(1267,13577366650333239574576),(1268,118211393175694),(1269,7084252354570109820987),(1270,8892402627794412347534),(1271,14508844018487257410486286),(1272,131954281717937),(1273,8191340770855560069259),(1274,65893209479055873278173322),(1275,1121528810648805542),(1276,8966117539351138853014),(1277,1842040971433844776),(1278,8966135555399117086874),(1279,8781442908838840983698),(1280,118211392749710),(1281,999917328870744214),(1282,118209782145162),(1283,409875946682949654),(1284,999919527894032538),(1285,10551929440923711389721),(1286,1094498968359362743),(1287,9298140900131283918875),(1288,130855911104678),(1289,70730351792736862400528523),(1290,11806479192865420607517),(1291,963857191877664907),(1292,76171219038350535756062928),(1293,13023883251232220504078),(1294,11142090152090762821673),(1295,13356005721448725102666),(1296,1950076232918024206),(1297,227808473021317092718367973402),(1298,12953297049),(1299,104576031414278396255133725),(1300,68610488280743178509344810),(1301,71938207521027039251513483),(1302,810744151671103634),(1303,72846562326914918312706221),(1304,134702725243019),(1305,157785824821280),(1306,3246987262537337356302),(1307,10551803340134145040406),(1308,118211594543254),(1309,1558314196654440474),(1310,8043618171433854951451),(1311,71939277612351491441025163),(1312,824254949479268491),(1313,4169360520860974448654),(1314,1099011914909311159),(1315,3246987262537337356310),(1316,1657386792527921231),(1317,113811198918791),(1318,1585333594590093344),(1319,12282150958),(1320,71939757254709658328088714),(1321,100616656593031),(1322,75264524164654729448095776),(1323,139104932692121),(1324,9298253519816232632522),(1325,12765628834200219279389),(1326,1116994972370542650),(1327,1058459725509836934),(1328,71939794188743398680805580),(1329,96718677764131256539545629),(1330,9150666055327558467655),(1331,1818670),(1333,4464621016580431929376),(1334,10551929453568162258970),(1335,139102986346675),(1336,16711876777),(1337,1657452763560935472),(1338,1121529913046130869),(1339,37783212016548400826384464),(1340,124258102927526),(1341,12765628834200420605963),(1342,8781695138458473472206),(1343,1071980970021150855),(1344,136905574195416),(1345,1139547611231781084),(1346,1071980969417171119),(1347,106113543634977),(1348,12886179873),(1349,1121529911972389045),(1350,12765561280205473407007),(1351,614085362801592058547415859383),(1352,9298276039463033012434),(1353,36272091640008665385730100),(1354,8117436682278578372756),(1355,2031671),(1356,138555109589116),(1357,8191340772507713495179),(1358,1085473625149415592),(1359,102816283877533),(1360,98416425255046),(1361,118761685926095),(1362,8228211740456965595283),(1363,9150638968849547518027),(1364,4612231004564196950045),(1365,96718234826095207838384153),(1366,12282380423),(1367,968387730009702535),(1368,1121529914053034197),(1369,104576695564619044209549341),(1370,1414190210337841178),(1373,136349642842136),(1374,1032515441575152628765896966170),(1376,100617260621971),(1377,138555177189545),(1378,9298280541963685699792),(1379,15791237168294584082458),(1380,549711574064378538040958828682),(1381,27506087995559712257204238),(1382,999917328870596743),(1383,10551803340134145040398),(1384,1491031),(1385,76171182144862937690120394),(1386,34155991687204313848209440),(1387,12282364079),(1388,198467486580808),(1389,824242854582960266),(1390,65289373713508319360090246),(1391,1878069771875745852),(1392,13577366650333239771216),(1393,15772401871),(1394,1139547609688015048),(1395,16711876725),(1396,34155991687204313848217632),(1397,12765709898993713274909),(1398,66498742309027761852973196),(1399,999917328870269063),(1400,8228117150570334437518),(1401,73451098906579093064360014),(1402,1094503917034250410),(1403,100957333602311148436799560),(1404,15975704588691050037280),(1405,10551947467966604615705),(1406,75264192524144450668519590),(1407,15200626059232449781792),(1408,34156102417220997934006304),(1409,1441218405574606873),(1410,14020088509751939129436),(1411,132505111232681),(1412,73148203422957272563351750),(1413,71949394360434730372570712140381683743),(1414,1121527164267323593),(1415,1071962826737049773),(1416,8228225255655572308142),(1417,128107668996300),(1418,133606502392010),(1419,1139544311555875029),(1420,12282306710),(1421,13578425000094364835885),(1422,116009685147786),(1423,119861130215514),(1424,4427691495237074911272),(1425,1139547611231518873),(1426,12987070839973460172832),(1427,4612208486567603830816),(1428,309519165923766780675810918429),(1429,16712106225),(1430,589326561757607511421084901543),(1431,11142887365091109683214),(1432,7600896314764337471503),(1433,8670969634721742708875),(1434,9187564047072390119593),(1435,16644751449),(1436,549707643542602090121847193734),(1437,130857051955366),(1438,224306345467980),(1439,73450914515725943349526666),(1440,3394561215127013769238),(1441,102815746990219),(1443,118207768879242),(1444,100615985520787),(1445,129205167038618),(1446,134156727967954),(1447,133603213631654),(1448,121510733349021),(1449,856720400505552597449374777372),(1450,6774587278111916776881606179225670),(1451,4427691501835755520040),(1452,9187564040474582171816),(1453,8781695138456325701800),(1454,1139544862318362829),(1455,12282224775),(1456,1121518367435989142),(1457,16712106073),(1458,1925342),(1459,827009236169709322316370542671),(1460,1139547607406141609),(1461,136903762043084),(1462,136904365957321),(1463,999917878961954951),(1464,100617193595030),(1465,136903761952921),(1466,136905238446247),(1467,16712081624),(1468,11806479192865622130720),(1469,409871548636438542),(1470,8966117539901095518355),(1471,11806479192865622065184),(1472,139104932921525),(1473,75264524164654729448087584),(1474,8855419042361449373723),(1475,1950145502217682958),(1476,842273745968119942),(1477,14967037982),(1478,7896012694752607789190),(1479,102816619602074),(1480,136905372663977),(1481,139104932995265),(1482,15089945594790528114737),(1483,12282363950),(1484,842273747645841542),(1485,1058470171138973835),(1486,842273747646120104),(1487,102816619528342),(1488,1589821252104175642),(1490,1491059),(1491,1753209),(1492,136905506881717),(1493,100954604024644386245132302),(1495,14967070798),(1496,1067475172176052429),(1497,9335174031209609765079),(1498,2974049),(1499,1139541011611418792),(1500,8191340771957957787802),(1501,133603213631642),(1502,13577366650333239771215),(1503,1121529911972421813),(1504,76473745654664120950431898),(1505,1121529913650372809),(1506,76171514199768713013887148),(1507,127558517186767),(1508,133603213615258),(1510,111225787599529898595065903),(1511,8191340768109532520602),(1512,8781650092566125043851),(1513,1288112508703596558),(1514,179775788908616),(1515,3283912300070531317766),(1516,1842034374364004401),(1517,623984045235470949086717812768),(1519,136905372745894),(1520,8855491110951476633678),(1521,120409073868934),(1522,121510599155912),(1523,15975290227836303171606),(1525,63140865398124028405534711678618968136),(1526,1294369),(1527,1121529913046376658),(1528,1121529913046393045),(1530,1121528812796502221),(1531,8670969628123868012742),(1532,1094477525197996179),(1534,4169432583403485921312),(1535,4169450606598625550368),(1536,1071984268556034183),(1537,1089990971155439762),(1538,972895730904678534),(1539,1585335794418778144),(1540,9150666055327558607046),(1541,1089973376687399081),(1543,130306356682952),(1544,1044953322795352199),(1545,4169432585602442068000),(1546,1094477524124123270),(1548,8966117539901095993546),(1549,11584825526706189361181),(1550,139104932790453),(1551,139104530170037),(1554,12953510062),(1555,94568470143117),(1557,1135044011537268916),(1558,76171477058537498595442719),(1559,13624508557),(1563,37782289530702285125320736),(1564,71939277589826895562850446),(1565,544986136809275417),(1566,14899749047),(1567,11806479192865420779552),(1568,1747432393037717551),(1569,1824007878944710662),(1571,11806208973589042167833),(1572,1819489987075645487),(1573,120409073991837),(1574,1094492920843780243),(1575,133605831155925),(1577,133606435135701),(1579,71939277553795349765021835),(1580,981904030141407378),(1581,98967791960231),(1582,9003105606938620502163),(1583,12953452577),(1584,1071984269831037097),(1586,1589821252104241226),(1587,3394610785512663367712),(1588,14966579278),(1589,4169360520861242884110),(1591,990879889489027212),(1592,139102986313901),(1594,96768768688297),(1595,1135024764043100249),(1596,8855491099955487432747),(1597,10551947455322220896270),(1598,9335052420824927109274),(1599,1121529914053034165),(1601,8191327264457341853834),(1603,1094495120403939478),(1604,2312459641490674747247342876098591),(1605,8966135548799832473746),(1606,130304208887976),(1607,1094498968963571890),(1608,73450582456316567458594962),(1609,12282355862),(1611,8781668101465398689926),(1613,1288061931101593622),(1614,71939425163776185630834822),(1616,118210050842771),(1617,124259244040358),(1618,8781636581217151434894),(1619,8966104026902922166476),(1620,8338896709048270700678),(1621,133605092679827),(1623,37783101309035418944249882),(1624,12765709907790410670106),(1625,6235720160275852370055),(1626,16174817453),(1627,1071984269093101734),(1629,130857051480199),(1631,1135009371148263485),(1632,73148203427459772142018699),(1633,4612208486017848016928),(1634,8191340768109532520587),(1635,106114953109672),(1638,139102986543277),(1639,1504264403250921486),(1640,139104933011691),(1641,12322934006825852985414),(1642,113260301246479),(1645,7600896314770914394139),(1646,8855274911783164182555),(1647,7600923336362504347663),(1648,17531121683048928624328710),(1649,96768768688270),(1652,1071959527463968938),(1653,1071959527463968941),(1654,8781492451183923945640),(1655,824256600088977543),(1656,8781668110263102259334),(1657,1094505567106941094),(1658,1094505567107219622),(1659,71937949244090909535092874),(1660,9335124487216131694765),(1661,1139539913509036205),(1663,1135035763588415581),(1664,1116978479696125980),(1665,1117012564556595289),(1666,842273746907775115),(1668,13578388967448719728672),(1669,12322906976431257542726),(1670,12322906976431257542670),(1671,8191322730618527391891),(1673,71032730812578761746538634),(1674,8781668110813193617559),(1676,136351656935452),(1677,138553096110173),(1680,139104933011692),(1681,1139544862251368620),(1685,1071953480082710663),(1686,1004399485672153223),(1687,34155401386880458299793430),(1688,1085466478122492072),(1689,132503232192687),(1690,8191178614880561479833),(1691,1067482316853862573),(1692,1067475718978773158),(1693,1585329197416046624),(1694,589330187723269991831885389990),(1695,10551929455767118389273),(1696,136905372827824),(1697,12765628834750780792858),(1698,9187460452737296728210),(1699,13355929156955920621615),(1700,1135026963468754974),(1701,133606435135689),(1703,1085497818096672980),(1705,8043694749126906568850),(1706,1818831),(1707,117657945710681),(1709,134704335896755),(1710,136353804386393),(1711,9298212923638247186507),(1714,106113476559000),(1715,1053925882802675799),(1716,12953444525),(1717,1071953480082833547),(1718,8892330556458291216526),(1719,7969961806681882173575),(1720,76170369776458183301390358),(1721,1071984816164249742),(1722,986406529988247702),(1723,623997044324505298112630669486),(1724,66498004340183972199989396),(1725,1818799),(1726,4612231004564197171232),(1727,4427691501835755520039),(1728,10603733025),(1729,1080977172481056822),(1730,7600878300365559554063),(1731,1585329197147611168),(1732,8006850813222993854616),(1733,119311374590104),(1734,12886196257),(1735,37783211921949165929889821),(1736,2031830),(1738,12282093703),(1739,8043708243427744768027),(1740,9150666055327558205606),(1741,1135020366264770638),(1742,15973703839),(1743,12953313433),(1745,71939794188743396533059756),(1746,12953313437),(1748,824254949747736714),(1749,1121523862846480534),(1750,76171182144862937689759914),(1751,12765628834200420999194),(1752,13355924648408021327914),(1753,8043492070650799120522),(1754,71938687118358557056286871),(1755,6715326496793754263686),(1759,72846562281876172924600518),(1760,1135012669683376192),(1761,133605830647955),(1762,139104395952301),(1763,133603213631657),(1764,130304678707373),(1765,12953444521),(1766,10201079841),(1767,856725236946700783730016108570),(1768,15089576277628300705802),(1769,8191345281055143190685),(1771,133603213631658),(1773,133603213631623),(1774,34155253821948813988233265),(1776,10552217697139460145183),(1780,70729798237272470224715911),(1781,1139544310817661106),(1782,1094498968694874259),(1783,12282380463),(1784,9150639005135377129515),(1785,777488611213829415970521333810),(1786,118209782268039),(1790,118209782341791),(1791,1121528813333438615),(1792,8633760842366491402264),(1794,100617059377302),(1796,100617462005907),(1798,981870484633411611),(1799,86446239585456102966550542),(1800,139104933011688),(1801,7600761188634916790331),(1804,827014676003959742973000204302),(1805,10552519497137359413270),(1806,16644980918),(1807,711654509138894875),(1809,225322920576877649162462814222),(1810,117661569540174),(1811,2031731),(1812,8633760831917237985303),(1816,1094503914618151085),(1817,11806425149670160719904),(1818,11806208974138932191257),(1819,1621361843598065703),(1820,114852565058373786924490781),(1821,23878056036510077672480790),(1823,1414215499172503602),(1824,837769598330101899),(1825,34155401386895302713409567),(1826,1099011913835569335),(1827,1067475719515660461),(1828,222659493994568),(1829,100616455266439),(1830,12282175623),(1831,9298212957725321977899),(1832,837770148085809267),(1833,563012632228634696),(1834,102816284008587),(1835,9335156016812308390054),(1837,1288112508703596570),(1838,1558365324012306458),(1839,856730678146176996341057290266),(1841,8781582520977380950155),(1843,3173164278885084381190),(1846,1121529913650045097),(1847,4827792903874025806038125906051206),(1848,623997044324505298113033273515),(1849,8966135553199758000274),(1852,1071953480082833423),(1856,911200039874571547719789625392),(1857,128104380047494),(1859,1098977826827378841),(1860,2170445636063934492872013892542489),(1861,1139544862251368629),(1862,15938549891768062181424),(1863,950361788171845811),(1864,74055598854023834181697709),(1865,139104530170069),(1866,1053947873034772511),(1868,133056477839526),(1873,139104933011613),(1874,131954281685039),(1875,16711753881),(1876,8228216246803560079508),(1877,86441553765684210439553055),(1879,14056981969858187427872),(1881,1135043460169924701),(1885,129205166882955),(1886,102816216883354),(1889,14630756445),(1893,138553297944777),(1894,1004388484850630684),(1895,14966579290),(1896,1982551),(1897,1585399024054927392),(1898,1121530462466654360),(1902,16912711773),(1903,1121524412534620214),(1904,16106790991),(1905,16107814993),(1906,106115422855322),(1907,83567246254135),(1910,10551893420373096783894),(1911,86441406191725022686732313),(1912,3394610784961363705887),(1913,76473745663672971553325268),(1914,14966972446),(1915,623994323982922476310088769550),(1916,9150148061095256358944),(1917,102816619577490),(1918,71939646574234220350521511),(1922,225324734113190033643867955206),(1923,1491065),(1924,2031798),(1925,12282150951),(1927,1753270),(1928,16913219677),(1929,1585405621929902112),(1932,134702188167317),(1934,9298239962829606625341),(1937,34155548960842945191600160),(1939,14967070750),(1942,8892402629997260775591),(1948,14967038030),(1949,139104932307058),(1950,126039482375444899868139551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2572373 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144765804902fd 0x3415185630532 0x11e407b8967126a 0x6fc09e850b0906) (w 0x382414682d1022e 0x6540f38ad71bde 0x3de1a681cf1926 0x309407b828509fd)) (q (w 0x9ec2c1881c81ef 0x45e2e385c1030a 0x1f343f1807704b5 0xa4a09ec82d10ae) (w 0x65640b87d919be 0x21a4095846d15d5 0x1b8c3c581bf91da 0xac402b89f484b7))) (q (q (w 0x1f04132cbbb1bae 0x1f3413d8b7f04cf 0x99e1958266850b 0x2cac5bb8e911789) (w 0x154c133834704e6 0x99e32382850b5a 0x193c121844d0ec9 0x5bc0b688110592)) (q (w 0x4ac0df868d0ef2 0x13a430e86210f16 0x285419d834703ee 0x29142b7880482df) (w 0x2c54295820b072e 0x2cac40f42439292 0x17d4121881d0b06 0x13a4327864d0b02)))) (q (q (q (w 0x99440242439046 0x6fc3bc82430662 0x96c0b787f30fb2 0x1874768862502d6) (w 0x7c40c4416b896a 0x198c768416f826e 0x247472a8db2837f 0xbb44348e5a83e3)) (q (w 0x7c43c682670dc6 0x6fc3de831d024e 0xac43c9816b096a 0x198c3e841bf9da2) (w 0x3b440b5861d037e 0x17f20b5c6250f1e 0x2cc73941bf86fa 0x2a82121c2b1141a))) (q (q (w 0x1b4510425b80fe 0x5ae0b5879084cb 0x33c40038cbb19ed 0x2f12133c1e70b76) (w 0x2b5c3fe8edf1c22 0x2b5c40042858b76 0x9f413a878d050a 0x12c2142c2730466)) (q (w 0x2cac5bb845912f6 0xde42e0428d8b5a 0xf4c202429386ea 0x23d451b4299880e) (w 0x2d4c19888488547 0x23cc4a983110982 0xdd67068e0f0d2e 0x174a026c04d05d5))))) (q (q (q (q (w 0x3bc246437d8492 0x1122077c3690866 0x1e1c3d18789092e 0x64a1e9c7970f26) (w 0x10e63a685011bb6 0x3a62224c15b1325 0x7844c38b9f08f6 0x73453885b90ab6)) (q (w 0x1166041819e889b 0xd9e1ad8b6b06cd 0x36fa0efc1df0099 0x351c425446d8b5e) (w 0x12c66f7806088f7 0x17aa274c50b1831 0x143c2bb44ff8c06 0x15de2d98cf48adf))) (q (q (w 0x15c22e0c50b1395 0x14346aa45718b5a 0x1a362de8c568cc7 0x35ea3b2c50d13e5) (w 0x145442648118a26 0x64e2808192906b 0x318222cc51508b1 0x143451f484d8b76)) (q (w 0x21c64b28a1290a7 0x1662451c50d1981 0x34dc0c645998352 0x227e0c1889e831b) (w 0xbca464c5bd1315 0x14452042f3862e 0x23d60038962919f 0x28e248ec155139d)))) (q (q (q (w 0x8e42c642ef85de 0x11366e3844c8b1b 0xbc42a3890f0c89 0x156c0f085450b72) (w 0x243e0e68b348a8f 0x24724adc5ad1aed 0x1394223407b80f6 0x24762558884888f)) (q (w 0xc8a4b2c48f1b0d 0x704092432382ba 0x261e4da818a92f7 0x142c3ee8ac9190d) (w 0x218c47f47dd885e 0x2636438800c9317 0xda400388951905 0x26d66548ca31976))) (q (q (w 0x272e4328c0f0805 0x30f24e7c5e30909 0x2acc42740f781ee 0x27ce42e87d1108e) (w 0x2ef2333c20f0ccd 0x1545dc49f58a9a 0x337c5654a0d80a2 0x284e40d88050fb2)) (q (w 0x125c63b84e50f65 0x285623185210a3e 0x161a51fc5bd1cc5 0x34ec09e45878c0a) (w 0x1c9c6668a419a36 0x4b41d08e0f10d2 0x1a443eb4a45917a 0x37fc31782468d23)))))) (q (q (q (q (q (w 0x254c56383131cbe 0x383c34b867511e6 0x1a444b687811c1a 0xccc28585911a36) (w 0x144428980f70f1a 0x213c18387b48f03 0xd1423c820f125e 0x29a61998ac70626)) (q (w 0xca432c85810f9d 0x1d0c37187cf94d2 0x1a5c434867511e6 0x14441d08e0d1c1e) (w 0x144c2c8845b0a16 0x288a534c0f70666 0x387c107839d09ce 0x1f7c3f087bd0fae))) (q (q (w 0x29a43c047bd8fb6 0x144c3c683330f7a 0x29023c0c5110a16 0x1c9c3c0812d0f9e) (w 0x19d447987430dc6 0x3834707869710d2 0x1e3419987bd0742 0x164422d850b0a22)) (q (w 0x211a096c0f70a26 0x2af42c08d410276 0xd1414e864f04e6 0x1b8c1888e5f068e) (w 0x21a447989530ef6 0x25b47068e0f0d2e 0x193209dc1a50d22 0xfc198829f1526)))) (q (q (q (w 0x1fe420584a10936 0xdec41487b30f92 0x1f2c1b987c4834b 0x14740d2832f0662) (w 0x1dec3938e5f0a3e 0x3dc34b886912a6 0x346c2eb87931c1e 0x6960d886911c1a)) (q (w 0x4ee3c58d1b0276 0x289c5038e290ff5 0x147439388ed0f32 0xcec52a883e853f) (w 0x142c394877b1036 0xb1c082816c8d23 0x281c3da881d0676 0x3dc3488a270256))) (q (q (w 0x1cc4349850b053e 0x6c428e872711da 0x1e6a082c5131716 0x5b639388ed144e) (w 0x2dac2a68b5d11b1 0x2a0c2c086411c22 0x116c285816d1092 0x414395897d1716)) (q (w 0x41628981b10a3a 0x8e403b807519c1 0x1efc6d88569118e 0x10842f58e450a4a) (w 0x2a346338131026a 0x1f241ce8d4316a6 0x142c08287cb0f4a 0x1d0447687310d3e))))) (q (q (q (q (w 0x2e2c0d8851d0e4e 0x19ac35441058a26 0x130400a80c50746 0x6bc57d812b140e) (w 0x20ac41487af0f8a 0x14442eb8463020a 0x1cc434f86290a16 0x6c428e872711da)) (q (w 0x226a00ac5131716 0x29bc0e941059386 0x338c6a7824d1b5a 0x77411389c31292) (w 0x16ac43d8a79001a 0x10cc23e842b0bda 0x197422d8b4d0a56 0x4160828d1282db))) (q (q (w 0x257c0e985571099 0x2cfc72089e2835f 0x26ec10d818d19f6 0x63629581af03a6) (w 0x166c45f8deb06b5 0xd941b7826b1ad6 0x25840ee85d10736 0x8e632e85570516)) (q (w 0x1b92135c769097d 0xa2e1958b7f065e 0x1b4204837d04d9 0x1a5c39488b50a3e) (w 0x22da14fc2870cba 0x9b2163c32b097a 0x2c1a1bec9c31b5a 0x155c2bb81fd0832)))) (q (q (q (w 0x29841ab859303a6 0x19741ac85110a16 0x3c7439889908747 0x252c1ba89db00f2) (w 0x3dc199885f19aa 0x1843c68d1b0362 0x6340bf82b703aa 0x2c4de82291b32)) (q (w 0x120c1cb83bd039a 0x223c52c85a907ca 0x116c289878b0746 0x2fc43b8829d06ae) (w 0x10ac2f58461162e 0xd64288850b14c2 0x5ec002418d8cba 0x3243fc40058342))) (q (q (w 0x34c46cc42298f66 0x79c0068b191ad6 0x2fc432e8ded01d2 0x2b721d1c0610b56) (w 0x2c0558e6f03ba 0x1842d583a31916 0xd5c28985110cba 0x17ac2308771189e)) (q (w 0x1afa1d1c18d0856 0x1c2448986a119a6 0xef643384010e4e 0xf9643384e51531) (w 0x250c54c8d8f1a31 0x370c1f281c302f6 0x2fc422d8c8b05fe 0x10ac2f584610bea))))))) (q (q (q (q (q (q (w 0xe8c2648b170a16 0xa1c48844198a26 0x16040bd85d30276 0x283c72f44bd8c92) (w 0x12f40e945778fd2 0x60225ec65d1186 0x58e0b481630096 0x30c1ae898f149d)) (q (w 0x16946f9888f1dc6 0x58c0bd84bd1716 0x1c24476877b0aee 0x1c9c394869f0cee) (w 0x10740e188770e62 0xd5c22d85110cba 0x17d45f88771053a 0x63421585eb08c2))) (q (q (w 0xe8c2648b170a16 0x12f620c8ded0a26 0x2e2c3c680770259 0x21246448814825b) (w 0x164e41987e910a2 0x202c183820f1199 0xccc2c984e50f66 0x33fc6a482d90992)) (q (w 0x79c22b8c928cd7 0x3acc335878d0b56 0x175c1d18419097a 0x2c5c289850b0a22) (w 0x6343b8829d17e2 0x175429c8af08747 0x274c20e808b077a 0x1974492835d01ee)))) (q (q (q (w 0x14440d28b8a8833 0x696289833f0a16 0x144c28585110831 0x15c44e983bc8833) (w 0x32d46cc445781ee 0x106422b81d303da 0x2fc4288865d07ca 0x144c58b850b031a)) (q (w 0x12241ae800b0012 0xe8c07b8c8b0156 0x1066627842b0ee2 0x244c30f87eb0fe1) (w 0x14e464685d110ce 0x22c0478af104da 0x18449280f70ece 0x246225ec1cd0cba))) (q (q (w 0x12f603084bd037a 0x12f40e9823118e9 0x122420c8061124a 0x322c004800b0156) (w 0x142c28883a301ee 0x2fc458b8c4f0a26 0x6342158771053a 0x2acc2cf8d188747)) (q (w 0x1de435f88ed0472 0x244c32e8133088e 0x1a84289892d0a22 0x346419d89428833) (w 0x10646748503124a 0x88c158865d1532 0x2fc42d58867117e 0x63421585eb0bea))))) (q (q (q (q (w 0x1dc41d182b10a16 0x18bc3d64419962e 0x250a25ec7bb0f72 0x265441145d19876) (w 0xbfc25e85d110ba 0x15c45328456897b 0x32d42b144578cba 0x197422b81d316b6)) (q (w 0xdcc4b7445780c2 0xc7c03c812700ee 0x6562cf821d032a 0xdbc2a5802f0911) (w 0x7b40fe839a8ac7 0x219c0ca84bc8ba3 0x74c15889d307ca 0x17442a285571716))) (q (q (w 0x22fc64b835d077a 0xf944e984570ac6 0xac420c80610f1a 0x17ac2fa818d0746) (w 0x313c58b877117e2 0x144432e83570856 0x68a0c6c5130a16 0x100439388ed034e)) (q (w 0x167c68d88670b62 0x325c0ee816d03a6 0x22fc210847d0a96 0x144432e8a910c32) (w 0xac44e9818d0a16 0x93467641958a26 0x68e32e81d30cb2 0x77442682050641)))) (q (q (q (w 0x68e32e81a3034f 0x1512190c65d07ad 0x166c0e985571e5a 0xef41d1c65d1b8a) (w 0xd741b2835b0642 0x144432e81a3192e 0x274c0c6845b0a16 0x68e0ca85130562)) (q (w 0x74c1ad81051939 0x144432e8cf90642 0x416158818d0a16 0x179c1b28c090911) (w 0x116c32e865706b6 0x1fe445887fc8643 0x187c3fa87d50ff6 0xe741d843658942))) (q (q (w 0x20c4423884f0192 0xd961b288010fce 0xec63dc861f0f51 0x1fec3fc8b010ff9) (w 0xf5e250861f0fea 0x211c27385030fa1 0xec41b2878d07ae 0xc841aa888f06ba)) (q (w 0x3e428585110cba 0xf5e28982b50562 0xf5c3a583a306b5 0x274c0c6845b020a) (w 0x4160d181950a26 0x6562f5863b0911 0x68e0ca84730411 0xac407c865d0a86)))))) (q (q (q (q (q (w 0x622104c513056a 0x335442f85810322 0xc7c14b812704a2 0x6c43c68d1b043a) (w 0x154c29c86ab1aca 0x13fc32285f50a9a 0x82423b847d0bd6 0xd6c2cf80631716)) (q (w 0x24ac58681d3117e 0x142c288865d020a 0x472082c18d0a26 0xec4bd411d8076) (w 0x1846b4859f1e32 0x144c2f5800d03a6 0x12ac32e8b0d056a 0x4720c8c1051256))) (q (q (w 0x22fc587859f12e6 0x12ac0e9819108fe 0x144c32e892b161a 0x4760828061031a) (w 0x2a4432c824d19d5 0x2c3c4b981c11d52 0x116c289865d0b3e 0x22fc0e98061031a)) (q (w 0x1840d3811d020a 0x31d2082c65d020a 0xa0a08ec84d040a 0x19fc26286c7199e) (w 0xbd417e834b1036 0x19c438682e705f2 0x38ec34c869b04e6 0x8cc14e80771dda)))) (q (q (q (w 0x244a0c8c0c90356 0x142c0c885110346 0x152c0ea85430562 0x1e1c158878f0cba) (w 0x152c0f181d3005e 0x1843c6865d06de 0x4165c581050b56 0x209420781ad1e25)) (q (w 0x2ef43ce419192ae 0x130c47687270322 0xc74093854d073a 0x21245de88428323) (w 0x12fa0c8c54d0322 0x33fc74a884b11f6 0xc7409381911082 0x12fc47c82be8323))) (q (q (w 0x68e414883309ca 0xb7c3c682170071 0x6240c3878f00ee 0x1a7c4768685035a) (w 0x6443ae87530dd6 0x25142a989310346 0x49c3c585ed0bea 0x197423e8543063a)) (q (w 0x142c28985f30842 0x372432c40398a22 0x26f410f8b3e8323 0xbb401c41a78cba) (w 0xc740c88619034e 0x150c2a5820103a6 0x17cc2f6847f08fa 0x142c288865d020a))))) (q (q (q (q (w 0xf9a01cc18d08b6 0x12c4ff824d0836 0x354c0b48c970432 0x30dc3cc404b8612) (w 0x3b8c3c887930f46 0x9cc0b4cd8d020b 0x69e02a8a2b04da 0x1f6c4148137100d)) (q (w 0x2e147888a76835b 0x78e771878b141e 0x1a6c4be8a490f39 0x78c3c581a30312) (w 0xf9c2c0834b1b1a 0x17403682690836 0x1c0318c97034e 0x150c10081d30a9a))) (q (q (w 0x2314597405d8a96 0x1e2c0d1807713a6 0x199a031c9450aa6 0x68e420880b0452) (w 0x4dc27284b31019 0x1ecc0d581a2834f 0x2e1403b840f034e 0x154c3c58063141e)) (q (w 0x17400641a3928a 0x17d421085ab145a 0x17b4176804b128a 0x634586835b08fe) (w 0x150c10081d30aa6 0x17cc219847d0a96 0x142c289845b0072 0x6b2025c65d0a22)))) (q (q (q (w 0x1843c680630346 0x7542fa84210096 0x150c23f85ed05da 0xe42f9847d0a96) (w 0x1974288850b0a26 0x1e6471187908097 0x132450989df19aa 0x914030878d0696)) (q (w 0x2bd41cb820b0436 0x10843c5804b13aa 0x154c0c68b0d06b6 0x152c2a1820103a6) (w 0x144c01c85f308fa 0x12e32e85110a16 0x338202ec1371b5d 0x15b403a80770262))) (q (q (w 0x333c53d805d0986 0x1d4c38488ed0e82 0x1afc32c85811492 0x1a84489839d1b8a) (w 0x142c288892d10ce 0x74c119854d0842 0x150c2a5820105da 0x144c23f865d08fa)) (q (w 0x18c2cb865880c7 0x8040e9804b13c6 0x17cc23e85430a96 0xdd2025c45b0cba) (w 0x5fc68d879119aa 0x13c4a48597000a 0x27544de8221072e 0x70c0c040058f16)))))))) (q (q (q (q (q (q (q (w 0x2e2c5ed8c2c809f 0x144468d812d0b22 0x1e3419980610a26 0x201a031c50b01ee) (w 0x13a096c8290516 0x3dc030845b0a26 0x203a027c06300be 0x17e421884b1912)) (q (w 0x142398641009d 0x7ac006818d017e 0x356c3c681e103a6 0x3dc2a581e700c2) (w 0xa7423e8433056e 0x144c22d80390096 0x195c32e85110a16 0x12c01c845b1ab6))) (q (q (w 0x36641748320800b 0x73432e859d0b42 0x13e22d86030cb2 0x18e2a5848305e1) (w 0x14e432241a38cba 0x6542a141a788ee 0x68c17481a7032b 0x78403141a38cba)) (q (w 0x68c30c804f03a6 0x17ac025818d0cba 0xd44264404f800a 0x1e341d883650342) (w 0x31aa031c231023a 0x476403880f14ba 0x395c6d1808b1ae5 0x814103812100c6)))) (q (q (q (w 0x151430181d30aae 0xd6c666854b06ba 0x19742a584771676 0x116c289850b0a22) (w 0x29c0058009031a 0xe40278c8b0156 0x68e00285eb0096 0x78e3a588b306b5)) (q (w 0x8ac1ae8b3f00c5 0x7f40ee854300c2 0x18e32e81cd0402 0x18c0e98ccd0641) (w 0x144430181a303c6 0x17ac0c6845b0a16 0x322c055800b0a26 0x12c01c8005009e))) (q (q (w 0x65632e819480c7 0x203c3e0812b0141 0x201c4058815101a 0x109c4b6899e8143) (w 0x164445e80a11c1a 0x86c59f41a39a36 0x144c32e8e6e83c7 0x1dc3d742018a22)) (q (w 0x68c21382f9148a 0x346c35880a10362 0x20cc65787c48347 0x68c0d280771056) (w 0x28409e8e0d1372 0x144468d86b10362 0x286289845b0a16 0x1940bc8a950385))))) (q (q (q (q (w 0x804030878d0142 0x28f2032c51308b6 0x217c66a853d06ea 0xd2c0bf85911a36) (w 0xf6410582450f1a 0x275459f81e3072e 0x15142a980650f16 0x74c1ad8195034e)) (q (w 0x18c548892b161a 0x2c6e180a70156 0x17d40278c8b0012 0x12c14e80050bd6) (w 0x142c288865d0072 0x160c6845b0a26 0x210c40782c7103d 0x28f40c4403990ae))) (q (q (w 0xdf44c2404b9c1e 0x104416404f8cba 0x2cc441588330cfa 0x864138406380ee) (w 0xe7456540659362 0x1fa4424881510a2 0xb1c40e40a19066 0x29e3f08841101a)) (q (w 0x1920c6c65d13d9 0x1541e140658cba 0x24005808a832b 0x69619d8ef88347) (w 0xfea0d3cd5f1091 0x69c5d541b182e2 0x274a0f1c83310ae 0x3a4702420180c2)))) (q (q (q (w 0x5f42c8420980c2 0x103c43742198342 0x1a8427282128443 0x24b44338a991226) (w 0x1843c689d30427 0x8ae18f81270562 0xe742238341143d 0x2a6448986a109ca)) (q (w 0x8c64a186bf10ce 0x2c3c2d8852b0a4a 0x144432e852b0456 0x144c15881d30a16) (w 0x116c00285e50cae 0x3c445d0851e8457 0x2c2c7464269873a 0x21243fc88431036))) (q (q (w 0x1e6c6c682690fbe 0x1d72141c2730562 0x20b440b85c51616 0x1f6c3fa883315e6) (w 0x9cc1588ee30506 0x2c3c2d8852b1b1a 0x142c288865d19d6 0x179432b851303a6)) (q (w 0xc7c093845b000a 0xa5e29580048507 0x18f4174c9f51085 0x147c2478cff09ca) (w 0x69c4be87270a42 0x624437869b10d2 0x274c77187950f16 0x1444285851319aa)))))) (q (q (q (q (q (w 0x1843c682971656 0xc7c093822b0506 0x116c00285e50cae 0x36c45da851e8457) (w 0x219c48986a109ca 0x174c20489d31532 0x8c2141c65d1a82 0x13940f142f58696)) (q (w 0x3bb439782291a76 0x1dc33a870f11be 0x103c772811685fb 0x36c442541178a9a) (w 0x1d1c28581171086 0x1d6c13181d50a92 0x197403b82fd0d86 0x45e288850b0a26))) (q (q (w 0x147c6038d0917d5 0x1d0446f87530ef2 0x2f842fb84e50e8e 0x45c4148833105a) (w 0x18a428585110bae 0x144c4e985130f16 0x1e341b7828305ea 0x266c10e800d00c2)) (q (w 0x87c10b8249062e 0x144432e822b0416 0xad40e985250a16 0x179432b85130562) (w 0x5208bc45b000a 0x217c29e401596c6 0xc6c105822b99aa 0x49c288878d1716)))) (q (q (q (w 0xa0e08b831d0a26 0xa0c17ac2170635 0x1912141c1d3022e 0xc6c20e899b145e) (w 0xa0c32e8553129e 0x24c40e981170a22 0x1e32141c1d3022e 0x2fb414182f50426)) (q (w 0xc7409385130a22 0x74c08b81910a16 0x3402109c29708b6 0x4f44a789f31552) (w 0x147c69d851d0812 0x21a44a987271cbe 0x346c03b81890d2e 0x20c452a882c827b))) (q (q (w 0x1ebc03c8c3b046a 0xccc09e882b1066 0x7c4030878d1716 0xe7c4758d1b0b22) (w 0x144c288821301ee 0x644285831d024e 0xa5c22d81d3022e 0x4f649083a0822f)) (q (w 0x1e1c3cd8e890f21 0x7c678881918f1e 0x244a109c7990f2a 0x16042fb828f1a82) (w 0x83c07b8d471b62 0x1ebc064889e8507 0x1102147c7db0fea 0x147c4ce813906f6))))) (q (q (q (q (w 0x35246e78c070efe 0x237c1478eab0fd2 0x1d243a3869f0e42 0x201a09cc0f70506) (w 0xa0e07b87d703e2 0x1f844158cff0321 0x3dc2eb82830272 0x4e410987de8273)) (q (w 0x1e3429580f70a4a 0x142c2888cc700c2 0x45c00281d30a26 0x68448c82008273) (w 0x74c09c85130403 0x1964126834a8273 0x4e60e9845b0272 0x5fc45e813d1225))) (q (q (w 0x86420d8395022a 0x122403680dd13fe 0xd6c13685330a7e 0x34e42f1860910fa) (w 0x16742d08c8d049e 0x144432e86590cae 0x142c03081390a26 0x140e9819b022e)) (q (w 0x74c22d8c7108b6 0x20cc0968816822b 0x4dc134412d8fb6 0x3634402881b103a) (w 0x283c1348850827b 0xa1c0b442139092 0x3cf440b416984e6 0x1a2c1344219900e)))) (q (q (q (w 0x9a479e880c84d3 0x147c3948219027a 0x20ca09ec79909ca 0x15ec09ec13d0426) (w 0xb7c5bc42138f16 0xa0e0b4821284d3 0x254c3bd864f0aed 0x12c1d0896d0d2e)) (q (w 0x15a2025cd1b0f26 0x219c48986a1073a 0x250c163879085eb 0x122421080a110ce) (w 0x5f408981190c8a 0x68c4ff804b02fe 0x14cc29f806d0f16 0x32341278d3904da))) (q (q (w 0x19746c682830b02 0x18408a816908b6 0x140e981170272 0x286288850b0a26) (w 0x282089c0390fc5 0x74a050c0050a56 0x27fc0bb411582d2 0x9b403681a30096)) (q (w 0x1e2c2c08c8d049e 0x454025c52b0426 0x70c4e981d30cba 0x1ecc2cc881a822b) (w 0x274c3c581f10ff2 0x4543c6852b19aa 0x142858511025a 0x4e405089d3022e))))))) (q (q (q (q (q (q (w 0xadc21f41158a26 0x60463780bf08c2 0x197409d8213049e 0x45c0e9845b0a16) (w 0x9cc05081c313a6 0x217c288851319aa 0x142958139022a 0x2fc025878c817f)) (q (w 0x274c0e1811504e6 0x74c28585110cba 0x4e42898117000a 0x69c110404b8142) (w 0x225a05fc833141e 0x1ecc40d818b05f2 0x4563fc880b0452 0x1ca43a089d10431))) (q (q (w 0xb1c40b41198e4e 0x139408c8d3b100e 0x4ee05f80a7022a 0x205c3d7832b0fa5) (w 0x5f63fa81ad100e 0x203427281191a75 0x2f9c3a441199016 0x21443dd8db10192)) (q (w 0x20cc4248803102a 0x91c6d8417f9c9e 0x1d0c43386a10c3e 0x1e3403b88c70d2e) (w 0x5bc3fd41819576 0x1dc0c087f90fe2 0x160417a41a78f1a 0x21cc34b86590e86)))) (q (q (q (w 0x219c40988010192 0x14ac1d88f07035b 0x24b428884c90a4a 0x28402580050336) (w 0x144c22d81170272 0x391c32c404b8a16 0x103c53583328143 0x1e346448dc51096)) (q (w 0x132416c85d70142 0x2bfa109c51308b6 0x16046a38741060e 0x1e346e2882d0cb2) (w 0x84c050882b102e 0x116c26485250a56 0x95a10cc5110a26 0x14ac16c884f0142))) (q (q (w 0x13242eb82191062 0x1444289845b0336 0x1dc6e2811c8433 0x284406878d073a) (w 0x132410c88070a56 0x1444289845b0336 0x3714445805e823b 0x284420878d041e)) (q (w 0x206c42383071182 0x175c08e88291016 0x132416c850b0a22 0x2e2c22d819b0a26) (w 0x1ee4295821280bf 0x1e9c3d787b30f56 0x142c288819b00be 0x7ca02fc45b0a26))))) (q (q (q (q (w 0x1dc06381891e0a 0x1e3208ec69f113e 0x213c1978c89053e 0x175c5c188471062) (w 0x25343c642138656 0xb1c139806d00c6 0x2be43c142198516 0x84c10c85231086)) (q (w 0x84e16c865d0656 0x79c0b48e7906e5 0x205c40e878d026e 0x197410983331036) (w 0x144c28585111d86 0x215a109c52b0f22 0x9bc6a0806d017e 0x1e3472381e702d2))) (q (q (w 0x175c109859310ba 0x144c28585110cba 0x2b5a05fc52b05b2 0x229408c416982d2) (w 0xe413d812d081e 0x2f4a01cc063014e 0xa7437182ed10d2 0x18bc3d9866b1606)) (q (w 0x164c199832b02de 0x472031c4c905b2 0x301c3178731066a 0x201c3d58a5d09ca) (w 0x20a2053c6291016 0x33fc272806300ee 0x164c053832b0c5e 0x2fc0b4878d0666)))) (q (q (q (w 0x14ac26482d90bae 0x144428585130f16 0x4e4025876d00be 0x12e00281d3022e) (w 0x175c1f180390b25 0x18e58c804a80bf 0x1794199865700bd 0x35ac1758b4f0f1a)) (q (w 0x28142a48557040a 0x78426480630906 0x144432e82d90412 0x12c292845b0a16) (w 0x17e00282970a26 0x1fe43fd8c890fe1 0x5fa031c7f50faa 0x152423b89590072))) (q (q (w 0x19742eb81a70ab6 0xa5c129805f0096 0x144c00285250992 0x144c3c585110a16) (w 0xa3c4358aaa8073 0x1e2a053c82d0f5e 0xc3205fc27b107a 0x1f8c63c81a700ee)) (q (w 0xe40fe81ff017e 0x1494129804b014e 0x1402f84c900c6 0x14442858513052e) (w 0xe744c340398bae 0x29e40f87ad0192 0x206c40b881d19be 0x175c03180390fb2)))))) (q (q (q (q (q (w 0x17c14b850b0a22 0x191201cc5130992 0x156c05fc66508ee 0x187c0d68230822f) (w 0x24b4264878f1576 0x197401c878d022e 0x149422d850b0a22 0x1414b85130096)) (q (w 0x45c784403980be 0x17c025803900c2 0x3060e080c08073 0x1afc350854f10cd) (w 0x17a418e41199226 0x35bc244812102e2 0xdc0608119091e 0x1b404581a306de))) (q (q (w 0x19746b5826f168e 0x17c289850b0a22 0xa5c1df81dd0072 0x70201bc0050096) (w 0x11dc09181210362 0x80c2a48c110906 0x144c32e8037040a 0xde02581dd0072)) (q (w 0x1a8443387091a15 0x18cc17d86e31226 0x30441ae8503077a 0x197413982050a92) (w 0x77401c805f0a16 0xdc0258297077e 0x8c201bc5111dc6 0x34b424485e30cae)))) (q (q (q (w 0x35ac137808b06de 0x142c288865d006e 0x17c289852508b6 0x14025829703ba) (w 0x123c03681188117 0xefc01b808b04de 0x17c28585110cba 0x45c14b804b03ba)) (q (w 0x29c40e40378096 0x22e3ec87f31036 0x1fe470c81f30e21 0x103c5c5827b0d7a) (w 0x144c264808b0a22 0xa7439940a78a16 0x19c46d8825505ce 0xbe434b86990e86))) (q (q (w 0x1ff439780c90b32 0x1f8c421884b0f6e 0x1494285808b014e 0x1414b804b039a) (w 0x1843c684c90072 0x22e289805f006e 0x20b43d7827b0b31 0x22c3ed87f5102e)) (q (w 0x1e34030805f0a22 0x17da045c513006e 0x29e0cd831f0416 0x29a08cc4e51065) (w 0x21a43a08187024e 0x2aac06486e31226 0x29e3ed87f50f5e 0x116c05380771715))))) (q (q (q (q (w 0x14442898cdf0992 0x1f8c03b882c814f 0x1e3404580a7023b 0x144401c803700c2) (w 0xa5c28980050a4a 0x1794399403780be 0x250a045c6570073 0x21dc39886eb0692)) (q (w 0x152423b8b7705fe 0x19741cd827303fa 0x144c26485570a16 0x17c030808b014f) (w 0xdc11c845b039a 0x4860258297000a 0x14941c281811259 0x184264812100c6))) (q (q (w 0x12c01b82390f1a 0x144c14b800500be 0x29c2eb85110a16 0xdc11c806100be) (w 0x14443ca804b052e 0x244c62f81a6806f 0x184045878b01ee 0x14442eb839b0472)) (q (w 0x734292845b0a16 0x12c48782910a26 0x17e01b865d000a 0x17a053c51313a5) (w 0x18202fc0050a56 0x48602580371b96 0x73432e8c5b1a79 0x116c6e5808a825b)))) (q (q (q (w 0xa5c01b804b039a 0xa24096408b800a 0x244c0d3892c825b 0x175c0cd834d0342) (w 0x604489413981ee 0x22c096813882d3 0x144c2858511052e 0x12c002852508b6)) (q (w 0xd2a045c121006e 0x29c423b854903fa 0x3dc32e81690ab6 0x18c3c585110a16) (w 0x149428585110bae 0x4b43c680f70242 0xdc28980050096 0x4b6289812113a6))) (q (q (w 0x156c31f81170071 0x14025812d039a 0x2a6430b88668073 0x244c39386bf0d42) (w 0x144401c89d310ee 0x3dc090805f0a4a 0x142c0028513006e 0x16002852b0116)) (q (w 0x116c53784431839 0x195c3d14037800a 0x182c3d1403988b6 0x3c2201cc0050072) (w 0x20b2025c0050c0e 0x6447718be10b92 0x1cac4be8b2b169a 0x153424784e5180e))))))))) (q (q (q (q (q (q (q (q (w 0xd340d08bbf06e2 0x2ea4239834b04e6 0x144401c804b1e12 0x2ffa02fcb8b000a) (w 0x2d3442188410b06 0x123c02f88291656 0xd340d083710a9a 0x12c7848ba908e6)) (q (w 0x14288850b0072 0xaac07f861080bf 0x34ec41086be8117 0x1a8455988ed0e4e) (w 0x219c4968d1902da 0x191c68d85111226 0x184512869d0072 0x142c289804b00be))) (q (q (w 0x144c02f8a250ece 0x12e22d86568073 0x17e08d84790249 0x17bc239847f0245) (w 0x1402f82d505a2 0x250c0d28d1880bf 0xe428985911532 0x184208bc50b1a36)) (q (w 0x1a7408b411b8866 0x12a401d41218096 0x18445a38009023e 0x73c289850b1462) (w 0x239a092c2d505a6 0x219c4a18d190676 0x17d4303860b1532 0x1644002850b0242)))) (q (q (q (w 0x48601c851304e6 0x144c00282ab0235 0x4942f7411b8a16 0x14155805f0236) (w 0x346419d8b268237 0x8c2092ca991286 0x47c695838d0a56 0x17cc2928125091e)) (q (w 0x181c16982d51d52 0x73c288865d0bea 0x4840308591000a 0x70402f850b1a36) (w 0x9ba08fc0390a26 0x8e32e80250046 0x5b4771813d1179 0x17c08f8023071a))) (q (q (w 0x73c28585110cba 0x4840308591000a 0xe428981c10236 0x8c305804a8047) (w 0x307c08b4023800a 0x1902012c00508b6 0x12e30385ef08e6 0x190400a84731699)) (q (w 0x346c00286070046 0x562858025006e 0x2d34011c47d0a95 0x17aa012c65d0a56) (w 0x44a011c65d0046 0x14940c0813b1656 0x175c01280630046 0x94c030807705a6))))) (q (q (q (q (w 0x1460f82ab0072 0x1444285851308b6 0x7b41848d788047 0x142c12980610046) (w 0x542898039039e 0x1416882ab08b6 0x9608a88488047 0x116c60f850b03e1)) (q (w 0xb9a01bc0050556 0x212440582f90d9e 0x1fe440d87b30452 0x116c60f850b006e) (w 0x1e340b682ab053a 0x1416980390046 0x1e8c7888d7c80bf 0xaac3c987910f42))) (q (q (w 0x142c02f80638d3a 0x14169845b183e 0x5b401b405f8072 0x1416980230f1a) (w 0x116c60f850b00c6 0x8e01c800505a6 0x24ec42183c715d1 0x942a682f904b2)) (q (w 0x219c34e863f0f66 0x75401187f91036 0x142c288865d00be 0xb4c22d8c1f0072) (w 0x244a011c0050556 0x1444419817d0d3a 0x307c01c85130a16 0x1415582d308b6)))) (q (q (q (w 0xde0b1817a804b 0xdc0d080230049 0x1415582d1055a 0x142c289845b002a) (w 0x20a2011c5130f16 0x255435040258232 0x17e25f8d430842 0x16ac2108a290d41)) (q (w 0x123c3c68489044a 0x62460380c300ee 0x23b434f8727030e 0xdbc272805f0e46) (w 0x3448988671532 0x144c22d8c1f0f16 0x49c49985110a16 0xc6c105831d028e))) (q (q (w 0x560118015000a 0x545df84731751 0x1a743d94015800a 0xcac4338e350c0e) (w 0x1fe440d88491016 0xe422d8c1f0f16 0x542858513000a 0x12ec1ce85ca80c7)) (q (w 0x31fc40941138e2a 0x4563f8880f0c3e 0x7dc16f81070da9 0xcac5bc828b0c5e) (w 0xbd454c8943156a 0xaf42958641026e 0x34ec08a88730a4a 0x19dc4e687270a3a)))))) (q (q (q (q (q (w 0x1c8c38f88ed0d3e 0x190448941158226 0x44c38d8114822f 0x17bc2108473022e) (w 0x307c011878b0bda 0x144c002803908b6 0x44e00a85110a16 0xcac02f88f90265)) (q (w 0x2a644a186dd026e 0x44c2fa86071226 0x116c60f80230f16 0x144428980050072) (w 0x40c421405f802a 0x219c0318b830dd2 0x20a440d88491016 0xe4285851100be))) (q (q (w 0x5422d8005183e 0x18f463f82e8802b 0x25f4295847319fe 0x181c37385ed0bde) (w 0x8c424886700c6 0x1460f8015004a 0x17e288850b08b6 0x17c272804b1531)) (q (w 0x116c0028c1f002a 0x144c01c8d8d0046 0xa9c23f82ec802b 0x1692011c005002a) (w 0x21dc01b87310d3e 0x30c3c584c90386 0x182c65582ed1df6 0x8c2f78a8b05aa)))) (q (q (q (w 0x5407b82a71156 0x142c289845b000a 0x170c2078976800b 0x89c4d440158b8e) (w 0x37bc0f380db1542 0x32342bf40239926 0xed466240378af2 0x12e13d878c8073)) (q (w 0x6628e80190a35 0x17e40f840f102d 0x133a031c40f101d 0x2352081c60714ea) (w 0x17ba058c0b1015e 0x74c3058a6f089e 0x148420688fc8227 0x8fc33441158a3a))) (q (q (w 0xd140fb864f0592 0xdec11e4117868e 0x3be00280ee8233 0x2b5c6f782a71a65) (w 0x47e690879e8237 0xaac26385730635 0x1f1419488168243 0x4b6107882a824b)) (q (w 0x1e3a099c0f71749 0x784026413981ee 0x4f613d85c48277 0x23fc20280551809) (w 0x46428e41639122 0x1c9c1a383450a3e 0x1a5c434868f0dc6 0x18469a41198652))))) (q (q (q (q (w 0x5b607b8ad082d3 0x1e220b8c0050ee9 0xcac19487a31d46 0x5aa0bdc0f70f26) (w 0x1e2c3cb87870352 0x50c3cc839f1c9a 0xcec3c4814f0776 0x375c6468d210f46)) (q (w 0x5ec3c88dc71776 0x112a0bdc0f70f26 0x38da0becd4107ba 0x14ac6e1417f8c62) (w 0x10ac25284868303 0x13f47494191800a 0x6962b88a9c8347 0x25a0d3c20f0685))) (q (q (w 0x16cc679409786fe 0x35040fe8b588353 0x2c8c76a41ad97be 0x81c74141b18c06) (w 0x7c61db868c839f 0xd6a0fecc0506d2 0x30020ffcc531a96 0x3dc3c942038b72)) (q (w 0xbac76a82ba840f 0x15742644209809a 0x279a109c0f70342 0x29fa10cc81f10be) (w 0x10e44bc42218b72 0x8c467b81d28463 0x16f404281e5000e 0x346c65f89388473)))) (q (q (q (w 0x30bc1ef8068847b 0x26fc18483d302ee 0x36a40198e110386 0x3dc11c82051816) (w 0x8c44d88cf70012 0x7941378273000e 0x35e2034c5bd010a 0xb4416980f71daa)) (q (w 0xcc4df830905d6 0x2140f285bd1362 0x1c00480691b52 0xa8c3d341778462) (w 0x31dc3e384971012 0x1e5c1038177047a 0x36a4109826f04e6 0xa7417880c30012))) (q (q (w 0x26c401989bf05d6 0x1c0f285bd0462 0xa9c1698209010a 0x794004806905d6) (w 0x80a019c1e51c96 0x2c4432040698aa6 0x2ab41e085e506b2 0x10243c283ff0a1a)) (q (w 0x15640d4854d17fa 0x7ac1b682030442 0x1e34003820704f6 0x1a43ce40338066) (w 0x2814177836a80d3 0x1a2042c1eb000e 0x3934109848f0066 0xce6ca8663010a))))))) (q (q (q (q (q (q (w 0x7ac17585e50c81 0x1e5c76880330442 0x282a019c663010a 0x1a63dd87e9141e) (w 0x37a2042c029135d 0x9ec5fe4177800e 0xedc5e8857c83cb 0xc7c65f42038b6a)) (q (w 0x229c4708d868413 0x2664626800c8427 0x6ea03ec08300fa 0x20443cb408381c6) (w 0x5c43cf41bb8c4a 0x5c631287970c46 0xd6c1c189cf0e95 0x2f0c2d680050b4e))) (q (q (w 0x2ac4540895906b6 0x5f62a9817d16d6 0x2f1c65185cd1659 0x1fba110c5ad06d2) (w 0xa641ad42398656 0x91e2198c5c847b 0x3552127c0c910e5 0xe743e44255800a)) (q (w 0xafc19883ef0f96 0x1c9c38481e3164e 0x346c28e87290ef6 0x83c6d885f684af) (w 0x1c9c3a087990f36 0x282468d851d04b3 0x23541a681b9031e 0x14942978371056e)))) (q (q (q (w 0x197c6458b6b0f1a 0x3b423a848f1af6 0x2a5c0028b6504aa 0x188c3cf830b02e2) (w 0x63e16c86250f2e 0x4fc136c2b70bd9 0xa0e00281b90332 0x78c1f88e130e49)) (q (w 0xadc057819f00da 0x1424685f106ba 0x1e7c16c86250f2e 0x346c0b8830b0c46) (w 0x9b6219826c815f 0x1ca4384877b015d 0xa0c3ee85210e4e 0x2d9412a826d09fe))) (q (q (w 0xc2c0c7848f000a 0x2a5c16c86250f2e 0x95477186230f3e 0x1e5c311879f02e2) (w 0x160c3e540af8c4a 0x192459383310f9a 0x1b40cf81271cbe 0x3b8c476877b04ae)) (q (w 0x346c28e87270e52 0x2bc2fa86031b4a 0x123c0028b650fba 0x2a5c12a818f02e2) (w 0x188c3cf86250f2e 0x65461383e6815f 0x59c02c83e6832b 0x1660ca819f00ce))))) (q (q (q (q (w 0x106c02c8c1f0b45 0x7443038da5048e 0x1f745b58003015e 0x9545b281710616) (w 0x1e7c002818f152e 0x16631287970c46 0x19e002852f0cbd 0x14ec24685e30c7d)) (q (w 0x63c02c80670cbe 0x2a5c311879f000a 0x11ea02cc6250f2e 0x1f444a40678e82) (w 0x1f740b28a0880fb 0x1482057c005085e 0x5960b88ee304b2 0x2dac05780030335))) (q (q (w 0x1e5c54b84a300fa 0x59e311879f0c4a 0x59c40881650f19 0x128c03e8525091e) (w 0x2a5c5b580af0a56 0x18943cb86230f3e 0x3b9c5bc87a282cb 0x1f74685881a82cf)) (q (w 0x1c240b3881d102e 0x148439887270dd6 0x13fc51c835d1dc6 0x10cc076848d16ca) (w 0x5c4311879f000a 0x1e5c54b84ab091e 0x63e0b280590c4a 0xe7451d8751088d)))) (q (q (q (w 0x207440b881b0b06 0x1d040b3881f104a 0x1cc439386eb11da 0x6560b88ee30a42) (w 0x2d92043c0871129 0x66c0ca4247800a 0x32440438003048e 0x188c3cf85bb031e)) (q (w 0x128c255848f0616 0xb643128797152e 0x35d2043c16500b2 0x10bc648815301da) (w 0x6562dc89b4831f 0x59c41282191039 0x1cac375897d048e 0x66c77185210e62))) (q (q (w 0x1e340c781950006 0x1402c8165010e 0x5c418586230f3e 0x2a5c25184ab091e) (w 0x16616c86250f2e 0x1212043c3690479 0x2bc0af4165906e 0x1212057c42f000a)) (q (w 0x145b5835b0b0e 0x63e2dd8a8482cf 0xfba10cc5131a1d 0x135c1cb84df0dde) (w 0x2284269423d89ba 0x21bc43483970e4e 0x91e11e81270312 0x9564a7855314f9)))))) (q (q (q (q (q (w 0x232212bc0e11925 0x220a06cc0d900b6 0x154c738425993ae 0xa0e2dc8cb684db) (w 0xa262c1889d0ad5 0x37ba145c36902c5 0x79c026428f853a 0xa2e2dc828a8523)) (q (w 0x249a0d4c1a90f3d 0x12ea14bc4e109c6 0xa7e385895308ca 0x13e427a8b6b194d) (w 0xab6647879e8547 0xfc215bc32f0f3d 0x348445d42bb8e22 0x25e407b834b049a))) (q (q (w 0x180c6688d22849b 0x3c244bc8b93049a 0xdc4296424d81ee 0xaf607b855312b6) (w 0x1e7a15fcefd0a89 0x2fe43cf42d191aa 0xb9e4a7867885ab 0x2452174c2070fe5)) (q (w 0x86c02742ef840e 0x19542d081b0809f 0x6c600281d30cae 0x1eb217ac65d161d) (w 0x6d417742fb9b9a 0x1844a381b585f6 0x23741c942fb800a 0xbd449142fd8342)))) (q (q (q (w 0x50c544430786a2 0xc260d080df032e 0x271c184807b0019 0xad417e83070cba) (w 0x36340d082ab05f6 0x68415582fb060e 0x14552831c8557 0x50c65942b58a2a)) (q (w 0x9bc13881971336 0x271c00681e901be 0x19746c6807b056a 0x316203dc2ab0342) (w 0x1432e8d9d01fe 0x37c743859081bf 0x1ec3038bbf1752 0x1ee0d0834d0556))) (q (q (w 0x274c06fca9f13b1 0xe4a03dc2ab00f6 0x18406f419780c2 0x37c100873281bf) (w 0x1ee155807b032e 0x6d206fc16d0f2d 0x3c3a0cbc947000a 0x95c6c641b5800a)) (q (w 0xbec00280df036a 0x19744824197832e 0x7a63a287e8836b 0xc42100c24b15d9) (w 0xc52125c1370656 0x14ac081427185c2 0xa5612982948207 0x1e7a155c42f0f3d))))) (q (q (q (q (w 0x181c3cf42a7854e 0xb86305879e856b 0x1e7a17dc5eb0f3d 0x14ac3cf42fd8bde) (w 0xc2645f879e860f 0x1e7a186c5d70a59 0x17a43cf43178bca 0xcbe2f1879e8643)) (q (w 0x1e7a15cc5d70571 0x10ac3cf43338c06 0xd0e216879e8683 0x1e7a1a8c5d70879) (w 0xac43cf43658bce 0xdb6302879e8563 0x2062159c2b30f3d 0x175c4a043738bae))) (q (q (w 0xdf64f2879e86eb 0x1e7a1bfc9fd0f3d 0x2a2c3cf43839506 0xe362eb8b08870b) (w 0x1e7a1cac87b0f3d 0x1dc43cf439b8ede 0xe86483879e873f 0x1e7a1d1cbb30f3d)) (q (w 0x2df43cf43b19752 0xefe648879e877b 0x1e7a1e9c9450f3d 0x1dac3cf43d7910a) (w 0xf766ed879e87b3 0x1e7a1efcdd70f3d 0x175c56143e3969e 0xf9e708879e87cb)))) (q (q (q (w 0x1e7a1fdcbbf0f3d 0x38c43cf440d9916 0xe1e1c3879e8833 0x1e7a20dcc870f3d) (w 0x66c3cf40ff81fe 0x109e497879e8337 0x1e7a215ca750f3d 0x25743cf442d99a2)) (q (w 0x10ce736879e885f 0x1e7a21ec5d71075 0x175c2b3443f93aa 0x10d621a879e8887) (w 0x228a1b5c5d706d5 0x370c3cf44478bae 0x115e2eb8e1c889f 0x1e7a001c0030f3d))) (q (q (w 0x13a43cf445b8a06 0x1196280879e88c3 0x1e7a1ddc3bb0f3d 0x329c3cf417582ea) (w 0x11de60a879e88e7 0x1e7a23dc5d71d31 0x13fc3cf447d9de6 0x120e4ac879e88ff)) (q (w 0x1e7a1b8c3710f3d 0x10e43cf44899776 0x12962eb8c2a8873 0x1e7a1c7c5d7071d) (w 0x64c3cf44a98e9a 0xa16142879e8327 0x1e7a259c5d71805 0x175c21d44bd923a)))))))) (q (q (q (q (q (q (w 0x130e2c3879e8877 0x1e7a262cbef0f3d 0x4843cf40b18162 0x5ee0bd879e8243) (w 0x1e7a045c08b0f3d 0x3bc3cf4005800a 0x44e089879e81df 0x1e7a163c2c70f3d)) (q (w 0x68c3cf40af815e 0x133e5e4879e8347 0x1e7a0c0c1810f3d 0x1f43cf41ff83fe) (w 0x59e0b3879e80fb 0x1e7a269c9f90f3d 0x5f43cf41918322 0x90e121879e82fb))) (q (q (w 0x1e7a08dc11b0f3d 0x131c3cf42a38546 0xb9e173879e898f 0x1e7a0d8c1b10f3d) (w 0x65c3cf407b80f6 0x40e081879e832f 0x342a274c5130915 0x10c46ba44f586f2)) (q (w 0x9cc1a344f982a6 0x1fd45ff8ede89fb 0x1406210805c89ff 0x170a281c9e90549) (w 0x37720dfc5c5037e 0x103c396451b8826 0x1ff466987f48a47 0x125c519452b8ff6)))) (q (q (q (w 0x108417d452d9dde 0x14fe56f86e48a7b 0xab422780ab0835 0x183c5db43bf877e) (w 0x144c15245438cb2 0x33c4113830c8a8b 0x112c7714227801a 0x2ddc39c454f8812)) (q (w 0x27ac4124557891e 0x160c283455d997e 0x111c1a8456389ca 0x319428f44478872) (w 0x15a603f8a048acf 0x31e44be8a730505 0x25d44f7869b03aa 0x10bc26484090316))) (q (q (w 0x3a406184390516 0x11d44c4887500da 0x3dc2b4878d10be 0xa0e288846d0f16) (w 0x16e41458a111771 0x36344ba81d50a22 0x217c1418051071a 0x11b42b4878d0112)) (q (w 0x262428880f70186 0x226036878b08ea 0x1f0a104c7570411 0x328a141c81b16f6) (w 0xa0c46b8209061a 0x10240e1841f02f2 0x7541a080e901ee 0x144029804912ea))))) (q (q (q (q (w 0x10a422a845308a2 0x30c044835706b2 0x1e2c288868d0f1a 0x144423a828b00da) (w 0x6840bc85908413 0x5e44e2851e8507 0x16bc1fe81c30812 0x824434885f0e4e)) (q (w 0x1243c682830316 0x3dc061868d00a2 0x1b43c580e90a22 0x22422884550852) (w 0x11d44c480ad001a 0x4dc38e408993d2 0x1e643c88e1b0413 0x10e41c78e268507))) (q (q (w 0x108460283b50506 0x22407b84c9072e 0x1e2c23a898901d2 0x21ca044c0c3015a) (w 0xd0c1ad42098412 0x21414c830d1422 0x16e42a5850d137e 0x3574290428b8052)) (q (w 0xffc43484090e4e 0x1ac49483c110e6 0x10dc1a883590352 0x8c401480e50516) (w 0x2b4061800d0066 0x39658e80890f16 0x81c0728adb0c25 0x3dc6c640e5815a)))) (q (q (q (w 0xffc08d89808463 0x1fc0568351086e 0x3940448a1700c2 0xe3c02d8968871f) (w 0x39450b806100fe 0xe5c141438f8112 0x1e2c11884210186 0x2b404480e5088e)) (q (w 0x364416b817a8507 0x4dc42c8313053a 0x23cc3cd8799041e 0x1a343c68e1b0d2e) (w 0x21d4217417b8f22 0x1c0bd85b5080e 0x10dc22a84530d1a 0xd441c784470506))) (q (q (w 0x39405680890462 0x101a044c0c30f16 0x147a0bdc0510b72 0x1a342dc88f50812) (w 0x1cc413284068507 0x136426f82830b72 0x30c1da850d02f6 0x394044878b0462)) (q (w 0x52c53187928113 0x217c5a887890f46 0x109c2178ac506c6 0x1b8c238848f1b22) (w 0x1e3434c88690e32 0xfd403f80530316 0xd7407b842100da 0x3292072c797076a)))))) (q (q (w 0xed4072817b8b72 0x39607b8d8d0996 0x1e8c4f38a631039 0xe0c42f814b0f12) (w 0x272c6c88409082a 0x1b8c2dc842f10a6 0x61c34d886912fa 0x15c0a6878d0b22)) (w 0x136409388cf00a2 0x143407b834301ca 0x30c3cb8621076a 0x39604484810f16)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,995415378846400626),(2,14967038066),(10,911200040096166714914433204272),(11,91284746309640615218200616),(12,106394327428017445472501839),(13,124836680667673518697349151),(16,128450951049373550557331463),(17,71939757169130819309215878),(18,1135026966689980494),(22,999917878961627271),(25,136903090692231),(27,8781708649256550039720),(28,8191340770858311590027),(31,562982392370028573),(32,37783101309038718284587040),(33,827043686533867342118183862342),(37,95665095450673),(38,136901748514982),(39,5111761502371808764470017131929773),(44,977368534273679392),(46,104576031409769848825667615),(47,1080977173152145472),(48,14966702233),(49,1080966170586767418),(50,70730388533078430749868174),(51,1022611016632481673851699683375),(52,5801393134317497642352485331558432),(53,136354073329754),(60,9298086840439994327101),(61,9187532513628258189345),(62,8006855318471955439730),(64,7932924208295196278922),(65,8191322748760469225625),(66,8781650092566124880007),(67,71939277589829644946309262),(68,7785458353092229841047),(69,73752518619181163746656370),(71,623996740063548215489028571168),(72,963870386419859607),(73,9262120979),(75,230281330858954635311359008774),(79,6368958884011645846577117779017768),(80,9335056924972498149549),(81,127242468005662085500534803),(83,122609976148001),(87,544759813907214513786699530354),(88,1139547605325471858),(89,14161469587),(91,9187564045973751161032),(93,1657456620173131824),(94,4612095893826194112543),(95,9187523506430882996393),(96,475423382577342456830920638600),(102,963870386419859479),(103,1751930493697449994),(108,579423041812259350695613128846),(111,1753281),(114,66196474082245791530016907),(119,968387731620257906),(123,1581239),(126,1058466322915647686),(127,134152969150578),(129,136904969724018),(130,623994323392716799525842714656),(137,626464158805286995980201558130),(138,15054128499941211496480),(139,960756330244797690802749276192),(140,86743822051025619362488346),(141,132503433502834),(142,8855364983772758269967),(143,139104932954226),(144,626471413208817969238260490354),(146,7600923335263932358715),(150,8634004010904221769771),(151,1751932692720738310),(153,1581171),(156,1581110),(157,136901748514985),(158,13577312604387119996975),(164,3357699267020460384285),(175,549711876443407409131537268882),(177,71939277594334893908287686),(178,75264635304557812087709906),(179,9187446938089654124658),(180,6752292044734570119321),(181,58034269075629479643529248),(182,1581143),(183,2312459641489936854962547059843086),(184,1974327),(185,6125797787819870336855373083172906),(186,842269348861263986),(187,8634008573885799587975),(189,986402131404865678),(190,1121528812796248178),(191,1621353596187115559),(192,129203019341938),(194,9298239982621621100591),(198,8892375601248845799566),(199,124258102993071),(200,968391028141899890),(201,842273745766760562),(202,68312500130985757422043310),(203,14966210593),(205,139104932823154),(209,139102516387954),(210,9298244509315624239281),(211,37782879758955350617096239),(212,129205905178738),(214,9187564045975093166254),(215,1085496717980631215),(216,76473745668174919362740338),(217,136905238446279),(218,1004403334030155946),(221,11745353783),(223,911160140858078901958682738732),(229,222104838832168),(231,15637487750),(239,1121499123834757255),(241,827020117424760862824603811854),(242,34155991723241357808361504),(244,9298240005713647476766),(247,8670938089180433309847),(248,8670969627573507973259),(249,130868618266211813188427790),(252,27808651554915339658027039),(254,71032583229623921959886982),(255,129207180558450),(256,544757696995631995089851752600),(257,8707921670763091452043),(259,1499200),(260,27506087995559712257204246),(265,34155401386890355515187232),(268,968361891486474387),(272,72846119560020053162639537),(275,4827743386272048544443109016125555),(276,8043600154838469697559),(277,4868288394206855202742365730365466),(278,131953610063959),(282,309519165923766780676683456544),(284,86745039536134485736423450),(286,549711573879658852288920027150),(289,8338910223695779127410),(291,549711573879325585363584671758),(293,94905288935630121780789279),(294,16980295873),(295,86441553675610017862246425),(296,8707705472689860870283),(298,75264524673635164620439725),(299,100617059295385),(300,26901403531150036876476422),(301,7637758287066455728262),(302,11142342363015744405542),(307,68312204942533886161051821),(308,96718677547955176427749399),(309,27808651527870649867649038),(310,76171514199768713148104875),(312,11584821020907001929754),(322,4427732023785564807213),(324,109414686451030577359183970),(325,66196474082254038404096135),(326,1121528812729139352),(327,12282355763),(328,136901748514991),(329,1657386792527667271),(330,1080961228892078127),(331,213311497658440),(332,8781650092016235233422),(333,594283157027587551196007940235),(335,12359732910584870133834),(336,118761685508231),(337,9187473964635958517874),(338,1753203),(339,100617462112370),(340,102816485163155),(341,120410953375858),(342,1017933926738837618),(344,102816619585650),(345,100617327632498),(346,136905640812658),(347,126035128894303908177338399),(348,819754100241612915),(349,1945599024791339022),(350,76171514199766511373426862),(351,8781695138456325726382),(352,131955757572208),(355,37783138130469271665631246),(356,114859759342597481028821024),(359,128150416794022560659816468),(360,1139547609016713330),(362,842266599142613106),(366,130868618297737561342558240),(368,139104664068210),(371,9187564034978768814194),(372,12885426230),(375,14362869824),(377,71937986173611153112129687),(378,1004408832326492333),(381,134155586912370),(382,134154512908402),(383,1116998272919207993),(386,100616455315609),(387,15772442738),(388,842271545871089778),(390,15705333875),(395,134705409581170),(396,842273747780321434),(400,124808731189362),(401,986391134678147211),(406,95662813470735),(407,134705409843314),(409,139104933027954),(411,136355549724784),(416,118211795902578),(417,120410819158130),(423,2973983),(424,981902380672106611),(425,220457719136328),(434,134704335839346),(435,75263823593769874975285383),(437,8043748803866770071667),(438,136905641074802),(440,136904768397426),(441,117660630016064),(442,136352327688256),(446,986406529451376754),(447,8338928240844812271730),(449,1139547610761887858),(450,1121511768218574962),(451,1049459124130234482),(452,16711819465),(453,8855365002462174257199),(454,67103426741923787801411699),(456,6198826668829495689350),(457,12886147105),(458,129208187142258),(461,124259646742642),(463,124259109585010),(464,986407080079966322),(465,9335174018015335997554),(466,7343049349592778218679346689310730),(472,136903694655602),(477,842273746169413746),(478,8191345281052122964082),(479,8338914727845095194738),(483,1080983771161509969),(486,7707625169460437423097580949741640),(487,37782289530698984778358806),(489,1139547610090455154),(491,986407080079450226),(492,76472749431392302233903218),(494,102816619225202),(495,102816619511922),(497,102816619479154),(498,138555176591475),(499,139104932921458),(500,1080969473886650401),(508,71939314447281846440288422),(509,1121511768487010418),(511,936862535504150670),(512,106394622792125097779626016),(518,8338874179505261527154),(522,132505379938511),(523,999917878961709191),(524,1058448729051603058),(525,986406526230118514),(526,14295900366),(529,856689267197407851383156326406),(531,139104932790386),(533,1121520564311597170),(534,139104932946034),(535,129206173646962),(537,1121525511576952946),(538,1017933924591100018),(540,12550856818),(541,1103501769634365555),(542,16644751475),(543,129206173671538),(544,4206258514807447158802),(545,136353267212366),(548,120409074098323),(549,136905372598448),(550,75264450832594231696367750),(551,124255217016946),(555,16644489331),(556,932332544376094855),(557,842269348122902642),(559,118761685901462),(560,990912328974811250),(562,102816619257970),(566,8892330559207405863110),(569,8080646800016024371314),(571,842257801975742578),(573,127556637737075),(574,76473745587107379573063794),(575,1139547610090717298),(577,1139547610493419634),(580,102816619380850),(586,106113476534305),(588,122601586933790),(594,1135044010865754227),(596,102816619348082),(598,999899733328912522),(600,122607828877465),(601,981904029939548275),(606,9187464955233519591538),(609,9187451443338951581810),(610,1121520566325100658),(611,1139542662825025650),(612,105563720712225),(615,102816485163122),(616,1071980968410489001),(617,8191340775807120490610),(618,2654107219811121707669984299500325437902733454),(628,972895730300870806),(634,100949254013981303954333769),(636,986406526565662867),(638,1441249191900184608),(639,5050896933633967734213141602943008),(640,104579868404599722252656671),(641,113813010628723),(642,100617462079602),(643,34156139315207796238442528),(653,4169342507561641214001),(657,4169360520861243195424),(661,827016490425814969464071438390),(662,26297088411480189311377433),(670,134155586125907),(671,1445724207648178236),(673,76473745650166570851868840),(674,14966579315),(675,136904365760681),(679,136903023525969),(682,100954161428869262558674958),(683,9187442432287512928337),(686,9298023806543120015419),(687,8781474434036232544391),(688,1753143),(689,309519165923762284773973024800),(691,3394610782213994266656),(695,990912328102273183),(696,1135039612953567401),(698,13577312604387052888111),(708,8855301932278463569979),(709,1058473470210654343),(710,60486364449180741304786930597185806368),(711,75263639076759851607670918),(712,105563720744993),(714,117660227911738),(716,2398324453952106733582),(719,842272097640358027),(728,132503701938349),(736,990912328974688403),(743,16644825307),(750,100615985447050),(763,896344759624742151614636867626),(766,4427691495237410521132),(775,1139547611030438069),(778,72846562281876172924600462),(787,1751966233395904566),(789,27808651518886542639063071),(795,136904365695145),(796,124523824041323385426673696),(808,12322825909438941618190),(809,626472924403076050965243756749),(813,15772401839),(816,213856219643910),(818,136902486646953),(822,224851335921670),(823,224853617901608),(825,34156139256653304165687328),(826,3514655),(827,3547451),(829,34155548960837447029350425),(832,3350805),(833,25993897478173524536410118),(835,3449113),(836,3514649),(838,8191286724913870004363),(842,3023135),(846,136905573982361),(847,3547423),(849,216059672625224),(850,1801505829296980022),(851,1765477032278016054),(853,1004405532986228875),(854,3186983),(855,100065759387672),(857,3350823),(858,3186987),(859,3219755),(861,3350827),(862,34155069282441135797829663),(864,3481903),(866,34155991687194967395319822),(868,3350833),(869,968374535870169230),(870,1837534626315943990),(872,157786093256736),(873,113261912186958),(875,3383611),(876,128657223237738),(878,136351925583930),(879,3350845),(880,12281298967),(885,3547457),(886,3187043),(888,3187015),(889,218258695880776),(890,3219811),(891,222656742391880),(892,224306009833544),(893,3219787),(895,1957934),(897,181974812164168),(898,16711876809),(900,3383631),(902,3481935),(903,3514703),(905,34457559077345613054541842),(907,86441110935733452277014553),(909,2842945),(914,940910601039015841510602686524),(921,1053945129088696492),(922,8634076146023695605907),(928,3383659),(929,3416427),(930,8855491084563197567006),(939,1139544862318485724),(940,34156139261156903793066016),(943,3416435),(946,986402128519151755),(947,10604478497),(953,1508723469435748366),(954,1974494),(955,8634058129426297249996),(957,3416445),(958,589330189051624734467613622470),(1001,2398346975798534291481),(1010,7464223873908349414736343742152744),(1014,986406529854464205),(1019,972895730904719498),(1023,136905372377202),(1028,963872585039945786),(1043,37783101309046964621672477),(1047,1080981568514555993),(1050,932332544376094859),(1054,23878683261842879380979743),(1058,1053959970750283865),(1069,827011049595584393299989028878),(1071,131954280636463),(1072,1504264403250921542),(1073,14832836817),(1074,8781650092016033931406),(1075,136354073067610),(1076,3383583),(1078,19647258430245742634549270),(1080,8634076146574324023435),(1081,10551947470165694996502),(1084,1292568830941724704),(1087,3383599),(1088,1585315452715278367),(1089,224306345377817),(1091,1589849285690908694),(1092,2892091),(1094,1139544862251368625),(1096,8781623074816718921863),(1097,8080642294216769265798),(1100,37480722275694266527842348),(1103,708167596529302768272017711126),(1104,193528878202912),(1107,11806425149669892284448),(1108,235851418828832),(1110,12281323566),(1111,2031703),(1114,10551947470165694996494),(1115,10551947473466041819150),(1116,16644489303),(1117,16644751542),(1123,1288059732078305294),(1125,19647258443765338347929626),(1127,100617059262603),(1128,127558516924591),(1129,136904768675993),(1131,19647258394216945615552526),(1133,968380033428299918),(1135,3514721),(1136,2892097),(1137,176477790928928),(1138,14362542169),(1140,120407060603014),(1142,3383643),(1143,2892123),(1144,11806740428032691372064),(1145,3416379),(1147,707150362641645626),(1151,118211460325578),(1152,6369290704535133481679323430084634),(1153,9335038906177552965786),(1156,34154552733070276633559054),(1157,120407194820742),(1158,15089729417609763717145),(1161,136353267761230),(1162,117660630564928),(1163,3547439),(1165,138552827887740),(1167,139103053766856),(1171,213310893555784),(1172,136353804664890),(1176,106115422896301),(1178,1121515066753458342),(1179,50476047530134692224565262),(1180,3394597262067920928800),(1182,102815008776326),(1183,500184299868763656465291255862),(1185,136352328237120),(1187,1581089),(1189,19647258394225192422604814),(1190,1071957328440713358),(1191,136905372598445),(1192,3246987288378477903886),(1193,3416411),(1195,1135044010932404336),(1197,76171514199766513588027566),(1201,589326561757607511420547874950),(1202,1585386373429977120),(1203,127556637876399),(1204,100617059385486),(1205,8191291231261269811339),(1208,19647110820264355939139598),(1211,9298240005716868702286),(1214,3481969),(1215,1135039063399211180),(1216,16107872465),(1217,139104932774040),(1221,995414829090595018),(1222,70730351792736862400036998),(1223,12322785372643577421855),(1225,102816619380883),(1227,986406530055766216),(1229,98967926169768),(1230,1585317101915709472),(1232,76171219038350535755956427),(1233,747733012913781768037498978346),(1234,32340684347767820887670790),(1235,11142315338119445266446),(1237,113811198722191),(1238,19647258394225192691040270),(1240,71939720181062681064751242),(1241,10201276503),(1243,111611907031174),(1247,1058466322848465038),(1248,136355548913776),(1252,9335052420824927125704),(1253,71939831023677053624467598),(1256,109412398870107956041179215),(1257,10604445729),(1261,15975704609030874193934),(1262,131945757810735),(1263,131953072807985),(1264,14020088508102268911676),(1267,13577366650333239574576),(1268,118211393175694),(1271,14508844018487257410486286),(1272,131954281717937),(1275,1121528810648805542),(1277,1842040971433844776),(1280,118211392749710),(1281,999917328870744214),(1282,118209782145162),(1284,999919527894032538),(1285,10551929440923711389721),(1286,8191340771957823103115),(1287,9298140900131283918875),(1288,130855911104678),(1290,106394770266968804477763616),(1292,76171219038350535756062928),(1293,13023883251232220504078),(1294,11142090152090762821673),(1295,13356005721448725102666),(1296,1950076232918024206),(1298,12953297049),(1306,3246987262537337356302),(1307,10551803340134145040406),(1308,118211594543254),(1309,1558314196654440474),(1311,932341891634380939),(1313,4169360520860974448654),(1315,3246987262537337356310),(1316,1657386792527921231),(1317,113811198918791),(1318,1585333594590093344),(1319,12282150958),(1320,71939757254709658328088714),(1321,100616656593031),(1323,139104932692121),(1325,12765628834200219279389),(1327,1058459725509836934),(1331,1818670),(1333,4464621016580431929376),(1334,10551929453568162258970),(1336,16711876777),(1341,12765628834200420605963),(1344,136905574195416),(1347,106113543634977),(1348,12886179873),(1351,614085362801592058547415859383),(1353,36272091640008665385730100),(1355,2031671),(1356,138555109589116),(1357,8191340772507713495179),(1358,1085473625149415592),(1359,102816283877533),(1361,118761685926095),(1363,9150638968849547518027),(1365,96718234826095207838384153),(1367,968387730009702535),(1376,100617260621971),(1378,9298280541963685699792),(1381,27506087995559712257204238),(1382,999917328870596743),(1383,10551803340134145040398),(1384,1491031),(1385,76171182144862937690120394),(1386,34155991687204313848209440),(1387,12282364079),(1388,198467486580808),(1392,13577366650333239771216),(1393,15772401871),(1394,1139547609688015048),(1395,16711876725),(1396,34155991687204313848217632),(1399,999917328870269063),(1403,100957333602311148436799560),(1406,75264192524144450668519590),(1410,14020088509751939129436),(1417,128107668996300),(1420,12282306710),(1421,13578425000094364835885),(1422,116009685147786),(1423,119861130215514),(1424,4427691495237074911272),(1426,12987070839973460172832),(1428,309519165923766780675810918429),(1429,16712106225),(1432,7600896314764337471503),(1433,8670969634721742708875),(1435,16644751449),(1436,549707643542602090121847193734),(1437,130857051955366),(1438,224306345467980),(1440,3394561215127013769238),(1441,102815746990219),(1444,100615985520787),(1445,129205167038618),(1448,121510733349021),(1450,6774587278111916776881606179225670),(1451,4427691501835755520040),(1452,9187564040474582171816),(1453,8781695138456325701800),(1454,1139544862318362829),(1455,12282224775),(1456,1121518367435989142),(1458,1925342),(1459,827009236169709322316370542671),(1460,1139547607406141609),(1461,136903762043084),(1462,136904365957321),(1463,999917878961954951),(1464,100617193595030),(1465,136903761952921),(1466,136905238446247),(1467,16712081624),(1468,11806479192865622130720),(1471,11806479192865622065184),(1472,139104932921525),(1473,75264524164654729448087584),(1474,8855419042361449373723),(1475,1950145502217682958),(1476,842273745968119942),(1477,14967037982),(1478,7896012694752607789190),(1479,102816619602074),(1480,136905372663977),(1481,139104932995265),(1482,15089945594790528114737),(1483,12282363950),(1484,842273747645841542),(1485,1058470171138973835),(1486,842273747646120104),(1487,102816619528342),(1490,1491059),(1491,1753209),(1495,14967070798),(1496,1067475172176052429),(1500,8191340771957957787802),(1502,13577366650333239771215),(1504,76473745654664120950431898),(1510,111225787599529898595065903),(1511,8191340768109532520602),(1512,8781650092566125043851),(1513,1288112508703596558),(1514,179775788908616),(1515,3283912300070531317766),(1516,1842034374364004401),(1520,8855491110951476633678),(1521,120409073868934),(1522,121510599155912),(1526,1294369),(1530,1121528812796502221),(1531,8670969628123868012742),(1534,4169432583403485921312),(1535,4169450606598625550368),(1539,1585335794418778144),(1540,9150666055327558607046),(1545,4169432585602442068000),(1549,11584825526706189361181),(1550,139104932790453),(1563,37782289530702285125320736),(1564,71939277589826895562850446),(1567,11806479192865420779552),(1568,1747432393037717551),(1569,1824007878944710662),(1571,11806208973589042167833),(1572,1819489987075645487),(1573,120409073991837),(1580,981904030141407378),(1587,3394610785512663367712),(1588,14966579278),(1589,4169360520861242884110),(1595,1135024764043100249),(1596,8855491099955487432747),(1597,10551947455322220896270),(1598,9335052420824927109274),(1601,8191327264457341853834),(1604,2312459641490674747247342876098591),(1609,12282355862),(1611,8781668101465398689926),(1613,1288061931101593622),(1616,118210050842771),(1617,124259244040358),(1620,8338896709048270700678),(1624,12765709907790410670106),(1631,1135009371148263485),(1633,4612208486017848016928),(1638,139102986543277),(1642,113260301246479),(1645,7600896314770914394139),(1646,8855274911783164182555),(1647,7600923336362504347663),(1655,824256600088977543),(1659,71937949244090909535092874),(1663,1135035763588415581),(1665,1117012564556595289),(1666,842273746907775115),(1668,13578388967448719728672),(1669,12322906976431257542726),(1670,12322906976431257542670),(1674,8781668110813193617559),(1677,138553096110173),(1686,1004399485672153223),(1687,34155401386880458299793430),(1690,8191178614880561479833),(1693,1585329197416046624),(1695,10551929455767118389273),(1696,136905372827824),(1697,12765628834750780792858),(1698,9187460452737296728210),(1706,1818831),(1707,117657945710681),(1710,136353804386393),(1715,1053925882802675799),(1718,8892330556458291216526),(1720,76170369776458183301390358),(1725,1818799),(1727,4427691501835755520039),(1728,10603733025),(1729,1080977172481056822),(1730,7600878300365559554063),(1731,1585329197147611168),(1732,8006850813222993854616),(1733,119311374590104),(1734,12886196257),(1736,2031830),(1739,8043708243427744768027),(1741,1135020366264770638),(1743,12953313433),(1745,71939794188743396533059756),(1746,12953313437),(1749,1121523862846480534),(1753,8043492070650799120522),(1754,71938687118358557056286871),(1755,6715326496793754263686),(1760,1135012669683376192),(1766,10201079841),(1768,15089576277628300705802),(1769,8191345281055143190685),(1776,10552217697139460145183),(1783,12282380463),(1784,9150639005135377129515),(1786,118209782268039),(1790,118209782341791),(1791,1121528813333438615),(1792,8633760842366491402264),(1794,100617059377302),(1810,117661569540174),(1811,2031731),(1817,11806425149670160719904),(1820,114852565058373786924490781),(1823,1414215499172503602),(1825,34155401386895302713409567),(1828,222659493994568),(1830,12282175623),(1831,9298212957725321977899),(1832,837770148085809267),(1833,563012632228634696),(1834,102816284008587),(1838,1558365324012306458),(1843,3173164278885084381190),(1856,911200039874571547719789625392),(1861,1139544862251368629),(1863,950361788171845811),(1874,131954281685039),(1875,16711753881),(1879,14056981969858187427872),(1881,1135043460169924701),(1885,129205166882955),(1886,102816216883354),(1894,1004388484850630684),(1895,14966579290),(1897,1585399024054927392),(1898,1121530462466654360),(1902,16912711773),(1904,16106790991),(1905,16107814993),(1910,10551893420373096783894),(1911,86441406191725022686732313),(1912,3394610784961363705887),(1914,14966972446),(1915,623994323982922476310088769550),(1923,1491065),(1924,2031798),(1925,12282150951),(1927,1753270),(1928,16913219677),(1929,1585405621929902112),(1934,9298239962829606625341),(1937,34155548960842945191600160),(1939,14967070750),(1948,14967038030),(1949,139104932307058)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2572373 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36420a5c9011251 0x316421b84530c82 0x22424080ad01ca 0x2b40448031001a) (w 0x157465f88048113 0xc4017828a81cb 0x8c604480ad0202 0xf02132c98107fd)) (q (w 0xbc00382650352 0x22408080290062 0x8c421b835906a2 0x17342a44265815a) (w 0x35b41ff80611a5a 0xc401780070782 0x159a141c5af0052 0x2142038409072e))) (q (q (w 0xa0a042c0290062 0xbc04882650352 0xd4404481010062 0x2b4118843706b2) (w 0x7f41838c968063 0x120407385b50a22 0x246044803108ea 0x1e643d184e50109)) (q (w 0x120401781a8810b 0x2b4044809101f2 0x1d5c04240918062 0x3e44e988911302) (w 0x10ec2da80890842 0x2441c68451015a 0xc428884750902 0x3e628881fc810b)))) (q (q (q (w 0xedc28f88871ad9 0x258c204800d1e22 0x3e628885b501f2 0xff20bcc1bd02f1) (w 0x16d407c898114be 0x3e63c58511071a 0x101c028804902f1 0x1d9c00685b5076e)) (q (w 0x26ac4b141799b1a 0x3e43ab8981080a 0x30c04280e702f2 0x1154056843b0b6a) (w 0x1204048838d08a2 0x216018851108ea 0x1d9c28f8b870e61 0x7b40e6897f09f6))) (q (q (w 0x13642be8a1109be 0x7c40288053141a 0x26fc03683b30b6a 0x11b400680fd0812) (w 0x10a44df83b30052 0x22405680c3010a 0xa601884810a22 0xc34042cb1d1945)) (q (w 0x24601880290556 0x224048868d0329 0xc3421484810a22 0x24601480310556) (w 0xc3404883b50109 0x21601480310556 0x2c743fb8a11010d 0x16e4240847502c6))))) (q (q (q (q (w 0x36451f40918a22 0x1444654822100fe 0x26042888c83061a 0x22401785b90efa) (w 0x12041c683590052 0x214018851108ea 0xa4018830d1946 0xcbc6bd8ca88053)) (q (w 0x1e3c30f87a10c82 0x11d42888089000e 0xd0404880310052 0x1eb2014c0310052) (w 0x21144048c770082 0x3552017c82f092e 0x2002014c0290a2a 0xf6c50c403194d6))) (q (q (w 0x43c04b8110810b 0xaf40d240898796 0xa422f40919a82 0x2b65b580979546) (w 0x282207cc40905cd 0x13cc57240fd9b6e 0x58e2878b32821f 0xccc2138b5d16d5)) (q (w 0x74c1fb8cf682f3 0x63c21580371736 0x79c2dc83070866 0x6961948c1a832b) (w 0x320f6c98b012d 0xbba0f8c39f0566 0x7f61748623000a 0x88603881350311)))) (q (q (q (w 0x5e2062c0c51ba1 0x156c25241798006 0xde40238e668463 0x290c51a8099003a) (w 0x103c03b8e431a5e 0x11e0028516803b 0xc7a132c8790311 0x89417582f105e6)) (q (w 0xc12112c5b703ce 0x1840028f0f03b6 0xc5c6f78f0e83b7 0x14102863f0c6e) (w 0x7741fc86648507 0x18414180470cba 0x2bf42a441db83b6 0x7762ad865d03c2))) (q (q (w 0x246a141c0051e1d 0x2ac2c7428b980e 0x2c6428a803305d6 0xa0c00281dd03c2) (w 0x29c40ed80051b16 0xa0e24b86ae83b7 0x2ce215ec1db1175 0x3ac09f800b0012)) (q (w 0x4fe0028b6481d7 0x149418380670e4d 0x137c2c0847d0032 0xcdc0cd811f0346) (w 0xcac2c488570c42 0x6625a833f1072 0x3c7442b814302d5 0xc1c1178249023e)))))) (q (q (q (q (q (w 0x1194244824307be 0x188431283370ffa 0x203c25a8839067e 0xfa441782530032) (w 0x144c59b4019867e 0x1394213880280cf 0x189436c839d053e 0x342a0d1c797091e)) (q (w 0x1b64233852b01f2 0x68c3cb848f0c4a 0x143c0ed85130a2a 0x74a07cc54500ce) (w 0xc1c08181af009e 0x143c0ed8515085a 0x151403380f9009f 0x19c030828280cf))) (q (q (w 0x3b3c63485130f2e 0x27c4448c0680cf 0x1e347198c79005e 0x9cc0fb828515ae) (w 0x3dc16c8b7916fe 0x155a017c32b0616 0x147450a87450a2a 0x1ba43bd88df0c9e)) (q (w 0x3bc45c1802f0dca 0x12d431480050656 0x3dc0fe819709ca 0x14742ab8a14805f) (w 0x191c01787a0813f 0x3e600287970c3a 0x3e44948b2b101d 0x1432685f511e2)))) (q (q (q (w 0x1bac1038dcd09ca 0x3e6394877b0e62 0x74c204894f101d 0x11ac1c28d0b0a46) (w 0x201c1ce84bb0842 0x5ac494851503b6 0x3e4195880d1012 0x139425a80050f2e)) (q (w 0x1c2407b82071b9a 0x3e621c872711da 0x1a943d8849b06a5 0xbc0b541979aae) (w 0xdec16c8647032e 0x20bc20885570a2a 0x12d40ed840905ce 0x1428e8d5d091e))) (q (q (w 0x81c6e680f90a3e 0x109a002c4e501ee 0x147c2478edd0c42 0x1d9c2868ee30a42) (w 0x1944290402f8a1e 0x2d745b940f98e22 0x3b743108333084e 0x1e5c2e7802f09be)) (q (w 0x16742e941978a16 0x197460e81d3050e 0x18842ff41a39722 0xcc401f864d0586) (w 0x1bdc3b181a30f46 0x1e2420587910f16 0x123c24984910812 0xbc0cb851d0a3e))))) (q (q (q (q (w 0x1d9c28587970f06 0x173c31480610a1e 0xbb43c7402f975e 0x326c14e8a6d0186) (w 0x1e443c5803f0252 0x142c3cb87890f46 0xbc34f850f0ece 0x3440388bd6832f)) (q (w 0x1e4464d8acf01aa 0x147c3c484ef0f16 0x1d9c28587970a42 0xbc34f8baf0a1e) (w 0x2dcc48f8652805f 0x102477181a3095e 0x143432e8197005e 0x692017c5cf00c2))) (q (q (w 0x3dc1768793053a 0x326c53680c30f1e 0x1e443c587890252 0xbc398869f0cee) (w 0x143c3b3850b0f2e 0x34624b8520805f 0x1e4c19484fd0a9d 0x147476e8d911726)) (q (w 0x21a477186e30e4e 0x4a40658d3f148e 0x1e1c3c8878b0f12 0x14343b3802f1366) (w 0xbe28587970a1e 0x3022067c0cf052d 0x238c5bc40d586d2 0x374243419789ca)))) (q (q (q (w 0x68e28584d281bb 0x8020d7c1df0899 0x16b413641df83a2 0x9260d5852c8403) (w 0x482027c545009d 0x16b412a412185c2 0x8e2da802284ab 0x21a136c5b70535)) (q (w 0x60c11540878b72 0x1d9401484dc8457 0xa0e1da850d02ae 0x1484234818703d1) (w 0x1b5c46f814b0706 0x1d6437186e910d2 0x1e5c30e878d1c66 0x1e2419488128297))) (q (q (w 0x18740a58cbf023e 0x102442f87930f2e 0x16e421784031396 0x14402b8127076a) (w 0x3dc2c8879d0996 0x10e41418343029a 0x143415588cf0f1a 0x52c2d786148297)) (q (w 0xd0c1da850d00a2 0x240c5628d908297 0x2f441be84d9085e 0x13741a1846d082a) (w 0x7a61da85af0a1a 0x2842142c3b502f5 0xd8c1fe8409126e 0x1fc4ef878d0b72))))))) (q (q (q (q (q (q (w 0x7a426f828500da 0xed426c82071b02 0x1e6a142c2830a1a 0x26b463c8e4f046a) (w 0x136426f806d13be 0x5ec3c6850d076a 0x25ac07283e10406 0xf645dc803906b6)) (q (w 0x36040f48439050a 0x136426e8343040e 0x3dc141850d076a 0xed42dc88648073) (w 0x5ee286803900a2 0x203c40a82351019 0x22a436d41e9900a 0x164409381e90622))) (q (q (w 0x3dc4e480e509be 0x15c4b4878d085e 0x117417e829d0812 0x16e420183db06b6) (w 0x57c0bd83b500a2 0xa0c21c800b029a 0x15e01c814b0a1a 0x15c540861d011d)) (q (w 0xd6c22e82fd053a 0x100c3cb886307b6 0x5ec4e485b913d2 0x1440a5815f0b22) (w 0x10e41418039029a 0x3dc1da800b0a1a 0xe41da85028073 0x7b426c405780a2)))) (q (q (q (w 0xed428686210f2e 0x3c3c01cc0570072 0x15c311837c80af 0x15e01c878f076a) (w 0xe402889e91e1d 0xa9a01cc057076a 0x12c406d899b044e 0x7747268c9315ae)) (q (w 0x142c32e896903ce 0xaac26b405180c2 0x23e2108aca80af 0x14f20a5c1e713ed) (w 0x114188415f8bea 0x4d40444045861e 0x231c28e8521001e 0x19d446f8111030e))) (q (q (w 0x3e06481ab0d12 0x91a044c3070819 0x1b4445a4111881e 0x3b427c417b89ca) (w 0xb141c085fc8357 0x1c9c1a383491b0e 0x81405f41e98dc6 0x7b61368a04817f)) (q (w 0x85c1118b9d0101 0x7b2040c1b503ce 0x3dc56b8c93017e 0x144402381e7061a) (w 0x24d205fc5130a16 0x19820dace5108f2 0x4ec5b441ed8262 0x36ac5b881d28277))))) (q (q (q (q (w 0x112c2a9894f1bfe 0x62403a84228407 0x186c10187a0840b 0x144c2858511008e) (w 0x81e204879d0407 0x80209dc13b0461 0xc7c75e8bc1043e 0x1e445c7813b03a6)) (q (w 0x2e2c09381371c4e 0x144c2858511008e 0x52c0c681d28403 0x1e347028e270aa6) (w 0x61c03680770186 0x3ce45c58201146a 0x144c2858511008e 0x1e7429087310d3e))) (q (q (w 0x6943c8414b840e 0x1e6c2ef878d044a 0x31ec52d84bf00ee 0x19dc34f84e70256) (w 0x361c39388ed0e62 0x167c0f58b88831b 0x20342a3854b171e 0x69632e830d109e)) (q (w 0x2fa103cb4b173d 0x1e342bc857d0436 0x85414981730b02 0x1cfc35c83611636) (w 0x31462188f10e02 0xd740d282071026 0x343406180c7072e 0x118c0c58c6b07e2)))) (q (q (q (w 0x1444023861b0cba 0x3dc0fe85130a16 0x245c375840f0b7e 0x1cac4be87270e12) (w 0x361c398869f0442 0x2e2c09b81271e72 0x4ec4cd8080817f 0x1dc5c7831f0f1a)) (q (w 0x49c09b80bf0f22 0x2e2c0c687891c4e 0x142c2898511008e 0x20679c80f703fa) (w 0x28d40c380770dc1 0x1a7c2078b8b0102 0x52c79c8d870e62 0x31c27182588103))) (q (q (w 0xd841cc8bd4817f 0x1c9c38483f107de 0x62c06380bf0a3e 0x127c24d869f0442) (w 0x226452440bf881e 0x4ee13f827d0aa2 0x171c2e2824103d1 0x21a4371813b068e)) (q (w 0x139425c873b0312 0x34344ce851f0d46 0x1c44398875d07de 0x103c24f849b017e) (w 0x342c44c85c4817f 0xcf209dc7110eba 0xd24180810710e6 0x4ec375869f068e)))))) (q (q (q (q (q (w 0x171c34a8186820f 0x31433685510262 0x1cec1b08107038a 0x220c35186f10dbe) (w 0x139427384e3052e 0x1c4207849f0936 0x1f92083c0bf00ea 0xd1c1a483010606)) (q (w 0x1cc439586eb12fa 0x103c24f81070a3e 0x41c139894c820f 0x2fc03680770f1a) (w 0x28a05fc61b0cba 0xd240848def053a 0x1b8c0f3826f04e6 0x61c212869910d2))) (q (q (w 0x1c43c682590cc2 0xa5c271806d00ee 0x1dcc1f84071893e 0x4d40f6407180e2) (w 0xa5c378836100e2 0xa742f04071893e 0x1e341808def0c02 0x852051c26104ca)) (q (w 0x9d41318c49188e 0x28c1398ad70f1a 0x7c25b84b90a4e 0x1b8c1f883ef1a1a) (w 0x21a43af86c10e1a 0x31c0c586970d36 0x1974038800100ea 0x3ce407b81fd0c36)))) (q (q (q (w 0x142c28880471716 0x1bdc27284630a26 0x1d8414b86b50dda 0x126c24f84e306a6) (w 0x8043ce40018102 0x20405f849f040a 0x2e2c79c80f703fa 0x144c2858511008e)) (q (w 0x23b4398869f08c6 0x6000851f0e4e 0x7e11080c5030d 0x82c10f8315101d) (w 0x30740e985970afa 0x2154425885714e2 0x177c1cb83cd0406 0x12fc6a184c10bb6))) (q (q (w 0x1a5c47989530ef6 0x123c30d865d003e 0x146420588830812 0x3dc0fe80bf0002) (w 0x20424d849f08c6 0x14440238b8b1e72 0xa0200fc5130a16 0xc0410a834904c6)) (q (w 0x1e82038c1c9038e 0x28e4b3879d0aa6 0x72c46b823f0c9d 0x21a437182c913f6) (w 0x41e0c586970ef6 0x41c18180350219 0x1dec34082c9016a 0x1b8c34c86870d2e))))) (q (q (q (q (w 0x1c201ac18b10d2 0x4c00883f3073a 0x8ec19e82cb021a 0x2e5a008c349068a) (w 0x82009c2731892 0x1e340eb80a306ba 0x4c1a3823704be 0xc04181810b0396)) (q (w 0x1c3437180350022 0x1a6c43486870d82 0x19b403a818b0d32 0x4d4098812b018a) (w 0x186c311801f026e 0x2e2c07b81fd017e 0x144c2858511008e 0x126c37b851908c6))) (q (q (w 0x1b2435d86b3093e 0x420588830dbe 0x11c5d280811e72 0x1e64289850b0a22) (w 0x1d742e340018a16 0x6d2008c27b03e6 0x11c0f38c93009a 0x184289850b0a22)) (q (w 0x7e0f987308027 0x600980010f0d 0x4e2aa83c707e1 0x142c2888e27008d) (w 0x1a0a000c0010a26 0x88445a887300ea 0x144c5d280468043 0x600085110a16)))) (q (q (q (w 0xd60f5836f0a95 0x428984951b19 0x1c4053800080e3 0x1c607b8f088003) (w 0x2d6a040ca8713a5 0x202051c5b3060e 0x73a040c767144a 0x4091848b004e)) (q (w 0x29e1d78bce804f 0xb600084ab0059 0xb401582f11e11 0x12cc246402b81e6) (w 0x67205ac00109d2 0x68400080f30056 0xac4a383928057 0x2a22015c9471b1a))) (q (q (w 0x68410c40bf928e 0x662015c02b001a 0x684000802b0282 0x2fc4a3839301c6) (w 0x2fe25584268057 0x30e2015c02b17d9 0x137c43841078002 0x42e00087968213)) (q (w 0x2392086c1f71439 0x57468241238002 0x4d6310810a8257 0xd1a09dcad10215) (w 0x22bc085414b864e 0x311c3378114831b 0x9d413b86e30e4e 0x1dc77788d710d2)))))))) (q (q (q (q (q (q (q (w 0x23c20cec32b0196 0x2cc6a241a591c2 0x41d883851b16 0x3b540cd41b5831a) (w 0x7160c680010666 0xeac1db81f106b5 0xcc183843f16da 0xd2448686f8838f)) (q (w 0x253c42b851b0826 0x10241e584e1188e 0x21a45238ef10dc6 0x140348a0f102a) (w 0x32c0c1818d0246 0xdb420a40698466 0x37ba0e4c94f1656 0x1043c68c93171a))) (q (q (w 0x212401981c91086 0x4034880b1082 0x7140c681c70306 0x7f428b81b503a6) (w 0x76c08581830002 0x3162034c18d026a 0x421382d10162 0x2c468d851c8163)) (q (w 0x49c50588690e4e 0x145c01983bb063a 0x63408581830246 0x4d400080690562) (w 0x2c600081dc80d3 0x362c31f83431625 0x74c1d882b5070a 0x6320e3c18d0002)))) (q (q (q (w 0x1c141ad40b18162 0xeb426681ff098a 0x77a0e4c307087e 0xbc0e1841d10c6) (w 0x44a7828d16ee 0x203a0e1c50d031a 0x32e0658d2f033a 0x2ac07d82450abd)) (q (w 0x19746498ad71bde 0x10441540ab8002 0x1e340658807105a 0x60c09181c30156) (w 0x4d40c681c90a1a 0x1312055c7a30216 0x2ac0e340cb8686 0x7140fe850d0162))) (q (q (w 0x32055c069026a 0xc740ad815d07ba 0x4d403480ab0562 0x1a608586250f1e) (w 0x253c5bb83891b11 0x66a055c18d0002 0xc2418d40b189be 0x1e2a07dc2170d56)) (q (w 0x1e2a0adc0690a8a 0x362c089419d80d2 0xf9c2138ed50ab2 0x63415a81d10002) (w 0x11ac595852a8227 0x13943938c670e12 0xe74089891b0516 0x431286d90fea))))) (q (q (q (q (w 0x63408182b50246 0x56c0da810b03b6 0x40da8b1f031a 0xc042fe410382b6) (w 0x148c1098bfd06be 0x44e42b8185081e 0x148c2fa80191985 0x319c210846b05f6)) (q (w 0xe5c3c6811309ca 0x10fc121826704aa 0x18a40918001060e 0x66119815b031a) (w 0x71400c80050f45 0x76c08181d30216 0x660fe818d02b6 0xcac25d815f0c99))) (q (q (w 0x23b43bd8397100e 0x1ca4183843f0832 0x20cc04f80050e4e 0x400c81c5004a) (w 0x76c08181d30216 0x160fe818d02b6 0x28c00cc54d03c9 0x634091804f0f1a)) (q (w 0xe742358c66813f 0x139404f86d90a56 0x1c9c38481c51236 0x2ac3fe8d87081e) (w 0x18940fe80050fea 0x74c08581230002 0x6340ad81db0206 0xac454f4005833a)))) (q (q (q (w 0xcec1958ecd1016 0x361c39886eb11e2 0x71442480ab1086 0x206c58f84990246) (w 0x67408181d3000a 0x1a40c6800103b6 0x3bd40348f2702b6 0x406f839300d2)) (q (w 0x2dfc3d140058f0e 0x27e0a382a880d3 0x1412055c4950009 0x5243df4103826a) (w 0x1e5c3128b1f0fe2 0x44e09a87fe8217 0x223208dc1350235 0x2b5c01184d1062e))) (q (q (w 0x2840e98a531bde 0x1ac77884df1d66 0x197409a80010c3a 0x1403081030236) (w 0x8e3c880010f2e 0x324c0e9825b00c9 0xcc0ed81951bde 0x4d40f381030046)) (q (w 0x4d4023800500c2 0x8c00088ba8047 0x1ae000859480cb 0x2f477880b11005) (w 0x1e5c58f81350c4a 0x8c032806b0002 0x12011c78b1b1a 0x40854065944a)))))) (q (q (q (q (q (w 0x8c03280ab01ee 0x95c09d40238f16 0x8e011800500c2 0x22ec09a81e707c5) (w 0x1403080230002 0x2860e0839080d7 0x282055ca4b08b5 0xa462c80090172)) (q (w 0x8c00083fb0762 0x1ac09a804703b6 0xccc0d84029800a 0x28205cc13503b6) (w 0x39546d98161014a 0x14cc31f8317063a 0x74c10b8a4b01f6 0xa409a804703b6))) (q (q (w 0x8c035800500c2 0x4d422782d48143 0x40401d80c0814b 0x76c0e98217014a) (w 0x8c0028061026a 0x292c0508b6d0002 0x11c01481d3042e 0x1401180610522)) (q (w 0xa609a806b03b6 0x246c1e1893f09fd 0x2c3ce854d0c4a 0x48462c863f00f6) (w 0xfec1d882b50226 0x14540008797026a 0x1840118291009e 0x1dec71c403b800a)))) (q (q (q (w 0x246c39487bf0ffa 0x147431281fd0db2 0x2e42d88d1b00f6 0x19c027803b03a6) (w 0x1e5c09a81db0052 0x8c030806b0522 0xec2014c001000a 0x41fd809f18b2)) (q (w 0x2ac023403b826a 0x74c0028061042e 0x76c01180290076 0x5d40a1813500d6) (w 0x4d403581db0052 0xa6011800500c2 0x4d404582b500d5 0xaf40e9403b8046))) (q (q (w 0x18417a80f70076 0x8c0148135000a 0x367c01480650002 0xbc011c0050052) (w 0x184081813a8053 0x15426d402f800a 0xacc006832111d2 0x99c02884b116a2)) (q (w 0x4d40008e4d1d4e 0x8c286800500c2 0xbc0e980290276 0x7745684029831a) (w 0x8c2868029031a 0x12a2014c0010f2e 0xc8c677800d01b6 0x1403081350562))))) (q (q (q (q (w 0xa40008f0f0046 0x11a423789508003 0x8e0008774800b 0x2032014c13f0f2d) (w 0x30c649402f9962 0x23cc147824a8077 0x11e01d88730d2e 0x25a2014c0d70051)) (q (w 0x5dc006807f01b2 0x23c547404f8002 0xd541ac839700da 0xda43bb88ff080a) (w 0x3bc02740518002 0x7bc4b4404f86d2 0x8c3ce40619926 0x19e01582a480cb))) (q (q (w 0x35ea035c02b0879 0x1fe3c6807b8002 0x201c409840f14d6 0x103c0f485c68117) (w 0x2f6459e86cc811f 0x23c41938325011e 0x21a4271897d0dc6 0x21cc5a08a470d36)) (q (w 0x27e207813705b2 0x28616c8c89149d 0x1e5c0028077149d 0x30c050884f027e) (w 0x296418840f013e 0x103c53588ad0c71 0x22c052887310d2 0x103c5358a4e8157)))) (q (q (q (w 0x22c05280ab0186 0x2e5437c408b8f2a 0x18d424e863910da 0x291c43484e109c6) (w 0x29609b88731682 0x361c526809d0881 0x21a44a9872700ba 0x1c34167405d8d2e)) (q (w 0x2545ec8861064a 0x8437c835d0136 0x128424e848b15d2 0x123c318862d0c6a) (w 0x138405280c30c3e 0x4207862b09c6 0x23b4280848c8043 0x361c291872706ba))) (q (q (w 0x18ac271805d0042 0x30c09f87fb073a 0x103c3d0861f014a 0x244c45d88b90dba) (w 0x2d92010c0010116 0x29ac533405d8002 0x40108847078e 0x860328e270046)) (q (w 0x291c03680c3020d 0x1443c6840902de 0x3024183884b009e 0xcdc04b8369091e) (w 0xb642dc880f170a 0x1e5c06a809680cb 0x8c18387a10c3a 0x22e01085b91c4e))))))) (q (q (q (q (q (q (w 0x1443c6840914d5 0x1e8430e8797009e 0x8c03287910116 0x1e6401085b91c4e) (w 0x3642010c7931e12 0x147a010c0210056 0x452027c40b09da 0xc0433780519106)) (q (w 0x1d4c0474065809e 0x29aa045c6e30296 0x222047c8311dc6 0xc1c1bf83430302) (w 0x29c4cb40898002 0x256000814d09ae 0x26c204dc48105e1 0x28da04ec96900b6))) (q (q (w 0x13c464981190186 0x281451c40a58252 0x2632053c0390556 0x2e600080ab877a) (w 0x403b8ee1048d 0x83c13d88ca817b 0x20ac66d8125105a 0x2aa05ec183017a)) (q (w 0x2f400082ab09f6 0x2e9c00082ab159a 0x174010807b0f1a 0x1c9419588328157) (w 0x1ca434f877b1dda 0x30c07484010e62 0x2e426f8b511406 0x1e5c1558acd017a)))) (q (q (q (w 0x2ac03d878d0c3a 0x1e84713802100ba 0x363400080230f22 0x34c0c540ab8306) (w 0x1e840558f068173 0x2ac0538ba68157 0x3c1c3d080211c4e 0xd12010c7930f42)) (q (w 0x44c640a78a7e 0x30600081108157 0x197a069cb9105cd 0x237c78940d58002) (w 0x39443c740d98dd2 0x41c685390c46 0x843208c1d0c1a 0x8432286210f2e))) (q (q (w 0x2ff45c28a3481b7 0x60c3c689df19aa 0x8c2a68d7b1dc6 0x3be00080db091e) (w 0x33540f987311101 0x60c07dc78d13be 0x123c011865b1dc6 0x3ea080c00101b6)) (q (w 0x1e3c080830d11a2 0x36c24780ef0c46 0x36e0118ee30306 0x324c6da89f11ca1) (w 0x412077c18303ce 0x2e9207dc02313be 0x36c01180fb01de 0x3bc2dd80fa81df))))) (q (q (q (q (w 0x47451a40db81b6 0x1632077c183170a 0x1ebc06289a30e9e 0x7cc598807700de) (w 0x38cc09e82c50482 0xf14077827b114e 0x1a7c4be889f16d6 0x1cc439586eb122e)) (q (w 0x12ac24781831102 0x3ee13f834881df 0x4060bd80470659 0x201a01dc03b148d) (w 0xc0cd406380c6 0x41e0588ef08207 0xf1c03181030f2e 0x1cc4058851e8217))) (q (q (w 0x203c598827b03e6 0x3bc21340b18306 0x21a40028eec81df 0x41c414808b00ee) (w 0x1e7413d80ef0f2e 0x1ec3c6810b0162 0x1582058c62905b2 0x41e6c180ef8206)) (q (w 0x14aa077c0ef0fe1 0x1894393846f0e12 0x109c2478881148e 0x3bc09b81030f2e) (w 0x3bc0818b1e81df 0x2c6058842d020e 0x11c3c6811d058d 0x1b92077c18310ae)))) (q (q (q (w 0x20cc19588f1056e 0xf1c03180ef081e 0x1e342a688d08207 0x2f640b983071826) (w 0xb2419c8215101a 0x1dec478822113a2 0x1bac48b869f0e82 0x1cc439387290a52)) (q (w 0x1b3428f86f50d6e 0x203c272816b0d4e 0x18a40c18815100e 0xa5a083c2d90042) (w 0x291c5a087bb093e 0x4dc06180e9079e 0x28408088508217 0xb64313810b027e))) (q (q (w 0x12c61b40a188c6 0xec1964047808e 0x27c3cb8469000a 0x4dc02388330142) (w 0x84314810701de 0xe045708042800b 0xee37d86a306ee 0x1d4493812f030d)) (q (w 0x1a9c07c849308d2 0x147c02784eb0076 0x1c244be88df1102 0x1b9c37486eb10d2) (w 0x210c19588f10dc6 0x1440588291092 0x2c431482d90206 0x16010802301b6)))))) (q (q (q (q (q (w 0xb7c51d871b16f1 0x8e445b887307d6 0xee09b840f10ae 0xa416f8eaf0e49) (w 0xcac09b823910e6 0x18c01d80251066 0x3ea01dcd83078e 0x2c6c08b404385ee)) (q (w 0x310c330873d0396 0x2e2023c1310592 0xa45a0404b80ea 0x10c0258047005e) (w 0x23b44be877b0442 0x1cac39486eb0d3e 0x139428f87310e4e 0x2054403880f0fe2))) (q (q (w 0x65c16f83ce805f 0x18a4017878f0f46 0x36c3cc80b10076 0x1600280210046) (w 0x1cc434f885b0315 0xbe00087270e12 0x8aa01dc1eb0b15 0x31e4006809519ba)) (q (w 0x345417840438306 0x10c13d86c503aa 0x247c6bd878d006a 0xd600080050862) (w 0xbc423a89351ca1 0x3b8c12380350a6e 0x1e3403b854d0ab2 0x17418680051af6)))) (q (q (q (w 0xd600080210046 0x74a021c4a70c89 0x10c48f8ae5199a 0xc342a380351702) (w 0xd6010800500ba 0x692023cad309b1 0x137c5a88d3b01ca 0x4603b80108097)) (q (w 0x15343ce840f00fe 0x26c036824680eb 0x40f3896700c2 0xe9c222870280c3) (w 0x220428f83770792 0x1cc401e898f07de 0x10c40f9800d0e22 0x1e3403b827b0182))) (q (q (w 0xec771879d00c2 0x159401184b500ea 0x1a7c5e9403b800a 0xfc42478711090e) (w 0xf6000840f1486 0x1b44b4809d09a9 0x26c3ce804b007a 0x16ec0f3818f06ba)) (q (w 0x40108559061a 0xcac42f89ac80c3 0x1dc010895718f2 0xd401d80610f1a) (w 0x1d600287910046 0x1e3403a840f0021 0x8c002854d00c2 0x1912008c03b006a))))) (q (q (q (q (w 0x7cc3988d87091e 0x1e3403b879d04f6 0xec008830d11a2 0x4615280230042) (w 0x151c48f854315c9 0x15640214035861a 0x146a01ac0350077 0x2b8400a84eb0bf6)) (q (w 0x25f42a687250c96 0x1b9437388d10ef6 0x1042c188f10f1a 0x20ac01a88330656) (w 0xa94416805d061a 0x1401080230022 0xe8c21340118f22 0x215c052878c806b))) (q (q (w 0xa8c02587cd017a 0x8401a813f0556 0xd5c25384728087 0x79c04e404b86aa) (w 0x1b403b878d0b76 0x10c230879d0182 0x12c09f82ab0046 0xd0c26140438042)) (q (w 0x7ac0d48b3b06b6 0xeb41dc81ff001a 0x151c21a842b006e 0x3e2030c5b3060e) (w 0x103c13d81f30e62 0x1ec3c680770f3a 0x4402180230f2e 0x24e2021c0050f22)))) (q (q (q (w 0x66c26f84fb024a 0x1ec247878d04f6 0x1141d24075884e 0x1cdc38382c30a52) (w 0x13ac72486f31526 0x1c943258d0909da 0x1d043bd897d11be 0x1b9437386e90dae)) (q (w 0xcac5f088f10dc6 0x8c41680751066 0x4403080431056 0x12d401086290f22) (w 0xe8c5404011800a 0xd741d040438666 0x1860088ba4808b 0x118203dc00102c9))) (q (q (w 0x59c0428bb1016e 0xd415585ad0aa6 0x41df83070096 0x2d0426f80ae810b) (w 0x282409388f70152 0x14c4321836d08e6 0x68c1eb83a10186 0x41df82ab096a)) (q (w 0x3240938a46812b 0x12ac5b587ab1412 0xaac0318095091e 0x1f4a031c0010f1e) (w 0x3204aca09024e 0x49c0548b410212 0x190c1b684731412 0x68c1d080c30a62))))))))) (q (q (q (q (q (q (q (q (w 0x26e00083070556 0x26a04ec0350f45 0x9a4523409b87ae 0x282439881270dd6) (w 0x26c2478b6b1b0e 0xaac3ce840f013a 0x19dc71f409b8002 0x11cc3c182db1412)) (q (w 0x17d41b6864b014e 0xaac1d085310c86 0x1eba04ec0010656 0x2742558b6b012a) (w 0x26c419832b17c2 0xd4183808500c6 0x14155878f077e 0x401080610022))) (q (q (w 0x35c2002c0111e1e 0xf1a010c1711dc6 0x4a030c521180e 0x1dc4d386c30e1e) (w 0x30c245835d14ce 0x361a009c0010f36 0x4dc2728d4311de 0x12ac11487bb0f6e)) (q (w 0x1e6c07b8013091e 0x19140de80268027 0x1ebc01f84ab0f8a 0xb9417180131066) (w 0x8406180290192 0x1e44001819b02e2 0x188c09c8a970ac2 0xf43db40138272)))) (q (q (q (w 0x2ec4255835d0122 0x12c0b381a3091a 0x3243cb82ab006a 0x1dc061802901ae) (w 0x1c40098d7b0f1a 0x269a010c0010c46 0x3040318c7904e2 0x2ec43cd81270122)) (q (w 0x12c0b383071412 0x1b0415583bf006a 0x1a5c34d879711e6 0x1dc010818b0c4a) (w 0x4c6bd878d01ee 0x86000862300e2 0x1e5c3d784ab0345 0x9e06180d70192))) (q (q (w 0x83c0c3834f0bed 0x2ec43cd81270122 0x59c29283071412 0xaac1df80350096) (w 0x201c6bd878d01ee 0x8401385610002 0x4e400980710c46 0x8a445a87aa8027)) (q (w 0x25c50084ab00da 0x30c06b80c90f2e 0x25c25180868043 0x2bbc07e40278002) (w 0xaac25580271472 0x1e5c04b804b015a 0x4c0c180f702da 0x9e00080710266))))) (q (q (q (q (w 0x9ac53d8413019d 0x4dc2108953146a 0x28e43cd87b70d2e 0xa406480210452) (w 0x9c09c81330186 0x2fd404b84ab091e 0x3dc056829900da 0x37c1b485b900e2)) (q (w 0x287a010c0010026 0x210c42484131ca6 0x2bbc04987128053 0x82442b84210826) (w 0x1e6c0148c0709c2 0x2fdc0cd839700aa 0x147420484df11fe 0x21a43a187270a42))) (q (q (w 0x4cc010818b0d2e 0x25c2478463004e 0xa640368bf5078a 0xda42dc8071015a) (w 0x86000801301be 0x301c26f819b1029 0x231c43487270a3a 0x1b4010880b0f56)) (q (w 0x2b424784ab0532 0x9c06f809706d2 0x16e4099813900e2 0x2882009c0010026) (w 0x148409b87310452 0x251c0094021946a 0x9e01585608027 0xd7423d40298f1e)))) (q (q (q (w 0xfe0008046807b 0x3552009c0130f15 0xf6c23040478002 0x37202ac7ed0752) (w 0x105a031c0010862 0x14bc31f40858002 0x2e4c54b40878666 0xf4c747847e8123)) (q (w 0x24c043865e8127 0x2a5c02e80f7098e 0xe8204ac0010c46 0x209c3d1409b8a76) (w 0x1e4402c80971dc6 0x6e431287970f12 0x1e6c04a834d0026 0x122a009c79d00ba))) (q (q (w 0x424640958002 0x27e0008484813b 0x67a050c00109b1 0x40cc40a58002) (w 0x2a60008a08814f 0x2b32057c0010719 0x45b740b18002 0x2e60008ae2816f)) (q (w 0x31f205ec0011535 0x425640c38002 0x35e0008d34819f 0x1cd206dc0011ba5) (w 0x414c40dd8002 0x3e6000836681df 0x2d8207dc0010479 0x407540fd8002)))))) (q (q (q (q (q (w 0x20e000808281d7 0x4a000c00100ad 0x2a740be40578122 0x1894311879706e2) (w 0x15c2b88a970aa6 0x232009c05d0026 0x94c117405784a6 0x2461298a50811b)) (q (w 0x1e32080c2531951 0x94c5ac41039bfa 0x4261298da2820f 0x5a2085c25312b5) (w 0x94c0d6411184a6 0x45e0dd878c8227 0x1cca08cc253057d 0x94c075411b84a6))) (q (q (w 0x28e12980a281d7 0x3dc3c780270025 0xf2090c7930027 0x16a4084403d83aa) (w 0xee40ab803e8213 0x28c0e68108807f 0x2441d6835b0ab2 0x10b42d98089007e)) (q (w 0xd5c087403f860e 0x18e25580628113 0x2462c18339037d 0x17416c860f0125) (w 0x1f404b40938c46 0x137c2c085068147 0x1f2084c19b023e 0x1f6056809706b2)))) (q (q (q (w 0x25a087c0130009 0x21c06a41238956 0x21e54b80930c46 0x23fc3cc839703f1) (w 0x1b401084091e22 0x25c02a80ef091e 0x1409180ad06d2 0x48404386230026)) (q (w 0xb6431287970dfe 0x45c3c58791152e 0x3bc0368598800b 0x2b41b487bb0fd2) (w 0x862dc812300fa 0x111412e8ad902fd 0x34ec2c2887f0702 0x542ba808b1b0e))) (q (q (w 0x1cc43ae80211066 0x188c4288e4f05ba 0x2a5c31480870f22 0x14090827b00ba) (w 0x2102010c6250f2e 0x1ed43f08055049e 0x156091807d015a 0x13ac67f804516a9)) (q (w 0x13c02c8c370702 0x1e2c2078d871a76 0x154087882b002a 0x21a4384897d11be) (w 0x69c37186e70dd2 0x18943cb802116fe 0x21c3c8862304f6 0x1740028121152e))))) (q (q (q (q (w 0x212c4ee81a68043 0x21c3c8802110ae 0x9c02e80050242 0x295c5b5828c800b) (w 0x41c08c859b14e2 0x862a985ad0226 0x12013c04302f1 0x10e3c7800582e2)) (q (w 0x242022c3590111 0x31642134055858a 0x1f607a8a3880b3 0x443c540878166) (w 0x4840098043008e 0x98401e83f08023 0x7600e8bfe807b 0xa9402181030021))) (q (q (w 0x37c4785825c8113 0x9ec045887f00ba 0x110c30d83751026 0x3d402380890026) (w 0x282048c0430022 0x24e48f80c31126 0x340b18ee31141 0x3b8c77b40ad8356)) (q (w 0x1b44ed8731015a 0x3f448586cb0126 0x9ec0088b5f01ea 0x22402180470242) (w 0x4b440340918122 0x150406a4093808e 0x2b607a82f1016a 0x365c04981251195)))) (q (q (q (w 0x24e0238013100e 0x1cc4059c96516cd 0x1b2c03689db0e22 0x3ac049840f1692) (w 0x3d4023805d015a 0x276c15d40ad84f6 0x48404880ac8187 0xa9400880430112)) (q (w 0x217c4ed40898f3a 0x242a048c0f500da 0x2b6155841b0162 0x1fc0908047011d) (w 0x4340fa8ad4811f 0x1acc43f801704ba 0x204c3668df10116 0x4fc047840f14d6))) (q (q (w 0x224002812104f6 0x2b200bc46300fe 0x66c419408f81ea 0x11c403882b0082) (w 0x2b40848104815b 0x10c047813f0006 0x4c00b812104f6 0x224023807f0022)) (q (w 0xc66c18030802f 0x1fe2021c0171b21 0x10461b87fb007e 0x1fd46c181091006) (w 0x4402380050fe2 0x1fc090827b0112 0x3cec049403f8086 0x20ac020883300ea))))))) (q (q (q (q (q (q (w 0x11c009880700ba 0x1fc090827b0112 0x4443d540758086 0x394068880b028a) (w 0x141c33988df09ca 0x20345e685830eb6 0x103c009881500ba 0x1c24045408f8212)) (q (w 0x641ca408b84f6 0xe5c1f6835d08ce 0x16cc2a3842b006e 0x1eea00cc40f060e) (w 0x39472686731c02 0x54c0ab8145001a 0x119c061806d014a 0x103c13d8013092e))) (q (q (w 0x23c04580190212 0xfc03a86290022 0x5c3cb81210086 0x97201bc08900fe) (w 0x245c0ea8b7f1c9e 0x361c39882f10dd6 0x64084827b006e 0x18a4008808f0116)) (q (w 0x484021803f00ea 0x22403f80170f2e 0x31dc0208d66806f 0x1cc437580688083) (w 0x9ec07080411b0e 0x23c04580190212 0xfc03a86290022 0x5c3cb81210086)))) (q (q (q (w 0x412008c08900fe 0x1d4084827b0026 0x1fc02381210086 0x1e7400880370112) (w 0x440098d8c8023 0x35c0a080ce802f 0x6840098a890726 0x4400b80050f1e)) (q (w 0x460278050800b 0x12009c05908fd 0x5e18580058046 0x1200cc3090009) (w 0x53c002403782ba 0x1060ac8004807f 0x12021c1550009 0xc7c002405182a2))) (q (q (w 0x1a618e800480b3 0x12036c2af0009 0x24f40024075843a 0x22e49880048113) (w 0x12047c0bd0009 0x3fc00240938632 0x2c65f18004815b 0x1205ecd050009)) (q (w 0x11dc00240c39942 0x35e06d8004819f 0x1206dcc4b0009 0x264c00240e58ade) (w 0x37606e800481d7 0x5aa077cebb0009 0x2d0c0024017802e 0x3fe2e0800481fb))))) (q (q (q (q (w 0x12081c4390009 0x1340024105835e 0x41e2548004809b 0x12086c2510009) (w 0x1124002410f8326 0x44e26780048223 0x1208bc2890009 0x2e6400241198236)) (q (w 0x1609580048237 0x1e5c48d8017163d 0x4641698e8a802f 0x1c2401e411983a2) (w 0x2b54371854d10fe 0x98a01ec27b114e 0x2dc0064121934a 0x4a60f0804c824b))) (q (q (w 0x123c08880050249 0x1cc46868d871036 0x44607b881d0e22 0x2f400681eb1be9) (w 0x1a7c0c4812701d6 0x4a41ba40bd8222 0x337c02f8373017a 0x13205ec0f7102e)) (q (w 0x3ae6c3848f16ea 0x247c0068ccd01f1 0x183c0e98005008a 0x10ec2288656800b) (w 0x3aa022c09f015e 0x276a057c0d50e62 0x1dc057869f1bc2 0x6cc02240af84f6)))) (q (q (q (w 0x137c2a1404581aa 0x1142478b6b0a3a 0x7cc0618731000a 0xc3401d810504f6) (w 0x2f466a807f01aa 0x1602e807f174a 0x9ec03b801f01d5 0x2f406a80051c4a)) (q (w 0x1603f8ba500ba 0x16140fd838116ad 0x147c09e85c7088a 0x1cc43ae803d0a42) (w 0x186c42781f3081e 0x7e221827b00ee 0x1fc5d280bd000a 0x36a002c79d00ba))) (q (q (w 0x206c07f80d7136e 0x34ec59284df1b82 0x7424780b7005e 0x209440e805f0b06) (w 0x76231807701ee 0x9ec4a580551211 0xa94057801c8077 0x17e42758648803b)) (q (w 0x342401d84111afe 0x1d743c18015027a 0x11ea01dc1f30e62 0x3f201ec1eb06de) (w 0x137c6cd80a100b6 0x2c408b85d90c92 0x20ac41980dd001a 0x176c09884be808b)))))) (q (q (q (q (q (w 0x944418b050cda 0xf4022882900c2 0x153420888d30f5e 0x1d743c18015027a) (w 0x1bc39187310e92 0x20ac4bb803b00e6 0x20cc07b88170716 0x2b9c58240158c52)) (q (w 0x36c0308025091e 0x1d5410588df0ef6 0xce402a89a30eb6 0x23c4453833500f2) (w 0xb6400a86eb122e 0xe2c40b88330c52 0x3894415807f01ee 0x17403f8ba5003a))) (q (q (w 0x7c1ba4015800a 0x1fc5d2801501ee 0x14e4026401580ba 0x123c3db809511a6) (w 0x217a00ec1151106 0x1eda00fc07f01ee 0x454441801d01d2 0x14e404a401d809e)) (q (w 0x1edc25588d301d2 0xd244fd8303009a 0x7400d86e3068e 0x1fc00f81f30e62) (w 0x3dc40f8857105a 0x5408e82c11382 0x1e2c03f8ba5000a 0x27ec1a240058046)))) (q (q (q (w 0x4413a827700ca 0x98a00ac6e30e4e 0x1acc06281d90422 0x764090401b818e) (w 0x7613b8c410d5a 0x1bac00e8301187d 0x9dc00d80110e62 0x6247768099018e)) (q (w 0x21fc03b801510d2 0x11c0024011802a 0xe408d8068800b 0x1603380048037) (w 0x2ca200ec36f0169 0x744046401f89e2 0x9603480590572 0x15c00680ed0149))) (q (q (w 0x14077803980fe 0xe601c80048077 0x24c0e980bb0219 0x3a9442f8ee30eba) (w 0x3402980490122 0x18843cb81290d96 0xf40368ac0807b 0x2e94002807f16be)) (q (w 0x1442ee8004807b 0x145d2803d0086 0x116079836a807b 0x3d441a80870019) (w 0xf400282a50066 0x2e940198089174a 0x115c019c005007a 0x1cc420780b2807b))))) (q (q (q (q (w 0x1b2c04884430e22 0x1fc024c43d01ea 0x1e7401e8033000a 0x12cc03682ec809b) (w 0x10f403e809701ea 0xcc002804d0036 0x1164024401b807a 0x1fc00d879d01e2)) (q (w 0x6e01e8033000a 0x7602080510039 0x144006843d01e2 0x1400d803d0086) (w 0xcc035401b8066 0x84085401b8036 0x15c052402180fe 0x6a005c00b01da))) (q (q (w 0x3cc00e401b8046 0x860108456803b 0x1a2019c03b0549 0xee07b81190572) (w 0x1d41f282950695 0xec01c845700b2 0x6c019807f01ee 0xcc18680f70042)) (q (w 0x1403f800b0036 0x174012400b854a 0x1c00d80f700fe 0x224003c00b0012) (w 0x740034009800a 0x1e1528009000a 0xc3408040098172 0x1403f8aaf0012)))) (q (q (q (w 0x26003801b01ee 0x2402080450111 0x161528007000a 0x17c12440078206) (w 0x1fd2004c8170f5a 0x206a005c7af05f2 0x34341ae848f0742 0x17c00dc98f0a42)) (q (w 0x20740028943004e 0x1a6c3868cdf00ba 0x1f6438b88690e4e 0x1fc3d688170fe6) (w 0x1e5c0118008803b 0x132403f87d9003a 0x1400d807e8013 0x301c230881a8037))) (q (q (w 0x154c562848f1342 0x102402f80d30b5a 0x20944a189150036 0x17440e80050012) (w 0x1c9c34d870d19be 0x1fcc3ec871710d2 0x132403f87ad102e 0x9c084879c8013)) (q (w 0xc200dc07f000a 0x1e7403f801b0d7a 0x7600280348037 0x20a4213848f001d) (w 0x2c55586e9003a 0x6c3d787f51226 0x2e002807f0f3a 0x2c00280271e11)))))))) (q (q (q (q (q (w 0x2e00484c91e1e 0x1fc3ce86bd0f1d 0x9cc41e878e801f 0x6e03f800502fa) (w 0x1ee400a8869118d 0x1e3c03b861f107a 0x1fc007801b1532 0x2c00484c90f2a)) (q (w 0xc0c1068064801f 0x21a44b889ef0e4e 0x1fd43d4818b0022 0x246c36c86251b0a) (w 0x2c0078797019a 0x24264807f00ba 0x4fa004c0070f16 0xc32b400b800a))) (q (q (w 0xe0028333003a 0xd6c5f2836d0c85 0x12c00083870152 0x1402082ab06fa) (w 0xac06c88a6801f 0x27ec3394011881e 0x1fec40186cd0b06 0x118c03f82f90606)) (q (w 0x56002879d0056 0x1eec3da85630f65 0x1fc0078011002a 0xc3ce802b0c52) (w 0x46004879300ba 0x1b9c4be8ee313cd 0x1fd4419882b1556 0x17400180110f5e)))) (q (q (q (w 0x1e4c3ce827b0056 0x564c1801180fe 0x1cac17c897d1d01 0x9ec24b80d10426) (w 0x8b436986af081e 0x443cb8393002a 0x4602e807f0f26 0x3946818a6b154d)) (q (w 0x1a8c37e8af7072e 0x137c1e884450702 0x3c8c2ba8d8715d2 0x1c2413d8463081e) (w 0x25f437488df0dc6 0x244c01588a70dce 0x17403f87930012 0x22ec3ce801105fe))) (q (q (w 0x41a008c0230022 0x43a00ac011000a 0x44004801501e2 0x302004c047000a) (w 0xc784401180ee 0x5600480f7049a 0x16b43ce82ab0181 0x1403f807701aa)) (q (w 0x1cf413c85508037 0x2ef46848e490b8a 0x1a6c4be867b081e 0x32477688690e4e) (w 0x1e7400d81e30b06 0x3542d68629002a 0x3bb434d870d00ee 0x1743cd80c900fe))))) (q (q (q (q (w 0x1e3c3c387950ac2 0x2a5c00480f70f16 0x11c00480f70f1e 0x3542dc8002802b) (w 0x74c03a80588007 0x44c53882a1019e 0x13d43cc401b800a 0x8ec13c87951642)) (q (w 0x2c144f38ae1059a 0x1dec77187a313c2 0x1cac394870912fa 0x6c247851d0e4e) (w 0x16e4314807f0f36 0x346c011879d01aa 0x6e0018da5001e 0xdbc04e84211cb9))) (q (q (w 0x1c9c476800d01e6 0x49c02180511da6 0x8c06a85b90036 0xc6d2800f1a36) (w 0x2402e80150ac2 0xa40048139152e 0x66a001c00901ee 0x142138b7309ee)) (q (w 0xa8c00040098006 0x1fa000c03f000a 0x8d4419400f8022 0x3c41580791b36) (w 0x1409182ab0f3a 0x1584004807f0006 0x42b0400f8046 0xf542844001801e)))) (w 0xab400c80ab011e 0xc25e82ab00c6 0x7c0050196 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,75264266333561218408906783),(1,152),(2,115),(3,183),(4,16980582619),(5,1925335),(7,76171514168236917680431260),(9,76473745587107379572523122),(11,76170370380013660959653920),(15,37783101309038717479157789),(17,241),(20,1490977),(21,1761313),(22,1121514514984067207),(23,874050957662197947152369704974),(24,5030631855190866081609598317748256),(27,14698111115),(33,10671579275),(35,207),(43,927820147581829167),(44,1392794),(46,235),(47,1080977173152145472),(56,2031809),(61,9187577551825502134482),(63,46),(64,12953305121),(65,968380033428308121),(66,118761685459079),(68,10671579270),(69,12953469101),(77,8818566104759599292530),(78,118211594469526),(79,118761685926086),(81,968390482010038386),(82,87421510402190),(83,87971601793174),(86,16375767154),(95,1139547609352052850),(103,84671657459826),(106,238),(110,128657558978707),(111,1753281),(123,1581239),(125,66196436950010233708871694),(131,12282151026),(143,139104932954226),(145,136903627759769),(184,1974327),(200,968391028141899890),(205,139104932823154),(341,120410953375858),(409,139104933027954),(434,134704335839346),(461,124259646742642),(472,136903694655602),(577,1139547610493419634),(688,1753143),(846,136905573982361),(876,128657223237738),(1054,23878683261842879380979743),(1075,136354073067610),(1117,16644751542),(1129,136904768675993),(1133,968380033428299918),(1161,136353267761230),(1165,138552827887740),(1293,13023883251232220504078),(1298,12953297049),(1336,16711876777),(1355,2031671),(1356,138555109589116),(1426,12987070839973460172832),(1465,136903761952921),(1642,113260301246479),(1647,7600923336362504347663),(1734,12886196257),(1905,16107814993),(1924,2031798),(1927,1753270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2572373 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1e3c02e80010f25 0x114403d85608003 0x120c2ac835b0736 0x66c08f83e116e6) (w 0x4600280030666 0x337c40b802f0a3d 0xc255812300be 0x2094272801700fe)) (q (w 0x1e5200ac0011036 0x48c3ce827b107a 0x4400b807f0006 0x5c40008011002a) (w 0x1e3c54b878b0f1e 0x3c3a000cd8d000e 0x2dcc24140078016 0x4c08f852f07c2))) (q (q (w 0x35405680bf0336 0x1400180090666 0x246c00f87be8013 0x29a005c6250db2) (w 0x38c25580850112 0x4678780010006 0x33c052805300b1 0x38c25580850112)) (q (w 0x4e0008003000a 0x1fc009800b0f2d 0xc00881b70f26 0x1e7400080070012) (w 0x28c54b8030800f 0x1fc071879d0322 0x1c0008003000a 0x8c00387931176)))) (q (q (q (w 0x38408340078052 0xc0028001000e 0x39c1b7809c8003 0x3dc0048f08800f) (w 0x26c00740098002 0x1451280d50956 0x2e00480010006 0x17400580df0001)) (q (w 0xdc07d89128017 0xac1558007001a 0x17406e80f70006 0x8c771807f19aa) (w 0x22ec00580050002 0x1e00080f70016 0x74c04f83650115 0x1a741d88a710a6a))) (q (q (w 0x1406a84ab11a6 0x3dc78780030002 0x286c59240058002 0x1e7454c891310ce) (w 0x1e6c003800901ee 0x1fc66a800100ba 0x20401180051dc6 0xb403840058002)) (w 0x1fc041804300ae 0x14001800111b6 0x11c00080f71e1e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h8 h59 h72 h92 h94 h95 h112 h115 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2572373 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4048,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1000 82),Z2007,(R Z2991 u50 50)⟩,⟨Z343,(R Z1205 u8 8),Z2211,Z3420⟩,⟨Z564,Z1406,(R Z2376 u112 112),Z3651⟩,⟨(R Z723 u94 94),(R u34 Z1813 34),Z2753,Z3878⟩⟩,⟨⟨⟨Z113,Z4076,Z113,Z113⟩,Z1059,Z2064,(R u63 (R u59 Z3030 59) 63)⟩,⟨(R u1 Z426 1),(R Z1259 u17 17),(R u48 Z2242 48),Z3488⟩,⟨(R Z615 u92 92),(R (R Z1498 u94 94) u125 125),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3739⟩,⟨Z777,Z1868,Z2799,(R (R Z3916 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4128,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1094 18),(R u34 Z2119 34),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R Z510 u66 66),(R u18 Z1293 18),(R (R Z2300 u47 47) u61 61),Z3540⟩,⟨Z646,Z1620,(R u115 Z2639 115),Z3801⟩,⟨(R (R Z827 u72 72) u112 112),(R Z1903 u97 97),(R (R Z2880 u55 55) u64 64),Z3945⟩⟩,⟨⟨Z282,(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3317⟩,⟨Z544,(R u59 Z1356 59),(R u48 Z2330 48),Z3613⟩,⟨Z666,(R (R Z1770 u33 33) u51 51),Z2693,Z3847⟩,⟨(R u115 Z952 115),(R u98 Z1948 98),(R Z2937 u61 61),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1021 u92 92),Z2011,Z2997⟩,⟨(R Z347 u72 72),Z1213,(R Z2220 u123 123),Z3437⟩,⟨Z581,Z1418,(R Z2381 u112 112),Z3680⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1836 98),Z2762,(R (R Z3896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4104,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1069,Z2091,Z3071⟩,⟨(R u65 Z443 65),Z1267,Z2258,Z3495⟩,⟨Z621,Z1503,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z3759⟩,⟨Z783,Z1880,(R Z2805 u114 114),Z3923⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4132,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1109 82),(R u34 Z2132 34),(R (R Z3198 u61 61) u64 64)⟩,⟨Z518,(R u18 Z1303 18),Z2306,Z3551⟩,⟨Z651,(R (R Z1631 u31 31) u64 64),(R (R u115 Z2645 115) u123 123),Z3809⟩,⟨(R u18 Z894 18),(R u34 Z1910 34),(R Z2885 u64 64),Z3951⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1161,(R u59 Z2180 59),Z3323⟩,⟨Z548,Z1381,Z2339,Z3618⟩,⟨Z670,(R u115 Z1789 115),(R (R Z2721 u55 55) u61 61),Z3852⟩,⟨(R u115 Z962 115),Z1958,Z2958,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4062,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1039,(R u48 Z2025 48),Z3010⟩,⟨(R Z351 u72 72),Z1226,(R u48 Z2224 48),Z3456⟩,⟨Z590,(R (R Z1470 u31 31) u61 61),(R u127 Z2425 127),Z3688⟩,⟨Z752,(R u98 Z1840 98),Z2782,(R (R Z3902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4112,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1074 u81 81),Z2103,(R u59 Z3079 59)⟩,⟨(R u65 Z450 65),Z1274,(R Z2271 u112 112),Z3505⟩,⟨Z631,Z1510,(R u115 Z2623 115),Z3764⟩,⟨(R u48 Z790 48),Z1888,(R u127 Z2841 127),Z3929⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4161,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1126 u94 94),(R u98 Z2148 98),Z3220⟩,⟨Z525,(R u82 Z1322 82),Z2317,Z3575⟩,⟨Z656,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2671 u50 50) u51 51),Z3823⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),(R Z2907 u128 128),Z3959⟩⟩,⟨⟨Z315,(R Z1181 u95 95),(R Z2192 u47 47),Z3333⟩,⟨Z555,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u48 Z2345 48),Z3633⟩,⟨Z698,(R Z1794 u97 97),Z2730,Z3857⟩,⟨(R u18 Z971 18),(R (R Z1983 u47 47) u55 55),(R Z2962 u123 123),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4068,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1052,(R (R Z2059 u72 72) u112 112),(R Z3017 u114 114)⟩,⟨(R u1 Z417 1),(R Z1233 u72 72),(R u48 Z2235 48),Z3463⟩,⟨Z604,(R (R Z1494 u94 94) u95 95),(R u48 Z2446 48),Z3719⟩,⟨(R Z773 u95 95),Z1854,Z2789,(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z4120,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,(R u18 Z1083 18),(R Z2114 u97 97),Z3091⟩,⟨Z488,(R Z1285 u81 81),Z2285,Z3524⟩,⟨Z637,Z1515,(R u115 Z2630 115),Z3774⟩,⟨Z806,Z1898,(R u127 (R u115 Z2849 115) 127),Z3938⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4165,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1135,(R u98 Z2157 98),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z536,Z1341,(R Z2326 u125 125),Z3591⟩,⟨Z660,(R u98 Z1739 98),(R u115 Z2681 115),Z3830⟩,⟨(R (R Z941 u17 17) u51 51),(R u98 Z1938 98),(R u59 Z2914 59),Z3966⟩⟩,⟨⟨(R Z323 u8 8),Z1189,Z2203,Z3341⟩,⟨Z559,Z1400,Z2364,Z3641⟩,⟨Z719,(R u34 Z1802 34),(R Z2747 u125 125),Z3873⟩,⟨(R u18 Z983 18),Z2002,Z2971,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1008 82),Z2008,Z2992⟩,⟨Z344,(R Z1208 u8 8),Z2214,Z3424⟩,⟨Z565,Z1411,(R Z2377 u112 112),Z3661⟩,⟨Z724,(R u98 Z1826 98),Z2755,Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4077,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,Z2070,(R u63 (R u59 Z3031 59) 63)⟩,⟨Z429,Z1262,Z2252,Z3489⟩,⟨(R Z616 u92 92),(R (R Z1499 u95 95) u125 125),(R (R u48 Z2461 48) u64 64),Z3741⟩,⟨Z778,Z1872,(R Z2801 u114 114),(R (R Z3917 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4129,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1095 18),(R u34 Z2125 34),(R (R Z3121 u92 92) u123 123)⟩,⟨Z512,(R u18 Z1297 18),(R (R Z2302 u47 47) u61 61),Z3542⟩,⟨Z647,(R (R Z1628 u31 31) u64 64),(R (R u115 Z2641 115) u123 123),Z3803⟩,⟨(R (R Z828 u72 72) u112 112),(R Z1904 u97 97),(R (R Z2881 u55 55) u64 64),Z3946⟩⟩,⟨⟨Z283,(R (R Z1155 u31 31) u55 55),Z2170,Z3318⟩,⟨Z545,(R u59 Z1357 59),(R u48 Z2331 48),Z3614⟩,⟨Z667,(R u115 Z1778 115),(R Z2699 u114 114),Z3848⟩,⟨(R u115 Z953 115),(R u98 Z1949 98),Z2946,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,(R u48 Z2013 48),Z2998⟩,⟨(R Z348 u72 72),Z1215,(R Z2221 u123 123),Z3445⟩,⟨Z585,Z1447,(R u127 Z2420 127),Z3682⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1837 98),(R Z2776 u50 50),(R (R Z3897 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4109,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1070 u81 81),Z2093,(R u59 Z3073 59)⟩,⟨(R u65 Z446 65),Z1268,Z2259,Z3496⟩,⟨Z622,Z1504,(R u115 Z2525 115),Z3761⟩,⟨(R u48 Z784 48),Z1881,(R u127 Z2834 127),Z3924⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4158,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1114 82),(R u34 Z2135 34),(R (R Z3199 u61 61) u64 64)⟩,⟨Z519,(R u18 Z1305 18),Z2309,Z3553⟩,⟨Z652,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R u115 Z2646 115) u123 123),Z3813⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1916 34),Z2898,Z3956⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),(R Z1177 u95 95),(R u59 Z2184 59),Z3325⟩,⟨Z550,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u48 Z2341 48),Z3619⟩,⟨Z671,Z1790,(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨(R u115 Z963 115),Z1962,(R (R Z2959 u123 123) u125 125),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4063,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1044 u17 17),(R u48 Z2028 48),(R Z3013 u114 114)⟩,⟨Z406,(R Z1229 u72 72),(R u48 Z2228 48),Z3458⟩,⟨Z592,(R (R Z1471 u31 31) u61 61),(R u127 Z2427 127),Z3697⟩,⟨Z754,(R u98 Z1841 98),Z2783,(R (R Z3903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4113,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,Z2106,(R u59 Z3080 59)⟩,⟨(R u65 Z452 65),Z1277,(R Z2275 u112 112),Z3506⟩,⟨Z632,Z1512,(R u115 Z2624 115),Z3765⟩,⟨(R u48 Z793 48),Z1892,(R u127 (R u115 Z2843 115) 127),Z3930⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1129,(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z529,(R u82 Z1323 82),(R Z2323 u125 125),Z3581⟩,⟨Z657,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u115 Z2678 115),Z3826⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1932 98),(R Z2909 u128 128),Z3960⟩⟩,⟨⟨Z317,Z1182,Z2197,Z3335⟩,⟨Z556,(R (R Z1393 u95 95) u123 123),Z2361,Z3635⟩,⟨Z701,Z1799,Z2733,Z3861⟩,⟨(R u18 Z972 18),(R (R Z1984 u47 47) u55 55),(R (R Z2964 u123 123) u125 125),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4069,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1053,(R (R Z2061 u72 72) u112 112),(R u63 (R u59 Z3019 59) 63)⟩,⟨(R u1 Z420 1),(R Z1234 u72 72),(R u48 Z2236 48),Z3464⟩,⟨(R Z612 u92 92),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3733⟩,⟨(R Z774 u95 95),Z1855,Z2793,(R (R Z3913 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4121,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R u18 Z1087 18),(R Z2115 u97 97),Z3111⟩,⟨Z497,(R Z1286 u81 81),(R (R Z2297 u47 47) u61 61),Z3525⟩,⟨Z638,Z1516,(R u115 Z2632 115),Z3794⟩,⟨Z809,(R Z1899 u97 97),(R u127 (R u115 Z2850 115) 127),Z3939⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4166,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1150 u31 31),(R u98 Z2158 98),(R (R Z3229 u94 94) u128 128)⟩,⟨Z541,(R u59 Z1345 59),(R Z2327 u125 125),Z3595⟩,⟨Z663,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u115 Z2682 115),Z3831⟩,⟨Z948,(R u98 Z1942 98),(R u59 Z2915 59),Z3969⟩⟩,⟨⟨Z340,Z1191,Z2205,Z3345⟩,⟨Z560,Z1401,Z2365,Z3642⟩,⟨(R Z720 u94 94),(R u34 Z1810 34),(R Z2748 u125 125),Z3874⟩,⟨(R u18 Z985 18),Z2003,Z2972,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4050,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1009 82),Z2009,Z2994⟩,⟨Z345,Z1210,(R Z2217 u123 123),Z3427⟩,⟨Z568,Z1412,(R Z2378 u112 112),Z3663⟩,⟨(R Z745 u31 31),(R u98 Z1827 98),Z2756,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4078,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1064,Z2083,(R u63 (R u59 Z3037 59) 63)⟩,⟨(R u65 Z437 65),Z1264,Z2253,Z3491⟩,⟨(R Z617 u92 92),Z1501,Z2488,Z3756⟩,⟨Z780,(R Z1874 u33 33),(R Z2802 u114 114),Z3918⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4130,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R u34 Z2128 34),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z513,(R u18 Z1299 18),Z2303,Z3543⟩,⟨Z648,(R (R Z1629 u31 31) u64 64),(R (R u115 Z2642 115) u123 123),Z3806⟩,⟨(R u18 Z890 18),Z1905,(R (R Z2883 u55 55) u64 64),Z3949⟩⟩,⟨⟨Z293,Z1156,(R u59 Z2173 59),Z3319⟩,⟨Z546,(R u59 Z1361 59),(R u48 Z2332 48),Z3615⟩,⟨Z668,(R u115 Z1780 115),Z2700,Z3849⟩,⟨Z960,(R u98 Z1950 98),Z2947,Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4060,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1027,(R u48 Z2016 48),Z3003⟩,⟨(R Z349 u72 72),Z1217,(R Z2222 u123 123),Z3451⟩,⟨Z586,Z1455,(R u127 Z2422 127),Z3684⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1838 98),(R Z2778 u50 50),(R (R Z3900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4110,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1071 u81 81),Z2096,(R u59 Z3074 59)⟩,⟨(R u65 Z447 65),Z1271,Z2265,Z3498⟩,⟨Z628,Z1507,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3762⟩,⟨(R u48 Z787 48),Z1886,(R u127 (R u115 Z2837 115) 127),Z3925⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4159,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1115 82),(R u34 Z2137 34),(R (R Z3200 u61 61) u64 64)⟩,⟨Z522,(R u18 Z1306 18),Z2313,Z3568⟩,⟨Z653,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2647,Z3816⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),Z2904,Z3957⟩⟩,⟨⟨Z300,(R Z1179 u95 95),(R u59 Z2186 59),Z3327⟩,⟨Z551,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u48 Z2343 48),Z3620⟩,⟨Z694,(R u115 Z1791 115),(R (R Z2724 u55 55) u61 61),Z3855⟩,⟨(R Z964 u81 81),(R (R Z1979 u47 47) u55 55),(R (R Z2960 u123 123) u125 125),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4064,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1048 u17 17),Z2040,(R Z3015 u114 114)⟩,⟨(R u1 Z408 1),(R Z1231 u72 72),(R u48 Z2229 48),Z3460⟩,⟨Z593,(R (R Z1473 u31 31) u61 61),(R u127 Z2428 127),Z3703⟩,⟨Z757,Z1850,Z2787,(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨Z149,Z4114,Z149,Z149⟩,(R u18 Z1077 18),Z2109,(R u59 Z3081 59)⟩,⟨(R Z484 u2 2),Z1280,Z2276,Z3517⟩,⟨Z633,Z1513,(R u115 Z2626 115),Z3767⟩,⟨(R u48 Z796 48),Z1893,(R u127 Z2846 127),Z3935⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1130,(R u98 Z2152 98),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z530,(R u82 Z1334 82),Z2324,Z3582⟩,⟨Z658,(R u98 Z1735 98),(R u115 Z2679 115),Z3827⟩,⟨Z917,(R u98 Z1936 98),(R Z2910 u128 128),Z3964⟩⟩,⟨⟨Z318,Z1184,Z2200,Z3337⟩,⟨Z557,Z1397,Z2362,Z3637⟩,⟨Z712,(R u34 Z1800 34),Z2736,Z3866⟩,⟨(R u18 Z974 18),Z1991,Z2965,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4074,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1057,(R (R Z2062 u72 72) u112 112),(R u63 (R u59 Z3024 59) 63)⟩,⟨(R u1 Z421 1),Z1235,(R u48 Z2240 48),Z3465⟩,⟨Z613,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3735⟩,⟨(R Z775 u95 95),Z1866,Z2794,(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,Z4122,Z194,Z194⟩,(R u18 Z1088 18),(R Z2116 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨Z498,Z1288,(R Z2298 u47 47),Z3536⟩,⟨Z643,Z1525,(R u115 Z2633 115),Z3799⟩,⟨Z815,(R Z1900 u97 97),(R u127 Z2852 127),Z3940⟩⟩,⟨⟨⟨Z244,Z4167,Z244,Z244⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),(R u127 Z3260 127)⟩,⟨Z542,(R u59 Z1350 59),(R Z2328 u125 125),Z3596⟩,⟨Z664,Z1746,Z2690,Z3832⟩,⟨(R u115 Z950 115),(R u98 Z1943 98),(R u59 Z2916 59),Z3970⟩⟩,⟨⟨Z341,Z1197,Z2207,Z3382⟩,⟨Z561,Z1402,Z2374,Z3644⟩,⟨(R Z721 u94 94),(R u34 Z1811 34),(R Z2750 u125 125),Z3875⟩,⟨(R u82 Z997 82),Z2005,Z2978,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4053,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),Z2010,Z2995⟩,⟨Z346,Z1212,(R Z2219 u123 123),Z3434⟩,⟨Z575,Z1413,(R Z2379 u112 112),Z3665⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1828 98),Z2761,(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4103,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1065,(R Z2088 u33 33),(R u59 (R Z3042 u51 51) 59)⟩,⟨(R u65 Z440 65),Z1265,Z2257,Z3493⟩,⟨Z618,Z1502,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),Z3758⟩,⟨(R u48 Z781 48),(R Z1877 u33 33),(R Z2804 u114 114),Z3919⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4131,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1108 82),(R u34 Z2131 34),Z3177⟩,⟨Z517,(R u18 Z1302 18),Z2304,Z3547⟩,⟨Z650,(R (R Z1630 u31 31) u64 64),(R (R u115 Z2644 115) u123 123),Z3808⟩,⟨(R u18 Z891 18),(R u34 Z1906 34),(R (R Z2884 u55 55) u64 64),Z3950⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1158,(R u59 Z2178 59),Z3321⟩,⟨Z547,(R Z1362 u31 31),(R u48 Z2333 48),Z3617⟩,⟨Z669,Z1781,Z2710,Z3850⟩,⟨(R u115 Z961 115),Z1955,Z2948,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4061,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1038,(R u48 Z2019 48),Z3004⟩,⟨(R Z350 u72 72),Z1223,Z2223,Z3452⟩,⟨Z588,(R (R Z1469 u31 31) u61 61),(R u127 Z2424 127),Z3686⟩,⟨Z751,(R u98 Z1839 98),Z2781,(R (R Z3901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4111,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1072 u81 81),Z2102,(R u59 Z3075 59)⟩,⟨(R u65 Z449 65),Z1273,Z2269,Z3500⟩,⟨Z630,Z1509,(R u115 Z2621 115),Z3763⟩,⟨Z789,Z1887,(R u127 Z2840 127),Z3928⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1121 82),(R u98 Z2145 98),(R (R Z3201 u61 61) u64 64)⟩,⟨Z524,Z1311,Z2315,Z3572⟩,⟨Z654,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2665,Z3817⟩,⟨(R u82 Z907 82),(R u34 Z1918 34),(R Z2906 u128 128),Z3958⟩⟩,⟨⟨Z314,(R Z1180 u95 95),(R u59 Z2190 59),Z3328⟩,⟨Z554,(R (R Z1391 u92 92) u123 123),(R u48 Z2344 48),Z3632⟩,⟨Z695,(R u115 Z1792 115),(R (R Z2726 u55 55) u61 61),Z3856⟩,⟨Z970,(R (R Z1982 u47 47) u55 55),(R (R Z2961 u123 123) u125 125),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4067,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1051,Z2043,(R Z3016 u114 114)⟩,⟨(R u1 Z411 1),(R Z1232 u72 72),(R u48 Z2230 48),Z3462⟩,⟨Z598,Z1490,(R Z2430 u112 112),Z3706⟩,⟨(R Z771 u95 95),Z1852,Z2788,(R (R Z3907 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z4119,Z175,Z175⟩,(R u18 Z1081 18),(R Z2112 u97 97),Z3085⟩,⟨Z486,(R Z1282 u81 81),Z2281,Z3519⟩,⟨Z634,Z1514,(R u115 Z2627 115),Z3773⟩,⟨Z804,Z1894,(R u127 Z2847 127),Z3936⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4164,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1132,(R u98 Z2154 98),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z531,(R (R Z1337 u92 92) u94 94),(R Z2325 u125 125),Z3589⟩,⟨Z659,(R u98 Z1736 98),(R u115 Z2680 115),Z3829⟩,⟨(R (R Z939 u17 17) u51 51),(R u98 Z1937 98),Z2912,Z3965⟩⟩,⟨⟨Z320,Z1187,Z2201,Z3339⟩,⟨Z558,Z1399,Z2363,Z3639⟩,⟨(R Z718 u94 94),(R u34 Z1801 34),Z2745,Z3868⟩,⟨(R u18 Z981 18),Z1997,Z2966,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4075,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1058,(R (R Z2063 u72 72) u112 112),(R u63 (R u59 Z3025 59) 63)⟩,⟨(R u1 Z423 1),Z1236,(R u48 Z2241 48),Z3467⟩,⟨(R Z614 u92 92),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3738⟩,⟨(R Z776 u95 95),Z1867,Z2795,(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4123,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1089 18),Z2117,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R Z509 u66 66),(R u18 Z1290 18),(R (R Z2299 u47 47) u61 61),Z3538⟩,⟨Z645,Z1606,(R u115 Z2636 115),Z3800⟩,⟨(R (R Z825 u72 72) u112 112),(R Z1901 u97 97),Z2859,Z3944⟩⟩,⟨⟨Z281,(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z543,(R u59 Z1351 59),Z2329,Z3604⟩,⟨Z665,Z1751,Z2691,Z3835⟩,⟨Z951,(R u98 Z1944 98),(R u59 Z2928 59),Z3971⟩⟩,⟨⟨Z342,Z1200,Z2209,Z3405⟩,⟨Z563,Z1404,Z2375,Z3649⟩,⟨(R Z722 u94 94),(R u34 Z1812 34),(R Z2752 u125 125),Z3877⟩,⟨(R u82 Z999 82),Z2006,(R Z2989 u50 50),Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
