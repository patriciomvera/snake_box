import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 548871) (lf 1035920284480454790) (lf 114912858316945) (lf 1056881)) (node (lf 113809185431691) (lf 132504104607917) (lf 119311240331416) (lf 10201530392)) (node (lf 87421443301523) (lf 12550824091) (lf 132506789404873) (lf 12885426230)) (node (lf 8117414157133615890572) (lf 127008023060679) (lf 68727597867061) (lf 983146))) (node (node (lf 10134610055) (lf 58827831894059) (lf 16309199059) (lf 3211577)) (node (lf 114908697059469) (lf 133603213598867) (lf 12839492372788570325020) (lf 138548935098396)) (node (lf 119307280507029) (lf 139100906021037) (lf 62129722712141) (lf 126456320278586)) (node (lf 2214846493) (lf 15638012103) (lf 7986896951) (lf 2214846493))) (node (node (lf 900812294652502150) (lf 8707709976289488486540) (lf 14295916693) (lf 3252619)) (node (lf 10134659219) (lf 16443220149) (lf 6241853473) (lf 11678277678)) (node (lf 32437673615379) (lf 1532079) (lf 7449731119) (lf 13825065027)) (node (lf 106113677910169) (lf 6241787981) (lf 68727732084797) (lf 106113677910169))) (node (node (lf 112710479093899) (lf 62126769446959) (lf 118211661586583) (lf 9664659472)) (node (lf 99516339658901) (lf 66524279136297) (lf 4353927054535982596134) (lf 983075)) (node (lf 3394471143134332141588) (lf 680003) (lf 4501537042520553046098) (lf 126458199326806)) (node (lf 1384611) (lf 4058707078566841499662) (lf 1056879) (lf 1384611)))) (node (node (node (lf 1335431) (lf 7046766631) (lf 132505178579089) (lf 3187075)) (node (lf 113810124972175) (lf 132503030800529) (lf 14161633435) (lf 95667980976156)) (node (lf 118207768879239) (lf 35738222026797) (lf 128108541313192) (lf 827446)) (node (lf 423355959239426062) (lf 127007486173319) (lf 134706483601589) (lf 138554572243056))) (node (node (lf 13355901063) (lf 837765199746654370) (lf 133605092909203) (lf 3293509)) (node (lf 97316510998665) (lf 1089973376418857106) (lf 14832738461) (lf 102265185058846)) (node (lf 101715094446217) (lf 106115557073053) (lf 131957301805228) (lf 12483231802)) (node (lf 2214846481) (lf 14027399305) (lf 66528440295513) (lf 2214846481))) (node (node (lf 10403029131) (lf 495422350444281894) (lf 16443482325) (lf 85771570872336)) (node (lf 10403111059) (lf 65424767508503) (lf 576512435256164384) (lf 12483584058)) (node (lf 10671595675) (lf 1581121) (lf 4722875450107926216752) (lf 16107044931)) (node (lf 106113677893777) (lf 13758980237) (lf 4722929499901061201980) (lf 106113677893777))) (node (node (lf 112711552966797) (lf 62126769446929) (lf 118761685827734) (lf 10939990040)) (node (lf 954862087519248530) (lf 106115288703129) (lf 128108608643239) (lf 102266258800686)) (node (lf 103914386186381) (lf 696387) (lf 134706483716307) (lf 14362280022)) (node (lf 1482921) (lf 113813078204559) (lf 1007711) (lf 1482921)))) (node (node (node (lf 89070240874630) (lf 12416589993) (lf 1080978823360118928) (lf 3178789)) (node (lf 113810124955783) (lf 8855234388183685070992) (lf 14765605018) (lf 10469531676)) (node (lf 963857191877664914) (lf 68723570860061) (lf 67627280850987) (lf 16241279030)) (node (lf 10805829775) (lf 1035945575462789254) (lf 134706416484532) (lf 10805829775))) (node (node (lf 110510650499207) (lf 11879686315) (lf 6241820755) (lf 3244381)) (node (lf 6493974569610265067656) (lf 12416622771) (lf 1135028616360984732) (lf 117658348077086)) (node (lf 6789122479188201341064) (lf 139100905906333) (lf 7584211047) (lf 117660629778496)) (node (lf 4362346525) (lf 8560262142083443769480) (lf 4722911483302723125304) (lf 4362346525))) (node (node (lf 11476787339) (lf 11879702695) (lf 1761367) (lf 9664118800)) (node (lf 14161240211) (lf 531455546046595094) (lf 15436898466) (lf 14362001443)) (node (lf 10537361547) (lf 576496490189815840) (lf 132507057856689) (lf 117661569302606)) (node (lf 864779649745617040) (lf 15906611405) (lf 139104664395965) (lf 864779649745617040))) (node (node (lf 17043571204103) (lf 132503030849709) (lf 5973401625) (lf 105563317338136)) (node (lf 47830836387863) (lf 67624059232283) (lf 1044962122311188646) (lf 117659421818926)) (node (lf 121506572181645) (lf 1745101) (lf 134156727894226) (lf 983141)) (node (lf 56628540203047) (lf 114363102445710) (lf 576527830432464990) (lf 56628540203047)))) (node (node (node (lf 9597689991) (lf 15637881001) (lf 12470512450370236071954) (lf 3162407)) (node (lf 7600842271574581174410) (lf 92487031319405306755432466) (lf 6241820701) (lf 10469851164)) (node (lf 1253401) (lf 139101174472891) (lf 4501501009324950503466) (lf 12482797626)) (node (lf 720663361889681550) (lf 7047094345) (lf 8121147479) (lf 720663361889681550))) (node (node (lf 110511187435657) (lf 15906250925) (lf 7852499029) (lf 3309929)) (node (lf 7674638256168252850312) (lf 12685090997) (lf 6376054863) (lf 131951999451166)) (node (lf 7969822190145161560200) (lf 9298023808193998979228) (lf 7449960527) (lf 131954281152576)) (node (lf 4362346513) (lf 13758980235) (lf 8255332459) (lf 4362346513))) (node (node (lf 7453250302387237781643) (lf 792729753094504590) (lf 4353854987594686316566) (lf 117657408552976)) (node (lf 10182981059645553156114) (lf 66524279136309) (lf 958565) (lf 1335402)) (node (lf 12550660251) (lf 12953460897) (lf 1085497268139327664) (lf 133054732320846)) (node (lf 1400995) (lf 1695823) (lf 139104597278908) (lf 1400995))) (node (node (lf 25840603750407) (lf 106114751783057) (lf 119311441666201) (lf 126454038577176)) (node (lf 30238650327047) (lf 549471593488007194) (lf 1908841) (lf 133052584837166)) (node (lf 8117288054694580748428) (lf 98530627489893313900199942) (lf 133605831098546) (lf 15436021862)) (node (lf 127004935774343) (lf 5436465169) (lf 8658067521) (lf 127004935774343))))) (node (node (node (node (lf 9518817198302440800262) (lf 1035923583015338118) (lf 132505178595529) (lf 8657969217)) (node (lf 87420906365063) (lf 132503030833297) (lf 14832787659) (lf 138548666662936)) (node (lf 118207768879251) (lf 846779546229620890) (lf 132506789404841) (lf 548918)) (node (lf 1302559) (lf 118210990497927) (lf 112434676543674628493180980) (lf 16912449642))) (node (node (lf 11208351879) (lf 58827831861259) (lf 14295916691) (lf 3350935)) (node (lf 97316511015049) (lf 837768498751226002) (lf 16980353237) (lf 10940039198)) (node (lf 101715094462601) (lf 139100906021021) (lf 139104396091597) (lf 12483117114)) (node (lf 35736342749209) (lf 13490512009) (lf 7986798679) (lf 35736342749209))) (node (node (lf 1138699) (lf 1433647) (lf 14832836821) (lf 3187075)) (node (lf 10403094675) (lf 16443154581) (lf 576512435524665424) (lf 442403)) (node (lf 32437673615371) (lf 1532063) (lf 1974385) (lf 14362001475)) (node (lf 106113677910161) (lf 14027432139) (lf 68727732019293) (lf 106113677910161))) (node (node (lf 95118293082253) (lf 62125695688721) (lf 118761685926086) (lf 138548129792016)) (node (lf 117108525703317) (lf 66524279136281) (lf 4353927054535982366758) (lf 1335416)) (node (lf 86322065875085) (lf 811075) (lf 4501537042520553046066) (lf 14362165334)) (node (lf 1417379) (lf 4058707078566841466894) (lf 1056863) (lf 1417379)))) (node (node (node (lf 1204363) (lf 11879653543) (lf 132505178546321) (lf 3293443)) (node (lf 113811198713999) (lf 132504104607889) (lf 14765670602) (lf 10469425180)) (node (lf 118208171532435) (lf 35738222026781) (lf 131957033337000) (lf 15435874358)) (node (lf 423355409148067854) (lf 127008023044231) (lf 139104664330421) (lf 16241328242))) (node (node (lf 13356032135) (lf 783720904639398026) (lf 16309182611) (lf 3342661)) (node (lf 114910844559501) (lf 3825639475) (lf 16980353181) (lf 105563719991326)) (node (lf 119307280490633) (lf 139101174472877) (lf 138554371571884) (lf 138550948364346)) (node (lf 4362346527) (lf 15638143177) (lf 4722911483303528562776) (lf 4362346527))) (node (node (lf 11476770955) (lf 495422350444281870) (lf 14832803989) (lf 86871082516496)) (node (lf 12013723795) (lf 65424633258023) (lf 576511335744536608) (lf 12885426211)) (node (lf 102814874558611) (lf 576496490458316848) (lf 4722875450107926020144) (lf 16241279043)) (node (lf 106113677861009) (lf 14832771277) (lf 4722929499900524331068) (lf 106113677861009))) (node (node (lf 918828891648401546) (lf 91882494582086001678942224) (lf 118211594469526) (lf 95667712540696)) (node (lf 1237015) (lf 106115288604825) (lf 128108608413863) (lf 105564793733166)) (node (lf 121506572230797) (lf 11953940565911115726914) (lf 134706483716275) (lf 138552827412566)) (node (lf 1482925) (lf 114363102478534) (lf 974959) (lf 1482925)))) (node (node (node (lf 1105927) (lf 11879653513) (lf 1080978823360086160) (lf 3195173)) (node (lf 113811198697607) (lf 1466419) (lf 14094516378) (lf 113260167282716)) (node (lf 963853893275631750) (lf 35738221977629) (lf 61030076801067) (lf 983094)) (node (lf 10671579287) (lf 1646665) (lf 138554908508340) (lf 10671579287))) (node (node (lf 92919001325703) (lf 12684992683) (lf 7852433491) (lf 3318163)) (node (lf 7674566190327676371080) (lf 12685058227) (lf 778327) (lf 10604027934)) (node (lf 7969714099905612644488) (lf 7084401006900703232156) (lf 7584211023) (lf 12885729344)) (node (lf 35736342700049) (lf 1663051) (lf 8389615731) (lf 35736342700049))) (node (node (lf 13624270987) (lf 97318524477583) (lf 4353854988144777773126) (lf 102264245534736)) (node (lf 14161436819) (lf 531454995955236886) (lf 16242204834) (lf 14362632278)) (node (lf 12550643867) (lf 12953559225) (lf 132507057660081) (lf 126457662455886)) (node (lf 319523) (lf 14832738445) (lf 139104127525053) (lf 319523))) (node (node (lf 25840603766799) (lf 106114751783081) (lf 66526426882073) (lf 10201096216)) (node (lf 47832447000599) (lf 549472143847866410) (lf 1044962122311188646) (lf 126455514972206)) (node (lf 121508719730837) (lf 14228750536) (lf 134156727894194) (lf 15435907174)) (node (lf 88859811084653856798556166) (lf 113813011087502) (lf 8658067577) (lf 88859811084653856798556166)))) (node (node (node (lf 10134560903) (lf 15637749897) (lf 14430150867) (lf 3211569)) (node (lf 7600842271574581174406) (lf 102816485367955) (lf 8389369933) (lf 131951865233436)) (node (lf 3246879176145877778452) (lf 103916399665309) (lf 4501501008774590709802) (lf 113262180548666)) (node (lf 1318945) (lf 7047159881) (lf 8121147447) (lf 1318945))) (node (node (lf 110512261177481) (lf 12684992653) (lf 14564368595) (lf 3285391)) (node (lf 7674638256168252833928) (lf 12416622741) (lf 6376054815) (lf 133051511095326)) (node (lf 1269787) (lf 1581243) (lf 7449960495) (lf 133053792796736)) (node (lf 88521357631641) (lf 13893197963) (lf 8255332411) (lf 88521357631641))) (node (node (lf 86321394720907) (lf 1450033) (lf 119311441748167) (lf 9664544784)) (node (lf 86321931657363) (lf 35737953558569) (lf 1892455) (lf 16107462768)) (node (lf 12550627475) (lf 869298094524989600) (lf 132506990543024) (lf 13825409102)) (node (lf 1466531) (lf 61028331806735) (lf 139104060407996) (lf 1466531))) (node (node (lf 43433863667727) (lf 132504104607919) (lf 119311374647496) (lf 10201415704)) (node (lf 47830836371463) (lf 12685107379) (lf 66528037642343) (lf 11677925422)) (node (lf 8117414157133615939732) (lf 118211393167559) (lf 2007157) (lf 138553901154406)) (node (lf 127005338427527) (lf 7583965257) (lf 8658034801) (lf 127005338427527))))) (node (node (node (node (lf 1138823) (lf 1384489) (lf 114912858284177) (lf 1056833)) (node (lf 96216999387271) (lf 106114751733905) (lf 14832787611) (lf 86871887822876)) (node (lf 87421443301511) (lf 1548349) (lf 128108608430249) (lf 13825065014)) (node (lf 423355959239458838) (lf 127008023109831) (lf 139104664576213) (lf 133057014022256))) (node (node (lf 13355835527) (lf 102815948431499) (lf 16309215443) (lf 3195205)) (node (lf 114908697059465) (lf 1089973376486105250) (lf 14832803997) (lf 95668115193886)) (node (lf 119307280507017) (lf 106115557138589) (lf 139104396091565) (lf 131953878499386)) (node (lf 2214846489) (lf 14564335817) (lf 7986798647) (lf 2214846489))) (node (node (lf 1812062219) (lf 61026184060943) (lf 16443449557) (lf 3219847)) (node (lf 12013707411) (lf 9002857885867424759956) (lf 576512435524665376) (lf 1335350)) (node (lf 87421711769747) (lf 1433759) (lf 62129856716849) (lf 15435874371)) (node (lf 88521223381137) (lf 14832738507) (lf 4722929499901061333084) (lf 88521223381137))) (node (node (lf 112710479126669) (lf 35737416605713) (lf 972895731106496662) (lf 85772107743256)) (node (lf 117110136348821) (lf 66524816023577) (lf 4353927053985891008550) (lf 16912769148)) (node (lf 103914386186389) (lf 598083) (lf 4501537042520552914994) (lf 131955757547606)) (node (lf 1482915) (lf 4058707078016750108686) (lf 1007735) (lf 1482915)))) (node (node (node (lf 1335435) (lf 12416524455) (lf 1080978823360118984) (lf 3326211)) (node (lf 113810124955787) (lf 7084346957107568115856) (lf 120960373571738) (lf 102265050841116)) (node (lf 118208171532423) (lf 68723839311931) (lf 61030211084331) (lf 868406)) (node (lf 10805829787) (lf 963883583378350214) (lf 138554908754132) (lf 138554706460786))) (node (node (lf 7305658333200028598407) (lf 837764100167843978) (lf 1089988771796639890) (lf 3211591)) (node (lf 114910844559497) (lf 4094074931) (lf 139103053717661) (lf 10603749406)) (node (lf 119309428007061) (lf 139101174472861) (lf 1135039063399170220) (lf 12885450816)) (node (lf 2214830105) (lf 14564270217) (lf 4722911483303528562744) (lf 2214830105))) (node (node (lf 13624254603) (lf 495422350444249102) (lf 16443416725) (lf 10939924496)) (node (lf 14161207443) (lf 531455546046693414) (lf 1859683) (lf 12886237248)) (node (lf 10537361555) (lf 576496490458316832) (lf 4722875450107657584688) (lf 983107)) (node (lf 864779649745649816) (lf 15906513101) (lf 139104664527069) (lf 864779649745649816))) (node (node (lf 918828892453707914) (lf 106114751783085) (lf 1777753) (lf 10200989720)) (node (lf 17044108140551) (lf 105565532881064) (lf 127558852821190) (lf 11677491246)) (node (lf 103914654638221) (lf 1679561) (lf 134706483585203) (lf 868453)) (node (lf 98967590600866) (lf 936862535504150670) (lf 974943) (lf 98967590600866)))) (node (node (node (lf 4764852231) (lf 15637815465) (lf 1080978823225868432) (lf 3260709)) (node (lf 113811198828687) (lf 63225878470707) (lf 1810525) (lf 117658213859356)) (node (lf 963857191877664902) (lf 68723839311901) (lf 4501501009324950700106) (lf 16912449590)) (node (lf 10671579279) (lf 5436416071) (lf 8121147507) (lf 10671579279))) (node (node (lf 110511187370119) (lf 15906218155) (lf 6241853525) (lf 3178857)) (node (lf 7674638247921714299016) (lf 12148170901) (lf 778319) (lf 126454441230366)) (node (lf 7969822190145161576596) (lf 9298023808194401697964) (lf 7584210991) (lf 126456722931776)) (node (lf 2214797329) (lf 13893214411) (lf 8389615723) (lf 2214797329))) (node (node (lf 13624369291) (lf 11879702671) (lf 4353854988144777773078) (lf 105562780467216)) (node (lf 7748434236364146507923) (lf 1515577) (lf 860261) (lf 15436374118)) (node (lf 10671579283) (lf 12953559217) (lf 132506990739664) (lf 13825294414)) (node (lf 417827) (lf 15906480269) (lf 139104597410012) (lf 417827))) (node (node (lf 43432789811215) (lf 97318524493969) (lf 8120901657) (lf 113259898847256)) (node (lf 47830836371475) (lf 549472143847866394) (lf 127558852591782) (lf 11677810734)) (node (lf 121508719730829) (lf 1630279) (lf 134156727763122) (lf 131956831289446)) (node (lf 88859811120682653817520134) (lf 1712209) (lf 8658067569) (lf 88859811120682653817520134)))) (node (node (node (lf 11208302727) (lf 8560118009301034123400) (lf 133605092925651) (lf 3162419)) (node (lf 79724190736521) (lf 133603213615283) (lf 6241755165) (lf 133051376877596)) (node (lf 84122774184073) (lf 139100906021045) (lf 1941613) (lf 117660227125306)) (node (lf 18144022470681) (lf 14027399367) (lf 7986896999) (lf 18144022470681))) (node (node (lf 110512261243017) (lf 15906349229) (lf 14832804051) (lf 3277173)) (node (lf 3422740499) (lf 16443187381) (lf 6375989279) (lf 10604183582)) (node (lf 17044376608779) (lf 1581231) (lf 7449927759) (lf 12885884992)) (node (lf 88521357631633) (lf 113263389532298) (lf 8255266875) (lf 88521357631633))) (node (node (lf 95117487743115) (lf 35737416622121) (lf 119311441748119) (lf 131951059927056)) (node (lf 117108257235091) (lf 35737953558553) (lf 65427989127207) (lf 16241279011)) (node (lf 12550627467) (lf 581699) (lf 132506722107568) (lf 138552290541646)) (node (lf 1859747) (lf 61028197523471) (lf 1056891) (lf 1859747))) (node (node (lf 87420906365067) (lf 132503030849681) (lf 119311374647448) (lf 131951596797976)) (node (lf 47832447049751) (lf 12685107355) (lf 108807456308923179341512744) (lf 138550143057966)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 68727597867123) (lf 16107044970)) (node (lf 783718705347707014) (lf 7583965201) (lf 1056889) (lf 783718705347707014))))) (node (node (node (node (lf 1204359) (lf 3288670247) (lf 132505178595473) (lf 3162371)) (node (lf 113809185431687) (lf 132504104607913) (lf 14832722075) (lf 10940022812)) (node (lf 118208171548823) (lf 35738222026805) (lf 132506789159081) (lf 14362001462)) (node (lf 423355959239458830) (lf 118211393151111) (lf 139104664576181) (lf 16107110512))) (node (node (lf 11208417415) (lf 102816082649227) (lf 14430134419) (lf 3227973)) (node (lf 114910844559503) (lf 1089970077883973778) (lf 16980353229) (lf 10603642910)) (node (lf 119309428007063) (lf 139101174472885) (lf 139104127393965) (lf 133053390143546)) (node (lf 35736342749201) (lf 15638077641) (lf 7986667575) (lf 35736342749201))) (node (node (lf 9597722763) (lf 61026049777679) (lf 14564368533) (lf 83572547584016)) (node (lf 14161191059) (lf 65424767508519) (lf 576512435524599840) (lf 12482723875)) (node (lf 87421711769739) (lf 105565599940766) (lf 4722875450107926216784) (lf 868419)) (node (lf 106113677893785) (lf 15906480331) (lf 4722929499901061333052) (lf 106113677893785))) (node (node (lf 112711552868493) (lf 35737416572945) (lf 118761685926038) (lf 86871619387416)) (node (lf 954862087250813074) (lf 94300641405253634983526424) (lf 128108608643271) (lf 11677384750)) (node (lf 121506572230805) (lf 630851) (lf 4501537041969656250418) (lf 133055269191766)) (node (lf 1417385) (lf 114912858300615) (lf 1007727) (lf 1417385)))) (node (node (node (lf 1335443) (lf 15637749927) (lf 941365585509941392) (lf 3178773)) (node (lf 113811198697611) (lf 8855301943827497320616) (lf 14765670554) (lf 105563585773596)) (node (lf 711652314142883974) (lf 68723570860077) (lf 67627280851043) (lf 16107044918)) (node (lf 10805829783) (lf 1035941177416278150) (lf 138554908754100) (lf 16912449656))) (node (node (lf 84122371432583) (lf 4094042157) (lf 5973385299) (lf 3342675)) (node (lf 114910844690577) (lf 7852204085) (lf 139103053652125) (lf 113260301500446)) (node (lf 119309428007049) (lf 139100905971869) (lf 7584211051) (lf 113262583201856)) (node (lf 2214830097) (lf 15638012041) (lf 4722911483303528431672) (lf 2214830097))) (node (node (lf 10403045515) (lf 495421800352890894) (lf 9003002018649834406036) (lf 95667175669776)) (node (lf 12013756563) (lf 531455546046693398) (lf 63229100089443) (lf 13825761358)) (node (lf 102814874558603) (lf 576496490458251296) (lf 132507057856721) (lf 16912449603)) (node (lf 864779649745649808) (lf 14027432077) (lf 139104664527037) (lf 864779649745649808))) (node (node (lf 1171471) (lf 97318524526737) (lf 8120901719) (lf 102264782405656)) (node (lf 30238650343447) (lf 1531963) (lf 127558852821158) (lf 113261375242286)) (node (lf 103914386137229) (lf 1745097) (lf 133605898215603) (lf 16241279077)) (node (lf 1368103) (lf 114363102478478) (lf 909407) (lf 1368103)))) (node (node (node (lf 2617434119) (lf 12416524425) (lf 1728595) (lf 3309861)) (node (lf 6420178585566483398790) (lf 92487031301390908245950482) (lf 8389369941) (lf 126454307012636)) (node (lf 963857191810515078) (lf 106115557187741) (lf 4501501009324950700074) (lf 105565599039546)) (node (lf 10671546511) (lf 7047028807) (lf 8121147495) (lf 10671546511))) (node (node (lf 92919001391241) (lf 12685025453) (lf 7852466261) (lf 3211625)) (node (lf 7674638256168252850316) (lf 16443154611) (lf 778271) (lf 10604068894)) (node (lf 7969822190145161576584) (lf 9298010295745849426076) (lf 7449960551) (lf 12885770304)) (node (lf 4362346521) (lf 113813212455051) (lf 8389615675) (lf 4362346521))) (node (node (lf 13624500363) (lf 11745419407) (lf 4353854988144777674774) (lf 113259361976336)) (node (lf 1220629) (lf 35737953558581) (lf 893029) (lf 868387)) (node (lf 10671579275) (lf 12953526449) (lf 132506990739632) (lf 131955220676686)) (node (lf 1368227) (lf 8707854109071898132620) (lf 139104597409980) (lf 1368227))) (node (node (lf 43433863553039) (lf 132503030849705) (lf 119311441764505) (lf 117657945423896)) (node (lf 47832446984211) (lf 549472143847800858) (lf 127008761233574) (lf 131953073193006)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 1099011914909499570) (lf 133056342933606)) (node (lf 127005338443943) (lf 7583965263) (lf 1056893) (lf 127005338443943)))) (node (node (node (lf 13355786375) (lf 1400875) (lf 118211795902611) (lf 3309875)) (node (lf 97316511015053) (lf 133602810945683) (lf 8389369885) (lf 10469965852)) (node (lf 101715094462613) (lf 103916399599773) (lf 68727060930667) (lf 12483076154)) (node (lf 35736342749213) (lf 14564270279) (lf 7986896983) (lf 35736342749213))) (node (node (lf 900812294115631238) (lf 15906218125) (lf 16443416787) (lf 3309941)) (node (lf 3422773267) (lf 12685058197) (lf 6376071249) (lf 138549069316126)) (node (lf 32437673631771) (lf 1581215) (lf 7449927727) (lf 138551351017536)) (node (lf 88521357598865) (lf 7315497035) (lf 2072701) (lf 88521357598865))) (node (node (lf 95118293049483) (lf 35737416622097) (lf 119311441649815) (lf 133050571571216)) (node (lf 99516339626131) (lf 66524816023607) (lf 4353927054535982596166) (lf 16241680498)) (node (lf 6862900449933387776138) (lf 614467) (lf 1990771) (lf 14362124374)) (node (lf 10773348927599370633250) (lf 4058707078566841499718) (lf 1056887) (lf 10773348927599370633250))) (node (node (lf 96216999387275) (lf 106114751766673) (lf 119311374549144) (lf 133051108442136)) (node (lf 47832446984199) (lf 103916399648923) (lf 108807751456828358694338600) (lf 12482723894)) (node (lf 8117414155484147122316) (lf 113812943986823) (lf 68727597867093) (lf 16241279082)) (node (lf 1035923583082487970) (lf 132505178595533) (lf 8658034753) (lf 1035923583082487970))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1baa3c8c42508c5 0x1952134c26304d2 0x9a6134864f04c2 0xfdc29984b507bd) (w 0x14c4299875287bf 0x1e561d283728f27 0x1e5e1f9839d07dd 0x15323ccc59709bd)) (q (w 0x14d4379479b84d2 0x14fc37b479d8eea 0x92a3cec79d0a62 0x97c1a8479f80e6) (w 0x1e8e0f884e48f43 0x1e963c384750cf9 0x16aa3d3c47906e5 0x16ba3d4c4fb0b2e))) (q (q (w 0x12dc26447ab85be 0x14c42f847ad8356 0x1ec616f82cc8f5f 0xfc23d9c20f0a15) (w 0xf0c3ca47b58042 0x423dcc3f10f6f 0xdec1c38373076e 0x100420283728f77)) (q (w 0x1efe1db83728f7b 0x13223e0c37508a5 0x9841a847c387ea 0x1f1e185869a8f8b) (w 0x16ba3e4c37507e1 0x13e42d547cb85aa 0x1f3e08484688f9b 0x1f462cb85990ec1)))) (q (q (q (w 0x1f4e29785370ee9 0x1f443bc85a30ed1 0x1bec2cc86f08fab 0x16642d387128faf) (w 0x1da42cd87068fb3 0x1ee41f947db8fb2 0x165c2cd870a8f73 0x1c4c2d287788fbb)) (q (w 0x13ec3cd47dd8fba 0x1f7e110824a8f37 0x13223f0c6a50d52 0x1f8e38e872908de) (w 0x1f960ed82a10021 0xa5c30886430c39 0xc341a5429783be 0x187615e85928697))) (q (q (w 0x1f9e1ce83a508d1 0xe741c783ff06e5 0x1fae07781888fd3 0xac415147ed834a) (w 0x8cc11a85d68fdf 0x1fc6186834c8467 0x5f23f9c5f70356 0x10ec3db47f5865a)) (q (w 0x1cfc18b872a8fef 0xcb419187168ff3 0xcf435247f98ff2 0x1b4c00847fb867e) (w 0x1b9c04a87048ffb 0x5340a880108fff 0x200e0a986c91003 0x42402c6e50021))))) (q (q (q (q (w 0x1b2400848078d9a 0x20261c283ea8d93 0x1242405c3bb0e5d 0x1e9a406c4a7076a) (w 0x12cc39847a788ee 0x1d4404a86f0901f 0x12cc37848118966 0x1aac25d87309027)) (q (w 0x5540ab8010902b 0x1d6c2cd8704902f 0x206e06481169033 0x207635385a70d61) (w 0x1da2362c6c50021 0x207e398870705be 0x1c4a410c4a706e5 0x2096383882388de))) (q (q (w 0x7b2413c5b30b91 0x1b940f646d38da6 0x1a9c2cd86bc8dcb 0x14d429f84fc9053) (w 0x20ae066848e89fb 0x1c72416c46107e5 0x234403482f8966 0x165439d48318e5e)) (q (w 0x166c39e48338e7a 0x17f435e48358e02 0x20e6291855a906f 0x20ee30285fd0e79) (w 0x20f60fb850309e9 0x3a241fc5fd0e25 0x210615f844b02e6 0xfc41f58053012d)))) (q (q (q (w 0x21161dd848a9087 0x211e35c852f0d6d 0x212635785390d6d 0x212e186830b0d41) (w 0x2136390830b0d2d 0x42427c5410e5d 0x59c07446c18d82 0x420b3c0c30896)) (q (w 0x12dc35846cf8d9e 0x12dc35a48518966 0x1aec26786b690a7 0xad40744855896e) (w 0x216625b86a290af 0x1de242dc4a902f1 0x1fa42ae485d8bfa 0x11dc20f84668fd3))) (q (q (w 0x82c107855c90bf 0x155c1d3850890c3 0x14c43be48638ab6 0x4fc34b48658a6e) (w 0x1e1a433c7210d6a 0x1572434c6010bfa 0x1bda435c3a50756 0x1bd2436c77d0a76)) (q (w 0x21b643685350a5e 0x21be378846f0df5 0x21c620185010761 0x1052296c3cd0a59) (w 0xfc220ac36f06e2 0x88417b48738712 0x1e8243bc31110eb 0x11cc2d748798bc6)))))) (q (q (q (q (q (w 0x21f614a82f490f7 0x12e02580510161 0x21fe28f84fb0a8d 0xbb2440c41b08c9) (w 0xa32441c1e703d6 0xe1c01648858422 0x22263d38464910f 0xdca445c4750b5d)) (q (w 0x8641d8488d8836 0x224612d824a911f 0x224e086810b0021 0x21fa44ac3f507e1) (w 0x93a43fc5ef0bc6 0x1af244bc5ef0442 0x28c09848998afa 0x227622380e89137))) (q (q (w 0x19d244fc3ad007d 0x1cda0e0c72f0382 0x1afa450c78105be 0x97c12548999132) (w 0x181c00148a38bde 0xe741c846078c12 0x229623a84ca8c13 0x172a445c2e31115)) (q (w 0xa41f845cb8a3e 0x22a614a82f2914f 0xb42455c2e305a1 0x18241f748ad85ba) (w 0xa4c167460987e6 0x22c60f782d0915f 0x1a02459c25b06a1 0x7fa45ac2dd05be)))) (q (q (q (w 0x88437d41ff83ae 0xb7c37548b78e52 0x12d43ac48b98dce 0x22f625a87049177) (w 0x1d7245fc4b50eb5 0x7c416848c1896a 0x231617185ae9187 0x93a463c40306e5)) (q (w 0xc442e448c983e2 0x232e2f485e3093e 0x233640782dd0ced 0x155c2ad83a7081d) (w 0x23462598750919f 0x1532469c2df06a1 0x17bc2f183fd04c6 0x12d425b86ae91ab))) (q (q (w 0x23662bd85d491af 0x178c46dc30b0699 0x237e3d3813691bb 0x1aaa470c4b70ccd) (w 0x12dc35348e385be 0x2086251882091cb 0x12d446848e78916 0x216642c801091a3)) (q (w 0x932474c4450b21 0x3bc16748eb83e2 0xb3a477c2e311db 0x7c444b48f1852a) (w 0x158428e88d8912f 0x23ce25b86a491b3 0x23d624a857b0bb1 0x208247bc15b091d))))) (q (q (q (q (w 0x12dc35b48f986f6 0x176c16085d491f7 0x23fe28e851491fb 0x10b2480c4b50d9d) (w 0xa140584903887e 0x241e20183f0920b 0x19622a9c5530a51 0x14042aa4909837e)) (q (w 0x24361fe84ca9217 0x176a487c305069d 0x12d43a949118892 0xb8c25a81c09227) (w 0x20120e0c8bf05be 0x254360491582aa 0x13e42d849178122 0x1bdc12f865c9233))) (q (q (w 0x247612182611237 0x201a48dc2691235 0x122c24880d102ae 0x2486171873c923f) (w 0xc4428e85db0e7d 0x248e17b8519060a 0x11a2492c37d07e1 0x1094249492786f6)) (q (w 0x24ae28f854a9253 0xfba496c38507e5 0xdec1b9492f809e 0x24ce25b86aa9263) (w 0x11aa49ac3110d1d 0xdca49bc0270056 0x1f9c23389398886 0x205c249493b8796)))) (q (q (q (w 0x1b3425b86ab126e 0xac1f6493d901e 0xdec1f5493f8046 0x1cbc04888309283) (w 0x1cbc01583f29063 0x1aac25a84271062 0x250e407893d096e 0xfbc1f983cb1261)) (q (w 0x106c4188943123e 0x12dc39786ab084e 0x247e407893d096a 0x80c498c3451265) (w 0xac40786cd070a 0x24f625a872e8407 0xe7c23342038406 0x25161da83729287))) (q (q (w 0x109c235810b1265 0x1b340088203101e 0x202e25a880a9267 0x11a2499c91f1266) (w 0x203c49b87f78fee 0x24cc0138203123e 0x24cc011820307e2 0x17a44914203927a)) (q (w 0x854284491f8bde 0x1462491c5550ab6 0x11141b949338a3a 0x203c233837b128f) (w 0x17bc2f489329293 0x203a499c7370766 0x17524a5c48908d6 0xef424484871292))))))) (q (q (q (q (q (q (w 0xf1448f494980aa 0x1cdc499894b1292 0x1a3c38b813b0766 0x88449886ea923f) (w 0x247e38b8737123e 0xc4449888750dd5 0x17a4347891f0e7e 0x21d638b87370276)) (q (w 0x205448fc38708d5 0x1b3424481491002 0x1aac25e872e9003 0x1aaa400c1491002) (w 0x24c639784bd02b2 0x56c40a891f100d 0x24c402a848902b2 0x221a400c80110ea))) (q (q (w 0xdcc4038469075a 0x1b3420d84270f76 0x123a3ddc3b50776 0xe7c40ac3730886) (w 0x80c3dd846b08ce 0x12d439783b51002 0x109c4184203901e 0x11ac3ddc4b70d56)) (q (w 0x80c1ec83e9101e 0x20061e2848e8407 0xfca101c2031279 0x109c39786ab1062) (w 0x203c23584b5096e 0x10f41b948318406 0x221e03b824a90eb 0x12441e588751275)))) (q (q (q (w 0x1eec249493186f6 0xe1c40b893107de 0x80c36684b70d56 0x203c41884b50e5e) (w 0x202c046882c8407 0x12dc35586cd1126 0x124c10184b50e5e 0x1aac449880b02ae)) (q (w 0x80e10186cd096e 0x1452270c1f109c1 0x13ec2a446cd91b2 0x80e101880e8a93) (w 0x16ba334c6690021 0x202e2ba87bb8af6 0x203e02f832902ed 0x9320f0c1e10021))) (q (q (w 0x11142ea481784c6 0x20c60f882d2905b 0xce2449c5e306a1 0x1d5219cc5d10582) (w 0x12d437748d9896a 0x24f61cf838c9267 0x119a4a4c3fd0991 0x1e9c3e7494b884a)) (q (w 0x253622485708f9f 0xd324a7c421091e 0x250c23549518bba 0x1b9c03986509287) (w 0x25562f4818492a7 0x222a400c8010925 0x3c40c2488b8b36 0xc3417a49578976))))) (q (q (q (q (w 0x256e2ca85f092b3 0x13d24aec5f70be1 0x17524afc3a7073a 0x1541de4961847a) (w 0x16424b1c48f0916 0xd324b2c2b70ada 0xf4429549678bfe 0x25ae143855692d3)) (q (w 0x16d4297851f0a29 0x7c1d180408a2b 0x25be03a818692db 0x16c24b8c13f0309) (w 0x11aa4b9c4fb08ea 0x8c4214975870a 0x154497497787e2 0x85e10b803e925f))) (q (q (w 0xfc24bcc5970be1 0x3cc22b497b8112 0x1d603a818892fb 0x115a4bfc0e30261) (w 0x6944ab498181fa 0x260e07e818492af 0x1a224c2c4950989 0x127c26249878342)) (q (w 0x18ae315836a9313 0x4c24c5c5b70be1 0x261c262498d805e 0x1ea63d486f6931f) (w 0x1bdc3ce84fb0f31 0x1fec37547998de6 0x264e1fa84c69323 0x137a4cac1a90991)))) (q (q (q (w 0x1ea4379499789f6 0x26662d286e68f53 0x266e231802908cd 0x26761f7802507d5) (w 0xfca4cfc3f50985 0x268648f83870042 0x151a462c4731189 0xe3c23149a387ea)) (q (w 0x17d42f849a59336 0x193c04486a4934f 0xfac4ce83909353 0x26b61fb854a9357) (w 0x122a4d7c46d0985 0x1a924d8c3d1078e 0x6a435249b38356 0x68426349b58c9e))) (q (q (w 0x6840bc8688936f 0x21bc26249b98336 0x189e313836a9377 0x13b4277802b0719) (w 0x26f61c484f6871b 0x1ece27687b309ed 0x1a924dfc02307e1 0x6e44c849c1830a)) (q (w 0x12544d749c38352 0x271e0d084c4938b 0xdaa4e4c9c30c9d 0xadc2c946298c52) (w 0x16aa4e5c5710af2 0x273627d85970bf6 0x273e0d281b71321 0x26a24e8c66b098a)))))) (q (q (q (q (q (w 0x13124d4c1ab0372 0xa2c32749d388da 0x27560d581a90dd6 0x124a4ebc0fd059d) (w 0x1ac0bf49d982ba 0x276e071844e82ff 0x1bf24eec4a30ba9 0x3f437349df8baa)) (q (w 0x278e0d0818493c3 0x1bea4f2c38508c5 0xb741a847a98f52 0x215e062885693cf) (w 0x7f2268c1dd09a1 0x77426941fd83ae 0xa9e0ed82a689a7 0x8b2114c1d90451))) (q (q (w 0x764115422d83b2 0x8060eb820083b3 0xa92115c1db0551 0x76c15142a583b6) (w 0xaa60ed87ee8547 0x245a3f7c3491235 0x13642c14917811a 0x1eb630287ac8b07)) (q (w 0xa6227fc4d509fd 0xd8420c429983aa 0x7d60e981f48833 0xde20e9c1d303e5) (w 0x12dc3f641f386ba 0x1fb6408885086f3 0x217a27ec4d509f9 0xdf443848118206)))) (q (q (q (w 0x21c62fe888a90bf 0x25220e0c1c111ad 0x75414b488b8c02 0x21de2db8876852f) (w 0x115a3cdc5310f35 0x1814262491b8966 0x25662db89589293 0x25ba4f4c4b50991)) (q (w 0x12dc0c2496f897a 0x27b6298854693d7 0x25ca4c0c5a71301 0x11c44be49738bfa) (w 0x27be2d385f092fb 0xa486c6011219 0x1834001460b8c16 0x183630881de8007))) (q (q (w 0x77a308c61303bd 0x185c0ef46138c2a 0xdae312836a83bf 0x184230ac6430c31) (w 0x19141b546118c8a 0x185e320862686d7 0x182a309c63b0c25 0x18cc314460b8c66)) (q (w 0xe31180028c33 0x420ebc1d70021 0x77400841e583ca 0x76e0ed801083bb) (w 0x420f1c1e30021 0x1b5400846238d46 0x189e36f80108c4b 0x42314c6db0021))))) (q (q (q (q (w 0x1b8c00846338d0e 0x190636c80108c77 0x7b2008c64d0021 0x340f640098012) (w 0x3e00781ec801b 0x1fb20f6c43f12c9 0xf342a94643896a 0xd2e2fc834a8aa7)) (q (w 0x260a322c59b0f61 0x17ec3cd464d8976 0x1a8e0d4896e8d0f 0x25ca36ac4bb1301) (w 0x169c4be46d98b2e 0x1b7e41787e28db7 0x1572371c5370be1 0x14ac11c81e70a12))) (q (q (w 0x1ec626885708f37 0x1f8e006800903b5 0x248a3f6c3d10ab5 0xc341a749658a46) (w 0x187e305861e92df 0x25ce35280fd08a9 0x26aa4bec0f308a9 0x10f44a64981876a)) (q (w 0x15cc21f8578929b 0x27c643685f09307 0x1a924f9c5390be1 0x166c37349f5830e) (w 0x157411c852a93ef 0x8f429449f98aaa 0x3d400149fb8bb2 0x1bd207ac18901f6)))) (q (q (q (w 0xe2436040fb93e6 0x27f64bb84f493e7 0x156a4ffc05103b1 0x166c2f84a019166) (w 0x3c00486c09407 0x3f40c44a05801a 0x27864f087fa940f 0x1ba4504c5bd0be1)) (q (w 0x28362da85f09417 0x176c28182370519 0xa3629185550ab6 0x27c2507c30512cd) (w 0x14cc2f84a118b6a 0x151e29985469427 0x1b0250ac43f0bb1 0x15f44e64a1780a6))) (q (q (w 0x286e20b84529433 0x1f2622b806f0f91 0x119c4cd80c90d81 0x287e2dc85f0943b) (w 0x122c24780551439 0x24bc4ce86c0943b 0xcb40bd4a218912 0x55c0aa86c09447)) (q (w 0x289e1868966944b 0x1bcc514c59d0be1 0x27ee4fd85d49457 0x1932516c13b091d) (w 0x15f44ef4a2f8276 0xb042c849df8af6 0x28ce012846a9463 0x28c62ea8a310bb5)))))))) (q (q (q (q (q (q (q (w 0xc9c37581b11291 0x1a242818237140a 0xf2c25785550ab6 0x28d629185d50bae) (w 0x1b9a51bc1ef09dd 0x119a51cc6e9052a 0x12bc1b94a3b820e 0xcb42ed84af895a)) (q (w 0x6840d586890dd6 0x161420e89da947b 0x20b6221882c93b7 0x28c251fc2831409) (w 0x15f42e24a41905a 0xe0428084ec8b8b 0xe841ce85549487 0x156c1d38556948b))) (q (q (w 0x2926145855c948f 0xabe2d882af0b05 0x292e2c2841d0ae1 0x13d2157c2af0b55) (w 0x161c2b94a4d8702 0x294628284f4949f 0x26460d081b11321 0x294e3528149091d)) (q (w 0x128252ac14d0d81 0x15c2250c6170c62 0x13342764617882e 0xc9400646318ac2) (w 0x2966084846a94af 0xf240594a5b8716 0x1bec4fb80fa94bb 0x28762128a1c81f7)))) (q (q (q (w 0x22e251fc503147d 0x16ac2d784f91492 0x9c0fe4a5f8c9e 0x298e0d5834c94c3) (w 0x181a532c20b03f9 0xe0441040438086 0x1be42dc86f494cf 0xadc1514a6981f6)) (q (w 0x524041819894d7 0x1a243278a6d820a 0x273c0d881b90cd6 0x1fec37586a50336) (w 0x13dc1d084ee94df 0x29ce17e85da94e3 0x29ca53ac3f70991 0x123c2458963078e))) (q (q (w 0x1ba42da86fd07b2 0x29de07d86f50b7a 0x1794373834312e5 0x16f4374886f0de2) (w 0x13d24b9c4170dea 0x25cc07d49199232 0x271c352497394ee 0x16f4374886f0686)) (q (w 0x25cc2558689092a 0x3ec37a85b50dfa 0x271e2de86f492e7 0x8d453bc05703b1) (w 0x1bf42da86f494f3 0x4344f586a494f7 0xbfc2ed4a7d8d82 0x11ac1c584d10af2))))) (q (q (q (q (w 0xf1c37e84810212 0x258c2da836d06e2 0x1ba40ad86c10dea 0x123c2458055138e) (w 0xf645348425143a 0x278a4e3c97301f6 0x11e44e849e3827e 0x291253fc49508c6)) (q (w 0xe0426885710b9a 0x11b453f4a81884a 0x29ec4108a8108c6 0x26bc2314a7f884a) (w 0x1bd24d7c3f7092a 0x13ec3cc85470a1e 0x26bc1ba83810de6 0x1bdc1fb8a7b1042))) (q (q (w 0x271c534842514fe 0x3ee4b980fb0df6 0x143e08481030d81 0x151e24880d10859) (w 0x27e23ccc3ab13f1 0x28c24b9c36d0a02 0xef424849af8a46 0x4e406080e8938f)) (q (w 0x127c2634a69826e 0x29fe252837294f7 0xfdc2634a818952 0x2a1601581fc9507) (w 0x28e2543c5230ba9 0xecc3664a398686 0x1b362478491082e 0x2a162778a8509d9)))) (q (q (q (w 0xe36276839f0719 0x105c544ca2d0c99 0x110c1e587949517 0x151e2a3848a8f2b) (w 0x176a546c14d091d 0x26643794a8f8662 0x2a4621585789333 0x27aa549c3a512e5)) (q (w 0xf2c1b94a9581d6 0x283650686f4952f 0x175a54cc0630161 0x140874a9b8a4a) (w 0x2a7e1c284ec953b 0x2a86037891713e9 0x9ae13586110c35 0x186e1c387b508d1))) (q (q (w 0x1ed604380810d81 0x1ed24bec47112f9 0xfbc2a3848b0846 0x1bd42dc86e28a8f) (w 0x186c50b83f09547 0x279421383851012 0x61c09e80f4942f 0x4f609d8aa081eb)) (q (w 0x2742552ca810921 0x1441f749d18f4e 0x1fec5408986954f 0x26a432786eb0a8e) (w 0xfbc1be84c51386 0x151e07d86ef07d6 0x19aa2e2c5b30b89 0x11b423a84690a1e)))))) (q (q (q (q (q (w 0x261e4c786a48a1f 0x7f24c7c0d11441 0x2aa61f88a218046 0xe1427b8aab841e) (w 0x3ec37784d3153e 0x140fe4aad933e 0xe145544aaf8a1e 0x2abc5564aa9841e)) (q (w 0xe1454f84f7041e 0x3ec37784d30df6 0x16e42ca89f0955b 0x83c5104ab18dea) (w 0x13dc55584ec9567 0x27e42be87cc9557 0x37406a47cd8dfa 0x3ec55586ee956b))) (q (q (w 0x1f362ca87cc9557 0x123c0a68155130d 0xdcc21187cd1042 0x2aac1c4837d0d82) (w 0x151c1da83bb1562 0x1be426980fb0dde 0x277c41086fc8a8f 0x13e42a785ab0afa)) (q (w 0x15f441347cd8b2a 0x261e1f3848a904f 0x2ab4437899f0a8d 0x1b8c37945478df6) (w 0x18b61b5862c93bf 0x1bd42dc854713bd 0x151e37c86fb0b2a 0x18c622983750c61)))) (q (q (q (w 0x263a4d9c9b30dd5 0xd0c4d94aab879a 0xf1449c49b38676 0x1bbc3e083f0955b) (w 0x280c3734ab181f6 0x1bec37a886d0b6a 0x284437a4a038dfa 0x2ade21587b49423)) (q (w 0x68434484ab1519 0x1ed4044842b0d4a 0x2aee067848e9573 0x16142108abd8aea) (w 0xed441083730d82 0xfbc1c4837d0776 0xff43278ab907e2 0x1bbc26284c307ea))) (q (q (w 0x151c50186f701f6 0x1ba450486f4957f 0x165c3ce84c51366 0x2afe37d8abf0de6) (w 0x11b443783850f21 0x1bf2560c0fb0dde 0x2b043ce89f7141a 0x27de37d8547157e)) (q (w 0x27dc3c888f91439 0x1bbc55f846d10de 0x155247cc54701f6 0xffc46349f7878e) (w 0x25062018940918f 0x1b8e37a85b50dc5 0x28361b68a351301 0x272a51ac3b51011))))) (q (q (q (q (w 0xdc451a84d1084a 0x274407d86ef0a8e 0x2746236899f08da 0x2afe1b6837108f5) (w 0x1ed2560c3ab08f5 0x15c427383f11576 0x1114221843b0aea 0x2aec549847a9577)) (q (w 0x2afc4fc89c30c9e 0x1bac52489c89527 0xe7c1d583f11352 0x111421d87b09577) (w 0x274c5498abb08f6 0x23e42a380fb0dde 0x1ec6236899f13a2 0x279450b841d118d))) (q (q (w 0x1bcc2cb86e293a3 0x274607d86ef13a2 0x1bf23cdc3c70f35 0xacc15149d193a2) (w 0x53411f89b8942f 0xf1c06d852b1502 0xa2c0d0855b0d12 0x1ed404486eb0d4a)) (q (w 0x26e61f883eb1352 0x115e1ba89e108ad 0x27e252fc9c314bd 0x15ec2b884e713ee) (w 0x1bac4d483ef14be 0x26e41ba8a1b08ae 0x270c4e7864f0cd6 0x1bc407d86ef098a)))) (q (q (q (w 0x248a22bc86f0fae 0x115c4d5879b8f36 0x25aa22bc0fb0dde 0x267c22b49ab8a06) (w 0x15ec2ba445790de 0x27843e48188933f 0x27444dd47c98ff6 0x272c55b83f09373)) (q (w 0x217c4fc84d10742 0x273c327866b0072 0x100c1b7836d1386 0x1ec44e884571372) (w 0x3ec37788f90a8e 0x143c26244578df6 0x143e1f883eb00a6 0xdca3d8c0fb0dde))) (q (q (w 0x248c29184d11496 0x1bbc3d889b9870a 0x17623d8c99301f6 0x1ec44dd4993895a) (w 0x10a4081846a8f63 0x101c4dc83f10f6a 0x274655c83f09373 0x161c51f49f7880e)) (q (w 0x28342aa855b1246 0x248e43784070a46 0x281434482b31325 0x157429282891322) (w 0x15d42b884e70aaa 0x286c2b884d10b0a 0xdd449183730b0a 0x26e4378886f13ee))))))) (q (q (q (q (q (q (w 0x193c37384070b36 0x1ec44e789c30cd6 0x143a3d8c0fb0dde 0x1bbc3d8840306f6) (w 0xa7c2ba450f81f6 0x8c50286c10b0e 0x155427a852510c2 0x143c4dd49238a02)) (q (w 0x264e20189d08a1f 0x26a42c386171561 0x134414486eb140a 0x21bc3f48a490a4a) (w 0xe841bf8a450de2 0x166c42f899306f6 0x19ac32786e70072 0x143c4e78abb1386))) (q (q (w 0x115c3d8836f0806 0x3ec37788f90df6 0xf1443a44578a8e 0x15dc17f848e8a1f) (w 0x151e2c284210bb2 0x2aa22bbc59f13e1 0x2a7c27b84f91346 0x16cc5144617870a)) (q (w 0x165437d47b190da 0x137c27c89f88fd3 0xfc41f78375076a 0x13dc2818aae89bf) (w 0x225242fc385153e 0x1bca43ac06f06ea 0x21b43d8851f0c2e 0x3ec37786f509a6)))) (q (q (q (w 0x185e37e86f70df2 0x16cc30b85770de1 0x16aa30bc6fd0df2 0x2a7c27c86fb0afa) (w 0x1bf42d989df0fd2 0x1bbc37887e90dea 0x217c37d47b181f6 0x1bc43f487b113be)) (q (w 0x1bf42d980fb0dde 0x295424747b18dea 0x18c41c48417108a 0x167c2d584f909da) (w 0x1fa6211848e8c63 0x127c34484950c61 0x15f407d86ef0b66 0x134c3d886fb08ae))) (q (q (w 0x277c37c86170dfa 0x1ec42cf86f50b66 0x1be430b86fd09a6 0x134c3d8845110de) (w 0x247a30bc6f90c2e 0x53435286c1152a 0x2114247813b0292 0x127c3448495084a)) (q (w 0x1bf430b80fb0dde 0x1ec63eb863188ae 0x13d23ebc42b1519 0xe242018501137e) (w 0xed421086c106e6 0x217e248848f0776 0xe2409d8aa107e1 0x284442f81510d82))))) (q (q (q (q (w 0x1a2430b87d70f62 0x115c24a86fd093e 0x1ec63e180fb0dde 0x1ec437985a30dc5) (w 0x21bc37e86310de2 0x3344f246318c62 0x13d2371c38508d2 0x3244ba47b18416)) (q (w 0xeac3d948f981a2 0xdc44d7499389da 0x26be49b81fc9347 0xed4406813d07e5) (w 0x26bc20d842706e6 0x2aa410783a7070a 0xe142698a9f09ee 0x4f607d86ef0c62))) (q (q (w 0x1bc437a85b90aed 0x27d22bbc6f9027a 0x123c09d806f032a 0x26e622b8495082e) (w 0x14044dc87cd07e1 0x134c37d86f909da 0x15de07d86ef0aee 0x1bc42cf87c9068d)) (q (w 0x122c1f386f9027a 0xe24360815b144a 0x105c24788450aee 0x115c07d86ef092a) (w 0x61c0aa86a48aef 0x1a96037813b1542 0x134c27b8ab309d9 0x1f0407d86ef07e2)))) (q (q (q (w 0x1be409e86f10b3e 0x4f443787c30aee 0x15de1e68372827b 0x4f4379859d1545) (w 0x18fc157413d8df2 0x15ec3d442af8c32 0x1ece2b487b28f53 0x25d447c80eb14f9)) (q (w 0x3ac4e047c18276 0xdec360846b021a 0x292c2bc8481019e 0x4ec3d387c109a2) (w 0x122c422848f076a 0x115c24a8a1d084a 0x3ec3778631027a 0x203455589b08f83))) (q (q (w 0x17542ec823d0a52 0x20344c7848a8f93 0x1a9424747cd876a 0x222c32787b50856) (w 0x1f341b9837d07e2 0x4f43188457092a 0x16143e180fb0dde 0x115c24a86f70f92)) (q (w 0x3ec377813d0c62 0xbf40678a168d4b 0x1f0e24785750def 0xdcc42f8403131d) (w 0x148c3e184210856 0x248a3e1c5d50bb2 0xfc427683bb0ad2 0xdcc1be850107d6)))))) (q (q (q (q (q (w 0x161446385850f9a 0x115c24a86a50f86 0x4f407d86ef0c62 0x282a352c7c110de) (w 0x176437a857305f6 0x14dc2688457092a 0x168c318813d0dea 0x1a9437987c10de2)) (q (w 0xcec45c85ae827b 0x14dc2f885bd0dd2 0x1f0437885a30dea 0x1bec2bd86a50de6) (w 0xdfc1f8413d827a 0x1ba42de82f48c63 0x14a4406813b05fe 0x15cc182823d0526))) (q (q (w 0x3ec37785d50bb2 0x4f217fc7a90dea 0x2a3209ec7c110de 0x27ca352c3730846) (w 0x1bce1f783f10776 0x1ea63da89171369 0x2e421089d514a5 0x1b041bf801f06e6)) (q (w 0xfbc1f883bb076a 0x193c0cd8a03080e 0x185c3eb87a91386 0x1a2407d86ef092a) (w 0x4f422b86fd093e 0x176419885288c2f 0x10141b985850baa 0x1a94379464f8802)))) (q (q (q (w 0x28ac352c3f106fa 0x1f3437a886d0b72 0x3ec3778457092a 0x8fc29446fd8c2e) (w 0x1fec1968a3d0302 0x19ac1b980e30336 0xeec36047a9939e 0x66453784910202)) (q (w 0x1bac1a381ab0292 0x1bf420084050f52 0x273c33589b30336 0x125430b80fb0dde) (w 0x288a37ec13d08ae 0x1ed4375814d01b6 0x125437e86eb9352 0x19ac30b819b08ae))) (q (q (w 0x3ec377813d139e 0x1bcc26882fe8dfb 0x1be43eb8ab90c9e 0x3ec37784c10dfa) (w 0x4f430b89910d12 0x277a17fc457092a 0x3ec37786f50d4a 0x19ac0cd86ea8983)) (q (w 0x193e4c88689139e 0x193c35289990981 0x1ba43e686f50b7a 0x1bbc17f89b3080e) (w 0x185c4c8868901f6 0x272422b8495027a 0xc940bb40fb827a 0x10941bd8462827b))))) (q (q (q (q (w 0x115e2fe86fa85ff 0x175a260c5870bb1 0x115c07d46178b0e 0xdcc1e8855481f7) (w 0x193e07582ce88af 0x1a261d582150a15 0x75a352c3c900d5 0x1242374c027019a)) (q (w 0x14e438246eb930a 0xe143ee46f38e1a 0x51436246f58fb6 0x1bf62ba87108df7) (w 0x124a3d4c49f1291 0x1ed6213846b07d2 0x19b23e0c2e50e25 0x1c4c4128475020e))) (q (q (w 0x1f2624483f28f87 0x1ee23e6c91f070e 0x247c1c384690876 0x217e297892a8ff7) (w 0x1bf237dc1470df5 0x1bfa37ec57b0afa 0x16d42e5486f8b6e 0x22e603d81868b97)) (q (w 0x50c00149238e0a 0x102441c40038282 0x3c00686c49073 0x252629c870c9257) (w 0x1b9c385825109e9 0x1c34435853b0a6e 0x222a4c2c39f0756 0x22c35386510352)))) (q (q (q (w 0x1b9c38285ef0ffe 0x1c3c38283f10a6a 0xe941cf846d130a 0x94c53247ff9292) (w 0x10ec55e49498046 0x25d24c2c443088a 0x120423d81030852 0x95c27b498f930a)) (q (w 0x1c1429d86e707e2 0x1c3429b870b0a72 0x9542ad499189a6 0x26141b983c71333) (w 0x14c04986c51322 0x1b9c3ff83eb07e2 0x1c14297870f0a76 0x24aa4c8c70d0a72))) (q (q (w 0x10ec2b849a98012 0x1bc0c349b3888a 0x26e61a286a6936b 0xd1438087ad0d4d) (w 0x73c09849bb867a 0x17842368994937f 0x101c32883f50bde 0x1c144c8852f0e1e)) (q (w 0x1b9c4dc870d0a72 0xfca4c8c70d0a76 0x11b44dd4995811e 0x26e604783ef07ea) (w 0x26e24ddc2b30bb1 0x14ec38649b98776 0x171a4dcc9b90dce 0x262438a450d8a1a))))))))) (q (q (q (q (q (q (q (q (w 0x13ac2a882589313 0xfc15c81309383 0x9ec13e892b039e 0x8b44e0855d04ee) (w 0x262441685d90a4a 0x1a2c4ab81a10cda 0x5540a6881b0d4e 0x1784236848f0276)) (q (w 0x1c3c29d86e70bde 0x1b141c287070a5e 0x1c3429b870b0712 0x26441f383e91372) (w 0xdcc21d8445088e 0x10ec47b87ff076a 0x1b143ff83b506e6 0x1c3429b870b0712))) (q (q (w 0x122a416c9b91322 0x20b4495c49101a2 0x14dc38583890d8a 0x20b64dc89910e1a) (w 0x1ffc416844308f5 0x1c3429b870b070a 0xcbc2ec47ff9322 0x1ffe3ff86f2905b)) (q (w 0x27a204ac09507e1 0xdbc23f498987f2 0x18142f8447d88fa 0x2dc109896c88ff) (w 0xc944d449918166 0x30c0c049b98652 0x8e42ed40c382fa 0x83c10049c1846e)))) (q (q (q (w 0x21c04086c48403 0x1b143f28a909387 0x273e11b855a9393 0x1aa4e8c5f70989) (w 0x27560bc817b0476 0x277e064892f0d89 0x27a617482eb1351 0x20344f8c37d06e5)) (q (w 0x1af444c887093e7 0x27d447f8a4093eb 0x17a42f7855f099e 0x238447d84870766) (w 0x214446b83b50f4e 0x15ec43848ff896e 0x134447f86bb0ae2 0x238435e848909b6))) (q (q (w 0x214446b83b50f4e 0x24dc48c48ff896e 0x1ad447c838510b2 0x1af447082e311fe) (w 0xed41dd84890f4e 0x235c42885ed0bc6 0x1ae247fc46d096e 0xdcc27c83ff11aa)) (q (w 0x1f9c27a864b11e6 0x8c04380930836 0x13c42c89a10042 0x23e4404838507e6) (w 0x235625b88d710a2 0x98c12681f111c9 0x192c47983ff0d72 0x1bc043809306e6))))) (q (q (q (q (w 0x17bc4ce83f30fce 0x247c20d88d510a6 0x214446b84b7070e 0x24de0d786849233) (w 0x26743ca89190921 0x235c428838708d2 0x27d604b83ee9233 0x261e235893b130d)) (q (w 0x1aa418885cb11f5 0x1afc342885902ba 0x208454080c91336 0x122c24984950886) (w 0x106c4c386b90bc6 0x261e42888d706e6 0x123c4fbc8ff11c9 0x261c1f384630f2a))) (q (q (w 0x21441b9841b11ae 0x235c2008405080e 0x27e60648858930f 0x12fc4f64a03891a) (w 0x13ec2f18899139a 0x88428b44bf8d7a 0x235c04083ee939b 0x21c1f649ed930e)) (q (w 0x21dc47d4a05870e 0x56c0a686a90d0a 0x23cc35f84930276 0xfbc1bd808b11ce) (w 0x261c46b842707d6 0x27b442c487790a2 0x235c4288a0510ee 0x21c1f84877930e)))) (q (q (q (w 0x27dc23349ed870e 0x27b442c84270192 0x21dc1dd8851130e 0x20842474a0591ae) (w 0x17b42f784de9417 0xdcc4a7885509bf 0xe1442984d1076a 0xfc41bd8a051416)) (q (w 0x261c4f68859084e 0x214446b88770776 0x28361da8814940b 0x7f42ba81e90b25) (w 0x284627684f509a6 0x118c06487991419 0x28141f4846b076a 0x261c4f68859084e))) (q (q (w 0x235c43b83bb10a2 0x7642e98302941b 0xa2c1418555068e 0x282c247886b0756) (w 0x11ac06480cb141a 0x28141f4808b08c6 0x21444f68859084e 0x235c43b83bb130e)) (q (w 0x28360f7824c940b 0x286e4c984cd0a35 0x88450d889710a5 0x1f14101833b0d52) (w 0xfc4037808b11e6 0x261c2f485ef0bc6 0x281435c88fb0766 0x235c43b885108c6)))))) (q (q (q (q (q (w 0x123c2558685035a 0x118c35e88ff05c6 0x2384472887710a2 0x235c1bd846308f2) (w 0x17bc366489790a2 0x2162366c5e90bda 0x225c2138a1b93da 0x235c1dd898710a2)) (q (w 0x27dc231489790ee 0x21544cb49f790a2 0x17bc26d84d11496 0x1ad24cbc8510bda) (w 0xdd435e8997070a 0x208420d848f13ee 0xed4428889706e6 0x281435c88d710ee))) (q (q (w 0x15e425f86ba912f 0x109c35f851f019e 0x253c42a8514897f 0x134442c8373097e) (w 0xe141c3837b10a6 0xeec1da83b310a2 0x1ae444b86bf11ae 0x145643b88fb140a)) (q (w 0x1af450c85790d75 0x118c235846d0196 0x253c4e5451f884e 0x11d450c86bb084a) (w 0x286a50cc6bf0d7a 0x214426d84d10a3e 0x21dc46b83bb130e 0x225c35f8a050d72)))) (q (q (q (w 0xeac508451f8a2a 0x264c2698985131e 0x109c371846b0196 0x27b41f888590116) (w 0x214a4c2c8d710a2 0x225c28a89850a3e 0x261c43b83bb140a 0xff443f451591ae)) (q (w 0x118c3cc879a8a3f 0x1e6646b83eb10a2 0x235c42889a11405 0x214c4fb848e90a7) (w 0x147c35c87990f2a 0x23ec35f85150c96 0x118c35e846b09b6 0x13c246451f90a2))) (q (q (w 0xeec1f583f30f2a 0x118c46b851f0f33 0x1e54429451f90a2 0x147c1da83eb0f32) (w 0x235c428846308d6 0x214e44c88ca8a3f 0xc442e589990d71 0x1afc2f1815b0d52)) (q (w 0x1a1449d849511f6 0x235c28f837b1502 0x25c1e8849310a2 0x24ec22183ef06e6) (w 0xdec28a845f0916 0x214428f838710b2 0x324249409791ae 0xe1c42c809708ce))))) (q (q (q (q (w 0x25e42888d70a3e 0x2a0434288530d7d 0x1aec42888d706f6 0xf2c3548373129a) (w 0x1344249892f02ba 0x235c28f837b09b6 0x132a429c09710a2 0x214c42244cb88da)) (q (w 0x1ae204bc8d7012e 0x253442a84df1432 0xf9c26d84d1090e 0xdcc40888e107d2) (w 0xeec42c837b076a 0x214428f8387012e 0x1e6c35c43e991ae 0x23ec1f4848f097e))) (q (q (w 0xdec1f384db09a2 0xe1c04b83bb10b2 0x25e46b88510a3e 0x17a42f688990ac1) (w 0x109442a86bb082e 0x246204bc851012e 0x1a1c35e43e78042 0x98c3f0833b07ea)) (q (w 0x20341b984030d72 0x2164047804f11e6 0xfac1f9806f07ce 0x145432588d70bde) (w 0x214420d842711f6 0xf3451843e9812e 0x20841b98491125e 0xfa41c3837b10b2)))) (q (q (q (w 0x1094213809711ae 0x23ea1f4c8510836 0x109442a86bb0d9a 0xfa42418489012e) (w 0x27e423343e990a2 0x123c4fb88ff070e 0x235c42888450916 0xfc40108842897f)) (q (w 0x137e1bd84031286 0x137c41084bf11c9 0x25c28a88d710a2 0x1af226fc24307d2) (w 0xdd41bd8373132e 0x122c24783b513ee 0xfa404b88d710a2 0x6bc265451f8d72))) (q (q (w 0x12ac1bd868508c6 0xff428f84951042 0x21442f184df0d72 0x25c28a864b11ae) (w 0x21ac35c44cb87d2 0x11b43dc8255121a 0x2084251837b08c6 0x80c25f81b9092a)) (q (w 0x132c479833d11ca 0x235c428809707d2 0x25da04bc5150c96 0xeac3dc84f504ae) (w 0x12fc41084a30f2a 0xe1428a89e511ca 0x214446b80970d6a 0xdcc521899284ab))))))) (q (q (q (q (q (q (w 0x1ad41c283b509a6 0x106c21288d7012e 0x1e5424843e990a2 0x21441f4880911aa) (w 0x95404b86b511ae 0x12fe40b86b887d3 0x257c4a088f303de 0x203442c8373011e)) (q (w 0xfcc46a83e700de 0x145432585ef1012 0x235c04b86b5070a 0x214412a841b084e) (w 0xdcc3748a7087cf 0xf9c1da83bb09a6 0x109420d83e908d2 0x25c35a838504aa))) (q (q (w 0x11a212ac85111ae 0x16aa1f3c4630dd2 0xf9c23686bd1132 0x134c27684f709f2) (w 0xe142f685e30d76 0x95442880970d6a 0x13d212ac8d70776 0xdcc17183ab1162)) (q (w 0x1af4470844311ca 0x27dc3d3848f01d6 0x954212879112ea 0x1ad41c285ed076a) (w 0x95642888d7012e 0x1e5442c84270919 0xfcc40483e70046 0x235446b8851070a)))) (q (q (q (w 0xfa604b86b504aa 0xfa4265c4d309ed 0x235449488d7070a 0x214412a80970d6a) (w 0x235449484ca87d3 0x1ad4428838504aa 0x12fa265c8d7012e 0x12441e583731282)) (q (w 0xe141f9806f1012 0x235428a864b0bde 0xfcc1f4808f11e6 0x1ad4428838504aa) (w 0x132c0f788d7012e 0x106c3cc89e484ab 0x1ad41c283e904aa 0x25e46b8851012e))) (q (q (w 0x146a12ac8b109ed 0x9c443143e98442 0x12dc04b44bf83ce 0x103e1e1840e812f) (w 0x132e2f182dd0699 0xb7416744df8616 0x147e06581da8a2b 0x124c248843d152d)) (q (w 0x15e453585708ac3 0x1b363fb83f08d0f 0x15e23cdc8ad0405 0xadc2bc47e1884a) (w 0x15e23fbc4250ae2 0x214621287f70546 0x240228ac5ed0a29 0x214e04b815702aa))))) (q (q (q (q (w 0x25a40ac8011029 0x83c0fe4855868a 0x25a42cc4ed09ee 0x17b41684863867e) (w 0x21fe2f1834e90ef 0x205623389431029 0xe0442c4897884e 0x232e0ca80969163)) (q (w 0x92c46ac22111b1 0x17bc041865704be 0x80c42a86ef00de 0x25c1a1871b067e) (w 0x235445148d7896a 0x109c367807d0cae 0x1bbc259875100de 0x1c6c19f820310aa))) (q (q (w 0x235c25a80970686 0x12cc25a8751102a 0x228e04b81971196 0x232e33b810b0cd1) (w 0x4246ac38509ed 0x224046891710f2 0x25a43cc0970122 0xb7c31d48d7832e)) (q (w 0x440dc887911b3 0x25c04680910112 0x238619f820290f3 0x24404686c510f2) (w 0xd4243cc0971146 0x1f7c3b148e5903e 0xfaa479c25f0bde 0x23ee1b683b50ac2)))) (q (q (q (w 0x190c32c88f3105d 0xcfc1a182030f6a 0x1bc259887902aa 0x235c04b88a30112) (w 0x23640d888dc8c87 0x21e636286c90c66 0x6c446e82df117d 0x1f3445e871b0d26)) (q (w 0x5241a184b510f2 0xcfc101819902ae 0x207a3e6c0970c86 0x237404b84b3067e) (w 0x1f3441786950362 0xcfc1a181490406 0x190c25980970332 0xd0c26f882e8f9b))) (q (q (w 0x25c47081ad012e 0x25c19f88cc90f3 0x7c443b48a38966 0x22fe378895f0ec2) (w 0x11040bd83050995 0x22fc5408373091e 0xfc447d8203036e 0x21e434a8149067e)) (q (w 0x9c01486771146 0x3ac3218097020a 0x21e6259885511a2 0xfcc1f7839d0ac1) (w 0x22fe1dd81571147 0x22fc3fe88790e0d 0x190c259809711a2 0xcfc3cd47fd8f9a)))))) (q (q (q (q (q (w 0x189436281f10bda 0x22fc0eb81dd09ee 0x137c54086328f37 0x80c364848f036e) (w 0x118419f83430326 0x232c075879b06f6 0x22fc36284b3020e 0x43445f86c1021a)) (q (w 0x7c427a89128d83 0xdcc1d5887703de 0x118c24788010886 0x43442986ef01d6) (w 0x19d419f820305ba 0x1b0445e8107096a 0x25c3fe88550c86 0x12ac0be46ef8f9a))) (q (q (w 0x21de1c083728f37 0x200437784d10892 0x10944288575091e 0x145414982951176) (w 0xcfc1a182030e36 0x1b0442988bd0cea 0x3ac3fe8107021a 0x12d442a80970f9a)) (q (w 0x12ac3b545158c86 0x137c2658695061a 0x1c1c33b848f036e 0x4040668203105e) (w 0x66419f83430216 0x25c321851502aa 0xe1442c44cb8966 0x70e0e1820289bf)))) (q (q (q (w 0x1456265818d012d 0x190e265818f012d 0x1b061f7893107e5 0x7ce1ae862d03e5) (w 0x132a316c26113cd 0x1b344ba418f831e 0x1ee2366c385125a 0x13d222dc43b08b6)) (q (w 0x249c1b946ef870a 0x1f3640a841b08b6 0x190c3e683b50d81 0x1f9c2b045158a2a) (w 0x16411882288c87 0xdcc1e883d30ab6 0xd0c265818d10aa 0xe8423446c1812e))) (q (q (w 0x70444947cd8756 0x1b043e6855d04b6 0xcfc10188bd0336 0x190c249841b0922) (w 0x145404b84cb031a 0x19d412d89e68d83 0xe0c3e687cf0aba 0x96c4b747fd86da)) (q (w 0xdcc46083d10ab6 0x1b0448087fd1042 0x178c25a871b0eae 0x80c45e83430336) (w 0x124c20d8491067e 0x25c265818d0c86 0xee436746438a2a 0x13dc521838b06e6))))) (q (q (q (q (w 0x24cc0f781f11226 0x70416646c190aa 0x17b42b384cd0d82 0x1a4a0e0c4cb0bd2) (w 0xb3618586750376 0x1c6c3ab82950381 0x22f41a18643096a 0x109445d841b082e)) (q (w 0x25c265818d102a 0xb341a741c18a2a 0x1c6c130819b0c5a 0x22f41a185e3096a) (w 0xcfc10181c10996 0x215428a8933012e 0xb360aa88968383 0x25c0c780970382))) (q (q (w 0x8c01284f6831f 0x25c0c8818e8383 0x2154409418f8996 0x12ac2484515831e) (w 0x10f424845ed8292 0x25a321c9d9085a 0x70c32c46c18686 0x21fa0e1c26304c2)) (q (w 0x1ff610184cb0336 0x6ec33b862d0e0d 0x80c3fe830b0d2a 0x70c360882f10c6) (w 0x66c04b85e30966 0x70e28a818f0996 0x70c0c784b30ec9 0x1494063817e8387)))) (q (q (q (w 0x176424785db1206 0x1dac34a81bd0956 0x22a4182830d0616 0x39c0bf46c18ece) (w 0x1f5c21f85870a4a 0x12ac2ec848f0bb6 0xc2c34a81bb037a 0x2424466417f860a)) (q (w 0x178c1a7834d04be 0x80c28a84cb0336 0x63c04b8707067e 0x1ff61bf89068bc7) (w 0x178c186817f0ed5 0xeec3b182210d82 0x17a438388a3076a 0x64446881c30a2a))) (q (q (w 0xd0c417833f0406 0x63c04b84cb031a 0xdcc2108a0a812f 0x128c50a8a0a82ff) (w 0x12cc04b418f86de 0x64607988aa812f 0xe420e1c25f069d 0xb7c1a54203873e)) (q (w 0xe462fa898a8697 0x132e03b807b0c95 0x132c35780730cad 0x145603d81888997) (w 0x11522f1c60114e9 0x19522f4c0fd0b4e 0x25f2360c6ab0352 0x4fc34948138b4e)))))))) (q (q (q (q (q (q (q (w 0x1a6a417c71b0d5e 0x214e39286b9027e 0x215600680090c4d 0x3c00680090d91) (w 0x24006862290c7 0xf342954879801e 0x164243fc5570aba 0xd409948939222)) (q (w 0x163e449858e912f 0xef2033c0670175 0x1762449c4931002 0xddc38248a983da) (w 0x2e41e7806c9157 0x227409848bb8162 0x414019889d826e 0x22fe1e88528917b))) (q (q (w 0x1762460c4cd0a2d 0x43a45fc5d7117e 0x1242466c4671336 0x14d42a648d182a2) (w 0x10441b6841291af 0x13b41ce88608823 0x4ca209c50709de 0x23760e588d98072)) (q (w 0x2386106820b06b5 0x176a479c60506a1 0x14944e748fb9042 0x57e02a815e91ff) (w 0xdca480c6050699 0x54c24749078816 0x114e04b84529213 0x1afa486c5350be1)))) (q (q (q (w 0x1e3a488c6a90b6e 0x19ba489c5f70bfa 0x142a48bc72908e6 0x11c43404919874e) (w 0x11d433b492788de 0x2692498c9270ed2 0x1aa499c4630742 0x6042ed804907aa)) (q (w 0xa0443c497d82f6 0x32c5354985850e 0x26cc20e84670ae2 0x170c2f849879306) (w 0x12d4300854b0986 0x40fa45c387ee 0x18d431b861506d6 0x626a820909fe))) (q (q (w 0x7d60d581b90c95 0x19405487a70271 0x170e29a85c28c6b 0x12ac4c5c5871059) (w 0x1c542f885bb0e22 0x5ea2e1c5350b86 0xe7c0148aad1036 0x170c38283f107de)) (q (w 0x20fc19f833b0dfe 0x1c1c23687d9012e 0x1b9c4d481390262 0x2ac05486350e1e) (w 0xa2c13c8285013e 0x206a2e1c06304b6 0xeb409880b30042 0x226c1f7463588f6))))) (q (q (q (q (w 0x1e9c4f683c513be 0x1e5422186350f2a 0xd6c2e181770302 0x2b44ef4635867e) (w 0x18d409a81390036 0x18d61ad85c302ee 0x226e14382811351 0x2cc38283c907dd)) (q (w 0x1b9c037807b12a6 0xa144b683f0931f 0x1ec4a9898f0e0a 0xcf4373835900de) (w 0x1c124b6c33f0d4e 0x1b24c7c70f07ee 0x180446b4997809a 0x2686110870c9333))) (q (q (w 0x14d44a989cf8496 0xa144d449d98dce 0x96c4ec49df84fe 0x1bfc4ef889b0e1e) (w 0xcf419f86a70676 0x276600d803e9137 0x2b609c8135015a 0xc444f3c13f05e9)) (q (w 0x69445249f78b6e 0x2294056866c914b 0xfd424a836f0896 0x38409c40ad8f2a) (w 0x3c43f3870693f3 0x1ec3824a0381d6 0x27e4452866c940b 0x2b41b984b10752)))) (q (q (q (w 0x226c0f4871306ae 0x12541ac833f0d4e 0xf2c3ca83f5107e 0x12c6255868a815b) (w 0x4dc33648a5827e 0x280e1d480eb1406 0x68433689f90d15 0xea45018185034a)) (q (w 0x26dc3454a03812e 0x2b44528a03095e 0x1bfc1ab83f50f2a 0x1a9c04b889b0676) (w 0x20fc24a8359067e 0x1c1428783ee815b 0x3ac037807b08ce 0x19420c2c185030e))) (q (q (w 0x2a0c1fc870f0516 0x614412450f898e 0x25c19e86e7098a 0x20fc24a833f0d4e) (w 0x15ec1624185815a 0xbd42e480d70526 0x35e2db831102c2 0x125404b89d30309)) (q (w 0x3344e14161907e 0xfc423184691086 0x2094382837b0c36 0xcf4262850f08da) (w 0x20fc24a833f012e 0x5860b080ad815a 0x4fc34580ad1501 0x1a9c19d86ff02c2)))))) (q (q (q (q (q (w 0xfdc4e240ad867e 0x4d4075818a82c3 0x5dc03d813b02c2 0x1c3c31a85c30e0a) (w 0x19b4345828b01c2 0x6a40d281a10ca2 0xd541ab883f015a 0x25c44d833d0dce)) (q (w 0x2b61ac833f0d4e 0x60409a85c313b1 0x5860f480e113f2 0xcfc19e899d13e9) (w 0x6040728944830b 0x1c1449781850d4a 0xcfc35386510d46 0x61a0c2c13b03d6))) (q (q (w 0x694072837312da 0x25c44d866d0276 0x113a287c33f0d4e 0x1f6c388841d0b12) (w 0x20b22c4c7130b2a 0x24342db87150b16 0x60403283730b12 0x614145870f0a1e)) (q (w 0xcec37f833d0dce 0x25c44d8161107e 0xd64056835706aa 0xdcc1e4849082c3) (w 0x5840bd817d01ca 0xd64056889b06aa 0x111c070848081cb 0x76c4f6896282c3)))) (q (q (q (w 0x111421d82c5019e 0x124032847d0902 0x5ec0c081850b86 0xd541ab80e502c2) (w 0x3961ac80ad1136 0x1c5406bc49f01ad 0xd541ab82c30bb2 0x1bfc09f883f1136)) (q (w 0xcfc35381a10676 0x4fc06b4161815a 0x14ec2f840d78342 0x16542dd870d030b) (w 0x1c542ec85870e22 0xd5c072868b01ae 0x1bfc19e86e706aa 0x25c44d87130676))) (q (q (w 0x2b441f833f0d4e 0x254c145852881cb 0xdb40f5833d030e 0x176c0d0813f01ca) (w 0x226c41f80d70e2a 0xd5c19f86a7012e 0xcec37f8355015a 0xdec4ab870681af)) (q (w 0x69449182c387e2 0x1ac04f85c30cda 0x5ec0c0813b0092 0xd541ab80d70d16) (w 0x226c0f5833d0dce 0x2b419f86a7012e 0x35e072836d06b2 0x22e438289b50585))))) (q (q (q (q (w 0x694072833d0dce 0x58434580e10cda 0x1a9c06b80971136 0x178c38242c3867e) (w 0xa2c04f870f0c62 0x124402681e500d6 0x694161813b02fa 0x38406f866d08ea)) (q (w 0xdb406b81610d16 0x7ac389835501ca 0xcfc35380971136 0xdca06bc0ad06b2) (w 0xf342ec80df8b16 0x1a9a072c1eb0a5a 0x1ec4e741618352 0xcf4373825b0a82))) (q (q (w 0xcfc353833b0dfe 0xd5e29d87de8587 0xcf4373825b0e1a 0x13d2287c33b0dfe) (w 0x1f6c37a86cd14c2 0x1c542db85f10fba 0x39441f85350bb6 0xa2c202870f1232)) (q (w 0x1c14287806f12a6 0x7a405680d70586 0x1a9c37f80971136 0xcfc19d83550dce) (w 0xf344a340ad867a 0xe943ca88fb0bb2 0x3960a4879a81af 0xb0e18581b1069d)))) (q (q (q (w 0x4cc15c819302ed 0x1b12287c0e113f2 0x4e2296c101020a 0x142628483ab075e) (w 0x1a9211cc2390aa5 0xcf44f04553809a 0x170e1a28a388b13 0x27720fac1f50d81)) (q (w 0x17e44b746358b0a 0x1b062fa885e8d4b 0x209a37ac00f0fc5 0x17d42e5479b8be6) (w 0x17a625d85e88b97 0x3ea3efc47713b5 0x12ec50347e3812e 0x11fe25b847e904f))) (q (q (w 0x2732416c6011505 0x12cc36d485f8b7a 0x1ea60d887a88db7 0x22f244dc5a71189) (w 0x6ec28748a583d2 0x22e62f9895a8a1f 0x284a45ec36d1301 0x17e42e448c58c02)) (q (w 0x151e2518546921b 0x1b7a491c5fd0991 0x17fc50046df90d2 0x9562cd8254928b) (w 0x26604c80050135 0x26e08880070229 0x204a088c4ad0fbd 0x12d441641158966))))))) (q (q (q (q (q (q (w 0x204e29d885e8fbf 0x18b22f1c4b50bc5 0x1c452462d8c06 0x217e2d988b8905b) (w 0x29ea25ac4b51189 0x180c3e245f78bee 0x22e62cf8a1e914b 0x15ca462c1a10d41)) (q (w 0x28ca4a3c9830b26 0x13ac10049538042 0x8d4116402b8056 0x18224abc05709d7) (w 0x6b4347495b80ae 0x13bc538850a92db 0x25be04887fc8a17 0x26063bb84fb0f15))) (q (q (w 0x24006800f0c75 0x26de21f8466936b 0x1b24e2c3af0081 0x1e5424743d587aa) (w 0x14942c78a9a939b 0x273e24184628b1f 0x24006800f03b9 0x276600781d693a7)) (q (w 0x266a4edc4250ae1 0x54c24849dd884a 0x11ac1cf893893c3 0x133c28b49f588ce) (w 0x281e1bb86ae9407 0x232e228810d1195 0xbe24b0c9610bb1 0x1902508c4910276)))) (q (q (q (w 0x284e007800d0012 0x3c00680090d9d 0x1d4c0f88704942b 0x7ce21981f29433) (w 0x10ce1b9852311f5 0x14ec26785a509c1 0x14fc29d877289c3 0x204e26788129437)) (q (w 0x21f250ec0730499 0x16e4391487d8b76 0x3bc33b4a1f8b76 0x16942714a2381fa) (w 0x168416744e383e2 0x268437f4a25852a 0x28a62fe85f09343 0x6040bd804900d5))) (q (q (w 0x19b407887068093 0x3400840f19446 0x3c00486249447 0x3c42a4a2b801a) (w 0x28ce039835690ab 0x28e638981f10ef1 0x157251ec0970be1 0x109440a4a3f880e)) (q (w 0xe841d58790948b 0xe741d287909493 0x76c1dd893294a7 0x1e442ba84e70196) (w 0x2ab4224894d13ba 0x29144948a4906e6 0x24ce212848f1002 0xd321f2c4bd07c9))))) (q (q (q (q (w 0x13fa52ac2dd0346 0x932104c4dd0412 0x62227fc54100f6 0x169c3b34a5f80e6) (w 0x9a439c4a618b42 0x7c43b94269923a 0x247612683570e1a 0x29962a0853b0ea9)) (q (w 0xa3a535c211051d 0x29be05b80b30426 0x29d61bb853d07c5 0x36630780d90235) (w 0x46e3b1852f0ec9 0x125e24d84970c55 0x5da24dc1fb1379 0x10ac47b460f80b6))) (q (q (w 0x29ee0438872937b 0x74e306861503a5 0x1ba230ac8c71339 0xeec1f74a7d8776) (w 0x50c3034a838102 0x181e12d86a48287 0x2a363b4881f12cd 0x2a4618685f90699)) (q (w 0x1cc2549c5b71479 0x1ac438e881f0fe6 0x2a8616f8a90952f 0x2a5e19e8345152d) (w 0xd32551c21f04b1 0xe454042c98592 0xcbc19886d29553 0x176c52384ae9557)))) (q (q (q (w 0x2392557c11b0a4a 0x2396398860504b6 0xd3a558c5ff11a5 0x17fc2f84ab38c0a) (w 0x298e40f8a62956f 0x298a55cca471041 0x1d8a531c7310c0a 0x7de0fb87610a6e)) (q (w 0x61c17b806f1545 0x1cc22f7c5ef0bce 0x2a8e40f85e1069a 0x14dc2ae895f0ec1) (w 0x148c1b987630a0e 0x161c36981f70236 0x12ac2ec85db0b0a 0x46e5518305155e))) (q (q (w 0x1d8a3b0c4050c61 0x25c55b8aa38b7a 0x46c39887690fb6 0x2a5c3b5871d11ca) (w 0x2a3654687308237 0x1a54398830b14c5 0x46e358811b0e3a 0x158a161c6050585)) (q (w 0x29842f84a638a26 0x1d8a557c7670b76 0x123c20b85670a26 0x29842f782f30276) (w 0x7dc3b382950b76 0x7de38385d91556 0x159409d8417091d 0x7dc2bd85bb05ea)))))) (q (q (q (q (q (w 0xa545308a970ed6 0x7de38e87070ece 0x23c400b820703a5 0xc1c18482950c8a) (w 0x207c1a887630a6e 0x2984368875f0ed2 0x1cc42f087070ece 0x5e121871d03ee)) (q (w 0x239400b8605155d 0x1cc4383871d012e 0x279a00bc11b0d62 0x1cc400b86950616) (w 0x1d9c14a85bb0d62 0x5e38e87070236 0x1a5208dc0970989 0x1cc4546830b0956))) (q (q (w 0x2a5c3b5871d002e 0xd1439886b10356 0xb2c1794017867a 0x14ec3b141d38492) (w 0x74a103c6f103ef 0xdca0e9c30d0b6e 0x9262ad886b07a2 0x28fa00bc017040d)) (q (w 0x5040a142078516 0xb2e3028a3c8287 0x5e04b80170be1 0x5a17ac95f1215) (w 0x5e3b485fd0fb6 0x5a184c5850bb1 0x1ac200bc71d1546 0x110c124451381e2)))) (q (q (q (w 0x159620489068493 0x1d9a2f7c063016d 0x243c2eb46958b2a 0x1d7e205890a8da3) (w 0x16b42d884370b05 0x1404205855c886f 0x239624a87de8b5b 0x602092c1250165)) (q (w 0x21943b948f180c6 0xb7c1a647d38fa6 0x1dfc29c875890cb 0x279e16f868a920f) (w 0x29862cc859f0f15 0x234a14cc61f0531 0x1cc413461f84be 0x2a5e2818a3e951b))) (q (q (w 0x116245cc53b1171 0xa62551c35d06c2 0x1c3205fc1d5017e 0x99c1a841d5904e) (w 0xe405a429985b6 0x16d42d9877e9557 0x2ade2d389d6955f 0x1ec4134abb8526)) (q (w 0x2b0e0378826957b 0x2b1629c852f0ead 0x1d4a1d7c3af007d 0x1e1a563c5410a7e) (w 0x131c26283fd08de 0x2b262da8714898b 0x2b2e2d385a30e15 0x1a9a566c5e30e1d))))) (q (w 0x1f043364a05940a 0x248433847c1916a 0x3cc33348b5916a 0x156a490c45101e2) (w 0x14fc4754acf8a4a 0x275e16f89d691d7 0x2b4614182890de9 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,123615100291544634567647238),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,14362820694),(21,15637995687),(33,14352192925980401221638),(36,544755279439118145865691332752),(37,6494024117452704669832),(51,62871706577759590912499848),(58,3468343687822224572433),(74,936862535235526815),(75,95),(76,927837191354318991),(77,117658348617879),(86,12953460790),(95,282270278373146871828672757766),(97,8117414157133615882380),(107,139102785249468),(108,64469342855604394662855955021918552082),(111,1139545409590984885),(114,9334899265998580588684),(120,117657944973335),(122,8295738286917490554862002619260942),(125,11677712430),(136,9335146994218279608473),(138,47834259185689),(141,70374918914080),(146,537328847096122237376208683148),(158,58337349238422802915295372),(161,117570471193471488694116358),(175,7490215850328657715346),(176,86865042743313),(179,121508115734677),(191,1139544310079357082),(194,4722915986902551871535),(199,139102516641946),(200,4464643538426188316697),(224,127008760782983),(225,4722659249833927507985),(233,2535595863433667105373334754680874),(234,477429391404818446),(235,91819019944070),(236,95669055742090),(237,98416089710726),(238,124804368777350),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(246,16443400371),(249,2373289537630070148210128476233734),(250,105563720646689),(251,117655193960495),(254,95668787273862),(255,126455515512999),(256,128108541042822),(257,1035947225669755014),(259,1085495067438227601),(260,13282196230454150496295),(267,900821639964467334),(276,102266259734699),(277,133053390676114),(278,102266125508746),(281,139104596893867),(284,15906513073),(292,1085489020795486384),(298,69823804902845401987997718),(308,8855301942176215605295),(309,2271877479334687806636249575604240),(326,5132046386646391757549858316468368),(331,282280554095039643588122443794),(332,4722659247084745785361),(337,102266662445202),(338,133053390684339),(339,133052988022930),(340,102266997989522),(343,1427416492866919709398011996156749585058431042),(353,35738087718941),(356,38690016845524641283047447),(357,67078129041473),(358,118208171524243),(378,1085497268072161446),(383,1094493471136932041),(388,1139544311153205436),(412,9039899997201130422428),(421,4612230989720387510320),(427,481917598943272974),(437,14499591248083033849922),(444,30238650343438),(454,8560329705974532849870),(456,4612217505313207337019),(471,1049431081818857606),(490,1067447680156934282),(495,62127709175878),(498,4058639521273291726862),(499,972895730300936330),(500,36876296263881447094837295),(519,941365585442832528),(520,131955422773392),(521,1085494518957547689),(522,131955691233424),(524,1522279351851835410),(537,1139543211104600252),(539,7545373322689643506665528953864244),(553,531473140380483654),(555,8892375600151817486536),(557,977399330801049742),(574,14564376728),(575,549504033107746847),(587,15053106169082238533698),(589,1040455772629491847),(592,307039356319737415769300418588),(599,139103053611165),(600,139103052415004),(602,67078129066063),(607,1085497268004839597),(608,1139544311153000629),(610,72540271966749568474021905),(613,927828394320977935),(616,1884387),(617,1982691),(623,8523413693780991524998),(624,4243233079294842822703),(625,4058752127206894788655),(629,130304611541130),(638,13282155690358707970088),(639,355810761995763743),(644,70428415323580756971954324),(645,1080990919329906854),(646,316950433490448340107867422763),(647,65288672696703320975310984),(649,963857191877132311),(650,3468343696068628963350),(655,98416425255046),(662,716156463526002742),(675,1139544311555858619),(676,38690090848701209583083568),(681,111611974123661),(688,114912522731674),(690,132505379938449),(699,130306356682952),(705,13724936101522781667380),(708,106108710928407),(711,9335142504910625865901),(726,1085494517279621265),(737,87418892345390),(738,4722929499351238410332),(741,563012083009683516),(753,62128313196576),(756,396364601467789343),(758,139101778206877),(759,62870636653085369849487502),(763,563001635836788765),(771,797205857883873312),(772,8486466158039661658246),(773,14942159955973048975366),(774,14315123789751604543522),(775,56825417187140972093513867),(776,14499591230488700059682),(777,14794739135668052885538),(778,1085484072322023559),(779,1139544312226742453),(780,14942313105852063088706),(781,972895730972352647),(782,138554908508345),(783,38690090632498186805313553),(785,711649014735487006),(786,1035908187906162790),(787,1089951383434608754),(788,1080944184179867760),(789,15052993570294320398402),(790,4169256924873861890073),(792,936862535436583047),(793,702641815480746012),(794,139104530301141),(797,80273610948728),(800,80273610948714),(801,73147908202978552159813771),(802,544971292731129894),(806,391843406298734618),(807,680108418677530674),(820,684627416971264024),(835,1094498968359354514),(836,131957033476273),(842,1089988765688979542),(849,43432789884945),(850,562985691509030944),(864,563012083009585200),(866,80273610948662),(868,837749804301860922),(870,1040449725315334286),(871,927821796849270862),(872,76473561164653150727438368),(873,963869287847886934),(874,396364600662482975),(876,544997684231471129),(877,47833453879321),(879,8855401027960792629280),(881,1040450275608486035),(882,1135006073687965820),(884,116009685147786),(885,7453178230496327041056),(887,1044962121573064870),(889,13825335350),(890,98968060395688),(891,12685041819),(893,716158662817660982),(894,7748434220419281494070),(943,1085497268072161425),(944,932355633516232839),(968,133605160050886),(969,126457662546031),(970,14832836817),(971,113813011112078),(972,977396581753471115),(973,563016481593065532),(974,131956831797359),(975,4058499894839557218321),(976,4722659247634904252433),(977,35667370426252419142180911),(978,131951596798041),(979,119311441690777),(980,563001636373930013),(981,38690090871222504912330807),(982,48383880863775),(983,4722915986902954598494),(984,1044962120431968425),(985,74055672650006778116374726),(986,7933032281490435760271),(987,119311240405195),(988,977397681265098894),(989,9039481123398356762680),(990,116562259992721),(991,954876934080757899),(992,10201079865),(993,87421308575798),(994,4722875425365424463904),(995,8855139778499468304443),(996,950373334117474446),(997,6825871834553210798168),(998,128107534688406),(999,968386083359498375),(1000,126458199482487),(1001,16108011631),(1002,15436791927),(1003,133605428011155),(1004,974935),(1005,1753207),(1006,1884279),(1007,62128581632032),(1008,133605831139506),(1009,1425454),(1010,1094477525801844870),(1011,118211527385238),(1012,120960574505107),(1013,3468235601431167705102),(1014,1085489020191482032),(1015,1080959577744744497),(1016,4722929468561154310176),(1017,562985691509096479),(1018,76472675527300427052957836),(1019,133605831139509),(1020,851266649557827642),(1021,968387729405624455),(1022,1085481323139809415),(1023,14563532854),(1024,14094540954),(1025,86322065752122),(1026,1134987379708313724),(1027,864771402066083904),(1028,1040449725382910154),(1029,601702334265841999153923293240),(1030,139102114128026),(1031,58337054090517623562469515),(1032,118211795427475),(1033,4243237584543737667631),(1034,118211594109078),(1035,4169459582458442948622),(1036,13825400910),(1037,963857192078991494),(1038,117658348347422),(1039,117660629778489),(1040,16980353224),(1041,5973401654),(1042,14362026038),(1043,391843406298734606),(1044,10604175390),(1045,120956615057555),(1046,55616823422433217888854151),(1047,7600896314770914394139),(1048,4353895502396998934550),(1049,133053792837696),(1050,12885876800),(1051,10604257310),(1052,1139543210634641553),(1053,1572993),(1054,1085494517078286505),(1055,1056822),(1056,121508719665298),(1057,62871780463815627174445190),(1058,120960373612683),(1059,131951999442974),(1060,113260301770782),(1061,1134992872366907451),(1062,8486340029205837258813),(1063,927847083804196911),(1064,1094498968694898834),(1065,8855274911783164182555),(1066,1089970077414260850),(1067,116560246309013),(1068,1040455772025503878),(1069,7563885732483294199948),(1070,15436095590),(1071,563016481593213022),(1072,132505111175335),(1073,837768498281513018),(1074,4722911454162711928864),(1075,8486340030308973068315),(1076,1966209),(1077,132505715417264),(1078,16107552879),(1079,102262970998838),(1080,66528238559257),(1081,1040445877024571527),(1082,113804889874447),(1083,1040449725651321031),(1084,810742502202261534),(1085,38690090871222504845148185),(1086,517946946456313882),(1087,1135039612819210412),(1088,972895731307823254),(1089,12886417581),(1090,7084382987553988771984),(1091,4058639506978097152017),(1092,7933045819780329840790),(1093,508958440845213713),(1094,118211661627592),(1095,65289669010057027776749704),(1096,797197610338566158),(1097,115462546604170),(1098,113812742193233),(1099,65289410570967669760229511),(1100,1134993975368638494),(1101,4722911482202070376473),(1102,455616342022563348727372857480),(1103,977373487780929670),(1104,105560230273079),(1105,113813010727054),(1106,508942495779250208),(1107,936862532081139847),(1108,1139531666165301427),(1109,927798153926205494),(1110,4353724365610353369110),(1111,806209208243904534),(1112,8523413693780588871814),(1113,797207507151290400),(1114,105563317280823),(1115,837765196256469035),(1116,4722884455656973852719),(1117,435806883542358030672054009992),(1118,1035945575999725773),(1119,1139544862250991788),(1120,8375371309099063795754),(1121,4353895502947090292758),(1122,1134992876326101023),(1123,132505379938511),(1124,4058747597217444741134),(1125,7932816107608877383704),(1126,7969961829221736317074),(1127,8892393606303452627088),(1128,120959836332171),(1129,4722911454162376327200),(1130,1040455773166624934),(1131,4722875446807511826479),(1132,65289410570967669760229521),(1133,4722659249284775673885),(1134,65289410719586457463455889),(1135,64987289904618694272794760),(1136,869298093518282912),(1137,7084261359569871495198),(1138,121503618818080),(1139,139102315430088),(1140,134706416525492),(1141,463901001410535438),(1142,4353683833214512390169),(1143,4464643520833666670617),(1144,66497856833787026402869393),(1145,35737886392352),(1146,139100838338653),(1147,120960373448851),(1148,1040449725315375251),(1149,139104060244156),(1150,139104060407989),(1151,1139543210836074669),(1152,35738154893344),(1153,1103514963975757970),(1154,58336906516558436010918024),(1155,133054732320879),(1156,120960373448861),(1157,1085497268072218825),(1158,4612235521359776063548),(1159,851250702679670816),(1160,1135009371282956318),(1161,2064513),(1162,9297875170711779197052),(1163,837753099548024890),(1164,131957033410728),(1165,531473140380385302),(1166,8485997702304219127822),(1167,968389382498336903),(1168,711652309847171095),(1169,544987237864570912),(1170,1040445877025054862),(1171,10201276503),(1172,133605092835482),(1173,14765605011),(1174,1040449725315760270),(1175,114363102093451),(1176,14362542169),(1177,133606300901530),(1178,7084252354570109820987),(1179,711654505246343185),(1180,121510599164104),(1181,995413729243439254),(1182,977398780709625990),(1183,936862535503896711),(1184,1085485721589465289),(1185,118211594494102),(1186,72846488431799445993488416),(1187,1135040711928217778),(1188,11879637135),(1189,133605160050838),(1190,133605831188693),(1191,133605831123098),(1192,553978492321464352),(1193,118211594018951),(1194,553960348433203222),(1195,130305752514731),(1196,562985691509047322),(1197,69521130766643865874161798),(1198,563017031550353502),(1199,127007620407462),(1200,139104597278893),(1201,120960373604556),(1202,9335137995265026924744),(1203,544971293066723360),(1204,138554371711148),(1205,1085497268139204777),(1206,864776894657339417),(1207,1085481323139948679),(1208,3468253615829677219862),(1209,1135039612752363721),(1210,1040449725517127830),(1211,62871780463815627778539664),(1212,4722915988552020713566),(1213,936862535235395729),(1214,626464157735231702525732356240),(1215,64382089016960390979043464),(1216,1089997561312190569),(1217,133605831123122),(1218,8892199937224012447774),(1219,1094498968695120058),(1220,576509136116908049),(1221,1139544311152943261),(1222,55616491349509745386070151),(1223,131955220422710),(1224,62871485144761566481203340),(1225,1080990919330308294),(1226,932356186829086859),(1227,918845935957803149),(1228,508963937866612783),(1229,118761685926023),(1230,114363102478471),(1231,133604757094517),(1232,102258205646891),(1233,1139543762806735053),(1234,8486475169637500305608),(1235,4612235522460697346142),(1236,98967590600758),(1237,1085497268072095913),(1238,4722875450107926011952),(1239,968389380283891879),(1240,15906521293),(1241,133605831155925),(1242,98967590600824),(1243,1103500670391722134),(1244,869298643206905910),(1245,1139544860908757171),(1246,133605428256915),(1247,3894678253593903689401101198688392),(1248,139102986313901),(1249,932325396946477110),(1250,1049431082355728518),(1251,990905181410640010),(1252,8966135536152227135542),(1253,1135040711928479954),(1254,119311106187418),(1255,995414279334748358),(1256,563001636642553888),(1257,124806650757288),(1258,544755278406032920444406988938),(1259,36574359866792833389576223),(1260,6641602578041531351174),(1261,134156727894231),(1262,133605160050823),(1263,869293696008462390),(1264,120959836577949),(1265,423370802646458390),(1266,1040450275608510671),(1267,702628066685820956),(1268,869296444452053046),(1269,17594266632214),(1270,968388282986668167),(1271,4722915982503632887863),(1272,1040448076048335047),(1273,9335092949373081411738),(1274,995413729243398294),(1275,562982392370028573),(1276,65288783476248604570755208),(1277,1139544862251253964),(1278,574474001369277081037401473168),(1279,95669055742095),(1280,72846488431803294284185632),(1281,36876480744838482845556778),(1282,927828388281180175),(1283,7600770183740147687454),(1284,4722897968105995878459),(1285,139102315413658),(1286,752161614132011022),(1287,851246854389039136),(1288,8117477186631100678186),(1289,98967590600810),(1290,927840490828922958),(1291,103916332540050),(1292,1035941169227751463),(1293,15435948079),(1294,4058499894839288782865),(1295,12483256435),(1296,95668787273871),(1297,54408008319304680359378960),(1298,517946396499173398),(1299,4612230989720387518496),(1300,549505682912428126),(1301,1035926881885814886),(1302,14765670427),(1303,698105774689484831),(1304,1139543762471190740),(1305,3947868970543292342289),(1306,1040449725382910157),(1307,127558852821031),(1308,126451890642983),(1309,972895731106177177),(1310,70376932425838),(1311,1085495067438088337),(1312,1139543762471190745),(1313,1085494518957662409),(1314,133605092442262),(1315,132506990485680),(1316,133606300901577),(1317,1139544311555875029),(1318,1044962121573015718),(1319,1139544311555596466),(1320,1040442028130115750),(1321,133605092892873),(1322,4722659249834464370713),(1323,7121294487350735511691),(1324,968389381894381703),(1325,1040449725516685447),(1326,62871706699349633019265160),(1327,3468199572634148716561),(1328,16241320023),(1329,302093037177474018723880124459),(1330,13825335343),(1331,1139537714150564039),(1332,534854176828936409132123234440),(1333,8855301948225745174700),(1334,5903674262249740050567),(1335,4868293345967603203088656224075916),(1336,127008761258150),(1337,1139540462862295195),(1338,3800452665383265624078),(1339,111612108570795),(1340,130305752416427),(1341,1040445877024596103),(1342,950373334453117079),(1343,121509726716061),(1344,14832697501),(1345,114363102011531),(1346,1044962122310992040),(1347,1139544862318362829),(1348,8117513196186397573151),(1349,8116959251233207746591),(1350,3209981192645638348817),(1351,1139540462862180509),(1352,562985691509096480),(1353,576529479699906619),(1354,83015275634714),(1355,8892371088853192482961),(1356,53199119357155448965939336),(1357,1139544862318100653),(1358,711652314142883979),(1359,1044962122311327951),(1360,4612230989720387510304),(1361,531476438915244054),(1362,111064097464474),(1363,936862535503929483),(1364,995381839580504201),(1365,62871559003796005113151628),(1366,121510599155912),(1367,16241369211),(1368,544971292731113504),(1369,35738154827808),(1370,64383048328715367900954771),(1371,391843957598208031),(1372,1139543212715385008),(1373,806192165813674015),(1374,3210089283435748392991),(1375,14564376781),(1376,128107669012692),(1377,644062579161038879),(1378,131955220668523),(1379,126457662529583),(1380,138546720366646),(1381,15436013655),(1382,1080912294382583840),(1383,1139543210835968173),(1384,1085466478256726161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d623e2c2df0f89 0x26b2569c7550b72 0x97c44349ad84c2 0x150429a875684bf) (w 0x198416f8650910f 0x2b5e326870e95ab 0x2b661b985070ab9 0x18aa56dc3130699)) (q (w 0x1af2315c49d0932 0x193256ec6a710ca 0xfe43d64adf827e 0x136426a85aa95c3) (w 0x1a2c2cd869e89b3 0x2b8e0d5864c8b57 0x23ca2f7c2830bdd 0x9141a84ae58356))) (q (q (w 0x2ba60d58ae78c0a 0x2c2575c06302f9 0x3c5114aed806e 0xadc37a4a238012) (w 0x17be20385ee95df 0x2bc63c485b70e49 0x5e2575c33115d5 0x4c2579c4a501c6)) (q (w 0xcbc0bd4af581c2 0x22dc3c04af781c2 0x13fe16384fe916f 0x1f1257cc5030ab9) (w 0x16644eb47c58bfe 0x2a5e1448a9693af 0x2bee1448507147d 0x2ca57ec3f515f1)))) (q (q (q (w 0xdc0984aff80b6 0x2c0e0f886449603 0x16e435d4b058d6a 0x6c40dc8648960f) (w 0x298434a87689613 0x1e242da877c8d2b 0x110c22581329617 0x279e4f3869e961b)) (q (w 0x2c3e38282df0eb5 0x2c464d482df1369 0x34004800f0c65 0x2400786289627) (w 0x51c3204b15801a 0x155c11e887e962f 0xcd411d81789633 0x2c6e0d0868e8477))) (q (q (w 0x1c2a58ec5bb0e2d 0x1a322cec5a10b3a 0x16f45094b1f8342 0x16f43bf4b2190c6) (w 0x1d8a591ca1f0e4e 0xb4a592c7670b72 0xcac2c74b2781fa 0x2cae2dc87829653)) (q (w 0x2cb638d85bd0ea9 0x2cbe1bb846f1235 0xbac4f4859b1369 0xc9c5904b3185d2) (w 0x16f43c04b338656 0x16f43544b358e52 0x6a43244b378d6e 0xc9c45f46498342))))) (q (q (q (q (w 0x16dc39148bf83d6 0x16f42da872a9673 0x231646286be9677 0x2cf637f85bd0e19) (w 0x2cfe38a859b0f1d 0x2d0635b85b50d7d 0x192632489370c95 0x24de38d807b0d51)) (q (w 0x1e325a1c5bb0d75 0x1c9a5a2c5bb0b6e 0x2d165a2872b0b66 0x2d1e37f859b0e51) (w 0x19c2519ca330cc1 0x199a5a4c1ab034a 0x1e1a5a5c1ab036e 0x19e25a6c70f0b36))) (q (q (w 0x19925a7c66d0b4a 0x1a125a8c1a50342 0x6b65a88667035a 0x1ca2583cb070d6d) (w 0x2c525a8c66f08ea 0x199a5a9c27f0516 0x191a5aac1a9036a 0x2d565aa864b034a)) (q (w 0x5dc0be844b01cd 0x72413f835a96af 0x2d6e192885496b3 0x1c9259ccb3b1671) (w 0x2ca25aec77d0b7a 0x4ec4f54b2983d6 0x2abc595878c96bf 0x2cec59c8782955f)))) (q (q (q (w 0x1c842de87729657 0x26ce4d989ca96c3 0x11a24e5c32916b1 0xe142b78b599326) (w 0x165c3944b6392ea 0xca452b4b658e42 0x2d661c28b5894af 0x24644f28a7d1011)) (q (w 0x142c1c28a9f1326 0xc5c0e4835a9327 0x2d9e1c2846894fb 0x2766006800913b1) (w 0x119c235839f0901 0x2dae1c287b896d3 0x26de47489b70b21 0xd6a5b6c1c902f5))) (q (q (w 0xd6a5b7c1c714ae 0x1e6a5b8c317038e 0x55c5224b73893e 0x2dc1d4804096eb) (w 0x86c4e24b778162 0xf5611f83d4938b 0x9a259cc5bf1671 0x41c46542698486)) (q (w 0x2d4e1428b529197 0x278a25cc4b914e9 0xc6459944b7896e 0x21ee2cc887a93c7) (w 0x163a2a4c5fb0a91 0x166c0c8458f83d6 0x6162de81848323 0x26b20e9c5eb03a5)))))) (q (q (q (q (q (w 0x69c0e149ad8a82 0x297e0d38a5e8387 0x92a53ac5fd0b5d 0x12f428a4b338a82) (w 0x12ce25984c4897b 0x3d2262c5970b61 0x16ec50840f58976 0xabe26c82ae8977)) (q (w 0x152228ac5b3134d 0x180c4d645498a62 0x187e2ff861e8c07 0x271a48eca1b1239) (w 0x224c216843d06e2 0x26b611881d8934f 0x19ba4e3ca070d69 0x1c72503c67b0b7a))) (q (q (w 0xc941ad4917922e 0x1d8c239867a9423 0x1c76237871c96f3 0x1e4c3ba853d0ead) (w 0x1dfc29b87768f27 0x1e0c29b877a96f7 0x2dfe237876a96fb 0x2e0639185370e41)) (q (w 0x1a5e34b85370d31 0x264a5c1c0730cb5 0x2a7c46a8b59041e 0x2d66212848a9327) (w 0x12f23cfc2630f3d 0x14e43a94b8581d6 0x2d0e5a186a8970f 0x1d925c4c5bb0e49)))) (q (q (q (w 0x1ca25c5c78708de 0x16f45bc471d8e3a 0xd6a48bc917166a 0xfdc25c4b79850a) (w 0xb9617288a4971b 0x2d265a48b4b0d55 0x2d20dac1b50ca9 0x19ba0b6c0b902da)) (q (w 0x15d25c7c717036e 0x5445524b918892 0x183e0e2860e9727 0x2e561bd880d06e5) (w 0x9842f885a911ad 0x6d60da867091af 0x2e5e06d81c50261 0x3258dcb1b0d55))) (q (q (w 0x10742ba4b99806e 0x2e760e281769737 0x1516264854506a1 0x2e7e39b85b90e75) (w 0x1a122a2c5450be1 0x17c658d81b10356 0x2c6e39781ab0d5d 0x1ad25d0c4ab091d)) (q (w 0x4c25d1c7350356 0x188a44fc135113e 0x2ca5d2c8070356 0x14dc39b4ba78072) (w 0x73c0994ba98e6a 0x2a9e02b8aa69757 0x2eb631285370c81 0x2ae24b2c96506e5))))) (q (q (q (q (w 0xadc4dd4ab98ba6 0x2e1e5c387729377 0x2ebe33d85b90cfd 0x2ec63bb85b90ee5) (w 0x24325d9c8c707d5 0x14f43aa4bb5893e 0x1ada5c3cb870a6e 0x18225dbc6b50a6e)) (q (w 0x15e2304c055009e 0x191a5dcc0cf01a2 0x18ca323c1b9036e 0x6bc32a4bbb8362) (w 0xfc20d7cb090d1e 0x101c5414b09880e 0x2ef61d983e49507 0x2efe4b083330bb1))) (q (q (w 0xfc25cdc5851735 0x5743214bc180a6 0x118424946438016 0x2f161dc848a9787) (w 0x1fa25e3c4410265 0x57424847e982aa 0x24bc2484bc98772 0x77446a492f8776)) (q (w 0x1b8e1c286e307ce 0x258a5e5c42711ed 0x3bc5124bc5978a 0x2f3e1dd8642979b) (w 0x27ea289c9210a25 0x740fe47bb8f76 0x13d41d8886104a2 0x258a00ec5010aba)))) (q (q (q (w 0x142a490c3710842 0x2432285c1d703c2 0x21dc3c8490d8afa 0x2f461a284de90ef) (w 0x3a25e9c0c701cd 0x2f5609981370576 0x1c025ebc59b0e19 0x14cc3be4bd9916a)) (q (w 0x2ac43944bdb958a 0x1bfc47587209563 0x94010846897bb 0x2f860d5873697bf) (w 0x2f8e39781b90cad 0x1ada5f2c1b90cb5 0x25c1c84be797c2 0x1cdc0db867a8723))) (q (q (w 0x2f5e5eb878097d3 0x156a5f5c1ab0fbd 0x14e439b46078c0e 0xf2c3f64bed8e5e) (w 0x1cbc29e87348fdb 0x299419e80fa97df 0x25c4ae40fb812e 0x1cf42cb873492bb)) (q (w 0x2b145ed875497e3 0x23ae13188ea958b 0x1c125edc07d0c81 0xaa23a9c7530b4a) (w 0xe0c3e74bf38196 0x36c08181328f9f 0x22c6458837297eb 0x6d25fbc07f1749))))))) (q (q (q (q (q (q (w 0x17f43ad41b58c8e 0x2fee2fe89b497f3 0x27e25fec5fd116d 0x27aa5ffc2a30552) (w 0x6c434d4c0181de 0x1f1e3e387389807 0x30023d7c0970f5d 0x10f45c8419d833a)) (q (w 0x61e04b81869723 0x7ee1c581fb09ed 0x1202263c097098d 0x4ec0c34c058212) (w 0x2dc61758b70980f 0x1dd63ba81f10e1d 0x1d2604c11f02ed 0x25c3f54075812e))) (q (q (w 0x28a604b8a288fd7 0x11a2605c0ef0979 0x6ac35e4b85970a 0x303e0d586a6981b) (w 0x304635b8c0b0cf5 0x304e2cd85a10f15 0x304c38885950e25 0x1d6c29c8780982b)) (q (w 0x1d7429c8782982f 0x62604b81889833 0x62a264c0970991 0x25c261418b812e) (w 0x116604b84588987 0xf8222ac09708a9 0x25c1f143e1812e 0x222e04b888a87c7)))) (q (q (q (w 0x25c242fc09710bd 0x25c4f74971812e 0x17de04b85f693df 0x248a3d4c0970f51) (w 0x25c5044923812e 0x61604b81849413 0x22e228ac0970a29 0x25c4e848b9812e)) (q (w 0x2a8e04b8aa293a3 0x25e252fc09714bd 0x25c2a24979812e 0x235e04b88d68a8b) (w 0x1aea04bc0970dd5 0x144c35346eb867e 0x3cc48d451381e2 0x307620b84549837))) (q (q (w 0xec260fc37708b1 0x1aba610c0250032 0x1d463a88705156e 0x1f8a611c3b307c1) (w 0x1cc0c44c25867a 0x92e2f0824a984f 0x2292614c37507c5 0x1f8a27fc26109fe)) (q (w 0x16c0bc4c2b868a 0x30be1a087e2985b 0x622618c33f0e75 0x6cc3d04c3380de) (w 0x30d604083f08367 0x2c261bc3c706e5 0xfd42634c39839a 0x30f61e1840c9877))))) (q (q (q (q (w 0x132261fc42712e9 0x17ac2ef88d791ae 0x304c3884c418bca 0x304c5918a3c9827) (w 0x1d642a083431887 0x6641a286f90112 0x6e432f8605028a 0x1aec0cd81b10d3a)) (q (w 0x1f43134c458356 0xfd42614c478106 0x312e2b280b29893 0x31363c285351479) (w 0x311c627c1490331 0x1a740dc865f188a 0x66c0d586bb0362 0x31466098a3c988b))) (q (q (w 0x1be43c285350c0a 0x123c579842c98a7 0x38c6254c558956 0x15945d34c4b823a) (w 0x28f262bc4ad095e 0x316e3ac8c598a82 0x2dc12d834b0f15 0xd2c2038c5a8697)) (q (w 0x312c0bc8c570f1a 0x1c9c37c8b2318a6 0x16c0a38343068a 0x4040828c470c4e) (w 0x1a7432f8711188a 0x6c40dc86bb0cfe 0x304c30281ab036e 0x241442a434b8336)))) (q (q (q (w 0x2416194832502d2 0x2152618c34b1861 0x38405889cb050a 0x2152622c11d023e) (w 0xa1409c8c4785d2 0x2c40c0879504fe 0x1d62625cc450166 0x15243bb4c53896a)) (q (w 0x1634520851d09ea 0x54c11582c5088a 0xba409c878b0d12 0xa2c142878510aa) (w 0x5ac031890504b6 0x311a0b5c69d02c6 0x5ac1ad854985d6 0xa44828c4b00c6))) (q (q (w 0x189c01080270036 0x19fc39d80c902a2 0x123a0b5c69d0cbe 0xe9423d86898876) (w 0x6c08480b90272 0x241641586268037 0xd6c0b781750036 0x6e031854900b6)) (q (w 0xb14065833b0455 0x2db422184ab0b1a 0x2154070832513f2 0x152400d82850152) (w 0x2bb200dc69d00c6 0xca41928855050a 0x1a7400d8c4502ee 0x5e43ca81388037)))))) (q (q (q (q (q (w 0x1be444383909483 0x159403f80810f0a 0x290406080e30c4e 0x1e340108c130176) (w 0x11c0ba890480ff 0xcb442a803700fe 0x29f41ad8727064a 0x4f203fc5490042)) (q (w 0x27c142885501c2 0x30244e5407f80fe 0x6c03f80630652 0x19fc32f869d02d6) (w 0x1aec0d281a90342 0xd2c39d819b1862 0x28a462a8b448037 0x10143f387590a66))) (q (q (w 0x159419d83730f0a 0x36c3c580bb0796 0x5f40bb844b0252 0x9fc03183291396) (w 0x1004629407f9826 0x15945a283730f0a 0x4dc05d832d074a 0xa145b8803706b6)) (q (w 0x304c07180e110aa 0x2d6a060c07f0a92 0x3040988177006e 0x2152060c07f0a92) (w 0x1524070816f16f2 0x2a45088854827b 0x30409e8131006e 0x197c34e807f0a92)))) (q (q (q (w 0xcfc35d81a90342 0x6c1a5873b0336 0xd6c054813080ff 0x1312060c16902c6) (w 0x13d423787771302 0x2f7c01280230ece 0x2ec02789190c4e 0x4a406d812d0162)) (q (w 0x4f63c5878505aa 0x5ae09987950175 0x4ec05b806f0315 0x1d9c07e846f1892) (w 0x12140b5812f08ce 0xe462fe8181092a 0x38c09e85650175 0x1e2c2fe83910252))) (q (q (w 0x9fc03183291396 0x215209ec71103ce 0x152419281651602 0x4c455481808723) (w 0xd6c142885501c2 0x4f42a480c10722 0x6a40d0865f0d3a 0x6c1a5873b0336)) (q (w 0xd2c39d86eb00fe 0x19fc0d286ea8037 0x6e1a5873b0036 0x28f203fc0ab0301) (w 0x2ea060c77f0a5e 0x5e2095c1790256 0x1aea09ec05b028e 0xcec39d434b8686))))) (q (q (q (q (w 0x10065de848a8723 0x282a1f2c07b07c9 0x10ec1b78b2305fa 0x28f422284430bb2) (w 0x18143bf853b1826 0x15265bd8a3c898b 0x1e2a375c5350f3d 0x334449478d8bfa)) (q (w 0xfd4491479f82b6 0x4340858806920b 0x2d402683d49303 0x23c4ad4a1187de) (w 0x8b6114822d000a 0x27aa4adc295156d 0x30843fe4a7d8a26 0x76402b86429553))) (q (q (w 0x1f063e08bd88c87 0x2892576cc1d1361 0x148c4b14b018f82 0x190e321822896b7) (w 0x28f2547c525151d 0x1cc0c34b719076 0x247648e8bdc96f3 0x1fa61b988210fd1)) (q (w 0xafc0f28423089d 0x2f662018820977b 0x28f25eec5bb1479 0x2c3c3974c09970e) (w 0x17d62fa8a3c961f 0x28f260ec4070ab5 0xbc05c4c218fb6 0xd0c3584c31810a)))) (q (q (q (w 0x5a358c1ab002e 0x1ac43988c458676 0xaf615e82ec8d63 0x4ca623c4950235) (w 0x2ec05c81630042 0x102405d4c49805e 0x36c0bc440980ca 0x1ac440f88a49897)) (q (w 0x5a629c6f10e62 0x169c3864c558682 0x7ac1474c578ec6 0xff42634c5b83d2) (w 0x17d62da85f498bb 0x254262fc57b14e9 0x14d440b4951860a 0x314e6228c52902f))) (q (q (w 0xfbc1f883b513e1 0xd0462949f18f7a 0x14bc2fa4c53802e 0x318616f89668beb) (w 0x3082631c61f0cb1 0x2c9462a86f103ee 0x13c44a483f083ef 0x252629d8a3c89e3)) (q (w 0x7dc62ac33b1075 0x159463141f7802e 0x1572500c6b11402 0xd4432c825b0aca) (w 0x141c32cc6b10c3e 0x311440f4c6386e6 0x1da440f8a0098cb 0xc842928a9b0b0a)))))))) (q (q (q (q (q (q (q (w 0x7dc62987650e0e 0x1bc462287311076 0x123a54dc0170682 0x1242633c56d0602) (w 0x318a53bc30314ee 0x1da440f8a010a46 0x1c1c2c385850da6 0x20ec0fb8c530eca)) (q (w 0xd043788c450e62 0x1962500ca9b002e 0xdcc2808769103e 0x15cc2ba84d1087a) (w 0x3114398883b0e0e 0x17641e883410de2 0x5c50085d703ee 0x196240fcc530eca))) (q (q (w 0x1cc441d870706de 0x1bc46298765188a 0x141c00b8c650682 0x1d9450085d91042) (w 0x207c14e86d318a6 0x1da454d81f7002e 0xc14632834c83ef 0x311441d873103ee)) (q (w 0x16d44a441f78d62 0x31543ed87630cb3 0x30bc00b81f70ed6 0x250455241f7802e) (w 0x14f629e8a3c8da7 0xfbc1f8839f1559 0x1c1e19f883a8de3 0x57e245815f091d)))) (q (q (q (w 0x1c5a398c19f11b5 0x28f23b4c72905be 0xa3a3b5c83b108e 0x1e2a147c1e303c2) (w 0x207e388873b0f8a 0x25a611e85d312d1 0x28f2286c50d05e5 0x11cc60d4a018b42)) (q (w 0x20ec1a08c4288e7 0xeec4514a9b867a 0x2a6e2988a9a9837 0x2a6c3bb84d31325) (w 0x2a9c2754a9b8a86 0xe1410084eb84b2 0x27b41f8855d0ab6 0x2a6c3c2840704fa))) (q (q (w 0xd1a100c08b0682 0x2dc4e281bf0396 0x2dc24f6ca3f016a 0x2c8c60989ed0516) (w 0xfbc02687e30a7e 0xe143bb8201070e 0x304c5b84a9b87e2 0x20444e280b89887)) (q (w 0x8fc03683730392 0x157460e89ed078e 0xfbc3138c430516 0x14fc591837b070e) (w 0xe143bb82010fc6 0x31424f6ca9b07e2 0x8043f18b230a7e 0x18041f883850eee))))) (q (q (q (q (w 0x23aa100c9ed0f0a 0x10bc20c477780e6 0x1e2a20cc91b08b2 0x304c62c442f88de) (w 0x23ae237811a88b3 0x304c3bf8b231291 0x20ec1a287e30686 0x8fc2ed49ed867e)) (q (w 0x310e36687669537 0xd2441d8c130181 0xfc401584ea8183 0x9f40458a3f183a) (w 0x20ec4a4402b880e 0x1dfc51fc34909d7 0x1e14609802b0fc6 0x28fc3f140c18182))) (q (q (w 0x311616f878a947f 0x310e07580fd1885 0x304c1658b7b0312 0x31464f686bb0036) (w 0x10de27c84370f15 0x23541ba84190ecd 0x311416881ef09ee 0x27ac0a080030c5e)) (q (w 0x6c60986dd0e96 0x2dec4f686bb1886 0x304c62880710596 0x106626989ed0d76) (w 0x1524609843709dd 0x99418386130c7a 0x1dbc1a887f1069a 0xa642698c130dba)))) (q (q (q (w 0x31141a4883b0036 0x1c4420c82570e22 0x1c9c609877f147e 0x28f2060c0c10cbe) (w 0xd2441d80c1120e 0x1e3422c40c19826 0x313212bc33d0fc6 0x1e3419e87e31826)) (q (w 0x1b5214cc0c10e76 0xfc43b38375085e 0x1cc32f84070402 0x1c444f686bb00de) (w 0x95c3ac833d0fc6 0x80614c80c10e76 0xeec3d3861b0c4d 0x109c46386d3076a))) (q (q (w 0x19fc3b388150836 0x62407580ef01fa 0x6c09d813f0d3a 0x8040c389ed0d76) (w 0x1c4412b87590532 0x1aec00d80c10e76 0x1b2060c72713da 0x2e405d8201808e)) (q (w 0x2c8c0604257806e 0x2d401c81cc8183 0x12ac410806d016e 0x10661e18a5c8533) (w 0x2362217c33b0181 0xdb43e74437838a 0x13be25e87e288b3 0x23b2282c5050761)))))) (q (q (q (q (q (w 0xeb449c454985ba 0x5da309c131026a 0x13ec271462f8296 0x1fe057807e89c7) (w 0x1e82057c7bd1249 0x17741a8463d8bba 0x1a7623685e28cff 0x92235dc1cb0175)) (q (w 0x1e7451e42498f2a 0x1b765308a3c8da7 0x30b2393c3c9132d 0x66c2f881f5029e) (w 0x1d2e1d38c3c8e77 0x2dda3acc189160d 0x2dc23b3c00500ba 0x165451e476f94ca))) (q (q (w 0x1fc65958c088f1b 0x18223d7c5970f5d 0xf0c1f84609800a 0x17f433048d987e6) (w 0x241e0ce8bae91db 0xa9a492c3411645 0x131424049399376 0x247c4cd810910d6)) (q (w 0x4ec313864d03ee 0x123c47b8963108a 0x268c00d87110fc6 0x2abc4928343160e) (w 0x1206591833b173e 0x25041c18b8515a5 0x122443581e51206 0xdcc2c8815b02ba)))) (q (q (q (w 0x12040f6843f14ee 0x6c3f185d90b1e 0x24941a18b071346 0x2e7a0f6caaf1646) (w 0x7b4182831910ca 0x1c445578b230bba 0x30ea0f6c78b0036 0x7da240c01b0bba)) (q (w 0x12f407580fd0f9a 0x24943f184810aba 0x208424a801b0e22 0x76a240caaf03da) (w 0xc0c32f829b010e 0x121c1dd89ff0c7a 0xb7c42a8bb307e2 0x15745cf85070742))) (q (q (w 0x120456984030676 0x1c4449287e31646 0x128c410878b0036 0x2abc0f68ab90b1e) (w 0x234a0f6cb230696 0x7b412d801b0bba 0x2c8c1c8878b0e22 0xc84112830283db)) (q (w 0x1e141a4881e8697 0x2c8c1c8801b03da 0x282a00dcb23185e 0x259a0f6c36f0836) (w 0xc143c082df0362 0xc8c34c8319173e 0x16e43868b23155e 0x234c3c043918036))))) (q (q (q (q (w 0x1c343268b248903 0x54c34c819f0276 0x16e45918159160e 0x1f2423244c58036) (w 0x27ac0c380eb00de 0x54c34c819f0276 0x19041c38159160e 0x1314591815b02ba)) (q (w 0x241a232c01b0b72 0x4ec38684650f4e 0x6c2dc81530d32 0x13145918159160e) (w 0xd0460887e288cb 0x1c3459187cf0c4f 0x6c2dc841b06e6 0x19042328ad316b6))) (q (q (w 0x1a640cf815b02ba 0xe442ed8159160e 0x16e45918153155e 0x30e2232c4c50036) (w 0x106c1b987cf0062 0x196c4748bdf1336 0x27040f587e316f2 0xd2423285290682)) (q (w 0x67c0ad86410276 0x17640ac8b070d32 0x2abc1c885db07aa 0x16e4591815302ba) (w 0x2b4a018c4c50036 0xd044ce87e30c06 0x14740ad815d0c82 0x148c3be83c7079a)))) (q (q (q (w 0xe4459185db0062 0xc600d85b9155e 0x2dc05a802f0399 0xf5604387fc839b) (w 0x19ec0fb83831111 0x1c3407580ef01fa 0x129c410848513d6 0x1a64320819f0062)) (q (w 0x5640a9815d160e 0x2c8c557813b02b6 0x269a018c01b0b72 0x1c002838306fe) (w 0x11964108469033f 0xd043f183431821 0x1c3459184650f4e 0x12ac34c81b1094e))) (q (q (w 0x2b4c00d85b9155e 0x140188007134e 0x1c343138b2288cb 0x1194084801b0b72) (w 0x2c8c56989a70686 0x12ac34c81b10062 0x1400d85b9155e 0x120c4cd4465800e)) (q (w 0x67c0c787970f72 0x237c33d419f9042 0x73c31e87eb05aa 0x8404387e30cb6) (w 0x67c03780190126 0x1c345918343160e 0x129c1c880310692 0x2abc25586990362))))))) (q (q (q (q (q (q (w 0x66232801b0b72 0x2440cfc827160d 0x12ac34c81b100de 0x131600d85b9155e) (w 0x2c942628c3b0c61 0x1c342ee84650032 0x1a640d88821092a 0x6c2dc8aaf0956)) (q (w 0x1c3416f87808033 0x19fa232c01b0b72 0x2abc25586990362 0x3072262c01b0b72) (w 0x98414c877d0a4a 0x196c3de84c504b6 0x1c3458380fd14be 0xe44018818f0692))) (q (q (w 0x2f3c5928aaf094e 0x1f8c00d85b91646 0x2c8c1a1834108ca 0x1e5c3dc89ce8533) (w 0xc40c7829906f6 0xa6655788210722 0x1196075810b0eb1 0x2045d987ef0499)) (q (w 0x7c423286410776 0xd043f184df1762 0x1c3459184d30bce 0x6c41c88031031e) (w 0x1bc00c84ab0d32 0x2abc410837b0532 0x1df2232c01b0b72 0x2045d9865b102e)))) (q (q (q (w 0xe44018818f0776 0x7c414c806f155e 0x131600d85b90e1a 0x2ec426287b50c81) (w 0xc426987e309be 0x20841bd82990032 0x119400d85b9155e 0x67a232cb230682)) (q (w 0x1bc2328b250686 0x6c43868b230532 0x16e455784ab0d32 0x8d4523419f8036) (w 0xc0c3be89ad03b2 0x2c44980d30fbe 0x1a640d88821092a 0xd045698aaf0956))) (q (q (w 0x16e41c88031033e 0x2ec211acb230036 0x1ec3be8a431192 0x87c3218b070fbe) (w 0x179c181834b0686 0x208424a870d09a6 0x2abc25586990362 0x67c1a087e315a6)) (q (w 0x190459183910062 0x6c2dc8019046a 0x7c43228780833f 0x20842698a711762) (w 0xa9c0f481fd155e 0x67c149870d046a 0x2c8c00c83410fc6 0x29e200cc01b0b72))))) (q (q (q (q (w 0x24e20cfc3030682 0x123c248819f01a6 0x2abc01880190bb6 0x1cda00cc3911646) (w 0x6c2dc80190676 0x229435c40199646 0x1c5c2de87368037 0x87e23780168063)) (q (w 0x176a11ac5e508a9 0x10842ba4299878e 0x30d442143918b0a 0x13165d085f088cb) (w 0x196a2dcc1ab0061 0x27c4301c6530b7a 0x1bc039807b165a 0xf0c473462789a2))) (q (q (w 0x17942ee85ae8c7b 0x19162f284528c87 0x2cac32fc3910031 0x1d6641681e08cff) (w 0xb5416f803113c6 0x2cda3c2c5af1656 0x1ed6018878b867e 0x1f2630181b90352)) (q (w 0x2cac4fd87cd8aca 0x29a450347cf879a 0xcfc0188883036e 0x1fbe595819b01ca) (w 0x2cdc2dc87cb06b5 0x1f34294823f0fde 0x1f3c2bd85870b9e 0xea452981f708de)))) (q (q (q (w 0xf3411c8373074a 0x66c00c85e50bba 0x29a23e5cb2b166a 0xcb450387cd85d6) (w 0x66c2dc81a513c6 0x226c50347cf9656 0x278c19687cd0bba 0xea41d28b2b0336)) (q (w 0x1eac01847cd86e6 0x294c0fb846f0f9a 0x642f285dd06e6 0x15ec2ed88fd167a) (w 0x1e123d5cb2b0baa 0x2cac2f285ed02ae 0x2cf42ee889b140e 0xdc4f14785966a))) (q (q (w 0x1e1459b85b90f9e 0x281c2378b2b0336 0x2cd459e85dd1136 0xbac0ab87588f0b) (w 0xc459b89e3065a 0x1e1430181b90352 0x7dc23d889b140e 0xf0c5ac892b0922)) (q (w 0x17542bd87ab06da 0x17743e588fd0bb6 0x2cf4595819b0032 0x1a623acc67f166a) (w 0x1e2a3c2c68d0b7a 0x1e2e0d880310342 0x1e2c3c284ab0eb1 0xbac1ad47599656)))))) (q (q (q (q (q (w 0x4a40c047ab850a 0x9fc11f89cb0d76 0x17642c387ab1642 0x12ac00c832d0bb6) (w 0x22431847cb9656 0x16c1b983bd03c2 0x1f414747cd80ca 0x2cc13a82890106)) (q (w 0x2c8401b87cd0176 0x123c575842115ee 0x16e459b81490bda 0x643eb819b0f96) (w 0x2cac3c587850956 0x6943da428f8f92 0x1d641478a07036e 0x176c0cf8490851f))) (q (q (w 0x16e619181530956 0x16e41a1833b0be1 0xcec1474759851e 0x19042da88048f17) (w 0x1f260d5873e8f6b 0x1eaa3e5cbe10b6a 0x129c4d141cb8396 0x4f60de813c8f57)) (q (w 0xf92300c60118b9 0x21145e243e58a82 0x1fbe42289628f9f 0x1faa3cfc00b0f3d) (w 0x79c3b348178346 0x207e2cc8a288ecf 0x20c2416c1c51891 0x168c29e48318b4a)))) (q (q (q (w 0x2be1b780ae8a7b 0x2ef2232c00508c9 0x178428645a38582 0x10361b7840c8a1b) (w 0x28f22a2c6050a89 0x17ec3d745ff8bfe 0x17162f985c48bf7 0x1032286c5b50a19)) (q (w 0x1f2c5a0440d86e2 0x1d643c5828f0686 0x11ac1c584d0851f 0x3ac21287e10be7) (w 0x6432689eb03ee 0x4ec3868759851e 0x2cac0ae815b0f6a 0x16d43ac87148f17))) (q (q (w 0x56c3da813b0f16 0x223accb2b02ba 0x21ea3c5c2eb05d2 0x1c323d7c417133e) (w 0x283c3c748439592 0x164c0f581d8908b 0x123c249844900ae 0xb7c42283030682)) (q (w 0x642ba833b0e7e 0x1e3c4218b2b051e 0x11445bf85e880af 0x1d643c78057082e) (w 0x2043da40579086 0x7663de89f114f6 0x22f43da837f06e5 0x1ef40ec8aa707e2))))) (q (q (q (q (w 0x624037807b0eaa 0x76600c84210856 0x17740ec890f0605 0x1d642288b2b051e) (w 0x15c2da884301fa 0x1ec4f8875483b3 0x123c22484d100de 0x640ec85750af2)) (q (w 0x210c3ac80fd0312 0x76602b85b5051e 0x210c07e828f0311 0x67c11e852a8f6b) (w 0x101c60e83ef076a 0x1ed4037807b0eaa 0x76412d82611616 0x16d43ac8b2b0e6e))) (q (q (w 0x67e595833b00ae 0x67c0eccc270cb5 0x210c07e80570b6a 0x15e5958c2f051e) (w 0x29d20cfc33b1655 0x1e9c3c0852b916a 0x123c224887708da 0x17940cf87591002)) (q (w 0x15ec3f084d11086 0x15c0fb84250aea 0x14ac3c747b58032 0x112443b846d0f4e) (w 0x17943ac8801091e 0x15ec3f084d11086 0x15c0fb84250aea 0x67c3da85b50032)))) (q (q (q (w 0x1e042da878e80af 0x15c1a18b40833f 0x311c2ec40579656 0x1774459452b8bba) (w 0x154c05087cc8eb3 0x6ec2f6817d0332 0x1ed60f381490956 0x95c3e6c61f0c05)) (q (w 0x1f8c0f38b35157e 0xe9423d4257868a 0x2cf4147813304ae 0x1f8a12bc67f020a) (w 0x187e30183450c3e 0x1ed40748257037e 0x15c147875912a2 0xb7c33f8105000e))) (q (q (w 0x1f3212bcb3d166a 0x3923accb35037e 0x4c407484ab1536 0x1f8c08280070eb2) (w 0xbb45908951068a 0x114402b828f04ae 0x2cd416f867f0692 0x187a072c343167a)) (q (w 0x2cf414780e5005e 0x30aa072c343166a 0x2a1c5ae8257914a 0xb7c147882106e6) (w 0x15c00c8587167a 0xafc0c681308c3f 0x161c2ec84910572 0x25a4295418d8032))))))))) (q (q (q (q (q (q (q (q (w 0x14a44b783bd031a 0x114410f8105000a 0xdb400c858703d6 0x311c2ea418d806a) (w 0x63400c85870bba 0x19fc10f80e50c3e 0x114402b828f166a 0x1ebc22a40e58686)) (q (w 0x3cc00c85e50bba 0x2cd459e8a0705ba 0x11440728343122e 0x10e021860c81cb) (w 0x19020c6c6c70d92 0x6342de86d70086 0x63612e8c2a8087 0x6ec2f680530331))) (q (q (w 0xc4c364878502a2 0x16f438f425d860e 0x11bc11a43078eda 0x1d1c2de87188627) (w 0x8bc0c680428a53 0xc1c2ee834d06a2 0x9741a640438a52 0x3dc07f8a070086)) (q (w 0x10ac18980eb01e6 0xb7c00c85dd082e 0x10c62f85748087 0xa3c00c85e508de) (w 0x2cd416f80e500ae 0xc2021c343167a 0x10e1a18043067e 0x2cd2072c1f10321)))) (q (q (q (w 0xa3c2ee849511d6 0x3f411a40f38676 0xa3c23780f79516 0x2cd40218b37167a) (w 0xc4a079c33b01e6 0x10c59b80fd082e 0x114410f40ff967a 0x3fc2ba857b0b5e)) (q (w 0x642f285dd05be 0x2cd459e80f30062 0xc8418e89d281ff 0x1e5c25e875a831b) (w 0xd0411987e313fe 0x121424188210606 0x8be02b828f0bb2 0x70c33082890b59))) (q (q (w 0xdcc4fd83410fc6 0x63418284d10842 0xd3c1308c2e8467 0x25a41198a870f0e) (w 0x1bc4514233860a 0x8d63ef81890eb6 0x198411a875f1715 0x20841a087e30386)) (q (w 0x175424a84850906 0x134411783050466 0xa3c00c85dd0ae6 0x1cf407f845100ae) (w 0x10c35e80fd01e6 0x14418141c38e26 0xeec24888a30672 0x1982117c15d0696))))) (q (q (q (q (w 0x2eaa119c7bd14be 0xd43188021010e 0x26741da83731262 0x3a4117863b0466) (w 0x10ac07e84510b72 0xd043f185870842 0x1c4c079873d0386 0x3fc23680430d7a)) (q (w 0x1c4a074c01900ae 0x1d6a0e1c7e3157a 0x1af41a081c301d2 0x3a607f8043051e) (w 0x10c35e85e90e25 0x1c02074c0e9082e 0x8c3dc41c38bd2 0x1f3c4de896303ae))) (q (q (w 0x134427a839f06da 0xe7c1d580190af2 0xa3c2ee8c47045f 0x11b400c80570b0a) (w 0x1af41478a88846b 0x3a441087130086 0x12545f5425d80ae 0x10c35e878712c6)) (q (w 0xdb407480f30e7a 0x2832183c3d904ba 0x291c17a807b04b6 0x258c1a085cd0fc6) (w 0x179c18383d906da 0x15d402186bd01fe 0x3a42bc84d100ae 0xfc2183c25d0032)))) (q (q (q (w 0xd043f182331866 0x974183875b06fa 0x3fc147857909a2 0x1c4c07e80f30e7a) (w 0x15d42c280430d7a 0x3a600c805701d2 0xdcc40089b114e5 0x15c07f85750b0a)) (q (w 0xd0427742338032 0x1a9a183c0fd04bb 0xdb44b1431391c6 0x23aa119c3d90466) (w 0x8cc18ec4950bba 0xc72119c0e9051e 0xc1a18ec0e9051e 0x114a183c0ff051e))) (q (q (w 0x25143d943399046 0x12441e383c30baa 0x1f8c03d81870276 0xdd41bb870b0682) (w 0xc1c38083730672 0x3cc02b828f0bca 0x108420b80e901fe 0xce618e80190466)) (q (w 0x6344fd886114a1 0xfd442c8a770ad2 0xef41f080050696 0x61c09d84910766) (w 0x179c1a087e300f6 0xdb41ec8057051e 0xdd41bb870b0032 0x105c07f85e508a6)))))) (q (q (q (q (q (w 0x209419c831d0466 0x1ae2183c30708a2 0x6342ec43398bc6 0x13b40c6c2890ad2) (w 0x148c1b985010b5a 0x192a1a5c565128a 0x271c19c834b1312 0x17942ee845306ea)) (q (w 0x1aac210841707b2 0x15c147830708de 0x3a407f80f30086 0xc1e18e80190466) (w 0x2b5457082df1045 0x21ac0c6838c8673 0x220c6cac108f6 0x1b142c389c10512))) (q (q (w 0xdcc5e48a871072 0x19141ba818d003a 0x10ac20b83d908a2 0x19120c6c4210aca) (w 0x105c0c6870b06ee 0x10c1898339159a 0x6414780ff063a 0xb7c02b823301e6)) (q (w 0xb7c41280e9060e 0x636074830708a2 0x634380846f0bd1 0x8cc20b83070626) (w 0x63607480f30086 0x3cc380828f1515 0x3cc0e14233863a 0x70e074846f0466)))) (q (q (q (w 0x259a119c46f01d1 0x5402280bf055a 0x2b8c48d8827156e 0xa3c00c855f0bca) (w 0x3f407480ff05de 0x11654585e8802b 0x63414780f70e09 0x29ec36240bf8466)) (q (w 0xfd41fe892f0ca2 0xfec15740f78f5a 0x23ac26483c10932 0x17942ee870b09f6) (w 0x16fc14780190abe 0x15c07f85b913ce 0x3a416f870f0e06 0x26f4119870f01ee))) (q (q (w 0xb7c00c80ff017e 0x15a07bc0e90386 0xf344ce418d8cbe 0x16ba156c0570baa) (w 0x8cc2f285dd01ee 0x2b8c36282ad0af6 0x3a40e1880d0276 0x3fc4de8bc900ae)) (q (w 0x185405f83b50032 0x203409d8ae30d8a 0x70c0c683b51792 0x6407f80bf137a) (w 0x3d431542ad80ae 0x1b143fe806f11d6 0xe4c2ee88c7125e 0x3d638486c30e06))))) (q (q (q (q (w 0x1a2c07a80f70f75 0x3a414785e50bba 0x16e400c89bd0466 0x634156837301fe) (w 0x5205fc0bf00ae 0x3f416f845506c2 0x70c07485e5017e 0x160a00ac31d0466)) (q (w 0x1864250863f15b6 0x16bc1e084390732 0x177447584c90b62 0xa3c00c855f0bca) (w 0x1ab435580570b7e 0x3cc00a83130d66 0x56074846f0086 0x202a021c38b03b9))) (q (q (w 0x7dc2f285dd084a 0x77205fc019002a 0x282c47383b90192 0x119c268838110ee) (w 0x10943f089dd0f22 0x540fb80571736 0x2fc23680e98032 0x2f2c52d81dc817f)) (q (w 0x11e43d388211792 0x10943f080e909a2 0x15c3e082df167a 0xd2400c801503ee) (w 0x11ac0aa804281e7 0x10e2128b75148a 0x123a05fc0f3017d 0x176a079c2fd0ba2)))) (q (q (q (w 0x2e6c5ac822f186e 0x540fb842501d2 0x29d207ac0570032 0x3d425387a70f82) (w 0x15c2f2833b01e6 0x15d42bd80e908da 0x6400a81f7084a 0x2cdc313818681ef)) (q (w 0xc419e87e3067e 0xa3c05f87e101ee 0x540fb80571736 0x208407a40bf8032) (w 0x2cd42ba80e9046a 0x15c00a81f7084a 0x15d459a80f30032 0x540fb8057084a))) (q (q (w 0x2fe05f80578032 0xe140028b6b07cd 0x3d626f88d50382 0x3de3cb857707dd) (w 0x15a07fc86109e9 0x15ec074846d0c86 0x540fb84250aea 0xb8c50341878032)) (q (w 0x61c3e0833b167a 0x3a402b88010f4e 0x7dc05f813b084a 0x93a02bc019002a) (w 0xc9c260407780ee 0x3a64dd86f4817f 0x17c20c3c23b02f5 0x1cf20c6c19b02fa))))))) (q (q (q (q (q (q (w 0xc4c35e41c3981a 0x8ce3b486fe845f 0x1c3c39c82df0f0d 0x8ee3d28a74846b) (w 0xb2a127c4450b25 0x40c5cb428f8b36 0xabe3d38bf4855b 0xf8a17ec1cf1139)) (q (w 0x1ec3ab430787ee 0x161c3c743138d72 0xce608180d4863b 0x212c34683150e55) (w 0x94c274855c862b 0xd2e1dd8b9284a7 0xd4639c85310e69 0xdde38580fd0d69))) (q (q (w 0xe3637f85bb0e21 0x115a1d5c86f0e29 0x198a1ecc4430f2a 0x1a821f0c6530b6e) (w 0x4ca1f1c68d0b6e 0xdda1f3c02f037e 0x115422985e91156 0x25021fdc453138e)) (q (w 0x10e61bd88c71782 0x12bc1b985230bb5 0x11bc4ee801688a3 0xcf45a4445788da) (w 0x130606d862e88f7 0x1c8a274c0190f19 0x1c32277c7250a5e 0x4ca240c7370902)))) (q (q (q (w 0x2e215dc1370576 0x149448542018402 0x1a4c185872e8a57 0x160e1438af88aef) (w 0x1d422d7c5391425 0x1cc61245b9961e 0xfc402986e28ba3 0x15a2f6c61b1012)) (q (w 0x257214ec019053a 0x1ada30ac6bf1222 0x186e188849f0b96 0x1532104c5a90411) (w 0x12b4184439b8736 0x148c25385da8613 0x94421289ae895b 0x140443584f510c2))) (q (q (w 0x35c25683730702 0x8840e98a3c8b53 0x19940d8867083a7 0x40c08488068c3f) (w 0x18ae23784548c4f 0xeba317c42512a5 0x11bc48243af8436 0x20c08281988c7f)) (q (w 0x39c15f817c8c87 0x28f2073c00b00b6 0x248a322c83b0062 0x10ec099465f88de) (w 0x114e23784528ccb 0x19fe32e80730d71 0x1ae2359c79d16e1 0x8445346c78356))))) (q (q (q (q (w 0x9041e8817c8dc7 0x1104332471180d2 0x1c7e13089988ccb 0x1d4636485bd0c81) (w 0x2dc23acc5fd0f01 0x165428a475f8a82 0x1da64d9899a8a2b 0x1a7c28a852f0d31)) (q (w 0x165407682e68a2b 0x184414b860b0c42 0x256405e82ab03be 0x1c0c36187090446) (w 0x16f417b826504ce 0xd34186834f061a 0x27ac2fc8a09061a 0x2f416489ea817b))) (q (q (w 0x2f618685f91412 0x3b6086810b0c75 0x10c0aa815910a1 0xd0c3434043948a) (w 0x22dc28d4159884a 0x5642668343068a 0x55c24983b30f02 0x1094021810b01da)) (q (w 0x169c0fb85e50bd6 0x166c3ee85a11826 0x51c03e81988087 0x166c02186bc81db) (w 0x77e0d386a482b3 0x285c4dd84430b51 0x2cfc18e8575053e 0x19844da873d03be)))) (q (q (q (w 0x9f413b827104f6 0x168460985a703ee 0x10c2cd86bd05de 0x110c05f41df84b6) (w 0xa041aa89b50b52 0x28ca111c347050e 0x99e0e988350516 0x17ac2ef8223167e)) (q (w 0x1af42d381f70bca 0x1f8c3c0825b0086 0x166c17785a11826 0x88c21281de8447) (w 0x168460985a703ee 0x1544526837283bf 0x2e6c2c388fd150e 0x9dc12880e9136a))) (q (q (w 0x2fc4da42239382 0x27041118347050e 0xa2c51987e28447 0x13d214bc25b067a) (w 0x161c368855114ce 0x9c412881f5136a 0x1cf41a3827d04ee 0x7dc2ef8223052e)) (q (w 0x10c35e82ef0b4e 0x1684609878104b6 0xe0453f42238b36 0x10943c88801091e) (w 0x2f409d813f0d3e 0x9ec330873d034e 0x169c0fb85eb04fa 0x304c3c080430d7a)))))) (q (q (q (q (q (w 0x2cfc0ef859b0b42 0x99c3f140bd8446 0x1e041118b3f017a 0x1af42f285eb0bbe) (w 0x2f612d80430b36 0x137c51080270ff5 0x2ee424741a791aa 0x169c0fb842510a2)) (q (w 0x77e17785a11826 0x139c3db89b10ab1 0x252c235892112c6 0x122c24780c911f2) (w 0x26c42ad4223884a 0x122c49089630f6e 0x101c5aa89ea84a3 0x3ac08482510dc6))) (q (q (w 0x18ec1c589dd08d6 0x123c3e7813b0446 0x1af42d381f7084a 0x77c2d08c130b36) (w 0x9220efc0bd0086 0x16aa05ec1df017a 0x3ac1c08a81096e 0x1af405e894b0f22)) (q (w 0x7dc2cd81df0086 0x1f742d08c130b4e 0x3b60de80ec817b 0x77e1928329001d) (w 0x6244f580710285 0x3061a080c080e3 0x304c00c89490efd 0x94625589e08447)))) (q (q (q (w 0x99e19085250bb5 0x10bc41d82230df1 0x4ae0e2812a8447 0x9ee6038c230925) (w 0x1ec2060c0c10445 0x20ec52a4223842a 0x13a406042978692 0xaae5038a3c853f)) (q (w 0x10e2164c5950be9 0xe142f642e786de 0xbde2978a0885df 0x27ea18eca2d13d5) (w 0x14ec33d434d887e 0x4f21a7c3450cd6 0x111c073435581ce 0xaaa073c147027a))) (q (q (w 0x169c1a786050686 0xaae5a5866d0cee 0x66421380830cd1 0x21fa217c8cb102a) (w 0x1d9c058867d138a 0x1a0c0e9825b04c2 0xd520e9c67b000a 0x281c0e984ab03da)) (q (w 0x2e3c217807d00b6 0xd1433582ab0686 0x187c1a7866d0292 0xd2432386051696) (w 0x12ac3fa41d38336 0xd3e29d8a928557 0x10be336859b0d01 0x1a0221cc7e10181))))) (q (q (q (q (w 0x61433d44cd8bfa 0x19ac337842f099a 0x74c338833d0676 0x1af40d48660885f) (w 0x1af407286b489d3 0x180a2a8c6670d4e 0xcfc35b4559951a 0xcec1218bfc8bdb)) (q (w 0x230c51545f59076 0x180e27c84e08bf3 0x148c07786130999 0xd6407485d7106e) (w 0x20fc1408287067e 0xad415b80eb1076 0xcfc41b43599226 0x20ec41f80fd099b))) (q (q (w 0x2fec15883588c0b 0xd6641d82870502 0xcfc41b84e9184d 0xd642fe883b0cc2) (w 0x92a1acc83b0516 0xd64434424b84b6 0x1474460857086b3 0x34c2f085dd0bae)) (q (w 0x20c442e460b8546 0x7dc57780fd0826 0xdcc52389430a4a 0xa4c305856b0b0a) (w 0x20dc41f875906b2 0x32c19f85f510d2 0x20ec19d82a301a6 0xdcc460894c8827)))) (q (q (q (w 0x2172305c5e10bba 0xb4c41881ef12be 0x7da308c83f0bbe 0x184407586050fce) (w 0x1e4459381f68c23 0x14041d0885d03e2 0x147430586110aba 0xadc4dd85d70492)) (q (w 0xa4c2ef84ad0826 0x20dc41f875906b2 0x20ec19f85f510d2 0xe86301885c856f) (w 0x20fc3088a710aba 0x26ec00381fd1042 0x134c152822b03d2 0x1d6443482b70182))) (q (q (w 0xa4c121883b0676 0x1ca20fec91306b2 0x17d417942b78bfa 0x177414981fd060a) (w 0x7f441d8319056e 0x178446441fd9226 0xc66077866e85e7 0x17621acc5790181)) (q (w 0x2fec1b983270b16 0x104e41d85250a46 0x156c47e823717f5 0x134c27845798bb6) (w 0x14041be80bf0aba 0x15e4292841317f6 0x21722bcc83b0b06 0x17842bc85839192)))))))) (q (q (q (q (q (q (q (w 0x2fe4489883f0bea 0x17f647e8bfa8b17 0x20fc2fa85e10b05 0x20dc47680730b07) (w 0x20ec4d585fc8c07 0xa5451b82d28bfb 0x7dc19d80fd056e 0x2ca42fe854f153e)) (q (w 0x20fc2ef80c109a6 0x23b4039858b0c06 0x2fe4489883b106e 0x7f42c588c70722) (w 0x244c41b88ed00e6 0x104c2fe454f97f2 0x204c2bc885c8bfb 0x101c3ac80bf0182))) (q (q (w 0x307419d82b70a3a 0x20ec4898bf90516 0x72450845798a9e 0x86c2c5806f0172) (w 0x101c292857917f6 0x153c1458207183a 0x153e5fc883b1226 0x20ec195832717f5)) (q (w 0x20ec19f854e8af3 0x20fc14a88308a9f 0x13c6278855c8b17 0x2084463850106fa) (w 0xefc0f946038946 0x158c2b384d5072e 0x138427285170a36 0x133c2c580fd01f2)))) (q (q (q (w 0xa54301885d03e2 0x20fc2f085df0bba 0xcec15b40f997f2 0x17d42af84d301f2) (w 0x1c1c41b854f0eb2 0x156a07cc83b1226 0x17340f9cbfb0502 0x260c2b98a4f118e)) (q (w 0x81c4fe43979076 0xdcc463850106fa 0x175c2ba8523087a 0x231c0f942079076) (w 0x81c2e684490b0e 0x3e4060839709a2 0x7f412185790e0e 0x153c41d891317f2))) (q (q (w 0x25a42e6820681f3 0x7ce41d833f1356 0x15cc46385cd0ab5 0xa1c0f984d11722) (w 0x26ac1d041f39076 0x81e41d883f12d6 0x20ec1438bd915f1 0xe5c501885c872f)) (q (w 0x1d642f085dd0a3a 0x153c07c81f30182 0x17d40fe891317f2 0x7cc06082070486) (w 0x1d645fc854f01f2 0x3e648981fd0486 0x23b20f9ca4711f5 0x7c42f0856500ee))))) (q (q (q (q (w 0x3044c18077907e 0x134442e855b040e 0x3e40fe85f51356 0x81e41d82870eb2) (w 0x17d44c1807715b1 0x20ec14380f903fa 0x134448982070a46 0x1ec266407789b6)) (q (w 0x23042b943979076 0x17d42f085dd0b9e 0x81c28e875903fa 0x177428c43a19226) (w 0x66c0c443bf8bc2 0x294c47081f70c0a 0xe4441b837312be 0x3e40fe8397067e))) (q (q (w 0x217457c82070a46 0x20ec143891300ee 0x178461440778742 0x140c57c84ed07ea) (w 0x134c1cb82f310ba 0x3e42fa828700ee 0x104a03bc83b107e 0x81e2bc88fb1042)) (q (w 0xcec15b82950975 0x20ec41f80bf0182 0x134c542885c856f 0x20fc121855f05e6) (w 0x209a179c0770bea 0x20fc19f88370c92 0x30441d8a5303ee 0x2fec15b84ab05e6)))) (q (q (q (w 0x81c20583b30a4a 0x1dc3ac85f5077e 0x22440f942b79226 0x17d42bc85e1056e) (w 0x81c1d3891300ee 0x1572103c91300ee 0x17d42f085011122 0x17f2103c583040e)) (q (w 0x244c2af88211652 0x160c10380771076 0x15e44c18432856f 0x81c15b80c11182) (w 0x7f42fa85e10bba 0x7f648980770eb2 0x3e41cb85f50495 0xe5c0fe851d03e6))) (q (q (w 0x3e448980770af2 0x3e619f86a680ef 0x21a20fec587117d 0x1de41d8c2500ee) (w 0x1dc51e42079842 0x6215bc7dd0497 0x2c00380570fca 0xe5e03b8a9285e7)) (q (w 0x1a0a1d0c07718b1 0x1d521d9c67b0b6a 0x12f41dfc75d0b6a 0x74e0e986708827) (w 0x1532219c07713dd 0x246a25dc0770a66 0x17da1eec18907ba 0x1dc50044cd8342)))))) (q (q (q (q (q (w 0x135603b8bdc899f 0x30226dc6c10cc5 0x161c0604425884a 0x13962b880c089c3) (w 0x163228bc5750181 0x157c2c845198abe 0x15363f280c08a37 0x302269c55f09a5)) (q (w 0x15bc060454f8ad6 0x159e2b480c08ac7 0x1322153c55f054d 0x1dc08d44c980ee) (w 0x15a62c280c08237 0x3022b5c0770b61 0x1084060441d883a 0x10b62af842c8843))) (q (q (w 0x302215c42b0181 0x15b406044298852 0x152e03b854a8adb 0x131a2b7c0770b8d) (w 0x1dc26144c780ee 0x15c603b85c88987 0xa92115c55f0455 0xa8406042a58abe)) (q (w 0x15ce2af88328543 0x240a2bac9290181 0x253c06045798abe 0x16162af8a308b07) (w 0x3022c3ca4b0181 0x253406041118222 0x163631a80c08b17 0x3022c8c7910181)))) (q (q (q (w 0x151c06042ff85fe 0x16c63eb80c08a8f 0x3022e3c8510181 0x5fc06045c98fee) (w 0x17364e480c082ff 0x28222e7c9470181 0x277406045d780ee 0x177e4ed80c08bbb)) (q (w 0x3022c7c55f0b1d 0x24cc06045e1930e 0x17f652980c08beb 0x302301ca450181) (w 0x1dc0c246059492 0x182e4de80c0830b 0x2b72308c0771171 0x1dc26c461f80ee))) (q (q (w 0x188603b87a089b3 0x1a52259c0770965 0x1dc4bc46358abe 0x19ae2af89b68c8f) (w 0x2d1233bcb630181 0x157c59446878abe 0x1b0e5ba80c08d2b 0x25a368cb9b0181)) (q (w 0x157c3d5409780ee 0x1c1e2af8b428df3 0x3052384cbb90181 0x248406047598abe) (w 0x1dfe5ac80c08ebb 0x6ca3c6c8770181 0x1dc39841b380ee 0x1e4603b88da8e63))))) (q (q (q (q (w 0x30229ec0770a79 0x1dc32c479d98ce 0x1e8603b88ea8cb3 0x1b762af80770db9) (w 0x1fc200cc55f0031 0xe4406047a580ee 0x2fe05f80c08723 0xe323d5c98b0181)) (q (w 0x1dc4a4438d8abe 0x115e22b80c08f5b 0x12021cdc0770735 0x16a4060448180ee) (w 0xc2618480c08b53 0x235a369c0770da5 0x252c06047af80ee 0x1da63b480c08f63))) (q (q (w 0xa7a317c62f0181 0xbda14fc55f00ee 0x1dc1a742f780ee 0xd3e30b80c080ef) (w 0x1c92060c1fd0181 0x71442d41fd8f8e 0x185e5c3824a8abf 0x92a3d9c0190495)) (q (w 0x109444947b58a72 0x9d4137800c8f77 0x1c6c29c87228f8f 0x1f7e3ac824a8faf) (w 0x176c2ec852301bd 0x1f86532824a81bf 0x92a3f2c53b0fc5 0x14bc38747f1817a)))) (q (q (q (w 0x1bc44a47f58e1a 0x202e3e9824a8fef 0x1ada409c4950235 0x92a40ac6990342) (w 0x23c44f4482390da 0x11b408d4831865a 0x20de23688129067 0x1eca2b7c51d0add)) (q (w 0x1c0241dc7590ffe 0xe343ef483f8676 0x212e3ac84d4908b 0x2146353833f0e01) (w 0xd6a42ac9eb0d4d 0xb0c3454859815a 0x21761a18b3c8587 0x258a41fc1ab107d))) (q (q (w 0x21963bf84250786 0x20c41b9811f0fcd 0x277c2ed835b079a 0x44619680bf0222) (w 0xba4418844d0a35 0xcb408888590bb2 0x1c04345866d0ca2 0x303c0d081a50352)) (q (w 0x2142088c19b0d4e 0x113633681a5036e 0x6c438081a101f1 0x6a40dc88508a37) (w 0x2cc02d852c90a3 0x207c38948698332 0x12c628d84b090d7 0x299435d8111040d))))))) (q (q (q (q (q (w 0x18c54c89c3167a 0x27a44ef812901b6 0x216437382e91062 0x20fc380832d067a) (w 0x12c40cd86a7181e 0x1bec62586c48223 0x286050807d0106 0x664083885d040d)) (q (w 0x159438785330142 0x20c607187bd0e0a 0x35c4e08a6b026d 0x51c0b2852d068a) (w 0xcfc07185651062 0x26a410881309063 0x4f419783310a5a 0x28405888310302))) (q (q (w 0x5a406b83e6865f 0x14b40cc86fb02c6 0x286050832f00b6 0x4c42ec82110579) (w 0x16c0b181690a5a 0xcfc05c80b310d2 0x2e3438542bd8142 0x15740fb84f50e1e)) (q (w 0x86403287a7127a 0x5e40998211041a 0x2bdc06d8b971352 0x14b437d86c515d6) (w 0x22403e80830e0a 0x28605082bd00de 0x1bec5758af71351 0x444050802f006e)))) (q (q (q (w 0x1a2a050c4b10336 0x28605081118a36 0x19b419f81b70e01 0x694353420d8142) (w 0x286050866d041a 0xcfc05081610ca1 0x5840dc870082c3 0x184a050c0a10ca2)) (q (w 0x1c020b0c3710896 0x4c42968c0f015a 0x303c38040ad8336 0x58c4ef8869041b) (w 0x2e402d80ad01c2 0x2b6088819b0166 0x1b143808643181d 0x5bc0b180db06b6))) (q (q (w 0x866088805b0336 0x1c041ad81691399 0x14b41b98c0f0876 0x86409c8131074a) (w 0x44402d83cf0336 0xc944ef42bd8156 0x303c09e852c865f 0x1e5403f832f0e02)) (q (w 0x4440cd81390262 0x41c43581f680ff 0xeac0a4819b0332 0x1c042998c0f0686) (w 0x15944ef87050e1e 0x1fc07180e10f7a 0x66c05682bd0162 0x1b1203fc1110142))))) (q (q (q (q (w 0x1dfa056c07d0106 0x4dc3a58ac11076 0x26e40118021043a 0x303c380835b0222) (w 0x14c24840238336 0x59401186c5043b 0x303c380835b02e6 0x36c3de8565015a)) (q (w 0x44403f80a701c6 0x8436240238336 0x4c4053c04f0192 0x66c15e80231482) (w 0x2e72011c07f0222 0x4440cd80bb065e 0xd6c0ba848e857b 0x303c38082bd013e))) (q (q (w 0x14b436280cd0192 0x4c401080230222 0x15d204fc07f0336 0x14c02781171076) (w 0x8404f800b00fa 0x1fc0cd81390262 0x8364ef820c813f 0x8c0cd82190175)) (q (w 0x3841064023813e 0x36c05680230222 0x8e088807f013e 0x277c4dc816b0301) (w 0x4440cd82e905d6 0x29aa03fc12d024e 0x27e05880b30aca 0x27c05681450abd)))) (q (w 0x1c044418c0f068a 0x11dc3d3806500fe 0x8c09681110336 0xd0c1d5824a841b) (w 0x1ffc0508c0f0fb6 0x1fa106c701041a 0x44410689e900c6 0x7f8046)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,123615100291544634567647238),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,11946385495),(11,14362820694),(12,1007731),(13,72541378640769807959719966),(14,8892371093803142553798),(17,6789090949591822942241),(21,1085481322133446801),(24,105565599522880),(33,10671284279),(34,8116963757031858372639),(36,544755279439118145865691332752),(37,6494024117452704669832),(43,1458299),(51,62871706577759590912499848),(56,963137300016918435932225585169),(58,355801964828868625),(59,563014831788482607),(63,8006576058456653348897),(74,936862535235526815),(75,111061009891360),(76,927837191354318991),(77,117658348617879),(79,35228436569034580907816840072040382600),(80,16978984993),(83,85222285762614),(86,716152614832693302),(87,1040445326866129038),(94,132499137585207),(95,1139531664957284466),(96,1139542660073562226),(97,8117414157133615882380),(107,139102785249468),(108,64469342855604394662855955021918552082),(111,9335137989766931775669),(114,4464575984431777832985),(115,544759207414955676838015410315),(116,1139531664017686696),(118,716158662482206859),(120,117657944973335),(121,1139545409993547963),(122,8523413693781327339694),(123,1067469673812541582),(124,12952453150),(125,13826007151),(127,8892375605649107108009),(136,10469425185),(138,47834259185689),(141,6174736416),(146,537328847096122237376208683148),(149,4462667441651053929332178511077516),(158,8117283551094550700171),(161,117570471193471488694116358),(172,7986405406),(175,8117513250619136376978),(176,8154420248466060157078),(179,121508115734677),(181,4482848325663525781442146834940040),(182,62871116281940435107168392),(191,1139522869333803122),(194,64878367170607),(195,5111711971772808855189187672096916),(196,17594266599438),(197,17044175241230),(198,66498004475292510776819745),(199,139102516641946),(200,544983387358937113),(206,247715023881977881),(207,16912441464),(211,8523413693780991525032),(214,86871888822305),(215,105563586428961),(217,292764765258981393),(218,105563317993505),(224,127008760782983),(225,105563720450081),(229,869298093518168209),(230,4219216619733198971018831429992583),(233,105563317084184),(234,477429391404818446),(235,91819019944070),(236,5313139700629523128342),(237,98416089710726),(238,124804368777350),(239,869298643206906003),(240,92918531571846),(241,95117554827398),(242,99515601338502),(246,139102651064474),(249,1139543212715114672),(250,105563720646689),(251,1753174),(253,1040455773166362759),(254,8855301948774091194429),(255,126455515512999),(256,4219246330294658346999938901188744),(257,1035947225669755014),(259,14362296430),(260,13282191719156867989543),(267,900821639964467334),(270,120956614992011),(271,117660227412057),(273,127006882013353),(276,102266259734699),(277,102266595065971),(278,8486466158038588162219),(279,105563719933982),(281,105565598990393),(282,131954281152569),(284,15906513073),(285,72541157532076592069476408),(292,132505983983792),(293,8188248174),(295,138554908549300),(296,139101778436253),(297,72846304049974937956704399),(298,69823804902845401987997718),(299,716134467521413152),(302,842216563175317526),(303,4058639516323945988113),(307,1139543211641364653),(308,1080969473349263407),(309,2271877479334687806636249575604240),(317,63472664173795650820104206),(326,5132046386646391757549858316468368),(327,549505682375188535),(331,292766964819157017),(332,1139531665762771132),(334,12550840443),(335,8121114734),(336,102816350888050),(337,102266662445202),(338,102266662445171),(339,98968060182643),(340,102266997989522),(341,9334921783996583198860),(342,64986551913254707258335368),(343,64987289796530653948436616),(347,15436038254),(349,7969808679346279465096),(353,702597279957565488),(356,563016481593237611),(357,67078129041473),(358,118208171524243),(370,4464621008332886638617),(371,1085485721589457035),(375,1040450275608494287),(377,12550561915),(378,1085497268072161446),(379,64878770217019),(382,31905204307911225325734336770589458568),(383,972895730905194610),(387,508967236334567438),(388,1139527816330846322),(393,8855364983772758269967),(394,1135009371148263485),(396,6862873374452841963543),(398,990907368890163222),(412,64987511238522682488291475),(421,113812876533899),(422,9335133486168177008844),(423,1139540460714762354),(424,1080990367291924544),(426,4462655047742924050855373231497355),(427,481917598943272974),(428,124258908258418),(437,14499591248083033849922),(443,1035914782559625239),(444,30238650343438),(454,102262836715574),(456,139102516559986),(459,68727396483131),(461,4169459605551006162992),(464,67078128787503),(469,138550948356150),(471,128102769434758),(473,138548666654744),(479,138552290533454),(490,1085481323139833991),(492,1085495068377948360),(494,292187400209862864409110765590),(495,62127709175878),(496,1135009370343432208),(497,1135009371148738588),(498,355825057190502431),(499,65287861012938631364616327),(500,36876296263881447094837295),(509,69520835398033164097740882),(512,66498668206754957038444558),(516,72845344589573134576918664),(518,131955691233486),(519,941365585442832528),(520,131955422773392),(521,76169927248248601179316246),(522,131955691233424),(524,7564079388915934544008),(526,118211795902578),(528,14295916658),(530,14430134386),(532,118211661160562),(533,14161174642),(534,963886882650996851),(535,10200817688),(537,67077591982135),(539,65289410557456870878118033),(540,124259243802738),(550,10200989729),(552,9335137985368885264541),(553,545000431937011782),(554,531473140380483606),(555,837743755846893657),(556,118210990121095),(557,977399330801049742),(562,7674777888649368551563),(569,4464643538427195088921),(573,96217871876129),(574,14564376728),(575,549504033107746847),(576,105560230199328),(587,15053106169082238533698),(589,1040455772629491847),(592,307039356319737415769300418588),(598,139104395829436),(599,139103053611165),(601,1080914493942530065),(602,67078129066063),(603,32437673631766),(604,463918595744325646),(605,508963937866866736),(606,355810211233259542),(607,1085497268004839597),(608,56826413324833400894414988),(609,6174736464),(610,9334998362782501650465),(611,6174670880),(612,5906235424),(613,927828394320977935),(614,68724845699101),(615,67077927714871),(616,1884387),(617,1859699),(618,64878904459323),(620,66528373153880),(621,76167639806980453491408912),(623,8523413693780991524998),(624,139104664068210),(625,36574175502955779451183151),(626,134155586912370),(628,86871083253793),(629,864758206584152111),(631,131953878491194),(632,72846340961487381704859846),(638,13282155690358707970088),(639,294663884419202946561789394975),(642,69823436013043914066174088),(644,70428415323580756971954324),(645,8855477611149120323718),(646,37783212007540648862769202),(647,65288672696703320975310984),(649,117658348617751),(650,702630269064978460),(651,134154512908402),(652,138554908508275),(655,98416425255046),(660,12483256387),(661,9335137995814782705837),(662,716156463526002742),(670,67077122220111),(674,36876591438802726049742880),(675,1139534964834394226),(676,4353724365611158724633),(677,508967238280806448),(678,842271545871089778),(679,134705409581170),(680,8486213926216240848926),(681,111611974123661),(684,460557220481958474452618706975),(688,114912522731674),(689,124808731189362),(690,132505379938449),(691,134705409843314),(692,139104664330354),(693,545000433077911608),(694,134704335839346),(695,1067421839351775292),(696,563017031415988284),(697,105561103163456),(698,118211057238130),(699,7600923335263932358715),(700,1103499570611110003),(705,124259109388402),(706,1139540462862499955),(707,1139534964968824946),(708,106108710928407),(709,124259646742642),(710,139104060350578),(711,1139543209493766259),(712,118761685827698),(718,15436013683),(721,66498890031615083761713286),(724,626470506182407361891413753970),(725,10469957660),(726,1085494517279621265),(727,810742502201876559),(728,120956816351346),(732,7896134310634646519858),(737,87418892345390),(738,563016481593196636),(739,1017931725769162866),(740,124259243827314),(741,563012083009683516),(742,8338770570322331451446),(743,1135031362992357490),(744,106104952594447),(747,64878568890427),(750,118761685311602),(751,134155586953330),(752,1017931727581429874),(753,62128313196576),(756,396364601467789343),(758,12952879134),(759,72845418363038630533013646),(760,105563720744993),(761,1022435327007178887),(762,128107534303346),(763,68724845707293),(764,4665399919244035815300198448881686),(765,67078330392679),(766,118211527385202),(767,549505682912428097),(768,62128581246993),(769,118207835979890),(770,128107534688370),(771,72846488431801645016768544),(772,1035945575932190859),(773,120958829617266),(774,14315123789751604543522),(775,56825306493165181198278795),(776,63229099958319),(777,66800678634040638034854036),(778,9297996769549643268126),(779,126457662619766),(780,14942313105852063088706),(781,5829734139372006260765),(782,138554908508345),(783,711604479279235102),(784,292764765259038737),(785,711649014735487006),(786,1035908187906162790),(787,7932964726946336424000),(788,1080944184179867760),(789,545000431937011734),(790,4169256924873861890073),(791,118207097659506),(792,936862535436583047),(793,702641815480746012),(794,14362271859),(797,80273610948728),(798,1139526168473084104),(799,114907085987872),(800,80273610948714),(801,5903674260600472608903),(802,864793390956265536),(803,67078330368103),(804,86871888756769),(806,391843406298734618),(807,680108418677530674),(812,68727396458543),(815,66526292607008),(818,7859263322892843270280),(820,684627416971264024),(821,1103500118286581875),(827,72544072541027535647064178),(831,8855148803294063091727),(835,138550948356211),(836,120960843423898),(842,1139543209829310579),(843,126454307086364),(846,119304595562528),(849,43432789884945),(850,562985691509030944),(856,14362001441),(857,8855473088859674198134),(861,62871263855890825760309384),(864,563012083009585200),(865,968361341126533234),(866,80273610948662),(867,1080950779504238625),(868,837749804301860922),(870,1040449725315334286),(871,927821796849270862),(872,1139528917520367730),(873,1080990366084055158),(874,396364600662482975),(876,544997684231471129),(877,47833453879321),(878,67077927714903),(879,8855401027960792629280),(881,114363102060679),(882,1135006073687965820),(884,116009685147786),(885,508932599234945041),(887,1044962121573064870),(888,995414828620832910),(889,13825335350),(890,98968060395688),(891,12685041819),(892,139104395829363),(893,716158662817660982),(894,7748434220419281494070),(899,837756400364838942),(900,124255217016946),(904,507612242114560930430376452250),(910,117660227149882),(911,508963937866752047),(915,111611974221965),(920,292766415130451997),(925,66498004470788910746787873),(936,837749804301860987),(937,126457662595150),(940,974963),(942,120960574931058),(943,864758206583922735),(944,932355633516232839),(947,53199119357152700186869899),(948,9298176944876993699954),(949,8855301933378646753310),(951,927847084542836783),(954,1080990361922691111),(955,4169428061659701960721),(959,120960709116018),(962,102265051373596),(965,869296444452053127),(966,8523368657785053610098),(968,292766415130460189),(969,131956832059503),(970,14832836817),(971,113813011112078),(972,977396581753471115),(973,563016481593065532),(974,1103502867535650930),(975,113262248255635),(976,66526628208672),(977,35667370426252419142180911),(978,1135033563760509046),(979,119311441690777),(980,68725382848541),(981,1139531664151781490),(982,67078129016879),(983,302093943761135730210118164512),(984,118761685434482),(985,7919788142),(986,67078129016911),(987,119311240405195),(988,977397681265098894),(989,968387179918213234),(990,116562259992721),(991,954876934080757899),(992,12886147129),(993,87421308575798),(994,4464621008333423632416),(995,810745251450986635),(996,1135012667535400991),(997,1135012667468292127),(998,460557220482111602338044436512),(999,14765670539),(1000,126458199482487),(1001,16108011631),(1002,15436791927),(1003,113262180819002),(1004,974935),(1005,1753207),(1006,1884279),(1007,8188223598),(1008,113257885909039),(1009,1425454),(1010,11677851755),(1011,118211527385238),(1012,1139522869333844115),(1013,247715573772001294),(1014,132505983885488),(1015,120960373588107),(1016,1085434587788042295),(1017,562985691509096479),(1018,16107036726),(1019,113812741693455),(1020,851266649557827642),(1021,968387729405624455),(1022,1085481323139809415),(1023,14563532854),(1024,14094540954),(1025,86322065752122),(1026,1134987379708313724),(1027,864771402066083904),(1028,1040449725382910154),(1029,131956831371382),(1030,139102114128026),(1031,58337054090517623562469515),(1032,118211795427475),(1033,14831779872),(1034,86871888445473),(1035,292764214429425678),(1036,13825400910),(1037,963857192078991494),(1038,117658348347422),(1039,67078330368087),(1040,16980353224),(1041,131953073274998),(1042,14362026038),(1043,391843406298734606),(1044,10604175390),(1045,120956615057555),(1046,534852967607865303783185719431),(1047,7600896314770914394139),(1049,14563377184),(1050,12885876800),(1051,14832836640),(1052,1139543210634641553),(1053,14563565622),(1054,1085494517078286505),(1056,121508719665298),(1057,16912441398),(1058,102262299803702),(1059,131951999442974),(1060,113260301770782),(1061,7718420539),(1062,8486340029205837258813),(1063,927847083804196911),(1064,3624149009),(1065,8855274911783164182555),(1066,711598430086184982),(1067,116560246309013),(1069,7563885732483294199948),(1071,68727597850734),(1072,132505111175335),(1073,837768498281513018),(1074,990910129548935282),(1075,8486340030308973068315),(1078,16107552879),(1080,66528238559257),(1081,1040445877024571527),(1082,113804889874447),(1084,810742502202261534),(1086,517946946456313882),(1088,972895731307823254),(1089,12886417581),(1090,7084382987553988771984),(1091,131955220668463),(1093,62128312811537),(1094,118211661627592),(1095,65289669010057027776749704),(1097,115462546604170),(1099,65289410570967669760229511),(1100,1134993975368638494),(1103,455612715245090992391564951686),(1104,105560230273079),(1105,113813010727054),(1106,508942495779250208),(1108,1139531666165301427),(1110,4353724365610353369110),(1111,806209208243904534),(1112,69823804979456633365446790),(1117,435806883542358030672054009992),(1122,1134993977985957921),(1123,132505379938511),(1125,968361341193633816),(1126,7969961829221736317074),(1127,8892393606303452627088),(1128,120959836332171),(1130,1040455773166624934),(1132,113813212414094),(1134,65289410719586457463455889),(1138,121503618818080),(1139,139102315430088),(1143,4464643520833666670617),(1145,35737886392352),(1146,139100838338653),(1150,139104060407989),(1151,1139543210836074669),(1152,35738154893344),(1154,114907085996064),(1156,120960373448861),(1158,37783433413509929845137468),(1160,1135009371282956318),(1162,9297875170711779197052),(1164,131957033410728),(1165,531473140380385302),(1166,1035930172098207758),(1167,968389382498336903),(1169,66526359715872),(1171,10201276503),(1174,1040449725315760270),(1176,14362542169),(1178,7084252354570109820987),(1179,7600896314764337471503),(1181,995413729243439254),(1183,936862535503896711),(1185,118211594494102),(1186,72846488431799445993488416),(1193,118211594018951),(1194,553960348433203222),(1195,130305752514731),(1197,4243142982560129671199),(1199,127007620407462),(1200,139104597278893),(1201,120960373604556),(1202,9335137995265295384776),(1203,544971293066723360),(1206,864776894657339417),(1208,265729972281516054),(1209,1135039612752363721),(1210,1040449725517127830),(1211,62871780463815627778539664),(1213,936862535235395729),(1214,626464157735231702525732356240),(1215,64382089016960390979043464),(1216,7932964730244871307328),(1218,8892199937224012447774),(1222,55616491349509745386070151),(1223,131955220422710),(1224,62871485144761566481203340),(1225,1080990919330291919),(1226,932356186829086859),(1228,508963937866612783),(1229,118761685926023),(1232,102258205646891),(1234,8486475169637500305608),(1236,98967590600758),(1240,15906521293),(1244,869298643206905910),(1245,139102986346675),(1247,3894678253593903689401101198688392),(1248,139102986313901),(1249,932325396946477110),(1253,869295894763380881),(1255,995414279334748358),(1256,68725651472416),(1257,124806650757288),(1258,544755278406032920444406988938),(1259,4464503914743112024095),(1260,98967590600871),(1263,869293696008462390),(1266,1040450275608510671),(1268,869296444452053046),(1269,17594266632214),(1272,1040448076047851662),(1273,9335092949373081411738),(1274,995413729243398294),(1275,562982392370028573),(1276,65288783476248604570755208),(1277,1139544862251253964),(1282,927828388281180175),(1285,139102315413658),(1289,98967590600810),(1290,927840490828922958),(1291,103916332540050),(1292,1035941169227751463),(1293,15435948079),(1294,4058499894839288782865),(1295,12483256435),(1296,95668787273871),(1297,810742502202146832),(1298,517946396499173398),(1299,4612230989720387518496),(1303,698105774689484831),(1306,1040449725382910157),(1308,126451890642983),(1309,972895731106177177),(1312,4239479217460481894408915371786376),(1313,1085494518957662409),(1315,132506990485680),(1323,869298643206905995),(1324,968389381894381703),(1327,292759816382890001),(1329,302093037177474018723880124459),(1330,13825335343),(1332,534854176828936409132123234440),(1334,5903674262249740050567),(1335,4868293345967603203088656224075916),(1336,127008761258150),(1337,1139540462862295195),(1338,545000433883217976),(1341,1040445877024596103),(1342,7895918115853844078618),(1344,14832697501),(1345,132505043869835),(1347,1139544862318362829),(1348,8117513196186397573151),(1351,1139543211641249949),(1352,562985691509096480),(1354,83015275634714),(1355,1085494517682217105),(1356,53199119357155448965939336),(1358,711652314142883979),(1359,1044962122311327951),(1360,4612230989720387510304),(1361,64877025058838),(1362,111064097464474),(1364,72846340893923491622494343),(1365,62871559003796005113151628),(1366,121510599155912),(1368,6862481561285260869664),(1369,35738154827808),(1370,64383048328715367900954771),(1371,391843957598208031),(1373,806192165813674015),(1374,3210089283435748392991),(1375,14564376781),(1377,644062579161038879),(1378,16107815023),(1379,126457662529583),(1381,15436013655),(1382,1080912294382583840),(1383,1139543210835968173),(1384,1085466478256726161),(1387,8854941606369753817114),(1391,3209999211442194341917),(1394,35737886392351),(1395,4095469949128779497487),(1396,4095469949128779489295),(1397,76472675437228434505547921),(1398,8744679993739030749206),(1400,1135039059975954544),(1401,7859033637662647066764),(1402,55617266144289887205113992),(1403,76472675473257231524511897),(1404,1085494517749383337),(1405,1085481323140030609),(1406,1085494515601842257),(1407,62870046285209169762017416),(1408,7084234334673706606614),(1409,4464575972337149952047),(1410,569500175105554534359414202398),(1412,1085481322938507406),(1413,138554572234864),(1414,8154420235271450837128),(1415,113262583201849),(1416,810742502201499705),(1417,810742502202245148),(1418,1080962878159519856),(1419,5866771765803084726378),(1420,1135039612819316912),(1421,927847086958428193),(1422,864793391291850816),(1423,837755296490463263),(1429,16912957563),(1430,113262180917326),(1431,4464643547224429158422),(1432,869296444452053111),(1433,355810761995796494),(1434,12483256440),(1435,102265185591326),(1436,12483272827),(1437,138550948356203),(1438,12483256374),(1439,16912449655),(1440,138549069307934),(1443,12483223610),(1444,105563720712225),(1446,16107102320),(1447,126454038716440),(1448,102264782659642),(1449,869293696008462448),(1450,86871620321313),(1451,465519862336850895076083253388),(1454,131953878589552),(1455,85214298890262),(1456,126456320450662),(1458,126456320417850),(1459,1040450275608486038),(1460,968390482211307670),(1462,66498041368780108440174737),(1463,58337459990950886725853323),(1464,105561304514670),(1465,563016481592803357),(1467,435805674616520401644369838214),(1470,138553901154415),(1471,1135024762164027481),(1472,126456320352314),(1473,648576623611994127),(1476,1080966173405634672),(1477,131955757547609),(1479,864793393237540897),(1482,9335020891779043483802),(1483,55616380669045303061651592),(1484,6641602569793717756041),(1486,56825306493165181198278796),(1488,139102315061402),(1489,1035933478015516705),(1490,7084261373319203307553),(1491,62871558931738411075223692),(1492,126456723005504),(1494,1035908187906162799),(1497,1085484072322023622),(1498,4612235521357964083229),(1499,126454441304094),(1501,5756041752418271633441),(1503,76473561092630749182853276),(1505,968384983914987671),(1507,65289853522512868277403784),(1510,4243016880121228550169),(1512,8523413693780991402118),(1513,954879131560116373),(1514,534854175943384603354314457224),(1515,974954),(1517,5866722220709424185450),(1519,118761685377159),(1520,105560230076447),(1521,927847086018904097),(1522,79171951271969),(1523,105563720335393),(1524,105563317682209),(1526,113262583472192),(1527,1035941176878686272),(1528,126456723071040),(1529,102266997989527),(1531,475421871420022898149662179361),(1535,534846318626551399663375892616),(1536,247715573772009497),(1537,1080949679992610849),(1538,8006855318471485612167),(1539,85214298890254),(1541,2914833287466285522969),(1543,86865781112865),(1547,13825409135),(1548,138552290541679),(1549,113809789403275),(1550,1085497266461343889),(1551,4353895519991332724758),(1554,1581102),(1557,1302574),(1558,66496823744058005491163275),(1559,1531950),(1560,62870636662092568835793031),(1561,78617229123606),(1567,1040449725315334291),(1568,36574396877382818128584736),(1575,720663362091008142),(1579,14362271850),(1581,1080969475833340078),(1584,544971293066715168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c0b186430d89 0x1fc0cd852d0266 0x1c04607811100b6 0x8c088806313d2) (w 0x86611b8334841b 0x2c41a1850f173a 0x303c296807d028e 0x444050819b0692)) (q (w 0x8c08f820d00fe 0x2c40538176857b 0xba417589df1372 0x29e08f81110336) (w 0x8c05382bd0e01 0x313c60740a7841a 0xaf6088819b014e 0x36c15e80ad181d))) (q (q (w 0x1fc0cd80a70266 0xeac40f42bd8222 0x7dc19d85330142 0x1c3c058871317be) (w 0x2ec3de87050aca 0xaec15e870113be 0x29c09980e3041a 0xcbe088807f0336)) (q (w 0xdcc3f3881f03ed 0x13c19d87110756 0x14cc19786c500a2 0x1ef42b287050e1e) (w 0x1c4c4dc80bb0162 0x1c0417589e913be 0xaec07180db057a 0x1fc10680a70266)))) (q (q (q (w 0x444050819b0046 0x1b141dc83d68047 0x38c06d823d06e6 0x66c24a817902fa) (w 0x41c301407f8222 0x26e43cd8701181e 0x4440508715060a 0x1b140288710814f)) (q (w 0x5dc07180db06e6 0x2afa028c1110336 0x5e4053c613014e 0x2b408080db026a) (w 0x26e438082ed181e 0x66c0f5807f00a2 0x4d2028c7130222 0x303c0568101014e))) (q (q (w 0xae419284950e02 0x26a40708b9d02f2 0x1c4c088819b00a2 0x20943ed8a7480a3) (w 0xb5409784670dfa 0x34406789b906b6 0x303c36287010192 0x1c4c02886fb009e)) (q (w 0x44405087150336 0x29401b802f0072 0x146011809d0146 0x4742968a810279) (w 0x1c0460786fb0332 0xe4088819b1372 0x1440118037005e 0x474307852c80ff))))) (q (q (q (q (w 0x4440cd86fb0332 0x1fc0288023005e 0xe4540811080a3 0x277c1ad409d8046) (w 0x4440cd80e10252 0x2a44f4835a814b 0x29404e818100c6 0x1fc0288c0f0e02)) (q (w 0x8e088819b0046 0x113401188510ca1 0x176417d82a28047 0x2f45a340519376) (w 0x20842fe852a80ff 0x7dc3ee807f04ce 0x155204ec5a10b4e 0x28e2052c6050bfa))) (q (q (w 0x1af450e81ef05ea 0x1f942eb87290686 0x1f8c3d086610f02 0xa0c1408271035e) (w 0x125404e852504b6 0x14940fb8a470956 0x149441080a51042 0x29e04e824a814b)) (q (w 0x2a659a821f1245 0x2a4053865f182d 0x103c0d7877f03ee 0x23fc1fa88c70aca) (w 0x99c1958237148e 0x163405285db151e 0x4ec43e40a58a4a 0x2a61a285f0814f)))) (q (q (q (w 0x161421f80a71415 0x291c182882112c2 0x2942c782370a4a 0x1f940548966814f) (w 0x1c5c11987230496 0x27400c80a70e52 0xcc419083050d2a 0x92a04ec0a50b1e)) (q (w 0xa040f940a79436 0x14fc12540a98a4a 0x1c5c0d8868c815b 0x44627c856a81a3) (w 0x1f920f9c7e50495 0x96c479420d868a 0x4d410b8b0c843f 0xe435d42718896))) (q (q (w 0xa0e145856506e6 0xaf6005806d0946 0x6b2176c28b1071 0x27432482ed057a) (w 0xaf625585f10142 0xbd63c5802f0271 0xc8617482eb0019 0xd6c09c83271731)) (q (w 0x112c17a86230642 0xe4100432b8886 0xcac2b283730506 0xbb414582bd035a) (w 0x28404e819b0c92 0x86c09c42018be2 0xc9c1248557001a 0xc841ad85d31082)))))) (q (q (q (q (q (w 0xcae0d086328493 0xa0c58680211175 0x924036832b005e 0x28404e8201035a) (w 0x17c4324828b05da 0x42036c2bd0336 0x12ac03642018352 0x7c453886b480db)) (q (w 0x14458424983de 0xaf629a84ce8507 0x2cc4c883ad08c5 0x74c0db896c85db) (w 0xcbe00c84ce8657 0x309415ec5bb0579 0x2840d0868d0d36 0x255c1f940a18676))) (q (q (w 0x204a198c09304b2 0x32c30143ab8046 0x171c1ebc4390e12 0x29d419d87c0881f) (w 0x11b43d387130fba 0x134420785df0af6 0x2d2226c4251002 0xfe4387865115a2)) (q (w 0x13401184c707ee 0x1b141d1870500a6 0x11342ee859105fe 0x20041b984950bfa) (w 0x10942c1848f0aea 0x103c21c82a10b92 0x1e742ef42ff89a2 0x1772226c40f0872)))) (q (q (q (w 0x8c0ae85cd1066 0xeaa258c495081e 0x13e62ee83ab88da 0x1b141a0828305fd) (w 0xa84212880109f2 0x12c42c5840f0872 0x10942f942ff889a 0x43442a444d85fe)) (q (w 0x4ec011844d01d6 0x2b32226c425091e 0x1c141c784e70aaa 0x1edc1b989b1076a) (w 0x145c1cf846d088a 0x324067846b0f62 0x123c02a844d0d8a 0xbfc21280230efe))) (q (q (w 0x13421cfc3ab071f 0xe7c17f842513ca 0x210c24a85708757 0x1c54540868b0622) (w 0xbfc26883811042 0xc461c7839f0b22 0x27dc35387c30235 0xc442bd85170526)) (q (w 0x125421280230dfe 0x1c54540868b0f62 0xbfc26883811042 0xbfe1c7839f0b22) (w 0x1a9c25e83410dcd 0x3ac01182ff0686 0xeac382839f0f62 0xc461fa84c885ff))))) (q (q (q (q (w 0x1c121c7c0f50b39 0x29d21cfc023159a 0x20941cf43ab8afa 0x11165dd8806873f) (w 0x305a019c0330261 0x14bc125444d88de 0x9dc2d78a148963 0x24d439f44f9958a)) (q (w 0x14dc125450f862a 0x14ae2da824a8a37 0x92a296c6110fc5 0x11bc2a245558b2a) (w 0x2045d2455f85be 0x2edc125457183ea 0x1616423824a8b07 0xb9e17387bf1765))) (q (q (w 0x163604087bd07d9 0xdca2c7c93108a9 0x2364269895f0842 0x13de01084f70dc6) (w 0x16be026805502f1 0x17363f187e51705 0x19022e9c1c51859 0x1ecc21045f38fca)) (q (w 0x183e595824a8c0b 0x19fa0ecc1d90d6d 0x136e0c4807309b6 0x1df2308cb410495) (w 0x1c3432d87730eee 0x1f8c134861109b6 0x1e3a134c1f50fa6 0x1f5430744db96fe)))) (q (q (q (w 0x3ac13483410fa6 0x15b44fd42698faa 0x1f4c134824b00ae 0xfd446c8421118e) (w 0xa41f984830dc6 0x1f5406681170042 0x14b41a0833084d3 0x2e022eac5d50472)) (q (w 0x92c5be8ba90d4a 0x12fc116825904b6 0x8e611c8330845b 0x96628783150e2d) (w 0x9c1a082390459 0x14b437180210052 0x15e400c84150baa 0x9c0fb8269085a))) (q (q (w 0xa41f984830dc6 0x1f5406681170042 0x18ac3c0422d83ea 0x105c075822d0473) (w 0x622116c7d503ee 0x18ac35e86610ba2 0x1f540fb841701d6 0x27041ad4269845a)) (q (w 0x1ae155832d00d6 0x1f4c035833b0c1d 0x2754071811f118e 0x8b4134819b0c92) (w 0x1b8c46c80050136 0xa41f984830912 0x1f5406681170042 0x1ef43e9860480d7))))))) (q (q (q (q (q (q (w 0x1b8c3ea806b080e 0x9c27b80cd022e 0x1ae06681170052 0x188a04dc1c702f1) (w 0x694337422d8402 0x167440542698d52 0xc5600c86e911aa 0x106c5d9842509a6)) (q (w 0x92a198c06b08c2 0xcc44ca886d071e 0x6420d84611766 0xcc6035842509a6) (w 0xc521c7c0191015 0x109426983310776 0x804619431580d6 0xc5446386e307e2))) (q (q (w 0x106c23080cd01d6 0xc5603583310776 0xf5420acbad0495 0xc54405859d0032) (w 0xed41b98019019a 0x1ba446a859d0836 0x109426983310776 0x23542ce858300d6)) (q (w 0x134c19883bb0dd2 0x1ae03584250032 0xc560cd85af0be1 0xedc0268ba706e5) (w 0xcc63de80810b1a 0x421dbc8c70dc5 0x4345e841b38366 0x163c0fb448980d6)))) (q (q (q (w 0x170a25fc41701d6 0x10c12582cf1436 0x12fc07584d30912 0x1f8a244c06b0086) (w 0x2544bd86690366 0x122420e88c705ce 0x10c25f810d08c2 0x30aa04ac06b019a)) (q (w 0x22bc02b41b38c42 0x3ac04a85e50913 0x101c0d98650812b 0x1184362808d07e2) (w 0x6ce03580cd021a 0x44c23883110dc5 0x25433681b303ee 0x260204ac7c1019a))) (q (q (w 0x6ce04a806b0776 0x1c040d9811503ed 0x25620b80950ce2 0xd14362862d0fc5) (w 0x33431489811196 0x2541dd806b021a 0x9c27b87d4812b 0x33408984bf0052)) (q (w 0x9e035833f012a 0x19042d3805703e5 0xeec1a286c50a3e 0x9c083810503ee) (w 0x228a013c06b019a 0x2560358193032e 0x26ec1514027804e 0x92c082c0571656))))) (q (q (q (q (w 0x2b605686248227 0xd0c3a885f30495 0x456066806b068a 0x1ac4312841d01e9) (w 0x4542d085a70b4a 0x1ac066834503ba 0x13da08ac0270046 0x64e08a80290dd2)) (q (w 0x1f8c1a18a1b0225 0x120c2d38193068a 0xa408683f303ee 0x1ac06681150122) (w 0x252013c0270046 0x1aaa013c0270776 0x11dc3dc40298c3e 0x544249406b88be))) (q (q (w 0x2ffc28b40958776 0x112c08e80e10b26 0x252066c17d02ee 0x71c42d4095804e) (w 0x5443d3811380c2 0x1408781170242 0x106c54087ee822b 0x45c089803d06e6)) (q (w 0xb12089c005021e 0x164411584ab0a32 0x16c19e82908243 0x2dbc52b817700be) (w 0x43c0e381230226 0x203c1904113800a 0x43c0e381130272 0x2472089c115000a)))) (q (q (q (w 0x64e3f184d30506 0x64c2e3878d09a1 0x132c02c83c50676 0x272c3f1809902fa) (w 0x96c136805f0462 0x3320cbc1c706b6 0x15d419d8ba1009a 0x64a066c1c7084a)) (q (w 0x5c424841938772 0x10445e183b082e3 0x64c0b8817d1502 0x38c08e80cd0676) (w 0x9cc10a81cb04b6 0x47c1ad80e1001a 0x9cc3f184cb038e 0xd6c0cb800d0396))) (q (q (w 0x45404a81c7022e 0x44c07180e1023e 0xada066c005021e 0x14120b8c7e3110e) (w 0x104452b81710702 0xee4114805882e3 0x15c0b8837300b3 0xcf418b83290132)) (q (w 0x45408e80e302de 0x140878117012a 0x33418b8a170226 0xa1410e80b0822b) (w 0x295c0b9816f022a 0x71c089811d019a 0x3360a88005021e 0xa1c1ad832d1631)))))) (q (q (q (q (q (w 0x4e2089c1c705d6 0x1e9c1b989a50882 0x2640a88058822b 0x86c08a80610812) (w 0xcec08985030a0e 0x71c0f382eb050e 0x5440bb4059867a 0x27e43d380610133)) (q (w 0x44e0708005075e 0x1e9c1ec80610301 0x384002803f13f2 0x4e41d1812080c3) (w 0xdb41b784790092 0x34070811300c2 0x2dbc19d828b0502 0x262024ca57038e))) (q (q (w 0x12408f832100be 0x254066805914ae 0x1408b810f038e 0x288c10080748093) (w 0xaa43d9843880b3 0x1f8c2a081dd0676 0x1b1431d859b0d9e 0x17e19e80490212)) (q (w 0x8fc28b848502ed 0x1fb425288cf0c3a 0x1a411f88ce80c3 0x18400c87e0812b) (w 0x2a645f980950302 0x1e2c19480a90676 0x17c08b87db0042 0x47c0e3833d0fc6)))) (q (q (q (w 0x16450a405f8246 0xa2c14089850012 0xba402480eb00be 0x45c46a85f880b3) (w 0x2cc44f489d913a6 0xba416a80eb0012 0x18608481e280bf 0xc7204ac7db0c1d)) (q (w 0x1adc32d84a50352 0xedc04a85ef0fca 0xcec03081170042 0x1f8c02f83290152) (w 0x71c02c8027067a 0x102202cc04901d6 0x2caa02fc1c90516 0x1f9435b4061853a))) (q (q (w 0x824288824a8153 0xdac31b824d0dd6 0x152c4cc84d70a42 0x131c131839b086a) (w 0xb1c00040cd9116 0x1cb462084dd114a 0x2664288833b0496 0xd9c12187e50a96)) (q (w 0x1bac38c836906ca 0x1f940668357049a 0x603782630486 0xd7c3f187e507d1) (w 0x33638c852906c6 0x44e35680fd1545 0x20242ad83c70f4d 0x9c5b3411585de))))) (q (q (q (q (w 0xcf4066411d93ca 0x14a43f8411f8676 0x48629c83410e32 0x1ed40b8c59b0e99) (w 0xf9435641738e82 0x14a41a1835f06ba 0x1d0409087e302e6 0x231c4f980fe8243)) (q (w 0xc0417d8503031e 0xa743a7809d0dea 0x48429485b500ae 0x64e229874282e7) (w 0x5cc08f817116e1 0x3320b9c3410fca 0x5c40898173068a 0x1e9c1ff8a348227))) (q (q (w 0x1bc40b4197823a 0x44c3a181970ce6 0x6ce08f872d0242 0x4ec09f89d50d21) (w 0x111c20389eb03a2 0x23641f887990886 0xe140d9845b0f72 0x68c0778183023a)) (q (w 0x44c3a181970ce6 0x1cb409081730e32 0xd143564113823e 0x44e0b980cd0226) (w 0x47e540814d02f5 0x14aa089c1130e8d 0x2a5449d41218a6e 0x65e3d186ec82e7)))) (q (q (q (w 0x146c0d1c3410a51 0x1d1c08987450b4a 0x16943a38537032e 0xd8c1ae81130e8a) (w 0x1d0433b81928227 0xd841af835d07be 0xb3c075874d0e92 0x1cb416f82930226)) (q (w 0x15c00c85e50e9a 0x64c3d187448327 0x1d2429a836306ba 0x14d412585e50226) (w 0x1bb40b881130e92 0x3343a341938676 0x1d1a066c1a30326 0x1d24066824b0a5e))) (q (q (w 0x2022066c1710226 0x1c0a089c11d0f2a 0x107c55a40cd819a 0x119c2218b6882e3) (w 0xe1436a81f68327 0x69435f419786ea 0x6dc39f833f0347 0x1544738b2a8367)) (q (w 0x33c1c581db02ba 0x1094301894308d6 0x90c411405580ae 0x8061a186b883a3) (w 0x442104cbed0495 0xfd4261421588da 0x56c0ae86288437 0x2b1461f87d282b7)))))))) (q (q (q (q (q (q (q (w 0x8a63268764843b 0x1ae2115cb890495 0x1d92118c69b0342 0x32409d821d15ae) (w 0x8c412581550d72 0x33c02b8155029a 0x8ec3c34155969a 0x8ee33e878705c6)) (q (w 0x8ea11fc1a50d71 0x40c06585170af6 0x10ac0aa8b4d0c06 0x92c1a2886c8477) (w 0x32c30e8516849b 0x36c0e484370272 0x18c0b542638072 0xbac0938b53162a))) (q (q (w 0x145a093c1c905d2 0x9e4411424f849e 0x32c127832506b6 0xe413181270c26) (w 0x1e82093c1c901b6 0x12ca0e4c495047e 0x19f4093865d0352 0x12945408af10392)) (q (w 0x12544008b4d1742 0x1e1c2158155091e 0x49e11d87650d72 0x8fe34d823112e1) (w 0x1ae407e8725024e 0x1e22093c23b0eca 0x31840fe830d1742 0x1ae409387390356)))) (q (q (q (w 0x1e1c392842b02aa 0x7f63d08786824f 0x123c127c4950f41 0x1d94215815504c7) (w 0x300c387823b0f0e 0x8ee21581551742 0x1ce411d8af10499 0x49c19f8127169a)) (q (w 0x1b1c39c41278e1e 0x2d340e88c2e8477 0x49e093824d85e6 0x92a136c1ab0401) (w 0x2c28f8b4d043a 0x8760938b89000e 0x6163be81850e49 0x72433e81c70c25))) (q (q (w 0x1ae20e3c7650f0e 0x6ac0fe41c9847e 0x1c940e481c70e72 0x3f424784951002) (w 0xd143b2870f0d72 0xa9415881850fc6 0x2c28f80c5169a 0x49c0698155000e)) (q (w 0x150461740c5843a 0x1d940d48826830b 0x19741a286b9084e 0x22c4f887d2838f) (w 0x228a045c423038e 0x7bc27941c78906 0xdf41f882d3074e 0x71c24883b506e6))))) (q (q (q (q (w 0x22c03784d30fa6 0x3f42118127169a 0x1d940aa83450d72 0x15c5a6824b084e) (w 0x1c92045c70f01a6 0x22c38782950682 0x15c411408b824e 0x22e0458b4d01a6)) (q (w 0x49c00c8b4d1045 0x123a0e3c34501a7 0x8d451241c99502 0x7be09380eb0e4a) (w 0x36c33e82dd1799 0x49c39c81ef01aa 0x3140e386b90e4a 0x34c19e81550116))) (q (q (w 0x202c4c982288117 0x8c442984d30032 0x2d340e386b90116 0x27d2045c70f024e) (w 0xd0404540c58206 0x2d3409380191046 0x9345a6822a8117 0x22c56240d3824e)) (q (w 0x6241ed84c881ab 0x34e06a80d2824f 0x2260df80890331 0x186206ac0cd0941) (w 0x3340014155819a 0x6fe06684968007 0x1c20a1c0cd0285 0x56c3014071819a)))) (q (q (q (w 0x1094409848e819b 0x71e0d585dd08da 0x9bc13a85c91629 0xc4c0e684d10fc6) (w 0x239c32e84010792 0x1a8c3c984a710ca 0x1d5c1ba838b0f12 0x1e9c48f846b0f52)) (q (w 0x67433e84590212 0x71c09d81530d36 0x18bc19d87390306 0x109438785dd08da) (w 0x1b1c12e419d8402 0xeec3ab83430d72 0x334314849301d6 0xcec39c819d02b6))) (q (q (w 0x1ce2066c0d3084a 0x23c31440d384da 0xae1a0802a82b7 0x11ca024c00b0091) (w 0x165c597419d8b32 0x7362d087ac838f 0xfea0f7c53109c5 0x16642af41fd9596)) (q (w 0x876414876a8403 0x1e62114c7dd0829 0xe1408e82e70876 0x8d636e80168457) (w 0x1f3a11fc59d0495 0x2edc463841b02e6 0x167450f824b0fa6 0x17c41a0813b07de)))))) (q (q (q (q (q (w 0x23c1dd892d067a 0x103a0b9c15102ae 0xd040b9824d89a2 0x228c04783bb125a) (w 0x27aa0b9c08f0776 0x220c01f82fd01e2 0x176c10e833303ce 0x1e5c07b87bd11fa)) (q (w 0xfe082811707de 0xfe01f83710699 0x7a444f89270991 0x11042ec8bbf0572) (w 0x2a0c46381cf087e 0x1e5c4738821007e 0xeec04783ef07ea 0x2c08b815d0276))) (q (q (w 0x55c19e85f1000a 0xfe0b981f702a2 0x1afc34288991769 0x85c09a40f18d56) (w 0x29f421d84410cca 0x3c60e7842101e2 0x9c428989271235 0x73c07887cf0f2a)) (q (w 0xdd43cb8a83118e 0xeec04783ef132a 0x1400581170276 0x7dc3ec81570be2) (w 0xfc12c8b2b02e6 0x3c619e815d02a2 0x136c2e589eb0d6d 0x7dc3ec891b1716)))) (q (q (q (w 0x1c342e5871481ef 0x3dc0148ad701fa 0x133438a402983ee 0x12c411c40f78d16) (w 0x1f6456b80f701fa 0x122c20b85851656 0x9640788029092a 0xdd43ec803f1656)) (q (w 0x23c1f783f5132a 0x4ec0b981f70776 0x55c19e85f102ba 0xeec04788a302a2) (w 0x1c8c55087808053 0xfe3c1870d0e6e 0x23e101879507d9 0x114a078c4cf0045))) (q (q (w 0x7dc01184e90b4e 0x204046841706ea 0x3de1dd84931836 0x5ce1f081a91221) (w 0x7dc2d3833b0da6 0x142b882ab0046 0x19245798bb30016 0x11c046808116aa)) (q (w 0x3dc1dd819b1836 0xea423240478052 0xbac510895e81ef 0xfac07b83a5026e) (w 0x2d54324834b06fa 0x1408b80470ae2 0x20401483bb0016 0x11e0cd8c1b011a))))) (q (q (q (q (w 0xa400284d309bd 0xa43f18019014e 0xeec02385750b42 0x286c3d940478046) (w 0x15d424881130b3a 0x3de01487e30776 0x1c3c38683fd0001 0x75405440018ca2)) (q (w 0x1bc01482070fca 0x7dc0238c1b011a 0x156459b411381ee 0xa43f18113167a) (w 0x11c60d808d0102 0x25a089c0f703ee 0x80c1d18bd5124e 0x45c0fb804713e6))) (q (q (w 0x2c60d808d000a 0x2084249843d01ee 0x7561dd84910956 0x80e35c86010c95) (w 0x2ecc1018ac30001 0x12ac19d81cf03aa 0x23404080290fc6 0x3dc0fb80471836)) (q (w 0x124c248843d092a 0x46a000c1130776 0x306c0378827104a 0x125407b81f7008e) (w 0x1ada023c3bb0922 0x11c35f881d0cb2 0x23401487e30002 0x92a000c0f71836)))) (q (q (q (w 0x103c3044047943e 0x1344000815d008e 0x11e01487e31436 0x2062ce840f0fa9) (w 0x1c3438782f70dfd 0x13440408046811b 0x92a023c00102ba 0x2a0c32440f7966e)) (q (w 0x44e000815702a2 0x57426785bb163d 0x55c08982310a6a 0x8c01487e302a2) (w 0xaa428b41cf8002 0x10843e7844902c2 0x2c32481ad13e2 0x24b440d815d02a2))) (q (q (w 0x66c0028157009e 0x58602380010776 0x5840e787070495 0x169c08982310a6a) (w 0x54401487e30046 0x24b40fb815702ba 0x402783bb008e 0x207405480f68227)) (q (w 0x24b40ab815d0052 0xeec000804f008e 0xa4463882282c3 0x402783bb07de) (w 0x1c3456f8698835b 0x274439541cf8f5a 0x1f3c24a81cf0e3a 0x1f8c0d6842111ce))))))) (q (q (q (q (q (q (w 0x1e5c0ae81510052 0x44c027892d03ee 0x11c00083bb02c2 0x13c49687da835b) (w 0x73e02380010776 0x73c0d6864d1679 0x24b40fb815d0276 0x402783bb008e)) (q (w 0x1c320d6c1610226 0x4ec014864d03e6 0x7dc2cf81610226 0x13c1dd8047125a) (w 0x40ae81ad143e 0xa650d87e28003 0x2312023c425091d 0x13c4a98805029a))) (q (q (w 0x1094301804f122a 0xbc20c41138c5e 0x198c3bf880502bb 0x23140d48a81029a) (w 0x180c3d889430f4e 0x1afc0cd84250226 0x2bd2089c1a30d06 0xa1413f86e50f16)) (q (w 0x1cfc01780650162 0x23140d481ab0cc6 0x30a0b0c6bf0336 0x2c4402803703be) (w 0x6ac39f819b02c2 0x198c03281a50d06 0xf2c46286bf0352 0x198c032819b016e)))) (q (q (q (w 0x58646286bf0352 0x44c3c78c19053d 0xaf419d872a835b 0xa2c13c87890fc6) (w 0x119a0e7c73f0e2a 0xd6c0bb812f090a 0x201406d81df0186 0x58405d8087006e)) (q (w 0x44c0cd87bd039e 0x6ac39f806506e2 0x198c0d28683118a 0x30e0d686bf0352) (w 0x31c1b983831009 0x204440240c781c6 0x10dc0998373003e 0x23142348467018e))) (q (q (w 0x1a0c06187a70336 0x6a433140c38346 0x92a061c6bf0186 0xd1423d40c78faa) (w 0xcfc05441138232 0x2fa40d2811302c3 0x44e08987e50232 0x196a08cc33d02c1)) (q (w 0xcf43f281190352 0x5861a281f48233 0x4640b087e50cb5 0x6e4106873682c3) (w 0x58608c81f502c2 0x1b3c0d1c5411855 0x73e0428bf6835b 0x75638b81ab0d51))))) (q (q (q (q (w 0x2e920f9c7c90d7d 0x66c05b8c3100b6 0x7d40e785f11692 0x1b3a0e7c1f50aca) (w 0xfdc13d42038742 0xa54477420d80f6 0x87640c824a842f 0xaea11cc28915f1)) (q (w 0x70a136c109005e 0x9f40e7426f8f36 0x9c658f86a8839f 0x2cda139c1130495) (w 0x6940ac82730676 0x696217833f0046 0x9d6394885f0e55 0x12ea140c1590495))) (q (q (w 0x15c125428389f6 0x1a8428a869a850f 0x42402481e08553 0x1e9c1e1856083c3) (w 0x21040b7812b08f2 0x7840988165026e 0x72c01b82eb055a 0x4ae0cd81a5050a)) (q (w 0x59619283290dc9 0x78c0c0812d17bd 0x1dc320412d80c6 0x2419e87e303c3) (w 0x274c431840f0b42 0xca452b81df02ca 0x4ac011832d064a 0x240f0886282cb)))) (q (q (q (w 0x16433541e18fc6 0xaf425586290bb2 0xcf43f181e10dca 0x218c0048b31081e) (w 0x4ac011832113a6 0x66c0b2835b05d2 0x2a040964059834a 0x78c01784591532)) (q (w 0x4a43f380ba825b 0x5440be81771502 0x164031812d0092 0x66c0b2835b034a) (w 0x47c23c88dc80b3 0x59402c810301b6 0x16619d819b034a 0x47a096c1091319))) (q (q (w 0x59607082ad0072 0x5940f2805b0131 0x26617480e1025a 0x218c01182bd081d) (w 0x264096cb5313a6 0x4ac0cd81a50676 0x16413c87e304fe 0xc5c192812c8133)) (q (w 0x9e413f87e30132 0x21e202cc12b00b2 0x119a04ccb130342 0x19a095cbd5178e) (w 0x19e3d3812f01ae 0x9041ce852706e5 0x48c02e804b0176 0x266c233846303c6)))))) (q (q (q (q (q (w 0x1a342d583968097 0x1760d080590676 0x40c5f986d10095 0x19c050842508ce) (w 0x8c02e86a1013a 0x66c19d827f06b6 0x1640d281cb0132 0x14ec40a404b8342)) (q (w 0x16419e87e30096 0x17619e80a88097 0xe04081882102bd 0x35e21285910f62) (w 0x35c1ba81ef0d69 0x231403384d50b22 0x8c0ac86850c36 0x9fc02e835b0d7a))) (q (q (w 0xcec138833d0fc6 0x6940e580990336 0x1852033c04b00b2 0xcec03386b9013a) (w 0x264025815900ba 0x1640d280230396 0x1b4406e8a168097 0x3da033ca690272)) (q (w 0xcec011805d02b2 0x15c0e6881480bb 0xcf419d87e3054a 0x1a4a06ec0590046) (w 0x8c2d081a10f6a 0x16ac12540f7902a 0x14d43c2824a8247 0x1a6c19e87e30b56)))) (q (q (q (w 0xcec02e80590342 0x118c27389a480bb 0x159423b841d0bc2 0x30742ab8a470ab6) (w 0xa2c06e804b047a 0x4b60d2805d0676 0xbac41c87a700cd 0x4b404c8337006e)) (q (w 0x37402e828b0676 0x1640d2819b0096 0x17621285168097 0x1a1435e849f0b89) (w 0x1474284811501ee 0x642b2855b0aba 0xafc15988c500ba 0xc9c02c81e90582))) (q (q (w 0x694174828b06b6 0x113a033c04b0336 0x1a7a04cc4950836 0x2643cd86bd0342) (w 0x231402e806708ee 0xc9c16082bf0566 0x66c145835b060a 0x69402582e900b2)) (q (w 0x684154805c80cf 0x8c202ec0230502 0xcf43f1805d0a6a 0xd6c19382c10566) (w 0x12c17480590336 0x48a02ec067034a 0x1f8c03382310a6a 0x1640d0805d04f2))))) (q (q (q (q (w 0x8c29a82808133 0x17413c87e30132 0x17602c80670462 0x2661f181a11221) (w 0xe428b82b50271 0x3762708821084a 0x2fc1a783d10f4e 0xba419380670142)) (q (w 0x17404c81a50096 0x372033c19b00b2 0x1c1c05f882108f2 0x66c02e809900ce) (w 0x69402582e900b2 0x1fc4329404b8676 0x1fc435440598352 0x47202cc02300b2))) (q (q (w 0x25f202ec6cd00d6 0x46402c817300da 0x7ac0f482910676 0x1924192835b01c2) (w 0x66c0d282e90096 0xcc0044059867a 0x8b2019c1090f16 0x19240d281030092)) (q (w 0x53411640678096 0x2a92035c64902a2 0xf4035809b0aa6 0x19c1a9889f0262) (w 0x6940cd83290066 0xf602c804b0c92 0xd400f888106e5 0xcc03487a70266)))) (q (q (q (w 0x5ec0c0806b0212 0x19240d2819b007a 0x225a00fc0590096 0x11a2019c4790212) (w 0xcc03381330746 0x6940cd8a8108f2 0x7e00f804b0c92 0x1e9a019c3b91549)) (q (w 0xf63d884251362 0xa8c274859b050d 0x7c19d811901b6 0x12c324802300b2) (w 0x173a00fc33f034a 0x92a025c1dd03b6 0x645b8405996ca 0x2f8c0ac85410c06))) (q (q (w 0x20c04881950046 0x1f8c0868183003e 0x5240d74067868a 0x4340338199003e) (w 0x27043d240698336 0x59c0b1809f0162 0xf9c09b812b0cca 0x1c00f8a3b04da)) (q (w 0xd14034802f0332 0x19c1a187dd0ff6 0xada035c19b021a 0x2c2048c7e3158e) (w 0x41204cc0b9079e 0x1dfa003c0070796 0x6400380b307a6 0x1ac3d384190122))))))))) (q (q (q (q (q (q (q (q (w 0x1a40178343068a 0x66c08680670ff6 0x1a600c8054800f 0xd143f1801f0edd) (w 0x1a43fd80230086 0x1e0868067000e 0x66c0cc81490655 0x20c0da4067803e)) (q (w 0x434003801f00ce 0x7d40ae87a6800f 0x7c0cd877f1692 0x19e31785dd000e) (w 0x19c54084791691 0x1c00f85f10bba 0x1ae14f81c280cf 0x2143f1854100ce))) (q (q (w 0x19405980871636 0xbc0cd85f10f4e 0x1c00f81f51692 0x241c1888e80cf) (w 0x216032806306e6 0x38c0428bdf0165 0x19c1368133026e 0x17c40fa8109005e)) (q (w 0x1c00f819b1692 0x21600f8b4880cf 0x246003801f03e9 0x7c048802f1691) (w 0x1b045f34091800e 0xfd400285db0186 0x2411b825b079a 0x26413681370422)))) (q (q (q (w 0x8ec5ef845906e6 0x42409980e30aca 0x19c2f88b490122 0x1c0cd801f03ea) (w 0x38c22c83730952 0x2440cd81090266 0x7c00385f11692 0x2e8c12d82828013)) (q (w 0x66c012838b0132 0x1e9c0e1809107ea 0x159411d87bd1636 0x7d45a4800908ee) (w 0x9600f800700ce 0x7c0038a591691 0x17ec00c84248123 0x11dc2b2823b0386))) (q (q (w 0x19c0fa8b490012 0x1dfa04cc01f000e 0x2645d180690aaa 0x1e5408480250122) (w 0x8ec29987b70386 0x11dc3de8b1b0aca 0x19c0fa8b490012 0x1232003c007003e)) (q (w 0x2e92004c427029a 0x17c4003800911a2 0x73c3f14009803e 0x135429985410476) (w 0x7c58d81f503aa 0x240008575094a 0x17c40038ba502a2 0x16840114025803e))))) (q (q (q (q (w 0x2e940a88575004a 0x9600f85f1000e 0x36c54087a7086d 0x2425480250206) (w 0x7c0fa85f11692 0x53426280c28013 0x2d240058103084e 0xb4a012c01f0be2)) (q (w 0x1ec2d082950492 0x8840758b330046 0x1f1c10887e3026e 0x3401c80b104b6) (w 0x2f9c26987a706e6 0x3840718b1b15d6 0x54402983b9008e 0x12ac02d83150002))) (q (q (w 0x66c01281f3174a 0x7d42f88b49000e 0x96004801f03aa 0x174c0be80e10431) (w 0x2c41ce89cf00b6 0x1e9c1b980390166 0x16c02983b915e6 0x7d42f88b490336)) (q (w 0xaba033c5bf003e 0x1a62548a810072 0x1a40bd82b3030d 0x2e9406d84270672) (w 0x2d24003819b00ce 0x16fc00f81f50be2 0x5440a68ba480cf 0x17c4004802500ce)))) (q (q (q (w 0xb32004c007003e 0x80c3f140258216 0x232c2d083450112 0x103c011801103a6) (w 0x201c0ee81b9036e 0x240128007003e 0x2f8c2d083a08023 0x41c30180ed0046)) (q (w 0xd143f18001003e 0x74c089832e80cf 0x1e341d680b280d3 0x12a454084d10bfa) (w 0x1a4023840f094a 0x6d403e805b0046 0x66c00f801100ce 0x1f422240118012))) (q (q (w 0xcac0d781070332 0x94003801f0022 0x1112008c0090336 0x440ab80678292) (w 0x1c00f8009004a 0x2dc10980408013 0x51c1aa40118166 0x1a64a183728083)) (q (w 0x6ca048c02b0fc5 0x642db80470956 0x74c1958b8f0292 0x216004801f010a) (w 0x9430186c300cd 0x2140838007003e 0x2f9a033c0090032 0x2403381d50b7a)))))) (q (q (q (q (q (w 0x14c57f4009803e 0x2a045d280390bfa 0x11c2ba8801018a 0x1c0cd8153084a) (w 0x7c0fa85f11692 0xc6c0bb40398012 0xa9c181406781c2 0x2e940a78225010b)) (q (w 0x7ac031831f0982 0x2d2400480070336 0xe400f81f50be2 0x2403380848133) (w 0xa2420440858336 0x70c1648be68137 0xdc04d80d30072 0x7d404c800d1692))) (q (q (w 0x2400f819b0be2 0x9ba006c01f03e6 0xcc204dc73b092a 0x614125409f86f6) (w 0x38c1b9809f1636 0x8c2d0800d0136 0xc1419181f30032 0x2c01c81f5010a)) (q (w 0x2d242f8814f00ce 0x360cd8009003e 0x6429d80f10071 0x3411387e317ce) (w 0x3601c801f0012 0xdc156821102d5 0x36c0338179001e 0x345d2814b0206)))) (q (q (q (w 0x2d2400480070336 0x26400f81f50be2 0x3c14d8170801b 0x36c21b803706e6) (w 0x1e9c157814b0206 0x3402d8065174a 0x2d242f881f50132 0x24003801f0336)) (q (w 0x2b2003c0090686 0x6420740098fba 0x1684207400d83ba 0x6b412581dd0d8a) (w 0x137c004400f801a 0xd0c0ee800d001e 0x313a004c3450fc6 0x6f40048083021a))) (q (q (w 0x3656387b28013 0x42004c0250011 0x1e54073400f85da 0x1d6417f4011837a) (w 0x74006401f8086 0x12a421e856506e6 0x9c00f83450fc6 0x3600480ed08c2)) (q (w 0x6f409e84410081 0x940068424804b 0x3600480ed020e 0x34007840b0391) (w 0x51c03e8005037a 0x24076810700b6 0x1174008800e801b 0x16c03e8005037a))))) (q (q (q (q (w 0x34007c0ed020e 0x8dc5ab400d8012 0x4605b8a6f18b6 0x1b4a012c4ab0049) (w 0x1034368811d0032 0x118c1ce84af0082 0x440078219004a 0x51c5ab82a300fa)) (q (w 0x6f407681070016 0x64359402580b6 0x10420686d1023a 0x2c419a803b095e) (w 0x2d5c012876716ee 0x4400780050546 0x2c03e814700b6 0x2e0768107037a))) (q (q (w 0x2c0f48c5b16ed 0x16c083801f001a 0x24002807d01da 0x6f41a1833f068a) (w 0x262d88104800b 0x36595800b8956 0x6419f833b102a 0x641a1800c801f)) (q (w 0x1cdc5f381b10d32 0x29b434c400d801e 0x2fa439b8be50362 0x1f82007cbe70336) (w 0x1f8c00786410002 0x2f9c0068c57068a 0x2243f0400f800e 0x1f8c0078101028a)))) (q (q (q (w 0x6c434c834518ae 0x1cdc5f38be917ca 0x2902007c00d000e 0x4606d8b970192) (w 0x7e0108bdb022d 0x15943aa84b50ef9 0x4c407180258f7a 0x2c405d8011003e)) (q (w 0xdc0038c57001a 0xc9450982eb050a 0x460cd800f0652 0x5b41d2868906e5) (w 0x284c1428007003e 0x20ac0078329064a 0x5a403281390262 0xdc008817502de))) (q (q (w 0xc941948a1305d6 0x208a008c00f0336 0xba41ad82790516 0x340cd80631426) (w 0x440e5800718ae 0x7c0924037801e 0x23c0cb83f0803f 0xcfc01780a30d6e)) (q (w 0x121c386801f0262 0x4d458b8116803f 0x1d5201cc9cb05ea 0x11b43ca801f096a) (w 0x1df45ce81810072 0xd6c509828b01c2 0x315c006819b1396 0x3c00881cb000e))))))) (q (q (q (q (q (q (w 0x4bc35d401f806e 0x13c32040398f2a 0xe410d80b7105a 0x66c5ce8181092a) (w 0x1ac43c0846f006e 0xba4509827f000e 0x3c00881cb003e 0x4a401280ba8073)) (q (w 0x284c13f803901c6 0x340cd801f05d2 0x440e5800718ae 0x2e7200fc037001e) (w 0xdc00f80db029a 0x9cc33d40118022 0x1c62b800d0022 0x440b0824a8023))) (q (q (w 0x360038c57001a 0x3440a833f001d 0x3e50d8c24801b 0x64008cbd70495) (w 0x3ea007c00f003f 0x7e00f800f023a 0x1f8c07a83a10ea9 0x134c00c8bd7067a)) (q (w 0x1c8a00fc01f08ee 0x7c00740258676 0x3c19d840e801f 0x42448f401f89a2) (w 0x18bc08181dc806f 0x299402e89750456 0xe6212833d0fc6 0x103c01c833d10d9)))) (q (q (q (w 0x4600f800f0022 0x124410847901ad 0x424081851f020a 0x4402b80551656) (w 0xcec00f800f067e 0x1d8c006864c801f 0x1c3419f86b7001e 0x7e25b86988023)) (q (w 0x92c16982471849 0x3c3b180fd17ae 0xa5419f86b70032 0x34413870d0e46) (w 0x1adc386800f0ec6 0x3408d4039867e 0xe619d80388077 0xe4c0df80030c99))) (q (q (w 0xed432083730026 0x12443aa84210776 0x1f8c25e85b1091e 0x3f4006876d0dae) (w 0x127c34c84950ec6 0xcfc35b870d067a 0xe419d8723001e 0x1d8c07e800d16be)) (q (w 0xcfc35b870d001e 0x286c0e087fc8007 0x2e84125856710da 0x432080110276) (w 0x4141b984bd0eaa 0x343f185b115da 0x1adc38680fd17ae 0x17642ed833b067e))))) (q (q (q (q (w 0xcb43c0846f0612 0x125400187830072 0x7c19e800f0ec6 0x1d8c07e833b0e46) (w 0xcfc35b870d001e 0x11bc3c040038076 0xe001800f0ec6 0x11a421383870c81)) (q (w 0x1e02007c00108ce 0xc33d870d10e2 0x1e40a180d88023 0xcf43f1800d0dae) (w 0x3bc3c0847505c6 0x504001867b0e1a 0x1e0c00885810afe 0x3bc3c08c010312))) (q (q (w 0xc33d870d0d6e 0x2f4c5b64011801a 0xcb45d084ab031e 0x300409d81d90022) (w 0x1a6419e87e3001a 0x19ec38686b701de 0x4619f80250006 0xb4412383790bd9)) (q (w 0x2f5c19e87e30496 0xc33d878105c6 0x12ac05f40138e1a 0x17b200fc01900c2) (w 0x7c009803981de 0x19ec38686990022 0xe438640118006 0x1222009c0030cf6)))) (q (q (q (w 0x13f4125403985c6 0x132201dc1550c72 0x8142b5803b0732 0x1f8c2bd89611426) (w 0xe423a82e3067a 0x19ec3c08bd70026 0x1db4006870d0006 0x125405f849d0932)) (q (w 0x29d4008849f0f06 0x1e045eb847505c6 0x46c38680030cf6 0xc33d878108ea) (w 0x28940124011801a 0x1e0417180130022 0xe38680030cf6 0x23cc12d81110ab9))) (q (q (w 0x15143be84c907ea 0x16840018737001a 0xf0406a40118032 0x9659a824a8027) (w 0x92a01dcabb00ad 0x2b9c0c440419092 0x17ac1ee404385ba 0x3f409385b88093)) (q (w 0x1e02027c29503ee 0x1c32030c7790a6e 0xddc07e80638a6e 0x10c40094067976e) (w 0x2a843eb4013872a 0x1e65f68c170de6 0x306203ec3f90cbd 0x13643b840839542)))))) (q (q (q (q (q (w 0x22621986b0810b 0x1732047c5550e51 0x274a04cc06f1612 0x235204dca8f0f56) (w 0x9dc57c409f83ae 0xc342b786068143 0x85454f40a38afa 0x2adc00b40ad823a)) (q (w 0x2de0c18b1a8167 0xb2a05dc7ad0e6d 0x47438e40bf8a66 0x47400b40c388da) (w 0x1514062c46d08de 0x34e049815a8193 0x2dca06ac4b10e6d 0x366395868d04b2))) (q (q (w 0x37663082f10c99 0xb2a04bcb5f012d 0x10141f540dd81ba 0xbc33240e186fa) (w 0x2084521871c81cf 0x134c39480d90236 0x113402740d9892a 0x5c42580ed8de6)) (q (w 0x243460c40f58306 0x208412c87df182e 0x134c06c80f51486 0x23a06cc4950032) (w 0x1d6406c8ac509aa 0x1e84394408f8032 0x3d63eb827481b3 0x18d407a80ed0495)))) (q (q (q (w 0x134c0c18a43002e 0x2b143ef40ed8032 0x23c2558a8101da 0x258a047c1ab0032) (w 0x134c52186f9111a 0x3d600c87de81db 0x60c00b846f009d 0x3b43f98c18809f)) (q (w 0x1f5c37982df009e 0x23c07a8ac5182e 0x1c31a87b2809f 0x2f9c58d8539011f) (w 0x822027c183009e 0x13e00c804f0ae6 0x47441d82df0159 0x40c58040ed8b2a))) (q (q (w 0x7ec0eb8c3f01d6 0x3de389800111aa 0xdcc4f9850109e1 0x5345d08423118e) (w 0x3ec24d863a81f7 0x40600084d30df2 0x41e132802b0cc1 0x41c306807104d5)) (q (w 0x3f437087710a86 0x2acc38982d705b6 0x404512878f061a 0x5c07e84b70d3e) (w 0x1c4c29d87e501ee 0x3d426987290f02 0xc6412a40f7809e 0x40608e83850f4e))))) (q (q (q (q (w 0x36453a830511e9 0x1be4080801718c2 0x1caa080c0c309a6 0x1bfc11981010756) (w 0x13c07a85eb0186 0x126c362410181ee 0x134c185868b01f6 0x37a083c6f90002)) (q (w 0x140458883730b46 0x2842ad855d0a4a 0x1e8432f849507ea 0x126c559825b0002) (w 0x1c3441d87e5020e 0x404076801705be 0x134c02780f701ea 0x256c38640df8df2))) (q (q (w 0x256c08389008217 0x1f9426980ed002e 0x3b400b80df0216 0x13c07b80f50202) (w 0x18fc05140df89a6 0x5c16f87150032 0x13c07b810101da 0x1c52051c0df09a6)) (q (w 0x37c0518a2712b6 0x3dc08080ed002e 0x1e1a051c04f09a6 0x18a206fc7810a5e) (w 0xb7c085852f0116 0x21b400b849b01be 0x28c3fa899309de 0x13c00084d301ea)))) (q (q (q (w 0x3b6297829e8147 0x1f02051c1ab0145 0x40568c3f0c4e 0x3ea056c5730e7a) (w 0x1c432a40f78df2 0x46c24a817b038a 0x11bc182830f0c1a 0xb64170814d01fa)) (q (w 0x1ccc56f868f01b6 0xa5428640718d96 0x1c43e040fb8afa 0x3ec55b87010e7a) (w 0x2b7c34780f70e7e 0x126c40380ad002e 0x1c0414a80f50fca 0x1c5c027800109a6))) (q (q (w 0x1c605187370e7a 0x1cfc01580770fc5 0x101c53d8ba501ee 0x60c03885f103ea) (w 0x1c5c027800109a6 0x13e05185730e6e 0x1cdc02780ed0e71 0x92a027c0a30e7a)) (q (w 0x305c3898b3500fe 0x1a0434e80d680e3 0xc2c2fb8297167e 0x1c4c39481830d3e) (w 0x11aa03bc7db07ee 0xdb41c5899b180a 0x16c44b187cf0c76 0x1dc47284250eba)))))))) (q (q (q (q (q (w 0x1e1c05f875b0fb6 0x70c027875b00e2 0x26a038cb350306 0x1de2558347107a) (w 0x3ac41b8b5f008d 0x26e08e842512ea 0xfc2051c0fd096d 0xdf420180ad9586)) (q (w 0x108418e40bf8e26 0x18ec0498873118e 0x1f9405f8a810b62 0x3f4051869f0496) (w 0x1ca403f809b002e 0x43898781166a 0x2fe04d87da8147 0x1c405180df0496))) (q (q (w 0x13c0c181c3166a 0x28e595847e80e3 0x1f3c0ed81dd0871 0x3b621284ab0b62) (w 0x7207dc7d70495 0x4061c085fd0b52 0x285c08288210946 0x3ec02b80550196)) (q (w 0x5fa051c7d70146 0x19342d688390276 0x1d4595865304fa 0x28c00b80fd0496) (w 0x1c6c3eb86ff168e 0x1e4434c4075809e 0x3ee29c82df0147 0x103c076838b00ed)))) (q (q (q (w 0x1e9c31e894480ef 0x3ac06b803d1286 0x15dc14b89eb0cea 0xb7c2128183105e) (w 0x154149864e807b 0x3ec083c28f00ae 0x166c0c18077007a 0xbfa01ec2ff05be)) (q (w 0x2cac0418077851e 0x17fa01ec2ff007a 0x1c403a803d0fb6 0x37459e4083809e) (w 0xf43ed80170106 0x20e027807100ea 0x132427c8afd1429 0x12434984ab0f56))) (q (q (w 0xb7c07e80a50e62 0x5c23780830de6 0x1c40278075007a 0x25403c8c188093) (w 0x13c03a803d0092 0x1dc04a403d80e2 0xf41a340499656 0x3b406b403d8306)) (q (w 0x178c236845716a2 0x1c6c39283f70dbe 0xf4038804f0306 0x166c16f810680eb) (w 0x3741cf407785fe 0x1d403b80170fb6 0xf45628071009e 0x2b14038804f0092))))) (q (q (q (q (w 0x16f43da403d807a 0x7545f38b1b0fb6 0xf60c1803d000e 0x32c02887fd1041) (w 0x1542a7851f0042 0x2cc010c001081e 0x2d1c2ff80570526 0xf403886ff0466)) (q (w 0xbfc3ed4049809e 0x1384588407580fe 0x1de2ed85d90a4a 0x5a03cc0750495) (w 0x2cf402b80dd0042 0xf4038804900f2 0x1d4307804f00ea 0x166c17f4021809e))) (q (q (w 0x204c4dd40498fb6 0x2944e984e10a2e 0xbfc212846d107a 0x1e6207811d070a) (w 0x15ec41e80e90a2d 0x29d41ba8417092a 0x3f448d84550236 0x12437f8233014a)) (q (w 0x20e2378183068e 0x761be84030039 0x1764345856908a1 0xdca04ac3050616) (w 0x2c441c884e1150e 0x28403b88ff01d2 0x33c02840779042 0x231c0bf83910ad2)))) (q (q (w 0x2402052c82107fe 0x208404a80a500ee 0x4a03bc7ff003a 0x246c491811b010a) (w 0xb7c07e87310bd2 0x5c237808300ee 0x60c2df834700f2 0x241443940138092)) (q (w 0x1a2c2d886c50126 0x1f943d08495093e 0x1c344128715002e 0x2d7a03bc00105fe) (w 0x7981d6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695883),(1,1581162),(2,118208171581585),(3,1761313),(4,990894183139991666),(5,1139512970843218034),(6,868385),(7,972895730904776810),(8,4464630038074881409079),(9,2821372338201492924585643381310410942050467871),(10,11946385495),(11,14362820694),(12,1007731),(13,72541378640769807959719966),(14,1085494518286508233),(15,106115020071035),(16,596756921486023491648877756447),(17,442401),(18,102262635413614),(19,14161666199),(20,15436464239),(21,132505044115601),(24,105565599522880),(25,923347885311082635),(27,968389382498361479),(28,4538444042562338758678),(29,553990586680926239),(30,8523323609142650216479),(31,1135012671696748576),(32,927828392845164574),(33,274842335795276693636498268182),(34,8116963757031858372639),(35,120960708722802),(36,8121147506),(37,9297969741356151652466),(39,1040437079522041887),(40,1139544860908740754),(42,1040449721489907826),(43,1458299),(44,1035930177064779834),(46,1040449725315358862),(47,8892253987565024190600),(48,15436021871),(49,7449927734),(51,1035914783163605015),(52,968390482211733654),(53,864777997592150049),(54,1139543211708235809),(56,8523260555444902961183),(58,132503634370674),(59,5111739210987144691372424987852832),(60,85222284853279),(62,544983388969500689),(63,132503634370615),(64,126459005321335),(68,963837397849006113),(69,131955288072304),(70,131953878548534),(71,7718420513),(72,132505043869742),(75,909775505388199958),(76,72845418475636314710728719),(77,8523364149780801650719),(78,139104395567159),(79,69823804979453880693768326),(80,1085494517749375145),(81,5755861568295969161248),(83,126452025442351),(84,95668115726366),(86,62871780463767791505506335),(87,1040445326866129038),(91,927847081589350431),(93,864758206583799855),(94,132499137585207),(95,8523328072605271064607),(96,1139542660073562226),(97,1040445325859037242),(98,1040445325859299417),(99,126458199490670),(100,38385657297627973042178447119424618528),(102,1080982120619196528),(104,864793393505976353),(105,8855369496720516964464),(106,864758206584201280),(108,837720114064736288),(111,16107110511),(112,1040445326933696657),(114,4464575984431777832985),(115,64383085141138172070207623),(116,1139531664017686696),(120,67077927714849),(121,1139545409993547963),(122,942190),(123,626470506182447889886322253939),(124,12952453150),(127,8892375605649107108009),(128,626470506182398353042153373810),(130,120958762500219),(133,4243228566346413834271),(142,127008090284239),(143,7379544394185233825939),(144,68727396458599),(172,7986405406),(191,1139522869333803122),(196,17594266599438),(197,17044175241230),(198,66498004475292510776819745),(199,139102516641946),(200,544983387358937113),(201,995413729242972310),(203,8523328116583991533599),(206,544983388365709337),(207,16912441464),(209,10671218767),(211,8523413693780991525032),(224,127008760782983),(225,105563720450081),(227,544992185599778838),(229,869298093518168209),(232,131949583581231),(234,864793393640194081),(237,98416089710726),(238,124804368777350),(239,869298643206906003),(246,139102651064474),(249,1135012669817847841),(250,105563720646689),(251,1753174),(254,8486430102296956952658),(255,126455515512999),(256,36876702119266618551230496),(259,14362296430),(260,927847084542836800),(262,63472774989368082905169951),(267,36574359992890324420911129),(270,113257885843534),(271,97311141593120),(273,127006882013353),(276,1035908187906162810),(279,105563719933982),(281,105565598990393),(282,963872583026892910),(284,1085494517749325969),(285,1080969474289303585),(287,126452025417838),(293,8188248174),(294,126458267123826),(295,121504155754528),(296,139101778436253),(297,72846304049974937956704399),(299,716134467521413152),(302,842216563175317526),(303,4058639516323945988113),(305,945840592264028192),(307,1139543211641364653),(308,837756402310529057),(312,837756402578964513),(317,63472664173795650820104206),(320,67077591719966),(326,5132046386646391757549858316468368),(332,1139531665762771132),(334,12550840443),(335,8121114734),(336,102816350888050),(337,102266662445202),(347,15436038254),(353,702597279957565488),(356,563016481593237611),(357,67078129041473),(370,4464621008332886638617),(377,12550561915),(383,14429339702),(387,508967236334567438),(392,14026473504),(407,7718420535),(424,1080990367291924544),(428,124258908258418),(444,30238650343438),(454,102262836715574),(455,131956831338611),(456,139102516559986),(459,68727396483131),(464,67078128787503),(473,138548666654744),(475,1085484072321605767),(479,138552290533454),(490,1085481323139833991),(491,124259243548786),(519,124259243868274),(521,76169927248248601179316246),(528,14295916658),(530,14430134386),(532,118211661160562),(533,14161174642),(534,963886882650996851),(540,124259243802738),(554,531473140380483606),(574,14564376728),(576,105560230199328),(589,1040455772629491847),(598,139104395829436),(600,67078129066091),(604,463918595744325646),(606,355810211233259542),(610,9334998362782501650465),(612,5906235424),(615,67077927714871),(616,1884387),(617,1859699),(623,8523413693780991524998),(626,134155586912370),(629,864758206584152111),(631,131953878491194),(639,294663884419202946561789394975),(645,8855477611149120323718),(649,117658348617751),(651,134154512908402),(661,68727396483179),(670,67077122220111),(675,1139534964834394226),(676,4353724365611158724633),(678,842271545871089778),(679,134705409581170),(680,8486213926216240848926),(689,124808731189362),(690,132505379938449),(692,139104664330354),(694,134704335839346),(698,118211057238130),(707,1139534964968824946),(708,106108710928407),(709,124259646742642),(718,15436013683),(724,626470506182407361891413753970),(726,1085494517279621265),(728,120956816351346),(740,124259243827314),(747,64878568890427),(751,134155586953330),(753,62128313196576),(760,105563720744993),(762,128107534303346),(767,549505682912428097),(769,118207835979890),(773,120958829617266),(776,1134993975435706398),(779,126457662619766),(785,711649014735487006),(787,7932964726946336424000),(788,1080944184179867760),(789,545000431937011734),(790,4169256924873861890073),(792,936862535436583047),(797,80273610948728),(802,864793390956265536),(803,67078330368103),(806,391843406298734618),(807,680108418677530674),(812,68727396458543),(815,66526292607008),(835,138550948356211),(843,126454307086364),(856,14362001441),(864,563012083009585200),(868,837749804301860922),(876,544997684231471129),(877,47833453879321),(881,114363102060679),(887,1044962121573064870),(888,995414828620832910),(890,98968060395688),(891,12685041819),(892,139104395829363),(910,117660227149882),(911,508963937866752047),(915,111611974221965),(920,292766415130451997),(937,126457662595150),(940,974963),(942,120960574931058),(943,864758206583922735),(944,932355633516232839),(948,9298176944876993699954),(951,927847084542836783),(954,1080990361922691111),(959,120960709116018),(965,869296444452053127),(966,8523368657785053610098),(968,292766415130460189),(970,14832836817),(975,113262248255635),(976,66526628208672),(979,119311441690777),(981,1139531664151781490),(982,67078129016879),(983,302093943761135730210118164512),(989,968387179918213234),(990,116562259992721),(992,12886147129),(994,4464621008333423632416),(997,1135012667468292127),(998,460557220482111602338044436512),(999,14765670539),(1000,126458199482487),(1001,16108011631),(1002,15436791927),(1005,1753207),(1006,1884279),(1009,1425454),(1010,11677851755),(1012,1139522869333844115),(1013,247715573772001294),(1019,113812741693455),(1020,851266649557827642),(1022,1085481323139809415),(1025,86322065752122),(1027,864771402066083904),(1028,1040449725382910154),(1029,131956831371382),(1030,139102114128026),(1035,292764214429425678),(1036,13825400910),(1038,117658348347422),(1040,16980353224),(1042,14362026038),(1043,391843406298734606),(1044,10604175390),(1050,12885876800),(1052,1139543210634641553),(1053,14563565622),(1057,16912441398),(1058,102262299803702),(1059,131951999442974),(1060,113260301770782),(1062,8486340029205837258813),(1063,927847083804196911),(1067,116560246309013),(1072,132505111175335),(1075,8486340030308973068315),(1078,16107552879),(1081,1040445877024571527),(1082,113804889874447),(1084,810742502202261534),(1086,517946946456313882),(1090,7084382987553988771984),(1091,131955220668463),(1093,62128312811537),(1097,115462546604170),(1104,105560230273079),(1106,508942495779250208),(1108,1139531666165301427),(1110,4353724365610353369110),(1111,806209208243904534),(1123,132505379938511),(1126,7969961829221736317074),(1130,1040455773166624934),(1132,113813212414094),(1139,139102315430088),(1145,35737886392352),(1156,120960373448861),(1164,131957033410728),(1165,531473140380385302),(1176,14362542169),(1179,7600896314764337471503),(1183,936862535503896711),(1185,118211594494102),(1186,72846488431799445993488416),(1193,118211594018951),(1194,553960348433203222),(1202,9335137995265295384776),(1209,1135039612752363721),(1210,1040449725517127830),(1211,62871780463815627778539664),(1215,64382089016960390979043464),(1223,131955220422710),(1232,102258205646891),(1236,98967590600758),(1247,3894678253593903689401101198688392),(1249,932325396946477110),(1259,4464503914743112024095),(1269,17594266632214),(1272,1040448076047851662),(1273,9335092949373081411738),(1282,927828388281180175),(1285,139102315413658),(1289,98967590600810),(1292,1035941169227751463),(1293,15435948079),(1295,12483256435),(1303,698105774689484831),(1306,1040449725382910157),(1308,126451890642983),(1327,292759816382890001),(1329,302093037177474018723880124459),(1330,13825335343),(1336,127008761258150),(1337,1139540462862295195),(1338,545000433883217976),(1341,1040445877024596103),(1344,14832697501),(1348,8117513196186397573151),(1352,562985691509096480),(1355,1085494517682217105),(1356,53199119357155448965939336),(1358,711652314142883979),(1359,1044962122311327951),(1360,4612230989720387510304),(1362,111064097464474),(1364,72846340893923491622494343),(1365,62871559003796005113151628),(1366,121510599155912),(1368,6862481561285260869664),(1371,391843957598208031),(1374,3210089283435748392991),(1378,16107815023),(1383,1139543210835968173),(1384,1085466478256726161),(1394,35737886392351),(1396,4095469949128779489295),(1397,76472675437228434505547921),(1403,76472675473257231524511897),(1404,1085494517749383337),(1405,1085481323140030609),(1409,4464575972337149952047),(1410,569500175105554534359414202398),(1413,138554572234864),(1415,113262583201849),(1422,864793391291850816),(1429,16912957563),(1430,113262180917326),(1434,12483256440),(1435,102265185591326),(1436,12483272827),(1437,138550948356203),(1438,12483256374),(1440,138549069307934),(1443,12483223610),(1444,105563720712225),(1446,16107102320),(1447,126454038716440),(1454,131953878589552),(1455,85214298890262),(1456,126456320450662),(1458,126456320417850),(1460,968390482211307670),(1464,105561304514670),(1470,138553901154415),(1472,126456320352314),(1479,864793393237540897),(1482,9335020891779043483802),(1488,139102315061402),(1490,7084261373319203307553),(1492,126456723005504),(1499,126454441304094),(1520,105560230076447),(1527,1035941176878686272),(1528,126456723071040),(1539,85214298890254),(1541,2914833287466285522969),(1551,4353895519991332724758),(1554,1581102),(1557,1302574),(1559,1531950),(1584,544971293066715168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11c556879512e5 0x10944ba80790aea 0x11bc0224083823a 0x20c00b87a1092a) (w 0xf4010801300ee 0x234009c04f00e2 0x86038804f0092 0x11616f803b0495)) (q (w 0x18a4069831110e5 0x179c43682010116 0x5c2378021008a 0x12401e80010136) (w 0x6ac009804f00e2 0x20d401882088027 0x94c37840218026 0x17d402386ef0f2a))) (q (q (w 0xe14212846b00f2 0x1ce43f2840f023a 0x20d4010824b0a5e 0x4c39b804f0062) (w 0x231c0378872807b 0x10ac2108189100e 0x93c54440458002 0xf400b80fd008a)) (q (w 0x13c125852f0e72 0x1c0439b80310e7a 0xf60108013106a 0x11600988350c89) (w 0x1f94297802b0475 0x8401e81f5008a 0x4e0c180130e6e 0x64009859d0c2d)))) (q (q (q (w 0x1ca45c0829e8043 0x92a01ec0130057 0x64009859d00c2 0x64009823e808b) (w 0x18e031870a809f 0xfc421380930451 0x1a5c4638b951742 0x6409d813f03da)) (q (w 0x3a014c0290002 0xb3c33d80eb0f4e 0xa540858017042e 0xbe2007c06305be) (w 0x12ac2ec857b14c6 0xa5443e8305109a 0x3f431540718a6e 0x219c5d08017082e))) (q (q (w 0x14dc038813b0052 0x60c0278063001e 0x1be400c80130b3a 0xe3c010803d008a) (w 0xa7a007c0130b3a 0x4c007878f16fa 0xa655080628043 0x167401080450496)) (q (w 0x4c007802b0d0e 0x4c58e823e801f 0x4c0078ba9001e 0x860098058801f) (w 0x31a015c8c707e1 0x1e3c34f84ab008e 0x219a01ec13f0276 0x165c212877b1742))))) (q (q (q (q (w 0xf4125813b0fa2 0x3c00981830042 0x17642b6848e8043 0x15c3d08305092a) (w 0x1bfc00b872918c2 0x3c009872b049a 0x1d6a01ec0210276 0x197a022c0fd183e)) (q (w 0x31843864047931e 0xf42de82f1166a 0x193400b40218042 0x13e00982b6807b) (w 0x76c2b487fd12c9 0xf202cc35909ca 0x13c2688b3d081e 0x8600780130042))) (q (q (w 0xf600780130499 0x92c53a85c118c1 0x8401e87290e3a 0x8cc37f80130fba) (w 0x4c01087dd072e 0x840098b808043 0x105c2bd8516807b 0x1eac22a8a750546)) (q (w 0x1cc424a86970b62 0x5c033846f0f42 0x60c031840f05be 0xf403084d10bd6) (w 0x2df400780130042 0x182007c0210026 0x3c01080130052 0x2ea4322400f807a)))) (q (q (q (w 0x3e009800f17e2 0x2e92010c007018d 0x6ac007402981ce 0x4c0188020807b) (w 0x7d2010c00f007a 0xd445f7853f0122 0x3c01e87350042 0xca007c1830026)) (q (w 0x14944d4402182a2 0xf6040824a8067 0x2d32027c4bd1849 0xe841838b47017a) (w 0x15419e87e300f6 0xcbc212846b06ea 0x87407580fd002e 0x3ac07e801700aa))) (q (q (w 0x92a030c04f065e 0x1860308819165a 0xe842c44063908a 0x1f6c00b8705167a) (w 0x13c030806305fe 0x27a027c0610e0a 0x1fdc264406183ba 0x19e0cb80638312)) (q (w 0x1c641d811d0469 0x1de027832f071a 0x1dc17f8b3d040d 0x20653d865080f3) (w 0x20e3ed85d70005 0x194c59580af02fd 0x1bc039813b076a 0x3f4413864d012e)))))) (q (q (q (q (q (w 0x1f8c04180c30496 0x1f6c03b804f067a 0x13c04d8079002e 0xcf43f2404f80ee) (w 0x13e02780778006 0x186081810900c1 0x13c01180070111 0x20e3f2800c80f3)) (q (w 0x1b2406d81df023d 0x42038a9714f6 0x13a042c28b0b5a 0x13c19e8083011e) (w 0x5a43c5835a8113 0x22e01780b11532 0x1e4046c5bd0005 0x23c041804e811f))) (q (q (w 0x72c074408f867a 0x15c3fc84ab15d6 0xd241258b391656 0x1b043fc81808127) (w 0x96c055848701c6 0x22c1f983f50f7a 0x200c1c48a7b010e 0x22e39183490126)) (q (w 0x1fe425588a91741 0x1e459c8b2b00ae 0x23c13883490276 0x24dc0c5804f0306) (w 0x3f42d3819b0116 0x9c400386b10046 0x6a4329818304d2 0x13c04187e3011e)))) (q (q (q (w 0x1b2203cc08f0e4a 0xdcc010805f005e 0x214540875d0b62 0x66c03c828b0b5a) (w 0x60c13482710112 0x23c02781a90ca6 0x1f9401e4021867a 0x842688003067a)) (q (w 0x36201ec08d0007 0x10ac067848f092a 0x30420782a3002e 0x1344595801900ae) (w 0x13e001803d0042 0xa8a02fc1c70e35 0x15c00f84ab0b62 0x13c13880191656))) (q (q (w 0x7e001803d0306 0x246c32f88750311 0x3f438e872916ca 0xc00c840f002e) (w 0xf437f802109a2 0x3f4394872100be 0xc00c840f002e 0xf437f802109a2)) (q (w 0x9c40368008802f 0x7c5958019002e 0xe0c1803d0006 0x2cda004c4490a2d) (w 0x1dfa00bc33f0006 0x7e51a83b50796 0x92a010c00302b1 0x3e400b802100ee))))) (q (q (q (q (w 0x67433d40038006 0x77428540178f02 0xf612181fe8043 0x2212027c24310d9) (w 0x90c4bb405f8486 0x1de121828c80db 0x69a03cc24309bd 0x126c3f140858486)) (q (w 0x22e12180a88113 0x1f8a041c2430105 0x90c04c408d8142 0x24e00386b0811f) (w 0x1aa204ac22f1521 0x30ac35540979856 0x27e3c886848133 0x2860018c2b03a9))) (q (q (w 0x202a052ca1f099d 0x1ce2054ca1f0b42 0x30ac42340ab81aa 0x29405480030026) (w 0x1df413084808027 0x110406d842c8153 0x2be2558ba102f6 0x168450f81d10025)) (q (w 0xc00780968027 0x25c1308ab0812f 0x2c600187170e4a 0x5242d88af70545) (w 0x66c02b8b3b0956 0x7545c780d10496 0x169c39184ef0026 0x4e00180b10126)))) (q (q (q (w 0x2c6001800f0501 0x3412b40b38fa6 0x2d742de8b3705be 0x4c0598031166a) (w 0x2aa059c003001e 0x2ae001800f02b2 0x2b1406f82df0191 0x3c0ac80ab0496)) (q (w 0x1ae2055c0b30006 0x744001800f1856 0xc00781590156 0x3c0ac84b08157) (w 0x2ae055800d0006 0x1ae4615804f16e1 0xc00781590156 0x340548c2a8157))) (q (q (w 0x2ac01885bd166e 0x4e0098003001e 0x266001800f0131 0x262054cb2b0161) (w 0xc39b803109d6 0x27a018c01300fe 0x4044862301ee 0xc4269822f0026)) (q (w 0x2edc04b8003001e 0x7d4001800f1092 0x3c05288490122 0x22661580130006) (w 0x232052c5ff0d79 0x1eac264887907ea 0x31404f84ab013a 0x2cdc0528849176e))))))) (q (q (q (q (q (q (w 0x3c354822f0d7a 0x4c018807f0006 0x102044cc2b0112 0x16f461581f50122) (w 0x3c04480a1001a 0x106009807f0006 0x3c35b8b370f59 0x104009807f0006)) (q (w 0x2e50f800a8113 0x1040188b0316c1 0xc2046c0570526 0x2084082409f98c2) (w 0x4c25685ad0fd2 0x1f340448031043e 0xc1401882df0082 0x94058808d013e))) (q (q (w 0x25fa012c01300fe 0x246c1b981bb01d6 0xdd41be81f7002e 0x17c11182130dde) (w 0x140c57c886100ee 0x132450983f5152e 0x27400884ab0f56 0x31405187811142)) (q (w 0x299439188a10f02 0xc0128a1b0a76 0x104018801300fe 0x16f406840118112) (w 0x92c00680030016 0x4c03f80110106 0x36054800b8082 0x2122008cc2b0d7d)))) (q (q (q (w 0x30ac04181f50122 0x2c00840178106 0x252008c003001e 0x25c0088003001e) (w 0xfa008cc2b0132 0x3400580110a76 0x3400980170006 0x1a9c005c003001e)) (q (w 0x30ac006c003001e 0x1c2c29f82b6801f 0x2cf2008c00f0016 0x1ada008c0110016) (w 0x1c400840138f5a 0x46007853b0016 0x4402487ad001d 0x2c3898b3d0e1a))) (q (q (w 0x194400282c28023 0x1bfc44389a104be 0x3c1308705001a 0x1c3c00187010022) (w 0x20942f140058016 0x14008800b0e0a 0x2c011800b0e1e 0x1d641c6875e800b)) (q (w 0x4400580030e0a 0x68c382400f801e 0xb2a008c0110016 0xc3808011167a) (w 0x3c03a800b001a 0x1619d8003800a 0xa005c54d0005 0xc8c001400d82a6))))) (q (q (q (q (w 0x466178002801f 0xa00bc3430005 0xbec00140258602 0xfe15080028063) (w 0xa020ca730005 0x2424001405f8a8e 0x1d6305800280e3 0xa03bc79f0005)) (q (w 0xa74001407f81e6 0x23613380028113 0xa048c2f30005 0x334001409584a2) (w 0xe12e8002812f 0x2662da82df0e7d 0xf5c2e487690095 0xa64473404b884a))) (q (q (w 0x1a64a180691042 0x12c2c9858b0f9d 0x12e2e485df084a 0x11bc35e80450ef1) (w 0x1f740fb81fd104a 0x1d6c2ff872e808b 0x26604c88a0813f 0x17c45a4800f015d)) (q (w 0x42003c0070336 0x28600c859d014e 0x28e12585b303e5 0x91439b88a115c9) (w 0x14008832f0a76 0x1740e08078814b 0x3bc07e867b03ee 0xcbc29d8a650312)))) (q (q (q (w 0x134c0508011014a 0x6400885a10026 0x1c3429d80f48033 0x29ea00cc0110032) (w 0x1e6330863b080e 0x235454f820f0109 0x1c00685f0810b 0x213c05180078032)) (q (w 0x64049859f0022 0x150403540a3800a 0x640518349016e 0x384552406b8022) (w 0x9c01440a3801a 0x2a041b980710846 0x17c40fa80010336 0xb240e140299692))) (q (q (w 0x1c0f98be10476 0x246443940a58032 0x29600280a4814f 0x28c1da89730051) (w 0x1ac0fa8407000e 0x28400c85f1014a 0x1c35f4029800a 0x3c2003c0290b66)) (q (w 0x6400880070106 0x22b433a4007800a 0x5c00340199432 0x1c04605872e800f) (w 0x2d2400886710d56 0xa4c32782fe8053 0x92c035c05700aa 0x1c0088a650f82)))))) (q (q (q (q (q (w 0xe601c85fe8143 0x20e42d6802502fd 0x22432b875715a2 0xb2c52f862d002a) (w 0x144c00186750e0a 0x299400380a103ee 0x2860148b490022 0xbfc02488170d01)) (q (w 0x44003881900f6 0x169c50281888147 0x28c0fb8513014b 0xa45a480110142) (w 0xecc16e806a8143 0x2994003824b1086 0xefc125406b8022 0x166c1bc86808147))) (q (q (w 0x4400382ff00f6 0x1dc54e40a980d6 0x206203bc6030f76 0x284014806b0152) (w 0xecc149854880d7 0xefc16540a9802a 0x2940088a65097a 0x28403581f70a26)) (q (w 0x1ae0148b490022 0xc075842516d1 0x1c03584d10b0e 0x4ec03b40a19692) (w 0x19d438280ef13d6 0x2865a480070142 0x12f407783b30495 0x210c12540a58022)))) (q (q (q (w 0xbfa052c0a50157 0x440528b4f1816 0x1d4c05140a5800e 0x4453280a1014a) (w 0xa050c06b1692 0x6438240a38a26 0x28428987d50146 0xa45a4801100d6)) (q (w 0x15c01280768033 0x299400386bd0bfe 0x1ae00c80290022 0x1aa03bc6590d7d) (w 0x1af2035c0191052 0x1ac289881d0072 0xa400c86670d4e 0x1cfa00cc01114ca))) (q (q (w 0x62014c7370a56 0x1b6439e4019802e 0x43c3ca86e28073 0x158c2ec8193119a) (w 0x1ae003803f0a9e 0x19f43c387750321 0x39439e40a18e1e 0x229433887010e6a)) (q (w 0x18a051c1f70f82 0x1aac338870101de 0x18e08e846d070a 0x1f040088097114a) (w 0x1cd2052c0070032 0x22943e086710072 0x25c05287c10022 0x18c00c4039800e))))) (q (q (q (q (w 0x296003809a80c7 0x17fc182806b00ad 0x21405286bd18c2 0x1ae00382ff0022) (w 0x1ac045808f0311 0x44212897501d6 0x562035c385000e 0x18c17f806b0136)) (q (w 0x18e00c8039000e 0x10e402c89530015 0xf5c4638001084a 0xe403184d10b0e) (w 0x1c0201cc019000e 0x5202cc6ab00ce 0x4402782cb115e 0x1c3c172871280c7))) (q (q (w 0x16403180110cda 0x1f0428981f71262 0x16600c80390fb6 0x4402c80a30141) (w 0xe4202cc03903ee 0x1c1b9817f004a 0x148c020880c80cf 0x74020c82100ce)) (q (w 0x6401c805908fa 0x1b6c1ba80ac803b 0x19e35586710e02 0x1bd400585071551) (w 0x27416580150112 0x2240194015800e 0x1944125894515f6 0x4452f80150e26)))) (q (q (q (w 0x259403385510002 0x144c0fb805f118e 0x13440088a1b00b2 0x643e0801d0faa) (w 0x2d2401c847d000e 0x761fa8080802b 0x14ec33d80430e19 0x2ec2da87368067)) (q (w 0x1cfc41a80398022 0x29400c4059802a 0x2ac05482ca80cf 0x16400a806703ee) (w 0x1ae00380be80cf 0x23c3f540818032 0x14ec1c2867b0e1a 0x144c01940858022))) (q (q (w 0x19c2f381d1010a 0x16400c80110102 0x1adc41480768033 0x6600a80110032) (w 0x6400a84d10095 0xec1654033800e 0xcc0fb80ab0fba 0x1f7402c87c1002a)) (q (w 0x3bc02140338032 0xcc29f870b0cf2 0xce00c80590022 0x4e5a080130021) (w 0x5400c87dd0066 0x1cfa00ac0171692 0x1400a40198072 0x4451c82d2802b)))))))) (q (q (q (q (q (q (w 0xa4c16940338fba 0x28144c784b88073 0x7da01dc7050e16 0x10e07580fd0c06) (w 0x1cba02cc20d0021 0x109431380590002 0x19e00a800700aa 0x29a03bc13b04c5)) (q (w 0x29c40e084ed03f2 0x203403b817f0ac6 0x201c1c4864d0276 0x3f425e872f0002) (w 0x15c048806703ee 0x1cf4008804f000e 0x13c41a824b0e72 0x458740678022))) (q (q (w 0x42402c88f30016 0x25c02a842504c2 0x1de00a80070022 0x9844798abd161d) (w 0x20400187568103 0x5fa001c0fd0022 0x23643308405145e 0x209c037807310e6)) (q (w 0x18c01082df0712 0x7dc07e80030002 0x44027800700ee 0x19c02b80910bca) (w 0x1ac27f88188007 0x19c00182cb169a 0x72001c011009e 0x244010865f1116)))) (q (q (q (w 0x7dc02380010e1e 0x92c389800705fe 0x1c17f8049104a 0xc3898011009e) (w 0x18421489748007 0x202402e80531386 0x19441038015000e 0x1ebc1fa898f07fa)) (q (w 0x13c41a8028803b 0x1643ad40218022 0x25c21287c50136 0x84008804f000e) (w 0x67c3e28b0a8053 0x8401487db0596 0x72010c011009e 0x1c04389870f1086))) (q (q (w 0x4402780030042 0x7b40808a0a8007 0x1c21280250062 0x8603684f4803b) (w 0x2ada014c5650471 0x88c57c4047961e 0x12f402389f3118e 0x74021818f03ee)) (q (w 0xa4c01280310dea 0x1c00880570112 0x12b43c64047813a 0xe4428b807f0b52) (w 0x760038425003a 0x13e0088a65013d 0x1041b7837d0055 0x12f40c4806f009e))))) (q (q (q (q (w 0x740fb87db01fa 0xae0018011008e 0x15945688acf1351 0x1f438240478052) (w 0x27cc2808020809f 0x19440278041118e 0x94018818f008e 0x7dc00880570112)) (q (w 0x124125800705fe 0x14ec3898003000e 0x86008802b0e1a 0x154075809b0825) (w 0x67a015c0070022 0x7dc55b80478132 0xae02b82930056 0x42027cc070085))) (q (q (w 0x13c25e40558ede 0x4402a881900f6 0x13e00380210056 0x13c08e801f0f4d) (w 0x4200fc015000e 0x2403a404f8176 0x1e44f8803f0856 0x2600080070cc2)) (q (w 0xb7c0088ae90495 0x1cc02a804f0012 0x1f6c07e818900de 0x44015801f03ee) (w 0x92a001c0210006 0x1c4c421853b0092 0x1c00880030e1a 0x1bdc03440038042)))) (q (q (q (w 0xb3a004c0eb0086 0x1f7400884bd161e 0x134400384390526 0x10e42c384250012) (w 0x2600184d1000e 0x2400080370015 0x5400384250872 0x15a004c00309a2)) (q (w 0x1cd402781f10072 0xca00fc0fd0022 0x275c02b829301fa 0x286c12580570526) (w 0x7dc00f87dd0022 0x2600187dd0012 0x124c029804d1555 0x301c56888931416))) (q (q (w 0x9ec1fa83f90ca2 0x286c00a8045082e 0xc382803b140a 0x2417f81f70022) (w 0x14f402b8089000e 0x7dc001870b0e0a 0x7e004800705fe 0x4ec1bf880d02fd)) (q (w 0x1c0138955005a 0x2d7c3188a0a8043 0x13ec008871f07ea 0x2e40e28726804f) (w 0x24fc10581e7016a 0x540178011007a 0x8601080268057 0x1c013c56d00a1)))))) (q (q (q (q (w 0x17c1b940339042 0xdfc01988e7076a 0xac01080eb005a 0xfd432889c3005e) (w 0x4427d871f1116 0x1c2c38984d1002a 0x2c04882ff104a 0x86000800700ae)) (q (w 0x9c0388857137d 0x26a4283855d0422 0xd43d08495011a 0x231c1db896507aa) (w 0x2c010870f00be 0x5402b80890122 0x1c4c380800309a2 0x1c00482ff03ee))) (q (q (w 0x1c2c323801f0002 0x4450d80090e26 0x11c45740098006 0x6416580fd00ae) (w 0x1c2a005c0111436 0x2c38687150242 0x1c004804b03ee 0xe00187dd09a2)) (q (w 0x26008801d0035 0x63c014807d0c95 0x27443c80250062 0x4435788a50d72) (w 0x140420180fe8017 0x1ae404e804110f2 0x43118389114a 0x4400481f70016)))) (q (q (q (w 0x2441498b050d4e 0x1a9c00880570112 0x1aac008808b0496 0x1af411786a702b2) (w 0x1a9c0ac80128003 0x1312000c0030002 0x24400684ab004e 0x1c2f887cb00ae)) (q (w 0x21c3b040038002 0x1945d2817f077a 0x25403a818d00b6 0x340fa800f0956) (w 0x1e00380010be2 0x4404180030495 0x404980230b4e 0xc00386108007))) (q (w 0x20c04980230b4e 0x1400b80110002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h48 h91 h95 h97 h109 h112 h114 h117 h124 h136
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z967 u91 91),Z2041,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z330,Z1223,(R (R Z2275 u112 112) u124 124),(R Z3938 u124 124)⟩,⟨Z539,(R u95 Z1485 95),Z2679,(R Z4035 u91 91)⟩,⟨Z723,Z1780,Z2978,(R (R Z4160 u117 117) u124 124)⟩⟩,⟨⟨(R u65 Z125 65),Z1038,(R u109 Z2096 109),Z3582⟩,⟨Z383,Z1280,(R Z2354 u45 45),Z3960⟩,⟨Z595,Z1535,Z2756,Z4059⟩,⟨(R u48 Z781 48),(R u98 Z1828 98),(R u63 Z3031 63),(R u48 Z781 48)⟩⟩,⟨⟨(R Z191 u66 66),Z1126,(R u98 Z2152 98),Z3854⟩,⟨(R u65 Z434 65),(R u82 Z1332 82),(R u48 Z2448 48),Z3982⟩,⟨Z630,(R u127 (R u95 Z1594 95) 127),(R u63 Z2826 63),Z4079⟩,⟨Z809,(R u34 Z1916 34),Z3184,Z809⟩⟩,⟨⟨Z282,Z1191,Z2211,(R Z3916 u124 124)⟩,⟨Z497,Z1403,(R Z2616 u179 179),(R Z4013 u124 124)⟩,⟨(R Z694 u142 142),(R u34 (R u1 Z1668 1) 34),(R Z2933 u185 185),Z4118⟩,⟨(R u82 Z901 82),(R Z1982 u167 167),(R u63 Z3234 63),(R u82 Z901 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z974 18),Z2053,Z3318⟩,⟨Z335,Z1227,(R u109 Z2320 109),Z3943⟩,⟨Z547,Z1502,(R (R Z2697 u114 114) u124 124),(R Z4042 u91 91)⟩,⟨(R (R Z749 u31 31) u143 143),Z1791,Z3001,Z4164⟩⟩,⟨⟨(R u65 Z129 65),(R Z1071 u117 117),Z2106,Z3639⟩,⟨Z391,(R Z1287 u91 91),(R u109 Z2364 109),Z3965⟩,⟨Z605,Z1540,(R (R Z2802 u114 114) u117 117),(R Z4063 u124 124)⟩,⟨(R u48 Z786 48),(R u98 Z1838 98),Z3079,(R u48 Z786 48)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1151 u31 31) u151 151),(R u98 Z2160 98),Z3896⟩,⟨(R u65 Z443 65),Z1351,(R (R u48 Z2460 48) u176 176),Z3986⟩,⟨(R u109 Z648 109),Z1606,(R Z2881 u184 184),Z4095⟩,⟨Z817,(R u98 Z1938 98),(R Z3200 u190 190),Z817⟩⟩,⟨⟨Z293,Z1202,(R (R Z2221 u111 111) u123 123),Z3921⟩,⟨(R Z510 u66 66),Z1432,Z2624,Z4018⟩,⟨Z705,(R u34 Z1716 34),Z2946,(R Z4122 u124 124)⟩,⟨(R u82 Z907 82),Z1997,(R u63 Z3239 63),(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1007 82),(R Z2061 u112 112),Z3488⟩,⟨Z344,Z1231,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3947⟩,⟨(R Z561 u91 91),Z1510,Z2709,(R Z4047 u91 91)⟩,⟨(R u95 Z758 95),(R Z1796 u97 97),(R (R Z3015 u114 114) u124 124),(R u95 Z758 95)⟩⟩,⟨⟨Z174,(R u82 Z1103 82),(R u34 Z2122 34),Z3745⟩,⟨Z400,(R u82 Z1316 82),(R Z2381 u112 112),Z3970⟩,⟨Z612,Z1546,(R u63 Z2811 63),Z4068⟩,⟨(R u48 Z793 48),Z1850,(R Z3096 u188 188),(R u48 Z793 48)⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1160 95),Z2170,(R Z3901 u91 91)⟩,⟨(R u65 Z450 65),(R (R Z1366 u31 31) u155 155),(R (R (R Z2537 u97 97) u114 114) u117 117),Z3995⟩,⟨(R u109 Z653 109),(R (R Z1631 u31 31) u160 160),Z2898,Z4103⟩,⟨(R Z828 u112 112),(R u98 Z1948 98),Z3222,(R Z828 u112 112)⟩⟩,⟨⟨Z305,Z1212,(R u48 Z2230 48),Z3925⟩,⟨Z519,Z1457,(R Z2643 u119 119),Z4023⟩,⟨Z715,(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),(R Z4149 u124 124)⟩,⟨Z935,(R (R Z2009 u111 111) u119 119),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z935⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1011 82),(R Z2089 u45 45),Z3498⟩,⟨Z350,Z1260,(R u48 Z2342 48),(R Z3956 u117 117)⟩,⟨Z565,Z1530,(R Z2724 u181 181),Z4051⟩,⟨(R Z772 u111 111),(R u34 Z1811 34),(R u63 Z3024 63),(R Z772 u111 111)⟩⟩,⟨⟨Z185,(R u82 Z1115 82),(R u34 Z2134 34),Z3799⟩,⟨Z404,(R u82 Z1325 82),(R u63 Z2399 63),Z3977⟩,⟨Z617,Z1552,(R u63 Z2820 63),Z4075⟩,⟨(R u48 Z797 48),(R u109 Z1887 109),(R u63 Z3135 63),(R u48 Z797 48)⟩⟩,⟨⟨Z244,(R Z1178 u119 119),(R Z2196 u171 171),Z3907⟩,⟨(R Z484 u2 2),Z1398,(R u34 (R u18 Z2561 18) 34),(R Z4008 u117 117)⟩,⟨(R u109 Z660 109),(R u95 Z1640 95),(R Z2908 u119 119),Z4111⟩,⟨(R u82 (R u65 Z862 65) 82),Z1958,(R (R Z3226 u125 125) u128 128),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z317,Z1216,Z2258,Z3934⟩,⟨Z529,(R (R Z1473 u31 31) u157 157),Z2647,Z4031⟩,⟨Z719,Z1768,(R (R Z2964 u123 123) u125 125),(R Z4156 u124 124)⟩,⟨Z953,(R u48 Z2020 48),(R u63 Z3268 63),Z953⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z969 u91 91),Z2043,(R u63 Z3273 63)⟩,⟨Z331,Z1224,(R u109 Z2307 109),Z3939⟩,⟨Z542,(R Z1498 u125 125),Z2680,(R Z4036 u91 91)⟩,⟨Z724,Z1781,Z2990,(R Z4161 u117 117)⟩⟩,⟨⟨(R u65 Z126 65),Z1043,(R u109 Z2097 109),Z3613⟩,⟨Z385,(R Z1282 u91 91),(R u109 Z2361 109),Z3962⟩,⟨Z599,Z1536,Z2793,(R Z4060 u117 117)⟩,⟨Z783,(R u98 Z1829 98),(R u63 Z3035 63),Z783⟩⟩,⟨⟨Z194,Z1129,(R u98 Z2154 98),Z3866⟩,⟨(R u65 Z437 65),(R u82 Z1334 82),(R (R u48 Z2456 48) u176 176),(R Z3983 u91 91)⟩,⟨Z632,(R u127 (R u95 Z1595 95) 127),Z2859,Z4081⟩,⟨Z811,(R u98 Z1932 98),Z3185,Z811⟩⟩,⟨⟨Z287,Z1192,(R (R Z2217 u111 111) u123 123),Z3917⟩,⟨Z498,Z1404,(R Z2619 u179 179),(R Z4014 u124 124)⟩,⟨Z702,(R u34 (R u1 Z1669 1) 34),(R Z2934 u185 185),(R Z4119 u117 117)⟩,⟨(R u82 Z902 82),(R Z1983 u167 167),(R u63 Z3235 63),(R u82 Z902 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z997 82),Z2056,Z3325⟩,⟨Z336,Z1228,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3944 u91 91)⟩,⟨Z551,Z1503,(R (R Z2699 u114 114) u124 124),(R Z4044 u91 91)⟩,⟨(R (R Z750 u31 31) u143 143),Z1792,Z3010,(R Z4165 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1072 u117 117),(R u109 Z2109 109),Z3641⟩,⟨Z395,(R u18 Z1290 18),(R u109 Z2365 109),Z3966⟩,⟨Z606,Z1541,(R (R Z2804 u114 114) u117 117),Z4064⟩,⟨(R u48 Z787 48),(R u98 Z1839 98),(R Z3092 u188 188),(R u48 Z787 48)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1153 u31 31) u151 151),(R u98 Z2161 98),Z3897⟩,⟨(R u65 Z446 65),Z1356,(R (R u48 Z2461 48) u176 176),Z3987⟩,⟨Z650,(R (R Z1628 u31 31) u160 160),(R Z2883 u184 184),Z4097⟩,⟨Z820,(R u98 Z1942 98),(R Z3201 u190 190),Z820⟩⟩,⟨⟨(R Z296 u66 66),Z1205,(R (R Z2222 u111 111) u123 123),Z3922⟩,⟨Z512,Z1437,Z2630,Z4019⟩,⟨Z706,(R u34 (R Z1729 u2 2) 34),Z2947,Z4123⟩,⟨(R u82 Z910 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3241 63),(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1008 82),(R Z2062 u112 112),Z3489⟩,⟨Z345,Z1235,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3949⟩,⟨(R Z562 u91 91),Z1512,Z2713,(R (R Z4048 u91 91) u124 124)⟩,⟨(R u95 Z762 95),Z1799,(R (R Z3017 u114 114) u124 124),(R u95 Z762 95)⟩⟩,⟨⟨Z175,(R u82 Z1107 82),(R u34 Z2125 34),Z3756⟩,⟨Z401,(R u82 Z1319 82),(R u63 (R u48 Z2388 48) 63),Z3973⟩,⟨Z613,Z1547,(R u63 Z2814 63),Z4071⟩,⟨Z794,Z1852,(R u63 Z3125 63),Z794⟩⟩,⟨⟨(R u65 Z233 65),Z1161,(R Z2191 u171 171),Z3902⟩,⟨(R u65 Z452 65),(R (R Z1367 u31 31) u155 155),(R (R (R Z2539 u97 97) u114 114) u117 117),Z3996⟩,⟨(R u109 Z654 109),(R u95 Z1633 95),Z2901,Z4108⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1949 98),Z3223,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z308,Z1213,Z2233,Z3926⟩,⟨Z522,(R (R Z1469 u31 31) u157 157),(R Z2644 u123 123),Z4028⟩,⟨Z716,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2960 u123 123) u125 125),(R Z4153 u117 117)⟩,⟨Z940,(R (R Z2010 u111 111) u119 119),(R u63 Z3265 63),Z940⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1012 82),(R u109 Z2091 109),Z3546⟩,⟨Z351,Z1267,(R u48 Z2343 48),Z3957⟩,⟨(R Z588 u140 140),Z1532,(R Z2726 u181 181),Z4053⟩,⟨Z777,(R u34 Z1813 34),(R u63 Z3025 63),Z777⟩⟩,⟨⟨Z186,(R u82 Z1119 82),(R u98 Z2145 98),Z3823⟩,⟨Z405,(R u82 Z1328 82),(R u63 Z2401 63),Z3978⟩,⟨Z618,(R u127 (R u95 Z1583 95) 127),(R u63 Z2821 63),Z4076⟩,⟨Z804,(R u109 Z1893 109),(R u63 Z3137 63),Z804⟩⟩,⟨⟨Z275,Z1182,Z2198,(R Z3913 u117 117)⟩,⟨Z486,Z1399,Z2594,Z4010⟩,⟨(R u109 Z663 109),(R Z1658 u128 128),(R (R Z2909 u119 119) u128 128),(R Z4112 u124 124)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1968,(R (R Z3227 u125 125) u128 128),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z320,Z1217,(R (R Z2270 u112 112) u124 124),(R Z3935 u117 117)⟩,⟨Z530,(R u95 Z1474 95),Z2652,(R Z4032 u124 124)⟩,⟨Z720,Z1777,Z2965,Z4157⟩,⟨Z962,(R u48 Z2028 48),(R u63 Z3269 63),Z962⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z970,Z2044,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z332,Z1225,(R u109 Z2309 109),Z3940⟩,⟨Z543,Z1500,Z2683,(R Z4038 u91 91)⟩,⟨(R (R Z747 u31 31) u143 143),Z1789,Z2997,Z4162⟩⟩,⟨⟨(R u65 Z127 65),Z1057,(R u109 Z2102 109),Z3633⟩,⟨Z386,(R Z1283 u91 91),(R u109 Z2362 109),Z3963⟩,⟨Z600,Z1538,Z2794,Z4061⟩,⟨(R u48 Z784 48),(R u98 Z1836 98),(R u63 Z3036 63),(R u48 Z784 48)⟩⟩,⟨⟨(R u1 Z205 1),Z1139,(R u98 Z2157 98),Z3868⟩,⟨(R u65 Z440 65),Z1337,(R (R u48 Z2458 48) u176 176),(R Z3984 u91 91)⟩,⟨Z645,(R u127 (R u95 Z1599 95) 127),Z2869,Z4091⟩,⟨Z814,(R u98 Z1936 98),(R Z3198 u190 190),Z814⟩⟩,⟨⟨Z288,Z1196,(R Z2218 u111 111),Z3918⟩,⟨Z504,Z1413,(R Z2620 u179 179),Z4016⟩,⟨Z703,(R u34 Z1714 34),(R Z2935 u185 185),Z4120⟩,⟨(R u82 Z903 82),(R Z1984 u167 167),(R u63 Z3237 63),(R u82 Z903 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z998 82),(R Z2058 u112 112),Z3327⟩,⟨Z341,Z1229,(R (R u109 Z2324 109) u111 111),Z3945⟩,⟨Z556,Z1504,Z2704,(R (R Z4045 u91 91) u117 117)⟩,⟨(R u95 Z753 95),(R Z1794 u97 97),(R (R Z3012 u114 114) u124 124),Z4166⟩⟩,⟨⟨Z139,(R Z1074 u117 117),(R Z2114 u97 97),Z3644⟩,⟨Z398,(R u18 Z1293 18),Z2374,Z3967⟩,⟨Z607,Z1542,(R Z2805 u114 114),Z4065⟩,⟨(R u48 Z790 48),(R u98 Z1840 98),(R Z3093 u188 188),(R u48 Z790 48)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1154 u31 31) u151 151),(R u98 Z2163 98),Z3899⟩,⟨(R u65 Z447 65),(R (R Z1363 u31 31) u155 155),Z2488,Z3988⟩,⟨(R u109 Z651 109),(R (R Z1629 u31 31) u160 160),(R Z2884 u184 184),(R Z4099 u124 124)⟩,⟨(R Z826 u112 112),(R u98 Z1943 98),Z3220,(R Z826 u112 112)⟩⟩,⟨⟨(R Z298 u66 66),Z1210,Z2223,(R Z3923 u91 91)⟩,⟨Z517,(R (R Z1442 u91 91) u124 124),(R (R Z2641 u119 119) u123 123),Z4020⟩,⟨Z711,(R u98 Z1735 98),Z2948,(R Z4143 u117 117)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2006 u111 111),(R u63 Z3242 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1009 82),(R Z2063 u112 112),Z3493⟩,⟨Z346,Z1248,Z2329,Z3950⟩,⟨(R Z563 u91 91),Z1516,(R Z2721 u181 181),(R Z4049 u91 91)⟩,⟨(R u95 Z764 95),(R u34 Z1800 34),(R u63 Z3019 63),(R u95 Z764 95)⟩⟩,⟨⟨Z176,(R u82 Z1109 82),(R u34 Z2128 34),Z3793⟩,⟨Z402,(R u82 Z1322 82),(R u63 (R u48 Z2390 48) 63),Z3975⟩,⟨Z614,Z1548,(R u63 Z2815 63),Z4073⟩,⟨(R u48 Z795 48),(R u109 Z1880 109),(R u63 Z3126 63),(R u48 Z795 48)⟩⟩,⟨⟨(R u65 Z238 65),(R u95 Z1163 95),(R Z2193 u171 171),Z3903⟩,⟨Z455,Z1394,(R u34 (R u18 Z2557 18) 34),Z4006⟩,⟨(R u109 Z657 109),(R u95 Z1634 95),(R (R Z2906 u119 119) u128 128),(R Z4109 u117 117)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),(R (R Z3224 u125 125) u128 128),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z309,Z1214,(R u48 Z2242 48),Z3928⟩,⟨Z525,(R (R Z1470 u31 31) u157 157),(R (R Z2645 u119 119) u123 123),(R Z4029 u117 117)⟩,⟨Z717,Z1746,(R (R Z2961 u123 123) u125 125),Z4154⟩,⟨Z941,Z2011,(R u63 Z3266 63),Z941⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1021,Z2093,Z3553⟩,⟨Z380,Z1268,(R u48 Z2344 48),Z3958⟩,⟨Z593,Z1533,Z2753,Z4054⟩,⟨Z778,(R u98 Z1826 98),(R u63 Z3029 63),Z778⟩⟩,⟨⟨Z187,(R u82 Z1120 82),(R u98 Z2148 98),Z3847⟩,⟨(R u1 Z420 1),(R u82 Z1329 82),(R u63 Z2402 63),(R Z3979 u124 124)⟩,⟨Z620,(R u127 (R u95 Z1588 95) 127),(R u63 Z2823 63),(R Z4077 u124 124)⟩,⟨Z805,(R (R Z1901 u97 97) u117 117),(R u63 Z3139 63),Z805⟩⟩,⟨⟨Z276,Z1187,Z2200,Z3914⟩,⟨Z489,Z1400,Z2603,Z4011⟩,⟨(R u109 Z664 109),(R u34 (R u1 Z1663 1) 34),(R (R Z2910 u119 119) u128 128),Z4113⟩,⟨(R u82 (R u65 Z866 65) 82),Z1977,(R u63 Z3232 63),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z328,Z1218,(R (R Z2272 u112 112) u124 124),Z3936⟩,⟨Z531,(R u95 Z1476 95),Z2670,Z4033⟩,⟨Z721,Z1778,Z2966,(R Z4158 u117 117)⟩,⟨(R Z964 u91 91),(R u48 Z2031 48),(R u63 (R u48 Z3270 48) 63),(R Z964 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z971 18),Z2047,Z3317⟩,⟨Z333,Z1226,(R u109 Z2311 109),Z3942⟩,⟨Z545,Z1501,Z2692,(R Z4039 u91 91)⟩,⟨(R (R Z748 u31 31) u143 143),Z1790,Z2998,(R Z4163 u124 124)⟩⟩,⟨⟨(R u65 Z128 65),Z1063,(R u109 Z2103 109),Z3635⟩,⟨Z389,(R Z1285 u91 91),(R u109 Z2363 109),(R Z3964 u91 91)⟩,⟨Z601,Z1539,Z2799,Z4062⟩,⟨Z785,(R u98 Z1837 98),(R u63 Z3037 63),Z785⟩⟩,⟨⟨(R u65 Z221 65),Z1148,(R u98 Z2158 98),Z3895⟩,⟨(R u65 Z441 65),Z1350,(R (R u48 Z2459 48) u176 176),Z3985⟩,⟨Z646,(R u95 (R Z1600 u91 91) 95),(R Z2880 u184 184),(R Z4093 u117 117)⟩,⟨Z815,(R u98 Z1937 98),(R Z3199 u190 190),Z815⟩⟩,⟨⟨Z289,Z1199,(R (R Z2219 u111 111) u123 123),Z3919⟩,⟨(R Z509 u66 66),Z1418,Z2623,(R Z4017 u91 91)⟩,⟨Z704,(R u34 Z1715 34),(R Z2938 u185 185),Z4121⟩,⟨(R u82 Z906 82),Z1985,(R u63 Z3238 63),(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1000 82),(R Z2059 u112 112),Z3412⟩,⟨Z342,Z1230,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3946⟩,⟨(R Z559 u91 91),Z1509,Z2705,(R Z4046 u91 91)⟩,⟨(R u95 Z756 95),(R Z1795 u97 97),(R (R Z3013 u114 114) u124 124),(R Z4167 u124 124)⟩⟩,⟨⟨Z172,(R u18 Z1087 18),(R u34 Z2119 34),Z3706⟩,⟨Z399,(R u18 Z1303 18),Z2375,Z3969⟩,⟨Z611,Z1545,(R u63 Z2808 63),Z4067⟩,⟨(R u48 Z792 48),(R u98 Z1841 98),(R Z3094 u188 188),(R u48 Z792 48)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1155 u31 31) u151 151),Z2166,Z3900⟩,⟨(R u65 Z449 65),(R (R Z1364 u31 31) u155 155),Z2499,Z3994⟩,⟨Z652,(R (R Z1630 u31 31) u160 160),Z2897,Z4101⟩,⟨(R Z827 u112 112),(R u98 Z1944 98),Z3221,(R Z827 u112 112)⟩⟩,⟨⟨Z300,Z1211,(R u48 Z2229 48),Z3924⟩,⟨Z518,Z1447,(R (R Z2642 u119 119) u123 123),Z4022⟩,⟨Z714,(R u98 Z1736 98),Z2958,Z4147⟩,⟨Z917,(R (R Z2008 u111 111) u119 119),(R u63 Z3244 63),Z917⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1010 82),Z2064,Z3495⟩,⟨Z347,Z1259,(R u48 Z2341 48),Z3955⟩,⟨(R Z564 u91 91),Z1529,(R Z2722 u181 181),Z4050⟩,⟨(R u95 Z767 95),(R u34 Z1802 34),(R u63 Z3023 63),(R u95 Z767 95)⟩⟩,⟨⟨Z184,(R u82 Z1113 82),(R u34 Z2131 34),Z3794⟩,⟨Z403,(R u82 Z1323 82),(R u63 (R u48 Z2392 48) 63),(R Z3976 u117 117)⟩,⟨Z616,Z1551,(R u63 Z2817 63),(R Z4074 u117 117)⟩,⟨(R u48 Z796 48),Z1882,(R u63 Z3128 63),(R u48 Z796 48)⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1172 95),(R Z2195 u171 171),Z3906⟩,⟨Z459,Z1395,(R u34 (R u18 Z2560 18) 34),(R Z4007 u117 117)⟩,⟨(R u109 Z659 109),(R u95 Z1637 95),(R (R Z2907 u119 119) u128 128),Z4110⟩,⟨(R u82 (R u65 Z859 65) 82),Z1955,(R (R Z3225 u125 125) u128 128),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z310,Z1215,Z2253,Z3929⟩,⟨Z528,(R (R Z1471 u31 31) u157 157),(R (R Z2646 u119 119) u123 123),Z4030⟩,⟨Z718,Z1763,(R Z2963 u125 125),Z4155⟩,⟨Z950,(R u48 Z2019 48),(R u63 (R u48 Z3267 48) 63),Z950⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1023,Z2094,Z3560⟩,⟨Z382,Z1271,(R u48 Z2345 48),(R Z3959 u124 124)⟩,⟨Z594,Z1534,Z2755,Z4057⟩,⟨Z780,(R u98 Z1827 98),(R u63 Z3030 63),Z780⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1121 82),(R u98 Z2151 98),Z3848⟩,⟨(R u1 Z423 1),(R u82 Z1331 82),(R u48 Z2440 48),Z3980⟩,⟨Z621,(R u127 (R u95 Z1589 95) 127),(R u63 Z2824 63),Z4078⟩,⟨Z808,(R u34 Z1911 34),Z3177,Z808⟩⟩,⟨⟨Z281,Z1190,Z2205,Z3915⟩,⟨Z491,Z1401,(R Z2615 u179 179),Z4012⟩,⟨Z665,(R u34 (R u1 Z1666 1) 34),Z2912,Z4116⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1979 u167 167),(R u63 Z3233 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z329,Z1222,(R (R Z2274 u112 112) u124 124),Z3937⟩,⟨Z532,Z1479,Z2671,(R Z4034 u91 91)⟩,⟨Z722,Z1779,Z2977,(R Z4159 u117 117)⟩,⟨(R Z965 u91 91),Z2040,(R u63 Z3271 63),(R Z965 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
