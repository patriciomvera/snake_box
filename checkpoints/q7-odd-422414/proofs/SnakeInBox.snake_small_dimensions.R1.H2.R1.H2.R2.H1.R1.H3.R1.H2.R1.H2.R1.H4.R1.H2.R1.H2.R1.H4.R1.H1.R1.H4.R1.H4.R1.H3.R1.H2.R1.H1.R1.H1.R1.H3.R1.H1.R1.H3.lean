import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2576342 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12282290327) (lf 129758144512170) (lf 133053390143546)) (node (lf 2951695242168969052168) (lf 1663051) (lf 2039929) (lf 16643981413)) (node (lf 120407060603027) (lf 16443449557) (lf 10939924496) (lf 120407060603027)) (node (lf 15637749927) (lf 6510338139) (lf 131951999451166) (lf 15637749927))) (node (node (lf 10134610055) (lf 102816283967642) (lf 7449960551) (lf 16107724912)) (node (lf 12013756563) (lf 14832738445) (lf 8255266875) (lf 136355683172466)) (node (lf 121506572230805) (lf 66526963769431) (lf 85772107743256) (lf 121506572230805)) (node (lf 6862972516324592599178) (lf 123709823844560) (lf 15436374118) (lf 6862972516324592599178))) (node (node (lf 11476787339) (lf 1663171) (lf 1990771) (lf 16643981390)) (node (lf 118208171548823) (lf 132506252353741) (lf 778303) (lf 118208171548823)) (node (lf 53328528793617) (lf 9150562459341049888920) (lf 136349643374616) (lf 53328528793617)) (node (lf 96218744414351) (lf 1908965) (lf 15369355310) (lf 96218744414351))) (node (node (lf 43433863553039) (lf 56630687948871) (lf 68727597867093) (lf 131956025983066)) (node (lf 14563877015) (lf 120410953392339) (lf 3211569) (lf 14563877015)) (node (lf 1417385) (lf 68725987057755) (lf 133051376877596) (lf 1417385)) (node (lf 63225610002451) (lf 66528037642313) (lf 126456051843126) (lf 63225610002451)))) (node (node (node (lf 1597575) (lf 1384601) (lf 68727060930667) (lf 1597518)) (node (lf 79724123619464) (lf 129207314784459) (lf 70376865202264) (lf 128658296356966)) (node (lf 102815008776339) (lf 1761367) (lf 13087408144) (lf 102815008776339)) (node (lf 1400875) (lf 6376087639) (lf 11678277678) (lf 1400875))) (node (node (lf 7305658333200028598407) (lf 12483657884) (lf 7449927727) (lf 16644595832)) (node (lf 117108525703317) (lf 4058707078566841499662) (lf 576529479968391276) (lf 117108525703317)) (node (lf 990878240020267148) (lf 66526426767385) (lf 100065759117336) (lf 990878240020267148)) (node (lf 3288703019) (lf 123709823844560) (lf 16241680498) (lf 3288703019))) (node (node (lf 13624500363) (lf 1646787) (lf 549502933931933778) (lf 14362124374)) (node (lf 100615985488007) (lf 123709085524113) (lf 8658067553) (lf 100615985488007)) (node (lf 53328528744465) (lf 4501428942933745811482) (lf 95667980976156) (lf 53328528744465)) (node (lf 11745411214) (lf 61029942616135) (lf 133052584837166) (lf 11745411214))) (node (node (lf 87420906365063) (lf 1035937878814244998) (lf 136355885383892) (lf 15369764960)) (node (lf 32437673631771) (lf 133605361344659) (lf 3293509) (lf 32437673631771)) (node (lf 1368103) (lf 68725718556701) (lf 95668115193886) (lf 1368103)) (node (lf 133603213598867) (lf 136905372803241) (lf 136351656640566) (lf 133603213598867)))) (node (node (node (lf 1335443) (lf 1531963) (lf 132507057873101) (lf 14631329882)) (node (lf 1204243) (lf 6241787981) (lf 8389615731) (lf 15436054630)) (node (lf 120409073901723) (lf 423386749323493398) (lf 123154966773776) (lf 120409073901723)) (node (lf 102816082665643) (lf 6376054815) (lf 1597603) (lf 102816082665643))) (node (node (lf 110511187370119) (lf 4228309039) (lf 4722875450107926216784) (lf 14630469710)) (node (lf 30238650343447) (lf 53331750412365) (lf 1056879) (lf 30238650343447)) (node (lf 10671571086) (lf 136904298930391) (lf 117657945423896) (lf 10671571086)) (node (lf 1417357) (lf 133606435250403) (lf 100067235512366) (lf 1417357))) (node (node (lf 112710479126669) (lf 1745097) (lf 16443662563) (lf 131955757547606)) (node (lf 7896026202252887867526) (lf 1008921229187940496) (lf 3162371) (lf 7896026202252887867526)) (node (lf 1368227) (lf 121510733373595) (lf 10469621788) (lf 1368227)) (node (lf 62125695672337) (lf 495453140528185382) (lf 12214362166) (lf 62125695672337))) (node (node (lf 96217938911367) (lf 14027399367) (lf 2039991) (lf 133055940280416)) (node (lf 32437673615379) (lf 1744981) (lf 3309923) (lf 32437673615379)) (node (lf 96218610196615) (lf 121510733455517) (lf 13087522846) (lf 96218610196615)) (node (lf 7852171315) (lf 4501501009324950700106) (lf 12482887738) (lf 7852171315)))) (node (node (node (lf 2617319431) (lf 4501284809600976371738) (lf 7584211051) (lf 15436636262)) (node (lf 10403094675) (lf 14832771277) (lf 8255332459) (lf 15704490090)) (node (lf 8043492070650799079562) (lf 14564384919) (lf 131951059927056) (lf 8043492070650799079562)) (node (lf 102816082649227) (lf 4722803383716721393696) (lf 14362632278) (lf 102816082649227))) (node (node (lf 900812294652502150) (lf 614467) (lf 16175169768) (lf 15435874382)) (node (lf 87421443301523) (lf 62127843434513) (lf 1007711) (lf 87421443301523)) (node (lf 18144022470673) (lf 123709622493337) (lf 126454038577176) (lf 18144022470673)) (node (lf 61026049777679) (lf 827491) (lf 11677581358) (lf 61026049777679))) (node (node (lf 1171471) (lf 1876181) (lf 16309182643) (lf 123159932829786)) (node (lf 396334361072549908) (lf 63228026216531) (lf 3178789) (lf 396334361072549908)) (node (lf 434221) (lf 120960977617050) (lf 15369207836) (lf 434221)) (node (lf 63225610018867) (lf 15504007335) (lf 119858981978166) (lf 63225610018867))) (node (node (lf 783713206245908614) (lf 14027399305) (lf 1892567) (lf 15704342629)) (node (lf 87421711769747) (lf 14564368595) (lf 3219847) (lf 87421711769747)) (node (lf 8486322021408760414342) (lf 1008927827197329564) (lf 123155906297886) (lf 8486322021408760414342)) (node (lf 34088551759894) (lf 130307900334251) (lf 15369453626) (lf 34088551759894))))) (node (node (node (node (lf 1138823) (lf 1499305) (lf 129758144315562) (lf 136351925076026)) (node (lf 114908697059469) (lf 50033081294923) (lf 576527280542384216) (lf 16644874360)) (node (lf 102814874558603) (lf 14564368533) (lf 95667175669776) (lf 102814874558603)) (node (lf 1384585) (lf 6510338135) (lf 133051511095326) (lf 1384585))) (node (node (lf 11208351879) (lf 1532077) (lf 7449960527) (lf 16241279043)) (node (lf 14161240211) (lf 61028331806795) (lf 8255135803) (lf 16241361010)) (node (lf 10537361549) (lf 53332287348761) (lf 86871619387416) (lf 10537361549)) (node (lf 8633859947400709554314) (lf 15101296856) (lf 15704342563) (lf 8633859947400709554314))) (node (node (lf 13624270987) (lf 1728707) (lf 67627817787475) (lf 1015886)) (node (lf 118207768879239) (lf 123709085556881) (lf 576527829895462974) (lf 118207768879239)) (node (lf 18143888220177) (lf 1794139) (lf 10201563160) (lf 18143888220177)) (node (lf 96218677297294) (lf 1941733) (lf 126455514972206) (lf 96218677297294))) (node (node (lf 43433863667727) (lf 47834057990151) (lf 68727597867061) (lf 133055537627226)) (node (lf 14563877001) (lf 133605361361107) (lf 3309875) (lf 14563877001)) (node (lf 1876137) (lf 53332555816989) (lf 136349911810076) (lf 1876137)) (node (lf 92487031319405306755432466) (lf 136905372803303) (lf 128655075131446) (lf 92487031319405306755432466)))) (node (node (node (lf 1204363) (lf 2039977) (lf 68727060930637) (lf 14362001475)) (node (lf 114358941237388) (lf 129207314768011) (lf 16712016089) (lf 131956831289446)) (node (lf 120407194820755) (lf 52232641470487) (lf 9664315408) (lf 120407194820755)) (node (lf 32438747504683) (lf 6376087631) (lf 12214255651) (lf 32438747504683))) (node (node (lf 1122313) (lf 4228341815) (lf 7449731119) (lf 1015875)) (node (lf 116558434312338) (lf 4058707078566841466894) (lf 576529479968391260) (lf 116558434312338)) (node (lf 1302559) (lf 123709622509781) (lf 102264782405656) (lf 1302559)) (node (lf 1417387) (lf 1859683) (lf 16644333688) (lf 1417387))) (node (node (lf 15944059559947) (lf 1679555) (lf 549502933931933746) (lf 15369683030)) (node (lf 118208171532423) (lf 132505178546321) (lf 8658034801) (lf 118208171532423)) (node (lf 319523) (lf 4501428942383386017818) (lf 100066027552796) (lf 319523)) (node (lf 96218677297294) (lf 61029808136231) (lf 136351119769646) (lf 96218677297294))) (node (node (lf 96216999387271) (lf 1646665) (lf 2040051) (lf 126458870415456)) (node (lf 50029859676187) (lf 8043744303020015894674) (lf 3342661) (lf 50029859676187)) (node (lf 30239724216359) (lf 123709890978005) (lf 100066161770526) (lf 30239724216359)) (node (lf 837769598262853778) (lf 132506789159081) (lf 12214829110) (lf 837769598262853778)))) (node (node (node (lf 1597587) (lf 549473243359494186) (lf 132507057873069) (lf 15033983072)) (node (lf 1812111379) (lf 14027432139) (lf 8389615723) (lf 131957099724906)) (node (lf 120409073868947) (lf 423386199232135190) (lf 15369109520) (lf 120409073868947)) (node (lf 96218878664843) (lf 6375989279) (lf 639011) (lf 96218878664843))) (node (node (lf 110511187435657) (lf 4228309023) (lf 4722875450107926216752) (lf 15033172046)) (node (lf 47830836387863) (lf 53331750412361) (lf 1056863) (lf 47830836387863)) (node (lf 10671538318) (lf 123709622509721) (lf 119856968712216) (lf 10671538318)) (node (lf 1941677) (lf 8634112179769926238370) (lf 102266258800686) (lf 1941677))) (node (node (lf 112711552868493) (lf 1876169) (lf 16443662547) (lf 133055269191766)) (node (lf 7896026205551489900678) (lf 1080978823225868432) (lf 3293443) (lf 7896026205551489900678)) (node (lf 1400995) (lf 120410684874907) (lf 117658213859356) (lf 1400995)) (node (lf 11216124826914795126824) (lf 495452590436827174) (lf 13087719478) (lf 11216124826914795126824))) (node (node (lf 711647915559436422) (lf 15638012103) (lf 1990887) (lf 136354475212896)) (node (lf 32437673615371) (lf 7852433491) (lf 3309933) (lf 32437673615371)) (node (lf 127005338443943) (lf 123709890928797) (lf 10603839518) (lf 127005338443943)) (node (lf 1499191) (lf 4501501009324950700074) (lf 117660227125306) (lf 1499191)))) (node (node (node (lf 9597689991) (lf 12550824107) (lf 7584211047) (lf 15704342595)) (node (lf 10403111059) (lf 15906513101) (lf 8255332443) (lf 133057014022256)) (node (lf 8043618171440365453450) (lf 14430134423) (lf 133050571571216) (lf 8043618171440365453450)) (node (lf 129205167055019) (lf 4722803383716721328160) (lf 14631067738) (lf 129205167055019))) (node (node (lf 9597722763) (lf 680003) (lf 16175169744) (lf 15704342606)) (node (lf 118207768879251) (lf 62127843418129) (lf 1007679) (lf 118207768879251)) (node (lf 53328528793629) (lf 136904298930377) (lf 128653061865496) (lf 53328528793629)) (node (lf 4058562945784431853582) (lf 893029) (lf 117659421818926) (lf 4058562945784431853582))) (node (node (lf 43431850270727) (lf 1026937276964864194) (lf 1099011914909499570) (lf 15369715802)) (node (lf 396334361072549896) (lf 50033618214931) (lf 3195173) (lf 396334361072549896)) (node (lf 10773348927599370633250) (lf 120960977551514) (lf 126454307012636) (lf 10773348927599370633250)) (node (lf 63225878454323) (lf 1044962122311188646) (lf 123157516910646) (lf 63225878454323))) (node (node (lf 1187857) (lf 15638143177) (lf 1892535) (lf 15705350250)) (node (lf 87421711769739) (lf 14832804051) (lf 83572547584016) (lf 87421711769739)) (node (lf 1384489) (lf 1008927827197264028) (lf 15369224222) (lf 1384489)) (node (lf 279253416822489110) (lf 130307900137643) (lf 126456320278586) (lf 279253416822489110))))) (node (node (node (node (lf 1204359) (lf 1499289) (lf 129207784521898) (lf 12483264570)) (node (lf 114908697059465) (lf 58829979639883) (lf 70376865300584) (lf 1015909)) (node (lf 120407060603019) (lf 16443482325) (lf 100065222246416) (lf 120407060603019)) (node (lf 1908905) (lf 6510338127) (lf 136350046027806) (lf 1908905))) (node (node (lf 13355835527) (lf 1532061) (lf 7449960495) (lf 16241942642)) (node (lf 14161436819) (lf 61028331806791) (lf 68727732084829) (lf 16644014200)) (node (lf 121506572181645) (lf 66526426882073) (lf 10939990040) (lf 121506572181645)) (node (lf 8633913990596238000266) (lf 15101296848) (lf 15704809578) (lf 8633913990596238000266))) (node (node (lf 11476885643) (lf 1859779) (lf 67627817787443) (lf 119861129461846)) (node (lf 100615985488019) (lf 132505178579089) (lf 8658067577) (lf 100615985488019)) (node (lf 53328528777241) (lf 4501428942933745877066) (lf 86871887822876) (lf 53328528777241)) (node (lf 11745444006) (lf 2007269) (lf 128654538260526) (lf 11745444006))) (node (node (lf 87420906365067) (lf 118210990497927) (lf 112434528969722038816768052) (lf 136354072559706)) (node (lf 972861642219094152) (lf 133605361377491) (lf 3350935) (lf 972861642219094152)) (node (lf 1876141) (lf 68725718605853) (lf 10469998620) (lf 1876141)) (node (lf 102816619585683) (lf 132506789404873) (lf 131953610063926) (lf 102816619585683)))) (node (node (node (lf 1335435) (lf 2039961) (lf 68727060930605) (lf 14362894422)) (node (lf 114358941237384) (lf 981896882577490058) (lf 2040041) (lf 133056342933606)) (node (lf 102815008776331) (lf 423386749323591750) (lf 117657408552976) (lf 102815008776331)) (node (lf 32438747488267) (lf 6376087583) (lf 12215148598) (lf 32438747488267))) (node (node (lf 13745036271623) (lf 4228341807) (lf 1974385) (lf 1597564)) (node (lf 116558702747794) (lf 4058707078016750108686) (lf 576529479968325724) (lf 116558702747794)) (node (lf 87421510402190) (lf 119311441764505) (lf 13087473688) (lf 87421510402190)) (node (lf 11611234445) (lf 63229100089443) (lf 1015843) (lf 11611234445))) (node (node (lf 24740957921293) (lf 1745091) (lf 549502933931802674) (lf 126458199326806)) (node (lf 118209782210711) (lf 132506252353681) (lf 8658034785) (lf 118209782210711)) (node (lf 417827) (lf 121510733439179) (lf 102265050841116) (lf 417827)) (node (lf 26941189333009) (lf 495453140528414790) (lf 11677958190) (lf 26941189333009))) (node (node (lf 96217938927759) (lf 5436416071) (lf 2040039) (lf 128657893703776)) (node (lf 32437539397651) (lf 8929188018558074372242) (lf 3293523) (lf 32437539397651)) (node (lf 30239724199943) (lf 123709890977997) (lf 102265185058846) (lf 30239724199943)) (node (lf 1089973376620322978) (lf 9150634525732254580904) (lf 12482797626) (lf 1089973376620322978)))) (node (node (node (lf 873787397950750854) (lf 549473243359494170) (lf 1067481769849749676) (lf 1876163)) (node (lf 5570453523) (lf 14832738507) (lf 8389615707) (lf 133056611369066)) (node (lf 120409073868939) (lf 14564384979) (lf 126453501706256) (lf 120409073868939)) (node (lf 129204361732267) (lf 1843297) (lf 1335374) (lf 129204361732267))) (node (node (lf 110512261177481) (lf 4228243487) (lf 4722875450107926020144) (lf 827470)) (node (lf 47832447000599) (lf 62128917192783) (lf 1056831) (lf 47832447000599)) (node (lf 87421510402190) (lf 119311441666201) (lf 123155503644696) (lf 87421510402190)) (node (lf 1433647) (lf 8929260084949279064226) (lf 11677491246) (lf 1433647))) (node (node (lf 918828891648401546) (lf 1745101) (lf 16309313747) (lf 136353804124246)) (node (lf 7896026205551422750854) (lf 1728595) (lf 3326211) (lf 7896026205551422750854)) (node (lf 1466531) (lf 120960977617098) (lf 119857237147676) (lf 1466531)) (node (lf 1466419) (lf 128108608643239) (lf 12214452278) (lf 1466419))) (node (node (lf 783705509597364358) (lf 14564335817) (lf 1990871) (lf 15033401440)) (node (lf 50031738740763) (lf 7852466261) (lf 3309941) (lf 50031738740763)) (node (lf 127005875364007) (lf 123709890863261) (lf 117658348077086) (lf 127005875364007)) (node (lf 34088551858214) (lf 4501501009324950503466) (lf 119859250413626) (lf 34088551858214)))) (node (node (node (lf 10134560903) (lf 12550758555) (lf 7584211023) (lf 15705071722)) (node (lf 12013723795) (lf 14027432077) (lf 8255332411) (lf 136355548954736)) (node (lf 51129505521691) (lf 972895731106496662) (lf 136349106503696) (lf 51129505521691)) (node (lf 129204361715851) (lf 4722803383716452892704) (lf 15033720928) (lf 129204361715851))) (node (node (lf 10403029131) (lf 811075) (lf 16175136976) (lf 16107044942)) (node (lf 87421443301511) (lf 62127843385361) (lf 909407) (lf 87421443301511)) (node (lf 18144022437905) (lf 123709622395033) (lf 131951596797976) (lf 18144022437905)) (node (lf 4058562945784431820814) (lf 958565) (lf 119858445107246) (lf 4058562945784431820814))) (node (node (lf 25840603766799) (lf 1630279) (lf 2007157) (lf 126458467762266)) (node (lf 119307280507029) (lf 63227757748243) (lf 3309861) (lf 119307280507029)) (node (lf 1384611) (lf 120410617757850) (lf 128653330300956) (lf 1384611)) (node (lf 32439284424723) (lf 1908841) (lf 12214640694) (lf 32439284424723))) (node (node (lf 2951623176328392572936) (lf 14564270217) (lf 1761463) (lf 16108003440)) (node (lf 102815008792731) (lf 14295916693) (lf 85771570872336) (lf 102815008792731)) (node (lf 1384615) (lf 995415378645057692) (lf 126454441230366) (lf 1384615)) (node (lf 1499303) (lf 129207851638955) (lf 128655343566906) (lf 1499303))))) (node (node (node (node (lf 1335431) (lf 2039991) (lf 1941613) (lf 639043)) (node (lf 114908697043081) (lf 50033081278475) (lf 70376865300568) (lf 1876092)) (node (lf 120409073885339) (lf 14832803989) (lf 102264245534736) (lf 120409073885339)) (node (lf 15637749897) (lf 6510338079) (lf 10604216350) (lf 15637749897))) (node (node (lf 11208417415) (lf 1417373) (lf 7449927759) (lf 16643981379)) (node (lf 86321931657363) (lf 4058707078566841499718) (lf 4722929499901061333084) (lf 86321931657363)) (node (lf 14832345229) (lf 66526963769369) (lf 95667712540696) (lf 14832345229)) (node (lf 8633913991695749628042) (lf 15101264080) (lf 16107462768) (lf 8633913991695749628042))) (node (node (lf 13624369291) (lf 11953940565911115726914) (lf 64329148424243) (lf 123159664394326)) (node (lf 118208171532435) (lf 132506252353737) (lf 8658067569) (lf 118208171532435)) (node (lf 53328528777233) (lf 4501428942933745877018) (lf 10940022812) (lf 53328528777233)) (node (lf 11745443982) (lf 1892455) (lf 131953073193006) (lf 11745443982))) (node (node (lf 96216999387275) (lf 963880284776317062) (lf 112434676543674628493180980) (lf 14630748250)) (node (lf 1269787) (lf 120410953375891) (lf 3178821) (lf 1269787)) (node (lf 125355869667490) (lf 68725987057693) (lf 10940039198) (lf 125355869667490)) (node (lf 133603213631667) (lf 132506789404841) (lf 133053121708086) (lf 133603213631667)))) (node (node (node (lf 1597579) (lf 136351657033880) (lf 110016382146554406048989228) (lf 14630469699)) (node (lf 114358941221000) (lf 1053954476615417994) (lf 2040025) (lf 136354877866086)) (node (lf 120407194820747) (lf 423386749323591702) (lf 119856431841296) (lf 120407194820747)) (node (lf 58827831894059) (lf 6376054863) (lf 12483584058) (lf 58827831894059))) (node (node (lf 22541666230281) (lf 4228341791) (lf 70926084186161) (lf 14362001486)) (node (lf 1237015) (lf 1712209) (lf 1056891) (lf 1237015)) (node (lf 10671571094) (lf 123709622509769) (lf 10201186328) (lf 10671571094)) (node (lf 15906218155) (lf 106993846205060452603936802) (lf 1335420) (lf 15906218155))) (node (node (lf 95117487743115) (lf 1679561) (lf 549502383035138098) (lf 128657222615126)) (node (lf 7896026205551489900690) (lf 1080987069898653896) (lf 8657969249) (lf 7896026205551489900690)) (node (lf 811043) (lf 121510733439131) (lf 13087506460) (lf 811043)) (node (lf 62125695688721) (lf 495453140528414758) (lf 102266795671606) (lf 62125695688721))) (node (node (lf 96217938911371) (lf 5436416009) (lf 2040023) (lf 131956428636256)) (node (lf 50031738724379) (lf 8929206032956583854226) (lf 3318163) (lf 50031738724379)) (node (lf 56628540203047) (lf 123709890977949) (lf 10603749406) (lf 56628540203047)) (node (lf 1089971177395601554) (lf 59930565173323) (lf 13087752250) (lf 1089971177395601554)))) (node (node (node (lf 1105927) (lf 549473243359428634) (lf 1080994217999302828) (lf 15435874371)) (node (lf 10134659219) (lf 15906480331) (lf 8389615675) (lf 136355146301546)) (node (lf 6862900449933387776138) (lf 119311441748119) (lf 128652524994576) (lf 6862900449933387776138)) (node (lf 129205167038635) (lf 4722803383716721393744) (lf 14362001443) (lf 129205167038635))) (node (node (lf 900812294115631238) (lf 581699) (lf 132506990739664) (lf 1876046)) (node (lf 47832447049751) (lf 53331750412305) (lf 1007727) (lf 47832447049751)) (node (lf 18144022470681) (lf 136904298930389) (lf 15369175064) (lf 18144022470681)) (node (lf 61026049810471) (lf 8929278099347788546210) (lf 13087653934) (lf 61026049810471))) (node (node (lf 918828892453707914) (lf 1876173) (lf 16309313715) (lf 14362312790)) (node (lf 1253401) (lf 63227757764691) (lf 3350935) (lf 1253401)) (node (lf 1859747) (lf 990912328639266970) (lf 123155772080156) (lf 1859747)) (node (lf 32439284441139) (lf 15638257831) (lf 117659958689846) (lf 32439284441139))) (node (node (lf 783713206245908618) (lf 15638077641) (lf 1990839) (lf 15436914790)) (node (lf 50031738707987) (lf 6241820693) (lf 3187075) (lf 50031738707987)) (node (lf 127005338427527) (lf 1008927827197329612) (lf 119857371365406) (lf 127005338427527)) (node (lf 34088551858198) (lf 130307900334283) (lf 123157785346106) (lf 34088551858198)))) (node (node (node (lf 11208302727) (lf 102816351084699) (lf 7584210991) (lf 16107044931)) (node (lf 14161207443) (lf 15906611405) (lf 8255266907) (lf 16107143280)) (node (lf 414348759850500108) (lf 1777753) (lf 9664692240) (lf 414348759850500108)) (node (lf 129205167022219) (lf 123709890961617) (lf 1876131) (lf 129205167022219))) (node (node (lf 10403045515) (lf 1630403) (lf 132506990739664) (lf 16241279054)) (node (lf 100615985504407) (lf 62128917192721) (lf 909375) (lf 100615985504407)) (node (lf 53328528793625) (lf 136904298930329) (lf 133051108442136) (lf 53328528793625)) (node (lf 4058562945234340462606) (lf 1876195) (lf 123156980039726) (lf 4058562945234340462606))) (node (node (lf 43432789811215) (lf 47834058006599) (lf 68727597867123) (lf 128657491050586)) (node (lf 10268893321) (lf 102158438020455122562727954) (lf 3326245) (lf 10268893321)) (node (lf 1417379) (lf 1810525) (lf 131951865233436) (lf 1417379)) (node (lf 63225878470707) (lf 66528037642343) (lf 15369420854) (lf 63225878470707))) (node (node (lf 2951695242168969052172) (lf 15638012041) (lf 1117025763931635894) (lf 16242221170)) (node (lf 120407194837147) (lf 14832836821) (lf 86871082516496) (lf 120407194837147)) (node (lf 11342766217) (lf 1008927826794610844) (lf 128653464518686) (lf 11342766217)) (node (lf 1499287) (lf 129758144512202) (lf 131953878499386) (lf 1499287))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xad420e8385054d 0x106c20e86388d4f 0x1aae13a825a8d53 0x1ab6345841f0b85) (w 0x1ab420d84290b8d 0x1abe02e81ba8d5b 0x96a358c16f07a5 0xf7c2414335866a)) (q (w 0x1ad61c3839c8d67 0xffa35bc41b0985 0x5235cc241048a 0x1aaa35dc0210086) (w 0x66c0e546bd8526 0x4cc04d81308d7f 0x15a40cd856c8d83 0x1b161ee84828d87))) (q (q (w 0x1b1e24f84a10be9 0x1b2620c84210d15 0x1b2e1c083830c89 0x1b2c32383890cb1) (w 0x1b360c781ba8d97 0x52367c3210739 0xe2368c15503d2 0xf7c24446d3803e)) (q (w 0x1af236bc4c50dab 0xd641d183a505f2 0x89430246d986b6 0x1b7619e83a68db7) (w 0x4ba36fc0c10265 0x15a42dd86e18182 0x2fc06085d68dc7 0x166400a46e5825e)))) (q (q (q (w 0x30407246e78c1a 0x1bc00a46e98666 0x1bae2d885d30b1a 0x15b2376c2c7074d) (w 0x125430246ef8456 0x166c00a46f18bea 0x18b400a459b8c22 0x184c00a46f38b5e)) (q (w 0x163c00a46f58b3a 0x135c275458f8bde 0x59a26bc4df048e 0xcb419a44df8412) (w 0xcd60ba81c4865b 0x1bde1c5838f0c89 0x1be631983830c5d 0x1bee1c2838f0c8d))) (q (q (w 0xe4431746f98df2 0x4c08b46fd8ae6 0xe3c2ba4117801e 0x5237ec6fd0726) (w 0x43c00a459f8b3e 0xd52380c10b0dff 0x52381c2410486 0x17a2382c5d30b1a)) (q (w 0x1c1e2ed85d70642 0x1c2634385af09bd 0x88c26f470b8446 0x173c2ef858d0e1b) (w 0x1c4624884aa8e1f 0x1c4e325859902cd 0x16be34385af02cd 0x1c562c0841d0ae5))))) (q (q (q (q (w 0x4c238bc09f06b1 0x2e4097471980de 0x5438ec1090e37 0x16362e785d30b1a) (w 0x17ca38fc1110269 0x1bd2390c5f70706 0x166a391c5bf0332 0x1c96088810d0212)) (q (w 0x4d2393c19b0389 0x52394c10d00de 0x100a395c10d0212 0xec4200472d8336) (w 0x1cc6085812e8e5f 0x161a399c3830735 0xb641a34735898a 0x132426286728e6f))) (q (q (w 0x17f4251865e8e73 0xc442dd46c78d8e 0x15a411785b28e77 0x8d4116856c8e7b) (w 0x109c2b9473d8e7a 0xb6432e473f8afa 0x108c2bf47418d1a 0x124426147438ae6)) (q (w 0x16141c986408e8b 0x16242db80148e8f 0xc1c09080ac8e93 0x109c32640998132) (w 0x165400a41218c5e 0x6640e3474b8c12 0x1d3e11a81bc8e9b 0x10ec21c827707d9)))) (q (q (q (w 0x108420d86928ea3 0x15f4074855a8ea7 0x9ec21e47558bf6 0xc842e5475784ea) (w 0x109433647598b76 0xd9432c475b8b7e 0x105a3aec5570cea 0x121a3afc3c30536)) (q (w 0x2d40fc476188be 0x2f405c86fe8ec7 0x85a37fc1330262 0x5841074765831e) (w 0x1da619284868ecf 0x1dae1c783830c65 0x112a3b6c1df0429 0x1dc61d6876f8972))) (q (q (w 0x19d422f866d0cd6 0x10241f947738ce6 0x102421c866e8eeb 0x83c0c284a9080e) (w 0x117c33684b90966 0x11d433886730cea 0x1c343b5864708fa 0x16743b981df0bee)) (q (w 0x11f42ed84790cd2 0x1dac32384750ce2 0x1dce088812e8e1b 0x10f421c829b0829) (w 0x10c23bbc163030a 0xa3a3bcc40907be 0x104098477b852a 0x1dfe063812e8efb)))))) (q (q (q (q (q (w 0x1e062ec816f0cb9 0x129a3c1c327090d 0x77c22547858812 0xe142b947878972) (w 0x1e2e3868789870e 0x1c0c1ae80ff06fd 0x904121824b049a 0x1e3e084812e8f1b)) (q (w 0xd741ac80410ef5 0xb542f881110442 0x112c22481d503be 0x18fc22f83ad0c12) (w 0x11e423a85d50c72 0x18bc318863b08fa 0xe141c0876b0972 0x523bdc78b0e1a))) (q (q (w 0x10523c8c0cb018e 0x11d434647938786 0x11cc329479588f2 0x1de23cbc7950c9a) (w 0x16ea3bcc4bd0966 0x72c32787210eca 0x540d280cb004e 0x39c088810f0ece)) (q (w 0x4cc09881ff0136 0x1dac3bd84c10972 0x83a390c78b0f1a 0x1c840ae859908fa) (w 0x3042cc47218ed6 0x1e3439086ff0266 0x16663bd878b0ed6 0x4cc09880cb0e49)))) (q (q (q (w 0x1b7c3c185328dff 0x1b2c23a866308be 0xe04259877b0b32 0x1cc22ccc78b0e1a) (w 0x166432146cb818e 0xe14320870d070a 0x11bc37c45998e1a 0x8840d581a28df3)) (q (w 0x166637c85988e1b 0x1be6319838b0cb1 0x1364268c4f709a1 0x18ca26cc15b0002) (w 0x161227bc5790726 0x1e2427b472188be 0x113418581f68e63 0x18ca185c4c10972))) (q (q (w 0xe1431746fb8df6 0x11b432a476b8706 0x1e5c32b864d08be 0x1e2e23e85d48ef7) (w 0x42c3ccc0c5025d 0x1e7623e86fa8f37 0x1e7e34784790ca9 0x1e7c236846f0c99)) (q (w 0x1e8622f86428f3f 0x1c842c347a38c82 0x11ac23786528e43 0x1e9e23a86548f4b) (w 0x18fa3d4c7a50d42 0x11dc32947ab88ea 0x11d42f347ad8bae 0x18ba3d6c7ad08fa))))) (q (q (q (q (w 0x3fc098478b8f16 0x1ec620484ac8f5f 0x1ece26084b9042d 0x4ca3dac4c103f1) (w 0x63c2e547b7804e 0xe1433a47b98c06 0x4441ac47bb8c86 0x1efe024835c8f7b)) (q (w 0x1be41c083850c61 0x1f060b781f88df3 0x130425c81df0431 0x1f160b781be8f87) (w 0x12b23e3c35f094d 0xd9c25547c9880e 0x1d2a3e5c4b90966 0x1040978021018e))) (q (q (w 0x523e6c789070a 0x31c3dfc31b0f7e 0x1e343e681350196 0x18bc37c81530f12) (w 0xe0c1c287c301ce 0x27c09747c38312 0x1e243bf876a8f9b 0x1c43e285b88f9f)) (q (w 0x16402080150c72 0xe1426084bd026a 0x54c3b584790312 0x1f463e787890f1a) (w 0x1f3c3e880cb0f7d 0x1e243c681530ed6 0x1efc08885f08f7f 0x1be43e18789070a)))) (q (q (q (w 0x1e2e1c183850f16 0x1eae1c287ab0ed5 0xefc1da478b8f16 0x1f1c1ac47bf82ae) (w 0x101c25c84b305ce 0x11bc320845f0802 0x11e43df87bb070a 0x11043c4878d0ed6)) (q (w 0x1f0e3d585990f16 0x16543e186bb025d 0x11e43df8405070a 0x11043c4878d0ed6) (w 0x4d43d585990f16 0xa2c1c285950f22 0x110423c87bf080a 0x1dac2cc878b0f56))) (q (q (w 0x15422cac7890f1a 0x117c2ca80ff0f96 0x1dac23787bb0c82 0x1be43d58789070a) (w 0x11402384048b2b 0x130425c876c8d77 0x19c423a86fa8ed7 0x1e723b5c5950ed6)) (q (w 0x1dac2ed47898b2a 0x165408885f70f12 0x165427b80e70df2 0x10ec13b82d089ef) (w 0x1e44097476b8872 0x18cc1c985790b3a 0x1e262ca861309ee 0x1e2e02080430809))))))) (q (q (q (q (q (q (w 0x11e423a87bf0f12 0x1e262ca86130b32 0xc2e0ef845f0615 0x1e262ca87890df5) (w 0x165409a831b0df5 0x1be427b835d0f12 0x1e4437d431b8e62 0x1cc409a831b0516)) (q (w 0x167437c84f70f12 0xc6e2cc85950c26 0x7d227bc19b038d 0x11bc2eb459583be) (w 0x77c227459988e2 0x1be6022877c8b3b 0x1bee236846b0769 0x1cc623b847b0769))) (q (q (w 0x7da3c4c16f0379 0x2ec18e478d8162 0x7da05dc013065a 0xe1c2b4479183be) (w 0x2bc0fc479d8b7e 0x1eee08983588f57 0x1ea23e1c1ab038d 0xf6a3e3c79f075a)) (q (w 0x44411047cb82fe 0x1f4620384368f9f 0x1f4e120824306b9 0x42c2dc80710e95) (w 0x4cc097803f0c62 0x8840a9870c8fab 0x1f5e13e808e8e1b 0x1b523ecc3250911)))) (q (q (q (w 0x102421a47db8966 0x1f7e1b6825a8fbb 0x12123f0c36d06a9 0xcbc12d47e387be) (w 0xcec12d47e58656 0x1fa622f84488fcf 0xd623f5c7e5074d 0xa4c1d247ed852a)) (q (w 0x1ece0c787b28fdf 0xf3a3f8c36b0fbd 0x77c22647f382de 0x10ce1ef84328feb) (w 0x72a3dac16f0f69 0xa2c1ae47f7833a 0x1fee20484308ff3 0x523afc1b30ebd))) (q (q (w 0x196a292c52d0a4a 0x22a3fec6370716 0x134427347ff80ca 0x1362268c2470002) (w 0x1fca0ebc1d703ba 0xe2c33241dd87be 0x8941be44e78c82 0x77625e81dc8fe7)) (q (w 0x1d2a0aec15d0029 0x96a400c59b0716 0x1940984803858e 0x17641c585d4900b) (w 0xe9c14c83a2900f 0x93c12a83411013 0x18c41c4862e9017 0xe3c31b46f78dee))))) (q (q (q (q (w 0xe3c373480d8c96 0x79c110480f8e96 0x135e26b815a83cf 0x20461d282750745) (w 0x204e306838f0c11 0x205631d838f0c9d 0x205e286838f0a15 0x20662dc838f0b75)) (q (w 0x206e328838f0c79 0x207632280ef0aa5 0x207e2dd83890b79 0xeca410c3650959) (w 0xd412d43b3877e 0x9541bd403582c6 0x11ac2e5437986f2 0x208e25c830e86f7))) (q (q (w 0xd72412c35f0731 0xb0c1d247ed8fda 0x20a626484c2904f 0xed2017c02f01b5) (w 0x13421dac47508f2 0x85a141c283050e 0x11c147428781d2 0x1052415c35906aa)) (q (w 0xff41104415853e 0x20be088835d105b 0x20c620e82b50551 0x124c20c840907e1) (w 0x20d61f1843c9067 0x20de19e833904b5 0x200a3f3c3370fcd 0xc9c24448038582)))) (q (q (q (w 0xc8c188483987be 0x4e4290483b8166 0x6c01c483d89f6 0x130a41fc08f0116) (w 0xad421848418856 0x211605a83109087 0x2bc18848478a4e 0x212e15782a69093)) (q (w 0xc42426c4c50b99 0x21462b4884f816e 0x130c429c4950b99 0x215e193839890ab) (w 0x152242cc3610731 0x984188485b8276 0x217e1b084a690bb 0x682430c3670731))) (q (q (w 0x130a431c6d1035e 0x219e2e18865884e 0x1732434c3610b99 0x21ae429845d10be) (w 0x130a275c4eb048d 0x216c1cc486d892e 0x16c21b8c35f06e2 0x213c2d8485b8466)) (q (w 0x21c61ef83cc90df 0x222439c5c70d5a 0x101c42f40df81be 0x217e2e6849508ba) (w 0x1e32439c8730b85 0x125426148758466 0x21e61b0839690ef 0x115c202804110c5)))))) (q (q (q (q (q (w 0x105c0d7840490c7 0x21f61c584c290f7 0x16cc43fc19f0da1 0x116c202887d0456) (w 0x220623b85b10b6e 0x88243ec42710f9 0x220e11585b30e56 0x220422b83f910fa)) (q (w 0x173424a884f0ad2 0x1d6443584770b62 0x109c20385b70b12 0x21ae2dd82610716) (w 0xe8a440c42710e1 0x21ca442c301060a 0x170443d88878756 0x1aec098488984aa))) (q (q (w 0x1014431887f0342 0xe2c42a486388b6 0xfe4441887f884e 0x213c2b4886308ae) (w 0xe2c44288890826 0x21ac2df85cb04c2 0x16dc23a85bb08d6 0x16c42e185bd0b72)) (q (w 0x2202431c58908ee 0x17042e3887b0756 0x8cc261486b84aa 0x137a43dc38b084e) (w 0xc94293886b0826 0x98423585cb10c6 0x16242dc84750b76 0xdc2431c5c30b82)))) (q (q (q (w 0x1e7423a846b0eb2 0xd542b4836b0b7e 0x1624431835d0e02 0x98415343718b6e) (w 0xabc2dc84270f3b 0x217c2df83a110c7 0x16f42dd82810b86 0xc141808475103e)) (q (w 0x22061d185be90d7 0x109c2dc48838eb2 0x1b4402181309113 0x8ac2b485b30e56) (w 0x16c42db85890466 0x222e15784308e57 0x1cac42a88890b85 0x16f440f886b08b6))) (q (q (w 0x11d423b837107ee 0x162438088508e57 0x8ac43647018b6e 0x116c36888558b66) (w 0x220a435c5b7060a 0xd643808883863e 0x173440c85bb10d6 0xa2c2dc842704c2)) (q (w 0x11ac2d885bb0e56 0xdc41fb847708ea 0x9842dc43718b86 0x21b42d943f790e6) (w 0x220442f85bc8e03 0x1cea395c3050602 0x16ec0888569016e 0x109c2e6875910aa))))) (q (q (q (q (w 0x1cee2e185bb04c2 0x1cec2df884b0741 0x16e440c842704c2 0x1cac1aa83590502) (w 0x16c42e18301060a 0x11ac23a85bb08ee 0x1cae15a85b88603 0x171c35683df0862)) (q (w 0x1cee2df85c3080e 0x22a425c0bd025d 0x140c112806900ae 0xe5c2d982af056e) (w 0x213c2b4887d0456 0xc2e185b904c2 0x125420984770b62 0x1d6439d85cd06c2))) (q (q (w 0x16ec23585cb103e 0x16fc12a837108ea 0x61421e45038b7a 0x116c10d84048e77) (w 0x3f441085488437 0x86c22b83f90442 0x9844278569080e 0x11dc2d885cd092a)) (q (w 0x21fa10dc4750b76 0x16e410d85b30456 0xc0423b85b10b86 0x86e23a881f0b7a) (w 0x2f4099801b01c9 0xe8c183887b0ad2 0x149c2e685b9092a 0x170c10d831f064a)))) (q (q (q (w 0x172c2dd84770b62 0x11d42de837108d6 0x9542db828d0a06 0xe8a10dc3710006) (w 0x212c4234301863e 0x16c442785690222 0x16ec2d8875910aa 0x16c408888508a07)) (q (w 0xdac1ac830110aa 0x9842e685030b7e 0x86c2dc8819084e 0x11d423585b10b76) (w 0x11cc2e1837108ee 0xdc6426837a8437 0xcc41d0421b8436 0x2086059831086f7))) (q (q (w 0x16fa421c4c71085 0x16e41ef8843074a 0x170c356846b0b96 0x171c14d829f080e) (w 0x86c12d85cd0822 0x86e23985c10b6e 0xc32421c0f5068d 0x21562dc884b84c2)) (q (w 0x15a242fc3810689 0x1aca435c5b30222 0x137c293487b88ba 0x137e2e08589027e) (w 0x16e440c88831095 0x21f62dd85c3053e 0xa0424a836110bd 0x105c0d784050b9a)))))))) (q (q (q (q (q (q (q (w 0x222c1d0485f8b82 0xbec2de885f0b7e 0x21f412d82e305f2 0x17042e386ad07be) (w 0x115416a84070b6e 0x11d423985c30436 0x217e23585cb109a 0x16ec2e1875910a9)) (q (w 0x984180830c90ab 0x207c42a85bf0b72 0x104412d82e305f6 0x11ac2e185bb10be) (w 0x86c16a847308ea 0xe5a10dc5b70b82 0x8cc435485586be 0xe0c1cb485f8456))) (q (q (w 0x39c1a4486b856a 0x1f8614487e090fb 0x172a123c4e9048d 0x132c24144e990e6) (w 0x13341cb487f87be 0x220e02f82aa9103 0x1a9a444c11506b9 0x1a9e14085b904c2)) (q (w 0x109c445c2610799 0x128c0778348911b 0x224644383fe911f 0xa32449c22b0b65) (w 0x225620083ff0092 0x216c2b44887910e 0x2206434888090b7 0x137c44bc1610ea1)))) (q (q (q (w 0xd0c44344df8b82 0x16e413082550b6e 0x98442748878b86 0x15a408887009133) (w 0xd64180885f1132 0x16c444385bd06d6 0x173423585cb08ee 0x16ec2dc84270436)) (q (w 0x10e2443c5c308ea 0x16e4446889b87ba 0x16dc1a188950756 0x223623a85bb04aa) (w 0xdac1aa8281054d 0x10ec157888d0b7a 0x16e42138261110e 0x86c23a85bb0b86))) (q (q (w 0xe9417f83a6910f 0x16e415a8880911b 0x11ac2e587590b8e 0x227644385bf08ea) (w 0x16fc3ac82af1101 0x10ec23a85cb110e 0x227644e821b08d6 0x13a2353c6a706b9)) (q (w 0x11d42dd826108d6 0x140c00a44e98b86 0x116c35d80a10b9a 0x162413084e90756) (w 0x171c35386ad0b6e 0x170c23a85bb08d6 0x221c2df85b908ee 0xd62274c89d0b7a))))) (q (q (q (q (w 0x1c02353c85f10aa 0x115c44c8569105e 0x11ac3ac85bd0d4e 0x11dc2d884750b76) (w 0x27409746a7884e 0x542b480a10e03 0x1241ce850309be 0x1a9c20083ff08b6)) (q (w 0x1d6423b85b70b12 0x98421385bd08d6 0x16e42e184750b76 0x13a421d82af0b9a) (w 0x86c44385bf113a 0xc0414a88908143 0xc062e185b904c2 0xeac1ff82950fdd))) (q (q (w 0x16e413084df90e6 0x200c21d44e98b86 0x11d42dd821b09d2 0x28412d846b0b96) (w 0x16e2274c5c10b6e 0x171c2dd886910d6 0xffc1d583f68a07 0x170c28185bd0512)) (q (w 0x22042de43f78b76 0xabc149829906aa 0x16fc3ac83f70876 0x1704050825b09d2) (w 0x172c23a821b0b6e 0xc0435940a188d6 0x17042e3888504b6 0x172c2dd85c30b6e)))) (q (q (q (w 0x2064050845d08d6 0x10ea180c21b08ea 0x16ec2e1830110c6 0x28422883ff0502) (w 0xc0610d84751032 0x21ec2e3889b0905 0x117418085bf0eb2 0x172c2e1821b0142)) (q (w 0x213423a881908d6 0x286239846b0b96 0xc06097803f0265 0x8821fbc2070b61) (w 0x9143df445181ce 0x5fe0bf86d28907 0xbaa1d9c1570765 0x55c1db42eb8486))) (q (q (w 0x99e11f8266876f 0xbba0f7c15503dd 0x54c0d042ef8486 0x6960a981a48343) (w 0xa320d1c1530345 0x90c176428d8482 0x5e60a8817885db 0x7b2134c23f04d1)) (q (w 0x5540f541ed82aa 0x13a61e2846883d7 0xa3a0d3c153034d 0x90435e428f8482) (w 0x105e1e184168a07 0x1bea1f6c3c107d9 0x55c398458982ae 0xc1618284688d4f)))))) (q (q (q (q (q (w 0x217a1dac1570769 0xef423344698462 0x11961de846488cf 0x103a0f1c14d03c5) (w 0x8ec16f440f8776 0x53e0a783ae85bf 0x1e0a1d7c2050e1d 0x1bc3fb46b3899a)) (q (w 0x1b4e11581f88d7b 0x7ea37dc4970ec9 0x8cc0fb470f8456 0x1d961c183108e63) (w 0xa1a141c2390505 0xe0442c4287845e 0xe1e1c3883a8f07 0x20e23dfc3931105))) (q (q (w 0xc8c42247ef899a 0x134e26980008fef 0x56a000c4d50001 0x13740ad44d589b6) (w 0x135627c84d482b7 0x134a26dc4ef09d9 0x13bc12344d389de 0x62728000848f)) (q (w 0x520a8c1510029 0x54c00a415782ae 0x5560aa801482a7 0x520afc15f0029) (w 0x168400a44dd8ace 0x13b62d4801489cb 0x52277c5a70029 0x16ac00a44f98a8e)))) (q (q (q (w 0x159e2d280148a8f 0x59a00ac5010029 0x340b34007800e 0x460088166801b) (w 0x53a0b3c59102cd 0x167a0a7c3b9047a 0x9141d943b98c2a 0xede1df83b68a03)) (q (w 0x1a9a2c4c2450b11 0xf141824591848a 0xed612283b4860b 0x59a0abc24502ad) (w 0x15c426e41678c2a 0x137630c84e4878b 0x13ba272c62509d9 0x153c27c44ed8c42))) (q (q (w 0x13e6314854689df 0x522a3c61d0acd 0x8b437d40158a12 0x167e1c288308acf) (w 0x213a2d0c4c90f05 0xbe41d145a58722 0x17042db825b05f6 0x10ec26f45a78142)) (q (w 0xffc2dc829304c2 0x11ac22a85bb0b96 0x86c2e185a708ea 0x1e7210dc4730142) (w 0x10242e644df850a 0x171421083df0862 0x108426f45a78436 0xabc2d4c5b909bf))))) (q (q (q (q (w 0x18561f6843c8b57 0x1a9e21d879302c2 0x171a1fbc22b07ed 0x1c0aa45a78b4e) (w 0xb042d346fb801a 0x127c26145a7855e 0x1e7601080d08f07 0x16ea418c0b5061d)) (q (w 0x16f423a881f0b52 0x2234157821b0b8a 0x170c2db85c104b6 0xb8c10d882a8b53) (w 0x16dc2e0825b06d6 0x212409745a98b52 0x15a418f887d1073 0x11dc2d882331012))) (q (q (w 0xa141af849f103e 0x98410d85c50b7a 0x11d42dd85a90b72 0x170c21084c30b86) (w 0x16f424f8475103e 0xe9241dc21b0b8a 0x16ec2e1883b0b56 0x17142de8475103e)) (q (w 0x169c2e5421b8436 0x86c1b683a508d6 0x86e2e185a906e2 0x1e0a1b8c0b70e61) (w 0x108c26145a78846 0x4a23c1c5c50b53 0x20ee07d81310076 0x4bc09480970155)))) (q (q (q (w 0x21261ba8826908b 0x88c0d1c0410345 0x213e0988221109b 0x3400880070e91) (w 0x2166002811a90ab 0x86a42fc29306a9 0xe2c2d5421b88e6 0x126c25545ab8b72)) (q (w 0x17342de835f08be 0x170412d836b0b96 0x218e10d85c90b6e 0x16e444a84df0b89) (w 0x16ec3af85bd0b6e 0x120c44682af08de 0x170412d836b0b86 0x11b4431821b0b6e))) (q (q (w 0x11bc40f44df90c6 0x170412d836b09be 0x222a26fc8630b6e 0x82c42a481f875a) (w 0x225420988698b82 0x16dc2d5c5ab0b8a 0x223423685c30b7a 0x120c1b5846f0b76)) (q (w 0x170412d84df08da 0x137e10d88630b6e 0xd1422483ef094d 0xfde1fb85b287df) (w 0xc3a431c0ef068d 0xffa435c3250166 0x6bc20b4873880e 0x137e26f83a290f7))))))) (q (q (q (q (q (q (w 0x130a43ec02302a1 0x107426148818936 0x22161b285cc9107 0xc7c243845f0b99) (w 0x172c26f821b0b92 0x109c23c85c2910f 0x103c12384f29117 0x13ce16c884a881f)) (q (w 0x21fa425c0690265 0xb54186487f88be 0x226644185c69123 0x1c4244dc4090951) (w 0x102c26b489d86ca 0xcdc26f440b881a 0x16dc2e0825b110e 0xb541408354881b))) (q (q (w 0x137e24885cc89af 0xd1a443c4130871 0x103244fc0eb06ca 0x37409448a19012) (w 0x1b1421b40dd825e 0x2152362c45f0822 0xf743e848558b82 0x1c4622f87108fa3)) (q (w 0x10e2451c20910a9 0x219a13bc43b04ee 0xec41ff48a588e6 0x22a614b828e914f) (w 0x172c2e487590ec1 0x21942e184730b9a 0x104414483fe90cb 0x130c44588649157)))) (q (q (q (w 0x222e23985c290cb 0x17223c2c45f0f09 0xe72456c86509be 0x11cc45648af856a) (w 0x16cc24b85cc9163 0x15a423b886e9167 0x170c13083590222 0x1d6445688b11166)) (q (w 0x2142437c8650b76 0x11dc2d882611072 0x16ec3ac88b10b86 0x93c128837f020e) (w 0x22b424985c50142 0x125c2d9839510de 0x98444888650b9a 0x1d642dd88b10b86))) (q (q (w 0x20e642985bc8b8b 0x2192428c4730b91 0x22522e2c5c51072 0x20e61d888a7052a) (w 0x22b2429c1ef0441 0xbb22e2c5c508ea 0x1f84432c35b0146 0x21be12a836d0512)) (q (w 0xb04450831f0d89 0x17142df840d0b96 0x200c1d246c59132 0x173440886c49123) (w 0x12aa362c5c50b7e 0x172422f86c506be 0x22943c185cb0b9a 0xc7c19e88468d8b))))) (q (q (q (q (w 0x16c410d82c7074e 0x11cc2e1826108ee 0x1b1424885c90b76 0x17162e285bf0b9a) (w 0x88c45187d90a4d 0x11cc2e183df0b96 0x125c2d985bb0b96 0x173436284910b92)) (q (w 0xe8a2e2c5c50b8e 0x1b123c1c8910656 0x11d42e685c90922 0x98c14145c58b8a) (w 0x1b16147835a84c7 0x219a423c2850551 0x11b42e1486788da 0x219e43385c49133))) (q (q (w 0xffc202829f10f5 0x228615a839a90f7 0x219a451c0590261 0xd5226fc5c909be) (w 0xa64355486785aa 0x104421b46ab85fe 0x21964328354914b 0x1032456c10106b1)) (q (w 0x10f2458c25104aa 0x200c45248b3855e 0x22d6073812e914b 0x16e42e2846b09bd) (w 0x17160d781a089bf 0xe6a418c3231061 0x13d423248b7828e 0xf9c21c4465848e)))) (q (q (q (w 0x22ee0f482209173 0xc3a456c2e91159 0x22fe05988bd85b2 0x16fc460c4c90b99) (w 0xcc427985ba9187 0x226426285cb063e 0x172c19d821b0b92 0x16e42de83a7098a)) (q (w 0x226626f85cd1186 0x16242e185ab0b75 0x2264160846d08de 0x131c26285c70b96) (w 0x16f42e085b70b9a 0x137a2d5c4df1186 0x77c38748999182 0xcdc1b688909187))) (q (q (w 0x13142e385cb0fce 0x17342e085b7098e 0x16ac26f88990b7e 0x23041d385be9133) (w 0xe8a460c89909be 0x16fc2e3880306d6 0x16dc2e684c9098e 0x22642d584df0b82)) (q (w 0x88c43444df9182 0x16ae26f83f787ee 0x1d821e7c3ab079d 0x12d424445c1896a) (w 0x16c244cc31f09be 0x16cc42a822b0406 0x1c42460c225044e 0xf7c44548c5896a)))))) (q (q (q (q (q (w 0xd9c46285c91132 0x172c26f88c10a92 0x16fc2e685c70b56 0x118c230840a8b57) (w 0x12d439583968817 0xbf41ab472b89be 0x1d2441d80430156 0x4bc3cc80bf0042)) (q (w 0x8ac3d780ff0b62 0x152411285b30e7a 0xd7c1b083670b7a 0xd5e25a83988157) (w 0x171c26f80ab0e55 0x39417e80ac8157 0x1d24012801b063a 0x1c7409980fd021a))) (q (q (w 0x16cc2b480c10dc6 0x8142d8822b0466 0x1d6419383210a4e 0x137c05583f70b96) (w 0x2ae2d585bf0b9a 0x17522b4c82506b5 0x3e438245ab8856 0x1762395c03f0dc7)) (q (w 0x125c24a85cf0222 0x209620e85d48eb3 0x54a445c19b0441 0xec42024899808a) (w 0x1f7620c87dc9183 0xe72371c0fb0dc5 0x882463c3230706 0x125c2e748c9833e)))) (q (q (q (w 0x233624987b09197 0x607880f30001 0x3c61ba837304b5 0x1c12467c11106b9) (w 0x23462ef8011001a 0x2342469c2b70a09 0x122c21b48d1800e 0x235e21385d491ab)) (q (w 0x17821ebc3d70389 0x20942f248d791ae 0x236603581c8904b 0x21e625e84b110f1) (w 0x12c423987610bcd 0x23760ce81c691b7 0x1f7a46fc41f0b61 0x28c1aa47df85fe))) (q (q (w 0x11b42f048e186b6 0xcdc45287e691c7 0x175421388e2914b 0x178418f88da91c7) (w 0x17ac47185e9084e 0x3f409848db8baa 0x23963b085ea91c7 0xece1d9845b08fd)) (q (w 0x239e08681090e09 0x101420082970519 0x23462ef88d091d3 0x23ae20f822d0985) (w 0xc9c19185990bd1 0x23be11388d091db 0x23c0c3827f107d 0x9fe0c08178830f))))) (q (q (q (q (w 0x2342478c1730389 0x1b446948f38446 0x152469c5b10baa 0x179a47ac1290362) (w 0xa141a448f788e6 0x23ee10488d091f3 0x13d40f1849708cd 0x15120f1c1f109c6)) (q (w 0x32c37a41f1828e 0x138e04e815488cf 0x214a27ac3ad07a5 0x117c35948fd8332) (w 0x54c0a881ca91ff 0x1d7c20982289203 0x241606581329207 0xffa483c29f082d))) (q (q (w 0x14922e2c4050b8a 0x4c2484c531018e 0x73c283490b821e 0xa042038402921b) (w 0xf460b783d0921f 0x105a488c18f0425 0x27c09a49138366 0x31437349158216)) (q (w 0xbec1ad49178192 0x34248cc88905da 0xbb248dc0030016 0x5bc335491d85f6) (w 0x248602c81bc923f 0x199a491c4730cc5 0x4c2492c66308be 0x13426c492781f6)))) (q (q (q (w 0xa5c202404b8096 0xae43df404d8802 0x18403184fe852f 0x15cc02e850a89b3) (w 0x98415544d989b2 0x8d4118856a8f7f 0x247e48f85da9253 0xc3a457c4cf115d)) (q (w 0x3f4097492b816e 0x15cc0748550925b 0x3a42af492f8be2 0x1002498c5ff0b02) (w 0x244c20049338826 0x1c2724913809a 0xeba49ac67f001a 0x15ea49bc233045e))) (q (q (w 0x442fc89398e3a 0xd2407088b49277 0x15643f983650746 0x130425d825704b2) (w 0xd22070c2250686 0x54c277836508a2 0x12ec00686fb000e 0x15ea228c1670982)) (q (w 0x1c24112845101c2 0x1c2c740e18412 0x384228c5f9001a 0x234411582331276) (w 0xee2070c209040a 0x4bc09880bd00de 0x22d632d857b0222 0xf140a987cf0b35))))))))) (q (q (q (q (q (q (q (q (w 0x22d400686fb000e 0x215449d845101c2 0x59c11882330456 0x386104820511a2) (w 0x1bac49ec22b0b1d 0x4bc09880bd00de 0x1c4099493f836a 0x24f43824941817a)) (q (w 0x17d411585d8927b 0x2504087893c9287 0x1bbc2b54945927e 0x251e085871a8ddf) (w 0x81449b86ef128a 0x224e1188892928b 0x224c1d7822d0b61 0x12ec1a443af840a))) (q (q (w 0x117c44e49498982 0x5e423985e71297 0x152c2f581c5096a 0x2504113820d0bd2) (w 0xebc10282090356 0x1c44300494d8446 0xd940e2817908e6 0x8ac30286030a9a)) (q (w 0x1bbc4a18941129a 0x6ac1d78937128a 0x81425a8223044e 0x151a49bc209041a) (w 0x15fc33d8941001a 0x8c0068156928b 0x10140e281c70786 0x712396c19b0e5a)))) (q (q (q (w 0x34003815302a2 0xa1431b494f82ce 0x1cb44a2894f116a 0x1bc2bd472d8502) (w 0x22d60cc800d038e 0x215449d872d08a1 0x38411882330456 0x824102893711a2)) (q (w 0x1c4a0857a81c3 0x22d41dc894e8e5b 0x1cb646882330e5a 0x8cc39689390021) (w 0xfc43e472d91a2 0x1cb243ec1c7038a 0x1cb610482050446 0x23cc111823110a9))) (q (q (w 0x1cb610482050e5a 0x8bc2e743af875e 0x1c6c37748b58466 0x22d4377893f116a) (w 0x6ac2e9887c926f 0x1cb41d788fb126e 0x25344a14939840a 0x23ec49b89390216)) (q (w 0x1cb445a86ef075e 0xadc45b4937840a 0x71c03685f10a0e 0x22d437784c1096a) (w 0x89c0d5854d06ce 0x24e60088450916f 0x17e42fb8605116e 0x1cb41d789370456))))) (q (q (q (q (w 0x386104820501c2 0x1bba1d7c92910b5 0x444a746ef916a 0x113616c844c8e5b) (w 0x216e1a782fb05dd 0x15ec003800d0789 0x1e4a45bc57b0022 0x24a621c843d0536)) (q (w 0x211a49bc2b70735 0x211e26084bf056e 0x164449dc1b30801 0xd94462493f832e) (w 0x25161ef83ce9287 0xbaa4a6c17d0389 0x1fb414742eb85f6 0x211c34c428f86ba))) (q (q (w 0x4d24a7c6670c86 0x5f40e1495180e2 0xadc15f863c8387 0xd841b18564857f) (w 0x43408486f492a7 0x12fc15549558bee 0x256613084c112af 0x256e0b284130ea1)) (q (w 0x149a4aec0710391 0xd1a4afc549028a 0x14824b0c4c10976 0x10f24b1c563064e) (w 0x1bc49e49659006 0x8ac468496780e2 0x8ac2fc445188a2 0x5e24b4c01111a2)))) (q (q (q (w 0x1140e181cb08f2 0x4c406380cb127a 0x8b42d881c38266 0x8a249ec22b08fa) (w 0x1bac063812f0e56 0x3843b3893d00e2 0x11f411685b108de 0x5f40bc472b8456)) (q (w 0x71c0e28071127b 0x25b602281c692d7 0x259c4b7c0f90efd 0x83c0be81c90452) (w 0x224c070846f0ece 0x1cae23e872b0b9e 0x1cac098821d038d 0x1dfe084877e9127))) (q (q (w 0x1c4036806f0029 0x1cac3bf889312cf 0x25c606589509127 0x54c4b9c2e7051d) (w 0x66408887d312e2 0x82c00349718336 0x1fcc18c83a292eb 0x92c09788470e46)) (q (w 0x166c3a5821d049a 0x16403881530a8e 0x1dfc4b8819b036a 0x87409847238332) (w 0x1c8e449872b0e46 0x11f4391847912d5 0x88423a81ee8e47 0x234411888689127)))))) (q (q (q (q (q (w 0x19ca434c20b040e 0x8c42ec49718912 0x8c438249778b7a 0x8c42ed47498e92) (w 0xd9c42b49798b7e 0x15541b3866690af 0x1e8431f495392a6 0x147c22f851a8f43)) (q (w 0x25f625a848692f7 0x121a4bfc3270b81 0x11f43a44981863e 0x17ac4a187ac8e93) (w 0x17224c1c54b0bd2 0x15242e685cb1286 0x25dc4c18231130b 0x44407e847d08ea))) (q (q (w 0x1c8c18480cb025e 0xdf24c1c72b08de 0x224a4c3c3a31012 0x4bc06681310082) (w 0x1c8c4c18749021a 0x179a066c72b0efe 0x152c2f485eb1286 0x17023a4c9850462)) (q (w 0x257c1cc45c1864a 0x175c11885ba9127 0x260e16c89609287 0xd5a4c4c2610ba9) (w 0x12c08f43578982 0x17440a1896105b6 0x47e00b85dd0b16 0x224046829d00ad)))) (q (q (q (w 0x47c282806905b7 0x17a4192848708c6 0x25d40bd818306ca 0x176411188f30bd6) (w 0x239c07e81110a96 0x250c25a80e7021a 0x38429483af019a 0x1b542f2411f8bbe)) (q (w 0x11cc1fc85e10872 0x117445d884f08b6 0x138c25a8749090e 0x614112891b0ba6) (w 0x84068809f11e6 0x21a42f483250262 0x14a408f812f0446 0xebc066894301c2))) (q (q (w 0x231422d85e68e93 0x213c1af830507fa 0x25dc3dd835d0442 0x21a404f85e90e92) (w 0x88c06884e30bd6 0x4bc098891b0042 0x3841d780cd023e 0xc8c449411f8ba6)) (q (w 0x38429384c1096a 0x8c407e80cd1286 0x20423a4c3af023e 0x3f410d824f06fa) (w 0x8c425a88b108d2 0x172210dc3af023e 0x3344a1821b1306 0x11a44bb823101ce))))) (q (q (q (q (w 0xebc3a48979023e 0x3f44bb8549110a 0x47c11883af08d2 0xdf440880aa8437) (w 0xfe412782510872 0x1174427845b0142 0x6144c284871176 0x172c42a809f064a)) (q (w 0x89411180d109c6 0x4c448d802107ee 0x250c26084b5025e 0x149c2db83af019a) (w 0x86c070811f0462 0x116c2e440a18686 0x20bc1af8305118a 0x173404f884f0f76))) (q (q (w 0xfdc06884e30b96 0x4bc098891b0042 0x16dc10d80a10b7a 0x384066811f0462) (w 0x23e429740a1875e 0xd940e5819b0a76 0x14cc2908543004e 0x250409980e70222)) (q (w 0x1c426084bb0262 0x384294411f8142 0x8cc07085228397 0x47e08f81cb8396) (w 0x4c210dc06f0b19 0x4c210dc21b11ce 0x55411043af821a 0x10e4466853c87ef)))) (q (q (q (w 0x211c29a880b0f26 0x27c147853306ca 0x150c2978059096a 0x8840cd812f0a76) (w 0x88c00881850416 0x14dc084877f00de 0x4ba234c06d09f6 0x1494084846909c6)) (q (w 0x148429680a100de 0x11a608f81cb01c2 0x1492296c1090261 0x47c0e580e1075e) (w 0x72c234852d08d2 0x66c474411f844a 0x4bc39180d08397 0x47c06b80a100e2))) (q (q (w 0xc8c1ab43af8262 0x11a60cd840486af 0x1d921d9c4730765 0x87443e4549816a) (w 0x16360508009075e 0x16de111894d0e59 0x163408683b9043a 0x14b41d7c0a1075e)) (q (w 0x163614e83a48a5b 0x1c8e00587cd051d 0x1d26127825106f9 0x19d23aec9530eb9) (w 0x1f36336866f119a 0x98446289230cb9 0xc8c10587650cca 0x17643228011016a))))))) (q (q (q (q (q (q (w 0x213e32d86310cce 0x61446689290c79 0x12d442386370022 0x211c1ab864e908f) (w 0x14621abc149129e 0x442cf81851252 0x145c289850b050a 0x20421abc84f06ae)) (q (w 0xb4c446459f8e92 0x1e4c21c859f04b6 0x24a43e648479016 0x440c2820b108e) (w 0x123c1d147cd8026 0x19a410787f3109f 0x35c0b1825704b2 0x4240cd8723023e))) (q (q (w 0x1f3412cc0a1075e 0x47c06b84b506ae 0x88c03680590efe 0x4240cd8723044a) (w 0xd5e050852d075e 0x440c2820b108d 0xd5c4a9875d04b2 0x47c06b819b0e46)) (q (w 0x424036877f0026 0xebc29682250446 0x1c0411042598142 0x9661d7810904b2) (w 0xd5e2f282330b01 0xebe26084b510ad 0x14b60e2819b1251 0xd7c1b286d90bb1)))) (q (q (q (w 0x178c46685df0ba6 0x12d44a6819b043a 0x14b41ab82250a96 0x88c479817d030a) (w 0xebc2ed82590142 0x152c10581370bd2 0x8cc08f822511e6 0xbaa1d7c2330bd6)) (q (w 0xbae22d8475069e 0x23623e6c1770391 0x1b0c478484782e2 0x1fbc466857d0afe) (w 0x15da42bc1b506ce 0x15c41af83650db2 0x8742bf88cd0af6 0x7142c384b50336))) (q (q (w 0x12d410888570af2 0x215e2c2817d0b0e 0x1ae03580670789 0x614296885706ad) (w 0x22dc2a2820b02fa 0x9641d78223044a 0x96a050c0a1023e 0x72208fc2c30592)) (q (w 0xd5e0108259804e 0xd6a42bc1951265 0xb42082c28b020a 0x1fc42bb486984aa) (w 0x15ec2b88587092a 0x72402081a4910b 0x224e0be8161129a 0x218a1f1c3e30871))))) (q (q (q (q (w 0xb6422748638946 0x22c6165825a889f 0x1fea47cc10706b1 0xd842bb47fb898e) (w 0x15b424b85869247 0x254e263889a929f 0x1ce433a84cd0d49 0x180c192852a8e73)) (q (w 0x172c19285ba92c3 0x16c4293847108fa 0x1a3c3df864092eb 0xe9c23d8059055e) (w 0x19cc2f485850266 0x25de18f8323064a 0xe9c13082af0555 0x16429c85350a5e))) (q (q (w 0x1504099847b0642 0xc7c4bb85230a52 0x14c24bbc22b045e 0x22524bcc52908fa) (w 0x2524142864f1206 0x18bc08580f90c8a 0x1c403780e70dce 0x11f43068133025e)) (q (w 0x1bc0e4489586be 0x225410089171207 0x191c40483a70746 0x15d432a8483064e) (w 0x225618f847d08f6 0x22542eb872b0ddd 0x1cae3d6844112f2 0x22562f483250a51)))) (q (q (q (w 0x324100890309f1 0xc942c28977018a 0x1cac44a84c1097e 0x844117822d12ea) (w 0x240c29249178456 0x25dc06280c90402 0x1cac44a89170a46 0x8bc26084bf0422)) (q (w 0x806116822b12ea 0x246c04d82591201 0x174c23781330262 0x1efc2ea425988e2) (w 0xe9c157825900b2 0x14a437788ed0bb6 0x11b423885990bc2 0x84418f89750402))) (q (q (w 0x8ac11684c1097e 0x5940d987508403 0xc84192853484b3 0x150419186728e57) (w 0xc9c298472b8e56 0x95416947bf8c8e 0x1efc32a490384a2 0xd8c431472b8e56)) (q (w 0x245e14286988f7f 0x252633683230a75 0x25d629f83230ce1 0x7124bbc1b30e59) (w 0x5d43a849798082 0x5840d581b3038a 0x80607082009307 0x7224c2c227116d)))))) (q (q (q (q (q (w 0x20dc376497992f2 0x82c45b498b849e 0x263e2398582931b 0x1d324c8c3e91251) (w 0x9843b2474d80de 0xd7c1ac875c9327 0x179415a85d4932b 0x26660c48402932f)) (q (w 0x8524cdc36f0db1 0x1094366499d81d2 0x2e405e87048d9b 0xede12283b6933f) (w 0x16422c4c3bf0b11 0xefc1da4591877e 0xebe1d788b4876b 0x105242dc0a310b5))) (q (q (w 0x81447d44158786 0x23ee05f899e916b 0x1bea3eec4c70fb9 0x11140f146fb8022) (w 0x1116262871083c7 0x24aa388c4c71199 0xe2445e48cd8722 0x24ae05e884a8713)) (q (w 0x227a228c96908a1 0xe2c279489f871a 0x2ae18d80aa89e7 0x228249fc165127d) (w 0x1c0c41548a1899e 0x1fde1c187f692d3 0x11923c2c4990f09 0x5844ad4465877a)))) (q (q (q (w 0x1c8e085872292b7 0x130a4c8c1611321 0x133c441499f898a 0x21ae1c8886a9107) (w 0x22fa205c3bb0815 0xe4441048bf871a 0x70e0e186ee8723 0x13d23fdc4190ff5)) (q (w 0x13341ce44f58842 0x26861c7885c9043 0xe624d1c4cb0911 0xc03c49a58702) (w 0x14069407780ee 0x1241464079819e 0x1bea067c3ff0802 0x125444f40d382ce))) (q (q (w 0x1bee1c1883087ff 0x1e12418c3851141 0xe1445747858996 0x225e0b28896913f) (w 0x267a450c00b11f9 0xe1444148af8922 0x169e1c585a6870b 0x220e33a813b0ac9)) (q (w 0x21c22fcc5f91271 0xf7c4d148718836 0x24e62f485e111fb 0x255a47bc8f70bc1) (w 0x179c23985e104c2 0x16411587ad0982 0x23924abc22b0baa 0x8ac1008957096a))))) (q (q (q (q (w 0x16644ac85e091cb 0x16447285e908da 0x1112472c22b0baa 0x9c068495786ca) (w 0x16c40e181c901c2 0x4c404d822b045a 0x70e10886ef0266 0xd7c1ac48e591ca)) (q (w 0x2166001885892b3 0x10ec21e818512ed 0x1b428282b90bca 0x239415781c30baa) (w 0x84437785b10bbe 0x21520e1c22b045a 0x10ec1e081b30e5a 0x8b4101822b887a))) (q (q (w 0x147a472c2af0386 0x15424bbc643056e 0x6924d3c4fd056e 0xfec02489a9835e) (w 0x26b623883ec9357 0x26a60e289791351 0x26b24d7c2030e59 0xf0c067417582ea)) (q (w 0x21524d6c3bf04ae 0x257c1ce49b18406 0x80426084b501c2 0x16fe2df822d11ca) (w 0x10e2472c2271361 0x5d21e0c3c10786 0x6cc0e2843904ee 0xf0439681c30356)))) (q (q (q (w 0x190c130869082eb 0x70c101817492bf 0x202c163840c82eb 0x33410182070456) (w 0x70c11684b501c2 0x5d447285bf02ea 0x1d420bac1c3045a 0x16440fe88571352)) (q (w 0x15ec10189af08f6 0x70c0ba873d045e 0x5d60e184710422 0x1d92115c0f90f31) (w 0x11c40e145bf815e 0x26a6022887c91cb 0xee24d9c47b0385 0x80c4d788b700e2))) (q (q (w 0x161436a857c936b 0x80411784b50b02 0x1b524dbc8e502ea 0x33a100c201096a) (w 0x26d412b83c30216 0x4bc0d589af034a 0x25e42c881ff136e 0x8bc10881c9038a)) (q (w 0x21720ffc9b30386 0xf7c352422f8982 0x1bc493485d8d22 0x70c0fe81fe9367) (w 0x5d410085c68387 0x8b447281c30b96 0x8b40ba80aa83fb 0x231442841758386)))))))) (q (q (q (q (q (q (q (w 0x202c206881106be 0x170c0ba80e1019a 0x84439e84b503fa 0x8b447281c30b96) (w 0x5d611681c30b9a 0x4ca02dc05b0101 0xae4319408180da 0x13420b41c38a22)) (q (w 0xf7c35041fd8802 0x4448041ff8d1a 0x3400884f88403 0x195a116c683000e) (w 0x25f2206c65308be 0x6540e245c3864e 0x1cf6111872c8b8f 0x26ba428c2b90fb9))) (q (q (w 0x117c34348e5877e 0x24d2343c6830cfe 0x4427c86f308be 0x1a1e3438007001a) (w 0x1c006801102ad 0x440a84901877e 0x1a7c22f869a92fb 0x15841b28662935f)) (q (w 0x1bbe05086ee936b 0x26de2f3845f0bd1 0x22224dcc8950bad 0x88c45b49bb8516) (w 0x15b43778203137b 0xc941c449bf82ea 0x270e23d857c9383 0x16124acc2d512b1)))) (q (q (q (w 0x82429149c5888a 0x22dc1128545028a 0x44c43e49c78446 0x272e13085729393) (w 0x11d42ba83210731 0x82c2c284450b06 0xc6c11188b7138e 0x161c2bc83670992)) (q (w 0x12aa4e3c2250a8a 0x12444c749cd8816 0x27460cd88f0939f 0x274e0ba80a10a55) (w 0x24224eac3a70635 0x14ba484c3090196 0x4429249d7883a 0x14dc0038537001a))) (q (q (w 0xd6c07382188a6f 0x1c2a349d982ea 0x276e33d8011001a 0x2776008800702a5) (w 0x4400680070e95 0x5c40e249df8c6e 0x18e40b785d493c3 0x85e0ba821693c7)) (q (w 0x279621484250d11 0x16ce26f81750b65 0x1b324f3c0e90aa9 0x5d448846cd82ea) (w 0x5d411885ce9223 0x1db624e876c93d3 0x279a1c3c261070d 0xf0439649e781ea))))) (q (q (q (q (w 0x7124f6c85513d7 0x18fa4f7c1690312 0x2c429849f180c2 0x63c2f149f3816e) (w 0x133426149f58b9e 0x4400386f493ef 0x51427d49f9801a 0x5d42ca49fb828e)) (q (w 0x3bc07a85448b2b 0xe2c1c6857293fb 0x14a405985d6871b 0x4fc28840b393e6) (w 0x3400a49ff827a 0x19a633489f89403 0x13724fcc0610551 0x340088a03800e))) (q (q (w 0x4449a4a058cee 0x281e19288be926b 0x11dc2f980b70b9d 0xe4c1564a0988ea) (w 0x283605b81f89417 0x1d8a507c1750429 0x840974a1182de 0x285603186329427)) (q (w 0x285e21580630e9d 0x1d1250cc4290985 0xb643fa4a1b8636 0x287611a89be8feb) (w 0xde13c8085006d 0x21621584250c75 0x287e0ba80a10be1 0xaaa510c06d038d)))) (q (q (q (w 0x2732511c261084e 0xdcc328825b04d6 0x1b447a843906be 0x246c37381a1012e) (w 0x182c09781310042 0x84430685970c96 0x9ae262817b080e 0x1c6a4e6c28b0809)) (q (w 0x1b40984a2581f2 0x1c441b38552944f 0x3ec4024a29844a 0x116c1fe835c9457) (w 0x5d443643fd85d2 0x28be41b83a6945b 0x1dd624b84190ee9 0x130a518c2cd0875))) (q (q (w 0xdcc08f4a3382ea 0x28de1d38a358746 0x48251cc849106e 0x12c03f4a3b88e6) (w 0x5d44cf87a880ff 0x1c4a4cfc441092e 0x8243894a3d844e 0x154a520c227147f)) (q (w 0x192c07380e91336 0x28ec4cf4a438c1a 0x5a40e2499f8be6 0x267e37e899e9477) (w 0x154a522c20b1479 0x125c0ba8a41133a 0x84c4f781fa948f 0x125c0ba8a470166)))))) (q (q (q (q (q (w 0x194c2f985d703be 0x6ac51d4a478aea 0x291a51dc22903ea 0x11cc326499f933e) (w 0x3d45218644948f 0x29260c482169487 0xc6c32a872b1041 0x1cac2434a4b8c8e)) (q (w 0x5a4057870e949b 0x5d45208a3a949f 0x17cc32981df14a3 0x2956138826694a7) (w 0x8a40d5847312d5 0x267c520ca4114af 0x191c15b8a4a94b3 0xd7c13584ac9497))) (q (q (w 0x4bc02a80970252 0x3e452580979016 0x1314286862f0dce 0x72432a806d00e2) (w 0x82c4a6818512f2 0x125c51e822702fa 0x267c52c8a5704d7 0x9ac51d4a4b8be6)) (q (w 0x17cc32981df02ea 0x175c4cf8a4b14a6 0x3e404b864684d7 0x131428686e70292) (w 0x72432a806d00e2 0x82c4a6818512f2 0x125c51e822702fa 0x1b428640978a62)))) (q (q (q (w 0x154c11481430f86 0x290404bc531012e 0x25e6135899f0be6 0x267c04b8a510be5) (w 0x25e432981df04d6 0x10f204bc5f30bae 0x266c322426b84e2 0x125c0ba899c92f3)) (q (w 0x267e41b83a2933b 0x9fa51dc4410f2d 0x128c519427f8046 0x292e236864c9483) (w 0xe8a1d4c11f0751 0x1db2528c891066e 0xce408f476d82ea 0x195a529c3a3074a))) (q (q (w 0x5d450c4097812e 0x16ec214879e94af 0x10ac317479f8902 0x130c52dc5bb14b3) (w 0x297624b809702ea 0x10ec3ab829f04b5 0x200c1b586f694bf 0x10fe0c3843e94c3)) (q (w 0x296a523c429148d 0x5d41094a5b812e 0x21b2531c1df0427 0xc6c32b86470992) (w 0x21b652d85f302ea 0x85a52dc0e90ed9 0x131452e4a65892e 0x1bf42f986570caa))))) (q (q (q (q (w 0x7360e6850c94bb 0x6340b6816b03ad 0x11ac52e416b8316 0x5d4521821494bb) (w 0x194c0ef8657092e 0x21b452e85750bae 0x7340eb42158be6 0x42c373801700d2)) (q (w 0x182c0978133007e 0x4ca00bc5970c92 0x296426141cd8f56 0x291c51641d782ea) (w 0x5bc3694a2d898a 0x4bc05784410f2e 0x1eac09746d381ce 0x195c51686549487))) (q (q (w 0x1bdc2f980970b76 0x17cc0ba87aa945b 0x16ec2eb864d02de 0x125c5078017012e) (w 0x175c10a85f30cae 0x73200bc0970b76 0x62c00b892102ea 0x5bc5168217031a)) (q (w 0x125c0ba84730c9a 0x195c10a86d3148e 0x17cc2eb80970b76 0x6fc02c81cc802f) (w 0x7363f386ec8317 0x62e0c781750315 0x1f9a369c7e7074d 0x1eae1d283a706ea)))) (q (q (q (w 0x11fa00bc46b002d 0x125c0eb4a2d878e 0x290a0ebc657098a 0x125c0ba8a0f01ce) (w 0x290e32981df0cae 0x3b407b89790aa5 0x3b6073860d0c96 0x134c278814f0edd)) (q (w 0x182c109818d01da 0x125c3b681df0b2e 0x125c48840ed8ca6 0x3b40eb40f783be) (w 0x28b407b8a4302da 0x103432b85d70ca6 0x29843af40ed8caa 0x1343f383a3074e))) (q (q (w 0x624306864b0802 0x195c24b821314ae 0x3de0b7818b0c9e 0x1f9c03a82cd074d) (w 0x4bc437878b0042 0x192c073881d0262 0x283c52285f30c1a 0x193c07b84c70ca2)) (q (w 0xf1c0b784830316 0x194c0ef8657092e 0x5c076879f0bae 0x85443685f30b76) (w 0x5c0768a4b012e 0x16ec2f9821510da 0x18c0df4017812e 0x3b616683a4812f))))))) (q (q (q (q (q (q (w 0x297a07bc0b30ae9 0x28c175414f85fe 0xb1445840a388b6 0x6361d687748317) (w 0x75e1f282cb0879 0xe82109c1750d6d 0xfac12d4215906e 0xb2e23d864c858b)) (q (w 0xb0c1f2c7e70745 0x3fc36c42c3874a 0xdcc40187aa87d7 0x1b243a9868889a7) (w 0x1a54211863e89e3 0x124c24a865e8d6f 0x190415b87328d93 0x198a399c3990642))) (q (q (w 0xd8433247538922 0x16842ec476f8d4a 0x1e7e05783888eeb 0xc4a40ec4450bcd) (w 0x1d4a436c2370476 0x124434a4753892a 0x11cc39f48b18926 0x208e16a88229223)) (q (w 0x14724bcc42b0c65 0x1cce39983990642 0x28b621184190c79 0x290e2b189a70d9d) (w 0xd9c35289770d9d 0x1462367c7331486 0xafe15f850b056a 0x1d4c333849b0d45)))) (q (q (q (w 0x290e21486388e67 0x124c2f54a458856 0x292e263866e948f 0x290e26188411485) (w 0xc2405980b50a45 0x29660cb893294af 0x27760b3800d13b9 0x466008800d0231)) (q (w 0x13d23c4c4290f11 0x24d227ac16f04c2 0x107c31e49358cfe 0xfec4544a5d8856) (w 0x248c2c348a98092 0x297e24886529247 0x4664ee81190441 0x11321e8c26107a1))) (q (q (w 0x125c333444d896e 0x466069811894c3 0x280600380111401 0x299e34f84970bfd) (w 0x1a5a530c4a314c1 0x124c34947b98f72 0x127c34c4a698d3e 0x392364c6c90cce)) (q (w 0x1372535c2ff060e 0x1982536c00f0026 0x4a2537c69f092a 0x442774a718d56) (w 0x13b2539c00d000e 0x29d600680070022 0x24a2227c1df089d 0x10e253bc4390366))))) (q (q (q (q (w 0x4ec2a64a798366 0x29f624c869894f7 0x29fe19082610b49 0x1a2434987e30d2d) (w 0x17fc3f186029503 0xc843b24a838bf6 0x12842b6476584c2 0x50427e4a858afe)) (q (w 0x125c2fe4a878276 0x25dc43089a69513 0x124c30249a7873a 0x132434f4a8b8942) (w 0x220c2c344cf899e 0x173c25085e29107 0x15fc2498586951b 0x2a460e7851e951f))) (q (q (w 0x7c654381f109fd 0x142a486c90d0bfd 0x16ca543c63d039e 0x160a4f4c0a113d2) (w 0x29843784a93893a 0x17e424b85ae8de3 0x127424b86a294c3 0x18142488600952b)) (q (w 0x12542874a95952a 0x2a6624a865c952f 0x13b254bca970a3d 0x128c3004a9b883e) (w 0x12743314a9d8936 0x14aa54eca9d0bea 0x173a54fc5330946 0x166a550c5d90946)))) (q (q (q (w 0x2a8e008800d000e 0x2a9609f813b0a41 0x2a9429181450a89 0x29d633e8a74954b) (w 0x2a9e29783270c81 0x280a32dc65b1545 0xc9c27d4a03801a 0xe6c55382b70a3a)) (q (w 0x144c5004aa38732 0x14840a484fc8a27 0xc9c35249fb93f6 0xd9c2b14a018a86) (w 0x5242914aa78d4a 0x4fc27d41418282 0x15420a0c14109fe 0x2aa629784fb828a))) (q (q (w 0x157a555c8af1269 0x12aa556c53d028a 0x2abe32b8655081a 0x130a544ca8b1511) (w 0x10a44e14ab1943a 0x287423b8583115e 0xe4423d895e9387 0x2ad613083909567)) (q (w 0x290c248863f0d1a 0x2ace1918ab308f6 0x22c64588a7d0d45 0x29f623b8a1d1565) (w 0x2a265458a890d31 0x8b23eec1cf0fb9 0x146a545c5af1556 0x1a6a555c63f056e)))))) (q (q (q (q (q (w 0x1a62559c69f115e 0x286255bc605031e 0x1eb432b864d0922 0x28740f9847d08f6) (w 0x63434e4a1994fa 0x1a8434786970f72 0x1a720c6c6030d4a 0x1c4be4a7d9566)) (q (w 0x24a24bec00d02ce 0x161a559c16107ce 0x286423885851386 0x286654a84c29387) (w 0x287423b87450a7d 0x150c4e185390852 0x16ba4e1c9c308f6 0x15645394ab98922))) (q (q (w 0x29ce24886568ab3 0x258a4e1c2051385 0x269c5518a0106ce 0x28cc2fc496393f6) (w 0x14f41918650934f 0x25264a4864e9403 0x242a0d0c6f90341 0x32442546f980ca)) (q (w 0x2aee1b384449547 0x139437984ef09f2 0x2ab41c28aa8957b 0x9e401c4aa98732) (w 0x22ba01cc0890116 0x163c3798aad82ea 0x180a55fc4e509f2 0x14ac302860112fe)))) (q (q (q (w 0x2a6c55f497f82ea 0x17e40ba8a8a9537 0x280a560ca5d044e 0x5d426184290cee) (w 0x270c11582270bf2 0x11dc23d8a950406 0x258e102820712c6 0x28ac55f842909b9)) (q (w 0x8a2115caa30456 0x81c23d822b04b2 0x270c4b184770406 0x42c3ae8aa88457) (w 0x2b044bf8a950f32 0x1cac4e182030456 0x11dc1038205072a 0x4c401e80389407))) (q (q (w 0x2a8c5018abd00ca 0x80c4b1822b1582 0x81410384771386 0x27c428d422b88fa) (w 0xde00d803692c7 0x295a484c0c11211 0x5d410c49c383e6 0x27c61c78a228433)) (q (w 0x262a3dfc3810f7d 0x132c219498b8492 0x1d461e087508867 0x1fd21ddc3bb081d) (w 0x5340b5440f8936 0x5ae1188788829b 0x113a1e8c42707a1 0x1334243444f8936))))) (q (q (q (q (w 0x6ee21581ba8937 0x22f23c4c3931081 0xe0c36743818702 0x1b3e24e89d88707) (w 0x262a3fac4c113d1 0x8cc506484184a6 0x1e460ba8790917b 0x53a219c41b0865)) (q (w 0x8d43c4414f8782 0x246602189188f13 0x2932434c25110d1 0x80c45a822d0d0e) (w 0xe5423b847103e6 0x8ae23e822b0446 0x262e06480c502a5 0xbb417d82550d89))) (q (q (w 0x26bc3b446c5851e 0x276629e869d0ca2 0x8448c898b07ed 0x1f4c098812f0f32) (w 0x6bc4ee43f78222 0xfbe24883ee835f 0x161c2a1895f0721 0x2466130863e8f33)) (q (w 0x18e203ec8b300f9 0x22ce215842908f6 0x2ac4248847b0f31 0x246434647999166) (w 0x11ec34648b388f6 0x14fc45983909233 0x14ca3ccc7990b06 0x11ec29c48b3913a)))) (q (q (q (w 0x14fc2a187450852 0x1d1650e8799064a 0x124426184290595 0x28743a286570ca6) (w 0x1d1623d868e8597 0x17c23ccc9cb0af9 0x145a4c5c5fb04c2 0x21424e5c51f0926)) (q (w 0x1844f84851839e 0x1740e7874e93d3 0x280e20484328e9f 0x1bd2506ca1b0ce9) (w 0x88c3344a1b9456 0x5d45064a238406 0x288c2fb866b0852 0x11ec11586710456))) (q (q (w 0x14e4501853a8457 0x28364ec8761064a 0x196c1b288c5115d 0xfdc1118559045a) (w 0x6d411282030d5a 0x1f6642e87d8918b 0x288e35285430d3e 0x1a6c19281ff0911)) (q (w 0x231429f8a4d8d42 0x24fc38948c59446 0x73c501864f0406 0x1954286864d0ca2) (w 0xd02462c8c50cae 0x231249fc3a7111a 0x24fa462c20508f6 0x193a511c80b05a6)))))))))) (q (q (q (w 0x195c32686511406 0x6d4506818c94af 0x2ab6556890c941b 0x1ab45568a0d14ad) (w 0x23140da818d040a 0x1f663ec8542941b 0x27640c68a0d0cae 0x28360da8205118a)) (q (w 0x1d7c11481ab0801 0x2ac6102859f127e 0x8b40ba88af0b5d 0x283455882270bf2) (w 0x1ab424188c50456 0x17f2506c203036a 0x1f6451985fb1406 0x1f660da86ad14ae))) (q (q (w 0x6343ec8aad1521 0x6d435689d9152a 0x8a40d5893a831b 0x634511881106de) (w 0x23141158205141a 0x2934329418d8906 0x636102818d0a7e 0x121c19288b30a41)) (w 0x23ac30147d988be 0x3ecc7d90d3a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123615100291544634567647238),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,657604719695413264),(11,117660227911766),(23,3246811622151467221009),(26,7822338328240803946633),(27,114910240563337),(28,6198790635633893277830),(37,16616688715103144019930474951534026758),(38,129207784546474),(45,24181431194046605044023303),(53,6457072074813548388382),(59,95668115996815),(60,963870386419859607),(62,72846340065156143872311304),(63,9135277352969270286453754396185645645999775006726),(64,96217938968721),(66,15704383535),(75,33248374904214966652682271),(76,14832328853),(80,12550848575),(81,9003105606939358675099),(85,131956429144110),(89,963870386016215063),(93,68916704763853643288092819),(102,14429708351),(103,1062978719844090060),(105,125356339462312),(110,66498926681891257304948876),(111,689133765847531660),(112,1253439),(118,132506252443793),(120,8412728729037172129949),(123,7896026205551489368087),(130,1058466873409249419),(139,878304192523108507),(140,68916815340717699916611740),(143,8412728724089973784721),(144,126458199400534),(160,711652313672720417),(166,247607957310063223079140941863),(167,1085489020795486402),(168,873790146729820294),(169,873792345753075846),(170,873796743799586950),(171,124804368777350),(173,14905419600110310195234),(174,873791246241448070),(175,873793445264703622),(179,13087637672),(181,463901001410535438),(186,516155),(188,1035927981128999046),(191,109962371203209),(195,1049453072588349580),(197,8892357580805304238225),(198,337600322000791271439578701274834174459951),(208,837765199746654367),(209,1053937981860438159),(210,1053944578930204810),(211,1053944579064422538),(215,130307430113448),(221,2914864813214439653390),(225,1008885488952279121),(229,8670987648018593210506),(230,75264524628598617919791298),(235,132506654941329),(238,36574175471427834958241839),(241,14905523218638552064018),(243,1094477526070542490),(245,102266796662930),(246,133053390700723),(247,133053122240658),(248,711654512695975969),(254,1080993118353195178),(255,9150675058121249792105),(256,564559297273519852171732009094),(265,4722915984153504366651),(266,68917073743773313179074713),(267,67074169061402),(268,549471593488007194),(269,463044587274601270700449153078),(277,8929233038605858619439),(278,136350985945208),(279,3800425643785434161174),(291,14942313105852063088706),(300,1117025214175486120),(305,16617195862012337906097615703833329682),(307,117661167575174),(308,126457260597382),(309,132506722050247),(315,16175169737),(319,1049465169229701263),(321,2028466290842674116885172300431366),(323,549471592951046173),(326,119860459298954),(327,1053962723422060682),(331,4169459600052776591377),(351,131951059804241),(353,9187505493132220842129),(354,72846377841457033391915177),(357,4908873017734704488466988822937647),(365,6346382602622079156360),(367,12470512453668838203410),(373,73753441132047226266411154),(374,1089988771796639890),(375,1089990970819895442),(384,10671538315),(386,16645005533),(389,37783396492989189209940023),(397,1835103),(406,8412692696941886718105),(410,127005875364010),(427,11745288327),(440,47832447205407),(444,123160135155868),(445,1121520017039089872),(448,4243188036150737166358),(449,74959156848846727807688736),(450,549501283456376894),(451,3800466176182080233497),(452,517963990832963606),(454,10603978843),(456,396364600662286361),(468,68917073743777711762456721),(471,12214329375),(473,5030641769895663112414069523923122),(474,1859799),(475,16242262243),(476,125903880405126),(477,277331515939597768003812868140),(480,1974501),(482,711649014735487006),(487,1022377595532795942),(488,3837386685927263756335),(491,128108608217258),(497,136905372827879),(498,9187505493132220924098),(501,68917073743779359821652125),(502,1117020816129196200),(503,2596457949340327161232015558926418),(507,8929210537654112149663),(510,604188190085763263703031169171),(511,562999986703556637),(517,2535600817311215543840439949131810),(518,1089988765688963158),(519,4280162589091381600311),(522,130307833176236),(523,131957301805228),(537,544997684567400496),(543,8892393607399474339980),(546,68727597850716),(550,4280162600086766542898),(551,4243192539750297198647),(552,837769597793140799),(562,297140974714950986839901093940),(563,67707778714526292569571424),(564,1058470170803527855),(577,16242229475),(589,66528238903384),(615,16107184225),(616,2028448957264014187361744988487686),(617,75264524628598619060584605),(618,14499591230488700059682),(619,120960976576587),(620,86871082655759),(621,3318099),(622,1035908187906162790),(623,95663820357678),(625,873796744135131270),(626,1089951383434608754),(627,136354072559711),(628,16645005524),(629,15052993570294320398402),(630,1080944184179867760),(631,702641815480746012),(632,131957100691567),(633,4243215057748501389391),(634,34760565381070958293868591),(635,129205167054990),(636,1116972981198831736),(637,702614873418506265),(640,15705358563),(641,1026940026280878283),(649,94569275457552),(658,684627416971264024),(662,8892375581457636491430),(667,94569275523096),(675,1053922586415644778),(676,3579064714900315496473),(684,94569275555868),(691,563008781253206042),(692,542278793643060787966607294496),(708,2040035),(710,123709823754381),(711,837749804301860922),(712,1859767),(714,63225878470694),(716,16710811702),(717,981864992377716826),(718,4501523521823851372599),(719,123709689503900),(720,563003285842886688),(722,396364600662482975),(723,576519582283063358),(724,4722915980854365380670),(725,100063007653935),(727,11544100988),(729,102266259095598),(731,125356876357802),(735,680096875953184838),(736,4612231017210057318425),(737,544999333096316953),(738,8670987639222433071242),(739,129204361732262),(764,102266125484090),(778,9150670554527931367592),(813,119858311528538),(820,123156846411872),(835,1117025760038944885),(851,74962293200719307437867208),(852,15435964527),(853,1026942225639678146),(854,131956831797359),(855,33247747651866065744683025),(856,4058747620858488348719),(857,66528238903321),(858,4722803380417380745247),(859,133056611369071),(860,15839617219),(861,129207784136843),(862,1058442130840871051),(863,1058448728514674830),(864,10671513742),(865,8670739917045080899614),(866,73148646149317537614151818),(867,128657491705979),(868,15705260155),(869,120410952949907),(870,481917598943272974),(871,66499000662499239999717418),(872,8965991420966902775942),(873,9187505493131415617730),(874,576527280341049432),(875,563016481458937944),(876,8412728728488691384474),(877,10537107514),(878,123709018415257),(879,118208171548814),(880,118208171557017),(881,6715331001493094449206),(882,716157013415608374),(883,963850593868234838),(884,8302003194510626160776),(885,55011991514685236757053486),(886,132506252411081),(887,12215107647),(888,14631256187),(889,80273610948732),(890,1008886590141939808),(891,14631485535),(892,120407194738827),(893,436896998114123801),(894,14362591327),(895,968376734893326426),(896,98416962257043),(897,14765744323),(898,819735405792378934),(899,9150593984536427307062),(900,11543978108),(901,12550611068),(902,8633918497494601515146),(903,265742617940377622),(904,68727060914268),(905,117659288272982),(906,131951999442974),(907,990912324880752787),(908,96217939001483),(909,87421510426771),(910,102815008759955),(911,986391133402873998),(912,1116979576859156510),(913,128657558593683),(914,842260551895662682),(915,129205167055014),(916,842269348257251467),(917,1117015867252736089),(918,125356071026856),(919,1094504467595583658),(920,30239925461014),(921,16242131067),(922,86870076629022),(923,36876480672772091640733722),(924,16644833409),(925,16174940329),(926,125356876357800),(927,126454441304094),(928,8929260079443331440723),(929,128653464559646),(930,136351723749478),(931,136350046027871),(932,121510666248348),(933,80273610948686),(934,102816082550923),(935,4169459582458443063313),(936,1117025214578606248),(937,133055537717371),(938,8486340030308973068315),(939,16175014089),(940,6715331000391569465398),(941,1053965469784858720),(942,123159933321309),(943,16108069073),(944,576529479901274200),(945,391847256132993049),(946,4464575989931483717654),(947,136351657074840),(948,576527280542244889),(949,1085497267602423952),(950,63225878470682),(951,1117012562409168989),(952,4280162597888548659250),(953,120409073901718),(954,65893172346843405939556384),(955,132506856030377),(956,37783396483988588099002448),(957,117655596744790),(958,94018915745931),(959,118210050646163),(960,8486484158686758821927),(961,8892357587952868188354),(962,4612231017211802509404),(963,4280162592940209168439),(964,576527827814703135),(965,129207784038539),(966,279253416822431769),(967,102815008735379),(968,63225878470678),(969,130307833036972),(970,14429339750),(971,7651246166),(972,1035914781552861214),(973,120408805466259),(974,7896026202252887867535),(975,680106771759169623),(976,133049028091982),(977,136347294523470),(978,16711041110),(979,136355750281302),(980,8053997654),(981,9187505493131415535773),(982,7651115062),(983,120407194837134),(984,4722929499900859998300),(985,481937390890770458),(986,463922992112853014),(987,91819892392071),(988,9150639005139001606187),(989,990912328639144083),(990,990912328639144095),(991,436899197137412125),(992,463904850170994710),(993,11745468558),(994,33249260347934903093248014),(995,65977879126102),(996,1067423488820592732),(997,8560329705973257412745),(998,127005338222727),(999,986391134678106271),(1000,132505110683753),(1001,14698438810),(1002,716154810164428846),(1003,977395481838755980),(1004,22655951764809950577326709259244580730985350094895),(1005,544997684231790680),(1006,4612194984014521950225),(1007,68917073748282960992862402),(1008,1058469622188753101),(1009,576527280542457959),(1010,8412728726839155589314),(1011,9187505493132019597506),(1012,4612235524110098907218),(1013,8412728725739174199490),(1014,120410617782426),(1015,544997684231807001),(1016,8412728729038447247554),(1017,995415378645057723),(1018,12215238719),(1019,436896997308817433),(1020,1058466323049431179),(1021,563012083009781840),(1022,15369715807),(1023,936836143399403659),(1024,981864992377716831),(1025,8892357587952331268290),(1026,87421510361227),(1027,119858982019126),(1028,15101264077),(1029,1117016417008984216),(1030,15369683039),(1031,963850593868234847),(1032,15101296841),(1033,14362894431),(1034,128657222615135),(1035,117657408626704),(1036,117659421892654),(1037,131955757547615),(1038,8929043855535202074678),(1039,34760676079559146520371279),(1040,4464548966684519170080),(1041,950327147246575638),(1042,131953610055734),(1043,123709823754385),(1044,4612235518061576962110),(1045,8634067138824709439682),(1046,8670992143371883397274),(1047,71032767710572707816292511),(1048,508960090381475872),(1049,563012083009732682),(1050,136905372786896),(1051,8412728726838417309849),(1052,73450951463264434129682626),(1053,990879339733221515),(1054,5756068777307792465944),(1055,7674746346957826039948),(1056,132506252288153),(1057,36875705900513246224801823),(1058,66498742214450520209424524),(1059,96218610016391),(1060,123708816728209),(1061,87421241925767),(1062,1053945128820236431),(1063,16711950556),(1064,4612194984014454841361),(1065,8929066404872709161106),(1066,95669055717422),(1067,1085496717980590253),(1068,981886983818403975),(1069,133055739748507),(1070,1117019159747502185),(1071,990912328639324365),(1072,38690238350587407785787421),(1073,3468402267056396263453),(1074,8929215044004330766538),(1075,120960977551443),(1076,123159598211216),(1077,544983389170819097),(1078,51682885525526),(1079,8929282601297611768013),(1080,544997684231815238),(1081,129207784521837),(1082,30239925461017),(1083,4722929493302515032126),(1084,4612185971318447603792),(1085,1080993118353596618),(1086,873794546387083410),(1087,4612231017211802476632),(1088,4722884457306241327166),(1089,1008893188419584033),(1090,8302030238648714092574),(1091,132506923630765),(1092,986403780672577675),(1093,1058448728716075162),(1094,15101239504),(1095,3468402267055859392541),(1096,8892357587952868163778),(1097,128655344132265),(1098,9150404799260976144438),(1099,1117025214578606253),(1100,873792346357121158),(1101,4722929499901061374059),(1102,4722929496602459201565),(1103,508960090113040416),(1104,8929066404873044705419),(1105,10671570959),(1106,616566986015765833424005963970),(1107,1094504467595583690),(1108,15906463915),(1109,1085496717980950733),(1110,1094495670428213395),(1111,4612231017211601076286),(1112,16242262139),(1114,11543978038),(1115,94569275572254),(1116,132506990731433),(1117,1094477525197996179),(1118,47832447107103),(1119,4243161012903637934105),(1120,1094503917571096746),(1121,517946396431925270),(1123,4722803379867624931353),(1124,1058448728715903115),(1125,837769594638655542),(1126,396364601467789343),(1127,986403780672577695),(1128,100067102228534),(1129,55011991501149145550733358),(1130,1121528814205870288),(1131,126456051916854),(1132,96218408689799),(1133,119309226336310),(1134,129204361478283),(1135,819750797277257782),(1136,120960977551507),(1137,102815008792718),(1138,124806852108460),(1139,6899902026121131114550),(1140,1058470171877130378),(1142,819708464468508697),(1143,100066833702966),(1144,127005338452137),(1145,102816552386614),(1146,66498447057536491931697290),(1147,100063209373750),(1148,990912328639144093),(1149,716156463526002742),(1150,66528037625944),(1151,563016481593106457),(1152,15235121320),(1153,131955691233424),(1154,118208171458695),(1155,131957301944492),(1156,968361341193633816),(1157,120407194714251),(1158,8855274904080005603375),(1159,129204025663563),(1160,133601266884638),(1161,131957167767722),(1162,986404327542382734),(1163,1053910488633172043),(1164,133053188816998),(1165,963870386017198219),(1166,1089992620221554834),(1167,8486511180284925698087),(1168,5276264235128024588326),(1169,981871586695684126),(1170,1089990964712218714),(1171,87421711663243),(1172,132506856521900),(1173,87421443252359),(1174,102815008792726),(1175,837756402579128347),(1176,8855274911783164182555),(1177,1085496717980573866),(1178,133052451061874),(1179,38689205319407381053177873),(1180,9150620988537374965814),(1181,129207784284330),(1182,126456052375686),(1183,9150598488137800417432),(1184,96217938993287),(1185,963870387493060671),(1186,8375366807148838051878),(1187,120407194804371),(1188,8634085150470546735193),(1189,4722929499351238271005),(1190,11745444009),(1191,102265185591326),(1192,788217356300238983),(1193,563017031416160363),(1194,8264857502583775559738),(1195,563016481593057309),(1196,120406858768467),(1197,1117025214511497389),(1198,96218408804487),(1199,126452159406151),(1200,9150422813659485626426),(1201,1089950282311655439),(1202,8892375604000980631746),(1203,788217355763310608),(1204,1053963273782313164),(1205,1035927981598785695),(1206,96217670467723),(1207,118208171581587),(1208,9150593937252192878680),(1209,8634062633022300250250),(1210,8929233021562488823895),(1211,79173159493713),(1212,123152752181295),(1213,1089950282781990928),(1214,125355869667495),(1215,9150675033934543986751),(1216,119305602539636),(1217,9150670553426741813421),(1218,92369581219870),(1219,1013429777423040668),(1220,819711762869313590),(1221,1035930174715650106),(1222,136900741677086),(1223,127004197142558),(1224,136905372811433),(1225,3800466176732373311510),(1226,1008921775722152029),(1227,1080963972637270070),(1228,129758144315435),(1229,8412728727937257545882),(1230,562982392370028573),(1231,8412728728487684751513),(1232,463919145969901590),(1233,66528037634136),(1234,4722803382617142657056),(1235,56221397048716727040196702),(1236,873794545380376715),(1237,130305752514731),(1238,15772459226),(1239,1090003059340124272),(1240,100616992292910),(1241,96217939026059),(1242,8929206002164486258781),(1243,9150675031733708955702),(1244,9150548930945954291766),(1245,1058466323049701515),(1246,102815612780574),(1247,10603716638),(1248,4464630029828476837910),(1249,711652309847171095),(1250,9150296698028257148958),(1251,123157852962846),(1252,8080547705428576125083),(1253,128652525133840),(1254,1058470171944239243),(1255,1040418383730794526),(1256,1058472918575866025),(1257,100065759191064),(1258,14497218655),(1259,83570467921944),(1261,128654404550762),(1262,125355869692072),(1263,11544100942),(1264,96218677321863),(1265,1035927975088218151),(1266,128658296397871),(1267,981870484633411611),(1268,3800421136337515962385),(1269,132502896607400),(1270,132502695247918),(1271,11744403495),(1272,463918595744325646),(1273,963853886832238615),(1274,8633913996085943459883),(1275,4501550550019692281918),(1276,33248928387619565565501457),(1277,702645114417979425),(1278,711654509138894875),(1279,1008885483583037465),(1280,8855401009271242760281),(1282,126455381295206),(1283,4464630029828476887065),(1284,1094476967924981783),(1285,4058639521273291726862),(1287,67074169126938),(1288,3800421126440300699673),(1289,87421510344839),(1290,1008859096243494927),(1291,355810761995763743),(1292,8929061871582240817214),(1293,67705712670180088998838368),(1294,10603716655),(1295,12214452287),(1296,96218677239953),(1297,74962256266689966742110352),(1298,87421711753363),(1299,96217939001489),(1300,64684430994678311228809302),(1301,87421711687819),(1302,16107036779),(1303,8412728721890614984857),(1304,132506990682257),(1305,576527829895462971),(1306,68917073725759463754014865),(1307,8412728726287990104209),(1308,8412728714190879137937),(1309,16308289622),(1310,117659019747414),(1311,117659288150102),(1312,576521231751929915),(1313,8486078801735215202351),(1314,15435948079),(1315,100063813394486),(1316,94016431939610),(1317,1080987064529297504),(1319,752184154858643506),(1320,9187564041576979857602),(1321,8412728728487013326993),(1322,117661771554950),(1324,1085496717980688557),(1325,517946396431867933),(1326,16107036719),(1327,1089988765957447766),(1328,102266125484155),(1329,549502380417671210),(1330,68723436503066),(1331,131953878589552),(1332,131957099815024),(1333,995412625906122888),(1334,126456924520550),(1335,131956026073200),(1336,564566249851460306447029665932),(1337,117655999504470),(1338,131952939434096),(1339,16175153384),(1340,16175136941),(1341,6862891410292029530143),(1342,74962330121164174857584702),(1343,36573806509518714615291935),(1344,74962256307231154649333866),(1345,74962256289192566884040762),(1346,1053944577990287390),(1347,1080943080641011759),(1348,15704998011),(1349,74962329814950186521968702),(1350,1053944579600900150),(1351,128653464657950),(1353,1089957979497127966),(1354,16241868923),(1355,119856432111632),(1356,1035947769452257382),(1357,5030636817227040412466560822394927),(1358,133055538217083),(1359,981886983549706264),(1360,981886985562972214),(1361,100615985438855),(1362,711654513232846881),(1363,1116978477548707933),(1364,39880004305818107918126074114742091838),(1365,1089950282312065105),(1367,74962330004079381444264022),(1369,132506856513705),(1370,3800425643785433899033),(1371,1053944575707963435),(1372,94569275285619),(1373,563016481593106461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576342,get4 s2576342 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576342 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191451e89570aa5 0x6f2459c6570caa 0x11ec0c641bd883e 0x8b43b48712831b) (w 0x88c10185370d0e 0x23ae0778564918b 0x27662fa83650a99 0x280e37c879b1535)) (q (w 0xaa24d3ca95134d 0x12241f082ab04c6 0x1a7c3338643064a 0x16b434286a50a86) (w 0x24412d82f10fb2 0x1941578a9b0026 0x167c01c883f00b2 0x269c0b282270362))) (q (q (w 0x22cc54a880b1546 0x63410288c50406 0x2a8c50140918456 0x24451986008457) (w 0x231454a8a5d0456 0x2312048c18d040a 0xfc03a418d840a 0x269c21589de8457)) (q (w 0x6cc23d875084c7 0x80c0c6826307c3 0x22bc42e40918122 0x4f427e418d8912) (w 0x13f610189a684c7 0x15922d6c83d0a45 0x157a3ecc587026e 0x8b241ec581026e)))) (q (q (q (w 0x88c49a48b38446 0xe942818864918b 0x80c1118a8a90cb 0x98a4d3c091143a) (w 0xb2a131c5ad026e 0x269c50c42cb8122 0x2242048c091143a 0x1d124d3c3a30672)) (q (w 0x81404884290596 0x8ac097409188e2 0xabc4f8422b8266 0x1d1654e84c28597) (w 0x182a501c2b913e1 0x1f5c41f486d90da 0xc9429d47d7874e 0x11dc048483f8c9e))) (q (q (w 0x1a1c2e185368123 0x17cc19085f68b87 0x1a2c213863c941b 0x84c34746a98d52) (w 0xe22109c6030d3a 0x6340ff4a198642 0x258443f418d8912 0x181430085ff0bf6)) (q (w 0x150a0ffc1750be6 0x7f243fc53f088a 0x29d250ec2230336 0x276c34385af1136) (w 0x215244dc8b10446 0x17da42ac5b30446 0x18ca4bfc17512fe 0x190a526c66b084e))))) (q (q (q (q (w 0x287444d4a57884e 0x13c42e18a8a9137 0x28741018669045a 0x2ac10284830446) (w 0x1ec22e1c09108f6 0x19cc3528697154e 0x10042788a7d031a 0x6ac0d98a950906)) (q (w 0x6ac19a872b12fe 0x1cb219ac229040a 0x29d423d841b0cee 0xcd4113820309fa) (w 0x2ae04880ab0b86 0x80c4d888e51135 0x29f219ac0910446 0x21fa0c6c6a9031a))) (q (q (w 0xd7c54a8aaf064a 0x7fc0c6831f0746 0xcd454a80ab0426 0x2152055c47b040a) (w 0x16ca0c6c20313d6 0x6340b282231306 0x91a048c0910156 0xc8432b40ab857a)) (q (w 0x11dc048418d8cea 0x7fe41e853c8123 0x1a92109c4910d3d 0xaf635082478922) (w 0x1e2219ac1370aad 0xf7c50244fd8922 0x16ce53a8687090a 0x129a2e1c3610cb9)))) (q (q (q (w 0x2aa1b4c46106d2 0xd52055c15b0576 0x4dc2b0415b85ca 0x108c31c42bb8a7e) (w 0x24623e80908cef 0x13fa343ca570d21 0x98c2d685450286 0x17fc20d85fa84c7)) (q (w 0x16b6549856c89ff 0x1e262fb849d0ce1 0x180a3d8c49d0bfd 0x1284336483d941a) (w 0x1240e348558bee 0x19e03388dc90ff 0xe244dc15303f9 0x13ba0d6c1c7035a))) (q (q (w 0x166a472c10901fa 0x27324bfc58f0946 0x128c3304983833a 0x125c35249b18bfe) (w 0x43427c49cd8c06 0x19dc34449eb8212 0x28362d086048cef 0x19dc21084270c75)) (q (w 0x17ec21385f08cef 0x297e52f865694af 0x262e4af84971315 0x29f632e84270c61) (w 0x18c2545c4970c85 0xe361c685770726 0x80c1f68a79000d 0x17141a888111446)))))) (q (q (q (q (q (w 0x203455184710006 0x4cc10280710b22 0x2a4623d831b0192 0x17ca549c7b30be1) (w 0x2054549838f0f66 0x4cc03888191522 0x32409780c901ce 0x32637e847707ee)) (q (w 0xfde2bd83930c6d 0x17ce2be83930c71 0x2a462c083930c79 0x32637b847d0191) (w 0x2a4e32e838b0c71 0x2a6e330838b0c79 0x24963d0838b1249 0x11f40644aa3890e))) (q (q (w 0xf141c9874a8193 0x161c1c98642878b 0xd6c1b582ec954f 0x18fa556c31b06ba) (w 0xe4c31d4aaf8726 0x2abc2c143938afe 0xe4e3bc8392955f 0x13b2558c47d0df9)) (q (w 0x190255ec00f0026 0x2ac255fc655071e 0x242c558479b8f36 0x2b06064879b101e) (w 0x43c56080431559 0x11dc064879b101e 0x1bda064c47d1562 0xc6a064c0c908fa)))) (q (q (q (w 0x7543b8479b874a 0x9cc13447718442 0x17c41c585f484e7 0x199c1c58642955b) (w 0x2b0617387ba9563 0xf1600780130789 0x16e62dc838b0b79 0x2a9a1e2c0090789)) (q (w 0xc7c55784b30ec2 0xc6c1bd87470742 0x217c415437b8dfa 0xb844018a908b7b) (w 0xdec15785bd0726 0x1d1c1e283f70636 0x1bf423c85f308de 0xc543f042e1954e))) (q (q (w 0xe8c18d437b8fca 0xf14170837b0727 0xe3418d86fd07ee 0x3da170c6fd08ea) (w 0xf143f540f79386 0xfdc18d82e106da 0x1a0c314825a8ec3 0x1a0a42fc331065e)) (q (w 0x16ce0b181650b66 0x1d1c2f9845f0fc5 0x200c548846f08f2 0xfdc55783c5154e) (w 0xc6c3b0836b0966 0x2602170c47505c2 0xb8437e43c58966 0xfde19783a685c3))))) (q (q (q (q (w 0xe322f9c4b30909 0x214434e42e185c2 0x1a9434b851d0b96 0x4c400438d8c82) (w 0x212a2e5c009001e 0x1d1e17086fd8196 0x2a8a3b0c0f91089 0x29b23f1c31f0966)) (q (w 0x2455e862d0dae 0x12cc35385b30fbe 0x16ce18d836d063e 0x16cc43d873b0c29) (w 0x11e418c812f06a2 0xdb442f83b508ea 0xc6618d832b05c2 0x4ba2d9c38b0cbd))) (q (q (w 0x16cc31d46158196 0x2a4c36b8a9a8b67 0x2ac414f84790876 0x1ff427385cb0fca) (w 0xc6c18f879b0632 0xee636583b88633 0x4ba18cc31913a9 0xb8c4b446a790b6)) (q (w 0x1fc41d246d784aa 0x1bdc425c8130f37 0xc6618d8319101a 0x190a425c80d1095) (w 0xc942974851871e 0x25a63c2854690bf 0x226a4e1c0cb0639 0x9944e1489b82be)))) (q (q (q (w 0x94417082ef1002 0x99618d86f7065e 0xe2e31f838b0cc5 0xfde18d83f70631) (w 0x55c44d49c38dee 0x1e2c22a835c9137 0x214432b4a918516 0x194c1c7863e90a3)) (q (w 0xff61fe88ba9547 0x8406884e30e46 0x4c409783051236 0x2a9e17080c90222) (w 0x12cc21bc7c9086d 0x206a25cc35f0972 0xe3c31c84b90fb6 0x3242398aa7002e))) (q (q (w 0x1b7413d831f0492 0xc644088abf13aa 0x9261fb89c30636 0x924551845f0789) (w 0xfdc4288abf13aa 0x175c1c785d48493 0x11bc37b427b8192 0xe9c19886f68633)) (q (w 0x212a1e2c2490636 0x9241d3833b0662 0xb82124c3c50636 0x60c01b43c58e32) (w 0xc6c17086df0dd2 0x9418e43f78492 0xb8406584b98266 0x4c402087708dbb))))))) (q (q (q (q (q (q (w 0x1dfc36e8801021a 0x249417d8787155a 0x172c3fe82e104b6 0xc6c1cf80c9100e) (w 0xeb427382490532 0x2a4c2d984750716 0xc72374c6f708f2 0xc6c1cf82e10d4e)) (q (w 0x25b41e246a78492 0x16e23e4c2e100de 0x31c13287c90f6a 0x1ba413886a7015e) (w 0xb8423a84791526 0x92406488070dee 0xe8a132c6f708de 0x1de454d45b98666))) (q (q (w 0x924157831b0f06 0x139c2e587fd0dee 0x16e418d46e99562 0x11e43748a928b73) (w 0x11bc13285b30dee 0x43427642658dee 0x1fc43c145b38212 0x1ba6124831b058e)) (q (w 0x117c1d687870bdd 0x189453687050222 0x3c314861d0fa6 0x99417080c90012) (w 0xc5618a85bc8fb7 0x1dc427688a11099 0x17fc06581110dfe 0x1fc413887870d4e)))) (q (q (q (w 0x179436583430492 0x11e434583ad0192 0x1ba434984750d36 0x1bfe132831b05c2) (w 0x1bfc18ac3150725 0x1f6c374869d135e 0x1b2c23a824908f2 0x1a7a37fc26505c2)) (q (w 0x99437f862d0dd2 0x19f61e0867c8dd3 0x1b6418d46e98dd2 0xf142e446ff84ca) (w 0x1e5427287b5021e 0x1b2c23a80c90bce 0x8a23b8c26505c2 0x1e1454047878ece))) (q (q (w 0xd7c22f842d0966 0xe343e484f88f6b 0x2bc06587710f6a 0x1fc408f82710d4e) (w 0x1ba4216824906d6 0xb8418d86cb0fb6 0xc5423a847904ca 0x92417086cb0fb6)) (q (w 0xe3623c847504ca 0x32c2e687c90de5 0x1fc413886a703ba 0x18b423a82490636) (w 0x11e434880c90bd6 0xeb418a82e10d96 0x1a9434c86a30d22 0x11d423c838d0c5a))))) (q (q (q (q (w 0x77637482650492 0xb8437c87470771 0x774129825705a6 0x99412486e9085a) (w 0x1de431c41dd88de 0x3245538017071e 0x21441b588031036 0x204c18d82af102a)) (q (w 0x11cc1328249101a 0x34a129c1dd157e 0x95e06481eb0446 0x203c1e287dd1031) (w 0x39412b80bd05d6 0x94c10484e9015a 0x9e41cf84730a02 0x47c40b87230fe2))) (q (q (w 0x204c40688031036 0x77440a885106d6 0x99417082af06de 0x2a8a129c2490636) (w 0x200c40d82530f0a 0x205455f880d10a2 0x9241af81dd1026 0x94e132831b06d6)) (q (w 0x1f5212bc30b0be1 0xbe41a080bd0f66 0xe3c2f883931022 0x42c0878017101e) (w 0x16f437f80e70222 0x92417080c90636 0x204c12982650686 0x94e0ee880d102a)))) (q (q (q (w 0xdac40187111035 0xc6c132824906be 0x77440688151026 0xc2e0d5896a85d7) (w 0xe8c19b846b10c9 0x994406885105d6 0x77618d81dd04a6 0xe2a129c4750ded)) (q (w 0x2ac41af8253088a 0xe3c12b426589ce 0x214400b8abf1546 0x83a12bc0c904f6) (w 0xdbc3c3427b82c6 0x99618d80c904ca 0x654175c20b0e59 0x4c4200802100ea))) (q (q (w 0xd44145875f025e 0x200c08f858910f6 0xdac2378813101a 0xb8418d82650632) (w 0xe4a132c1dd0492 0x139c12989251302 0xe8a18ac2650966 0xc6c37b83150662)) (q (w 0xfac18d431584ca 0x1e1c406870305c2 0x324132831508ea 0xe4c13d837a8717) (w 0x1c0c064831b04ae 0xe2c132831503ba 0xf9213dc46b04af 0x774381846f10de)))))) (q (q (q (q (q (w 0x11bc406437b8636 0x95c13d837b0717 0xff212bc265062a 0x11d448d80d10da2) (w 0x4bc09883050042 0xb8408887d30192 0x140c1c9426583ba 0xd641ad880d05c6)) (q (w 0x94c088826508ea 0x94e12b824905c2 0x99635d878b0261 0x200c17d86dd1002) (w 0x2a4c2f983df1536 0xe7c3bf8479076a 0x77417082490636 0x9ee2e587fd0dee))) (q (q (w 0x249413d87e30725 0x9ee129825709ce 0x7bc110819f02a5 0x1d218ac1dd0192) (w 0x2034110811f0336 0xc5400580c7013a 0xdac09781310042 0x4443e982490636)) (q (w 0x4ba1bdc1dd05c2 0xd6418d83a3062e 0x1b6218bc2e10222 0x1f4c1bd8317101a) (w 0xc6c129827b0222 0x11ac129c25705c2 0xdec3e986d884f7 0xe2c13d83190222)))) (q (q (q (w 0xb8418d825704a6 0x1e0c18383f684a7 0x95e18d82491006 0x16e4404828d10f5) (w 0x4cc097803f076a 0x30418d833303ba 0x1ff42e5825705c2 0x94a12bc2530dee)) (q (w 0x2641fb427b8b72 0x9ec17080c1025e 0x1fc44cf427b84a6 0xc6c12482c70582) (w 0x43c5488130862f 0x248218cc1dd05c2 0x1f540998a8713c6 0xc643a5892b017a))) (q (q (w 0x32425e84c108e6 0xc5c17089470686 0x1fe218bc813101a 0xdee0ee82e1021e) (w 0x4bc04cc09901c9 0x9e41bd874b017a 0xe8c1b587f105da 0x251c18b886f106e)) (q (w 0xb8412981dd0492 0xe3c40688130636 0x32412b827b002e 0x2b605680e48193) (w 0x2f418a8319101d 0x324088871d025e 0x94c12b827b1026 0x77626180c985c2))))) (q (q (q (q (w 0x92626584c50d3d 0x1a4a129c8eb0ccd 0x1a7212bca2d083a 0x210a13dc4c5098e) (w 0x17c28f42e18192 0x14d44ff857885db 0x3241cd43158282 0xc66064888e862f)) (q (w 0x138a18dc0c90731 0x1bb4078437b8196 0x93c12883768717 0xe36064893686ef) (w 0x190c4bb89f90a3d 0x108c318438f8192 0x32451943938cbe 0xeb614f843a8733))) (q (q (w 0x61421c43b98532 0xfae0648828878b 0xfde51682570c75 0x151a259c2c9074d) (w 0x92435244bd9456 0x150c11387088983 0x18c415a86608987 0xd1e0648346856b)) (q (w 0xb82273c0c91481 0x4e400a42e18946 0x9ee13d84c08a07 0x13062a883ff0ae5) (w 0x1c322dcc17711b1 0x3241a245bd8da2 0x172e0cc8152868b 0x19d22f9c0c91485)))) (q (q (q (w 0x27da267c4cf1496 0x1e8432046a78192 0x190421186968dbb 0x190c21186988dd3) (w 0x324151839a8def 0xc321a4c0c90692 0x3241ce430d8192 0xe5e06483968737)) (q (w 0xc4a188c0c90621 0x32418743138192 0xd2e064834a861f 0xaaa154c0c90551) (w 0x32415342ab8192 0xab606482ac854f 0x22021cec0c9115d 0x32426f46ff8192))) (q (q (w 0x1c26064886289bf 0x21da3a3c0c91041 0x3242d447718192 0x1cde06487368b53) (w 0x21823a2c0c90e89 0x32455447798192 0x1ece064886c8f43 0x2421f7c0c907dd)) (q (w 0x3242b440918192 0x15a626486a28193 0xe943f3829f11a9 0x1ed6312867f074e) (w 0x1f2610582271269 0x11b434689f10f51 0x1ed4157863f0902 0x82c3e189348fab)))))))) (q (q (q (q (q (q (q (w 0x1f5402c806109be 0x12d43da82cd0a36 0x3dc2b547b58c7e 0xd9418c40b38166) (w 0xc6605a831081ef 0x1ed23eac28501ed 0x98418947b588d6 0x1f763818a508fb7)) (q (w 0xd543f1c2810551 0x71c01181788ff3 0x29e40b387f08ffb 0x82c24687dd0dda) (w 0x71a246c3c1091e 0x130213fc1c504fe 0x18bc321863105b2 0x29d426385ae891f))) (q (q (w 0x5e23eec20b0983 0x71c0e2802308da 0x201e26386a29003 0x4cc06580c709c9) (w 0x53c1d3480d924e 0xbdc04984d0901f 0x4bc07c84e48127 0x1a403284e485ef)) (q (w 0x204e157839689a3 0x2056353820d0d41 0x1fd440a82251529 0x18fc29f842b017e) (w 0x146c03781490b92 0x139205fca2b124e 0x22240ac0bd0172 0x4c400ec01d0246)))) (q (q (q (w 0x52428d84d109ca 0x205e05f88150a7e 0x122440983dd086d 0x13241c286a10d36) (w 0x24d43518a950416 0x17241188227044a 0x198a21bc63f00da 0xd7c351836106b2)) (q (w 0x179c0988975086e 0x27c062809b0ca6 0x52428d8817018e 0xe5405f88150a7e) (w 0x37e01e80de817f 0x146c40a80650262 0x15840a281470a7e 0x82449a40bf817e))) (q (q (w 0x204e2b08227086f 0x160c09f813b0a7e 0x4ec40940bf817e 0x2fc09785831027) (w 0x10ac1f586a2902f 0x1c40ba85c90c7e 0x3fc2728601153a 0x4cc01f80f901fa)) (q (w 0x83439c81dc9033 0x5d42e4842b072a 0x4240858601153a 0x146c04084d10c7e) (w 0x4cc40c8561028e 0x2fc40b88130b06 0x3e426881329027 0x146c2b08817825e))))) (q (q (q (q (w 0x4fc0a481450b06 0x2fe05f88130a7e 0x8c4409c4c703b9 0x49e093808e9033) (w 0x206240dc2cd01da 0x206c112869b152a 0x179c49a86a30306 0x172431f80c50856)) (q (w 0x316113806d09a2 0x139240cc4cb03b9 0x31409886c1003a 0x19c42c18a2b102e) (w 0x2a540ee401d817e 0xb340a783a4818b 0xe9413e8126902f 0x206434d4127927e))) (q (q (w 0x23e439948198d42 0x2441d78819152a 0x1074350869b0996 0x47c35582f90c7e) (w 0x19c44248a370fce 0x1a6c33f8625017e 0x1f943f38817024e 0x19fc424801d146e)) (q (w 0x7605f86710c4a 0x1ccc11283990c01 0x1a84216824906de 0xe9433f86250f56) (w 0x18fa093c0bf0ce2 0x49e0938249883a 0x13921d7c2751445 0x1bc038829d0ec2)))) (q (q (q (w 0xebc40687e50656 0x160c05f86710f92 0x14fc00e851b027a 0x189409386ab085a) (w 0x5ac3ca43af8cfe 0x1a8426580910bce 0x19c4406833100b2 0x14fc09e8583017e)) (q (w 0x146c1d785c9039e 0x3fc3a24761803a 0xc0c41d822511ea 0x1a8440583410996) (w 0x4f42c180bf0ce2 0x19fc31286ab0a7e 0x146c124812704ea 0x1a52124c761003a))) (q (q (w 0x89c36681a10806 0x258c42280fd0c02 0xcdc149829b053a 0x160c05f86710fce) (w 0x49c355853f027a 0x17240e7867f0c4a 0x49e00e851b075e 0x9240ba82250c01)) (q (w 0x10ac0ee4127824e 0x137a124c1750343 0x13140be824912ba 0x24d4351873309ca) (w 0x180407c80ff02ea 0x20ec112863f11ea 0x1e0c448880b0606 0x1a8411386250cfe)))))) (q (q (q (q (q (w 0x19c4093869b0f92 0x146c09e8583017e 0x18fa00ec53f003a 0xe7c0a742498342) (w 0x1894093869b003a 0x266200ec0bf0ce2 0x1ccc0ee41278502 0x1a8c263836f073f)) (q (w 0x18fc20e80bf0ce2 0x100e2388090875f 0xebc0ba86010142 0xe2c351869b098e) (w 0x189433f801d0746 0x180200ec0bf0ce2 0x7741d7c1750142 0x1074366c4710d2b))) (q (q (w 0xe8c1b587530c7e 0x50c28d8625023e 0x19fc29f801d0ac2 0x1a523a2c0bf0ce2) (w 0x1d4c3a286958122 0x18fc20e83a306d6 0x50c28d8625023e 0x19c429f801d0ac2)) (q (w 0x1cca3a2c67f017e 0xbe434a8a950f7a 0x47c3a286ab066e 0x2fc33886250cfe) (w 0x50c28d82bb0b06 0x107429f801d0ac2 0x15c04743378c7e 0x1f7c37c836d04fa)))) (q (q (q (w 0x19fc54a87330446 0x15840a1851b0c4a 0x7415d85830a7e 0x2fc33883a5074e) (w 0x1b3420e869484fb 0x18fc20e833704fa 0x3b213ec8070d46 0x1a6c076c2cd101e)) (q (w 0x15840a1851b04fa 0x19c4312853f003a 0x9242e4401d817e 0xe941d6883684fb) (w 0x19c4312867f074e 0x71a15dc01d017e 0x205413e833780de 0x4cc01b80e484fb))) (q (q (w 0x1a8426281ab04fa 0x8241d7820d086e 0x1a8c09c8583040a 0xdac18385610e66) (w 0x146c19c83a301e2 0x210415d82cd1006 0x2fc33886250cfe 0x10740ee40bf803a)) (q (w 0xe8a15dc63f04fb 0x43446440998132 0x88c54a82ba860f 0x83421b86a10996) (w 0x2fc34d801d01c2 0x2fe00589a8803b 0x194c190846d0d41 0x15a435a433988f2))))) (q (q (q (q (w 0x1b3602c82ac8d2b 0xa3a3a2c2af054d 0xdc23a9c113013e 0xa54146476183be) (w 0x1e560738218852b 0x8023e4c4b10555 0xe8a100c00d000e 0x1ff40e247df8fe2)) (q (w 0xd2e257834a8ffb 0xece22d85910765 0x214a2c8c11f0749 0x207a024c00b0092) (w 0x11bc306480d8962 0xc4c26b82ac902f 0x108433644d7816e 0x206e54c86909033))) (q (q (w 0x77240fc4c70c85 0x66c2db482194ba 0x10e40c287128b6f 0x77220ac223082a) (w 0x82c4a18655098a 0x10ac11187130406 0x105432585b70b76 0x195c32284950c5e)) (q (w 0x1056325860d0fe2 0x193420583290da9 0x194c23984ad0956 0x82c2988655088a) (w 0x1254389817b0412 0x88c3f886450cae 0xd7c30585970592 0xca6328864b0c1a)))) (q (q (q (w 0x82c3bd83df0ca9 0x195c26387130956 0xf5444387128817 0xf560cd81c511e2) (w 0x24236ac2090e79 0x195c1038655098a 0x3b43234207802e 0x154c1048531028a)) (q (w 0x183411182250e26 0x16640484207840e 0x5c0f98657098e 0x12223bdc2070ca2) (w 0x19141b284950816 0xca41d187bb063e 0x15c373808f013e 0x4c4097880500d2))) (q (q (w 0x194432a84cb0306 0x15d44058657040e 0x514323820b026e 0x82429882250aa6) (w 0x81e3bd82230e26 0x15c37380690111 0x202c103810d0212 0x51409b86470aea)) (q (w 0x8240c185530a62 0x88c389820b044a 0x81429842078ef6 0x80c51e85530286) (w 0x14c2102c2070a1a 0x154c38981430412 0x81400b82250446 0x269a102c2070a1a))))))) (q (q (q (q (q (q (w 0x29c2103c84101e2 0xf9c21e40838106 0x94413a80ac8653 0x14c601282668817) (w 0x254a3bdc2230e25 0x124c40948298926 0x20ee52f81dc9027 0x7ba421c49103b9)) (q (w 0xcf4259484b814a 0x107c4a181dc909b 0x214632b84c70b76 0x7e405787730165) (w 0x250c2eb84950c8a 0x5c1118a3f0cae 0xe74329485190a2 0x21440b7864d08e6))) (q (q (w 0x5c3bd820b0caa 0x16ec20f89430bae 0x106c0ee48518cae 0x218e050801690c3) (w 0x209c36b881104b5 0x1064409865690cb 0x2512409c8630c9e 0x19340fe87a90836)) (q (w 0x66c216844108e6 0x5c42888130446 0x7f44e8848290c7 0x218c111819b0ef6) (w 0x5c21688511026 0x5c393885083fb 0xfca409c1fd02d2 0x10640e281890f8e)))) (q (q (q (w 0x193c32b84090926 0x12040fe81691026 0x74405541fd90a2 0x14341ef84330ff6) (w 0x191423988650c9a 0xd7c1b2840d08c6 0x1c4425483690c8e 0x10240fe86551452)) (q (w 0x154c0bd84c70926 0x193c112877b0cae 0x18342cb86491026 0x2ae00b864b0c16) (w 0x7241ed82710a61 0x7461f381730652 0x215c0cd88f10e25 0x7f60558651002e))) (q (q (w 0x5c0fe8ab30ef5 0x11fa0fec0ab0ca2 0xaa21b4c1fd0902 0xabc140862f0242) (w 0x264421e8059080a 0x4863fe827f038e 0x484325819105d5 0x194400b83690caa)) (q (w 0x120a090c1fd0156 0xedc055865107aa 0x20ea090c0170242 0x16ec317842b1286) (w 0x82c3bd41218242 0x195c0fec4c50caa 0x1dea090c0170242 0x154a1b4c017030a))))) (q (q (q (q (w 0xabc18b8367044a 0x195c0fe8205087a 0xda400b80ab0ca2 0xb8c03087f887ab) (w 0xabc16384150c5e 0x1254322843d12ca 0x7f4325860d03ba 0x1434166843c83fb)) (q (w 0xf54323865703fa 0x5c05586510242 0x175c214823106d2 0x16da090c1211476) (w 0x19441b48a770c96 0x5c09085bb0156 0x21f40848072802f 0x1612039c1c7017e))) (q (q (w 0xe442b540ab8e6a 0x17a426285ea8243 0x5d405085ce83fb 0x178423685e885c7) (w 0xf560fe831a86d3 0x1afc445802709c5 0x1026264877887e7 0xf52206c4c90bd5)) (q (w 0xedc1ed43d58b32 0x27042f4441588e6 0x1c144b681308833 0x169c2ec44338d82) (w 0x4cc1ab843288c7 0x143617181dc8867 0x11b42f389b71139 0x109c2f085eb08e6)))) (q (q (q (w 0x17642a585d50a1a 0x1c14084810b1542 0x1436219807100de 0x7f4236830b05d5) (w 0x109c0ee430b8bbe 0xc2e185850c8a63 0x11cc2f3894b0bd5 0x175425185310bc2)) (q (w 0x14360fe85e905c6 0x14c42f084731039 0x1b641af85eb092e 0x174c2ef850d0bb2) (w 0x7f42f482e30baa 0x178c39184628a1b 0x7f428685cf1116 0x138c171854b0baa))) (q (q (w 0x1c14185812f0ba6 0x118e219807100de 0xc7c1d382af0555 0x178421382610622) (w 0x31c00b846308da 0x1642ea812f015e 0x10cc038806f0e0a 0x12442f5430b8616)) (q (w 0x118e174828e8867 0x1c64097807109c5 0x143607e88e31116 0x89c468820b0831) (w 0x5c47d8529015e 0x1c64382812f018e 0x266c2ec813100e2 0x10662ef85d30616)))))) (q (q (q (q (q (w 0x23d41d2829d0251 0x17840fe85308aa7 0x179c2cbc47308d6 0x266c55084190b4f) (w 0xb8c2ea85d30bbe 0x9841b444198616 0xda616c83131382 0x165e00b85970bce)) (q (w 0x4cc29480af0196 0x1c44a085d91542 0x175420c86e301fe 0x14a220cc30b05c6) (w 0x31c2ec86c90b2e 0x1c438280af11f6 0x143438c812f1336 0xb8c20c80fd11c6))) (q (q (w 0x17542e985df0616 0x17541b485288617 0x1066206839a86d3 0x22841f987530d89) (w 0x1c121f9c1110e3e 0x1be4099809b06ae 0x1062286c06d144e 0x176c2868505056e)) (q (w 0x1eba20cc5d50616 0x152c4a389410dd6 0x6d40a481470a52 0x1c122cbc30b0bb6) (w 0x251c4a086eb1216 0x165c20c88ed0a52 0x176c0da850d0a0a 0x1efc2a544198616)))) (q (q (q (w 0x4ba2cbc2d90dc6 0x25042cb871911f6 0x10642ec830b0bb6 0x4bc03885968b77) (w 0x16ec1b480af0266 0xc2c2ed84190bb2 0x222c39185d88833 0x1bac05784e306d2)) (q (w 0x239c0988719025e 0x10642e781b50ba6 0x2bc1b485d88b2f 0x165c038813307e6) (w 0x173c18484410ba6 0x250410d43698832 0x86e20c85cf06d2 0x173c08584e70bb1))) (q (q (w 0x250409988e70dd6 0x10340da86e50182 0x1784213830b0bb6 0xda62ea801708f2) (w 0xadc2ec850d0a09 0x5141ea839b06c6 0x14a4476840d0baa 0xda618585db06d2)) (q (w 0x4c409780c70dd5 0x1b8c1b4854a87ab 0x86c00b81b507aa 0xf56038890486d3) (w 0x86e10d801706d2 0x11d423587070621 0x11cc2f082610616 0x86c3d685d50bce))))) (q (q (q (q (w 0x6d4469813286d3 0xda4057830b0bb6 0xda4057808087e7 0x152c03886e28833) (w 0xe6c0a3812f0266 0x2bc1f984190a0a 0x11d4235870706d2 0x176c206821b0bce)) (q (w 0xb1c3f8421b8616 0xda6524894c8617 0xc1a1f9c4b50805 0x1bbc0ee440383de) (w 0x139e18283588833 0x2182229c46b08a6 0xc9418c450d898e 0x165e190831a8633))) (q (q (w 0x772189c0b70625 0x1ed435045bb8d6e 0x175e26384c50d36 0x15a306c233137d) (w 0xee046808f0076 0x23635f83d90905 0x51444189470a85 0x190a317c6750aca)) (q (w 0x1aac0a7464593e2 0x19ac09f8538829f 0x13f433a46478afa 0x13f62bc86710c66) (w 0x192618d8959061d 0x192e2a184910a7d 0xf96078884907c9 0x19362988741061d)))) (q (q (q (w 0x15e232aca010cdd 0x70c33746c59246 0x13c01c41c3857e 0x66c200404f8006) (w 0x2a2433b81dc857f 0x17ec24b86908dc7 0x128e25186588e27 0x23c41ed83f90829)) (q (w 0x105645c817307ce 0x74e26a84e103a5 0x1356095860d03b9 0x287a270c1f30141) (w 0xfcc171473583e6 0x207c31e47358e6a 0x1d4e26285ae8e83 0x175c351422d845a))) (q (q (w 0x1de626286408baf 0x195a3a9c7531165 0xb144b2477b940e 0x44c08a84e4858b) (w 0x12dc13084d68f5b 0x1efe236869689af 0x1a5a1a6c34d0639 0x20fc18747c788de)) (q (w 0xf0c0d747f98c9e 0x204e23b88b0835f 0x151a40ec46b1161 0x207e4a3892b0df2) (w 0x20ee2a384930de5 0x2fa41fc10d11c9 0x64c19b40bf801e 0xcde3e9899a8327))))))))) (q (q (q (q (q (q (q (q (w 0x53a231c00b08c5 0x584027414f8782 0x8be1178734809f 0x283a39ac235037d) (w 0x10a43e24851893a 0x8ce11981f88f8b 0x80211ac2350d5d 0x11c024420182ce)) (q (w 0x9e613c840a8093 0x6b2201c00b0805 0x12c41a441ad82c2 0x102e3ee827a8693) (w 0x24ea357c2310f89 0x11d400b47c58336 0xdac27483b28fbb 0xc7c0c683a3069e))) (q (q (w 0x44c41d80091162 0xc2454486c9022a 0x1174243434f8d4a 0xd3c18782d50766) (w 0x2445884af0d4a 0x2dc08a81131076 0x11ac3648a890612 0x824003434f9162)) (q (w 0x1da422e83b290c3 0x21843fc853b05aa 0x2445884af0446 0x1a5c33d80b70612) (w 0x20ec1a78493103a 0x2a2436481150226 0x117652385e2869f 0x1b2445884e70765)))) (q (q (q (w 0x21ac2a143b38c5a 0x1a941d982d50e16 0x11741a783091512 0xece458846b1026) (w 0x18ea22dc45308b5 0x98418944e78fb6 0x116c16a84e68ff3 0x1b2445885010d12)) (q (w 0xd3c1d98493016e 0x1efa1a7c81308ba 0x11cc1a743b38642 0x12bc243434f9162) (w 0x22c41a787dc89cf 0x2f44a8434f9026 0x84391883a8f7f 0x1b240888131025e))) (q (q (w 0x1df41a78a8f1512 0xd3c54781110442 0x151a1a7ca890d92 0x1df60848725093e) (w 0x1f7630d84a10bd9 0x1846308849f0c39 0x176a409c7f90c81 0x6fa431c5e5113e)) (q (w 0x44436c486d80c2 0x1a943bd85428db3 0xb8616c82e08ef7 0x21de33284c50ccd) (w 0x220628f84c50a39 0x10fe0d881b3087d 0x1812447c1b30875 0xf8244ec603098a))))) (q (q (q (q (w 0x13142b143e18406 0x94e43b80ef04a6 0xf8404882030459 0x246238809104f6) (w 0x157a101c2ed0b0d 0x280a176c565098e 0x125c2fb43e180c2 0xcd429a48af8cea)) (q (w 0x3ac1a44335954a 0x1e2c27b4349896e 0x824323478b8396 0x232624a85ea8c8f) (w 0x8ca469c1950ff9 0x245c33348d58162 0x238e13882d091b3 0x1904339889f0d39))) (q (q (w 0x1bbe04886ee91cb 0x15dc2c384950831 0x239e50a85788833 0x19d2475c3610c85) (w 0x1e02476c659092a 0x1e0640d816f1192 0x23262bb84950b0d 0x1a3a475c8eb0c61)) (q (w 0xff2478c641084e 0x1cca1fec11303d2 0x24741ae490b88ea 0x5241cd435b86b6) (w 0xe662128398922f 0x15f248ec9b50d45 0x1892490c5e1016e 0x17aa491c5ef093a)))) (q (q (q (w 0x24400b48cb9196 0x150c24b852a924b 0x24de54585f0924f 0x24ee31684970bdd) (w 0x147a14bc4b7052d 0x15924a1c507092e 0x29824a2c54d092e 0x11ac54a494b82be)) (q (w 0x23344c4892092a7 0xc343cc830f061a 0x1e66083899a861b 0x23362bc82251549) (w 0xd7c1b288650aed 0x20a439085830e22 0x161c2b8857b0afe 0x1b0c4a647118b02))) (q (q (w 0x5f40c2852d0e22 0x88c2a288b70416 0x233410881b5044a 0x1eac16483e48d87) (w 0x1c4645881dc87cb 0x27123d5c2091379 0x21343cd482986be 0x1eae3d586c28f37)) (q (w 0x28d2432c9bf0a61 0x212642487eb0fca 0x2712466c7b50155 0x11cc2c1835f08da) (w 0x20a42c349218b0e 0x82445b48298b06 0x26fc286858092b3 0x24842be8587110a)))))) (q (q (q (q (q (w 0x15b4111898c8a1b 0x11bc2ba82d90e12 0x15143f8857706be 0x160c2bd857101e2) (w 0x1cfc0ee45759052 0x11044668885137e 0x14342bbc9210aea 0x15ee213852e8a1b)) (q (w 0x15c4281c50309dd 0x1c26004800f0026 0x17d407589fd0a99 0xd401d40eb93ce) (w 0xee21189da806b 0x1012414c0910141 0x22160cd82450482 0x1012049c26f0125))) (q (q (w 0x10a4358426f876a 0x248607883a4919b 0x28844a080b91131 0xe7244cc081144e) (w 0x1b44445495d8856 0x25b642687f092cb 0x25de22f81df0899 0x1a9a3e6c0710f99)) (q (w 0xadc48b4981892a 0x3fc50987ae922f 0x266619087469313 0x19c24d4c2f901c9) (w 0xbf44d446958d2a 0x128e25185f685fb 0x26a629984950a85 0x1f4c1ae809f02a5)))) (q (q (q (w 0x26de2648698936b 0x23f23efc84d0fbd 0x11e42ad484d8642 0x26fe20e8550937b) (w 0x158c24884cb03ba 0x24240a480149387 0xe9a00ac0c70196 0x19402749098662)) (q (w 0x27561138010809f 0x1fd23e8c2af0fa1 0x89c2fc47f58122 0x1b449e81c893c7) (w 0x8ba49ec0050122 0x3842958961016a 0x11cc2fd8475002e 0x5d404885cf08d6))) (q (q (w 0x5c2e0852a845f 0x8bc30080cd01c2 0x20a40ba86ef0122 0x2002066c1750c06) (w 0x24410584510356 0x11bc00b40e18fea 0x33607080cc845f 0x332016c02d00b5)) (q (w 0x24a202dc0910142 0x61439640e18446 0x38607083c10446 0x17062ed87630a69) (w 0x78e0f184db05bd 0x129418d42df812a 0x129600e85690d46 0xc2e3c1830b0fd5))))) (q (q (q (q (w 0x192c35983270949 0xc2c33888c50412 0x2a5439986250cfe 0xed445583090f52) (w 0x1392252c8b10e66 0x4cc09880cb021a 0x1bbe0c28a7689b7 0x73c474869b118a)) (q (w 0x179c357816b0312 0x1c42e480590122 0x4342728797076a 0x146c184812f0222) (w 0x5ae3bf84db09a2 0x1adc268c5d703b9 0x8427284031162 0xebc3bf84db02d6))) (q (q (w 0x25bc272416b8122 0x23121d7c6fd1456 0x287424184db93a2 0x5d441486008fd7) (w 0x1c403784e48feb 0x24a604885e69157 0x2440f7809d0f1d 0x279e3fa81dc8f1f)) (q (w 0x179a4fbc4a503b9 0x10da4fcc09110ea 0x27e429f84378446 0x1e3e3c7858303aa) (w 0x1e5a4fcc3210811 0x1fd432989f70852 0x27f63fa81f893ef 0x1da404a82f303c5)))) (q (q (q (w 0x21d423c865310d6 0x5bc346846d0d42 0x774399834313fa 0x2442f387f50162) (w 0xd204ac41f0a7e 0xdac0108075023e 0x1b640978131118a 0x8943b383070222)) (q (w 0x189433f88b10e66 0x5ac405878f0122 0x107c3fa81dd086e 0x10dc2e480950b06) (w 0x158420486a2812b 0x2543388327044a 0x25621b853f0d42 0x1a6c04a820b1189))) (q (q (w 0x25600e869b100e 0x1a8a0b5c73313cd 0x175c4f341e386ce 0x1fd4399824885e7) (w 0x12940d042498b92 0x12963fa89750ca6 0xc6a3c7c3fb1171 0x25433884a503c6)) (q (w 0x78e2e48437003a 0x2234462836d0069 0x78c1668223074a 0x25431282250ac2) (w 0xb1446244a58492 0x19fc312836d012a 0x118416f480786d6 0x1da4435837105bf))))))) (q (q (q (q (q (q (w 0x1a8c346846d0d42 0x160c0d089f709ae 0x189433f88070db2 0x14fc04885e70fea) (w 0x10dc1248343012a 0x172431f84a512c6 0x2540f1863e812b 0x19c204ac2250ac2)) (q (w 0x2540f1c5690bae 0x9263fa81a0812b 0x172221bc4790d19 0x25454a85690492) (w 0x3163fa80c48493 0x118642087f1134d 0x1342093c1270551 0x9243388a950856))) (q (q (w 0x2563fa85c9012a 0x29441b681cd0fe1 0x9262b489e6839b 0x8ca04ac0950c7d) (w 0x203c1d244a582de 0x135e3f1835c89a3 0x25044d9881505ed 0x72404a42f7812a)) (q (w 0x172604a8071004e 0x18fc48b8a270a35 0x424063865312ea 0x205429f85c909ca) (w 0x17262b48395012a 0x17262e4874d0129 0x664005809110a5 0xd2431f47e3812a)))) (q (q (q (w 0x198c2b081dd06c6 0x1f8c3d681030e66 0x160c2b4801d0fea 0x16ea081c0030b92) (w 0xd2645885690fea 0xd8e01380210d7d 0x1394271809b1115 0x40c1a483630b93)) (q (w 0x1722081c0950c4a 0xd2604a83630c4a 0x23435d43638fc6 0x2541a48363007e) (w 0x19c417986b7011b 0x23604688b10206 0x312081c8b113cd 0x14c431f40c5811a))) (q (q (w 0x194c0f187f5086e 0x78c4f342f3952a 0xd8e0cd86b68693 0x119221bc3d910ad) (w 0xbd419383bb02b2 0x12ac25682b30562 0x5661b383170812 0x194a158ca650d45)) (q (w 0xace17b8975075e 0x2a5417ac7eb0129 0x10f415784d6875f 0x16411081811096) (w 0x66c39e87271392 0x189433f8a9509ee 0x24404a88b10e66 0x22c41d782490c7e))))) (q (q (q (q (w 0x1d8c17941818492 0x2aaa124c1690fea 0x7418d83170566 0x194a159c569072a) (w 0x139416a82e70df6 0xd84331810506b2 0x1adc29f82b306be 0x742082c6a30302)) (q (w 0x109c48c42b387f2 0x1daa173c1810c7e 0x1cac06482891152 0x3bc331846d08f2) (w 0x7240c4806d0562 0xe5400e8095038a 0x109c34686b70ad2 0xb9c2f381050ac2))) (q (q (w 0x60431f841d0d36 0x179c108853f0492 0xd5c4a840ef85ce 0x1582077c09501de) (w 0x21f407c86a302b2 0x3bc07382b10312 0x7404a86250c46 0x108c29f84b70ad2)) (q (w 0x3be0c0863f083a 0x1b40388073025d 0x180404684f70336 0x25431286b701de) (w 0x10dc0e240738302 0x236046812e81df 0x234084836310f9 0x2360c080950c4a)))) (q (q (q (w 0x21f4085891d062d 0x20455582b10312 0x189407380bf102a 0xbdc2b4801d012a) (w 0x236046860100e6 0x2540e3871b1155 0x67440a812e820b 0x2340398095020a)) (q (w 0x18fa039c1810d6e 0x604346808d884e 0x1a5415285a4820b 0x11ec19c87970bce) (w 0x1cc2c18395003a 0x60431f8105078e 0x1ce1e38796803b 0x1fd435084cb0575))) (q (q (w 0xbd454a869b08da 0x56626d8094820b 0x6064a682b31171 0x1cc1848227126a) (w 0x8a2039c105012a 0x3ba039c07302b2 0x25403980ef832a 0x53c1c54073820a)) (q (w 0x1fd40f185ba820b 0x40a039c0731162 0x40e00e86710bae 0x1e941a888a31405) (w 0x1a34350816b10f6 0xb1c34d80730906 0x78c164851b0c7e 0x56600e86711022)))))) (q (q (q (q (q (w 0x21ec0628351025d 0x33a0cec0730906 0xf7c0ce8431080e 0x1cc241868d02b2) (w 0xb1c34d82af049e 0x74338881103c6 0x5ae0f1816a82b3 0x21ec062834d08fd)) (q (w 0x1cc241848102d6 0x19c4163827104ea 0x1e92062c1e3003a 0x1a6c039868d1406) (w 0x160c02f80c50d42 0x18fc163881102b2 0x7433882c90a36 0x1bb2062c10303e6))) (q (q (w 0x56600e86710eae 0x1a841d3831f11f9 0x3140ac869b0da6 0x19c4312867f049e) (w 0x316039868d003a 0x1fc41d7878308fd 0x19fc24083490e66 0x1cc00e86710c4a)) (q (w 0x566062810303e6 0x18fc1d082610e89 0x1ea402682810fce 0x254c3f8819b08d2) (w 0x1a34312867f0e66 0x25408180730906 0x19c40ac86a1018a 0x1a340468349003a)))) (q (q (q (w 0x111200ec92900e6 0x11d400e4073823a 0x5d4414852a811b 0x11d432581dc812b) (w 0x2542a08543098a 0x11e423785390af6 0x31623c8538812b 0x40e293842b0a5d)) (q (w 0x4cc04d83570a49 0x40c4d98a2700da 0x476239801c8207 0x56607d80f902a5) (w 0x28ac37e896f0a49 0x676235801c82d7 0x11e40f1c57b0a71 0x249c04889d303ba))) (q (q (w 0x14d42a184c9044a 0x1bf436585248493 0x92455289fb0df2 0x13341cc42498a6a) (w 0x71c2a0853b0a4e 0x14d41da846f0d76 0x4c4086852b008a 0x13242a1427180ca)) (q (w 0x43454f827084eb 0x1bf429280650262 0x149c0d0852e84e3 0x31c54f813300da) (w 0x274c55282710efe 0x92429a82750122 0x141402f85d484e3 0x9d648f85c080bf))))) (q (q (q (q (w 0xac629e80b50bc9 0xf6c1ee831b12e1 0x1694119825d02d2 0x2d400b42b3866a) (w 0x1a240b7846f0e1e 0x77c106846d0a76 0x19b404885e30f6a 0x2ada15dc693136e)) (q (w 0x17f415d87b9098a 0x88c4ed42e7836a 0x1a6426286970416 0x131c34c42e785ce) (w 0x132455b42e785ce 0xbce173818f0bee 0x4c448d802100e9 0x34217ac091025e))) (q (q (w 0xbd442c822b0136 0x1314314409b8122 0x58c116422b8c5a 0x200c1d6878285ef) (w 0x88c11582f70fca 0xc5e198832b04f6 0x9ec11187770459 0x2d43e08a048673)) (q (w 0x88c29b88d108da 0x82c19f8091096a 0x24418b80170672 0xd263bc8642862f) (w 0x28121a6c2230459 0xd4604888d109ea 0x11b44ef87b50446 0x88c1738777069a)))) (q (q (q (w 0x11bc1e2834c86af 0xd5c00b88090f26 0xc5e18b80910446 0x14621abc2230815) (w 0x17921b1c51f098e 0xe6604885eb098e 0x1d8a18bc31706ad 0x14aa1abc16f096a)) (q (w 0x17ec44e8357041a 0x2274236822f031e 0x63c048831713ea 0x13242d7418f85ce) (w 0xb9e105822f8cd2 0x63c17987390446 0x18b42638620831f 0x161c263858085e7))) (q (q (w 0xd5e0588094862f 0xe8633584c90d21 0xeb62a184c50a81 0x8ba1d7c40d0bb5) (w 0x2441d7422f8446 0xeee2638542875f 0x1a2a1e2c99d0d3d 0x7f2206c691098e)) (q (w 0x132430241fd8122 0x264439c44318bee 0x11962578a62886f 0xebc39c818f033a) (w 0x8be21b822f0862 0x8b221bc763002d 0xf1c104820d04b2 0x83c3b3877684b3)))))))) (q (q (q (q (q (q (q (w 0x1f542ea43c78122 0x23bc0e6854b0bb2 0x11942ef85d30bd6 0xf1c3da820b0576) (w 0x8bc216818f0122 0x5c40685f08577 0x24453b846f07ba 0xaec44e87b50bfa)) (q (w 0x277a12cc259045e 0x144c0b781bf00c2 0x12d4258820b11e6 0x63c12c82230122) (w 0x5bc436834884b3 0x12c412c81fd1102 0x1a3a12cc18f096a 0x2acc1e3c691098a))) (q (q (w 0x2812216c2230ea6 0x88c216820b08da 0x17ec53185e0885b 0x24425787b508da) (w 0x8bc12c842d031e 0x1184129821688cb 0x8ac04884af0f0e 0x89c1164469913a)) (q (w 0xf1c55983c108d2 0x63c12c842d08ca 0x82415d4259845e 0x10b611386db0b5e) (w 0xce60b083390451 0x119619c888f0459 0x834105843f0b5d 0x964166842d08ca)))) (q (q (q (w 0x242400b442d845e 0x1ed441a89df06a2 0xb34048822d13b6 0x6cc5184351845e) (w 0x8be117825906a2 0x966117820b0671 0x82c10482bb0c05 0x894117842d098a)) (q (w 0x110423f422f84b2 0x12c425783f484b3 0x1a6426386928577 0xd46237827a8673) (w 0x23641fac4c70cc1 0xeea142c339050a 0xe6404882b1016a 0xeee236840c8733))) (q (q (w 0x1a7c49885670bfd 0xa1c302442d8256 0x88c176842d098e 0x12bc10584c1044e) (w 0x8bc19c827b031e 0x8bc113840a850f 0x9ec42784ce885b 0x1fc404d443f845e)) (q (w 0x9ec0da83310676 0x26e11784cf05e6 0xd4400b89f10775 0xe9c157874100c2) (w 0xc5c04882230136 0x10b403d84cf050e 0x102c0b2827b041a 0x130203dc43f045e))))) (q (q (q (q (w 0x102a04dc16302ca 0x46c0984351845e 0x3dc33043bb8d82 0xaec217869f0bfe) (w 0xa141dd80590376 0x1f5c16487f10e82 0x88c10681b1009e 0xce40c784b506a2)) (q (w 0x26c1f282ed0586 0xc5c179807b06c6 0x8bc267827b050e 0x13e117827b0416) (w 0x91402781b50b89 0x59a03dc241001e 0x1ee03d820b0446 0x1d0207bc3f50ccd))) (q (q (w 0x24423780170fb6 0x7416c8399081a 0x11b4048846f002e 0x268207bc46b01ee) (w 0x63e1d18741063e 0xd8c15789e90e81 0xdb419d84b30da6 0x5c1cc818f0fe2)) (q (w 0x11b404d840d08de 0x26e03d809101ee 0x104c0d7800d11d1 0x12341058809019e) (w 0x1ed4220846d0906 0x33c24588a4819f 0x13c04d848d135a 0x76c507407b80f6)))) (q (q (q (w 0x27041ff85628137 0x72067c2d90ef6 0x97450540f79072 0x6be048820e831f) (w 0x49c39a41b180f6 0x13641e382af02de 0x22e4518843b0692 0x6c413d804f0962)) (q (w 0x49e03d81fd0156 0x2ac1e3816f11a9 0x6ee03d83ad03fa 0xef42b1804b00f9) (w 0xa4224886b0056 0x23841aa815d05aa 0x33c43b81150fe2 0x78444e82250442))) (q (q (w 0x12bc0ea81d903be 0x2c413d817b02c6 0x24400b83ad03fa 0x5c03c837107f2) (w 0x5b41ed84790756 0x97446a81690296 0xaa415582390502 0xf9c23982af003a)) (q (w 0x220403b81bb0652 0x9440da80910962 0x58c0938411058a 0x6c413d804f0456) (w 0x1ec1d681fd0156 0x2ac09e805d0692 0x9ec0768881075a 0x8a2014c07b0456)))))) (q (q (q (q (q (w 0x9bc08282950092 0x2443c1830b08ea 0x10da015c4d10582 0xeb40fe8091096a) (w 0x87430a404980f6 0xc1c3bf802b02ba 0x1243c181050452 0x58c0b0822b03aa)) (q (w 0x6c403d827b009e 0x7f425a81f50052 0x12d40fb402b80f6 0x1314340404983fa) (w 0x784024404b8d0a 0xd2c3e4825f0506 0xeb405a804b05b2 0x444114404983fa))) (q (q (w 0x39c024887701fe 0x6d4048801705ea 0x200c17882af02c2 0x13441a4806102c6) (w 0x6c407688810052 0x5b40a5822b04f6 0x5bc1e38473003a 0x11e403d81fd0056)) (q (w 0x7f4015816f078e 0x9ec4d3802980f6 0x1db400e402b8456 0x9dc078883904a6) (w 0x7f411584610056 0x22e41a6889d009e 0xbda015c02904f6 0x824116404982ca)))) (q (q (q (w 0x12401584130097 0xae13d8029009e 0x21041f68a790095 0xa413d82090056) (w 0xb9c014c029041a 0x12e25883ce8057 0x11ac21885950039 0xe840b7804b14b2)) (q (w 0x104c44383e307ba 0xa402783af0056 0xa439c8029099e 0xae1ab89f28053) (w 0xd2402c89f1078d 0x7241fc801703a2 0x25343c182af0872 0x13440c2817d1126))) (q (q (w 0x8ac0488787020a 0x9ec39c82090092 0x12e25a802909be 0x9ec02485b701c1) (w 0x12c25a802909be 0x1240d9822c8093 0x29e41eb88968097 0x9ec116804b0356)) (q (w 0x12425a802909be 0x24410588008093 0x12425a802909be 0x1240d582ea8097) (w 0xa426f83c10096 0x6ac2054029896a 0x1c62014c04b0052 0xa40ee4049821e))))) (q (q (q (q (w 0x13e01488208097 0x1cca030c3e10c85 0x1dbc339407788d6 0x7ec05b87a680f3) (w 0x18342c2822103aa 0x79c0b485e90e9a 0x2784459407b838a 0x18a4110807b0da2)) (q (w 0x1ec04881ee80f7 0x23c40ee407d800a 0x28403d82bd0052 0x1f603e84f903ca) (w 0x1ec03e83f31141 0x2ac399804a8157 0x16a2067c07b11e2 0x33c4c186971162))) (q (q (w 0x120c320807d0156 0x1ee110802900f6 0x141a786d11161 0xa42d4407d8016) (w 0x33e45d801c8157 0x137a093c0290ee1 0xa40d0414b9116 0x14ec249854282f7)) (q (w 0x190c249863a8343 0x6ee24986888363 0x6c60d8826112be 0x18120ecc6c30629) (w 0x9f2066c175019a 0xa426a41db8052 0x786014838c83bb 0x176a0f2c72f0039)))) (q (q (q (w 0x79e2ea85e5070a 0x7d62b880630c11 0x17ca0fec0291085 0x1b7424d422b8052) (w 0x8be172801c845b 0x72129c4770039 0x1b4400e425d8762 0x9de22083b684bf)) (q (w 0x7213dc4550039 0x11040f7427d88ae 0xa0e22082ee83df 0xc6a142c0290735) (w 0xa424342878052 0xaae0148488852b 0x7215dc0290909 0x116400e42bd85d2))) (q (q (w 0xb9601484348583 0x12a2173c029094d 0xa41cb42e98052 0x7b622081ec85db) (w 0x120a0f4c1e90039 0xa435a42ef8882 0xbce014876885e3 0x7217bc0290dfd)) (q (w 0x11044374307914e 0xc5e456801c8617 0x228218dc0291349 0x110442d43398882) (w 0x28e051801c8693 0x26ba1a5c44112f5 0x282400e434d8882 0xd5e460801c86a3))))))) (q (q (q (q (q (w 0xe0a1b1c9110039 0xa454143718052 0xe362208a948707 0xfba1cbc0290f41) (w 0x11043c443998052 0x32601480c88737 0x721d0c4410b59 0x56c00e43ad8dae)) (q (w 0xebe2de801c82b7 0x721d8c029118d 0x118c00e43b788a6 0xef601485308777) (w 0x165a1e0c4410805 0xa432443c78052 0xa4220864c879f 0xa422084fc87c7))) (q (q (w 0xfbe220885287cf 0x22c21f9c4410e65 0x110432543f58882 0xffe01486e287f3) (w 0xd6a201c45b0039 0xa4432435b8882 0xa4220839e8817 0x10362208574873f)) (q (w 0x72209c0290831 0x110449143fd87fa 0x764b2801c8833 0x1c42216c4411095) (w 0xaca217c4410052 0x110411640298052 0xace4b68a52845b 0x22140cd810910f9)))) (q (q (q (w 0x2744177801c8863 0x221411189010e9a 0xf0c2db44318862 0x10c61ea8431057e) (w 0x1aa4025443581c2 0x20ec1fb804a886f 0x4c403780a10efe 0x10d4218809107aa)) (q (w 0x108c02d804a886b 0x151c3be86f3087f 0xf54086874b0862 0x9aa218c4350212) (w 0x9ae18e826904e6 0x2372139c45f0575 0x109426f406f80de 0x16c26f42bb897e))) (q (q (w 0xd7c143405b8b9a 0x10d637e8a1a884b 0x11062ae813b0afd 0xb8c224c8db0095) (w 0xd7c22285ea88a7 0x115e0a2840888ab 0x141222cc4f30bc1 0x178222dc143104e)) (q (w 0x1be43824463877a 0x14144958465928e 0x5140a3856b0a52 0x7f42f544698276) (w 0x11ae46d81fd85c6 0x2112239c2e30095 0x23d212dc25b053a 0xcac181891b0106))))) (q (q (w 0x4c4097825b04aa 0x3fc1b78811074a 0x96e10588ee8107 0x5cc195c06d0391) (w 0x11de11388b488eb 0x23da23fcaa10095 0x120e2f587fb07be 0xf7c2f083070bc6)) (q (w 0x179419f85e91346 0x14a4157829b0526 0xe94448831f08d6 0x174c2ef880908b6) (w 0x14dc54b04aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123615100291544634567647238),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,64985629549024475609833505),(11,14362787926),(14,581890458266250536891381235826),(20,22655851422351906804547311509691537665932289892374),(21,83566574952471),(22,24181431194046605580967943),(23,3246811622151467221009),(26,524949448326766572244862992529),(27,114910240563337),(28,6198790635633893277830),(29,1053936882079883343),(36,120408268595339),(37,8188182590),(38,129207784546474),(39,131949583122479),(45,1425454),(47,819734300642762767),(48,4575301493668549353489),(51,129204361502859),(53,6457072074813548388382),(55,129204361617547),(57,4612231017206433161243),(59,16711893115),(60,1117015867520909405),(61,74961887160650264221007992),(62,1053948977983152251),(63,9135277352969270286453754396185645645999775006726),(64,96217938968721),(65,4624946528846954662411009099276440),(66,15704383535),(70,1761394),(72,183),(73,136128400686889749762659555718424179056646),(74,14429650968),(75,33248374904214966652682271),(76,8302007695911230292104),(77,549502380417654810),(80,12550848575),(81,9003029042994028437618),(85,67077390590014),(86,65289816381322892860866696),(89,963870386419859479),(93,68916704763853643288092819),(95,11745321099),(98,118207701368856),(100,8080583716078418067488),(102,1523775),(103,842266599142613106),(105,125356339462312),(110,66498926681891257304948876),(111,5719179796615808532619),(112,132506856153263),(117,8043618172539943247899),(118,132506252230801),(119,1085496718316134573),(120,8412728729037172129949),(123,71335294367430789385699442),(129,5866771764153749987352),(130,8892357587952935125149),(139,878304192523108507),(140,68916815340717699916611740),(142,1892466),(143,8412728724089973784721),(144,55011954359957520329916441),(147,68726859456574),(160,711652313672720417),(165,8670811985640677687342),(166,247607957310063223079140941863),(167,132505983983810),(168,873790146729820294),(169,873792345753075846),(170,873796743799586950),(171,124804368777350),(172,7158106903557298151558),(173,990912328974811250),(174,873791246241448070),(175,873793445264703622),(179,13087637672),(181,7932816110357723619352),(186,516155),(188,1035927981128999046),(189,67075511402543),(191,109962371203209),(192,8892389116448391684265),(195,1049453072588349580),(197,8892357580805304238225),(198,1008923972597653593),(199,7342299580731087904782),(201,96218878566539),(206,2039922),(208,128653062004760),(209,1053937981860438159),(210,1053944578930204810),(211,1053944579064422538),(214,6457139632106493821062),(215,16644374680),(216,1053968764896993351),(221,1053968765031506022),(222,4169243410226689130510),(225,131956428898385),(229,8670987648018593210506),(230,9187564041576979849410),(232,8892371099301103132841),(233,277328793864097632646026559522),(235,132506654941329),(236,67706745768919607565099038),(237,67077793243198),(238,67077591719967),(240,436899746691678225),(241,126454038650904),(242,1062978720179241074),(243,8855446061760861683766),(244,102816350888050),(245,102266796662930),(246,102266796662899),(247,100067571810419),(248,711654512695975969),(250,107212987293711),(254,100063276548150),(255,8855148809893817745441),(256,1026916933852004494),(257,711647914283884559),(258,14362001441),(259,8892357587951122882713),(265,131949650665584),(266,68917073743773313179074713),(267,67074169061402),(268,549471593488007194),(269,100067303481398),(277,126452024983599),(278,9150130059343278309454),(279,120410953375858),(281,30239120154646),(282,4058499894839557218321),(291,136347697217651),(292,8265127751547974066200),(297,1499250),(299,131957099716687),(300,1117019165787865203),(301,136901412757558),(302,129208120270962),(303,7158178972145177116786),(305,711654513233231905),(306,129207784169611),(307,117661167575174),(308,126457260597382),(309,72846267106951045275893894),(311,129207046324394),(312,67707778701016043375304728),(313,68727597850728),(314,569520124632472788443414904879),(315,15705333875),(316,7711644332107869896850),(317,15235440754),(318,15235178610),(319,1049465169229766826),(321,981901281160478835),(322,53332220182560),(323,53332488683552),(326,119860459298954),(327,1053962723422060682),(330,8121122904),(331,4538407992325849735185),(333,68010194844053312918437921),(339,495439944778072134),(340,495439944778072078),(341,8121024600),(342,495439394686681102),(344,8855256894083166822423),(345,8412728727937257513105),(346,1080983763846643793),(349,11677851755),(350,120410684416114),(351,1062978719843836079),(352,14161436786),(353,9187505493132220842129),(354,72846193360505497414287529),(357,941308952808382478),(365,6346382602622079156360),(367,309522188754937268244220370995),(368,4243165518152532975647),(369,12214329398),(370,508967238280806448),(371,563017031416119388),(372,68727664967788),(373,136904499912876),(374,53332488683600),(375,15436898419),(376,436897547735531551),(377,66528238821401),(378,7895990177304360976528),(379,63229301317694),(382,959382729375531144),(384,10671538315),(386,16645005533),(387,1062978720179503218),(389,8670983144970533838963),(390,8486322015905900060754),(391,48384350765078),(392,48384350666774),(393,391858252256043039),(394,1008893188151312417),(395,990912325082046578),(396,544983388365709337),(397,436899747497443360),(404,132506654998697),(405,96218408804497),(406,8412692696941886718105),(410,8264852999535111446559),(411,1026944424796725402),(412,6899902034917157068915),(418,549489738181656650),(419,549489738181656602),(420,121510196109427),(421,648584874647511056),(422,1080930438875078768),(423,15704932475),(424,837732206746263575),(427,1058472919582457970),(429,8080637785666051260531),(433,86869069914142),(436,788222851710148634),(440,9150287701273154871328),(443,123160135155913),(444,123160135155868),(445,7932973748439779303562),(448,4243188036150737166358),(449,9150666050926826913850),(450,549501283456376894),(451,3800466176182080233497),(452,517963990832963606),(453,72846193360510446021918877),(454,12483256435),(455,5313220800061794500655),(456,396364600662286361),(457,128657491091546),(459,594258372572307193384124743742),(460,37783212025555049519997010),(461,1008908579367706720),(462,563016481593212990),(463,119854485848126),(464,837756400364838942),(468,68917073743777711762456721),(470,1053963273782337650),(471,579414578187675272741955616882),(472,436896997979717657),(473,8634116616290619301975),(474,1859799),(475,134704872505458),(476,16175046861),(477,1053962719663906930),(478,67077122154558),(480,8670811987840037118067),(482,8854941590977798987805),(483,544988887400505376),(487,66194370657973198062354454),(488,3837386685927263756335),(490,118209245339783),(491,128108608217258),(496,4169428079254035619857),(497,4665493987573493269055468105875478),(498,9187505493130475708561),(499,1008893185667891247),(501,563017031013376062),(502,1117020816129196200),(503,6899902032168378056819),(505,14630740083),(506,15704481907),(507,16108044399),(508,83571139043352),(510,9003069574291767058546),(511,128658297012286),(513,8338914725095779025010),(516,563003285641101341),(517,711635818246692894),(518,8302030238648714027038),(519,4280162589091381600311),(521,981884784928997406),(522,1085494517078286505),(523,131957301805228),(524,107214866964595),(530,121502545149984),(534,116010692010099),(535,128650578870334),(536,118210050777247),(537,100063813460022),(538,67707778714529591104512096),(539,131956831371326),(543,68727664894031),(544,8633787881006215995425),(546,68727597850716),(548,977381182885314614),(550,4280162600086766542898),(551,4243192539750297198647),(552,837769597793140799),(553,119309226426422),(554,995395581328121910),(555,563003285641076761),(556,569507428439228404984684601398),(558,128655075270710),(560,8892357587952800907417),(561,8486321996114086576182),(562,66195403954900240715268150),(563,67707778714526292569571424),(564,8080493612746903134237),(565,119309226369078),(569,100063746310198),(570,1040427732532715665),(571,10537345078),(575,8043618185730996027446),(577,55010589418003952269131830),(583,8043744273329510309966),(593,1008926175781675104),(594,463901001343295510),(601,123709555286161),(604,7969961829221803409543),(606,70728027219216661935603818),(609,10537107480),(616,132506252345538),(617,75264524628598619060584605),(622,1035908187906162790),(623,11677450286),(624,12549873719),(625,873796744135131270),(627,67628086231128),(628,16645005524),(629,15052993570294320398402),(630,1080944184179867760),(631,702641815480746012),(632,131957100691567),(635,129205167054990),(636,1116972981198831736),(637,702614873418506265),(639,1080990366889271354),(640,15705358563),(641,47153494062834282639138847),(646,1013431425616298014),(649,94569275457552),(662,8892375581457636491430),(675,1053922586415644778),(676,3579064714900315496473),(681,68010194627865137105731722),(684,94569275555868),(699,8892344074953620176926),(708,2040035),(710,123709823754381),(711,837749804301860922),(712,8412728728488221622417),(716,16710811702),(717,981864992377716826),(718,4501523521823851372599),(719,123709689503900),(720,563003285842886688),(723,6715164344662280880182),(725,100063007653935),(727,11544100988),(729,8855279415932480438384),(731,129207918616751),(732,127005338247303),(735,680096875953184838),(737,8486484127351483146333),(738,8670987639222433071242),(739,129204361732262),(741,7158178969948368552070),(764,102266125484090),(776,128657491779707),(778,118208171556999),(791,8265127719112046247969),(802,558502984481898510),(803,8486511173142261317665),(810,8855446079355061403737),(813,119858311528538),(820,123156846411872),(827,15705358447),(830,1876080),(835,15436054639),(851,549505682375450686),(852,16108011631),(853,1026942225639678146),(854,131956831797359),(855,463901001343385614),(856,4058747620858488348719),(857,66528238903321),(860,15839617219),(861,129207784136843),(862,1058442130840871051),(863,1058448728514674830),(866,1008926173902381086),(867,128657491705979),(868,15705260155),(869,120410952949907),(870,644075225155715142),(871,66499000662499239999717418),(873,9187505493131415617730),(874,125356876357785),(876,68917073743779359821881503),(879,118208171548814),(880,118208171557017),(882,716157013415608374),(883,963850593868234838),(884,136355146301551),(885,55011991514685236757053486),(887,16175153321),(888,14631256187),(889,80273610948732),(890,1008886590141939808),(891,15704490095),(892,120407194738827),(893,436896998114123801),(894,118208171483271),(896,98416962257043),(897,14765744323),(898,819735405792378934),(899,9150593984536427307062),(900,878288799226003489),(901,12550611068),(902,8633918497494601515146),(905,126456320450662),(906,131951999442974),(907,990912324880752787),(908,96217939001483),(909,87421510426771),(910,102815008759955),(911,986391133402873998),(912,1116979576859156510),(913,128657558593683),(914,842260551895662682),(916,842269348257251467),(917,1117015867252736089),(918,125356071026856),(920,30239925461014),(923,4501523518525920698394),(925,16174940329),(926,125356876357800),(927,126454441304094),(929,128653464559646),(931,544988887132012576),(932,121510666248348),(933,80273610948686),(934,102816082550923),(935,4169459582458443063313),(936,1117025214578606248),(938,8486340030308973068315),(940,6715331000391569465398),(941,1053965469784858720),(942,123159933321309),(943,16108069073),(944,517961789863288863),(945,391847256132993049),(946,4464575989931483717654),(947,136351657074840),(949,1085497267602423952),(950,63225878470682),(953,120409073901718),(954,65893172346843405939556384),(959,118210050646163),(960,8486484158688973414439),(961,8892357587952868188354),(962,4612231017211802509404),(963,1116994974384357528),(965,1058470171877269679),(966,279253416822431769),(967,8892389116447653453993),(968,63225878470678),(970,698125016411553834),(972,8412728727937257791645),(973,68917073739269712880279697),(974,7896026202252887867535),(975,680106771759169623),(977,136347294523470),(981,6899870500373311791134),(983,120407194837134),(984,1080966173405634672),(985,14361845782),(987,91819892392071),(989,990912328639144083),(990,990912328639144095),(991,788217356300263559),(993,11745468558),(994,1058470169796796589),(995,128657289838698),(997,8560329705973257412745),(998,127005338361991),(999,986391134678106271),(1000,132498466873425),(1001,14698438810),(1004,711654511353274393),(1006,128655343706179),(1007,68917073739274110926790801),(1008,1058469622188753101),(1010,8412728726839155589314),(1012,4612235524110098907218),(1014,120410617782426),(1015,544997684231807001),(1016,8412728729038447247554),(1017,995415378645057723),(1019,436896997308817433),(1020,3800421137437027655711),(1022,1035927981598785704),(1023,936836143399403659),(1025,8892357587952331268290),(1026,87421510361227),(1028,15101264077),(1029,1117016417008984216),(1032,15101296841),(1033,74957828498603295002517535),(1035,16711704662),(1036,1053965465556934752),(1037,126458467934310),(1038,16712024187),(1039,8634062602235907547242),(1041,950327147246575638),(1042,131953610055734),(1043,123709823754385),(1044,1531967),(1045,8634067138824709439682),(1046,8670992143371883397274),(1047,71032767710572707816292511),(1048,508960090381475872),(1049,563012083009732682),(1051,8412728726838417309849),(1053,1053922586415644795),(1054,9150593984536695742522),(1055,842260551895662620),(1056,132506252288153),(1058,66498742214450520209424524),(1059,96218610016391),(1060,8412728725738234290321),(1062,544997684231807063),(1064,63225878429722),(1066,1053965470590263392),(1068,981886983818403975),(1070,1117019159747502185),(1071,684613669787197518),(1072,125355869544583),(1073,72543814137926288356589600),(1075,120960977551443),(1076,123159598211216),(1077,544983389170819097),(1080,544997684231815238),(1081,129207784521837),(1082,30239925461017),(1084,4612185971318447603792),(1085,1080993118353596618),(1087,111612175433867),(1089,1008893188419584033),(1090,129205704024239),(1092,986403780672577675),(1093,1058448728716075162),(1094,15101239504),(1097,128655344132265),(1098,9150404799260976144438),(1100,873794545648869521),(1101,8855495607955443761286),(1103,508960090113040416),(1111,123157785567328),(1113,136351992578168),(1114,11543978038),(1115,94569275572254),(1116,132506990731433),(1118,47832447107103),(1119,4243161012903637934105),(1121,517946396431925270),(1124,119857371635742),(1125,102266796204086),(1126,463924642386993199),(1127,986403780672577695),(1128,100067102228534),(1129,8671005642625088069800),(1130,30239120154649),(1131,126456051916854),(1133,119309226336310),(1135,819750797277257782),(1137,1008921229187932304),(1138,9150666047623862616096),(1139,1008893184392421391),(1140,1058470171877130378),(1141,119853277749326),(1142,123159933050976),(1143,100066833702966),(1144,136354877866095),(1146,66498447057536491931697290),(1147,100063209373750),(1148,990912328639144093),(1149,716156463526002742),(1150,66528037625944),(1151,563016481593106457),(1153,131955691233424),(1154,118208171458695),(1155,131957301944492),(1157,14631493755),(1158,8855274904080005603375),(1159,129204025663563),(1161,131957167767722),(1162,986404327542382734),(1165,963870386017198219),(1168,8412728721890346549405),(1170,1753174),(1171,102264782938136),(1173,87421443252359),(1174,102815008792726),(1175,837756402579128347),(1177,1085496717980573866),(1179,12483256398),(1180,9150620988537374965814),(1181,13087752315),(1182,1035924132234158225),(1183,9150598488137800417432),(1184,96217938993287),(1185,102264246067216),(1186,102265051373596),(1187,120407194804371),(1188,8634085150470546735193),(1189,58639765196789945935642747),(1190,11745444009),(1191,102265185591326),(1193,16711630971),(1194,8264857502583775559738),(1195,563016481593057309),(1196,94568604442654),(1197,1117025214511497389),(1198,4612231017209520439343),(1199,126452159406151),(1200,9150422813659485626426),(1203,788217355763310608),(1204,4746445367458847277376869625634908),(1205,1035927981598785695),(1207,118208171581587),(1209,8634062633022300250250),(1211,309521584070639497802768932919),(1212,123152752181295),(1214,125355869667495),(1215,8043618165941666365563),(1216,4612231014461949567038),(1217,1058470171944280203),(1218,92369581219870),(1219,1013429777423040668),(1220,120407194837127),(1221,1035930177131700295),(1222,136900741677086),(1223,127004197142558),(1224,136905372811433),(1225,3800466176732373311510),(1226,1008921775722152029),(1227,1080963972637270070),(1228,544988887064903712),(1229,8412728727937257545882),(1231,8412728728487684751513),(1232,463919145969901590),(1235,8892357587952868016281),(1236,119856968982552),(1237,130305752514731),(1240,1080983769819603056),(1241,96217939026059),(1242,66196141878706934784278662),(1244,9150548930945954291766),(1245,1058466323049701515),(1246,118207969804316),(1247,85769491177500),(1249,74959156763271189135605788),(1250,9150296698028257148958),(1251,123157852962846),(1252,8080547705428576125083),(1253,128652525133840),(1254,136351925100664),(1255,1040418383730794526),(1256,1058472918575866025),(1258,125355601141907),(1259,83570467921944),(1260,8043618171438351753274),(1261,128654404550762),(1262,125355869692072),(1263,11544100942),(1265,102265856958522),(1266,128658296397871),(1269,9150427321111833264248),(1270,132502695247918),(1271,11744403495),(1272,463918595744325646),(1276,4612231007314452414493),(1277,702645114417979425),(1282,126455381295206),(1286,6862625694617493258272),(1288,3800421126440300699673),(1291,355810761995763743),(1292,4464630033127280664598),(1294,1080993118353318063),(1296,96218677239953),(1297,74962256266689966742110352),(1298,87421711753363),(1299,96217939001489),(1303,8412728721890614984857),(1307,8412728726287990104209),(1308,8412728714190879137937),(1314,15435948079),(1318,126458870489184),(1319,752184154858643506),(1320,9187564041576979857602),(1321,8412728728487013326993),(1322,117661771554950),(1323,126456320352314),(1324,1085496717980688557),(1325,517946396431867933),(1326,16107036719),(1328,102266125484155),(1331,131953878589552),(1332,131957099815024),(1333,995412625906122888),(1335,131956026073200),(1337,117655999504470),(1338,131952939434096),(1340,16175136941),(1341,6862891410292029530143),(1342,126458467835994),(1343,36573806509518714615291935),(1346,1053944577990287390),(1348,15704998011),(1350,1053944579600900150),(1351,128653464657950),(1355,119856432111632),(1362,711654513232846881),(1370,3800425643785433899033),(1372,94569275285619),(1373,563016481593106461),(1376,990912328974688403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576342 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8c19fc1270bd5 0x10ec46f85e488b7 0x14c04581b300da 0x11942ec845b116a) (w 0x141409d856b1256 0x176c0a28529028e 0x79a029c54b0536 0x176424a80530316)) (q (w 0x14142b5892b08ca 0x5140a3813b0a52 0x177c12a829b0bb6 0x152c2f582e30ba6) (w 0x28842d585b080a7 0xb8c45a81ab0096 0x24ac23285d9092a 0x49c2ec408b8bd6))) (q (q (w 0xb8c3c387bd0317 0x164446d82f90bd6 0x174c2ef82c30746 0x22c29481450bb6) (w 0x267c2ed408b8a96 0x14140a181470a52 0x152c2e985df0116 0x294c282405380a6)) (q (w 0x4ec09c85290bb6 0x177c029856b026e 0xde2029c54b0ba6 0x152c02985db08d2) (w 0xb340ed85e48117 0x12541718a2f03b7 0x177c2e982b30bb2 0x23a0f3c5d50bd6)))) (q (q (q (w 0xa64150880901c6 0x38e045805303ce 0x11ac046819d1015 0x79e071808b1012) (w 0x176420e82f70339 0xb343f885d50bca 0x174c2ef86d30592 0x79c045805305c6)) (q (w 0x12540ed888c84ab 0x17ac17185d906fa 0x17540f3808b00a6 0xdac164803483b7) (w 0x83c0ed80358fe2 0x174c2ef82550ece 0x79c071808b00a6 0x178c1ab895a81c7))) (q (q (w 0x1754215843f05ee 0x22d40e385b105a6 0x1d6410682e30532 0x176402380450bd6) (w 0x4cc47d810f0e92 0x38c28281430a52 0x1162a580530262 0x10fc2f080f70bc5)) (q (w 0xa7c23585d5077a 0x43c0228a2f074e 0x4cc09888fb0eb2 0x17ac17185d30bbe) (w 0x38c28281430a52 0x1162a580530116 0xe9c1b688db0315 0xb8c2e985df145e))))) (q (q (q (q (w 0x14140a185290bd6 0x152c029808b01c6 0x1bac0bd85d4808f 0x261c53580b9017a) (w 0x17ac1718343092a 0x1aac0228209006e 0x14a42ef85d3008e 0x22c07185050286)) (q (w 0x178207bc54b00a6 0x120c4f885e3060e 0x9e447d84450086 0x251c2ea85e50ebe) (w 0x3dc2ec87f108c2 0x17a41af85eb002e 0x22c1578059041a 0x174c0298047008a))) (q (q (w 0x14140a185290bbe 0x1b9207bc54b01c6 0x3dc18480c10132 0x11c3558209006e) (w 0x14140a18529008a 0x14c2e985df01c6 0x49a01bc08b0a96 0x17542f285d9083a)) (q (w 0x1aac16687df008b 0x17ac17185d30bbe 0x4dc29481390a0a 0x22c02983a7008f) (w 0x112401b856b0a96 0x11c3cd85d9092a 0x4e428285df00a6 0xdc2b581370a52)))) (q (q (q (w 0x17ac04585d30a96 0x4941d4403785c6 0x11dc01b40478152 0x144043821480a7) (w 0x392019c03301e2 0x11e0288837008e 0x1462e985df1241 0x232c24a87990bb1)) (q (w 0x17ac2e985df08a6 0x47449c4087806e 0x26624a84528117 0x111404689b90115) (w 0x14c2f583a306be 0xe8a045c0870bd2 0xdc2e985df0716 0x22c12d80368153))) (q (q (w 0x21e04380a90bca 0x11ca045c41f0095 0xdc11280a99196 0x38c21388f681c7) (w 0x86c26f40e38baa 0x1754071839d0856 0x4fc2b5825b0bd2 0x17ac17180870bb6)) (q (w 0xde0298529006e 0x1762029c0ff1335 0x236c17188f9067e 0x28dc08f82f90d56) (w 0x118a043c5df0ba6 0x38e465811d05c6 0x28dc04385d508d6 0x17aa043c5df0ba6)))))) (q (q (q (q (q (w 0xdbc04cc5d90132 0x174c51b8087074a 0x12541de40878bbe 0x3962ec82e30bd6) (w 0x23da07bc121002d 0xc7c00b80f704c2 0xa240ad40f788d6 0x174c2ef80f70fca)) (q (w 0x2a3402540f788d6 0xdbc46d822f11f2 0xb54415411f88d6 0x5c1a0886b049e) (w 0x174c07b83ad023e 0xdbc2ea85e90a52 0x20c171856b08d6 0x2662e985df0132))) (q (q (w 0xdbc1b988030089 0x177c1d183a70bd6 0x11fa022c2e30ba6 0xa7402980dd01fa) (w 0x20dc19e837500a2 0x177c02288db0132 0x674022c2e30ba6 0x17841f085b080a3)) (q (w 0x11b410d85d50bca 0x11ac1d184d30b32 0x21c282804500a2 0x1752022c5d30bbe) (w 0xb8c2f08433077a 0xe8a029c47900a3 0x26e445f408788d6 0x21c1b7846d0bb2)))) (q (q (q (w 0x81c2948053002e 0x179402885d30bbe 0x15ac0fe85d5083a 0x125c2d34045808a) (w 0x17542e7804505c6 0x6443fe40518bd6 0x824006405382c2 0x4cc00a86f4810f)) (q (w 0x31c2334015920a 0x37655285788133 0x1bf437c86cb0de9 0x144c0a3855881ef) (w 0x15340a38506823f 0x15740a385168243 0x56e02784de824b 0xb8a0c5c41d0bfd))) (q (q (w 0x117c17941918462 0x79e116864083b7 0x7f601b88630ba9 0xe24333839d0cc9) (w 0x25742a04215816a 0xbca116c52f0a86 0x85421586410f46 0xd141518878842b)) (q (w 0x1c1c0fe425585b2 0x15c127817e83fb 0x7240d6803905b6 0xec4ef40398b72) (w 0x102201dc3f703a2 0x56401c417f8646 0x11d42dc8067038e 0x43c2c7403980da))))) (q (q (q (q (w 0x27641a340678216 0x11b41de8a04849f 0x2ae431b816502c6 0x96e0b28163033a) (w 0x5940b1882908a1 0x96e238825b0533 0x5940b18ab90095 0xa7620e86368537)) (q (w 0xf4431b429b8536 0x124c33d82bf09be 0x5c1ef804b14c2 0xa6c08e808d140a) (w 0x1a0c1e183bf03e6 0x5940b185af04b6 0x2442ef4163853a 0xa620b1c67d02c6))) (q (q (w 0x1db20b1c1630122 0xdbc381416581ea 0x20643354117822e 0x6360c686a484b7) (w 0x12a14cc16f0e9d 0x1ab4025429b8de2 0x15b409f852a853b 0xa86021887e853f)) (q (w 0x12a151c1631091 0x89c39642db871a 0x104421c42e382c6 0x17aa17cc1850dde) (w 0xdc2ed83078eea 0x6460c8822d042a 0x2ea10ac1630659 0x58c3f240bb82c6)))) (q (q (q (w 0xcb60b18802845b 0x4219ec163106d 0x58c006401182c6 0x1e0b18006801b) (w 0x34a19fc1630f05 0x58c39640d382c6 0xd160b1873c8683 0x4621a3c1631471)) (q (w 0x58c4ee411982c6 0xdd60b187f086af 0x802078c16301e1 0x58c175420182c6) (w 0x81e0b1820685d7 0x16da19bc163066d 0x58c162437982c6 0xe2e0b1897c858b))) (q (q (w 0x1b621d4c1631335 0x58c43043ad82c6 0xf0e0b18798877f 0x1b521e8c16307c9) (w 0x58c4ea43df82c6 0x10260b1846087cb 0xb0a0e6c1630399 0x58c52842c382c6)) (q (w 0x10ce0b189a68823 0x412159c1630565 0x58c269410582c6 0x11260b18a2e8873) (w 0xd2041c1630105 0x58c019403582c6 0x11e0b180468067 0xd02043c163010d))))))) (q (q (q (q (q (q (w 0x114611381639126 0x36a229ca5b0bed 0x24e14880d90126 0x1eca06cc22712b1) (w 0x1fa222dc60b016e 0xb8a230c23b047a 0x124423044638412 0x8f424e859c88c3)) (q (w 0x1184315423b8476 0x47423684618c4e 0x8e4366813288cb 0x1ecc0578237084e) (w 0x185c303845b0ade 0x8ec233c08d08ca 0x12441de86068477 0x119423386170c56))) (q (q (w 0x8f411b88cc88cf 0x1ac42da44698c2e 0x17b41bc85b488e7 0x8c623381750462) (w 0xf3415387d107e1 0x108411e8239046e 0x444160828e854f 0x23422d856f0e9a)) (q (w 0xd3c1fa849f0c1e 0x119430b82a70fba 0x11cc30382310c36 0x185c118861b0842) (w 0x8c611e823708ca 0x16d4230846d08d1 0x21c21e6c19d054f 0x8c430f823d046e)))) (q (q (q (w 0xfc408e861687e3 0xa9e15383cd0c4e 0x1afa11dc23b0bd9 0x181c15382390d9a) (w 0x106c1e981690476 0x8dc11e82310c3e 0x8e4419861b0c2e 0x18ac118861f047a)) (q (w 0x474248862a846f 0x13842f64237846e 0x1074303417582ea 0x5d4118861f0096) (w 0x94c2e84175846e 0x11c4230423182ea 0x5d60ba85d10462 0xa041a9818f0639))) (q (q (w 0x18c0df8189080a 0x53c135418f82de 0x10b40028ac108f2 0xe3411083ef013a) (w 0xfcc248847d0c5a 0x53c1da8912829f 0x30c0c7414f87ea 0x5bc46a8543042a)) (q (w 0x30e32182890c5a 0x1a4406189c909bd 0x1bcc2c38479076a 0x12ec0a781130222) (w 0x17ac316838d096e 0xfd41f9828b08fa 0x30e1fa826f0922 0x62425b80970c85))))) (q (q (q (q (w 0x137c23c869102de 0xfd41c680c30336 0x124423e85eb0976 0x18b41e187d8812f) (w 0x1dcc2c3414f8256 0xfcc248838d012e 0x32c06386f2831f 0x67c04b8587031e)) (q (w 0x12441fa838d0186 0x196452682f6812f 0xd5a061c08d08f2 0x584469418f8356) (w 0x67e4af831882c3 0x195a10ac8270459 0x67e352890b033e 0x474140895f0559))) (q (q (w 0x34404f864306ba 0x1641c68989025e 0x12dc3d7822501fe 0x16632b80d703e6) (w 0xb3434f885d0555 0xe94352831f023a 0xdbc1e8838d0746 0x4f433a851f029e)) (q (w 0x18b402c8587027e 0x7cc4a9878680b3 0xd42d7414f81ae 0x18b41d6822306da) (w 0x50c33a851f029e 0x1642b287d9028a 0x19d4151851e806b 0x161c3ec813f027a)))) (q (q (q (w 0x25c04640598c5a 0x6740cf4035806a 0xd601a83f3023a 0x3320a7c1b50539) (w 0xef4050c0910142 0x67e050804a819b 0x284093422d92a6 0x8c619082f0824f)) (q (w 0x2843fb82a50095 0x8e6050839e846f 0x1a720fbc0a103ed 0x1e342c0423b88da) (w 0x8f605085ff03be 0x9ae2af83c50b01 0x44c08085ff03be 0x67a080c5e50216))) (q (q (w 0x1ec402542898852 0x1ec421b429d8142 0x44c533804a854f 0x474089c6a90142) (w 0x44c23d8100855b 0xd3c0cf4101855a 0xab608e86a88227 0xbc60508a670096)) (q (w 0x100a1a9c35f078d 0x4c002825f105a 0x40415e835d05e2 0x474280439f8016) (w 0x1412f839f0806 0x40415e82f10026 0x28421b42f18016 0xef623d86a8873f)))))) (q (q (q (q (q (w 0x7b604881ed05e1 0x1aa21dec3bd0095 0x66c0ad43c588f2 0x404052800b051e) (w 0x2840ad43cd8142 0x10044e882ee82b7 0x29d420b83cd02b6 0xa3c3f682f10446)) (q (w 0x29608080a50016 0x7b2027c0a1009d 0x2961788213014a 0x52a0adc21305e1) (w 0x52e05082570856 0x67a0f6c34d0d39 0x52c025425789e2 0x56c05081010c7a))) (q (q (w 0xbc414e80a5814a 0xbc405282a68297 0x11a0adc47b0142 0x163447a40338066) (w 0x29c1b781290066 0xdbc38b800b0026 0x2942ff810104d6 0xcc11e853c8067)) (q (w 0x17fc0ad85e503be 0xa12019c2f1014a 0x4fc04885e5046e 0x160431e853d0caa) (w 0xc42023c66f0ca2 0x29e05b8285054a 0x7140ca820914e9 0x1ec4019804702d2)))) (q (q (q (w 0x137c1fb82f1014a 0x7ec050814b14ba 0x16042ff81df016e 0x28417880a50ca2) (w 0xcc1de85e48067 0x28417880a50f62 0xcc1e2814a8067 0x5d4016807e8067)) (q (w 0x11e23c8650805b 0x1e440a586a90562 0x179405285ff05e2 0x404019871b02b6) (w 0x1fe08e86ac8067 0xcc33083650d3d 0x29638d80f90abe 0x47402387370cc1))) (q (q (w 0x16cc4d880e70d52 0x29438d8033000a 0x142d989b10096 0x11e050871b0066) (w 0x1a7a052c3c5033d 0x8ec29e865103b6 0xf1402382ad0d52 0x4a60508a108203)) (q (w 0x4040198a6f0095 0x2840df404b8142 0x52e05081f88203 0xe720adc0a103f5) (w 0x2841c241958142 0x76e0ba84ea837f 0x20fcc0a105ed 0x2843b1400182ea))))) (q (q (q (q (w 0x8de05086a683f7 0x2aa0a6c1750299 0x2841cb40ab8142 0x6f605081bc8477) (w 0xf8a11ec0a107d5 0x2841ff426b8142 0xa9e0508980853b 0x5ea158c0a11385)) (q (w 0x28413a417b8142 0xbc6050842e84eb 0x8aa045c0a10115 0x28416d422b8142) (w 0x24e0ba809285b7 0xa6a061c0a10185 0x2840a741758142 0x53e1fb819e8143))) (q (q (w 0xd6214dc1d503ed 0x4ac19a42f7884a 0x3ae09580ea866b 0x23ba06ec33501b9) (w 0x2440f5434d8122 0xe1621c841083d7 0x1e1a01dc03b0ced 0x2dc46143978122)) (q (w 0xc4e189845c873b 0x190a1dec89f0d3d 0x8bc1ac43c5913e 0xf3620e819e845f) (w 0x67a1e8ca57033d 0x5ec32143d3810a 0x1d54213892e87c7 0xfc623c892487d7)))) (q (q (q (w 0xffe28a81490a71 0xd0220bc11d1489 0x14ec29c825d03a2 0x108c213825500b6) (w 0x27ec11382370856 0x40c153423786c2 0x16c21582a68207 0x5f408183970a5a)) (q (w 0x14f43b3820f030a 0x150c29989a9037e 0xb8408e41038a82 0x894066829f0a72) (w 0x8dc0818aa50a46 0x26a40df853d002e 0x15042a1853306c2 0x31621380c48207))) (q (q (w 0x8de21e8185041d 0x26a408180c5033d 0x211c03881408207 0x956036850a8283) (w 0x5cc170c2270a25 0x27ec285842707fe 0xb8a210c14901ae 0xe409842e382fa)) (q (w 0xb8c2a7855b0aba 0x51406b8423084e 0x4b201cc42100da 0x7c01380890246) (w 0xbac107401f80da 0x24400f81ad02fa 0x108401c84fb00da 0x524285401f81ae)))))))) (q (q (q (q (q (q (q (w 0x2952013c01f0656 0x5044b3841512de 0x11b411b81c90682 0x145c1ff85190b8e) (w 0x9c2118427083a 0x7c19589fb0122 0x1b3a00fc14901ae 0x22e41af86c51356)) (q (w 0xf942c38585088a 0x1c5439f81df08da 0x714035818906c6 0x2612013c3950392) (w 0xdc013873f02e6 0xc5406e829f0122 0x35c1ca801f03b2 0x1e8c174401f827e))) (q (q (w 0x22e408e84070c86 0x11b404880d7041e 0x107c21584b70c7a 0x10a4215863900b6) (w 0x13b200fc01f00b6 0x277a013c74b083a 0x10ac01cc2270412 0x83a035c46300b6)) (q (w 0x14e423680c50302 0x108c213805b0a76 0x275c297853d0856 0x1ae048801f00d6) (w 0x9740ef834b0895 0x22649984b70756 0xaec21182550f85 0x6ac28e80890a2e)))) (q (q (q (w 0x31621185508113 0x3142ae827303c9 0x2240a385630aca 0x4840d981ab0ea2) (w 0x47c53c822307ba 0x8240488037041a 0x22603581f113f6 0x22428c841d0a15)) (q (w 0x51c4df855e818b 0x1ae0358089018a 0x2bc05b81350ae1 0x6240b4815b0f2a) (w 0x10640e4815303be 0x163c382811d02a6 0x18a413986f28113 0x7041ed846d07ba))) (q (q (w 0x54c11f81570112 0x17140d3408983e6 0x31404483f0818b 0x2260a9824102ae) (w 0x54c044847b0ba5 0x7d40804089823a 0x4860bd874a8203 0x151c091c4230c11)) (q (w 0x67c17384070d72 0x474314849108be 0x1bcc381835f08da 0x2dc50c412d82a6) (w 0x11b408e86e70c52 0x1c140a986f508f2 0x4d6096859b08f6 0xe2418f87f30745))))) (q (q (q (q (w 0x2dc044824b049a 0x1c1423c86e70b36 0x4d4096815308f6 0x1e7c4964135823a) (w 0x11e4373836509de 0x21cc30e4141863e 0x1254120839905ce 0x117c0ab814102b7)) (q (w 0x1b9c16c846d0c52 0xd7c0ad414188f2 0x117c0ab81410746 0x166c16c846d0c52) (w 0x50637984790dce 0x50437a836102b5 0x1b9c31482d908be 0x166c0ab847908da))) (q (q (w 0x47409a85710de6 0x4b60448153025a 0x5ea09ac491033d 0x1d2c37981418922) (w 0x10a4080415b80b6 0x40602d870502de 0x233c2cd81270de5 0x10a412181890202)) (q (w 0x54c12080c504a6 0x4b426e815b02ae 0x18240a940c580b6 0x40609684dd019a) (w 0x4044bf88850c21 0x1f4a096c153018a 0x24ec0804117822e 0x87c3e9415b82a6)))) (q (q (q (w 0x56c4428101069e 0x4b4080c0c502a6 0x88c4e88ab8825b 0x18ca0adc3f5071a) (w 0x67c240841d03ce 0x10740f6415b82b6 0x4c09641698f46 0x60638a819e82e7)) (q (w 0x1982093c42b024d 0x190a0d3c631083a 0x170a0d6c69f083a 0x7064758687084e) (w 0x15b20ecc1df10e9 0x59429541e594f6 0x7c0cf4165844a 0x7b604b819e83cf))) (q (q (w 0xb6a0f8c08d003e 0x59404641f38422 0x24401b8aa50a46 0xe540f882490a66) (w 0xe5413889fa82cb 0xfcc035819e83eb 0x7d40b583950492 0x596046816503e2)) (q (w 0x16a0b5c96f0869 0x5403881f182f6 0x3fc07d84a30dea 0x18cc0b5896f01fa) (w 0x22bc0cf401582ca 0x26cc02d842b02d7 0x18cc00a812f0132 0x30a00ac22502ca)))))) (q (q (q (q (q (w 0x155c0a1851101ee 0x560b28095002a 0x48204cc46f072d 0x19c061c08d093a) (w 0x25fc09040678d96 0x1bf4033809912de 0x31c061858e80cf 0x19e37e8067025e)) (q (w 0x1f3c09787d306f5 0x49c3a540c38222 0x314061859b0de6 0x19c37e877f036a) (w 0x13e166804e80cf 0x43401e86f10ffe 0x5403386f9100a 0x19e16d808c807b))) (q (q (w 0x19e03384791489 0x30e28f81430ac9 0x23404b83c107a5 0x1d409840c58122) (w 0x29140ca40f78c2a 0x3dc07e80c308f2 0x254062808d036a 0x1472061c067007a)) (q (w 0x25423785630286 0x19c11280c3007a 0xc2440b8628807b 0x30e33b819e80cf) (w 0x11e4046826f093a 0x4c004812d0482 0x16c21885ef001e 0x57410740c5807a)))) (q (q (q (w 0x25bc048833107aa 0x25a437940f79366 0x11bc276887b09f2 0xa3419682ef07aa) (w 0x2341b9847906de 0xe8c40483a706be 0x2644b789b301ee 0xf402d8431018a)) (q (w 0xa8c04c4015802a 0x7fc158808c807b 0x82c0c2817d0a5a 0x1eac11181370ab2) (w 0x5404a8059007a 0x2534107403d8546 0x4c033812d0902 0x24401e8009001e))) (q (q (w 0x15c409e8508807b 0x3d419b850e80b3 0x7140c4821701ce 0x5f411289430a0e) (w 0x98c04a813d05c2 0xcfa033c015007a 0x253c0cf8715020a 0x98c02c8067044a)) (q (w 0xf600a8095007a 0x8942fb87910119 0xf406e85790162 0x59404a8091006e) (w 0xcbc2594015802a 0x16610a83a2807b 0x23423c80970455 0xe7a00ac01500b6))))) (q (q (q (q (w 0x81c0468479012e 0x824113816680cf 0xac42af406780ce 0x111428f40958aca) (w 0x161a04cc1390a3a 0x25404c8585088a 0xccc1d1835f08de 0x140a04cc01500ce)) (q (w 0x21c1df82690176 0x82423c83ed14f2 0x11bc420850d1012 0x1c2404c832d05f6) (w 0xccc1d183a700ce 0x292033c08d002a 0x23404b83a7059a 0x19e00a80670666))) (q (q (w 0x7ca04cc2090029 0x17e41a0805b0852 0x8245028227044a 0x5423c808d044e) (w 0x22dc09d8668814b 0x2bc0a540bb8ab2 0x3de4a7819e818b 0x16144418abb0119)) (q (w 0x19c2bc8015041a 0x2ea082c0a50a8a 0x26603380a50132 0x155a090c4410cd9) (w 0x109c4de412788a6 0x49c09d8551033e 0x88c0488037020a 0x26404b80a500ce)))) (q (q (q (w 0x89c1df4067811a 0x29618f82948133 0x71402d84290329 0x137410684f9025a) (w 0x24410481790de6 0x27643c285fc820b 0x11c3b686030c0a 0x6cc0d587510802)) (q (w 0x1dfc3658a250022 0xfc23c83b5020a 0x82437080e70dbe 0xdc033808d041a) (w 0xe0a01fc0150122 0x11e40d987510eda 0x180a023c0e708be 0x11e07380470eda))) (q (q (w 0x16c046809707c5 0x19c36f803f00e2 0x88c1df4105802a 0x266370809910b2) (w 0x8241068047077d 0x41404c86e10222 0x54033808d007e 0xa0a00ac091006e)) (q (w 0xc474403f85fa 0x19e363819e808f 0x25e2041c0830745 0xf4c02d4099803e) (w 0x49e144805a820b 0x49611286f90249 0x151c09780bd0a75 0x15740928111028a))))))) (q (q (q (q (q (q (w 0xd3c0f482250d92 0x42c380412587ea 0xd3c09286c703d6 0x89c10489da824b) (w 0x48409f853b026f 0x4861ca81250afe 0x49609780b90979 0x49407d80f90a8d)) (q (w 0x79c29d40f99256 0x4ca07dc121026e 0x1104032813101be 0x51429d81470a2e) (w 0x412032c0fb0aba 0x1942a380b90102 0x51429d81211256 0x157422081470a2e))) (q (q (w 0x21402d406581f6 0x2fc05c811a81bf 0x37c513808107be 0x2e6364819e8103) (w 0x20607c881f0102 0xd3c363894703d5 0xa1415b863a81bf 0x20428b806501f3)) (q (w 0x11e41d9864e81f7 0x37c11e8698820b 0x41433b40df8422 0xc7206fc0df01f6) (w 0x151c012801b007e 0x1b84046810d0222 0xc8432786df0182 0xc7c38e820d0d2e)))) (q (q (q (w 0x19406f85fd01f2 0x16a00dc0810a2e 0x296c2fe402581c2 0x15fc04885e301c2) (w 0x16c231855d0036 0xbc423c89e509e2 0x168434c403f811a 0x30632f808180ca)) (q (w 0x37e190819d0d2d 0x17f2070c20d0d2d 0x2442f180b70f22 0xfc327801b0afe) (w 0x27e4070401b844a 0x193c032801b0aba 0xa1a00dc03f0d32 0x4dc2ae40e180ca))) (q (q (w 0x67a07cc69906ce 0x3e407040fb9512 0xfc327801b01be 0xe5423789488037) (w 0x6c29d83270d2e 0x11b41c38688807f 0x1242bf846f0c9e 0x37e31d801b0a76)) (q (w 0x47405f82a106b5 0x18ec00580cd0d12 0x38614d834e817f 0x14ec32780b5017e) (w 0x2fe04885e30036 0x1a4c15783dd0879 0x1fbc07cc2850556 0x1a5c05f84790d12))))) (q (q (q (q (w 0x6c29d806501be 0x6ac0d240bf807e 0x13c44c883450ffa 0x2440ce846d05e2) (w 0x23f407c40df817e 0xfc06f86970d12 0x15fa082c47900ca 0x1eec08585fd03b2)) (q (w 0x1bec29d411b86b2 0x48604885e30036 0x7240ec80710afd 0xd9c2ae41258bfa) (w 0x41c34c857f0052 0x151c0bb81250222 0x48416a83590236 0x193c05a80bf072a))) (q (q (w 0x37c08e8277020a 0x178c00d853b007e 0xfc03284250122 0x1a2442680f88053) (w 0x194082864f0052 0xa606f8697007e 0xfe1d882a50721 0x1f1a014c0290181)) (q (w 0x6c4a4853b064e 0x2792014c3950052 0x16c40e819f08da 0xc9c04040bf8052) (w 0x6c29d80bf0d2e 0x5341a782168103 0x2c40fb823303aa 0xa1c00c80928183)))) (q (q (q (w 0xc9c06d814b0e8e 0x19e42d180c101e6 0x1a5c014805b00ca 0x178c2bf80b1017e) (w 0x6600d853b0122 0x157400c82250bf9 0x8bc18b80d08033 0xa1c359835f08be)) (q (w 0x3fc4c4812f0d32 0x194040865f0032 0x2fc34b83270122 0x662ae801b0a76) (w 0xa1c00c83670d31 0x14ec05f8697064e 0x16a00cc0650036 0x6a410b401b8f86))) (q (q (w 0x175422c85d88053 0x24e1e581fa8103 0xc6205fc4f700b5 0x1d0c0cf40c184c2) (w 0x17dc1c085f481b7 0xe24135863081bf 0x2061f98081016a 0x582079c1c700b5)) (q (w 0x2dc06f40f98122 0x416526819e81bf 0x41e2fa883d1419 0x101208dc3a1033d) (w 0x4860098241025a 0x13e40cc811500f5 0x45612d819e80f7 0x16a092c1ab0681)))))) (q (q (q (q (q (w 0x38c2ea41378456 0xf1c32040e3816e 0xadc4cc41439062 0x19ba0a2c5e90a0a) (w 0x20f20a5c633079a 0x1e8c207414d88f2 0xf1c0a1869c82c3 0x53e1fa814e8287)) (q (w 0x67a0b2c3f50185 0x109c30441678736 0x600081da82f3 0x6161d184b306e9) (w 0xad20cac2db0239 0x21520d2c2850b42 0x410c41a98032 0x6dc0b6826d0522))) (q (q (w 0xe741888747078e 0x2dc25b830f05ae 0x1754320832103be 0x24421586350b26) (w 0x17ac55d854a8003 0x16e41338415069a 0x17a40fe814503ae 0x1d841ca80910baa)) (q (w 0x24940ca800100b6 0x173c41e80a68003 0x2441ca80010be2 0x74a000c925032a) (w 0xb74152802d0052 0x12dc1878311005e 0x2254074842b083a 0x26c20480b30a52)))) (q (q (q (w 0x14142f2854b01d2 0x61420e805100be 0x17542ee858b0bb6 0x4ac04888db0ba6) (w 0x19ba014c925096e 0x1902016c633083a 0x1d84014402f90be 0x111c1794029924a)) (q (w 0x14605b830f0e62 0x17fc20489610a56 0x17c42e785f7083a 0x401485ef0c06) (w 0x649281950122 0x16a014c18b0be1 0x11e4000405f88c6 0x1c1c1834001823a))) (q (q (w 0x24943b083950122 0x199c22f86648137 0x11e404d40a78896 0x37c492409b8002) (w 0x11e404885cf072a 0xe54000809b029a 0x37e3b083f08137 0x17aa04dc09b0239)) (q (w 0x2092074c54b12ae 0xa40ca809101be 0x37c2ed4145832a 0x3a204dc09b0122) (w 0x17a42ec8091008a 0x1d8404d80010122 0x3ac127404587e2 0xb64179852b08c6))))) (q (q (q (q (w 0x18141f8845f0bea 0x180c2f8842b00b6 0x40ca84b7008a 0x252000c46d023a) (w 0xcec1ba40458272 0xb4a04dc1850586 0x190206fc3a51022 0x278a074c69d083a)) (q (w 0x4e4295854d0412 0x1943ad40eb827a 0x1d8410240658576 0x40488037002a) (w 0xb6c21585f08273 0x79414f846300b6 0x409581390bee 0x1e8c0178294827b))) (q (q (w 0x734204814d8c82 0xb34283416d8c12 0x4e42f780eb09a2 0x60008145027a) (w 0x472075c4a10351 0x6433640018002 0x4f6000839e8273 0x1c4c4e68765126d)) (q (w 0x62e05b814592a6 0x22bc000808d124a 0x24944cb82308353 0x6a42ed808d0bd2) (w 0x24409e849d12a6 0x6ce24e808c8353 0x6a404881dd006d 0x8120dbc0010d52)))) (q (q (q (w 0x24401b80150316 0x6a40db88af0002 0x6a600080c28317 0x4ac1f5846303c5) (w 0xbac47841b78002 0x3e40db868711fe 0x6a60cf81a90002 0xfc31c80930fed)) (q (w 0x249400081b70646 0x1db40cf81a9011a 0xd544d5827e807f 0xd7c16a843b087a) (w 0x26641e3830d055e 0x4ac04888f10642 0x234492819d0002 0x23c40e083c68127))) (q (q (w 0x67404689250126 0x62c000803f033e 0x178406685d4807f 0xfc04880010127) (w 0x41201fc001026e 0x1ff201fc03f0002 0x40488893024a 0x494032819e824b)) (q (w 0x3342974125807e 0x3e41a086470412 0x4fc09281370256 0x40828001007e) (w 0x249404880e2807f 0x24940a280cd811a 0xfc24e8001011a 0x38c457803e81c7))))))))) (q (q (q (q (q (q (q (q (w 0x38e00083d1007f 0xfc1a88105871a 0x249441e8992824b 0x17c40928105011a) (w 0x254c00085fb0bee 0x17e201fc03f01c6 0xc6429540e38412 0x98407189250c06)) (q (w 0x17ec07c808d124a 0x254c04885cf0002 0x14ac15986f081c7 0x5bc50b88d5121a) (w 0x17c41c680e300b6 0x17ec2e784ff033e 0xfc00080910bde 0x41609e81b301c7))) (q (q (w 0x37c18f88230fc1 0x80c16541258746 0xdb42248713126e 0x125c00082b3024a) (w 0x2494095803f022e 0x38c24e80cd020a 0xc644934125827a 0x4944e6898b028b)) (q (w 0x254c0008105124a 0x6142824105827a 0x9841888297063e 0x17942ea808d124a) (w 0x24408b81050bc2 0x33401f80010256 0x1bc409e80e3093a 0x41e840e3827a)))) (q (q (q (w 0x2440158092820b 0xea41f5402b8812 0xfc08b800101ce 0x1e4446b40938256) (w 0x244082802b033e 0xfc07181170002 0xf2418c402b8256 0x18e4297802f0556)) (q (w 0x27bc10b402f91e2 0xbc213853903f6 0x2682017ca4500b6 0xbc2f085d51372) (w 0x24c046819d124a 0xac0668105033e 0x4ac04881170812 0xae071803f0002))) (q (q (w 0xbe004800f0241 0x3d407c83690681 0x67c5228a7d00b6 0xae0158001020a) (w 0xaa017c245005d 0xc644924093871a 0x27344c589271196 0x244204808d124a)) (q (w 0x254c071803f0002 0xac37880930056 0x67a015c02b1276 0x26c1cb403f82f2) (w 0x219c18640938566 0xe9406f831f0526 0x95a04dc0910746 0x414e40cd9512))))) (q (q (q (q (w 0x251c27c40018056 0x38e190831a8057 0x148a073c6a905b5 0x2aec359854501b2) (w 0x3d62c385850e42 0x416000873f0235 0x25ac11489890259 0x45e048898301f2)) (q (w 0x46e02d8a4505b5 0x45e17786cb022e 0x46c090c0f905d5 0x414048811704b2) (w 0x24439f8412820b 0x25bc09641178002 0x3e41ea896b0452 0x8e4522805b00de))) (q (q (w 0x23c208bc091022e 0x29f402d812112ee 0x8e452b8a450d0e 0x4160828117124a) (w 0x408bc3a10301 0x1cac0ad88e48237 0x297402d89470066 0x70c3a388e48067)) (q (w 0x5dc4a0832b0e56 0x11e40248033004e 0x46c16d8a5d00b6 0x59a019c10508da) (w 0x3d2019c033005a 0xc84015411b8002 0x24ac1cb402b8e56 0xd6a092c98906e2)))) (q (q (q (w 0x2e005810f0516 0x10ac095c1c500b5 0x2263a5808902a2 0x42c097809f05ed) (w 0xae492802b0112 0x1542044c941072d 0x10ac32186411576 0xac4c4808900b6)) (q (w 0x11b408d800b05b6 0x238a015c10508f2 0xca417c841508ea 0x10ac02d80ef0682) (w 0xac2bc8633033e 0x4140008033071a 0x190c4ab86408057 0x12c4b7841d012a))) (q (q (w 0x12e23c81048067 0x1e419081a50779 0x12c492814311d6 0x52c082846d0056) (w 0x29a03cc02b07e6 0x2260ef83f3089e 0x42c386c51389 0x1d2c21589ec814f)) (q (w 0x38a08dc15d02be 0x38e318864111d6 0x83c231889906e1 0x16c04483ab03a2) (w 0x249408380e30856 0x24411c80a70096 0x12e08280790056 0x1bd4179896f1249)))))) (q (q (q (q (q (w 0x1f3423189b30a6a 0x67c2ab842b00b6 0x19d4339845f12ae 0x12c2bc86590c66) (w 0x401583f308da 0x12e0a7802b820a 0x63c03cc09112d5 0xfd400080da8113)) (q (w 0x255c4a38392814f 0xe5c2a8811b0dee 0x1f340b184510326 0xbc421182bb0dd2) (w 0x4e40b2846d014e 0x102a015c04b0056 0x15cc4c7857d129e 0x322025c02b0002))) (q (q (w 0x152449340a7821e 0xa2c05340db8412 0x251c092894a814f 0x416094892681c7) (w 0x22402d80a701c6 0x27344c5832101b6 0x474025819f0e26 0xac0468925033a)) (q (w 0xab4053c17502d6 0xd4c42240db8056 0x1c40ac805510d2 0x5f40e482290656) (w 0x22410482f90e76 0x249403780f900f2 0x23452688f100b6 0x67406d811d082e)))) (q (q (q (w 0x12e015804b014e 0x29e2b9840b0af9 0x44a06dc001150a 0x19dc06d872303d6) (w 0x47433b8067023a 0x7c2015c02b0096 0x244000856b0436 0xac46580910baa)) (q (w 0x3ac055402b8122 0x4b430484050272 0x3c00982410bde 0x12e01582450012) (w 0x382033c00101ed 0x405340ab816a 0x226a053c001129e 0x2d602489471282))) (q (q (w 0xacc49340db828a 0x5bc1f081fb1286 0x24dc06dc0db00b6 0x1c4c4e68a671316) (w 0x29c0468925073e 0x28a070c04b01ce 0x1f4c38184e903d6 0x384122824d0026)) (q (w 0x1bc41cf40a381ce 0xe7a051c0cd0146 0xdbc04140cd92a6 0x33405140838122) (w 0x56418185528147 0x72407880710746 0xb1c196817d0452 0x22407c806f09a2))))) (q (q (q (q (w 0x49c066c0ed00f2 0x1024082892481c3 0x3841c686f1011a 0x67a070c0cd00b6) (w 0x16c52280e10e26 0x12c05380e1819a 0xfa051c29d0146 0xfe05186191276)) (q (w 0x10440e6859f0a19 0x38e00080a3870a 0x254c07180cd026d 0x45c4c740e3853a) (w 0xc405640e78002 0x240c1698989017a 0xacc19e84491136 0x11140744031928e))) (q (q (w 0x24c06f835f035a 0x2c018808305b6 0xc608e84790616 0x16a041c19b00b5) (w 0x1c402d409382e2 0x1d60da807480e3 0x1ab2056c19900b5 0x1b402d40df836a)) (q (w 0x3a635e805a80db 0x16a075c3d700b5 0x72c02d40f18672 0x4164e4805a81ef) (w 0x16a083c1b50345 0x260c02d41178e32 0x49e394805a824b 0xeba096c1b50e19)))) (q (q (q (w 0x289c02d4137836a 0x50e100805a827b 0x16a0a2c88b00b5 0x1d3402d414b8f8a) (w 0x56e1bc805a82a3 0x16a0b3c21b00b5 0x105402d4171857e 0x5e63df805a82ef)) (q (w 0x16a0c0c78b00b5 0x24f402d40ef81de 0x7600e805a8317 0xbd20c7ca1d00b5) (w 0x172c02d4193836a 0xee01d805a8333 0x16a0cdc47500b5 0x1bc02d405380a6))) (q (q (w 0x68e1ea805a80df 0x1fa0d2c43100b5 0x72402d407f836a 0x1ee03d805a8353) (w 0x16a07cc0f900b5 0x6d4032416382c6 0x1e603c805a80cb 0x16a0d6c32b00b5)) (q (w 0x1f3402d41218242 0x226044805a8367 0x16a024c04900b5 0x33402d40b5816a) (w 0x24007817280b7 0x5ce00a8204819b 0x6d608585bf025d 0x226a0dbc1bf0c71))))))) (q (q (q (q (q (q (w 0x6b4036802f0f6e 0x125c0df418b8316 0x1bd43a584ed0b1e 0x1be44a3892b0de6) (w 0xe7c0fd8926837f 0x1be40c5816f037e 0x62e053804b02e6 0x22bc49381491285)) (q (w 0x2d601780b5073e 0x299c49b83e11285 0x5cc0c580b5073e 0x1a2a05ac0a70096) (w 0x2d43358713036e 0x1b40be8142816b 0x5d207cc0f9035a 0x4ba05ac6a9016a))) (q (q (w 0x3fc4c483fb136a 0xbe411481ad0ed6 0x1bc03c808902fa 0x57c114414392b6) (w 0x4bc034810b01fe 0x29c06286f90266 0x8244c4894a818b 0x51c0da8927128a)) (q (w 0x27344a183210292 0x29140b9819f1316 0x99413d835c81ff 0x5ac07f828b021e) (w 0x50c522816f018a 0x54048802f04b2 0x31605a80a70096 0x1bc4053822b01f1)))) (q (q (q (w 0xddc42240ff818a 0x1c4168886902b2 0xbe40d4823700aa 0x8a4066820902fa) (w 0x256c03780790112 0x29140ba40558122 0x29c06280ff00aa 0x8ac0a14055816a)) (q (w 0x15438980b5014e 0x3e452282a680f3 0x22403582a68113 0x1a3c34880790cba) (w 0x29c02580550cd6 0x254c115812100ab 0x214202ac29d00aa 0x3642a2858700e6))) (q (q (w 0x77c0cf801f0a46 0x263411380dc803f 0x15e400f8585041a 0x47402580010ada) (w 0x6c1c5401f80aa 0x6e0cd806d035a 0xa52036c1030a5d 0x6cc08d89470e56)) (q (w 0x184c00a8049005a 0x19cc08e867508be 0x7c00d819f00d6 0x14d2016c04b00aa) (w 0x255c179855700be 0x19d422f802d0cb2 0x5cc0cf806b0ce6 0x7c02a801b023a))))) (q (q (q (q (w 0xe3402a846d0096 0x160200dc055023a 0x3d42bc401f8116 0x11b40008055131e) (w 0x24ac08d402d80aa 0x18cc297806b128e 0xb6c215809914ba 0x12c00a800b005e)) (q (w 0xb402a811d0036 0x15408e82390017 0x17c40b08630805b 0x5cc005802d0856) (w 0x15408e801b0096 0x67a005c05508da 0xb603281390932 0x2e025801b0016))) (q (q (w 0x2e005811d00a9 0x54097879d0261 0x12e395823a8037 0x24401b85d30055) (w 0x36c4e6400b8016 0x24dc38986f11316 0x19c005819f14ce 0x2c070803f02e6)) (q (w 0xbc116819500ce 0x11b4071402b81f6 0x106c073857c807f 0x15601580010b02) (w 0x3a2014c0290055 0x68c0138301149e 0x69c52e81df0066 0x9c2268016804f)))) (q (q (q (w 0x2440188169034e 0xac02a86a90016 0xac1fb802903be 0xac35482ad08da) (w 0x15dc05283a2804f 0x9c00584d1058e 0x42c287210002 0xa6015800106c6)) (q (w 0xac0058a4500b5 0x8a2018c029004e 0xce005820701de 0x83c23c826702ed) (w 0x6cc26882c70066 0x5a019c00b0122 0x156048847902da 0xe400b82f30a5d))) (q (q (w 0x18c44ab855108f2 0x19043d1864300aa 0x24401880330856 0x2c01480270056) (w 0x29e40d580ea8053 0xa433b808502c6 0xc2014c0270056 0x19da018c029023a)) (q (w 0xac0148031023a 0x9e0058027007e 0x9c091802f0c39 0x11541d140278056) (w 0x10a4054402988d6 0x1784000856b02ce 0x472000c091004e 0x24401380010052)))))) (q (q (q (q (q (w 0x9c04885e90016 0x28a000c00108da 0x105c0cf400b8ae2 0xa61088000804f) (w 0xa3a015c2250001 0x411080f1085a 0xce0cb80008063 0x201fc0830001)) (q (w 0x444000405584be 0x17e086800080b7 0x2032c21f0001 0x424000406781fa) (w 0x1e6110800080e7 0x2041c0ad0001 0x7a400040858446 0x22e10e80008113))) (q (q (w 0x204cc71d0001 0x20bc00040a38e4a 0x29e38f8000814b 0x2054c0cf0001) (w 0x3c400040ad9112 0xa60148954816b 0x2062c0f70001 0x26ec00040cd8efe)) (q (w 0x3664e38000819f 0x206dc1050001 0x49c00040dd9166 0x38e4f5800081c3) (w 0x2073c83f0001 0x4dc00040e9825a 0x3be08c800081d7 0x2078c1450001)))) (q (q (q (w 0x52c00040f58f7a 0x3e60a8800081ef 0x207dc70b0001 0x5c400040fd82b6) (w 0x40e1e0800081ff 0x2082cac10001 0xfbc0004109919e 0x43652c80008217)) (q (w 0x2087c3ad0001 0xf0c00041118302 0x46e1fe80008233 0x2012c0250001) (w 0x63c000401d803a 0x2fe05f80008243 0x203ec07d0001 0x66400041238f9e))) (q (q (w 0x14e0298000824f 0x2096c1a50001 0xaf4201400180f6 0x1a3a03dc12700aa) (w 0x1c1c19085851026 0x30a099c017061a 0x4de01f834f007e 0xbc20a1c34f0185)) (q (w 0x51601f8677007e 0x15e433587f90c65 0xb5400b81330bb6 0x1940a2828f011a) (w 0x4ce01f8083026e 0x2b209bc0fd02c9 0x24c0ae80430582 0x224069812b01e6))))) (q (q (q (q (w 0x4cc07e81370286 0xbc40ce409380a6 0x24407e86770126 0x2b635d80c48127) (w 0xbbc05680b50189 0x34e33b80b8818b 0x3f433b80930171 0x4ce33b82388127)) (q (w 0x24c0a4c12d04b1 0x54603880be8297 0x20acc06f003a 0x4b4190872b02f2) (w 0x3e4147400180b6 0x3e602d834f0582 0xb0403881010245 0x2bc1ac80a701c2))) (q (q (w 0x414383cf06be 0x4b400b805b0776 0x24c0a5805b02b2 0x52c0ac81148003) (w 0x56400080f90126 0x6049814b00b6 0x5740af802b023d 0x4c439180710dea)) (q (w 0x5640008049027a 0x60a5809300b6 0x1cc056815102ad 0x24c024c06f02b2) (w 0x30c037c0010296 0x603780010d92 0x1cc02f843f0e95 0x6048800080df)))) (q (q (q (w 0x56407887010215 0x24c02d80a7807e 0x440e80c30127 0xc8c04040938126) (w 0x4062819c8103 0x403b80c30126 0x31409940938126 0x42388092815f)) (q (w 0xfc4b981268003 0xdac16289068127 0x3fc07b81050022 0x24c018810b009a) (w 0xbbc0008259016a 0x140a2810a8003 0x9ec09240018002 0x8c0954005819e))) (q (q (w 0xfc05f8005003a 0x76041807a800b 0x8e54781b10625 0x23400b82d5033e) (w 0xc600080050cee 0xc41ae804301e5 0x74054807902aa 0x7600080050a02)) (q (w 0xa3c16a80230185 0x5c002801d0006 0x2bc000c001011a 0x401f80d2803b) (w 0x44401d80b88047 0x1e4029808d04fa 0x6000801d0046 0x3f433b80650225)))))))) (q (q (q (q (q (q (q (w 0x2e400080db0002 0x672000c0fd0cee 0x524000c001026e 0x16c00280c2803b) (w 0x1407c8001003a 0x16000805b003a 0x1400e80490001 0x19dc00280b8803b)) (q (w 0x3c40a14005803a 0x4bc098807109c6 0x200ec001022e 0x16c0564023814e) (w 0x1400085890046 0x16c03b80c28047 0x40028023003a 0xfc0a740018122))) (q (q (w 0xd62002c001023a 0xf64095401d86ea 0x53c00080050242 0x161c4e7819e800b) (w 0x1407e80248047 0xf12000c001023a 0x124410986750642 0x28404b824714e6)) (q (w 0x19ac47386ae800b 0x36400280370276 0xdd411c4005812a 0x1412c803d00b2) (w 0x160c4800101be 0x84c34880610a3d 0x8ac04b8a730922 0x940158004804b)))) (q (q (q (w 0x82c1ab40058002 0x37c17880050066 0xbbc48940058002 0x406f82f1000a) (w 0x961158000800b 0xabc32280630c85 0x16bc12c83e9087a 0x434248809714e6)) (q (w 0x1a4400083f505de 0x9424885870922 0x29740f64005800a 0x63444f40318002) (w 0x243a019c64307ce 0x8d415482e50312 0x150a01dc1cf0572 0x614159831f00a2))) (q (q (w 0x190c019803b0a3e 0x67c2488213048e 0x452e8031002e 0x297411c800508da) (w 0x452e80230002 0xc940284031800a 0xc3c22182948067 0xcc1fc8409031a)) (q (w 0x67c24883f3048e 0x11b423c8017016e 0x18ca01dc0050062 0x123c2a8840913f2) (w 0x5c019852f0072 0x10ac321864108f2 0xc423680010076 0x8c0024031800a))))) (q (q (q (q (w 0x401885730856 0x10cc420840c8047 0x15cc4e7817a8063 0x4d432140338b0e) (w 0xe6000802300c6 0x14bc104808513bd 0x6e423c801703f6 0x8c00280630072)) (q (w 0x1400080330002 0xfd41e980008047 0x2011c0230067 0x5042f54039803e) (w 0x24401180010baa 0xee24885868047 0x4fc09d84c30129 0x124423680230cea))) (q (q (w 0x464022851e807b 0xf401a85430566 0x11b401180370922 0x8e40008a5d033e) (w 0x2ea01ec00114ba 0xfe19a8209010a 0xfc20480ed04c5 0xfa021c0230056)) (q (w 0x824077403f8056 0x3b4015808504c6 0xf40118043007e 0x196a002c091000a) (w 0xf62998209010a 0x1401c80050075 0x1244005801e8073 0x400280d90b0e)))) (q (q (q (w 0x1401880d88017 0xbcc291401f8072 0x2c2c28721003e 0x160118173000a) (w 0x1d2005c1530215 0x7e098812f0042 0x3a2011c46d0455 0x40c005403183de)) (q (w 0x1cac0c8400b800a 0x3340054039802e 0x104085403b800a 0xee048803a807f) (w 0xb3c0c387cb011d 0x15c1bf825104ce 0x1fb407a80a50022 0x214097809f013a))) (q (q (w 0x19d2020c0990056 0x11144724043871e 0x265408482810086 0x29740208075122a) (w 0x1cac01c802b0206 0x24400580990076 0x1062368001000a 0x44084878f00f1)) (q (w 0x214097809f013a 0x26423680390082 0x400280910016 0x82c00840418076) (w 0xec0208259010a 0xce01980910016 0x7c01dc0690261 0x1400080330006)))))) (q (q (q (q (q (w 0x1bc47480188007 0x5740af81570b5e 0x1cc02f802902a6 0x14001805b07e6) (w 0x423c822a8033 0x14001805b07e6 0x8240428006803f 0x19640408532800f)) (q (w 0xe42368a4503f2 0x7c00b80070053 0x4001805b0032 0x1502001c091000a) (w 0x1114339856308ae 0x82c01c872b0c5e 0x26404f89950022 0x4042800b0056))) (q (q (w 0x4c401080150122 0x660018005025e 0xb200fc03f0061 0x6600180010032) (w 0x7e2014c0910051 0x28c3a5802d8856 0x143a018c07300be 0x1ac0fc8555028e)) (q (w 0x18cc01686588067 0xa4018892b0066 0x5402d806702e6 0xc00280190002) (w 0x660a980788007 0x8e2014c00b003d 0xb341648a5d003a 0x202c0c18057011e)))) (q (q (q (w 0xac08180010416 0x3340428011013e 0x4bc09880210016 0x64c04880050006) (w 0x244000800b019a 0x1409781310042 0x4063801e8017 0x1409781310122)) (q (w 0x27407440118016 0x2c00880d11236 0x4c401080910002 0xa2005c005025e) (w 0x4c4010800b0132 0x140008091025e 0xfcc01180008017 0x46002800b00b6))) (q (q (w 0x17c0ab815311d1 0x2c02d8073003b 0x5740d7401f800a 0x44005807300be) (w 0x13c49f4023800a 0xfcc00080230dfa 0x19c02d80030b3e 0x8e00880050016)) (q (w 0x11a00ec05b0039 0x288c045847905de 0xbfc25c402980b6 0x32c1a483b906fa) (w 0x2c033805b067e 0x532016c003000a 0xb400b82390856 0x4011801f0052))))) (q (q (q (q (w 0x16c001859f0122 0x44002800b00ce 0x16c1f9800107a6 0x38a001c0050016) (w 0x28c07386f312ae 0x14005807300be 0xe00180070022 0xc0464005833a)) (q (w 0x46001811c8017 0x7e29a81290cd5 0x2ac0d040238002 0xb608e80248053) (w 0xc601d80d1025d 0x125431880c10cc9 0xce0b980351036 0x48c09881ab020d))) (q (q (w 0x4a44d4403580b6 0x1e040fd40399036 0x22400d403f9352 0x94c000805b006a) (w 0x1e0411940358006 0x10600080b1004a 0x139c43582df03ed 0x1294348868f064a)) (q (w 0x1041a180030002 0x2cc0128005002e 0x10600880910016 0x10429c816f1179) (w 0x24400580170002 0x4a42be40418022 0x4400080410a46 0x106048800b002e)))) (q (q (q (w 0x14a42f089b91569 0x14020856b0baa 0x244008800b002e 0x10e0dd86908083) (w 0xd9c01d81e10a29 0x18e42ad869109ba 0xec09480008077 0x32414583b70236)) (q (w 0x5c00880030056 0x14005872b0122 0x148201dc04100b6 0xec2a1854113f2) (w 0x2c04880170056 0x5c0088023000a 0x5c01c800b0122 0x24400080110016))) (q (q (w 0x24401480168047 0x8e0018023011a 0x64c182811b0061 0x244000805b021e) (w 0x5c01f80298006 0x408e80050016 0x342018c0030122 0x4bc0988021011a)) (q (w 0xc4364807d00b6 0xc02080910046 0x246c01080ea8047 0xc000812f0262) (w 0x4401240218122 0x2342011c023004b 0xe604880850416 0x2c00b817f0bd5))))))) (q (w 0x8c2a585290bb6 0xe201dc0910056 0x24407240398046 0x16c0148020807f) (w 0x1042ea8039007e 0x2c01185e10076 0x10c0110122 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1589294),(1,1589363),(2,2040002),(3,1253511),(5,1761474),(6,11544101003),(8,1892546),(10,1761313),(11,14362787926),(12,7158138426005172338822),(13,6715330999843625779233),(14,8670843500392776614022),(15,69521499453786125182099503),(16,13020364832),(18,1589370),(19,8188215343),(21,157),(22,13020119154),(23,1925315),(24,71032693810978382398054455),(25,74961887300233257648660505),(26,8634062621477763743777),(27,12214255649),(30,14630469656),(32,13020414104),(33,128658296496230),(37,5030631860632213055198764311781468),(42,873796743262683250),(45,14698143899),(54,614084152658017056945844002840),(55,5866762747057548509291),(63,131949046652975),(66,173),(67,11543978123),(68,12013690994),(70,1761394),(72,183),(76,10671562899),(77,594280740393636118623572590679),(82,8670992152169519923359),(108,15033679902),(110,16644374648),(117,70729318477786623937232943),(119,981879288042340508),(125,1253500),(141,1099007516392710258),(142,1892466),(143,6346436651865055436833),(145,120408470012063),(156,15705309290),(169,873792345753075846),(185,704545),(206,2039922),(207,999534),(215,16644374680),(222,508933149326360590),(259,1085491218274820249),(314,69521499588924900933034031),(316,7711644332107869896850),(332,34156213151710491630100497),(345,1013430325701976209),(374,53332488683600),(419,1013416579323601041),(440,9150287701273154871328),(442,1013431426891710658),(513,8338914725095779025010),(516,1085491219952844953),(523,7651319855),(548,1013424279059447961),(558,128655075270710),(628,16645005524),(727,11544100988),(820,123156846411872),(868,15705260155),(917,1117015867252736089),(925,16174940329),(942,123159933321309),(960,8486484158688973414439),(1026,87421510361227),(1053,1053922586415644795),(1114,11543978038),(1124,119857371635742),(1142,123159933050976),(1173,87421443252359),(1253,128652525133840),(1263,11544100942),(1282,126455381295206),(1332,131957099815024),(1335,131956026073200),(1343,36573806509518714615291935),(1351,128653464657950),(1355,119856432111632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576342 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x100a011c07f033d 0x4bc044809f014a 0x1b200dc05b0036 0x1d7401b804b0066) (w 0x413a80150e56 0x10400d802b02e6 0x4400180910042 0xbb400f4029800a)) (q (w 0x40d7873b055e 0x1d74008803702e6 0x10401580910036 0x54002872b0006) (w 0x9200ac0290042 0x8401b80150062 0x8200ac0410122 0x6e00a8041006a))) (q (q (w 0x5400d86c90049 0x201402a8018802b 0x2644958003003a 0x29fc3344019802a) (w 0x36406e89df140a 0x441048085116a 0x2c00b8005002a 0x214077401b8122)) (q (w 0x7e00a801d8412 0x2a5c3c081cf0379 0x48a010c0910002 0x264001815300aa) (w 0x5402d812f017a 0x3aa006c00d004b 0x3ec09c86c900de 0x44958019010e)))) (q (q (q (w 0x824042800d0006 0x23b200cc01b002a 0x105c015819f06e2 0xc04880170002) (w 0x3400c800b000a 0x5400d8209010a 0x1408f8668800b 0xac10480850032)) (q (w 0xa6422e4005802a 0x272c547804314d2 0x352005c0910002 0x13a408d8279000e) (w 0xdb41b583750892 0x10240ce802b0136 0xc0468091002e 0x2c00280150566))) (q (q (w 0x1415984090022 0x401384b7002a 0xd1c00f40078006 0x2e0038005002a) (w 0x17408e802114dd 0xc00588c9152e 0x72005c001000e 0x1c00a8005040e)) (q (w 0x14011800b000b 0x21a000c0030002 0x540008025010a 0xf424a85ae8003) (w 0x5406b8209010a 0x6001802d0002 0x3c00040038012 0x1e0098000800b))))) (q (w 0x20ec004c02f0001 0x67c00280070006 0x1824004861d0846 0x2) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h80 h88 h95 h96 h103 h123 h125 h126 h128 h143
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u90 := (R u94 (R u92 (R u82 Z1325 82) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2576342 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u123 Z1387 123),(R (R Z2748 u119 119) u125 125),Z4062⟩,⟨(R Z378 u136 136),Z1852,Z3071,Z4149⟩,⟨Z651,(R u98 Z2157 98),Z3899,Z651⟩,⟨(R u82 Z1000 82),(R u63 Z2385 63),Z3977,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1499 u95 95) u125 125),(R u63 Z2817 63),Z4096⟩,⟨(R u65 Z449 65),(R u98 Z1949 98),(R u63 Z3139 63),Z4165⟩,⟨Z704,Z2229,Z3918,Z704⟩,⟨Z1070,(R (R Z2482 u111 111) u128 128),Z4006,Z1070⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R u65 Z1692 65) 98),Z2912,(R Z4112 u103 103)⟩,⟨Z545,Z2051,(R u63 Z3246 63),Z545⟩,⟨Z786,Z2273,Z3938,Z786⟩,⟨Z1167,(R u98 (R u82 Z2583 82) 98),Z4027,Z1167⟩⟩,⟨⟨Z310,Z1763,Z2977,Z4129⟩,⟨(R u92 Z601 92),Z2091,Z3546,(R u92 Z601 92)⟩,⟨(R u82 Z906 82),Z2332,Z3958,(R u82 Z906 82)⟩,⟨Z1251,Z2664,Z4044,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 (R u92 Z1437 92) 96),Z2755,(R Z4080 u103 103)⟩,⟨(R (R Z400 u80 80) u88 88),Z1886,(R (R (R Z3096 u28 28) u59 59) u188 188),Z4153⟩,⟨Z656,Z2170,Z3905,Z656⟩,⟨Z1023,(R u63 Z2394 63),Z3982,Z1023⟩⟩,⟨⟨Z139,(R (R u94 (R Z1551 u90 90) 94) u126 126),(R u63 Z2824 63),Z4100⟩,⟨Z498,(R Z1982 u167 167),(R (R Z3199 u30 30) u190 190),Z498⟩,⟨(R Z719 u80 80),Z2243,Z3923,(R Z719 u80 80)⟩,⟨(R u18 Z1077 18),(R (R Z2487 u80 80) u128 128),Z4012,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1730 98),(R (R Z2933 u59 59) u185 185),Z4116⟩,⟨Z555,Z2055,(R u63 Z3267 63),Z555⟩,⟨Z795,(R Z2300 u173 173),Z3943,Z795⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2600,Z4031,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z331,(R Z1795 u103 103),(R (R Z3017 u90 90) u126 126),Z4134⟩,⟨Z621,Z2109,Z3639,Z621⟩,⟨Z917,Z2348,Z3963,Z917⟩,⟨Z1280,Z2691,Z4048,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1447,Z2782,Z4084⟩,⟨Z406,(R u34 Z1916 34),(R u63 Z3125 63),(R Z4157 u126 126)⟩,⟨Z660,(R (R Z2195 u59 59) u171 171),Z3909,Z660⟩,⟨Z1051,(R u63 Z2401 63),Z3992,Z1051⟩⟩,⟨⟨Z176,(R u63 Z1571 63),(R Z2880 u184 184),(R Z4104 u103 103)⟩,⟨Z518,Z2013,(R u63 Z3234 63),Z518⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2255,Z3929,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2525,Z4017,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z288,(R u98 Z1736 98),(R u123 Z2940 123),Z4120⟩,⟨Z562,(R Z2059 u103 103),Z3317,Z562⟩,⟨(R u82 (R u65 Z859 65) 82),Z2311,(R Z3949 u103 103),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1198,(R (R Z2619 u59 59) u179 179),Z4036,Z1198⟩⟩,⟨⟨Z343,(R u98 Z1826 98),(R u127 (R u123 Z3051 123) 127),Z4138⟩,⟨Z630,Z2117,Z3773,Z630⟩,⟨Z949,Z2362,Z3968,Z949⟩,⟨(R u18 Z1297 18),(R Z2721 u181 181),(R Z4053 u103 103),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1473 u157 157),(R u63 Z2808 63),Z4092⟩,⟨(R u65 Z437 65),(R u98 Z1942 98),(R u63 Z3135 63),(R Z4161 u126 126)⟩,⟨Z666,(R u123 Z2206 123),Z3914,Z666⟩,⟨Z1063,(R Z2458 u176 176),Z3996,Z1063⟩⟩,⟨⟨(R Z191 u66 66),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z4108 u103 103)⟩,⟨Z539,Z2021,(R u63 Z3239 63),Z539⟩,⟨Z779,Z2262,Z3934,Z779⟩,⟨Z1148,(R u34 (R u18 Z2551 18) 34),(R Z4022 u103 103),Z1148⟩⟩,⟨⟨Z300,(R u98 Z1742 98),(R u123 Z2954 123),Z4124⟩,⟨(R (R Z588 u28 28) u140 140),Z2076,Z3488,(R (R Z588 u28 28) u140 140)⟩,⟨(R u18 Z894 18),(R (R Z2325 u111 111) u125 125),Z3954,(R u18 Z894 18)⟩,⟨Z1239,(R u123 Z2635 123),Z4040,Z1239⟩⟩,⟨⟨(R Z351 u103 103),(R u98 Z1838 98),(R u127 (R u123 Z3061 123) 127),Z4143⟩,⟨Z645,(R u98 Z2145 98),Z3868,Z645⟩,⟨Z967,(R Z2378 u126 126),Z3972,Z967⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2733,Z4058,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 (R u92 Z1425 92) 96),(R (R Z2750 u119 119) u125 125),Z4063⟩,⟨Z383,Z1854,(R (R Z3092 u59 59) u188 188),Z4150⟩,⟨Z652,(R u98 Z2158 98),Z3900,Z652⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u63 Z2388 63),Z3978,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 (R u94 Z1528 94) 96),(R u63 Z2820 63),Z4097⟩,⟨(R u65 Z450 65),Z1961,(R u63 Z3140 63),(R Z4166 u126 126)⟩,⟨(R u94 Z705 94),Z2230,Z3919,(R u94 Z705 94)⟩,⟨Z1072,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4007,Z1072⟩⟩,⟨⟨(R u65 Z233 65),(R u98 (R u65 Z1694 65) 98),Z2918,(R (R Z4113 u103 103) u126 126)⟩,⟨Z547,Z2052,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z547⟩,⟨Z788,Z2276,(R Z3939 u126 126),Z788⟩,⟨(R (R Z1176 u88 88) u95 95),(R u98 (R u82 Z2586 82) 98),Z4028,(R (R Z1176 u88 88) u95 95)⟩⟩,⟨⟨Z320,Z1764,Z2978,Z4130⟩,⟨(R u92 Z611 92),Z2096,Z3560,(R u92 Z611 92)⟩,⟨(R u82 Z909 82),Z2333,Z3959,(R u82 Z909 82)⟩,⟨Z1260,Z2678,Z4045,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 (R u92 Z1438 92) 96),Z2767,Z4081⟩,⟨(R (R Z403 u80 80) u88 88),Z1898,(R u123 Z3105 123),Z4154⟩,⟨Z657,Z2183,(R Z3906 u103 103),Z657⟩,⟨Z1025,(R u63 Z2396 63),Z3983,Z1025⟩⟩,⟨⟨Z141,(R u63 Z1566 63),(R u63 Z2826 63),(R Z4101 u126 126)⟩,⟨(R (R Z509 u66 66) u90 90),(R Z1983 u167 167),(R (R Z3200 u30 30) u190 190),(R (R Z509 u66 66) u90 90)⟩,⟨Z724,Z2250,Z3924,Z724⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2488,Z4014,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z249,(R u98 Z1731 98),(R (R Z2934 u59 59) u185 185),Z4117⟩,⟨Z556,Z2056,(R u63 Z3269 63),Z556⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2302 u173 173),Z3944,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2613,Z4032,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z332,Z1799,(R u127 (R u123 Z3045 123) 127),Z4135⟩,⟨Z622,Z2112,Z3641,Z622⟩,⟨Z922,Z2356,Z3964,Z922⟩,⟨(R Z1282 u90 90),Z2692,(R Z4049 u126 126),(R Z1282 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1469 u30 30) u157 157),Z2783,Z4086⟩,⟨(R u1 Z411 1),(R u98 Z1932 98),(R u63 Z3126 63),Z4158⟩,⟨Z663,(R (R Z2196 u59 59) u171 171),Z3911,Z663⟩,⟨Z1052,(R u63 Z2402 63),(R Z3993 u103 103),Z1052⟩⟩,⟨⟨Z185,(R u63 Z1572 63),(R Z2881 u184 184),(R Z4105 u103 103)⟩,⟨Z519,Z2016,(R u63 Z3235 63),Z519⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2256,Z3930,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2537,Z4018,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z289,(R u98 Z1737 98),(R u123 Z2941 123),Z4121⟩,⟨Z563,(R Z2060 u103 103),Z3325,Z563⟩,⟨(R u82 (R u65 Z862 65) 82),Z2320,Z3950,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1204 u32 32),(R (R Z2620 u59 59) u179 179),Z4037,(R Z1204 u32 32)⟩⟩,⟨⟨(R Z348 u103 103),(R u98 Z1828 98),(R u127 (R u123 Z3055 123) 127),Z4139⟩,⟨Z632,(R u34 Z2125 34),Z3816,Z632⟩,⟨Z950,Z2368,(R Z3969 u103 103),Z950⟩,⟨Z1341,(R Z2722 u181 181),Z4054,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u94 Z1478 94),(R u63 Z2811 63),Z4093⟩,⟨(R u65 Z443 65),(R u98 Z1943 98),(R u63 Z3136 63),Z4162⟩,⟨Z669,(R u123 Z2212 123),Z3915,Z669⟩,⟨Z1064,(R Z2459 u176 176),Z3998,Z1064⟩⟩,⟨⟨(R u65 Z221 65),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2909 u88 88) u119 119) u128 128),(R Z4109 u103 103)⟩,⟨Z542,Z2027,(R u63 Z3240 63),Z542⟩,⟨Z781,Z2266,Z3935,Z781⟩,⟨(R Z1153 u151 151),(R u34 (R u18 Z2560 18) 34),Z4023,(R Z1153 u151 151)⟩⟩,⟨⟨Z307,(R u98 (R Z1745 u66 66) 98),(R Z2963 u125 125),Z4126⟩,⟨(R (R Z590 u28 28) u140 140),Z2077,Z3489,(R (R Z590 u28 28) u140 140)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2326 u111 111) u125 125),Z3955,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1242,(R Z2643 u119 119),Z4041,Z1242⟩⟩,⟨⟨Z353,(R u98 Z1839 98),(R u127 (R u123 Z3062 123) 127),Z4144⟩,⟨Z646,(R u98 Z2148 98),Z3895,Z646⟩,⟨Z970,(R Z2379 u126 126),Z3974,Z970⟩,⟨(R (R Z1367 u59 59) u155 155),Z2736,Z4059,(R (R Z1367 u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 (R u92 Z1426 92) 96),(R (R Z2752 u119 119) u125 125),(R Z4064 u126 126)⟩,⟨Z386,Z1866,(R (R (R Z3093 u28 28) u59 59) u188 188),(R Z4151 u126 126)⟩,⟨Z653,(R u98 Z2160 98),Z3901,Z653⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u63 Z2390 63),Z3979,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u94 Z1529 94) 96),(R u63 Z2821 63),Z4098⟩,⟨(R u65 Z452 65),Z1964,Z3183,(R Z4167 u126 126)⟩,⟨Z715,Z2233,Z3921,Z715⟩,⟨Z1074,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4008,Z1074⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R u65 Z1695 65) 98),Z2919,Z4114⟩,⟨Z550,Z2053,(R u63 Z3265 63),Z550⟩,⟨Z790,(R Z2297 u173 173),Z3940,Z790⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 (R u82 Z2587 82) 98),Z4029,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z328,Z1781,Z2989,Z4131⟩,⟨(R Z613 u80 80),Z2102,Z3613,(R Z613 u80 80)⟩,⟨(R u82 Z912 82),Z2339,(R Z3960 u126 126),(R u82 Z912 82)⟩,⟨Z1273,Z2679,Z4046,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 (R u92 Z1439 92) 96),Z2768,Z4082⟩,⟨(R (R Z404 u80 80) u88 88),(R Z1900 u103 103),(R u123 (R u92 Z3106 92) 123),Z4155⟩,⟨Z658,(R (R Z2191 u59 59) u171 171),Z3907,Z658⟩,⟨Z1037,(R u63 Z2398 63),Z3984,Z1037⟩⟩,⟨⟨Z146,(R u63 Z1568 63),Z2859,(R Z4102 u126 126)⟩,⟨(R (R Z510 u66 66) u90 90),(R Z1984 u167 167),(R (R Z3201 u30 30) u190 190),(R (R Z510 u66 66) u90 90)⟩,⟨(R (R Z771 u80 80) u95 95),Z2253,Z3927,(R (R Z771 u80 80) u95 95)⟩,⟨(R u82 Z1108 82),Z2499,(R Z4015 u126 126),(R u82 Z1108 82)⟩⟩,⟨⟨Z261,(R u98 Z1732 98),(R (R Z2935 u59 59) u185 185),Z4118⟩,⟨Z557,Z2057,(R u63 Z3270 63),Z557⟩,⟨(R u18 (R u1 Z838 1) 18),Z2307,Z3945,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1188,(R (R Z2615 u59 59) u179 179),(R Z4033 u126 126),Z1188⟩⟩,⟨⟨Z334,(R u34 Z1800 34),(R u127 (R u123 Z3049 123) 127),Z4136⟩,⟨Z624,Z2114,Z3704,Z624⟩,⟨Z934,Z2357,Z3965,Z934⟩,⟨(R Z1283 u90 90),Z2697,Z4051,(R Z1283 u90 90)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1470 u30 30) u157 157),(R Z2804 u126 126),Z4090⟩,⟨(R u1 Z426 1),(R u98 Z1936 98),(R u63 Z3127 63),Z4159⟩,⟨Z664,(R u123 Z2199 123),Z3912,Z664⟩,⟨Z1053,Z2435,(R Z3994 u103 103),Z1053⟩⟩,⟨⟨Z186,(R u63 Z1573 63),(R Z2883 u184 184),(R Z4106 u103 103)⟩,⟨Z522,Z2019,(R u63 Z3236 63),Z522⟩,⟨(R (R Z776 u95 95) u111 111),Z2258,Z3931,(R (R Z776 u95 95) u111 111)⟩,⟨Z1129,Z2538,Z4020,Z1129⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1739 98),(R u123 Z2952 123),Z4122⟩,⟨Z564,Z2064,Z3327,Z564⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2323 u111 111) u125 125),Z3951,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1235,Z2624,(R Z4038 u103 103),Z1235⟩⟩,⟨⟨(R Z349 u103 103),(R u98 Z1836 98),(R u127 (R u123 Z3056 123) 127),(R Z4140 u126 126)⟩,⟨Z634,(R u34 Z2131 34),Z3848,Z634⟩,⟨Z961,Z2370,Z3970,Z961⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2724 u181 181),Z4055,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u94 Z1481 94),(R u63 Z2814 63),Z4094⟩,⟨(R u65 Z446 65),(R u98 Z1944 98),(R u63 Z3137 63),Z4163⟩,⟨Z675,(R Z2218 u111 111),Z3916,Z675⟩,⟨Z1065,(R Z2460 u176 176),Z4000,Z1065⟩⟩,⟨⟨(R u65 Z225 65),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z4110 u103 103)⟩,⟨Z543,Z2030,(R u63 Z3244 63),Z543⟩,⟨Z782,Z2267,Z3936,Z782⟩,⟨(R Z1154 u151 151),(R u34 (R u18 Z2561 18) 34),Z4024,(R Z1154 u151 151)⟩⟩,⟨⟨Z308,Z1746,Z2965,Z4127⟩,⟨Z595,Z2080,Z3495,Z595⟩,⟨(R u82 Z901 82),(R (R Z2328 u111 111) u125 125),Z3956,(R u82 Z901 82)⟩,⟨Z1247,Z2647,Z4042,Z1247⟩⟩,⟨⟨(R Z375 u136 136),(R u98 Z1840 98),(R u127 (R u123 Z3063 123) 127),Z4146⟩,⟨Z647,(R u98 Z2152 98),Z3896,Z647⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z2380 u126 126),Z3975,(R u92 (R u82 Z998 82) 92)⟩,⟨(R u123 (R u92 Z1376 92) 123),Z2745,Z4060,(R u123 (R u92 Z1376 92) 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 (R u92 Z1427 92) 96),Z2753,(R Z4079 u103 103)⟩,⟨Z392,Z1867,(R (R (R Z3094 u28 28) u59 59) u188 188),(R Z4152 u126 126)⟩,⟨Z654,(R u98 Z2161 98),Z3902,Z654⟩,⟨(R u82 Z1012 82),(R u63 Z2392 63),(R Z3980 u126 126),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u94 Z1540 94) 96),(R u63 Z2823 63),Z4099⟩,⟨Z486,(R Z1979 u167 167),(R Z3198 u190 190),Z486⟩,⟨(R u94 Z717 94),Z2242,Z3922,(R u94 Z717 94)⟩,⟨Z1075,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4010,Z1075⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R Z1729 u2 2) 34),Z2922,Z4115⟩,⟨Z551,Z2054,(R u63 Z3266 63),Z551⟩,⟨Z792,(R Z2299 u173 173),Z3942,Z792⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2594,Z4030,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z329,(R Z1794 u103 103),Z2990,(R Z4132 u126 126)⟩,⟨Z618,Z2103,Z3632,Z618⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2345,Z3962,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨Z1274,Z2680,Z4047,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u92 (R Z1444 u90 90) 92),Z2776,Z4083⟩,⟨(R (R Z405 u80 80) u88 88),(R Z1901 u103 103),(R u123 (R u92 Z3107 92) 123),Z4156⟩,⟨Z659,(R (R Z2193 u59 59) u171 171),Z3908,Z659⟩,⟨Z1038,(R u63 Z2399 63),Z3986,Z1038⟩⟩,⟨⟨Z158,(R u63 Z1569 63),Z2874,(R Z4103 u103 103)⟩,⟨Z512,Z2011,(R u63 Z3232 63),Z512⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2254,(R Z3928 u103 103),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2511,(R Z4016 u126 126),(R u82 Z1109 82)⟩⟩,⟨⟨Z276,(R u98 Z1735 98),(R (R Z2938 u59 59) u185 185),Z4119⟩,⟨Z561,(R Z2058 u103 103),(R u63 Z3272 63),Z561⟩,⟨(R u18 (R u1 Z840 1) 18),Z2309,Z3948,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1192,(R (R Z2616 u59 59) u179 179),Z4034,Z1192⟩⟩,⟨⟨Z340,(R u34 Z1812 34),(R u127 (R u123 Z3050 123) 127),Z4137⟩,⟨Z628,Z2115,Z3756,Z628⟩,⟨Z935,Z2359,Z3967,Z935⟩,⟨(R Z1285 u90 90),Z2706,Z4052,(R Z1285 u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1471 u30 30) u157 157),(R Z2805 u126 126),Z4091⟩,⟨(R u65 Z434 65),(R u98 Z1937 98),(R u63 Z3128 63),Z4160⟩,⟨Z665,Z2200,Z3913,Z665⟩,⟨Z1058,(R Z2456 u176 176),Z3995,Z1058⟩⟩,⟨⟨(R Z190 u66 66),(R u34 (R u1 Z1663 1) 34),(R (R Z2906 u119 119) u128 128),(R Z4107 u103 103)⟩,⟨Z531,Z2020,(R u63 Z3238 63),Z531⟩,⟨Z778,Z2261,Z3933,Z778⟩,⟨Z1142,Z2539,Z4021,Z1142⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1740 98),(R u123 Z2953 123),(R Z4123 u126 126)⟩,⟨Z565,Z2067,Z3328,Z565⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2324 u111 111),Z3952,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1236,(R u123 Z2629 123),Z4039,Z1236⟩⟩,⟨⟨(R Z350 u103 103),(R u98 Z1837 98),(R u127 (R u123 Z3057 123) 127),Z4142⟩,⟨Z637,(R u34 Z2135 34),Z3866,Z637⟩,⟨Z962,(R Z2376 u126 126),Z3971,Z962⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2732,Z4056,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1490,(R u63 Z2815 63),Z4095⟩,⟨(R u65 Z447 65),(R u98 Z1948 98),(R u63 Z3138 63),(R Z4164 u126 126)⟩,⟨(R (R Z695 u30 30) u142 142),Z2223,(R Z3917 u126 126),(R (R Z695 u30 30) u142 142)⟩,⟨Z1069,Z2472,Z4004,Z1069⟩⟩,⟨⟨(R u65 Z231 65),(R u98 (R u65 Z1689 65) 98),(R (R Z2911 u88 88) u128 128),(R Z4111 u103 103)⟩,⟨Z544,Z2031,(R u63 Z3245 63),Z544⟩,⟨Z784,Z2268,Z3937,Z784⟩,⟨(R Z1155 u151 151),(R u98 (R u82 Z2577 82) 98),Z4025,(R Z1155 u151 151)⟩⟩,⟨⟨Z309,Z1751,Z2966,Z4128⟩,⟨(R u92 Z599 92),Z2089,Z3496,(R u92 Z599 92)⟩,⟨(R u82 Z902 82),Z2329,Z3957,(R u82 Z902 82)⟩,⟨Z1248,Z2652,Z4043,Z1248⟩⟩,⟨⟨(R Z377 u136 136),(R u98 Z1841 98),(R u123 Z3068 123),Z4148⟩,⟨Z648,(R u98 Z2154 98),Z3897,Z648⟩,⟨(R u82 Z999 82),(R Z2381 u126 126),Z3976,(R u82 Z999 82)⟩,⟨(R u123 (R u92 Z1377 92) 123),(R (R Z2747 u119 119) u125 125),Z4061,(R u123 (R u92 Z1377 92) 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
